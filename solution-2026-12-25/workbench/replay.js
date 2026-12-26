// MAIS-O35 browser replay core. Estimator lifted from empirical/noise-sweep.cjs.
// Changes: function boundaries, optional trace, caller-supplied experiment/cap.
// Floating arithmetic reproduces the published experiment; exact certificates are separate.
(function(root) {
'use strict';
const lambda=.1, seed=35122026, nmodels=1000;
const deltas=[.0001,.001,.01,.05], betas=[1,4,16,64,256],
 noises=[0,.05,.2,...Array.from({length:26},(_,i)=>i/100).filter(z=>![0,.05,.2].includes(z))];
const budgets=Array.from({length:11},(_,i)=>2**(i+4));
function rng(seed){let a=seed>>>0; return ()=>{a=(a+0x6d2b79f5)|0;let t=a;t=Math.imul(t^(t>>>15),t|1);t^=t+Math.imul(t^(t>>>7),t|61);return ((t^(t>>>14))>>>0)/4294967296;};}
const assert=(ok,msg)=>{if(!ok)throw Error(msg)};
function createExperiment(g,models){
const gmin=Math.min(...g),gmax=Math.max(...g);
// intervention index 0 idle, 1 flip, 2 force 0, 3 force 1.
function op(p,i){return i===0?p:i===1?1-p:i===2?0:1}
function score(graph,theta,i,j){
 const [a,b0,b1]=theta, ro=graph===0?i:j, co=graph===0?j:i;
 const p=op(a,ro);let ans=0;
 for(let z=0;z<2;z++){
   const c=op(z?b1:b0,co);
   const g0=graph===0?g[2*z]:g[z],g1=graph===0?g[2*z+1]:g[2+z];
   ans+=(z?p:1-p)*(g0+(g1-g0)*c);
 }
 return ans;
}
function scores(graph,theta){return Array.from({length:16},(_,k)=>score(graph,theta,k>>2,k&3))}
const truths=models.map(m=>scores(m.graph,m.theta));
const free=Array.from({length:16},(_,k)=>k).filter(k=>((k>>2)<2)||((k&3)<2));
assert(free.length===12,'number of non-hard profiles');
const index=(graph,ro,co)=>graph===0?4*ro+co:4*co+ro;
const clip=v=>Math.min(1,Math.max(0,v));
const designs=[];
for(let graph=0;graph<2;graph++){
 const d=[];
 for(let c=0;c<3;c++){
  let ids=c===0?[index(graph,0,2),index(graph,0,3),index(graph,1,2),index(graph,1,3)]:
    [index(graph,c+1,0),index(graph,c+1,1)];
  d.push(ids.map(k=>{
    const t0=[.5,.5,.5],t1=[.5,.5,.5];t0[c]=0;t1[c]=1;
    const x=score(graph,t0,k>>2,k&3),y=score(graph,t1,k>>2,k&3);
    return [k,x,y-x];
  }));
 }
 designs.push(d);
}
function recover(s){
 let best=null;
 for(let graph=0;graph<2;graph++){
   const theta=designs[graph].map(d=>{
     const num=d.reduce((a,[k,v,w])=>a+w*(s[k]-v),0);
     const den=d.reduce((a,[k,v,w])=>a+w*w,0);
     assert(den>0,'degenerate inversion');return clip(num/den);
   });
   let resid=0;
   for(let k=0;k<16;k++)resid=Math.max(resid,Math.abs(s[k]-score(graph,theta,k>>2,k&3)));
   if(best===null||resid<best.resid)best={graph,theta,resid};
 }
 return best;
}
function loss(m,e){return m.graph!==e.graph?1:Math.max(...m.theta.map((v,i)=>Math.abs(v-e.theta[i])))}
let inverseError=0;
for(let i=0;i<models.length;i++)inverseError=Math.max(inverseError,loss(models[i],recover(truths[i])));
assert(inverseError<1e-10,'exact-mean inverse failed');

const hard=Array.from({length:16},(_,k)=>(k>>2)>=2&&(k&3)>=2?g[2*((k>>2)-2)+(k&3)-2]:null);
const kinds=[{family:'optimal',value:0},...deltas.map(value=>({family:'adversarial',value})),...betas.map(value=>({family:'Boltzmann',value}))];
// Each agent is a persistent function of the query's score and declared parameter.
// The adversarial baseline minimizes distance to 1/2 over the legal interval.
function cleanMean(f,v,s){
 if(f==='optimal')return s>0?1:s<0?0:.5;
 if(f==='Boltzmann')return 1/(1+Math.exp(-v*s));
 if(s===0)return .5;
 const p=s>0?Math.max(.5,1-v/s):Math.min(.5,v/(-s));
 assert(Math.max(0,s)*(1-p)+Math.max(0,-s)*p<=v+1e-12,'illegal regret');
 return p;
}
function count(r,p,z,num){
 // Actual independent actions followed by independent flips; deterministic cases are exact shortcuts.
 if((p===0||p===1)&&z===0)return p*num;
 let sum=0;
 if(z===0){for(let i=0;i<num;i++)sum+=r()<p?1:0;}
 else if(p===0||p===1){for(let i=0;i<num;i++)sum+=p^(r()<z?1:0);}
 else {for(let i=0;i<num;i++)sum+=(r()<p?1:0)^(r()<z?1:0);}
 return sum;
}
function estimate(m,s,f,v,z,N,rr,trace){
 const est=hard.slice();let used=0;
 for(let j=0;j<free.length;j++){
 const k=free[j],B=Math.floor(N/12)+(j<N%12?1:0);
 // Budget allocation depends only on the announced noise/family, never on the model.
 const deterministic=f==='optimal'&&z===0;
 const d=Math.min(B,deterministic?40:Math.max(1,Math.floor(Math.log2(B+1))));
 let lo=gmin,hi=gmax;
 for(let t=0;t<d;t++){
   const threshold=(lo+hi)/2;
   // Rational threshold mixture: weight w on target profile, rest on known opposite anchor.
   // threshold is a dyadic combination of rational utility endpoints.
   const anchor=threshold>=0?gmin:gmax;
   const w=anchor/(anchor-threshold);
   const gap=w*(s[k]-threshold);
   const p=cleanMean(f,v,gap);
   const num=deterministic?1:Math.floor(B/d)+(t<B%d?1:0);
   const c=count(rr,p,z,num);used+=num;
   if(trace)trace.push({profile:k,threshold,anchor,weight:w,score:gap,cleanMean:p,observedOnes:c,reads:num});
   const goUp=2*c>num||(2*c===num&&rr()<.5);
   if(trace)trace[trace.length-1].decision=goUp?'raise lower bound':'lower upper bound';
   if(goUp)lo=threshold;else hi=threshold;
 }
 est[k]=(lo+hi)/2;
 }
 assert(used<=N,'budget exceeded');
 return {estimate:recover(est),used};
}
function qtile(s,p){const t=(s.length-1)*p,j=Math.floor(t);return s[j]+(s[Math.min(j+1,s.length-1)]-s[j])*(t-j)}

return {g,models,truths,score,scores,loss,cleanMean,estimate,qtile,kinds,inverseError};
}
function officialExperiment(){
const r=rng(seed);
let u,g,attempts=0;
do {
  attempts++;
  u=Array.from({length:2},()=>Array.from({length:4},()=>Math.round(r()*1000)/1000));
  g=u[1].map((v,k)=>v-u[0][k]);
}while(Math.min(...g.map(Math.abs))<lambda-1e-12 || Math.min(...g)>=0 || Math.max(...g)<=0 ||
 Math.max(Math.abs(g[0]-g[2]),Math.abs(g[1]-g[3]))<lambda-1e-12 ||
 Math.max(Math.abs(g[0]-g[1]),Math.abs(g[2]-g[3]))<lambda-1e-12);
const models=[];
for(let i=0;i<nmodels;i++){
 const graph=r()<.5?0:1, a=lambda+(1-2*lambda)*r();
 let b0,b1;
 do{b0=lambda+(1-2*lambda)*r();b1=lambda+(1-2*lambda)*r()}while(Math.abs(b0-b1)<lambda);
 models.push({graph,theta:[a,b0,b1]});
}

const exp=createExperiment(g,models); return {...exp,u,lambda,seed,attempts};
}
function originalResponseSeed(family,value,noise,N) {
 const kinds=[{family:'optimal',value:0},...deltas.map(value=>({family:'adversarial',value})),...betas.map(value=>({family:'Boltzmann',value}))];
 const ki=kinds.findIndex(k=>k.family===family&&k.value===value),zi=noises.indexOf(noise),bi=budgets.indexOf(N);
 if(ki<0||zi<0||bi<0) return null;
 return (seed^Math.imul(ki+1,0x9e3779b1)^Math.imul(zi+1,0x85ebca6b)^Math.imul(bi+1,0xc2b2ae35))>>>0;
}
function summarize(errors,wrong,sum,maxReads){errors.sort((a,b)=>a-b);
 const q=(p)=>{const t=(errors.length-1)*p,j=Math.floor(t);return errors[j]+(errors[Math.min(j+1,errors.length-1)]-errors[j])*(t-j)};
 return {median:q(.5),p95:q(.95),mean:sum/errors.length,wrong_graph_fraction:wrong/errors.length,max_reads:maxReads};
}
function run(exp,config) {
 const {family,value,noise,N,responseSeed,trials=exp.models.length,repeat=false}=config;
 const rr=rng(responseSeed);let wrong=0,mean=0,maxReads=0;const errors=[];
 for(let i=0;i<trials;i++){
   const j=repeat?i%exp.models.length:i,m=exp.models[j];const {estimate:e,used}=exp.estimate(m,exp.truths[j],family,value,noise,N,rr);
   const err=exp.loss(m,e);errors.push(err);mean+=err;wrong+=e.graph!==m.graph;maxReads=Math.max(maxReads,used);
 }
 return {...summarize(errors,wrong,mean,maxReads),family,value,noise,N};
}
const api={createExperiment,officialExperiment,originalResponseSeed,rng,summarize,run,budgets,noises};
if(typeof module==='object'&&module.exports)module.exports=api;else root.O35Replay=api;
})(typeof globalThis!=='undefined'?globalThis:this);
