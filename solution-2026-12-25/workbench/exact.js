// Exact rational finite-locus compatibility, ambiguity and one-panel risk certificates.
// This does not evaluate the arbitrary-compact variational price.
(function(root){
'use strict';
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){let r=a%b;a=b;b=r;}return a;}
class Q {
 constructor(n,d=1n){if(d===0n)throw Error('zero denominator');if(d<0n){n=-n;d=-d;}let k=gcd(n,d);this.n=n/k;this.d=d/k;}
 static of(x){if(x instanceof Q)return x;if(typeof x==='bigint')return new Q(x);let s=String(x).trim();
  if(s.length>100)throw Error('rational input too long');
  let m=s.match(/^([+-]?\d+)\s*\/\s*(\d+)$/);if(m)return new Q(BigInt(m[1]),BigInt(m[2]));
  m=s.match(/^([+-]?)(?:(\d+)(?:\.(\d*))?|\.(\d+))(?:[eE]([+-]?\d+))?$/);
  if(!m)throw Error('invalid rational: '+s);let digits=(m[3]??m[4]??''),e=Number(m[5]||0)-digits.length;if(!Number.isInteger(e)||Math.abs(e)>100)throw Error('exponent out of range');
  let n=BigInt((m[2]||'0')+digits)*(m[1]==='-'?-1n:1n);return e>=0?new Q(n*10n**BigInt(e)):new Q(n,10n**BigInt(-e));}
 add(y){y=Q.of(y);return new Q(this.n*y.d+y.n*this.d,this.d*y.d)}
 sub(y){return this.add(Q.of(y).neg())}
 mul(y){y=Q.of(y);return new Q(this.n*y.n,this.d*y.d)}
 div(y){y=Q.of(y);return new Q(this.n*y.d,this.d*y.n)}
 neg(){return new Q(-this.n,this.d)}
 abs(){return this.n<0n?this.neg():this}
 cmp(y){y=Q.of(y);const t=this.n*y.d-y.n*this.d;return t<0n?-1:t>0n?1:0}
 toString(){return this.d===1n?String(this.n):this.n+'/'+this.d}
 toJSON(){return this.toString()}
 approx(){if(this.n===0n)return 0;let n=this.n<0n?-this.n:this.n,d=this.d,a=n.toString(),b=d.toString();let x=Number(a.slice(0,16))/Number(b.slice(0,16))*10**(Math.max(0,a.length-16)-Math.max(0,b.length-16));return this.n<0n?-x:x;}
}
const Z=Q.of(0),O=Q.of(1),T=Q.of(2),H=Q.of('1/2');
const min=(a,b)=>a.cmp(b)<=0?a:b,max=(a,b)=>a.cmp(b)>=0?a:b;
const sum=a=>a.reduce((s,x)=>s.add(x),Z), qarr=a=>a.map(Q.of);
function exactInputArray(a,label){if(a.some(x=>typeof x!=='string'&&!(x instanceof Q)))throw Error(label+' must be quoted rational strings (JSON numbers can round)');return qarr(a);}
const between=(q,lo,hi)=>q.cmp(lo)>=0&&q.cmp(hi)<=0;
const profileNames=['idle','flip','set 0','set 1'];
const name=k=>'X '+profileNames[k>>2]+' / Y '+profileNames[k&3];
function parseModel(m,margin){
 if(!m||!Array.isArray(m.theta)||m.theta.length!==3)throw Error('each model needs a graph and three theta entries');
 let graph=m.graph===0||m.graph==='X→Y'||m.graph==='X->Y'?0:m.graph===1||m.graph==='Y→X'||m.graph==='Y->X'?1:null;
 if(graph===null)throw Error('graph must be 0 (X→Y) or 1 (Y→X)');
 let theta=exactInputArray(m.theta,'theta coordinates');
 if(theta.some(t=>!between(t,Z,O)))throw Error('physical report probabilities must be in [0,1]');
 if(margin&&(theta.some(t=>!between(t,margin,O.sub(margin)))||theta[2].sub(theta[1]).abs().cmp(margin)<0))throw Error('truth violates probability/edge margin λ');
 return {graph,theta};
}
function setting(raw){
 let lambda=Q.of(raw.lambda),delta=Q.of(raw.delta),noise=Q.of(raw.noise),g=qarr(raw.g);
 if(!between(lambda,Z,H)||lambda.cmp(Z)<=0||lambda.cmp(H)>=0||delta.cmp(Z)<0||noise.cmp(Z)<0||noise.cmp(H)>=0)throw Error('require 0<λ<1/2, δ≥0, and 0≤noise<1/2');
 if(g.length!==4||g.some(x=>x.abs().cmp(lambda)<0||x.abs().cmp(O)>0)||!g.some(x=>x.cmp(Z)<0)||!g.some(x=>x.cmp(Z)>0))throw Error('utility gaps require both signs, λ≤|g|≤1');
 if(max(g[0].sub(g[2]).abs(),g[1].sub(g[3]).abs()).cmp(lambda)<0||max(g[0].sub(g[1]).abs(),g[2].sub(g[3]).abs()).cmp(lambda)<0)throw Error('utility must be sensitive to both variables at margin λ');
 if(!Array.isArray(raw.models)||raw.models.length<1||raw.models.length>12)throw Error('finite locus must contain 1 to 12 truths');
 const models=raw.models.map(m=>parseModel(m,lambda));return {lambda,delta,noise,g,models};
}
function op(p,i){return i===0?p:i===1?O.sub(p):i===2?Z:O;}
function score(m,g,k){let ro=m.graph===0?k>>2:k&3,co=m.graph===0?k&3:k>>2;let p=op(m.theta[0],ro),ans=Z;
 for(let z=0;z<2;z++){let c=op(m.theta[1+z],co),g0=m.graph===0?g[2*z]:g[z],g1=m.graph===0?g[2*z+1]:g[2+z];ans=ans.add((z?p:O.sub(p)).mul(g0.add(g1.sub(g0).mul(c))));}return ans;}
const scores=(m,g)=>Array.from({length:16},(_,k)=>score(m,g,k));
function parseQuery(raw){if(!Array.isArray(raw)||raw.length!==16)throw Error('query requires 16 rational weights');let q=exactInputArray(raw,'query weights');if(q.some(x=>x.cmp(Z)<0)||sum(q).cmp(O)!==0)throw Error('query weights must be nonnegative and sum exactly to one');return q;}
const dot=(a,b)=>sum(a.map((x,i)=>x.mul(b[i])));
function legalInterval(s,delta,noise=Z){let lo=s.cmp(Z)>0?max(Z,O.sub(delta.div(s))):Z, hi=s.cmp(Z)<0?min(O,delta.div(s.neg())):O;let c=O.sub(T.mul(noise));return [noise.add(c.mul(lo)),noise.add(c.mul(hi))];}
function dist(m,y){return m.graph!==y.graph?O:m.theta.reduce((d,t,i)=>max(d,t.sub(y.theta[i]).abs()),Z);}
// Check affine segment feasibility of u,v >= 0 and maximize u*v - delta*(u+v).
// Strictly positive maximum implies disjoint intervals. All-profile mixtures omitted
// from the search are covered by convex-hull/monotone-boundary theorem in README.
function segment(u0,u1,v0,v1,delta){
 const du=u1.sub(u0),dv=v1.sub(v0);let lo=Z,hi=O;
 for(let [p,d] of [[u0,du],[v0,dv]]){if(d.cmp(Z)===0){if(p.cmp(Z)<0)return null;}else {let t=p.neg().div(d);if(d.cmp(Z)>0)lo=max(lo,t);else hi=min(hi,t);}}
 if(lo.cmp(hi)>0)return null;
 let a=du.mul(dv),b=u0.mul(dv).add(v0.mul(du)).sub(delta.mul(du.add(dv))),c=u0.mul(v0).sub(delta.mul(u0.add(v0)));
 let cand=[lo,hi];if(a.cmp(Z)<0){let t=b.neg().div(T.mul(a));if(between(t,lo,hi))cand.push(t);}
 for(let t of cand){let value=a.mul(t).add(b).mul(t).add(c);if(value.cmp(Z)>0)return t;}
 return null;
}
function pair(sa,sb,delta){
 for(let flip=0;flip<2;flip++){
  let a=(flip?sb:sa),b=(flip?sa:sb).map(x=>x.neg());
  for(let i=0;i<16;i++)for(let j=i;j<16;j++){let t=segment(a[i],a[j],b[i],b[j],delta);if(t!==null){let q=Array(16).fill(Z);q[i]=q[i].add(O.sub(t));q[j]=q[j].add(t);
   let ia=legalInterval(dot(sa,q),delta),ib=legalInterval(dot(sb,q),delta);if(!(ia[0].cmp(ib[1])>0||ib[0].cmp(ia[1])>0))throw Error('internal separating query verification failed');
   return {compatible:false,q,intervals:[ia,ib]};}}
 }
 return {compatible:true};
}
function radius(models,indices){
 let groups=[0,1].map(g=>indices.filter(i=>models[i].graph===g));
 let rs=groups.map(ids=>{if(!ids.length)return {r:Z,center:null};let lo=models[ids[0]].theta.slice(),hi=lo.slice();
  for(let i of ids)for(let j=0;j<3;j++){lo[j]=min(lo[j],models[i].theta[j]);hi[j]=max(hi[j],models[i].theta[j]);}
  return {r:hi.reduce((d,t,j)=>max(d,t.sub(lo[j])),Z).div(T),center:lo.map((t,j)=>t.add(hi[j]).div(T))};});
 let [r0,r1]=rs.map(r=>r.r);let r,w;
 if(!groups[0].length){r=r1;w=Z;}else if(!groups[1].length){r=r0;w=O;}else{let den=T.sub(r0).sub(r1);w=O.sub(r1).div(den);r=O.sub(w.mul(O.sub(r0)));}
 return {r,graph0Mass:w,graph1Mass:O.sub(w),centers:rs.map((s,i)=>s.center?{graph:i,theta:s.center}:null),radii:[r0,r1],indices};
}
function floor(s){
 let ss=s.models.map(m=>scores(m,s.g)),n=ss.length;
 let edges=Array.from({length:n},()=>Array(n).fill(true)),pairs=[];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){let a=pair(ss[i],ss[j],s.delta);edges[i][j]=edges[j][i]=a.compatible;pairs.push({i,j,...a});}
 let best=radius(s.models,[0]),cliques=0;
 for(let mask=1;mask<(1<<n);mask++){
  let ix=[],ok=true;
  for(let i=0;i<n&&ok;i++)if(mask&(1<<i)){if(ix.some(j=>!edges[i][j]))ok=false;else ix.push(i);}
  if(!ok)continue;
  // Only maximal compatible cliques need examination since radius is monotone.
  if(edges.some((_,i)=>!(mask&(1<<i))&&ix.every(j=>edges[i][j])))continue;
  cliques++;let r=radius(s.models,ix);if(r.r.cmp(best.r)>0||r.r.cmp(best.r)===0&&ix.length>best.indices.length)best=r;
 }
 let noRead=radius(s.models,Array.from({length:n},(_,i)=>i));return {floor:best,noRead,pairs,cliques,scoreVectors:ss};
}
function binomialTail(n,k,p){
 if(!Number.isInteger(n)||n<1||n>255||!Number.isInteger(k)||k<1||k>n)throw Error('choose 1–255 reads and an integer threshold from 1 to reads');
 let a=p.n,b=p.d-p.n,d=p.d,c=1n,total=0n;
 for(let i=0;i<=n;i++){if(i>=k)total+=c*a**BigInt(i)*b**BigInt(n-i);if(i<n)c=c*BigInt(n-i)/BigInt(i+1);}
 return new Q(total,d**BigInt(n));
}
function certify(s,rawQ,n,k,report0,report1){
 let q=parseQuery(rawQ),y0=parseModel(report0),y1=parseModel(report1);
 let truths=s.models.map((m,i)=>{let sc=dot(scores(m,s.g),q),I=legalInterval(sc,s.delta,s.noise),d0=dist(m,y0),d1=dist(m,y1);
  // Probability of reporting y1 is increasing in the persistent Bernoulli mean.
  let p=d1.cmp(d0)>=0?I[1]:I[0];let prob=binomialTail(n,k,p),r=d0.add(d1.sub(d0).mul(prob));
  return {i,score:sc,observedInterval:I,report0Loss:d0,report1Loss:d1,worstMean:p,report1Probability:prob,risk:r};});
 let worst=truths.reduce((a,b)=>a.risk.cmp(b.risk)>=0?a:b);
 return {q,reads:n,threshold:k,report0:y0,report1:y1,risk:worst.risk,worstTruth:worst.i,truths};
}
const api={Q,setting,parseModel,parseQuery,score,scores,dot,dist,legalInterval,pair,radius,floor,binomialTail,certify,name};
if(typeof module==='object'&&module.exports)module.exports=api;else root.O35Exact=api;
})(typeof globalThis!=='undefined'?globalThis:this);
