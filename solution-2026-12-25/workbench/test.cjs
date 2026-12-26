'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const E=require('./exact.js'),R=require('./replay.js'),Q=E.Q;
const source=JSON.parse(fs.readFileSync(path.join(__dirname,'../empirical/noise-sweep-results.json'),'utf8'));
const data=JSON.parse(fs.readFileSync(path.join(__dirname,'measured.js'),'utf8').split('window.O35Measured=')[1].trim().slice(0,-1));
assert.deepEqual(data.rows,source.rows);assert.equal(new Set(data.rows.map(x=>[x.family,x.value,x.noise,x.N].join(':'))).size,2860);
const config={lambda:'1/4',delta:'3/100',noise:'1/5',g:['1/2','-1/2','-1','1'],models:[{graph:0,theta:['.46','.25','.75']},{graph:0,theta:['.54','.25','.75']}]};
let s=E.setting(config),F=E.floor(s);assert.equal(String(F.floor.r),'1/25');assert.equal(String(F.noRead.r),'1/25');assert(F.pairs[0].compatible);
for(let z of ['0','.05','.2','.499'])assert.equal(String(E.floor(E.setting({...config,noise:z})).floor.r),'1/25');
let mixed=E.floor(E.setting({...config,delta:'1',models:[...config.models,{graph:1,theta:['.5','.25','.75']}]}));assert.equal(String(mixed.floor.r),'25/49');
let sep=E.floor(E.setting({...config,delta:'0'}));assert.equal(String(sep.floor.r),'0');assert(!sep.pairs[0].compatible);
for(let p of sep.pairs){if(!p.compatible){assert.equal(p.q.reduce((a,b)=>a.add(b),Q.of(0)).toString(),'1');const [a,b]=p.intervals;assert(a[0].cmp(b[1])>0||b[0].cmp(a[1])>0);}}
let q=Array(16).fill('0');q[0]='1';
let same={graph:0,theta:['.5','.25','.75']},cert=E.certify(s,q,5,3,same,same);assert.equal(String(cert.risk),'1/25');assert.equal(cert.reads,5);
let different=E.certify(s,q,3,2,config.models[0],config.models[1]);assert.equal(String(different.risk),'224/3125');
let brute=0;for(let n=1;n<=8;n++)for(let k=1;k<=n;k++)for(let j=0;j<=8;j++){let a=BigInt(j),b=8n-a,den=8n**BigInt(n),num=0n;for(let y=0;y<2**n;y++){let c=y.toString(2).replace(/0/g,'').length;if(c>=k)num+=a**BigInt(c)*b**BigInt(n-c);}assert.equal(E.binomialTail(n,k,new Q(a,8n)).toString(),new Q(num,den).toString());brute++}
assert.throws(()=>E.setting({...config,models:[{graph:0,theta:[0,.25,.75]}]}));
assert.throws(()=>E.parseQuery(Array(16).fill('0')));
assert.throws(()=>E.certify(s,q,256,1,same,same));
// Referee regression: never silently accept a rounded JSON number.
const decimalConfig={lambda:'1/10',delta:'1/1000',noise:'1/5',g:['-1','1/2','-1/2','1'],models:[{graph:0,theta:['0.5','0.25','0.75']},{graph:0,theta:['0.50000000000000001','0.25','0.75']}]};
assert.equal(String(E.floor(E.setting(decimalConfig)).floor.r),'1/200000000000000000');
const rounded=JSON.parse(JSON.stringify(decimalConfig).replace('"0.50000000000000001"','0.50000000000000001'));
assert.throws(()=>E.setting(rounded),/quoted rational strings/);
assert.throws(()=>E.parseQuery([1,...Array(15).fill('0')]),/quoted rational strings/);
assert.throws(()=>E.certify(s,q,3,2,{graph:0,theta:[.5,'.25','.75']},same),/quoted rational strings/);
let exp=R.officialExperiment();assert.deepEqual(exp.u,source.u);assert.equal(exp.models.length,1000);
const families=[...new Map(data.rows.map(a=>[a.family+':'+a.value,a])).values()];
let comparisons=0;
for(let f of families)for(let noise of [0,.05,.2]){let row=data.rows.find(x=>x.family===f.family&&x.value===f.value&&x.noise===noise&&x.N===16),actual=R.run(exp,{family:row.family,value:row.value,noise,N:16,responseSeed:R.originalResponseSeed(row.family,row.value,noise,16)});assert.deepEqual(actual,row);comparisons++;}
let custom=R.createExperiment(s.g.map(x=>x.approx()),s.models.map(m=>({graph:m.graph,theta:m.theta.map(x=>x.approx())})));
let run=R.run(custom,{family:'adversarial',value:.03,noise:.2,N:16,responseSeed:42,trials:8,repeat:true});assert(run.max_reads<=16&&run.median>=0&&run.p95<=1);
console.log(JSON.stringify({status:'PASS',measuredRows:2860,originalConditionReplays:comparisons,exactBinomialBruteChecks:brute,nativePairFloor:'1/25',mixedGraphFloor:'25/49',separatedFloor:'0',exactPanelRisk:'224/3125',customTrials:8},null,2));
