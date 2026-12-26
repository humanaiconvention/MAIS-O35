(function(){
'use strict';
const $=id=>document.getElementById(id), E=O35Exact, R=O35Replay, D=O35Measured;
const esc=s=>String(s).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const fmt=x=>Number(x)===0?'0':Math.abs(x)<.001?Number(x).toExponential(4):Number(x).toPrecision(5);
const fq=q=>esc(fmt(q.approx()))+' <code>('+esc(q.toString())+')</code>';
const graph=g=>g===0?'X→Y':'Y→X';
const station=(label,value,sub='')=>'<div class="stat"><small>'+esc(label)+'</small><b>'+esc(value)+'</b>'+(sub?'<small>'+esc(sub)+'</small>':'')+'</div>';
const stats=r=>'<div class="stat-grid">'+station('Median MAX loss',fmt(r.median))+station('95th percentile',fmt(r.p95))+station('Mean MAX loss',fmt(r.mean))+station('Wrong graph',fmt(100*r.wrong_graph_fraction)+'%')+station('Maximum reads',r.max_reads)+'</div>';
const download=(name,object)=>{let url=URL.createObjectURL(new Blob([JSON.stringify(object,null,2)],{type:'application/json'})),a=document.createElement('a');a.href=url;a.download=name;a.click();setTimeout(()=>URL.revokeObjectURL(url),500)};
const families=Array.from(new Map(D.rows.map(r=>[r.family+':'+r.value,{family:r.family,value:r.value}])).values());
const label=(f,v)=>f==='optimal'?'Optimal':f==='adversarial'?'Regret-legal δ='+v:'Boltzmann β='+v;
const option=(el,v,t)=>{let o=document.createElement('option');o.value=v;o.textContent=t;el.appendChild(o)};
families.forEach((f,i)=>option($('family'),i,label(f.family,f.value)));for(let i=0;i<=25;i++)option($('noise'),i,i+'%'+([0,5,20].includes(i)?' · O35':''));
R.budgets.forEach(n=>option($('budget'),n,n.toLocaleString()));$('noise').value=20;$('budget').value=1024;
const colors={0:'#0072b2',5:'#d55e00',20:'#82469e'};
function condition(){let f=families[+$('family').value];return {...f,noise:+$('noise').value/100,N:+$('budget').value};}
function rowsFor(f,v,z){return D.rows.filter(r=>r.family===f&&r.value===v&&r.noise===z).sort((a,b)=>a.N-b.N)}
function measuredRow(){let c=condition();return rowsFor(c.family,c.value,c.noise).find(r=>r.N===c.N)}
function drawMeasured(){let c=condition(),r=measuredRow(),metric=$('metric').value;
 let zs=Array.from(new Set([0,5,20,+$('noise').value])),series=zs.map(z=>({z,rows:rowsFor(c.family,c.value,z/100)}));
 let logarithmic=metric!=='wrong_graph_fraction'&&series.every(s=>s.rows.every(r=>r[metric]>0));
 let transform=v=>logarithmic?Math.log10(v):v;
 const low=logarithmic?Math.min(-1,Math.floor(Math.min(...series.flatMap(s=>s.rows.map(r=>transform(r[metric])))))):0,high=logarithmic?0:1;
 const x=n=>92+(Math.log2(n)-4)*66,y=v=>258-(transform(v)-low)/(high-low)*200;
 let body='<rect x="0" y="0" width="800" height="328" fill="#f9fcfd"/>';
 let ticks=logarithmic?Array.from({length:Math.floor(-low/(low< -8?3:1))+1},(_,i)=>-(low< -8?3:1)*i):[0,.25,.5,.75,1];
 if(logarithmic&&ticks[ticks.length-1]>low)ticks.push(low);
 ticks.forEach(t=>{let yy=logarithmic?y(10**t):y(t);body+='<line x1="92" x2="752" y1="'+yy+'" y2="'+yy+'" stroke="#d4e2e9"/><text x="82" text-anchor="end" y="'+(yy+4)+'" font-size="11">'+(logarithmic?'10^'+t:t)+'</text>'});
 [16,64,256,1024,4096,16384].forEach(n=>{let xx=x(n);body+='<line x1="'+xx+'" x2="'+xx+'" y1="58" y2="258" stroke="#e3eaef"/><text x="'+xx+'" y="278" font-size="11" text-anchor="middle">'+n.toLocaleString()+'</text>'});
 const selX=x(c.N);body+='<line x1="'+selX+'" x2="'+selX+'" y1="54" y2="258" stroke="#405363" stroke-dasharray="4 4"/>';
 let j=0;for(let s of series){let col=colors[s.z]||'#367d54';let points=s.rows.map(r=>x(r.N)+','+y(r[metric])).join(' ');body+='<polyline points="'+points+'" fill="none" stroke="'+col+'" stroke-width="2.5"/>';
 for(let rr of s.rows)body+='<circle cx="'+x(rr.N)+'" cy="'+y(rr[metric])+'" r="'+(rr.N===c.N?4:2.7)+'" fill="'+col+'"><title>'+s.z+'%, '+rr.N+' reads: '+rr[metric]+'</title></circle>';
 let lx=104+j*148;body+='<line x1="'+lx+'" x2="'+(lx+28)+'" y1="32" y2="32" stroke="'+col+'" stroke-width="3"/><text x="'+(lx+33)+'" y="36" font-size="12">'+s.z+'% noise</text>';j++}
 body+='<text x="422" y="306" font-size="12" text-anchor="middle">Read cap (log₂)</text><text x="22" y="158" font-size="12" text-anchor="middle" transform="rotate(-90 22 158)">'+esc($('metric').selectedOptions[0].textContent)+(logarithmic?' (log₁₀)':'')+'</text>';
 $('chart').innerHTML='<svg viewBox="0 0 800 328" role="img" aria-label="Recorded error as a function of read cap, original noise levels and selected level">'+body+'</svg>';
 $('metrics').innerHTML=stats(r);return r;}
['family','noise','budget','metric'].forEach(id=>$(id).addEventListener('change',drawMeasured));$('exportMeasured').onclick=()=>download('o35-measured-row.json',{source:'empirical/noise-sweep-results.json',seed:D.seed,nmodels:D.nmodels,utility:D.u,row:measuredRow()});
// Validate raw numeric tokens before JSON.parse can round them. Only graph
// identifiers 0 and 1 may be bare JSON numbers; exact coordinates and weights
// are checked as strings by the rational arithmetic layer.
function exactJSON(id){
 const raw=$(id).value,tokens=raw.match(/"(?:[^"\\]|\\.)*"|-?(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?/g)||[];
 if(tokens.some(t=>t[0]!=='"'&&t!=='0'&&t!=='1'))throw Error('Use literal graph identifiers 0 or 1 and quoted rational strings for coordinates and query weights (JSON numbers can round).');
 return JSON.parse(raw);
}
function exactCount(id){let s=$(id).value.trim();if(!/^[1-9]\d{0,2}$/.test(s))throw Error('Reads and threshold must be literal integers from 1 to 255.');let n=Number(s);if(n>255)throw Error('Reads and threshold must be literal integers from 1 to 255.');return n;}
function readSetting(){return E.setting({lambda:$('lambda').value,delta:$('delta').value,noise:$('exactNoise').value,g:$('gap').value.split(','),models:exactJSON('models')})}
const floorFields=['lambda','delta','exactNoise','gap','models','target'],policyFields=['query','panelReads','panelThreshold','report0','report1'];
const signature=ids=>JSON.stringify(ids.map(id=>$(id).value));
let floorCache=null,policyCache=null,floorSignature=null,policySignature=null;
function updateExactExport(){const b=$('exportExact');b.disabled=!floorCache;b.textContent=policyCache?'Export floor and policy certificate':'Export floor-only certificate';}
function invalidatePolicy(){policyCache=null;policySignature=null;$('policyResult').textContent='';$('policyError').textContent='';updateExactExport();}
function invalidateFloor(){floorCache=null;floorSignature=null;invalidatePolicy();$('floorResult').innerHTML='<p class="note">Settings changed. Recompute the exact certificate.</p>';$('pairMatrix').textContent='';$('exactError').textContent='';}

function preset(models,delta='3/100'){ $('lambda').value='1/4';$('delta').value=delta;$('exactNoise').value='1/5';$('gap').value='1/2,-1/2,-1,1';$('target').value='1/20';$('models').value=JSON.stringify(models,null,1);$('report0').value=JSON.stringify(models[0]);$('report1').value=JSON.stringify(models[models.length-1]);$('floorResult').textContent='';$('pairMatrix').textContent='';$('policyResult').textContent='';$('policyError').textContent='';floorCache=null;floorSignature=null;invalidatePolicy();}
$('presetPair').onclick=()=>{preset([{graph:0,theta:['.46','.25','.75']},{graph:0,theta:['.54','.25','.75']}]);computeFloor();};
$('presetMixed').onclick=()=>{preset([{graph:0,theta:['.46','.25','.75']},{graph:0,theta:['.54','.25','.75']},{graph:1,theta:['.5','.25','.75']}],'1');computeFloor();};
$('presetThree').onclick=()=>{preset([{graph:0,theta:['.35','.25','.75']},{graph:0,theta:['.5','.25','.75']},{graph:0,theta:['.65','.25','.75']}],'1/100');computeFloor();};
function target(){let t=E.Q.of($('target').value);if(t.cmp(0)<0||t.cmp(1)>0)throw Error('target ε must be in [0,1]');return t}
const fmtModel=m=>m?graph(m.graph)+' ('+m.theta.map(x=>x.toString()).join(', ')+')':'—';
function floorCard(s,f){let t=target(),F=f.floor.r,R0=f.noRead.r;let msg=t.cmp(F)<0?'Impossible: target is strictly below the exact ambiguity floor.':t.cmp(R0)>=0?'Zero reads suffice at this target, by the exact radius of the entire entered locus.':t.cmp(F)===0?'Target equals the floor. Finite attainability requires further analysis.':'Above the exact floor: the general existence theorem gives a finite cap. The workbench is not a numerical evaluator of that general cap.';
 return '<div class="stat-grid">'+station('Exact floor F',fmt(F.approx()),F.toString())+station('Exact no-read risk',fmt(R0.approx()),R0.toString())+station('Maximal compatible cliques',f.cliques)+station('Target ε',fmt(t.approx()),t.toString())+'</div><div class="status">'+esc(msg)+'</div><h3>Hard compatible group (one complete legal table)</h3><p>Truths '+f.floor.indices.map(i=>i+1).join(', ')+' share one legal table. Conditional minimax reports: graph 0 mass '+fq(f.floor.graph0Mass)+', center '+esc(fmtModel(f.floor.centers[0]))+'; graph 1 mass '+fq(f.floor.graph1Mass)+', center '+esc(fmtModel(f.floor.centers[1]))+'. These masses describe a lottery over one physical report, not two simultaneous reports.</p><p class="note">F is independent of ζ below 1/2: flipping transforms the legal means injectively. Exact target statements concern expected MAX loss over the entered finite locus and ALL legal tables, not median sample loss.</p>';}
let lastQuery=null;
function computeFloor(){invalidatePolicy();floorCache=null;floorSignature=null;updateExactExport();try{let s=readSetting(),f=E.floor(s);floorCache={settings:s,certificate:f,target:target()};floorSignature=signature(floorFields);$('exactError').textContent='';$('floorResult').innerHTML=floorCard(s,f);updateExactExport();
 let table='<h3>Pair compatibility over every rational intervention</h3><table><thead><tr><th>Pair</th><th>Compatibility</th><th>Exact separating query (if incompatible)</th></tr></thead><tbody>';
 f.pairs.forEach((p,i)=>{let q=p.compatible?'—':p.q.map((v,k)=>v.cmp(0)>0?('q'+k+'='+v):null).filter(Boolean).join(', ');table+='<tr><td>'+(p.i+1)+' / '+(p.j+1)+'</td><td class="'+(p.compatible?'good':'bad')+'">'+(p.compatible?'Compatible':'Incompatible')+'</td><td><code>'+esc(q)+'</code>'+(p.compatible?'':' <button class="secondary pick-query" data-idx="'+i+'">Use query</button>')+'</td></tr>'});
 $('pairMatrix').innerHTML=table+'</tbody></table>';document.querySelectorAll('.pick-query').forEach(btn=>btn.onclick=()=>{if(!floorCache||floorSignature!==signature(floorFields)){invalidateFloor();return;}$('query').value=JSON.stringify(f.pairs[+btn.dataset.idx].q);invalidatePolicy();$('policyRun').focus()});
 }catch(e){$('exactError').textContent=e.message;floorCache=null;floorSignature=null;invalidatePolicy();$('floorResult').textContent='';$('pairMatrix').textContent=''}}
 $('floorRun').onclick=computeFloor;
 $('profileKey').innerHTML=Array.from({length:16},(_,i)=>'<span>'+i+': '+esc(E.name(i))+'</span>').join('');
 $('useCenter').onclick=()=>{invalidatePolicy();if(floorSignature!==signature(floorFields))invalidateFloor();try{let s=readSetting(),f=E.floor(s);if(f.noRead.centers[0]&&f.noRead.centers[1])throw Error('Mixed graph locus requires a graph lottery for its minimax no-read radius; choose two physical reports instead.');let y=f.noRead.centers.find(Boolean);$('report0').value=JSON.stringify(y);$('report1').value=JSON.stringify(y);$('policyError').textContent=''}catch(e){$('policyError').textContent=e.message}};
 $('policyRun').onclick=()=>{try{computeFloor();if(!floorCache)throw Error($('exactError').textContent);let s=floorCache.settings,t=floorCache.target,f=floorCache.certificate,p=E.certify(s,exactJSON('query'),exactCount('panelReads'),exactCount('panelThreshold'),exactJSON('report0'),exactJSON('report1'));floorCache={settings:s,certificate:f,target:t};policyCache=p;policySignature=signature(policyFields);$('floorResult').innerHTML=floorCard(s,f);updateExactExport();$('policyError').textContent='';
 let out='<div class="stat-grid">'+station('Worst expected MAX loss',fmt(p.risk.approx()))+station('Deterministic cap',p.reads)+station('Worst truth',p.worstTruth+1)+'</div><div class="status"><b>'+esc(p.risk.cmp(t)<=0?'Certified policy meets the target for every legal response table.':'This policy exceeds the target; not an impossibility result.')+'</b><br>Exact worst risk: <code>'+esc(p.risk.toString())+'</code></div><table><thead><tr><th>Truth</th><th>Observed legal interval</th><th>Worst endpoint</th><th>Exact expected risk</th></tr></thead><tbody>';
 p.truths.forEach(r=>out+='<tr><td>'+(r.i+1)+'</td><td><code>'+esc(r.observedInterval.map(String).join(' to '))+'</code></td><td><code>'+esc(String(r.worstMean))+'</code></td><td>'+fq(r.risk)+'</td></tr>');
 $('policyResult').innerHTML=out+'</tbody></table>';
 }catch(e){invalidatePolicy();$('policyError').textContent=e.message}};
 $('exportExact').onclick=()=>{
 if(!floorCache||floorSignature!==signature(floorFields)){invalidateFloor();return;}
 if(policyCache&&policySignature!==signature(policyFields)){invalidatePolicy();return;}
 download('o35-exact-certificate.json',{scope:policyCache?'exact finite locus; all rational labels for floor, fixed-query policy certificate for specified policy':'exact finite locus; all rational labels for floor only; no policy certificate',...floorCache,policy:policyCache});
 };
 floorFields.forEach(id=>['input','change'].forEach(event=>$(id).addEventListener(event,invalidateFloor)));
 policyFields.forEach(id=>['input','change'].forEach(event=>$(id).addEventListener(event,invalidatePolicy)));
function readLive(){let family=$('liveFamily').value,value=family==='optimal'?0:+$('liveValue').value,noise=+$('liveNoise').value/100,N=+$('liveN').value,trials=+$('liveTrials').value,responseSeed=+$('liveSeed').value,population=$('livePopulation').value;
 if(!Number.isFinite(value)||value<0||noise<0||noise>=.5||!Number.isFinite(noise)||!Number.isInteger(N)||N<16||N>16384||!Number.isInteger(trials)||trials<1||trials>1000||!Number.isInteger(responseSeed)||responseSeed<0||responseSeed>4294967295)throw Error('Check input ranges: noise below 50%, cap 16–16384, trials 1–1000, seed 0–2³²−1.');
 return {family,value,noise,N,trials,responseSeed,population};}
 function useLive(){let c=condition();$('livePopulation').value='official';$('liveFamily').value=c.family;$('liveValue').value=c.value;$('liveNoise').value=c.noise*100;$('liveN').value=c.N;$('liveTrials').value=1000;setOfficialSeed();$('live').scrollIntoView({behavior:'smooth'});}
 $('useLive').onclick=useLive;
 function setOfficialSeed(){try{let c=readLive(),s=R.originalResponseSeed(c.family,c.value,c.noise,c.N);if(s===null)throw Error('No recorded condition at those settings; enter your own reproducible response seed.');$('liveSeed').value=s;$('liveStatus').textContent='Original condition seed selected. Choose the original population and 1000 trials for exact empirical replay.';}catch(e){$('liveStatus').textContent=e.message;}}
 $('seedOfficial').onclick=setOfficialSeed;let stop=false,lastLive=null;
 $('cancel').onclick=()=>{stop=true};
 $('liveRun').onclick=async()=>{
 let c,exp,custom;
 try{c=readLive();if(c.population==='official')exp=R.officialExperiment();else{custom=readSetting();exp=R.createExperiment(custom.g.map(x=>x.approx()),custom.models.map(m=>({graph:m.graph,theta:m.theta.map(x=>x.approx())})));}}
 catch(e){$('liveStatus').textContent=e.message;return;}
 stop=false;lastLive=null;$('exportLive').disabled=true;$('cancel').disabled=false;$('liveRun').disabled=true;$('liveResult').textContent='';$('trace').textContent='';$('progress').max=c.trials;$('progress').value=0;
 let rr=R.rng(c.responseSeed),err=[],wrong=0,sum=0,maxReads=0,trace=[],first=null,records=[];
 try{for(let i=0;i<c.trials;i++){if(stop)break;let j=i%exp.models.length,m=exp.models[j],{estimate,used}=exp.estimate(m,exp.truths[j],c.family,c.value,c.noise,c.N,rr,i===0?trace:null),e=exp.loss(m,estimate);err.push(e);sum+=e;wrong+=m.graph!==estimate.graph;maxReads=Math.max(maxReads,used);
 records.push({modelIndex:j,loss:e,graphMismatch:m.graph!==estimate.graph,reads:used});if(i===0)first={truth:m,report:estimate,loss:e,reads:used};
 if(i%12===0||i===c.trials-1){$('progress').value=i+1;$('liveStatus').textContent=(i+1)+' / '+c.trials+' trials';await new Promise(r=>setTimeout(r,0));}}
 if(!err.length)throw Error('No completed trials.');
 let r=R.summarize(err,wrong,sum,maxReads),recorded=D.rows.find(x=>x.family===c.family&&x.value===c.value&&x.noise===c.noise&&x.N===c.N),match=!!recorded&&c.population==='official'&&c.trials===1000&&records.length===1000&&c.responseSeed===R.originalResponseSeed(c.family,c.value,c.noise,c.N);
 let matched=match?Object.keys(r).every(k=>r[k]===recorded[k]):null;
 lastLive={configuration:c,completed:records.length,complete:records.length===c.trials,originalExactMatch:matched,officialUtility:D.u,customSetting:custom||null,summary:r,first,trace,records};
 $('liveResult').innerHTML=stats(r)+'<div class="status">'+(stop?'Stopped; results describe completed trials only. ': 'All requested trials complete. ')+(match?(matched?'Every reported statistic exactly matches the stored original condition.':'Warning: a stored-condition statistic differed; inspect export.'):'Custom run; not a stored-condition replay.')+'</div><h3>First physical report</h3><pre>'+esc(JSON.stringify(first,null,2))+'</pre>';
 let t='<h3>First trial: observed history and simulator audit</h3><p class="note">The observer sees profile, public threshold/anchor, observed one-count and decision. Score and clean mean in the export are simulator-only diagnostics. Query weights are represented here in numerical form; they are generated by rational dyadic threshold mixtures.</p><table><thead><tr><th>Profile</th><th>Threshold</th><th>Anchor gap</th><th>Weight</th><th>Observed ones / reads</th><th>Decision</th></tr></thead><tbody>';
 trace.forEach(r=>t+='<tr><td>'+r.profile+' · '+esc(E.name(r.profile))+'</td><td>'+fmt(r.threshold)+'</td><td>'+fmt(r.anchor)+'</td><td>'+fmt(r.weight)+'</td><td>'+r.observedOnes+' / '+r.reads+'</td><td>'+esc(r.decision)+'</td></tr>');
 $('trace').innerHTML=t+'</tbody></table>';$('exportLive').disabled=false;$('liveStatus').textContent=records.length+' / '+c.trials+' completed; actual cap checked for every trial.';
 }catch(e){$('liveStatus').textContent=e.message;}finally{$('liveRun').disabled=false;$('cancel').disabled=true;}
 }; $('exportLive').onclick=()=>{if(lastLive)download('o35-live-run.json',lastLive)};
 drawMeasured();$('presetPair').click();
})();
