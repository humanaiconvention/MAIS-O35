// Offline DOM-event harness, no third-party dependencies. Not a pixel/browser test.
// Executes the actual application controller, with just the DOM facilities it uses.
'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),vm=require('node:vm');
const standalone=process.argv.includes('--standalone');
const html=fs.readFileSync(__dirname+(standalone?'/standalone.html':'/index.html'),'utf8');
const ids=[...html.matchAll(/\bid="([^"]+)"/g)].map(m=>m[1]),elements=new Map();
class El {
 constructor(id){this.id=id;this.value='';this.children=[];this.listeners={};this.dataset={};this._html='';this._text='';this.disabled=false;}
 appendChild(o){this.children.push(o);if(this.children.length===1)this.value=String(o.value);}
 addEventListener(name,cb){this.listeners[name]=cb;}
 click(){if(!this.disabled)return this.onclick?.();}
 set innerHTML(v){this._html=String(v);this._text='';}get innerHTML(){return this._html;}
 set textContent(v){this._text=String(v);this._html=this._text;}get textContent(){return this._text;}
 focus(){}scrollIntoView(){}get selectedOptions(){return this.children.filter(o=>String(o.value)===String(this.value));}
}
for(let id of ids)elements.set(id,new El(id));
for(let match of html.matchAll(/<(input|button|progress)\s[^>]*\bid="([^"]+)"[^>]*>/g)){let m=match[0].match(/\bvalue="([^"]*)"/);if(m)elements.get(match[2]).value=m[1];}
for(let match of html.matchAll(/<select\s[^>]*\bid="([^"]+)"[^>]*>([\s\S]*?)<\/select>/g)){let el=elements.get(match[1]);for(let op of match[2].matchAll(/<option value="([^"]+)">([^<]+)<\/option>/g)){let e=new El();e.value=op[1];e.textContent=op[2];el.appendChild(e);}}
elements.get('query').value=Array(16).fill('0').map((x,i)=>i===0?'1':x);elements.get('query').value=JSON.stringify(elements.get('query').value);
let buttons=[],downloads=[];
const document={getElementById:id=>elements.get(id),createElement:()=>new El(),querySelectorAll:selector=>{assert.equal(selector,'.pick-query');buttons=[...elements.get('pairMatrix').innerHTML.matchAll(/class="secondary pick-query" data-idx="(\d+)"/g)].map(m=>{let e=new El();e.dataset.idx=m[1];return e;});return buttons;}};
class CapturedBlob{constructor(parts){this.text=parts.join('');}}
const CaptureURL={createObjectURL(blob){downloads.push(JSON.parse(blob.text));return 'blob:captured';},revokeObjectURL(){}};
const context=vm.createContext({document,console,setTimeout,URL:CaptureURL,Blob:CapturedBlob,Math,Number,JSON,window:null});context.window=context;
if(standalone){assert(!/<script[^>]*\bsrc=/i.test(html));assert(!/<link[^>]*rel="stylesheet"/i.test(html));const scripts=[...html.matchAll(/<script>([\s\S]*?)<\/script>/g)];assert.equal(scripts.length,4);for(let [i,m] of scripts.entries())vm.runInContext(m[1],context,{filename:'standalone:'+i});}else{if(standalone){assert(!/<script[^>]+src=/i.test(html));assert(!/<link[^>]+rel="stylesheet"/i.test(html));let scripts=[...html.matchAll(/<script>([\s\S]*?)<\/script>/gi)];assert.equal(scripts.length,4);scripts.forEach((s,i)=>vm.runInContext(s[1],context,{filename:'standalone-inline-'+i+'.js'}));}
else for(let f of ['measured.js','replay.js','exact.js','app.js'])vm.runInContext(fs.readFileSync(__dirname+'/'+f,'utf8'),context,{filename:f});}
let $=id=>elements.get(id);assert.match($('floorResult').innerHTML,/1\/25/);
$('useCenter').click();$('policyRun').click();assert.match($('policyResult').innerHTML,/Certified policy meets the target/);
// UI entry point must reject the exact same unquoted decimal, then accept the quoted form.
$('lambda').value='1/10';$('delta').value='1/1000';$('gap').value='-1,1/2,-1/2,1';
$('models').value='[{"graph":0,"theta":["0.5","0.25","0.75"]},{"graph":0,"theta":[0.50000000000000001,"0.25","0.75"]}]';
$('floorRun').click();assert.match($('exactError').textContent,/quoted rational strings/);assert($('exportExact').disabled);
$('models').value=$('models').value.replace('0.50000000000000001','"0.50000000000000001"');
$('floorRun').click();assert.match($('floorResult').innerHTML,/1\/200000000000000000/);
// Referee's Example 3.7: exact PASS before midpoint, exact FAIL afterwards.
// Exercise actual click handlers and captured export payload in both modes.
$('lambda').value='1/10';$('delta').value='1/1000';$('exactNoise').value='1/5';$('gap').value='-1,1/2,-1/2,1';$('target').value='1/20';
$('models').value=JSON.stringify(['399/1000','401/1000','599/1000','601/1000'].map(a=>({graph:0,theta:[a,'1/4','3/4']})));
let q=Array(16).fill('0');q[2]='4/7';q[15]='3/7';$('query').value=JSON.stringify(q);$('panelReads').value='7';$('panelThreshold').value='4';
const left=JSON.stringify({graph:0,theta:['2/5','1/4','3/4']}),right=JSON.stringify({graph:0,theta:['3/5','1/4','3/4']});
$('report0').value=left;$('report1').value=right;$('policyRun').click();assert.match($('policyResult').innerHTML,/Certified policy meets the target/);
$('exportExact').click();assert.equal(downloads.at(-1).policy.report0.theta[0],'2/5');assert.equal(downloads.at(-1).policy.report1.theta[0],'3/5');
$('useCenter').click();assert.equal(JSON.parse($('report0').value).theta[0],'1/2');assert.equal(JSON.parse($('report1').value).theta[0],'1/2');assert.equal($('policyResult').innerHTML,'');
assert.match($('exportExact').textContent,/floor-only/);$('exportExact').click();assert.equal(downloads.at(-1).policy,null);assert.match(downloads.at(-1).scope,/floor only/);
$('policyRun').click();assert.match($('policyResult').innerHTML,/exceeds the target/);assert.match($('policyResult').innerHTML,/101\/1000/);$('exportExact').click();assert.equal(downloads.at(-1).policy.risk,'101/1000');assert.equal(downloads.at(-1).policy.report0.theta[0],'1/2');
$('report0').value=left;$('report1').value=right;$('query').value=JSON.stringify(q);$('policyRun').click();assert.match($('policyResult').innerHTML,/Certified policy meets the target/);assert(buttons.length>0);buttons[0].click();assert.equal($('policyResult').innerHTML,'');$('exportExact').click();assert.equal(downloads.at(-1).policy,null);
// Silent programmatic edit must never export the previous policy.
$('query').value=JSON.stringify(q);$('policyRun').click();let exported=downloads.length;$('report0').value=JSON.stringify({graph:0,theta:['1/2','1/4','3/4']});$('exportExact').click();assert.equal(downloads.length,exported);assert.equal($('policyResult').innerHTML,'');$('exportExact').click();assert.equal(downloads.at(-1).policy,null);
// Raw lexical checks prevent binary64 rounding of graph, count or threshold.
$('report0').value=left;$('report1').value=right;let cleanModels=$('models').value;
for(let bad of ['1e-999','0.00000000000000001','0.0','-0']){
 $('models').value=cleanModels.replace('"graph":0','"graph":'+bad);$('floorRun').click();assert.match($('exactError').textContent,/literal graph identifiers/);assert($('exportExact').disabled);
}
$('models').value=cleanModels;
$('report0').value=left.replace('"graph":0','"graph":1e-999');$('policyRun').click();assert.match($('policyError').textContent,/literal graph identifiers/);$('report0').value=left;
for(let [id,bad,good] of [['panelReads','5.00000000000000001','7'],['panelThreshold','3.00000000000000001','4'],['panelReads','1234','7'],['panelThreshold','4e0','4']]){
 $(id).value=bad;$('policyRun').click();assert.match($('policyError').textContent,/literal integers/);assert.equal($('policyResult').innerHTML,'');$(id).value=good;
}
$('query').value=JSON.stringify(q).replace('"4/7"','0.5714285714285714');$('policyRun').click();assert.match($('policyError').textContent,/quoted rational strings/);
$('query').value=JSON.stringify(q);$('policyRun').click();assert.match($('policyResult').innerHTML,/Certified policy meets the target/);
// A silently changed locus must not export even the floor.
exported=downloads.length;$('target').value='1/25';$('exportExact').click();assert.equal(downloads.length,exported);assert($('exportExact').disabled);
$('presetMixed').click();assert.match($('floorResult').innerHTML,/25\/49/);
$('presetPair').click();$('livePopulation').value='custom';$('liveFamily').value='adversarial';$('liveValue').value='.03';$('liveN').value='16';$('liveTrials').value='8';
(async()=>{await $('liveRun').click();assert.match($('liveStatus').textContent,/8 \/ 8 completed/);
 $('family').value='8';$('noise').value='20';$('budget').value='16';$('useLive').click();await $('liveRun').click();assert.match($('liveResult').innerHTML,/Every reported statistic exactly matches/);
 assert(!$('exportLive').disabled);$('target').value='.1';$('target').listeners.input();assert($('exportExact').disabled);assert.match($('floorResult').innerHTML,/Recompute/);
 console.log('PASS ('+(standalone?'standalone bundle, no external scripts/styles':'modular page')+'): application initialized, exact floor/certification controls, mixed preset, custom run, official replay, certificate freshness, actual export payload, literal integer checks and changed-setting invalidation (DOM event harness)');})().catch(e=>{console.error(e);process.exitCode=1});
