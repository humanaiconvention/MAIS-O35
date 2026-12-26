// Rebuild the exact measured lookup and a standalone offline HTML from repository sources.
'use strict';const fs=require('node:fs'),path=require('node:path');const base=__dirname,read=n=>fs.readFileSync(path.join(base,n),'utf8');
const src=JSON.parse(read('../empirical/noise-sweep-results.json'));
const data=Object.fromEntries(['seed','nmodels','lambda','u','g','graphs','rows'].map(k=>[k,src[k]]));
fs.writeFileSync(path.join(base,'measured.js'),'// Generated exclusively from empirical/noise-sweep-results.json; no fitting.\nwindow.O35Measured='+JSON.stringify(data)+';\n');
let html=read('index.html').replace('<link rel="stylesheet" href="style.css">','<style>\n'+read('style.css')+'\n</style>');
for(let f of ['measured.js','replay.js','exact.js','app.js'])html=html.replace('<script src="'+f+'"></script>',()=>'<script>\n'+read(f).replace(/<\/script/gi,'<\\/script')+'\n</script>');
fs.writeFileSync(path.join(base,'standalone.html'),html);
console.log('Built standalone.html from the checked-in sources and measured data.');
