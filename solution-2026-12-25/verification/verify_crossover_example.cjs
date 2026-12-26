// Exact arithmetic checks for the illustrative compact intervals in Example 3.7.
// The all-continuum and all-adaptive arguments are in docs/solution.md.
const assert = require('node:assert/strict');
const e = require('../workbench/exact.js');
const {Q} = e;
const model = a => ({graph:0, theta:[a, '1/4', '3/4']});
const models = ['399/1000','401/1000','599/1000','601/1000'].map(model);
const setting = {lambda:'1/10', delta:'1/1000', noise:'1/5', g:['-1','1/2','-1/2','1']};
const all = e.setting({...setting, models}), left = e.setting({...setting, models:models.slice(0,2)});
const f = e.floor(all), fLeft = e.floor(left);
assert.equal(String(f.floor.r),'1/1000');
assert.equal(String(f.noRead.r),'101/1000');
assert.equal(String(fLeft.floor.r),'1/1000');
assert.equal(String(fLeft.noRead.r),'1/1000');
assert.equal(f.pairs.filter(p=>p.compatible).length,2);
for (const i of [0,2]) for(let j=0;j<16;j++)
    assert(e.score(all.models[i],all.g,j).sub(e.score(all.models[i+1],all.g,j)).abs().cmp('1/250')<=0);
const rawQ = Array(16).fill('0'); rawQ[2]='4/7'; rawQ[15]='3/7';
const q=e.parseQuery(rawQ), vals=all.models.map(m=>e.dot(e.scores(m,all.g),q));
assert.deepEqual(vals.map(String),['-101/3500','-99/3500','99/3500','101/3500']);
const intervals=vals.map(z=>e.legalInterval(z,all.delta,all.noise));
for (const i of [0,1]) assert(intervals[i][1].cmp('73/330')<=0);
for (const i of [2,3]) assert(intervals[i][0].cmp('257/330')>=0);
for(const n of [1,7,15,31,63,127,255]) {
    const result=e.certify(all,rawQ,n,(n+1)/2,model('2/5'),model('3/5'));
    const x=result.risk.sub('1/1000'), lower=Q.of('99/2000').mul(new Q(2n**BigInt(n),5n**BigInt(n)));
    assert(x.cmp(lower)>=0);
    console.log(n, x.approx());
}
console.log('PASS: exact native scores, intervals, floor witnesses and threshold-policy endpoint checks.');
