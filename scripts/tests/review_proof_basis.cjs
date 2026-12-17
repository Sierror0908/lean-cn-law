/* Node-only execution of the production association logic; no DOM/renderer claim.
   node scripts/tests/review_proof_basis.cjs FIXTURE_JSON [REVIEW_JS] */
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const vm = require("node:vm");
const fixture = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
const source = fs.readFileSync(process.argv[3] || path.join(__dirname, "../../site/assets/review.js"), "utf8");
const entry = "  if(data.practice) pilot(); else index();";
assert.equal(source.split(entry).length, 2, "locate the sole UI entry point");
// Keep the real functions intact, expose their closure, and skip only UI/I/O.
const script = source.replace(entry, "  globalThis.api={basis,validBasis,reusable,completed,remember,tracksProof}; return;");
const clone = x => JSON.parse(JSON.stringify(x));
const storeKey = "cnlaw.review.proof-done/1";
function mount(data, saved = {}) {
  const storage = new Map(Object.entries(saved)), row = data.groups[0][0];
  const context = {document:{documentElement:{lang:"en"}, getElementById:id=>
    id==="review-data"?{textContent:JSON.stringify(data)}:{}},
    localStorage:{getItem:k=>storage.get(k) ?? null, setItem:(k,v)=>storage.set(k,String(v))}};
  vm.runInNewContext(script, context, {timeout:1000});
  return {...context.api, row, storage:()=>Object.fromEntries(storage)};
}
let passed=0, failed=0;
function test(name, fn) {
  try {fn();passed++;console.log("PASS "+name);}
  catch(error) {failed++;console.error("FAIL "+name+": "+error.stack);}
}
test("known metadata and old five-field receipts remain replayable",()=>{
  const a=mount(fixture.before),receipt=clone(a.basis(a.row));
  assert.deepEqual(Object.keys(receipt).sort(),["edition","id","key","proof","state"]);
  assert.equal(receipt.state,"known");assert.equal(a.validBasis(receipt),true);
  a.remember(a.row,true);
  const b=mount(fixture.before,a.storage());
  assert.equal(b.completed().size,1);
  assert.equal(b.reusable({...b.row,basis:receipt},b.row,b.row.edition),true);
  assert.deepEqual(JSON.parse(b.storage()[storeKey]),[receipt]);
});
test("the shared D matrix agrees with Python on current validity and receipt reuse",()=>{
  const a=mount(fixture.before),receipt=clone(a.basis(a.row));a.remember(a.row,true);
  for(const [label,data] of Object.entries(fixture).filter(([label])=>label.startsWith("D-"))){
    const b=mount(data,a.storage()),valid=label==="D-valid";
    assert.equal(b.basis(b.row).state,valid?"known":"unknown",label);
    assert.equal(b.completed().size,valid?1:0,label);
    assert.equal(b.reusable({...b.row,basis:receipt},b.row,b.row.edition),valid,label);
  }
});
test("contradictory known versions cannot restore or write completion",()=>{
  const a=mount(fixture.before);a.remember(a.row,true);
  const saved=a.storage(),receipt=clone(a.basis(a.row)),v=a.row.proofVersion;
  const changes=[...["sources","graph","files"].flatMap(k=>[
      {coverage:{...v.coverage,[k]:"unverified"}},{coverage:{...v.coverage,[k]:undefined}}]),
    {schema:"old"},{schema:undefined},{state:"invalid"},{gaps:["missing"]},{gaps:null},
    {gaps:undefined},{gaps:{}},{coverage:undefined},{coverage:null},{coverage:[]},
    {observedDigest:"e".repeat(64)},
    ...["digest","observedDigest","graphDigest"].flatMap(k=>[
      {[k]:undefined},{[k]:null},{[k]:"g".repeat(64)},{[k]:"A".repeat(64)},{[k]:v[k]+"\n"}]),
    {digest:v.digest+"\n",observedDigest:v.observedDigest+"\n"}];
  for(const version of [null,[],"known",...changes.map(change=>({...v,...change}))]){
    const data=clone(fixture.before);data.groups[0][0].proofVersion=version;
    const b=mount(data,saved);
    assert.equal(b.basis(b.row).state,"unknown",JSON.stringify(version));
    assert.equal(b.basis(b.row).proof,null);assert.equal(b.completed().size,0);
    assert.equal(b.reusable({...b.row,basis:receipt},b.row,b.row.edition),false);
    b.remember(b.row,true);b.remember(b.row,false);assert.deepEqual(b.storage(),saved);
  }
});
test("A to B to unknown to A retains both receipts and restores only the matching version",()=>{
  const a=mount(fixture.before);a.remember(a.row,true);
  const receipt=clone(a.basis(a.row));
  const b=mount(fixture.after,a.storage());assert.equal(b.completed().size,0);
  assert.equal(b.reusable({...b.row,basis:receipt},b.row,b.row.edition),false);b.remember(b.row,true);
  const saved=b.storage();assert.equal(JSON.parse(saved[storeKey]).length,2);
  const unknown=mount(fixture.unknown,saved);assert.equal(unknown.completed().size,0);
  unknown.remember(unknown.row,true);unknown.remember(unknown.row,false);assert.deepEqual(unknown.storage(),saved);
  const restored=mount(fixture.before,unknown.storage());assert.equal(restored.completed().size,1);
  assert.equal(restored.reusable({...restored.row,basis:receipt},restored.row,restored.row.edition),true);
  assert.deepEqual(restored.storage(),saved);
});
test("default material receipts and unversioned imports stay unchanged; explicit strict mode fails closed",()=>{
  const data=clone(fixture.before);delete data.groups[0][0].proofVersion;
  const a=mount(data);assert.equal(a.tracksProof(a.row),false);a.remember(a.row,true);
  assert.deepEqual(JSON.parse(a.storage()["cnlaw.review.done"]),[a.row.key]);
  assert.equal(a.storage()[storeKey],undefined);assert.equal(a.completed().size,1);
  assert.equal(a.reusable({id:a.row.id,key:a.row.key},a.row,a.row.edition),true);
  data.proofReview=true;
  const strict=mount(data,a.storage());assert.equal(strict.completed().size,0);
  assert.equal(strict.reusable({id:a.row.id,key:a.row.key},strict.row,strict.row.edition),false);
});
console.log(JSON.stringify({mode:"Node production association logic",passed,failed,skipped:0}));
process.exitCode=failed?1:0;
