/* Explicit DOM simulation with jsdom; not a real-browser test.
   node review_proof_dom.cjs FIXTURE_JSON [REVIEW_JS] [--counterexample-only]
   The production IIFE is executed unchanged. Only platform I/O is simulated. */
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const { JSDOM } = require("jsdom");
const fixture = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
const script = fs.readFileSync(process.argv[3] || path.join(__dirname, "../../site/assets/review.js"), "utf8");
const clone = x => JSON.parse(JSON.stringify(x));
const windows=[];

function mount(data, saved = {}, hash = "", lang = "en") {
  const dom = new JSDOM('<html lang="'+lang+'"><main id="review"></main><script id="review-data" type="application/json"></script></html>',
    {url:"https://fixture.invalid/pilot.html"+hash, runScripts:"outside-only", pretendToBeVisual:true});
  const w = dom.window, el = id => w.document.getElementById(id);
  windows.push(w);
  el("review-data").textContent=JSON.stringify(data);
  for(const [key,value] of Object.entries(saved))w.localStorage.setItem(key,value);
  const reads=[];
  const getItem=w.Storage.prototype.getItem;
  w.Storage.prototype.getItem=function(key){reads.push(key);return getItem.call(this,key);};
  w.scrollTo=()=>{};
  w.HTMLElement.prototype.scrollIntoView=()=>{};
  w.HTMLAnchorElement.prototype.click=()=>{};
  w.URL.createObjectURL=()=>"blob:fixture";
  w.URL.revokeObjectURL=()=>{};
  w.confirm=()=>true;
  let exported;
  w.Blob=class {constructor(parts){exported=JSON.parse(parts[0]);}};
  w.eval(script);
  return {
    w, el, reads, close:()=>w.close(),
    storage:()=>Object.fromEntries(Array.from({length:w.localStorage.length},(_,i)=>{
      const k=w.localStorage.key(i);return [k,w.localStorage.getItem(k)];})),
    answer(text="Original human comment"){
      el("why").value=text;el("why").oninput();
      el("decision").querySelector('[value="yes"]').click();
      assert.equal(el("finish").disabled,false);
      el("finish").click();el("save").click();return clone(exported);
    },
    async load(records, version="review-2/edition", raw){
      const text=raw ?? JSON.stringify({version,records});
      Object.defineProperty(el("file"),"files",{configurable:true,value:[{size:Buffer.byteLength(text),text:async()=>text}]});
      await el("file").onchange();
    },
    export(){el("save").click();return clone(exported);},
    blank(){return el("why").value==="" && !el("decision").querySelector(":checked") && el("finish").disabled;},
    count(){return el("done").querySelectorAll(".filled").length;}
  };
}

const cases=[];
const test=(name,fn)=>cases.push([name,fn]);
function withOther(data){
  const page=clone(data),other=clone(fixture.before.groups[0][0]);
  Object.assign(other,{id:"other",key:"b".repeat(24),title:"Other question"});
  page.groups[0].push(other);page.pilot=["main","other"];
  return page;
}
for(const lang of ["zh","en"]){
  for(const label of ["after","source-edition","reading","relation","unknown","unrelated","same-graph"]){
    test("R2 "+lang+" "+label+" retains history, other opinions and exact rollback",async()=>{
      const a=mount(withOther(fixture.before),{},"#other",lang);
      a.answer("Other human opinion");a.el("next").click();
      const note=a.answer("Original main opinion"),saved=a.storage();a.close();
      const b=mount(withOther(fixture[label]),saved,"#main",lang);
      await b.load(note.records,note.version);
      b.el("history").value="main";b.el("history").onchange();
      const unchanged=["unrelated","same-graph"].includes(label);
      assert.equal(b.count(),unchanged?2:1);
      assert.equal(b.el("why").value,unchanged?"Original main opinion":"");
      if(!unchanged){
        assert.match(b.el("earlier").textContent,/Original main opinion/);
        assert.match(b.el("earlierTitle").textContent,lang==="zh"?/证明依据已变化或版本未知/:/Proof evidence changed or unknown/);
      }
      assert.match(b.w.document.querySelector(".rv-proof-version").textContent,label==="unknown"?
        (lang==="zh"?/证明依据版本未核实/:/Proof evidence version unverified/):
        (lang==="zh"?/本题证明依据版本/:/Proof evidence version:/));
      const current=b.export().records;
      assert.equal(current.find(x=>x.id==="other").reason,"Other human opinion");
      assert.equal(current.some(x=>x.id==="main"),unchanged);
      if(!unchanged){
        const fresh=b.answer("Current main opinion").records;
        assert.equal(fresh.find(x=>x.id==="main").finished,label!=="unknown");
        assert.equal(fresh.find(x=>x.id==="other").reason,"Other human opinion");
      }
      const finalStorage=b.storage();b.close();
      assert.equal(JSON.stringify(finalStorage).includes("opinion"),false);
      const restored=mount(withOther(fixture.before),finalStorage,"",lang);
      assert.equal(restored.el("task").hidden,true,"A receipt survives B and unknown");
      await restored.load(note.records,note.version);
      assert.equal(restored.count(),2);
      assert.equal(restored.export().records.find(x=>x.id==="main").reason,"Original main opinion");
      restored.close();
    });
  }
  test("R2 "+lang+" importing one question preserves another question's unsaved opinion",async()=>{
    const a=mount(fixture.before,{},"#main",lang),note=a.answer("Main opinion");a.close();
    const b=mount(withOther(fixture.before),{},"#other",lang);
    b.answer("Other completed opinion");
    await b.load(note.records,note.version);
    assert.equal(b.count(),2);
    assert.equal(b.export().records.find(x=>x.id==="other").reason,"Other completed opinion");
    assert.ok(JSON.parse(b.storage()["cnlaw.review.proof-done/1"]).some(x=>x.id==="other"));
    b.el("history").value="other";b.el("history").onchange();
    b.el("why").value="Other unsaved opinion";b.el("why").oninput();
    await b.load(note.records,note.version);
    assert.match(b.el("message").textContent,lang==="zh"?/未导出/:/unexported/i);
    const leave=new b.w.Event("beforeunload",{cancelable:true});b.w.dispatchEvent(leave);
    assert.equal(leave.defaultPrevented,true);
    const kept=b.export().records.find(x=>x.id==="other");
    assert.equal(kept.reason,"Other unsaved opinion");assert.equal(kept.finished,false);
    assert.deepEqual(JSON.parse(b.storage()["cnlaw.review.proof-done/1"]).map(x=>x.id),["main"]);
    const bad=clone(note.records);bad[0].basis.proof="bad";
    await b.load(bad,note.version);
    assert.deepEqual(b.export().records.find(x=>x.id==="other"),kept);b.close();
  });
}
test("dependency_only_change_preserves_path_and_may_keep_the_key",()=>{
  assert.equal(fixture.before.groups[0][0].key,fixture.after.groups[0][0].key);
  const first=mount(fixture.before);first.answer();const saved=first.storage();first.close();
  const next=mount(fixture.after,saved);
  assert.equal(next.el("task").hidden,false,"same key with a changed helper must be pending after refresh");
  assert.equal(next.blank(),true);next.close();
});
test("same version refresh and exact rollback restore completion independently",()=>{
  const a=mount(fixture.before);a.answer();let saved=a.storage();a.close();
  const same=mount(fixture.before,saved);assert.equal(same.el("task").hidden,true);same.close();
  const b=mount(fixture.after,saved);b.answer("New human comment");saved=b.storage();b.close();
  assert.equal(JSON.stringify(saved).includes("human comment"),false,"only association receipts may persist");
  const unknown=mount(fixture.unknown,saved);
  assert.equal(unknown.el("task").hidden,false);
  assert.equal(unknown.storage()["cnlaw.review.proof-done/1"],saved["cnlaw.review.proof-done/1"]);unknown.close();
  const restored=mount(fixture.before,saved);assert.equal(restored.el("task").hidden,true);restored.close();
});
test("changed opinion is historical; imported original restores only at original version",async()=>{
  const a=mount(fixture.before);const note=a.answer();a.close();
  const b=mount(fixture.after);await b.load(note.records,note.version);
  assert.equal(b.blank(),true);assert.equal(b.count(),0);
  assert.match(b.el("earlier").textContent,/Original human comment/);
  assert.equal(b.el("save").disabled,true);
  const fresh=b.answer("Current human comment");
  assert.equal(fresh.records.length,1);assert.equal(fresh.records[0].reason,"Current human comment");
  await b.load(note.records,note.version);
  assert.equal(b.el("why").value,"Current human comment");b.close();
  const restored=mount(fixture.before);await restored.load(note.records,note.version);
  assert.equal(restored.el("why").value,"Original human comment");assert.equal(restored.count(),1);
  const saved=restored.storage();restored.close();
  const refreshed=mount(fixture.before,saved);assert.equal(refreshed.el("task").hidden,true);refreshed.close();
});
test("unversioned notes and opaque legacy completion keys never receive proof signatures",async()=>{
  const a=mount(fixture.before);const note=a.answer();a.close();
  delete note.records[0].basis;delete note.records[0].edition;
  const key=fixture.before.groups[0][0].key;
  const b=mount(fixture.before,{"cnlaw.review.done":JSON.stringify([key])});
  assert.equal(b.el("task").hidden,false);
  await b.load(note.records,note.version);
  assert.equal(b.blank(),true);assert.equal(b.count(),0);
  assert.match(b.el("earlier").textContent,/Unknown/);b.close();
});
test("missing graph never restores a known note or upgrades an unknown answer",async()=>{
  const a=mount(fixture.before);const note=a.answer();const saved=a.storage();a.close();
  const b=mount(fixture.unknown,saved);assert.equal(b.el("task").hidden,false);
  await b.load(note.records,note.version);assert.equal(b.count(),0);assert.equal(b.blank(),true);
  const unknown=b.answer("Written without a graph");assert.equal(unknown.records[0].basis.state,"unknown");b.close();
  for(const data of [fixture.before,fixture.unknown]){
    const c=mount(data);await c.load(unknown.records,unknown.version);
    assert.equal(c.count(),0);assert.equal(c.blank(),true);assert.match(c.el("earlier").textContent,/Written without a graph/);c.close();
  }
});
test("unattributed proof roots and files cannot complete or transfer an opinion",async()=>{
  for(const field of ["theorems","files"]){
    const data=clone(fixture.before);
    data.groups[0][0].evidence[field].push("Other");
    const page=mount(data),note=page.answer("Unattributed proof");
    assert.equal(note.records[0].basis.state,"unknown");
    assert.equal(note.records[0].finished,false);
    assert.equal(page.count(),0);
    const saved=page.storage();page.close();
    const refreshed=mount(data,saved);assert.equal(refreshed.count(),0);refreshed.close();
    const good=mount(fixture.before);await good.load(note.records,note.version);
    assert.equal(good.count(),0);assert.match(good.el("earlier").textContent,/Unattributed proof/);good.close();
  }
  const split=clone(fixture.before),row=split.groups[0][0];
  row.evidence.extra=[{id:"extra",supportFile:row.proof,support:[row.theorems.pop()]}];
  const page=mount(split);assert.equal(page.answer().records[0].basis.state,"known");
  assert.equal(page.count(),1);page.close();
});
test("malformed or contradictory known metadata rejects receipts and imports without erasing history",async()=>{
  const a=mount(fixture.before),note=a.answer(),saved=a.storage();a.close();
  assert.deepEqual(Object.keys(note.records[0].basis).sort(),["edition","id","key","proof","state"]);
  const v=fixture.before.groups[0][0].proofVersion;
  const changes=[{schema:"old"},{schema:undefined},{state:"invalid"},{graphDigest:null},{digest:null},
    {observedDigest:undefined},{observedDigest:"e".repeat(64)},{gaps:["missing"]},{gaps:null},{gaps:undefined},{gaps:{}},
    {coverage:undefined},{coverage:null},{coverage:[]},
    ...["graph","files","sources"].flatMap(k=>[
      {coverage:{...v.coverage,[k]:"unverified"}},{coverage:{...v.coverage,[k]:undefined}}]),
    ...["digest","observedDigest","graphDigest"].flatMap(k=>[
      {[k]:"g".repeat(64)},{[k]:"A".repeat(64)},{[k]:v[k]+"\n"}]),
    {digest:v.digest+"\n",observedDigest:v.observedDigest+"\n"}];
  for(const change of changes){
    const data=clone(fixture.before);Object.assign(data.groups[0][0].proofVersion,change);
    const b=mount(data,saved);assert.equal(b.el("task").hidden,false,JSON.stringify(change));
    await b.load(note.records,note.version);assert.equal(b.blank(),true);assert.equal(b.count(),0);
    assert.match(b.el("earlier").textContent,/Original human comment/);
    const draft=b.answer("Unverified current note").records[0];
    assert.equal(draft.basis.state,"unknown");assert.equal(draft.basis.proof,null);assert.equal(draft.finished,false);
    assert.equal(b.storage()["cnlaw.review.proof-done/1"],saved["cnlaw.review.proof-done/1"]);b.close();
  }
  const restored=mount(fixture.before);await restored.load(note.records,note.version);
  assert.equal(restored.count(),1);assert.deepEqual(restored.export().records[0].basis,note.records[0].basis);restored.close();
});
test("same digest cannot cross a question id, evidence key, or corpus edition",async()=>{
  const a=mount(fixture.before);const note=a.answer();const saved=a.storage();a.close();
  for(const field of ["id","key","edition"]){
    const data=clone(fixture.before),row=data.groups[0][0];
    row[field]=field==="key"?"e".repeat(24):"other";
    if(field==="id")data.pilot=[row.id];
    if(field==="edition")data.edition=row.edition;
    const b=mount(data,saved);assert.equal(b.el("task").hidden,false,field);
    await b.load(note.records,note.version);assert.equal(b.count(),0,field);assert.equal(b.blank(),true,field);b.close();
  }
});
test("cross-edition history remains visible without relabelling and can be restored",async()=>{
  const a=mount(fixture.before);const note=a.answer();a.close();
  const data=clone(fixture.before);data.edition="new-edition";data.groups[0][0].edition="new-edition";
  const b=mount(data);await b.load(note.records,note.version);
  assert.match(b.el("earlier").textContent,/Original human comment/);
  assert.equal(b.count(),0);assert.equal(b.blank(),true);b.close();
  const c=mount(fixture.before);await c.load(note.records,note.version);assert.equal(c.count(),1);c.close();
});
test("nonproof workflow retains legacy completion and five-field preparation import",async()=>{
  const data=clone(fixture.before),row=data.groups[0][0];
  for(const field of ["proof","theorems","evidence","proofVersion"])delete row[field];
  const b=mount(data,{"cnlaw.review.done":JSON.stringify([row.key])});
  assert.equal(b.el("task").hidden,true);b.close();
  const c=mount(data);await c.load([{id:row.id,key:row.key,choice:"yes",reason:"Legacy plain note",finished:true}]);
  assert.equal(c.count(),1);assert.equal(c.el("why").value,"Legacy plain note");c.close();
});
test("default material page retains five-field imports for rows with proofs",async()=>{
  const data=clone(fixture.before);delete data.groups[0][0].proofVersion;
  const a=mount(data),note=a.answer();
  assert.equal(note.records[0].basis,undefined);
  const saved=a.storage();a.close();
  const b=mount(data,saved);assert.equal(b.el("task").hidden,true);b.close();
  const {id,key,choice,reason,finished}=note.records[0];
  const c=mount(data);await c.load([{id,key,choice,reason,finished}],note.version);assert.equal(c.count(),1);c.close();
});
test("invalid association, duplicate keys and duplicate records reject atomically",async()=>{
  const a=mount(fixture.before);const note=a.answer();a.close();
  const b=mount(fixture.before);await b.load(note.records,note.version);
  const bads=[note.records.concat(note.records),
    [{...note.records[0],basis:{...note.records[0].basis,id:"different"}}],
    [{...note.records[0],basis:{...note.records[0].basis,proof:"bad"}}],
    [{...note.records[0],basis:null}],
    [{...note.records[0],finished:1}],
    [{...note.records[0],reason:""}]];
  for(const records of bads){await b.load(records);assert.equal(b.el("why").value,"Original human comment");assert.equal(b.count(),1);}
  for(const raw of ['{"version":"review-2/edition","version":"review-2/edition","records":[]}',
    JSON.stringify(note).replace('"state":"known"','"state":"unknown","state":"known"'),
    JSON.stringify(note).replace('"key":','"\\u006bey":"bad","key":')]){
    await b.load([],undefined,raw);assert.match(b.el("message").textContent,/mismatch/);assert.equal(b.count(),1);
  }
  b.close();
});
test("historical records never enter public research prompt and dirty notes survive",async()=>{
  const a=mount(fixture.before);const note=a.answer("HISTORICAL_ONLY <em>text</em>");a.close();
  const b=mount(fixture.after);await b.load(note.records);
  assert.equal(b.el("earlier").querySelector("em"),null);
  await b.el("prepare").onclick();assert.equal(b.el("manualCopy").value.includes("HISTORICAL_ONLY"),false);
  b.el("why").value="Fresh unfinished";b.el("why").oninput();
  await b.load(note.records);assert.equal(b.el("why").value,"Fresh unfinished");b.close();
});
test("unknown drafts persist through explicit file export/import without completion or deleting old receipts",async()=>{
  const saved={"cnlaw.review.done":JSON.stringify([fixture.before.groups[0][0].key]),
    "cnlaw.review.proof-done/1":JSON.stringify([{id:"other",key:"e".repeat(24),edition:"old",state:"known",proof:"a".repeat(64)}])};
  const a=mount(fixture.unknown,saved);const note=a.answer("Durable unverified draft");
  assert.equal(note.records[0].finished,false);assert.equal(a.count(),0);
  const storage=a.storage();assert.equal(storage["cnlaw.review.done"],saved["cnlaw.review.done"]);
  assert.equal(storage["cnlaw.review.proof-done/1"],saved["cnlaw.review.proof-done/1"]);a.close();
  const b=mount(fixture.unknown,storage);
  assert.equal(b.el("task").hidden,false);assert.equal(b.blank(),true);assert.equal(b.count(),0);
  assert.equal(storage["cnlaw.review.unverified/2"],undefined);
  assert.equal(b.el("earlier"),null);
  await b.load(note.records,note.version);
  b.el("earlier").querySelector("summary").click();
  assert.equal(b.el("earlier").querySelector("details").open,true);
  assert.match(b.el("earlier").textContent,/Durable unverified draft/);b.close();
});
test("v2 legacy unfinished research remains available but never restores an old human answer or proof basis",async()=>{
  const row=fixture.before.groups[0][0];
  for(const oldAnswer of [{choice:"",reason:""},{choice:"yes",reason:"Earlier human draft"}]){
    const b=mount(fixture.before);
    await b.load([{id:row.id,key:row.key,...oldAnswer,preparation:"Legacy AI preparation",finished:false}]);
    assert.equal(b.el("materials").hidden,false);assert.equal(b.el("preparation").textContent,"Legacy AI preparation");
    assert.equal(b.blank(),true);assert.equal(b.count(),0);
    const note=b.export().records[0];assert.equal(note.basis,undefined);assert.equal(note.choice,"");
    assert.equal(note.reason,"");assert.equal(note.finished,false);b.close();
  }
});
test("v2 unknown-basis research can be used without silently clearing a prior receipt",async()=>{
  const a=mount(fixture.before);a.answer();const saved=a.storage();a.close();
  const row=fixture.before.groups[0][0],b=mount(fixture.before,saved,"#main");
  await b.load([{id:row.id,key:row.key,choice:"",reason:"",preparation:"Unknown research",finished:false,
    basis:{id:row.id,key:row.key,edition:row.edition,state:"unknown",proof:null}}]);
  assert.equal(b.el("materials").hidden,false);assert.equal(b.export().records[0].basis,undefined);
  assert.equal(b.storage()["cnlaw.review.proof-done/1"],saved["cnlaw.review.proof-done/1"]);b.close();
});
test("v2 closed questions retain read-only old opinions without restoring progress or formal state",async()=>{
  const a=mount(fixture.before);const note=a.answer("Closed question old opinion");a.close();
  const data=clone(fixture.before);data.groups[0][0].status="confirmed";
  const b=mount(data);await b.load(note.records,note.version);
  assert.equal(b.el("task").hidden,false);assert.equal(b.el("answerForm").hidden,true);assert.equal(b.count(),0);
  assert.match(b.el("earlierTitle").textContent,/Closed question/);
  b.el("earlier").querySelector("summary").click();assert.equal(b.el("earlier").querySelector("details").open,true);
  assert.match(b.el("earlier").textContent,/Closed question old opinion/);
  assert.equal(JSON.parse(b.el("review-data").textContent).groups[0][0].status,"confirmed");
  assert.equal(b.el("save").disabled,true);b.close();
});
test("v2 current and historical proof links use their retained public revision",async()=>{
  const data=clone(fixture.before),row=data.groups[0][0];
  row.proofSource={repository:"lean-cn-law/lean-cn-law",revision:"a".repeat(40)};
  const a=mount(data);
  assert.ok([...a.el("case").querySelectorAll("a")].some(x=>x.href.includes("/blob/"+"a".repeat(40)+"/")));
  const note=a.answer("Pinned old source");a.close();
  const next=clone(fixture.after);next.groups[0][0].proofSource={...row.proofSource,revision:"b".repeat(40)};
  const b=mount(next);await b.load(note.records,note.version);
  const hrefs=[...b.el("earlier").querySelectorAll("a")].map(x=>x.href);
  assert.ok(hrefs.some(x=>x.includes("/blob/"+"a".repeat(40)+"/")));
  assert.ok(hrefs.every(x=>!x.includes("/blob/main/")));b.close();
});

test("v3 typing never stores personal text or reads old plaintext drafts automatically",()=>{
  const row=fixture.unknown.groups[0][0];
  const legacy=[{id:row.id,key:row.key,edition:row.edition,choice:"yes",reason:"Old local private draft",finished:false,
    basis:{id:row.id,key:row.key,edition:row.edition,state:"unknown",proof:null}}];
  const saved={"cnlaw.review.unverified/2":JSON.stringify(legacy)};
  const a=mount(fixture.unknown,saved);
  assert.equal(a.reads.includes("cnlaw.review.unverified/2"),false);
  assert.equal(a.el("earlier"),null);
  a.el("why").value="Fresh private typing";a.el("why").oninput();
  assert.equal(a.reads.includes("cnlaw.review.unverified/2"),false);
  assert.equal(a.storage()["cnlaw.review.unverified/2"],saved["cnlaw.review.unverified/2"]);
  assert.match(a.el("case").textContent,/export|Export/);
  a.close();
});
test("v3 old local drafts require explicit read and can be explicitly cleared",()=>{
  const row=fixture.unknown.groups[0][0];
  const saved={"cnlaw.review.unverified/2":JSON.stringify([{id:row.id,key:row.key,edition:row.edition,
    choice:"yes",reason:"Explicit local history",finished:false,
    basis:{id:row.id,key:row.key,edition:row.edition,state:"unknown",proof:null}}])};
  const a=mount(fixture.unknown,saved);
  a.el("readStoredDrafts").click();
  assert.match(a.el("earlier").textContent,/Explicit local history/);
  assert.equal(a.blank(),true);assert.equal(a.count(),0);
  a.el("clearStoredDrafts").click();
  assert.equal(a.storage()["cnlaw.review.unverified/2"],undefined);
  a.close();
});
test("v3 alias and deleted primary ids are file-only history, never current questions",async()=>{
  const a=mount(fixture.before),note=a.answer("Retired primary opinion");a.close();
  for(const aliases of [["main"],[]]){
    const data=clone(fixture.before),row=data.groups[0][0];row.id="replacement";row.aliases=aliases;data.pilot=[row.id];
    const b=mount(data);await b.load(note.records,note.version);
    assert.match(b.el("fileHistory").textContent,/Retired primary opinion/);
    assert.match(b.el("fileHistory").textContent,/main/);
    b.el("fileHistory").querySelector("summary").click();
    assert.equal(b.el("fileHistory").querySelector("details").open,true);
    assert.equal(b.count(),0);assert.equal(b.blank(),true);
    assert.deepEqual([...b.el("history").options].map(x=>x.value),[""]);
    assert.equal(JSON.parse(b.el("review-data").textContent).groups.flat().length,1);
    assert.equal(b.el("save").disabled,true);b.close();
  }
});
test("v3 known AI preparation preserves an existing human answer and completion receipt",async()=>{
  const a=mount(fixture.before),note=a.answer("Already completed human opinion");
  const saved=a.storage(),research={...note.records[0],preparation:"Additional AI research",choice:"",reason:"",finished:false};
  await a.load([research],note.version);
  assert.equal(a.el("why").value,"Already completed human opinion");
  assert.equal(a.count(),1);
  assert.equal(a.storage()["cnlaw.review.proof-done/1"],saved["cnlaw.review.proof-done/1"]);
  assert.equal(a.export().records[0].finished,true);a.close();
});
test("v3 known AI preparation after refresh cannot erase a retained completion receipt",async()=>{
  const a=mount(fixture.before),note=a.answer();const saved=a.storage();a.close();
  const b=mount(fixture.before,saved,"#main");
  await b.load([{...note.records[0],preparation:"Additional research",choice:"",reason:"",finished:false}],note.version);
  assert.equal(b.storage()["cnlaw.review.proof-done/1"],saved["cnlaw.review.proof-done/1"]);
  assert.equal(b.el("why").value,"");assert.equal(b.export().records[0].finished,false);
  const again=mount(fixture.before,b.storage());assert.equal(again.el("task").hidden,true);
  b.close();again.close();
});
test("v3 mixed human import and preparation preserve unsaved human text and leave warning",async()=>{
  const data=clone(fixture.before),row=data.groups[0][0],second=clone(row);
  second.id="second";data.groups[0].push(second);
  const a=mount(data,{},"#main");
  a.el("why").value="Unsaved human draft";a.el("why").oninput();
  const basisFor=r=>({id:r.id,key:r.key,edition:r.edition,state:"known",proof:r.proofVersion.digest});
  await a.load([
    {id:second.id,key:second.key,choice:"yes",reason:"Imported second opinion",finished:true,basis:basisFor(second)},
    {id:row.id,key:row.key,choice:"",reason:"",preparation:"Additional AI research",finished:false,basis:basisFor(row)}]);
  a.el("next").click();
  assert.equal(a.el("why").value,"Unsaved human draft");
  assert.equal(a.el("preparation").textContent,"Additional AI research");
  const event=new a.w.Event("beforeunload",{cancelable:true});a.w.dispatchEvent(event);
  assert.equal(event.defaultPrevented,true);
  const exported=a.export();
  assert.equal(exported.records.find(x=>x.id===row.id).reason,"Unsaved human draft");
  assert.equal(exported.records.find(x=>x.id===second.id).finished,true);a.close();
});
test("v3 invalid and duplicate detached records reject the entire explicit import",async()=>{
  const a=mount(fixture.before),note=a.answer("Current human answer");
  const orphan={...note.records[0],id:"removed",basis:{...note.records[0].basis,id:"removed"}};
  for(const records of [[orphan,{...orphan}], [orphan,{...orphan,id:"other",finished:1}],
    [{...orphan,proofSource:{repository:"elsewhere/project",revision:"a".repeat(40)}}],
    [{...orphan,proofFiles:["../outside.lean"]}]]){
    await a.load(records,note.version);
    assert.match(a.el("message").textContent,/mismatch/);
    assert.equal(a.el("fileHistory").hidden,true);
    assert.equal(a.el("why").value,"Current human answer");assert.equal(a.count(),1);
  }
  a.close();
});
test("v4 same-version imports use current source and retain original revision only as unverified",async()=>{
  const old=clone(fixture.before);old.groups[0][0].proofSource={repository:"lean-cn-law/lean-cn-law",revision:"0".repeat(40)};
  const a=mount(old),note=a.answer("Source-associated human answer");a.close();
  for(const revision of ["b".repeat(40),null]){
    const data=clone(fixture.before);if(revision)data.groups[0][0].proofSource={...old.groups[0][0].proofSource,revision};
    const b=mount(data);await b.load(note.records,note.version);
    assert.equal(b.el("why").value,"Source-associated human answer");assert.equal(b.count(),1);
    assert.match(b.el("case").querySelector(".rv-source-claims").textContent,/Unverified source claims/);
    const record=b.export().records[0];
    assert.equal(record.proofSource?.revision,revision ?? undefined);
    assert.deepEqual(record.sourceClaims,[{repository:"lean-cn-law/lean-cn-law",revision:"0".repeat(40),files:note.records[0].proofFiles,status:"unverified"}]);
    assert.deepEqual(record.basis,note.records[0].basis);
    await b.load([record],note.version);
    assert.ok(b.export().records[0].sourceClaims.every(x=>x.status==="unverified"));
    assert.equal(b.export().records[0].proofSource?.revision,revision ?? undefined);b.close();
  }
});
test("v4 historical revision links are explicitly unverified and never restore a changed proof",async()=>{
  const old=clone(fixture.before);old.groups[0][0].proofSource={repository:"lean-cn-law/lean-cn-law",revision:"a".repeat(40)};
  const a=mount(old),note=a.answer("Historical source claim");a.close();
  const data=clone(fixture.after);data.groups[0][0].proofSource={...old.groups[0][0].proofSource,revision:"b".repeat(40)};
  const b=mount(data);await b.load(note.records,note.version);
  b.el("earlier").querySelector("summary").click();assert.equal(b.el("earlier").querySelector("details").open,true);
  assert.match(b.el("earlier").textContent,/Unverified source claims/);
  assert.ok([...b.el("earlier").querySelectorAll("a")].some(x=>x.href.includes("/blob/"+"a".repeat(40)+"/")));
  assert.equal(b.blank(),true);assert.equal(b.count(),0);assert.equal(b.el("save").disabled,true);b.close();
});
test("v4 malformed or self-verified source claims reject atomically",async()=>{
  const a=mount(fixture.before),note=a.answer("Keep current human opinion");
  const claim={repository:"lean-cn-law/lean-cn-law",revision:"a".repeat(40),files:["CnLaw/Fixture.lean"],status:"unverified"};
  for(const bad of [{...claim,status:"verified"},{...claim,revision:"main"},{...claim,files:["../elsewhere"]},{...claim,repository:"another/repo"}]){
    await a.load([{...note.records[0],reason:"Foreign replacement",sourceClaims:[bad]}],note.version);
    assert.match(a.el("message").textContent,/mismatch/);assert.equal(a.el("why").value,"Keep current human opinion");assert.equal(a.count(),1);
  }
  a.close();
});
test("v4 AI source claims enrich preparation without replacing a completed judgment",async()=>{
  const data=clone(fixture.before);data.groups[0][0].proofSource={repository:"lean-cn-law/lean-cn-law",revision:"b".repeat(40)};
  const a=mount(data),note=a.answer("Completed human answer"),saved=a.storage();
  await a.load([{...note.records[0],proofSource:{...note.records[0].proofSource,revision:"0".repeat(40)},
    choice:"",reason:"",finished:false,preparation:"Additional AI material"}],note.version);
  const record=a.export().records[0];
  assert.equal(record.reason,"Completed human answer");assert.equal(record.finished,true);
  assert.equal(record.proofSource.revision,"b".repeat(40));assert.equal(record.sourceClaims[0].revision,"0".repeat(40));
  assert.equal(record.sourceClaims[0].status,"unverified");
  assert.equal(a.storage()["cnlaw.review.proof-done/1"],saved["cnlaw.review.proof-done/1"]);a.close();
});

(async()=>{
  let passed=0,failed=0;
  const chosen=process.argv.includes("--counterexample-only")?cases.slice(0,1):
    process.argv.includes("--v4-counterexamples")?cases.filter(([name])=>name.startsWith("v4 ")):
    process.argv.includes("--v4-focused")?cases.filter(([name])=>name.startsWith("v4 ") ||
      name.startsWith("v3 known AI") || name.startsWith("v2 current and historical proof links") ||
      name.startsWith("nonproof workflow") || name.startsWith("invalid association")):
    process.argv.includes("--v3-counterexamples")?cases.filter(([name])=>name.startsWith("v3 ")):
    process.argv.includes("--v2-counterexamples")?cases.filter(([name])=>name.startsWith("v2 ")):cases;
  for(const [name,run] of chosen){
    try {await run();console.log("PASS "+name);passed++;}
    catch(error){console.error("FAIL "+name+": "+error.stack);failed++;}
  }
  console.log(JSON.stringify({mode:"jsdom simulation",passed,failed,skipped:0}));
  windows.forEach(w=>w.close());
  process.exitCode=failed?1:0;
})();
