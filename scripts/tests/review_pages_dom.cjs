const fs=require('node:fs');
const {JSDOM}=require('jsdom');
const dom=new JSDOM(fs.readFileSync(process.argv[2],'utf8'),{url:'https://fixture.invalid/pilot.html',runScripts:'dangerously',pretendToBeVisual:true,beforeParse(w){
  w.scrollTo=()=>{};w.HTMLElement.prototype.scrollIntoView=()=>{};
  w.URL.createObjectURL=()=> 'blob:fixture';w.URL.revokeObjectURL=()=>{};
}});
setTimeout(()=>{const body=dom.window.document.body;const success=body.textContent==='passed';
  process.stdout.write(success?'passed\n':body.textContent.slice(-2000)+'\n');
  dom.window.close();process.exitCode=success?0:1;},100);
