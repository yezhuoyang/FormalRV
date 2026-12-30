// One compile: every printed pass of every stage, what each changed, the refusal if there is one, and the
// resource VM's verdict.
import {renderDiagnostics,renderResult,renderStepper,stepKeyForLayer} from '/explore/workbench.js';

export function main(root,{trace,step='source'}){
 root.insertAdjacentHTML('beforeend','<main><div class="stepper"></div><div class="diagnostics" hidden></div><section class="result"></section></main>');
 const [stepper,diagnostics,result]=root.querySelector('main').children;
 const state={key:step,diff:true};
 let markLine=null;
 const paint=()=>renderStepper(stepper,trace,state,{markLine,
  onSelect:key=>{state.key=key;markLine=null;paint();},
  onDiff:value=>{state.diff=value;paint();}});
 paint();
 renderDiagnostics(diagnostics,trace,{onJump:problem=>{state.key=stepKeyForLayer(trace,problem.layer);markLine=problem.line;paint();}});
 renderResult(result,trace);
}
