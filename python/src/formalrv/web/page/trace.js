// One compile: rule by rule where the compiler reported its steps, and pass by pass; then the refusal, if there is
// one, and the resource VM's verdict.
import {
  renderDiagnostics,
  renderResult,
  renderStepper,
  stepKeyForLayer,
} from "/explore/workbench.js";
import { renderRewriting } from "./rewriting.js";

export function main(root, { trace, rewriting = null, step = "source" }) {
  root.insertAdjacentHTML(
    "beforeend",
    `<main>${rewriting ? '<div class="trace-views"><span class="segment"><button type="button" data-view="rules">Rule by rule</button><button type="button" data-view="passes">Pass by pass</button></span></div><div class="rules" tabindex="-1"></div>' : ""}<div class="stepper"></div><div class="diagnostics" hidden></div><section class="result"></section></main>`,
  );
  const at = (name) => root.querySelector(`main>.${name}`);
  const state = { key: step, diff: true };
  let markLine = null;
  const paint = () =>
    renderStepper(at("stepper"), trace, state, {
      markLine,
      onSelect: (key) => {
        state.key = key;
        markLine = null;
        paint();
      },
      onDiff: (value) => {
        state.diff = value;
        paint();
      },
    });
  const see = (view) => {
    if (!rewriting) return;
    at("rules").hidden = view !== "rules";
    at("stepper").hidden = view === "rules";
    for (const button of root.querySelectorAll("[data-view]"))
      button.setAttribute("aria-pressed", button.dataset.view === view);
  };
  paint();
  if (rewriting) {
    renderRewriting(at("rules"), rewriting);
    at("trace-views").onclick = (event) => {
      const view = event.target.closest("[data-view]")?.dataset.view;
      if (view) see(view);
    };
    see("rules");
  }
  renderDiagnostics(at("diagnostics"), trace, {
    onJump: (problem) => {
      state.key = stepKeyForLayer(trace, problem.layer);
      markLine = problem.line;
      see("passes");
      paint();
    },
  });
  renderResult(at("result"), trace);
}
