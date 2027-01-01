// One program: its drawing and its text, with shapes and lines linked.
import { renderProgram } from "/explore/workbench.js";

export function main(root, { text, layer }) {
  const view = document.createElement("main");
  root.append(view);
  renderProgram(view, text, layer, { title: "Program", note: "" });
  // In a notebook cell, no taller than the program needs.
  const frame = window.frameElement;
  if (!frame) return;
  view.classList.add("is-natural");
  if (view.offsetHeight < frame.clientHeight) frame.style.height = `${view.offsetHeight + 2}px`;
  else view.classList.remove("is-natural");
}
