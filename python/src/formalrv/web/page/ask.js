// "Ask your AI agent": in a notebook, the question goes to the bar below it. Where there is none, it
// becomes a line for a cell.
import { escapeHTML } from "./html.js";

export const AI = '<span class="pf-ai">AI comment, not checked by Lean</span>';

/** The button, or nothing on a page of its own. */
export const asking = (text) =>
  window.parent === window
    ? ""
    : `<div class="pf-ask"><button type="button" data-ask>${text}</button></div>`;

/** Send `wish`; if no bar answers, `box()` shows the line to write. */
export const ask = (box, wish) => {
  let heard = false;
  const answer = (event) => {
    if (event.data?.formalrv === "asked") heard = true;
  };
  window.addEventListener("message", answer);
  window.parent.postMessage({ formalrv: "ask", wish }, "*");
  setTimeout(() => {
    window.removeEventListener("message", answer);
    const at = box();
    if (!heard && at)
      at.innerHTML = `<p>Write this in a cell of the notebook, after <code>%load_ext formalrv</code>:</p><pre>%ask ${escapeHTML(wish)}</pre>`;
  }, 400);
};
