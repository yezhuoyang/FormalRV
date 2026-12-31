// A proof of Lean: the program with its assertions or the derivation, in the notation of Hoare or of Dirac,
// with every step linked to the circuit, to the program text and to an explanation.
import { diagramHTML, wireDiagram } from "/diagram/view.js";
import { AI, ask, asking } from "./ask.js";
import { escapeHTML } from "./html.js";

const SHAPES = ".dg-op,.dg-block";
const KEYWORDS = /\b(program|params|for|when|measure|if|else|ctrl)\b/g;

export function main(
  root,
  {
    proofs,
    holds,
    summary = "",
    overview = [],
    lean = "",
    view = overview.length ? "overview" : "outline",
    style = "hoare",
  },
) {
  const page = document.createElement("main");
  page.className = "pf";
  root.append(page);
  const state = { at: 0, trail: [], view, style, chosen: null, pinned: null, open: new Set() };

  const number = (n) => (n ? `<span class="pf-number">${escapeHTML(n)}</span>` : "");
  const reasonHTML = (reason) => {
    if (!reason) return "";
    const facts = reason.facts
      .map(
        (n) =>
          `<button type="button" class="pf-ref" data-step="${escapeHTML(n)}">${escapeHTML(n)}</button>`,
      )
      .join(" ");
    if (reason.kind === "lean")
      return `<span class="pf-by">Lean${reason.theorems.length ? `: ${escapeHTML(reason.theorems.join(", "))}` : ""}</span>`;
    const name =
      reason.opens != null
        ? `<button type="button" class="pf-lemma" data-open="${reason.opens}">${escapeHTML(reason.text)} ›</button>`
        : `<span class="${reason.kind === "rule" ? "pf-rule" : "pf-by"}">${escapeHTML(reason.text)}</span>`;
    return `${name} ${facts}`;
  };
  const outlineHTML = (proof) => {
    const row = (
      line,
    ) => `<div class="pf-line is-${line.kind}"${line.number ? ` data-step="${escapeHTML(line.number)}" tabindex="0"` : ""}${line.source ? ` data-from="${line.source[0]}" data-to="${line.source[1]}"` : ""}>
<span class="pf-gutter">${number(line.number)}</span><span class="pf-body" style="--depth:${line.depth}">${line.kind === "program" && state.style === "dirac" ? '<span class="pf-arrow">↓</span>' : ""}${line[state.style]}</span><span class="pf-reason">${reasonHTML(line.reason)}</span>${line.note?.comment ? `<span class="pf-words" style="--depth:${line.depth}">${escapeHTML(line.note.comment)}</span>` : ""}</div>`;
    const steps = proof.lines.findIndex((line) => line.kind === "fact");
    const main = steps < 0 ? proof.lines : proof.lines.slice(0, steps),
      facts = steps < 0 ? [] : proof.lines.slice(steps);
    return `<div class="pf-lines">${main.map(row).join("")}</div>${facts.length ? `<h3 class="pf-heading">Facts that the steps need</h3><div class="pf-lines">${facts.map(row).join("")}</div>` : ""}`;
  };
  // Several steps as one, between the states that Lean's proof has there. A part opens into its steps.
  const overviewHTML = (proof) => {
    const held = (forms) =>
      `<div class="pf-line is-assertion"><span class="pf-gutter"></span><span class="pf-body" style="--depth:0">${forms[state.style]}</span></div>`;
    const inside = (part) => {
      const from = proof.lines.findIndex((line) => line.number === part.steps[0]),
        last = proof.lines.findIndex((line) => line.number === part.steps.at(-1));
      let to = last + 1;
      while (
        to < proof.lines.length &&
        !proof.lines[to].number &&
        proof.lines[to].kind !== "fact" &&
        (proof.lines[to].depth || proof.lines[to].kind === "program")
      )
        to++;
      return `<div class="pf-inside">${outlineHTML({ lines: proof.lines.slice(from, to) })}</div>`;
    };
    return `<div class="pf-lines">${held(overview[0].before)}${overview.map((part, at) => `<div class="pf-line is-part" data-step="${escapeHTML(part.number)}" tabindex="0"><span class="pf-gutter"></span><span class="pf-body" style="--depth:0"><span class="pf-title-part">${escapeHTML(part.title)}</span></span><span class="pf-reason"><button type="button" class="pf-lemma" data-part="${at}" aria-expanded="${state.open.has(at)}">step${part.steps.length > 1 ? "s" : ""} ${escapeHTML(part.number)} ${state.open.has(at) ? "▾" : "▸"}</button></span></div>${state.open.has(at) ? inside(part) : ""}${held(part.after)}`).join("")}</div>`;
  };
  const nodeHTML = (one, cut) => {
    const label =
      one.opens != null
        ? `<button type="button" class="pf-lemma" data-open="${one.opens}">${escapeHTML(one.rule)} ›</button>`
        : `<span class="${one.kind === "rule" ? "pf-rule" : "pf-by"}">${escapeHTML(one.rule)}</span>`;
    const premises = one.premises
      .map((p) => (cut && p.premises.length ? conclusionHTML(p) : nodeHTML(p)))
      .join("");
    return `<div class="pf-node"${one.number ? ` data-step="${escapeHTML(one.number)}" tabindex="0"` : ""}><div class="pf-premises">${premises}</div><div class="pf-bar"></div><div class="pf-label">${label}</div>${conclusionHTML(one)}</div>`;
  };
  const conclusionHTML = (one) =>
    `<div class="pf-conclusion">${number(one.number)}${one[state.style]}${one.side ? ` <span class="pf-side">${one.side}</span>` : ""}</div>`;
  // A derivation wider than the page becomes several: first those of the premises, then the last step.
  const layTree = (box, one) => {
    const figure = document.createElement("div");
    figure.className = "pf-tree";
    figure.innerHTML = nodeHTML(one);
    box.append(figure);
    if (figure.scrollWidth <= box.clientWidth || !one.premises.length) return;
    figure.remove();
    for (const premise of one.premises) if (premise.premises.length) layTree(box, premise);
    figure.innerHTML = nodeHTML(one, true);
    figure.classList.add("is-cut");
    box.append(figure);
  };
  const treeHTML = (proof) => {
    const names = proof.names
      .map(
        (one) =>
          `<div class="pf-where-row"><span>${one.name}</span><span>${one[state.style]}</span></div>`,
      )
      .join("");
    return `<div class="pf-trees"></div>${names ? `<h3 class="pf-heading">where</h3><div class="pf-where">${names}</div>` : ""}`;
  };
  const programHTML = (text) =>
    text
      .split("\n")
      .map((line, i) =>
        line.trim()
          ? `<span class="pf-code" data-line="${i + 1}">${escapeHTML(line).replace(KEYWORDS, "<b>$1</b>")}</span>`
          : "",
      )
      .join("");
  const noteHTML = (proof, line) => {
    if (!line?.note && line?.title == null)
      return `<p class="pf-hint">Point at a step of the proof, at a gate, or at a line of the program. The step, the gate and the line light up together, and the explanation appears here. The arrow keys go from step to step.</p>${asking("Ask your AI agent about this proof")}`;
    if (line.title != null)
      return `<h3>${number(line.number)} ${escapeHTML(line.title)}</h3>
<p>${line.steps.length > 1 ? "These steps" : "This step"} of the proof, seen as one. The states before and after are those of the proof in Lean; the title is the agent's.</p>
${line.steps
  .map((n) => proof.lines.find((one) => one.number === n))
  .map(
    (one) =>
      `<div class="pf-fact">${number(one.number)}${one[state.style]}${one.note?.comment ? `<div class="pf-comment"><p>${escapeHTML(one.note.comment)}</p></div>` : ""}</div>`,
  )
  .join("")}${asking("Ask your AI agent about this part")}`;
    const { note } = line;
    const schema = note.schema
      ? `<div class="pf-schema"><div class="pf-schema-premises">${note.schema.premises.map((p) => `<span>${p}</span>`).join("") || "&nbsp;"}</div><div class="pf-schema-bar"></div><div>${note.schema.conclusion}</div></div>`
      : "";
    const facts = (line.reason.facts ?? [])
      .map((n) => proof.lines.find((other) => other.number === n))
      .filter(Boolean);
    return `<h3>${number(line.number)} ${escapeHTML(note.title)}</h3>
${note.words ? `<p>${escapeHTML(note.words)}</p>` : ""}${schema}
${facts.length ? `<h4>Here</h4>${facts.map((f) => `<div class="pf-fact">${number(f.number)}${f[state.style]}</div>`).join("")}` : ""}
${note.comment ? `<div class="pf-comment">${AI}<p>${escapeHTML(note.comment)}</p></div>` : ""}
${note.theorems.length ? `<h4>${line.reason.kind === "lean" || line.reason.kind === "cases" ? "Lean uses" : "The theorem"}</h4>${note.theorems.map((t) => `<details class="pf-theorem"${note.theorems.length === 1 ? " open" : ""}><summary>${escapeHTML(t.name)}</summary>${t.doc ? `<p>${escapeHTML(t.doc)}</p>` : ""}${t.given ? `<div>${t.given}</div>` : ""}<div>${t.statement}</div></details>`).join("")}` : ""}
${note.lean ? `<details class="pf-lean"><summary>In Lean</summary><pre>${escapeHTML(note.lean)}</pre></details>` : ""}${asking("Ask your AI agent about this step")}`;
  };
  const question = () => {
    const proof = proofs[state.at],
      n = state.chosen;
    ask(
      () => page.querySelector(".pf-ask"),
      n
        ? `Explain step${/–/.test(n) ? "s" : ""} ${n} of the proof of ${proof.name}.`
        : `Explain the proof of ${proof.name}.`,
    );
  };

  let steps = [];
  const paint = () => {
    const proof = proofs[state.at];
    const parted = !state.trail.length && overview.length > 0;
    const shown = state.view === "overview" && !parted ? "outline" : state.view;
    steps =
      shown === "overview"
        ? [...overview, ...proof.lines.filter((line) => line.number)]
        : proof.lines.filter((line) => line.number);
    const views = [
      ...(parted ? [["overview", "Overview"]] : []),
      ["outline", "Step by step"],
      ["derivation", "Derivation"],
    ];
    const trail = [...state.trail, state.at]
      .map((at, i, all) =>
        i === all.length - 1
          ? `<b>${escapeHTML(proofs[at].name)}</b>`
          : `<button type="button" data-back="${i}">${escapeHTML(proofs[at].name)}</button> › `,
      )
      .join("");
    const option = (name, value, text) =>
      `<button type="button" data-${name}="${value}" aria-pressed="${(name === "view" ? shown : state[name]) === value}">${text}</button>`;
    page.innerHTML = `<header class="pf-head"><div class="pf-title"><span class="pf-kind">${state.trail.length ? "Lemma" : "Theorem"}</span> ${trail}<span class="pf-holds">${escapeHTML(holds)}</span></div>
${proof.doc ? `<p class="pf-doc">${escapeHTML(proof.doc)}</p>` : ""}<div class="pf-statement">${proof.given ? `<span class="pf-given">${proof.given}</span>` : ""}<span>${proof.statement[state.style]}</span></div>
${summary && !state.trail.length ? `<div class="pf-comment pf-summary">${AI}<p>${escapeHTML(summary)}</p></div>` : ""}</header>
<section class="pf-program"><div class="pf-drawing">${diagramHTML(proof.program, "prog", { label: proof.name })}</div><div class="pf-text">${programHTML(proof.program)}</div></section>
<div class="pf-tools"><span class="segment">${views.map(([value, text]) => option("view", value, text)).join("")}</span><span class="segment">${option("style", "hoare", "Hoare logic")}${option("style", "dirac", "Dirac notation")}</span>
<span class="pf-walk"><button type="button" data-walk="-1" aria-label="Previous step">‹</button><output></output><button type="button" data-walk="1" aria-label="Next step">›</button></span></div>
<section class="pf-main"><div class="pf-proof">${shown === "overview" ? overviewHTML(proof) : shown === "outline" ? outlineHTML(proof) : treeHTML(proof)}
${proof.notation.length ? `<details class="pf-notation"><summary>Notation, from the definitions in Lean</summary><div class="pf-where">${proof.notation.map(([sign, what]) => `<div class="pf-where-row"><span>${sign}</span><span>${what}</span></div>`).join("")}</div></details>` : ""}
${lean && !state.trail.length ? `<details class="pf-notation"><summary>The theorem in Lean</summary><pre>${escapeHTML(lean)}</pre></details>` : ""}</div>
<aside class="pf-note" aria-live="polite"></aside></section>`;
    if (shown === "derivation") layTree(page.querySelector(".pf-trees"), proof.tree);
    page.style.setProperty("--program", `${page.querySelector(".pf-program").offsetHeight}px`);
    wireDiagram(page.querySelector(".pf-drawing"), { text: proof.program, layer: "prog" });
    choose(
      state.pinned && steps.some((line) => line.number === state.pinned) ? state.pinned : null,
    );
  };

  // Light a step everywhere: its line, its place in the derivation, its gates and its program lines.
  const choose = (n, { scroll = false } = {}) => {
    state.chosen = n;
    const proof = proofs[state.at],
      line = steps.find((one) => one.number === n) ?? null;
    let source = line?.source ?? null;
    if (line && !source) {
      const owner = steps.find((one) => one.reason?.facts.includes(n));
      source = owner?.source ?? null;
    }
    for (const el of page.querySelectorAll("[data-step]:not(.pf-ref)"))
      el.classList.toggle("is-chosen", el.dataset.step === n);
    let shown = false;
    const within = (from, to) => source && from <= source[1] && to >= source[0];
    for (const el of page.querySelectorAll(".pf-code"))
      el.classList.toggle("is-chosen", Boolean(within(+el.dataset.line, +el.dataset.line)));
    for (const el of page.querySelectorAll(`.pf-drawing :is(${SHAPES})`)) {
      const from = +el.dataset.line,
        block = el.classList.contains("dg-block"),
        to = block ? from : +(el.dataset.end ?? from);
      const lit = Boolean(within(from, to));
      el.classList.toggle("is-lit", lit);
      if (lit && !shown) {
        shown = true;
        el.scrollIntoView({ block: "nearest", inline: "nearest" });
      }
    }
    page.querySelector(".pf-note").innerHTML = noteHTML(proof, line);
    const walked = walk.steps();
    const at = walked.findIndex((one) => one.number === n);
    page.querySelector(".pf-walk output").textContent =
      at < 0
        ? `${walked.length} ${walked[0]?.title != null ? "parts" : "steps"}`
        : `${at + 1} of ${walked.length}`;
    if (scroll) page.querySelector(".pf-proof .is-chosen")?.scrollIntoView({ block: "nearest" });
  };
  // The narrowest step whose program lines hold this one.
  const stepAt = (line) =>
    walk
      .steps()
      .filter((one) => one.source && one.source[0] <= line && line <= one.source[1])
      .sort((a, b) => a.source[1] - a.source[0] - (b.source[1] - b.source[0]))[0]?.number ?? null;
  const under = (target) => {
    const step = target.closest(".pf-proof [data-step]") ?? target.closest(".pf-note [data-step]");
    if (step) return step.dataset.step;
    const code = target.closest(".pf-code");
    if (code) return stepAt(+code.dataset.line);
    const shape = target.closest(SHAPES);
    if (shape?.closest(".pf-drawing")) return stepAt(+shape.dataset.line);
    return null;
  };
  const walk = (by) => {
    const all = walk.steps(),
      at = all.findIndex((one) => one.number === state.chosen);
    const next = all[Math.min(all.length - 1, Math.max(0, at + by))];
    if (next) {
      state.pinned = next.number;
      choose(next.number, { scroll: true });
    }
  };
  // The arrows go through the parts of an overview, else through the steps.
  walk.steps = () => (steps[0]?.title != null ? steps.filter((one) => one.title != null) : steps);

  page.addEventListener("pointerover", (event) => {
    const n = under(event.target);
    if (n && n !== state.chosen) choose(n);
  });
  page.addEventListener("focusin", (event) => {
    const n = under(event.target);
    if (n) choose(n);
  });
  page.addEventListener("click", (event) => {
    const button = event.target.closest("button");
    if (button?.dataset.open != null) {
      state.trail.push(state.at);
      state.at = +button.dataset.open;
      state.pinned = null;
      paint();
      return;
    }
    if (button?.dataset.back != null) {
      const i = +button.dataset.back;
      state.at = state.trail[i];
      state.trail = state.trail.slice(0, i);
      state.pinned = null;
      paint();
      return;
    }
    if (button && "ask" in button.dataset) {
      question();
      return;
    }
    if (button?.dataset.part != null) {
      const at = +button.dataset.part;
      state.open.has(at) ? state.open.delete(at) : state.open.add(at);
      paint();
      return;
    }
    if (button?.dataset.view) {
      state.view = button.dataset.view;
      state.pinned = null;
      paint();
      return;
    }
    if (button?.dataset.style) {
      state.style = button.dataset.style;
      paint();
      return;
    }
    if (button?.dataset.walk) {
      walk(+button.dataset.walk);
      return;
    }
    const n = under(event.target);
    if (n) {
      state.pinned = n;
      choose(n);
    }
  });
  page.addEventListener("keydown", (event) => {
    const by = { ArrowRight: 1, ArrowDown: 1, ArrowLeft: -1, ArrowUp: -1 }[event.key];
    if (by) {
      event.preventDefault();
      walk(by);
    }
  });
  paint();
  if (!page.hasAttribute("tabindex")) page.tabIndex = -1;
  // In a notebook cell, no taller than the proof needs.
  const frame = window.frameElement;
  if (frame)
    requestAnimationFrame(() => {
      frame.style.height = `${Math.min(1100, Math.max(420, page.scrollHeight + 4))}px`;
    });
}
