// A compile as a chain of rewriting steps: the program before and after each rule, the rule, and the source line it
// goes back to. The steps come from the compiler's own report (`rewriting.py` reads it).
import { diagramHTML, wireDiagram } from "/diagram/view.js";
import { AI, ask, asking } from "./ask.js";
import { escapeHTML } from "./html.js";

const KEYWORDS =
  /\b(program|gadget|params|for|when|measure|if|else|ctrl|spec|requires|assumes|ensures|outcomes)\b/g;
const SHORT = {
  dictionary: "Rotations",
  merge: "Merging",
  select: "Measurements",
  qec: "Lattice surgery",
  sysprog: "System calls",
};
const PAUSE = 750; // between the two halves of a step, in ms

export function main(root, state) {
  const page = document.createElement("main");
  page.tabIndex = -1;
  root.append(page);
  renderRewriting(page, state);
}

export function renderRewriting(page, { layers, stages, rules, bodies, summary }) {
  page.classList.add("pf", "rw");
  const state = { body: 0, at: 0, half: "after", line: null, playing: null, turn: null };
  const lines = (layers.prog ?? layers.qppm).split("\n");
  const body = () => bodies[state.body];
  const listed = () =>
    state.line == null
      ? body().steps
      : body().steps.filter((step) => step.source.includes(state.line));
  const step = () => body().steps[state.at - 1] ?? null;

  // The program after the first `n` steps of the front end, as rows; every step replaces rows by rows.
  const history = new Map();
  const rowsAfter = (n) => {
    const key = `${state.body}:${n}`;
    if (!history.has(key)) {
      let rows = body().rows;
      if (n > 0) {
        rows = rowsAfter(n - 1);
        const one = body().steps[n - 1];
        if (!one.parts.length) {
          const gone = new Set(one.takes),
            at = rows.findIndex((row) => gone.has(row.id));
          rows = [
            ...rows.slice(0, at),
            ...one.gives,
            ...rows.slice(at).filter((row) => !gone.has(row.id)),
          ];
        }
      }
      history.set(key, rows);
    }
    return history.get(key);
  };
  // What a half of a step shows: a text, its layer, and the lines to light.
  const picture = (one, half) => {
    if (one?.parts.length) {
      const layer = half === "after" ? one.stage : one.stage === "qec" ? "qppm" : "qec",
        [from, to] = body().places[layer];
      const own = half === "after" ? "lower" : "upper";
      return {
        layer,
        text: layers[layer]
          .split("\n")
          .slice(from - 1, to)
          .join("\n"),
        lit: one.parts.map((part) => part[own].map((n) => n - from + 1)),
      };
    }
    const rows = rowsAfter(one ? (half === "after" ? one.number : one.number - 1) : 0),
      want = new Set(one ? (half === "after" ? one.gives.map((row) => row.id) : one.takes) : []);
    const text = [body().head, ...rows.map((row) => "  ".repeat(row.depth + 1) + row.text)].join(
      "\n",
    );
    return {
      layer: "qppm",
      text,
      lit: rows.flatMap((row, i) => (want.has(row.id) ? [[i + 2, i + 2]] : [])),
    };
  };
  const draw = () => {
    const { layer, text, lit } = picture(step(), state.half),
      box = page.querySelector(".pf-drawing");
    const key = `${layer}\0${text}`;
    if (box.dataset.key !== key) {
      const left = box.querySelector(".dg-scroll")?.scrollLeft ?? 0;
      box.dataset.key = key;
      box.innerHTML = diagramHTML(text, layer, { label: body().name || "the program" });
      wireDiagram(box, {
        text,
        layer,
        redraw: () => {
          box.dataset.key = "";
          draw();
        },
      });
      const scroll = box.querySelector(".dg-scroll");
      if (scroll) scroll.scrollLeft = left;
    }
    let first = null;
    for (const el of box.querySelectorAll(".dg-op,.dg-block")) {
      const from = +el.dataset.line,
        to = el.classList.contains("dg-block") ? from : +(el.dataset.end ?? from);
      const on = lit.some(([a, b]) => from <= b && to >= a);
      el.classList.toggle("is-lit", on);
      if (on && !first) first = el;
    }
    if (first) {
      const scroll = first.closest(".dg-scroll"),
        a = first.getBoundingClientRect(),
        b = box.getBoundingClientRect();
      if (scroll && (a.left < b.left + 60 || a.right > b.right - 60))
        scroll.scrollLeft += a.left - b.left - b.width / 3;
      if (a.top < b.top + 30 || a.bottom > b.bottom - 30)
        box.scrollTop += a.top - b.top - b.height / 3;
    }
    box.classList.toggle("is-before", state.half === "before");
    for (const button of page.querySelectorAll("[data-half]"))
      button.setAttribute("aria-pressed", button.dataset.half === state.half);
  };

  // ── The parts of the page ──────────────────────────────────────────────
  const lineHTML = (one) =>
    `<div class="pf-line" data-step="${one.number}" tabindex="0"><span class="pf-gutter"><span class="pf-number">${one.number}</span></span><span class="pf-body" style="--depth:0">${one.before}<span class="rw-to">⟶</span>${one.after}</span><span class="pf-reason"><span class="pf-rule">${escapeHTML(rules[one.rule].title)}</span></span>${one.comment ? `<span class="pf-words" style="--depth:0">${escapeHTML(one.comment)}</span>` : ""}</div>`;
  const listHTML = () => {
    const shown = listed();
    let stage = "",
      out = "";
    for (const one of shown) {
      if (one.stage !== stage) {
        stage = one.stage;
        out += `<h3 class="pf-heading rw-stage" id="rw-${stage}">${escapeHTML(stages[stage])}</h3>`;
      }
      out += lineHTML(one);
    }
    return `${state.line != null ? `<p class="rw-only">Only what line ${state.line} became. <button type="button" class="text-button" data-all>Show every step</button></p>` : ""}${out || '<p class="pf-hint">No step goes back to this line.</p>'}`;
  };
  const codeHTML = (one) => {
    if (!one.parts.length)
      return one.gives.length
        ? `<pre class="rw-code">${escapeHTML(one.gives.map((row) => "  ".repeat(row.depth) + row.text).join("\n"))}</pre>`
        : "";
    const layer = layers[one.stage].split("\n");
    return one.parts
      .map((part) => {
        const text = layer.slice(part.lower[0] - 1, part.lower[1]),
          margin = Math.min(...text.filter((line) => line.trim()).map((line) => line.search(/\S/)));
        return `<details class="rw-part"${one.parts.length === 1 ? " open" : ""}><summary>${part.what} <span class="pf-by">${escapeHTML(rules[part.rule].title)}, ${text.length} line${text.length > 1 ? "s" : ""}${part.start != null ? `, from ${part.start.toLocaleString("en-US")} ns` : ""}</span></summary>
<p>${escapeHTML(part.words)}</p><pre class="rw-code">${escapeHTML(text.map((line) => line.slice(margin)).join("\n"))}</pre></details>`;
      })
      .join("");
  };
  const noteHTML = () => {
    const one = step();
    if (!one)
      return `<h3>The program as written</h3><p>${escapeHTML(body().steps.length)} steps lead from here to the machine. The arrows, or the keys ← and →, go from step to step; ▶ plays them. Each step lights what it takes and then what it makes.</p><p class="pf-hint">Click a line of the program to see only what became of that line.</p>${asking("Ask your AI agent about this compilation")}`;
    const rule = rules[one.rule];
    return `<h3><span class="pf-number">${one.number}</span> ${escapeHTML(rule.title)}</h3>
<div class="pf-schema"><div>${one.before}</div><div class="rw-down">⟶</div><div>${one.after}</div></div>
<p>${escapeHTML(rule.words)}${one.words ? ` ${escapeHTML(one.words)}` : ""}</p>
${one.past.length ? `<p>The first commutes with what is between them: ${one.past.slice(0, 6).join(", ")}${one.past.length > 6 ? ` and ${one.past.length - 6} more` : ""}.</p>` : ""}
${one.comment ? `<div class="pf-comment">${AI}<p>${escapeHTML(one.comment)}</p></div>` : ""}
${one.source.length ? `<p class="pf-by">From line${one.source.length > 1 ? "s" : ""} ${one.source.map((n) => `<button type="button" class="pf-ref" data-line="${n}">${n}</button>`).join(" ")}</p>` : ""}
${codeHTML(one)}
${rule.theorem ? `<p class="pf-by rw-theorem">Proved in Lean: <code>${escapeHTML(rule.theorem.split(".").at(-1))}</code></p>` : ""}${asking("Ask your AI agent about this step")}`;
  };
  const paintList = () => {
    const list = page.querySelector(".pf-proof");
    list.innerHTML = listHTML();
    list.scrollTop = 0;
  };
  const mark = () => {
    const one = step(),
      all = listed();
    for (const el of page.querySelectorAll(".pf-proof [data-step]"))
      el.classList.toggle("is-chosen", +el.dataset.step === state.at);
    for (const el of page.querySelectorAll(".pf-code")) {
      const n = +el.dataset.line;
      el.classList.toggle("is-chosen", Boolean(one?.source.includes(n)));
      el.classList.toggle("is-followed", n === state.line);
    }
    for (const el of page.querySelectorAll("[data-stage]"))
      el.setAttribute("aria-current", el.dataset.stage === (one?.stage ?? "") ? "step" : "false");
    page.querySelector(".pf-note").innerHTML = noteHTML();
    page.querySelector(".pf-walk output").textContent = one
      ? `${all.indexOf(one) + 1} of ${all.length}`
      : `${all.length} steps`;
  };
  const choose = (n, { scroll = true } = {}) => {
    clearTimeout(state.turn);
    state.at = n;
    state.half = n ? "before" : "after";
    mark();
    draw();
    const list = page.querySelector(".pf-proof"),
      line = list.querySelector(".is-chosen");
    if (scroll && line) {
      const a = line.getBoundingClientRect(),
        b = list.getBoundingClientRect();
      if (a.top < b.top + 30) list.scrollTop += a.top - b.top - 40;
      else if (a.bottom > b.bottom) list.scrollTop += a.bottom - b.bottom + 60;
    }
    if (n)
      state.turn = setTimeout(() => {
        state.half = "after";
        draw();
      }, PAUSE);
  };
  const walk = (by) => {
    const all = listed(),
      at = all.findIndex((one) => one.number === state.at);
    if (at < 0 && by < 0) return false;
    const next = all[at + by];
    if (next) choose(next.number);
    else if (at + by < 0) choose(0);
    return Boolean(next);
  };
  const play = (on) => {
    clearInterval(state.playing);
    state.playing = on
      ? setInterval(() => {
          if (!walk(1)) play(false);
        }, PAUSE * 2.6)
      : null;
    const button = page.querySelector("[data-play]");
    button.textContent = on ? "❚❚" : "▶";
    button.setAttribute("aria-label", on ? "Pause" : "Play the steps");
  };
  const paint = () => {
    play.off?.();
    const counts = Object.keys(stages)
      .map((stage) => [stage, body().steps.filter((one) => one.stage === stage)])
      .filter(([, some]) => some.length);
    const names = bodies
      .map(
        (one, i) =>
          `<button type="button" data-body="${i}" aria-pressed="${i === state.body}">${escapeHTML(`${one.kind} ${one.name}`.trim())}</button>`,
      )
      .join("");
    page.innerHTML = `${summary ? `<div class="pf-comment pf-summary">${AI}<p>${escapeHTML(summary)}</p></div>` : ""}
<div class="pf-tools">${bodies.length > 1 ? `<span class="segment">${names}</span>` : ""}<span class="rw-stages">${counts.map(([stage, some]) => `<button type="button" data-stage="${stage}" data-first="${some[0].number}" title="${escapeHTML(stages[stage])}">${SHORT[stage]} <span>${some.length}</span></button>`).join("")}</span>
<span class="pf-walk"><button type="button" data-walk="-1" aria-label="Previous step">‹</button><button type="button" data-play aria-label="Play the steps">▶</button><button type="button" data-walk="1" aria-label="Next step">›</button><output></output></span></div>
<section class="pf-program rw-program"><div class="pf-text">${lines.map((line, i) => (line.trim() ? `<span class="pf-code" data-line="${i + 1}">${escapeHTML(line).replace(KEYWORDS, "<b>$1</b>")}</span>` : "")).join("")}</div>
<div class="rw-picture"><span class="segment rw-halves"><button type="button" data-half="before">Before</button><button type="button" data-half="after">After</button></span><div class="pf-drawing"></div></div></section>
<section class="pf-main"><div class="pf-proof"></div><aside class="pf-note" aria-live="polite"></aside></section>`;
    paintList();
    choose(state.at, { scroll: false });
  };

  page.onclick = (event) => {
    const button = event.target.closest("button");
    if (button) {
      const { walk: by, half, stage, first, body: other, line } = button.dataset;
      if ("ask" in button.dataset) {
        ask(
          () => page.querySelector(".pf-ask"),
          state.at
            ? `Explain step ${state.at} of the compilation${body().name ? ` of ${body().name}` : ""}.`
            : "Explain how this program was compiled.",
        );
        return;
      }
      if ("play" in button.dataset) {
        play(!state.playing);
        return;
      }
      if ("all" in button.dataset) {
        state.line = null;
        paintList();
        mark();
        return;
      }
      if (by) {
        play(false);
        walk(+by);
        return;
      }
      if (half) {
        clearTimeout(state.turn);
        state.half = half;
        draw();
        return;
      }
      if (stage) {
        play(false);
        state.line = null;
        paintList();
        choose(+first);
        return;
      }
      if (other != null) {
        play(false);
        state.body = +other;
        state.at = 0;
        state.line = null;
        paint();
        return;
      }
      if (line) {
        follow(+line);
        return;
      }
      return;
    }
    const one = event.target.closest("[data-step]");
    if (one) {
      play(false);
      choose(+one.dataset.step, { scroll: false });
      return;
    }
    const code = event.target.closest(".pf-code");
    if (code) {
      play(false);
      follow(+code.dataset.line);
    }
  };
  // Only the steps of one source line; the line may belong to another body.
  const follow = (line) => {
    const owner = bodies.findIndex((one) => one.steps.some((some) => some.source.includes(line)));
    if (owner >= 0 && !body().steps.some((one) => one.source.includes(line))) {
      state.body = owner;
      state.at = 0;
      state.line = line;
      paint();
    } else {
      state.line = state.line === line ? null : line;
      paintList();
    }
    const first = listed()[0];
    choose(first ? first.number : 0);
  };
  page.onkeydown = (event) => {
    const by = { ArrowRight: 1, ArrowDown: 1, ArrowLeft: -1, ArrowUp: -1 }[event.key];
    if (by) {
      event.preventDefault();
      play(false);
      walk(by);
    }
  };
  paint();
}
