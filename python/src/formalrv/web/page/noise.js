// The noise model of a compile: the program with a spark at every place that can fail, what a fault there does, and the
// success probability that is left. Places and effects come from the compiler's report (`noise.py` reads it).
import { diagramHTML, wireDiagram } from "/diagram/view.js";
import { AI, ask, asking } from "./ask.js";
import { renderRound } from "./round.js";
import { escapeHTML } from "./html.js";

const KEYWORDS =
  /\b(program|gadget|params|for|when|measure|if|else|ctrl|spec|requires|assumes|ensures|outcomes)\b/g;
const RATES = { logical: ["p", "L"], magic: ["p", "T"], idle: ["p", "I"] };
const COUNTED = {
  logical: "Logical measurements and |Y+⟩ states",
  magic: "|T⟩ and |CCZ⟩ states",
  idle: "Rounds of a block",
  synthesis: "Rotations of a small angle",
};
const SPARK = "M5 0L0 7.5h4L2.6 13L9 5H5L6.4 0Z";
const SHOWN = 400; // rows of the list
const sub = (a, b) => `<msub><mi>${a}</mi><mi>${b}</mi></msub>`;
const rate = (kind) => (kind === "synthesis" ? "<mi>q</mi>" : sub(...RATES[kind]));
const list = (words) =>
  words.length < 2 ? words.join("") : `${words.slice(0, -1).join(", ")} and ${words.at(-1)}`;
const code = (text) => `<code>${escapeHTML(text)}</code>`;

export function main(root, state) {
  const page = document.createElement("main");
  page.tabIndex = -1;
  root.append(page);
  renderNoise(page, state);
}

export function renderNoise(
  page,
  {
    name,
    layers,
    units,
    locations,
    blocks,
    most,
    rates,
    success,
    refused,
    theorems,
    summary,
    round,
    missing,
  },
) {
  page.classList.add("pf", "rw", "nz");
  const state = { view: "program", at: 0, trip: 0, fault: 0, line: null };
  const source = (layers.prog ?? "").split("\n");
  const lineOf = (place) => units[place.unit].lines[place.statement];
  const counts = { idle: blocks };
  for (const kind of ["logical", "magic"]) {
    const some = locations.filter((one) => one.kind === kind).map((one) => one.times);
    counts[kind] = some.includes(null) ? null : some.reduce((a, b) => a + b, 0);
  }
  const chosen = () => locations[state.at - 1] ?? null;
  const listed = () =>
    state.line == null ? locations : locations.filter((one) => one.source.includes(state.line));
  const faults = () => chosen()?.faults[state.trip]?.faults ?? [];

  // ── The drawing ────────────────────────────────────────────────────────
  const svg = (tag, attrs, inner = "") => {
    const el = document.createElementNS("http://www.w3.org/2000/svg", tag);
    for (const [key, value] of Object.entries(attrs)) el.setAttribute(key, value);
    el.innerHTML = inner;
    return el;
  };
  const draw = () => {
    const box = page.querySelector(".pf-drawing");
    box.innerHTML = diagramHTML(layers.qppm, "qppm", { label: name || "the program" });
    wireDiagram(box, { text: layers.qppm, layer: "qppm", redraw: draw });
    for (const one of locations) {
      const at = one.line != null && box.querySelector(`.dg-op[data-line="${one.line}"]`);
      if (!at) continue;
      const { x, y, width } = at.getBBox();
      at.append(
        svg("path", {
          d: SPARK,
          transform: `translate(${x + width - 3} ${y - 6})`,
          class: "nz-spark",
          "data-at": one.number,
        }),
      );
    }
    // Room at the right end of the wires for what a fault leaves there.
    for (const one of box.querySelectorAll("svg.dg")) {
      const [, , w, h] = one.getAttribute("viewBox").split(" ").map(Number),
        scale = one.getAttribute("width") / w;
      one.setAttribute("viewBox", `0 0 ${w + 44} ${h}`);
      one.dataset.w = w + 44;
      one.setAttribute("width", Math.round((w + 44) * scale));
      one.append(svg("g", { class: "nz-left", "data-x": w + 4 }));
    }
    mark();
  };
  const mark = () => {
    const box = page.querySelector(".pf-drawing"),
      one = chosen(),
      fault = faults()[state.fault];
    for (const el of box.querySelectorAll(".nz-spark"))
      el.classList.toggle("is-chosen", +el.dataset.at === state.at);
    const lines = new Set((fault?.events ?? []).map(lineOf)),
      lost = fault?.lost ? lineOf(fault.lost) : null;
    let first = null;
    for (const el of box.querySelectorAll(".dg-op")) {
      const n = +el.dataset.line;
      el.classList.toggle("is-lit", n === one?.line);
      el.classList.toggle("is-wrong", n !== one?.line && lines.has(n));
      el.classList.toggle("is-lost", n === lost);
      if (n === one?.line && !first) first = el;
    }
    const wrong = new Map([
      ...(fault?.wrong ?? []).map((record) => [record, "≠"]),
      ...(fault?.error ?? []).map((text) => [text.slice(2), text[0]]),
    ]);
    for (const group of box.querySelectorAll(".nz-left")) {
      group.replaceChildren();
      for (const label of group.closest("svg").querySelectorAll(".dg-label")) {
        const what = wrong.get(label.textContent.trim());
        if (!what) continue;
        const b = label.getBBox(),
          y = b.y + b.height / 2;
        group.append(
          svg(
            "g",
            {},
            `<rect x="${group.dataset.x}" y="${y - 8.5}" width="19" height="17" rx="3"/><text x="${+group.dataset.x + 9.5}" y="${y + 4}">${what}</text>`,
          ),
        );
      }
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
  };

  // ── The budget ─────────────────────────────────────────────────────────
  const digits = (value) =>
    value === 0
      ? "0"
      : value >= 1e-3 && value < 1e6
        ? String(+value.toPrecision(5))
        : value.toExponential(2).replace("e+", "e");
  const budgetHTML =
    () => `<table class="nz-table"><thead><tr><th>What can fail</th><th>How many</th><th>Rate</th><th>Share of <math><mi>L</mi></math></th></tr></thead><tbody>${Object.keys(
      RATES,
    )
      .map(
        (kind) =>
          `<tr data-kind="${kind}"><td>${COUNTED[kind]}</td><td>${counts[kind] == null ? "not counted" : `${kind === "idle" && most ? "at most " : ""}${counts[kind].toLocaleString("en-US")}`}</td><td><label><math>${rate(kind)}<mo>=</mo></math><input value="${rates[kind] && rates[kind] < 1e-3 ? rates[kind].toExponential() : rates[kind]}" data-rate="${kind}" aria-label="Rate of ${escapeHTML(COUNTED[kind])}" inputmode="decimal"></label></td><td><span class="nz-bar"></span></td></tr>`,
      )
      .join("")}</tbody></table>
<p class="pf-by">The rates are yours: the compiler does not know them. <label>Success probability without noise: <math><mi>b</mi><mo>=</mo></math> <input value="${success}" data-success aria-label="Success probability without noise" inputmode="decimal"></label></p>
<dl class="nz-bounds"></dl>`;
  const settle = () => {
    const part = {},
      bad = [];
    for (const input of page.querySelectorAll("[data-rate],[data-success]")) {
      const value = Number(input.value),
        own = "rate" in input.dataset,
        fine =
          input.value.trim() !== "" && value >= 0 && (own ? value < 1 : value > 0 && value <= 1);
      input.setAttribute("aria-invalid", !fine);
      if (!fine) {
        bad.push(input);
        continue;
      }
      if (own) rates[input.dataset.rate] = value;
      else success = value;
    }
    let loss = 0,
      budget = 0;
    for (const kind of Object.keys(RATES)) {
      const n = counts[kind] ?? 0,
        q = rates[kind];
      part[kind] = n * q;
      loss += n * q;
      budget += (n * q) / (1 - q);
    }
    for (const row of page.querySelectorAll("[data-kind]")) {
      const share = loss ? part[row.dataset.kind] / loss : 0;
      row.querySelector(".nz-bar").style.width = `${100 * share}%`;
      row.querySelector(".nz-bar").title = `${(100 * share).toFixed(1)} %`;
    }
    const bound = (words, math, value, theorem) =>
      `<div><dt>${words}</dt><dd><math>${math}</math> <b>${value}</b><span class="pf-by">A theorem of Lean: <code title="${theorem}">${theorem.split(".").at(-1)}</code></span></dd></div>`;
    const left = Math.exp(-budget) * success,
      open = ["logical", "magic", "idle"].filter((kind) => counts[kind] == null);
    page.querySelector(".nz-bounds").innerHTML = bad.length
      ? "<p>A rate is a number from 0 to 1, such as 1e-6.</p>"
      : bound(
          "Whatever the noise is",
          "<mi>Pr</mi><mo>≥</mo><mi>b</mi><mo>−</mo><mi>L</mi><mo>=</mo>",
          loss < success ? digits(success - loss) : "no bound: L is larger than b",
          theorems.sum,
        ) +
        bound(
          "If faults are independent",
          "<mi>Pr</mi><mo>≥</mo><msup><mi>e</mi><mrow><mo>−</mo><mi>Λ</mi></mrow></msup><mi>b</mi><mo>=</mo>",
          digits(left),
          theorems.independent,
        ) +
        bound(
          "Runs until the first success, on average",
          "<mo>≤</mo>",
          left > 0 ? digits(1 / left) : "more than 1e300",
          theorems.runs,
        ) +
        `<p class="pf-by"><math><mi>L</mi><mo>=</mo><mo>∑</mo><mi>q</mi><mo>=</mo></math> ${digits(loss)}, <math><mi>Λ</mi><mo>=</mo><mo>∑</mo><mi>q</mi><mo>/</mo><mo>(</mo><mn>1</mn><mo>−</mo><mi>q</mi><mo>)</mo><mo>=</mo></math> ${digits(budget)}.${open.length ? ` <b>Not in these sums:</b> ${list(open.map((kind) => COUNTED[kind].toLowerCase()))}, which were not counted.` : ""}${locations.some((one) => one.kind === "synthesis") ? " <b>Not in these sums:</b> the rotations of a small angle, whose word the compiler chooses later." : ""}</p>`;
  };

  // ── The list and the note ──────────────────────────────────────────────
  const harm = (one) => {
    const some = one.faults.flatMap((run) => run.faults);
    if (!some.length) return '<span class="pf-by">not followed</span>';
    const each = (words) =>
      [...new Set(words)].sort((a, b) => a.localeCompare(b, "en", { numeric: true }));
    const wrong = each(some.flatMap((fault) => fault.wrong)),
      error = each(some.flatMap((fault) => fault.error.map((text) => text.slice(2))));
    if (!wrong.length && !error.length)
      return some.some((fault) => fault.lost)
        ? '<span class="pf-by">not a Pauli error</span>'
        : '<span class="nz-fine">does no harm</span>';
    return [
      wrong.length ? `wrong ${wrong.map(code).join(" ")}` : "",
      error.length ? `error on ${error.map(code).join(" ")}` : "",
    ]
      .filter(Boolean)
      .join(", ");
  };
  const listHTML = () => {
    const shown = listed();
    let before = "",
      out = "";
    for (const one of shown.slice(0, SHOWN)) {
      const key = one.source.join();
      if (key !== before) {
        before = key;
        out += `<h3 class="pf-heading rw-stage">${one.source.length ? `Line ${one.source.join(", ")}: <code>${escapeHTML(source[one.source[0] - 1]?.trim())}</code>` : "Added by the compiler"}</h3>`;
      }
      out += `<div class="pf-line" data-at="${one.number}" tabindex="0"><span class="pf-gutter"><span class="pf-number">${one.number}</span></span><span class="pf-body" style="--depth:0">${one.what}${one.times !== 1 ? ` <span class="pf-by">${one.times == null ? "several times" : `${one.times.toLocaleString("en-US")} times`}</span>` : ""}</span><span class="nz-harm">${harm(one)}</span>${one.comment ? `<span class="pf-words" style="--depth:0">${escapeHTML(one.comment)}</span>` : ""}</div>`;
    }
    return `${state.line != null ? `<p class="rw-only">Only what line ${state.line} became. <button type="button" class="text-button" data-all>Show every place</button></p>` : ""}${out || '<p class="pf-hint">Nothing that this line became can fail.</p>'}${shown.length > SHOWN ? `<p class="rw-only">The first ${SHOWN} of ${shown.length.toLocaleString("en-US")} places. Choose a line of the program to see its own.</p>` : ""}`;
  };
  const eventHTML = (event) =>
    `<li>${event.record ? `${code(event.record)} reads the wrong value` : `the correction ${code(event.frame)} is wrong`}</li>`;
  const noteHTML = () => {
    const one = chosen();
    if (!one)
      return `<h3>Where the program can fail</h3><p>Every spark is a place where the hardware can fail: a logical measurement, or a state that is prepared. The operations between them only change the classical frame and cannot fail.</p><p>Choose a spark, then a fault. The drawing shows which later outcomes it makes wrong, in amber, and what is left at the end, in red.</p><p class="pf-hint">Click a line of the program to see only its places. ← and → go from place to place.</p>${refused ? `<p><b>The run was not followed:</b> ${escapeHTML(refused)}</p>` : ""}${asking("Ask your AI agent about this noise model")}`;
    const runs = one.faults,
      all = faults(),
      fault = all[state.fault],
      q = rate(one.kind);
    const what = {
      logical: /^\s*prepare/.test(layers.qppm.split("\n")[one.line - 1] ?? "")
        ? "A |Y+⟩ state"
        : "A logical measurement",
      magic: "A magic state",
      synthesis: "A rotation of a small angle",
    }[one.kind];
    return `<h3><span class="pf-number">${one.number}</span> ${what}</h3>
<div class="pf-schema"><div>${one.what}</div><div class="nz-channel"><math><mover><mi>Φ</mi><mo>~</mo></mover><mo>=</mo><mo>(</mo><mn>1</mn><mo>−</mo>${q}<mo>)</mo><mi>Φ</mi><mo>+</mo>${q}<mi>Ψ</mi></math></div></div>
<p>With probability <math><mn>1</mn><mo>−</mo>${q}</math> it does what it should, <math><mi>Φ</mi></math>. Otherwise it does something else, <math><mi>Ψ</mi></math>, and the bounds allow any <math><mi>Ψ</mi></math>.${one.charge ? ` It becomes a word of ${code(one.charge)} measurements and magic states.` : ""}</p>
${one.comment ? `<div class="pf-comment">${AI}<p>${escapeHTML(one.comment)}</p></div>` : ""}
${
  all.length
    ? `<h4>Put a fault here</h4>${
        runs.length > 1
          ? `<p><label>Run <select data-trip>${runs
              .map(
                (run, i) =>
                  `<option value="${i}"${i === state.trip ? " selected" : ""}>${escapeHTML(
                    Object.entries(run.trip)
                      .map(([key, value]) => `${key} = ${value}`)
                      .join(", ") || i + 1,
                  )}</option>`,
              )
              .join("")}</select></label></p>`
          : ""
      }
<div class="nz-faults">${all.map((one, i) => `<button type="button" data-fault="${i}" aria-pressed="${i === state.fault}">${/^[XYZ] /.test(one.what) ? `${one.what[0]} on ${escapeHTML(one.what.slice(2))}` : `${escapeHTML(one.what)} read wrongly`}</button>`).join("")}</div>
<h4>What is left at the end</h4><p>${[fault.lost ? `It was followed up to the grey step, where it stops being a Pauli error: ${escapeHTML(fault.lost.why)}. Up to there:` : "", fault.wrong.length ? `Wrong outcomes: <span class="nz-bad">${fault.wrong.map(code).join(" ")}</span>.` : "", fault.error.length ? `Error on the qubits: <span class="nz-bad">${fault.error.map(code).join(" ")}</span>.` : ""].filter(Boolean).join(" ") || `<span class="nz-fine">No harm.</span> Every outcome and every qubit of the program is as without the fault${fault.scratch.length ? "; only helpers that nobody reads again differ" : ""}.`}</p>
${fault.events.length ? `<h4>How it gets there</h4><ol class="nz-events">${fault.events.slice(0, 12).map(eventHTML).join("")}</ol>${fault.events.length > 12 ? `<p class="pf-by">and ${fault.events.length - 12} more</p>` : ""}` : ""}`
    : `<p class="pf-by">${one.line == null ? "" : "The effect of a fault here was not followed."}</p>`
}
${one.source.length ? `<p class="pf-by">From line${one.source.length > 1 ? "s" : ""} ${one.source.map((n) => `<button type="button" class="pf-ref" data-line="${n}">${n}</button>`).join(" ")}</p>` : ""}${asking("Ask your AI agent about this place")}`;
  };
  const note = () => {
    page.querySelector(".pf-note").innerHTML = noteHTML();
  };
  const choose = (n, { scroll = true } = {}) => {
    Object.assign(state, { at: n, trip: 0 });
    // Begin with a fault that does harm.
    state.fault = Math.max(
      0,
      faults().findIndex((fault) => fault.wrong.length || fault.error.length),
    );
    const all = listed(),
      rows = page.querySelector(".pf-proof"),
      one = chosen();
    for (const el of rows.querySelectorAll("[data-at]"))
      el.classList.toggle("is-chosen", +el.dataset.at === n);
    for (const el of page.querySelectorAll(".pf-code")) {
      const line = +el.dataset.line;
      el.classList.toggle("is-chosen", Boolean(one?.source.includes(line)));
      el.classList.toggle("is-followed", line === state.line);
    }
    page.querySelector(".pf-walk output").textContent = one
      ? `${all.indexOf(one) + 1} of ${all.length}`
      : `${all.length} places`;
    note();
    mark();
    const line = rows.querySelector(".is-chosen");
    if (scroll && line) {
      const a = line.getBoundingClientRect(),
        b = rows.getBoundingClientRect();
      if (a.top < b.top + 30) rows.scrollTop += a.top - b.top - 40;
      else if (a.bottom > b.bottom) rows.scrollTop += a.bottom - b.bottom + 60;
    }
  };
  const follow = (line) => {
    state.line = state.line === line ? null : line;
    page.querySelector(".pf-proof").innerHTML = listHTML();
    choose(state.line == null ? 0 : (listed()[0]?.number ?? 0));
  };
  const walk = (by) => {
    const all = listed(),
      at = all.findIndex((one) => one.number === state.at),
      next = all[at < 0 ? 0 : at + by];
    if (next) choose(next.number);
  };

  const paint = () => {
    const views =
      round || missing
        ? `<span class="segment">${[
            ["program", "The program"],
            ["round", "One round on the hardware"],
          ]
            .map(
              ([key, words]) =>
                `<button type="button" data-view="${key}" aria-pressed="${key === state.view}">${words}</button>`,
            )
            .join("")}</span>`
        : "";
    const whole = state.view === "program";
    page.innerHTML = `${summary ? `<div class="pf-comment pf-summary">${AI}<p>${escapeHTML(summary)}</p></div>` : ""}
<div class="pf-tools">${views}${whole ? '<span class="pf-walk"><button type="button" data-walk="-1" aria-label="Previous place">‹</button><button type="button" data-walk="1" aria-label="Next place">›</button><output></output></span>' : ""}</div>
${
  whole
    ? `<section class="pf-program rw-program"${layers.prog ? "" : " data-alone"}>${layers.prog ? `<div class="pf-text">${source.map((line, i) => (line.trim() ? `<span class="pf-code" data-line="${i + 1}">${escapeHTML(line).replace(KEYWORDS, "<b>$1</b>")}</span>` : "")).join("")}</div>` : ""}<div class="rw-picture"><div class="pf-drawing"></div></div></section>
<section class="pf-main"><div class="pf-proof">${listHTML()}</div><aside class="pf-note" aria-live="polite"></aside></section>
<section class="nz-budget"><h3>What the noise costs</h3>${budgetHTML()}</section>`
    : '<div class="nz-physical"></div>'
}`;
    if (whole) {
      draw();
      choose(state.at, { scroll: false });
      settle();
    } else if (round) renderRound(page.querySelector(".nz-physical"), round);
    else
      page.querySelector(".nz-physical").innerHTML =
        `<p class="pf-hint">There is no circuit for this program: ${escapeHTML(missing)}</p>`;
  };

  page.onclick = (event) => {
    const button = event.target.closest("button");
    if (button) {
      const { walk: by, view, line, fault } = button.dataset;
      if ("ask" in button.dataset) {
        ask(
          () => page.querySelector(".pf-ask"),
          state.at
            ? `Explain fault location ${state.at} of the noise model${name ? ` of ${name}` : ""}.`
            : `Explain the noise model${name ? ` of ${name}` : ""}.`,
        );
        return;
      }
      if ("all" in button.dataset) follow(state.line);
      else if (by) walk(+by);
      else if (view) {
        state.view = view;
        paint();
      } else if (line) follow(+line);
      else if (fault) {
        state.fault = +fault;
        note();
        mark();
      }
      return;
    }
    const one = event.target.closest("[data-at]");
    if (one) {
      choose(+one.dataset.at, { scroll: one.tagName === "path" });
      return;
    }
    const shape = event.target.closest(".dg-op"),
      own = shape && locations.find((some) => some.line === +shape.dataset.line);
    if (own) {
      choose(own.number);
      return;
    }
    const text = event.target.closest(".pf-code");
    if (text) follow(+text.dataset.line);
  };
  page.oninput = (event) => {
    if (event.target.matches("[data-rate],[data-success]")) settle();
  };
  page.onchange = (event) => {
    if (event.target.matches("[data-trip]")) {
      state.trip = +event.target.value;
      state.fault = 0;
      note();
      mark();
    }
  };
  page.onkeydown = (event) => {
    if (event.target.matches("input,select") || state.view !== "program") return;
    const by = { ArrowRight: 1, ArrowDown: 1, ArrowLeft: -1, ArrowUp: -1 }[event.key];
    if (by) {
      event.preventDefault();
      walk(by);
    }
  };
  paint();
}
