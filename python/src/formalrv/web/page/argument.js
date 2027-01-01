// A long proof: its theorems in the order of a textbook, the part of the program that each one is about, and a map of
// which rests on which. Statements and arrows are Lean's (`argument.py` reads its record); the formulas are for readers.
import { diagramHTML, wireDiagram } from "/diagram/view.js";
import { AI, ask, asking } from "./ask.js";
import { escapeHTML } from "./html.js";

const KEYWORDS =
  /\b(program|gadget|params|for|when|measure|if|else|ctrl|not|headfirst|prepare|frame|spec)\b/g;
const LAYERS = ["prog", "qppm", "qec", "sysprog"];
const [WIDE, HIGH, COLUMN, LINE] = [152, 58, 180, 70]; // a node of the map, and the steps from one to the next

export function main(root, state) {
  const page = document.createElement("main");
  page.tabIndex = -1;
  root.append(page);
  renderArgument(page, state);
}

export function renderArgument(
  page,
  { title, words, given, claim, parts, facts, open, units, summary, holds },
) {
  page.classList.add("pf", "rw", "ar");
  const state = { at: 0, view: "order", unit: null };
  const fact = (n) => facts[n - 1];
  const users = facts.map((one) =>
    facts.filter((other) => other.after.includes(one.number)).map((other) => other.number),
  );
  const start =
    facts
      .map((one) => one.place)
      .filter(Boolean)
      .find((place) => /^program/.test(units[place.layer][place.unit])) ??
    facts.find((one) => one.place)?.place;
  // All that a fact rests on, directly or through others.
  const below = (n) => {
    const found = new Set(),
      todo = [n];
    while (todo.length)
      for (const one of fact(todo.pop()).after)
        if (!found.has(one)) {
          found.add(one);
          todo.push(one);
        }
    return found;
  };

  const layers = LAYERS.filter((layer) => facts.some((one) => one.place?.layer === layer));

  // ── The program ────────────────────────────────────────────────────────
  const draw = () => {
    const place = (state.at && fact(state.at).place) || state.unit || start;
    if (!place) return;
    const own = state.at && fact(state.at).place,
      text = units[place.layer][place.unit],
      box = page.querySelector(".pf-drawing"),
      code = page.querySelector(".pf-text");
    const key = `${place.layer}\0${place.unit}`;
    if (box.dataset.key !== key) {
      box.dataset.key = key;
      state.unit = { ...place, lines: [] };
      box.innerHTML = diagramHTML(text, place.layer, { label: place.unit });
      wireDiagram(box, {
        text,
        layer: place.layer,
        redraw: () => {
          box.dataset.key = "";
          draw();
        },
      });
      code.innerHTML = `${text
        .split("\n")
        .map((line, i) =>
          line.trim()
            ? `<span class="pf-code" data-line="${i + 1}">${escapeHTML(line).replace(KEYWORDS, "<b>$1</b>")}</span>`
            : "",
        )
        .join("")}`;
    }
    for (const el of page.querySelectorAll("[data-layer]"))
      el.setAttribute("aria-pressed", el.dataset.layer === place.layer);
    const lines = new Set(own ? own.lines : []);
    for (const el of box.querySelectorAll(".dg-op,.dg-block")) {
      const from = +el.dataset.line,
        to = el.classList.contains("dg-block") ? from : +(el.dataset.end ?? from);
      el.classList.toggle(
        "is-lit",
        [...lines].some((n) => n >= from && n <= to),
      );
    }
    for (const el of code.querySelectorAll(".pf-code"))
      el.classList.toggle(
        "is-chosen",
        lines.has(+el.dataset.line) || Boolean(own && !lines.size && el.dataset.line === "1"),
      );
    page.querySelector(".rw-program").classList.toggle("is-aside", Boolean(state.at && !own));
  };

  // ── The facts ──────────────────────────────────────────────────────────
  const number = (n) =>
    `<button type="button" class="pf-ref" data-to="${n}" title="${escapeHTML(fact(n).name)}">${n}</button>`;
  const orderHTML = () =>
    parts
      .map(
        (part, p) =>
          `<h3 class="ar-part">${part.title}</h3>${part.words ? `<p class="ar-words">${part.words}</p>` : ""}${facts
            .filter((one) => one.part === p)
            .map(
              (one) =>
                `<div class="pf-line ar-fact" data-at="${one.number}" tabindex="0"><span class="pf-gutter"><span class="pf-number">${one.number}</span></span><span class="pf-body" style="--depth:0"><span class="ar-title">${one.title}</span>${one.shows}</span><span class="pf-reason">${one.after.length ? `<span class="pf-by">from</span> ${one.after.map(number).join(" ")}` : ""}</span>${one.comment ? `<span class="pf-words" style="--depth:0">${escapeHTML(one.comment)}</span>` : ""}</div>`,
            )
            .join("")}`,
      )
      .join("");
  const mapHTML = () => {
    // A theorem stands in the column before the first one that uses it, as high as the ones that use it; a result that
    // nothing uses stands after its last source, and theorems without any arrow stand below.
    const toEnd = [];
    const stepsLeft = (n) =>
      (toEnd[n] ??= users[n - 1].length ? 1 + Math.max(...users[n - 1].map(stepsLeft)) : 0);
    const joined = facts.filter((one) => one.after.length || users[one.number - 1].length),
      alone = facts.filter((one) => !joined.includes(one));
    const last = Math.max(...joined.map((one) => stepsLeft(one.number))),
      row = {},
      at = {};
    const end = joined.findLast((one) => one.after.length)?.number;
    for (const one of joined)
      if (!users[one.number - 1].length && one.number !== end)
        toEnd[one.number] = Math.min(...one.after.map(stepsLeft)) - 1;
    for (let steps = 0, free; steps <= last; steps++) {
      const wish = (n) =>
        users[n - 1].length
          ? users[n - 1].reduce((sum, user) => sum + row[user], 0) / users[n - 1].length
          : 0;
      const column = joined
        .map((one) => one.number)
        .filter((n) => toEnd[n] === steps)
        .sort((a, b) => wish(a) - wish(b) || a - b);
      free = 0;
      for (const n of column) {
        row[n] = Math.max(free, wish(n) - (column.length - 1) / 2);
        free = row[n] + 1;
        at[n] = [(last - steps) * COLUMN + 4, row[n] * LINE + 4];
      }
    }
    const below = Math.max(-1, ...Object.values(row)) + (joined.length ? 1.45 : 1);
    alone.forEach((one, i) => {
      row[one.number] = below + Math.floor(i / (last + 1));
      at[one.number] = [(i % (last + 1)) * COLUMN + 4, row[one.number] * LINE + 4];
    });
    const width = last * COLUMN + WIDE + 8,
      height = (Math.max(...Object.values(row)) + 1) * LINE;
    const arrows = facts
      .flatMap((one) =>
        one.after.map((from) => {
          const [x, y] = at[from],
            [u, v] = at[one.number],
            a = x + WIDE,
            b = y + HIGH / 2,
            d = v + HIGH / 2,
            bend = (u - a) / 2;
          return `<path d="M${a} ${b}C${a + bend} ${b} ${u - bend} ${d} ${u} ${d}" data-from="${from}" data-into="${one.number}"/>`;
        }),
      )
      .join("");
    const nodes = facts
      .map((one) => {
        const [x, y] = at[one.number];
        return `<foreignObject x="${x}" y="${y}" width="${WIDE}" height="${HIGH}"><div xmlns="http://www.w3.org/1999/xhtml" class="ar-node" data-at="${one.number}" data-part="${one.part}" tabindex="0"><span class="pf-number">${one.number}</span><span>${one.title}</span></div></foreignObject>`;
      })
      .join("");
    return `<p class="ar-words">An arrow means that the proof on the right uses the theorem on the left, as Lean's proof terms have it.</p><div class="ar-map"><svg viewBox="0 0 ${width} ${height}" style="--wide:${width}px" role="group" aria-label="Which theorem rests on which">${arrows}${alone.length && joined.length ? `<text x="5" y="${below * LINE - 9}">Used by no other theorem here</text>` : ""}${nodes}</svg></div>`;
  };
  const noteHTML = () => {
    if (!state.at)
      return `<h3>How to read it</h3><p>Each numbered line is a theorem of Lean. Its formula is written for a reader; click the line for the exact statement, the theorems it rests on, and the part of the program it is about.</p><p class="pf-hint">← and → go from one to the next.</p>${open.length ? `<h4>Not shown here</h4><ul class="ar-open">${open.map((one) => `<li>${one}</li>`).join("")}</ul>` : ""}${asking("Ask your AI agent about this proof")}`;
    const one = fact(state.at),
      used = users[state.at - 1],
      { statement, axioms } = one.record;
    return `<h3><span class="pf-number">${one.number}</span> ${one.title}</h3>
<div class="pf-schema">${one.shows}</div>${one.words ? `<p>${one.words}</p>` : ""}
${one.comment ? `<div class="pf-comment">${AI}<p>${escapeHTML(one.comment)}</p></div>` : ""}
<p class="pf-by">${one.after.length ? `Rests on ${one.after.map(number).join(" ")}. ` : "Rests on no other line here. "}${used.length ? `Used for ${used.map(number).join(" ")}.` : ""}</p>
<details class="pf-lean"><summary>What Lean checked: <code>${escapeHTML(one.theorem.split(".").at(-1))}</code></summary><pre>${escapeHTML(statement)}</pre><p class="pf-by">Axioms: ${axioms.map(escapeHTML).join(", ") || "none"}</p></details>
${one.link ? `<p class="pf-by"><a href="${escapeHTML(one.link)}" target="_blank" rel="noopener">The proof in Lean</a></p>` : ""}${asking("Ask your AI agent about this step")}`;
  };
  const choose = (n, { scroll = true } = {}) => {
    state.at = n;
    const rests = n ? below(n) : new Set();
    for (const el of page.querySelectorAll(".ar-body [data-at]")) {
      const own = +el.dataset.at;
      el.classList.toggle("is-chosen", own === n);
      el.classList.toggle("is-below", rests.has(own));
    }
    for (const el of page.querySelectorAll(".ar-map path"))
      el.classList.toggle("is-below", +el.dataset.into === n || rests.has(+el.dataset.into));
    page.querySelector(".ar-map")?.classList.toggle("has-choice", Boolean(n));
    page.querySelector(".pf-note").innerHTML = noteHTML();
    page.querySelector(".pf-walk output").textContent = n
      ? `${n} of ${facts.length}`
      : `${facts.length} theorems`;
    draw();
    const list = page.querySelector(".pf-proof"),
      line = list.querySelector(".is-chosen");
    if (scroll && line) {
      const a = line.getBoundingClientRect(),
        b = list.getBoundingClientRect(),
        map = line.closest(".ar-map");
      if (map) {
        const c = map.getBoundingClientRect();
        if (a.left < c.left || a.right > c.right) map.scrollLeft += a.left - c.left - c.width / 3;
      }
      if (a.top < b.top + 30) list.scrollTop += a.top - b.top - 60;
      else if (a.bottom > b.bottom) list.scrollTop += a.bottom - b.bottom + 60;
    }
  };
  const walk = (by) => {
    const next = state.at + by;
    if (next >= 0 && next <= facts.length) choose(next);
  };
  const paint = () => {
    page.innerHTML = `<header><h2 class="pf-title">${escapeHTML(title)} <span class="pf-holds">✓ ${escapeHTML(holds.replace(/ \(.*/, ""))}</span></h2><p class="pf-doc">${words}</p>
<div class="pf-statement"><div class="ar-given">${given.map((one) => `<div><span class="pf-given">Given </span>${one}</div>`).join("")}</div><div class="ar-claim"><span class="pf-given">Then </span>${claim}</div></div>
${summary ? `<div class="pf-comment pf-summary">${AI}<p>${escapeHTML(summary)}</p></div>` : ""}</header>
<div class="pf-tools"><span class="segment">${[
      ["order", "In order"],
      ["map", "As a map"],
    ]
      .map(
        ([key, name]) =>
          `<button type="button" data-view="${key}" aria-pressed="${key === state.view}">${name}</button>`,
      )
      .join(
        "",
      )}</span><span class="pf-walk"><button type="button" data-walk="-1" aria-label="Previous theorem">‹</button><button type="button" data-walk="1" aria-label="Next theorem">›</button><output></output></span></div>
${start ? `<section class="pf-program rw-program"><div class="ar-source"><div class="ar-layers segment">${layers.map((layer) => `<button type="button" data-layer="${layer}" title="The first theorem about the .${layer}">.${layer}</button>`).join("")}</div><div class="pf-text"></div></div><div class="rw-picture"><div class="pf-drawing"></div></div></section>` : ""}
<section class="pf-main ar-body${state.view === "map" ? " is-map" : ""}"><div class="pf-proof">${state.view === "map" ? mapHTML() : orderHTML()}</div><aside class="pf-note" aria-live="polite"></aside></section>`;
    choose(state.at);
  };
  page.onclick = (event) => {
    const button = event.target.closest("button");
    if (button) {
      const { walk: by, view, to, layer } = button.dataset;
      if ("ask" in button.dataset)
        ask(
          () => page.querySelector(".pf-ask"),
          state.at
            ? `Explain fact ${state.at} of the argument "${title}".`
            : `Explain the argument "${title}".`,
        );
      else if (by) walk(+by);
      else if (view) {
        state.view = view;
        paint();
      } else if (to) choose(+to);
      else if (layer) choose(facts.find((one) => one.place?.layer === layer).number);
      return;
    }
    const one = event.target.closest(".ar-body [data-at]");
    if (one) {
      choose(+one.dataset.at === state.at ? 0 : +one.dataset.at, { scroll: false });
      return;
    }
    // A line of the program leads to the first fact about it.
    const shape = event.target.closest(".dg-op,.pf-code"),
      place = state.unit;
    if (shape) {
      const about = facts.find(
        (one) =>
          one.place &&
          one.place.unit === place.unit &&
          one.place.layer === place.layer &&
          one.place.lines.includes(+shape.dataset.line),
      );
      if (about) choose(about.number);
    }
  };
  page.onkeydown = (event) => {
    const by = { ArrowRight: 1, ArrowDown: 1, ArrowLeft: -1, ArrowUp: -1 }[event.key];
    if (by) {
      event.preventDefault();
      walk(by);
    }
  };
  paint();
}
