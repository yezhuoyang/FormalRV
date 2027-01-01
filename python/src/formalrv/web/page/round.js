// One round of error correction with the channels of a hardware profile: a row for each qubit, a column for each time
// of the schedule. Squares are operations, discs are channels; the colour says why the channel is there and the size
// how likely it is. The circuit is the Stim text that `formalrv-noise` wrote (`noise.py` reads it).
import { escapeHTML } from "./html.js";
const ROW = 26,
  CELL = 23,
  TOP = 30,
  GAP = 9;
// The colour belongs to the origin, whatever is shown.
const ORIGINS = {
  idle: ["#257de0", "Waiting", "The qubit waits while others work."],
  gate: ["#f47230", "Gates", "The operation is not perfect."],
  route: ["#00b894", "Moving", "The qubit was moved to its partner."],
  measure: ["#f2a600", "Measuring", "The readout is not perfect."],
  spectator: [
    "#ee7fac",
    "Waiting for a readout or a reset",
    "The qubit waits while another one is measured or reset, which takes long.",
  ],
  reset: ["#008a17", "Resetting", "The fresh qubit may start in the wrong state."],
  busy: [
    "#6a4ce2",
    "During a slow operation",
    "The qubit takes part in an operation that takes long.",
  ],
  erase: ["#ec4647", "Losing the qubit", "The qubit is lost and replaced."],
};
const BOXES = {
  R: "|0⟩",
  RZ: "|0⟩",
  RX: "|+⟩",
  RY: "|i⟩",
  M: "M",
  MZ: "M",
  MX: "Mx",
  MY: "My",
  MR: "MR",
  MRX: "MR",
  S: "S",
  S_DAG: "S†",
  H: "H",
  X: "X",
  Y: "Y",
  Z: "Z",
  I: "I",
  SQRT_X: "√X",
};
const probability = (p) =>
  p >= 0.001 ? `${(100 * p).toPrecision(3).replace(/\.?0+$/, "")} %` : p.toExponential(2);
const amount = (n) => (n >= 0.001 ? n.toPrecision(3) : n.toExponential(1));

const channel = ({ name, values, probability: p }) => {
  if (name === "DEPOLARIZE1") return `X, Y or Z, each with probability ${probability(p / 3)}`;
  if (name === "DEPOLARIZE2")
    return `one of the 15 Pauli operators on both qubits, each with probability ${probability(p / 15)}`;
  if (name === "PAULI_CHANNEL_1")
    return ["X", "Y", "Z"]
      .map((axis, i) => `${axis} with probability ${probability(values[i])}`)
      .join(", ");
  if (/^M/.test(name)) return `the outcome is flipped with probability ${probability(p)}`;
  return `${name.replace(/_ERROR$/, "")} with probability ${probability(p)}`;
};

export function renderRound(root, { moments, summary, stim }) {
  const names = summary.stim_qubits,
    off = new Set();
  const marks = [],
    total = {};
  let x = 110,
    boxes = "",
    discs = "",
    bands = "",
    times = "";
  moments.forEach((moment, m) => {
    const next = names.map(() => 0);
    for (const item of moment.items)
      for (const wires of item.targets) {
        const low = Math.min(...wires),
          high = Math.max(...wires);
        let at = 0;
        for (let q = low; q <= high; q++) at = Math.max(at, next[q]);
        for (let q = low; q <= high; q++) next[q] = at + 1;
        const cx = x + GAP + at * CELL + CELL / 2,
          y = (q) => TOP + q * ROW + ROW / 2,
          gate = /^(C[XYZ]|[RM]|H|S|X$|Y$|Z$|I$|SQRT)/.test(item.name) && !/ERROR/.test(item.name);
        if (gate && wires.length === 2) {
          const [c, t] = wires.map(y);
          boxes += `<g><title>${item.name} ${wires.map((q) => escapeHTML(names[q])).join(", ")}</title><path d="M${cx} ${c}V${t}" class="nz-link"/><circle cx="${cx}" cy="${c}" r="3.4" class="nz-dot"/>${item.name === "CX" ? `<circle cx="${cx}" cy="${t}" r="7" class="nz-plus"/><path d="M${cx - 7} ${t}h14M${cx} ${t - 7}v14" class="nz-link"/>` : `<circle cx="${cx}" cy="${t}" r="3.4" class="nz-dot"/>`}</g>`;
        } else if (gate)
          boxes += `<g><title>${item.name} ${escapeHTML(names[wires[0]])}</title><rect x="${cx - 9.5}" y="${y(wires[0]) - 9}" width="19" height="18" rx="3" class="nz-box${/^M/.test(item.name) ? " is-read" : ""}"/><text x="${cx}" y="${y(wires[0]) + 3.5}">${BOXES[item.name] ?? item.name}</text></g>`;
        if (!item.origin || !item.probability) continue;
        const r = Math.min(8.5, Math.max(2.6, 2.6 + 1.75 * Math.log10(item.probability / 3e-5))),
          n = marks.push({ item, wires, time: moment.time }) - 1;
        const shift = gate ? 9 : 0;
        const disc = wires
          .map((q) => `<circle cx="${cx + shift}" cy="${y(q) - shift}" r="${r.toFixed(1)}"/>`)
          .join("");
        discs += `<g class="nz-disc" data-mark="${n}" data-origin="${item.origin}" fill="${ORIGINS[item.origin][0]}" tabindex="-1">${wires.length > 1 ? `<path d="M${cx} ${y(wires[0])}V${y(wires[1])}" stroke="${ORIGINS[item.origin][0]}"/>` : ""}${disc}</g>`;
        total[item.origin] ??= { marks: 0, faults: 0 };
        const sum = total[item.origin];
        sum.marks++;
        sum.faults += item.probability;
      }
    const width = GAP * 2 + Math.max(1, ...next) * CELL;
    if (m % 2)
      bands += `<rect x="${x}" y="${TOP - 4}" width="${width}" height="${names.length * ROW + 8}" class="nz-band"/>`;
    times += `<text x="${x + width / 2}" y="17">${moment.time.toLocaleString("en-US")}</text>`;
    x += width;
  });
  const height = TOP + names.length * ROW + 10,
    kinds = Object.keys(ORIGINS).filter((one) => total[one]),
    most = Math.max(...kinds.map((one) => total[one].faults));
  const all = kinds.reduce((sum, one) => sum + total[one].faults, 0);
  const wires = names
    .map((_, q) => `<path d="M108 ${TOP + q * ROW + ROW / 2}H${x}" class="nz-wire"/>`)
    .join("");
  const labels = names
    .map(
      (name, q) =>
        `<text x="102" y="${TOP + q * ROW + ROW / 2 + 4}" text-anchor="end"><title>${escapeHTML(name)}</title>${escapeHTML(name.split(" ")[0])}</text>`,
    )
    .join("");
  root.innerHTML = `<div class="nz-scroll"><svg class="nz-round" viewBox="0 0 ${x + 8} ${height}" width="${x + 8}" height="${height}" role="img" aria-label="One round of error correction with its noise"><text x="102" y="17" text-anchor="end">time, ns</text>${bands}${times}${wires}${labels}${boxes}${discs}</svg></div>
<section class="pf-main"><div class="pf-proof"><table class="nz-table"><thead><tr><th>Why</th><th>Channels</th><th>Faults expected in this circuit</th><th></th></tr></thead><tbody>${kinds.map((one) => `<tr><td><button type="button" class="nz-origin" data-origin="${one}" aria-pressed="true"><i style="background:${ORIGINS[one][0]}"></i>${ORIGINS[one][1]}</button></td><td>${total[one].marks}</td><td>${amount(total[one].faults)}</td><td><span class="nz-bar" style="width:${((100 * total[one].faults) / most).toFixed(1)}%"></span></td></tr>`).join("")}</tbody>
<tfoot><tr><td>All</td><td>${kinds.reduce((sum, one) => sum + total[one].marks, 0)}</td><td>${amount(all)}</td><td></td></tr></tfoot></table>
<details class="nz-stim"><summary>The same circuit in the language of Stim, ${stim.trim().split("\n").length} lines</summary><pre class="rw-code">${escapeHTML(stim)}</pre></details></div><aside class="pf-note" aria-live="polite"></aside></section>`;
  const note = root.querySelector(".pf-note"),
    hint = `<h3>One round of ${escapeHTML(summary.gadget)}</h3><p>The data qubits are prepared, ${summary.rounds === 1 ? "one round runs" : `${summary.rounds} rounds run`} at the times of the schedule, and the data qubits are read: ${summary.qubits} qubits, ${summary.duration_ns.toLocaleString("en-US")} ns. The profile <b>${escapeHTML(summary.profile)}</b> puts a channel after every operation and on every qubit that waits.</p><p>A coloured disc is a channel: its colour says why it is there, and its size how likely a fault is.</p><p class="pf-hint">Point at a disc to read it, click to keep it. The names in the table hide and show their discs.</p>`;
  let kept = null;
  const tell = (n) => {
    for (const el of root.querySelectorAll(".nz-disc"))
      el.classList.toggle("is-chosen", +el.dataset.mark === n);
    if (n == null) {
      note.innerHTML = hint;
      return;
    }
    const { item, wires, time } = marks[n],
      [color, title, words] = ORIGINS[item.origin];
    note.innerHTML = `<h3><i class="nz-swatch" style="background:${color}"></i>${title}</h3><p>${words}</p><p>At ${time.toLocaleString("en-US")} ns, on ${wires.map((q) => `<code>${escapeHTML(names[q].split(" ")[0])}</code>`).join(" and ")}: ${channel(item)}.</p><p class="pf-by">A fault here has probability ${probability(item.probability)}. All of this kind together are ${((100 * total[item.origin].faults) / all).toFixed(0)} % of the faults expected in this circuit.</p>`;
  };
  const over = (event) => event.target.closest?.(".nz-disc");
  root.onpointerover = (event) => {
    const el = over(event);
    if (el && kept == null) tell(+el.dataset.mark);
  };
  root.onclick = (event) => {
    const el = over(event),
      button = event.target.closest(".nz-origin");
    if (button) {
      const one = button.dataset.origin;
      off.has(one) ? off.delete(one) : off.add(one);
      button.setAttribute("aria-pressed", !off.has(one));
      for (const disc of root.querySelectorAll(`.nz-disc[data-origin="${one}"]`))
        disc.style.display = off.has(one) ? "none" : "";
    } else if (el || event.target.closest("svg")) {
      kept = el && +el.dataset.mark !== kept ? +el.dataset.mark : null;
      tell(kept);
    }
  };
  tell(null);
}
