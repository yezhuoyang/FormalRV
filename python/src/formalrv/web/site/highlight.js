// FormalRV's keyword classes and colors come from docs/readme-figures/src/frvkit.tex.
// This is a display-only lexer: it preserves the source and never evaluates it.
const words = list => new Set(list.split(/\s+/));
const structure = words('gadget program spec for when if else ctrl every spans call code surface codes stab logX logZ merge extract decode split frame prepare measure alloc with checks using rounds on machine maintenance explicit basis count total requires assumes ensures outcomes resource within none Pr canonical_product commuting proved merged1 Surface discover read reproduce given in skip repeat let def theorem example by intro intros exact apply constructor cases induction with simp rfl have show fun namespace end import variable variables inductive structure where deriving Prop Type Nat forall set_option admit sorry return infer_instance simpa rw rfl assumption And True and Int Bool abbrev at of yield params arrays amps define use map witness headfirst uncompute ppmrot bound upper allocs merges ppms ppmrank extracts decodes magicT synthEps embedding toffoli clifford toffdepth width qubits runtime record meas gate cif prim embed ite seq forRange forRangeH forRangeDown cifPar cond condNot nop app measP frameP prepMagic ppmRot frameC parityC prepAutoCcz var lit add sub mul div pow mod idx ifLt tableMax recBand testBit isZero nonzero gen table List Option Pair none some nil cons false true');
const operations = words('H S CX CZ CCX X Z CNOT request_ancilla release_ancilla route decode_syndrome pauli_frame_update parity surfaceRound T Tdg Y Sdg Rz mz mx mppm rot inject frame_update run_factory consume_magic reserve route CNOT readout decode_syndrome_stream pauli_frame_update_table patch_maintain factory_supply premise burst_batch_magic wait clifford ppm rotate');
const registers = words('q c m anc ancilla data syndrome LogicData LogicalAncilla LogicDataMerged0 cb');
const fields = words('peak_qubits_upper_bound runtime_upper_bound_ns');
const escape = value => value.replace(/[&<>"']/g, character => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[character]));
const tokens = /#[^\n]*|--[^\n]*|\/\/[^\n]*|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|\/(?:[A-Za-z0-9_.{}-]+\/)*[A-Za-z0-9_.{}-]+|[A-Za-z_][A-Za-z_0-9]*|\d+(?:\.\d+)?(?:[eE][+-]?\d+)?/g;

// The class of one token, shared by the static highlighter below and the editor's language mode.
export function classify(token) {
  if (token.startsWith('#') || token.startsWith('//') || token.startsWith('--')) return 'comment';
  if (/^["'/]/.test(token)) return 'string';
  if (structure.has(token) || fields.has(token)) return 'keyword';
  if (operations.has(token)) return 'operation';
  if (registers.has(token) || /^q\d+$/.test(token)) return 'register';
  if (/^\d/.test(token)) return 'number';
  if (token === 'RESOURCE_VALIDATED') return 'success';
  return '';
}
export const tokenPattern = tokens;

export function highlight(source) {
  let cursor = 0, html = '';
  for (const match of String(source).matchAll(tokens)) {
    const token = match[0];
    html += escape(String(source).slice(cursor, match.index));
    const kind = classify(token);
    html += kind ? `<span class="tok-${kind}">${escape(token)}</span>` : escape(token);
    cursor = match.index + token.length;
  }
  return html + escape(String(source).slice(cursor));
}
