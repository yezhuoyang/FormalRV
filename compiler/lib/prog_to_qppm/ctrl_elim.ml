(** CONTROL ELIMINATION — the OCaml port of [FormalRV/Descent/CtrlGadget.lean].

    [!!!] WHY THIS FILE EXISTS.  [Pass_dict.run] refuses [CCtrl] over anything
      but [Rz] ("a quantum control over anything but `Rz` has no PPM image"), and
      that refusal was correct but terminal: [Shor.prog:139] wraps its whole
      modexp stage in [ctrl j:], so `qppmc progc Shor` refused, and the
      [Shor.qppm] on disk could not have been produced by this compiler.  It was
      produced by the LEAN emitter, which owns this pass.  This module is the same
      pass, so the OCaml compiler can produce the artifact itself.

    NOTHING IN THE FOUR LANGUAGES IS TOUCHED.  This is a [circ -> circ] rewrite
      plus new [gadget_decl]s; [Gexpr], [Prog]'s types, [Qppm_ast], [Qec_ast] and
      [Sys_ast] are read, never changed.  The output is ordinary QParam: gates,
      calls and gadget definitions the existing emitter already accepts.  A
      controlled twin is a call to [!ctl!g], exactly as a reversed call is a call
      to [!rev!g] ([Prog.rev_prefix]) — the direction rides on the NAME.

    THE INVARIANT IS [ctrl_ppm_ready], NOT "control-free".  [ctrl _ (Rz _ _)] is a
      controlled PHASE and IS a PPM primitive (three Z-rotations, no ancilla, no
      Toffoli), so it is deliberately left standing. *)

open Gexpr
open Prog

(* ── §1.  NAMES.  [!ctl!g] is the controlled twin of [g]. ─────────────────── *)

let ctl_prefix = "!ctl!"
let ctl_name (n : string) : string = ctl_prefix ^ n

let is_ctl (n : string) : bool =
  String.length n >= String.length ctl_prefix
  && String.sub n 0 (String.length ctl_prefix) = ctl_prefix

(** The two extra parameters a controlled twin takes, appended to the callee's own. *)
let cw_param = "__cw"

let anc_param = "__anc"

(* ── §2.  THE SLOT TABLE. ──────────────────────────────────────────────────

   IT CANNOT BE A FORMULA OFF THE DECLARED WIDTHS, and `FormalRV/Descent/CtrlGadget.lean` says
     why: a `.prog`'s `[q: …]` is a conservative bound and the bounds do not nest —
     `modMulInPlace[q: 4*bits+3]` is placed at `@ shift(bits)` inside
     `modMulMCP[q: 4*bits+3]`, and `bits + (4*bits+3) > 4*bits+3`.  So a slot is
     chosen per gadget against the band that gadget's own `assumes`/`ensures` names.
     These two rows are `shSlots` (`Audit/Textbook/CtrlDescend.lean:50`) verbatim. *)

type ctl_slots = { cw : gexpr; anc : gexpr }

let bits_e = Var "bits"

let slots (n : string) : ctl_slots =
  if n = "modMulInPlace" then
    { cw = Add (Mul (Lit 3, bits_e), Lit 3); anc = Add (Mul (Lit 3, bits_e), Lit 4) }
  else { cw = Add (Mul (Lit 4, bits_e), Lit 5); anc = Add (Mul (Lit 4, bits_e), Lit 6) }

(** The OUTER scratch wire (`shAnc`, `FormalRV/Audit/Textbook/Semantic/Composition/CtrlDescend.lean`).  One wire, not a supply
    indexed by nesting depth: nested control is refused outright, so there is only
    ever one layer to serve. *)
let outer_anc : gexpr = Add (Add (Var "m", Mul (Lit 4, bits_e)), Lit 7)

(* ── §3.  THE GATE SPELLINGS THE CONTROLLED HADAMARD NEEDS. ────────────────

   `Rz q k` IS THE *NEGATIVE* STANDARD ROTATION (`Circ` in `FormalRV/QParam/GateLang/CircAndGadgets.lean`): it puts
     `exp(-i·π/2^k)` on |1>, so `Rz q 0` is `Z`, `Rz q 1` is `S†`, `Rz q 2` is `T†`.
     The POSITIVE gates are composites.  Getting this backwards conjugates by
     `Ry(-π/4)` instead of `Ry(π/4)` — still unitary, still type-correct, and it
     produces `(Z-X)/√2` instead of `H`. *)

let s_gate_c (q : gexpr) : circ = CSeq (CRz (q, Lit 0), CRz (q, Lit 1))

let ry_pos_c (q : gexpr) : circ =
  (* `Ry(+π/4)` as `S† · H · T · H · S`; `T = Z·S†·T†`. *)
  let t_gate_c = CSeq (CSeq (CRz (q, Lit 0), CRz (q, Lit 1)), CRz (q, Lit 2)) in
  CSeq (CSeq (CSeq (CSeq (CRz (q, Lit 1), CH q), t_gate_c), CH q), s_gate_c q)

let ry_neg_c (q : gexpr) : circ =
  (* `Ry(−π/4)` as `S† · H · T† · H · S`. *)
  CSeq (CSeq (CSeq (CSeq (CRz (q, Lit 1), CH q), CRz (q, Lit 2)), CH q), s_gate_c q)

(** CONTROLLED HADAMARD, `CH = (I⊗U)·CZ·(I⊗U†)` with `U ∝ Ry(π/4)`, since
    `Ry(π/4)·Z·Ry(−π/4) = (Z+X)/√2 = H`.  The middle factor is a controlled PHASE,
    which the emitter takes natively — so a controlled `H` costs no ancilla and no
    Toffoli, only the two `T`-type rotations inside the two `Ry`s. *)
let ctrl_h (cw : gexpr) (q : gexpr) : circ =
  CSeq (CSeq (ry_neg_c q, CCtrl (cw, CRz (q, Lit 0))), ry_pos_c q)

(* ── §4.  MAP RECOGNISERS. ────────────────────────────────────────────────── *)

let is_id (m : mapx) : bool = m = map_id

(** The offset a shift map contributes, if it is one.  THE ARM ORDER IS
    `eventsIn`'s: `#i + e` is tried before `e + #i`, so a map that mentions `#i` on
    both sides resolves the same way in both places. *)
let shift_offset_of (m : mapx) : gexpr option =
  match m with
  | MGen (Add (Var v, e)) ->
      if v = idx_var then Some e
      else ( match e with Var w when w = idx_var -> Some (Var v) | _ -> None )
  | MGen (Add (e, Var v)) -> if v = idx_var then Some e else None
  | _ -> None

(* ── §5.  THE BODY RULE — `ctrlOneG`. ─────────────────────────────────────── *)

let rec ctrl_one (anc : gexpr) (cw : gexpr) (c : circ) : circ option =
  match c with
  | CSkip -> Some CSkip
  | CX_ q -> Some (CCXg (cw, q))
  | CCXg (a, b) -> Some (CCCX (cw, a, b))
  | CCCX (a, b, t) ->
      (* three Toffolis through the scratch wire *)
      Some (CSeq (CSeq (CCCX (cw, a, anc), CCCX (anc, b, t)), CCCX (cw, a, anc)))
  | CSeq (p, q) -> (
      match (ctrl_one anc cw p, ctrl_one anc cw q) with
      | Some p', Some q' -> Some (CSeq (p', q'))
      | _ -> None)
  | CIte (pr, x, y) -> (
      match (ctrl_one anc cw x, ctrl_one anc cw y) with
      | Some x', Some y' -> Some (CIte (pr, x', y'))
      | _ -> None)
  | CForRange (v, lo, hi, b) -> (
      match ctrl_one anc cw b with Some b' -> Some (CForRange (v, lo, hi, b')) | None -> None)
  | CForRangeH (v, lo, hi, b) -> (
      match ctrl_one anc cw b with Some b' -> Some (CForRangeH (v, lo, hi, b')) | None -> None)
  | CForRangeDown (v, hi, b) -> (
      match ctrl_one anc cw b with Some b' -> Some (CForRangeDown (v, hi, b')) | None -> None)
  (* CITE THE TWIN.  `cw`/`anc` are appended as WIRE arguments in the CALLEE's own
     frame, so an identity placement passes them straight through. *)
  | CCall (n, args, m) ->
      if is_id m then Some (CCall (ctl_name n, args @ [ cw; anc ], m))
      else (
        (* A CALL PLACED BY `@ shift(o)`: `s.cw`/`s.anc` are LOCAL to the window,
           so the control is CNOT-copied to the OUTER absolute address `o + s.cw`
           and the map places the twin's arguments along with its body. *)
        match shift_offset_of m with
        | Some o ->
            let s = slots n in
            Some
              (CSeq
                 ( CSeq
                     ( CCXg (cw, Add (o, s.cw)),
                       CCall (ctl_name n, args @ [ s.cw; s.anc ], m) ),
                   CCXg (cw, Add (o, s.cw)) ))
        | None -> None)
  (* COPY THE CONTROL ACROSS THE WINDOW, written at the outer absolute address. *)
  | CEmbed (o, CCall (n, args, m)) when is_id m ->
      let s = slots n in
      Some
        (CSeq
           ( CSeq
               ( CCXg (cw, Add (o, s.cw)),
                 CEmbed (o, CCall (ctl_name n, args @ [ s.cw; s.anc ], m)) ),
             CCXg (cw, Add (o, s.cw)) ))
  (* A CONTROLLED PHASE IS ALREADY A PPM PRIMITIVE — not eliminated. *)
  | CRz (q, k) -> Some (CCtrl (cw, CRz (q, k)))
  (* CONTROLLED HADAMARD, via the conjugation that turns it into a controlled phase. *)
  | CH q -> Some (ctrl_h cw q)
  (* ANYTHING UNDER A QUANTUM CONTROL MUST BE UNITARY, so `measure` and `cif` stay
     refused — there is no classical register inside a coherent branch.  `ctrl` is
     refused because nesting is peeled bottom-up before this function sees it. *)
  | CMeasure _ | CCif _ | CCifPar _ | CCtrl _ | CEmbed _ -> None

(* ── §6.  STRUCTURAL PREDICATES. ──────────────────────────────────────────── *)

let rec has_ctrl (c : circ) : bool =
  match c with
  | CCtrl _ -> true
  | CSeq (a, b) | CIte (_, a, b) -> has_ctrl a || has_ctrl b
  | CCif (_, b) | CCifPar (_, _, _, _, b) | CEmbed (_, b) | CForRange (_, _, _, b) | CForRangeH (_, _, _, b)
  | CForRangeDown (_, _, b) ->
      has_ctrl b
  | _ -> false

(** Every remaining control is over an `Rz`, i.e. a controlled PHASE the emitter
    takes natively.  This — not "control-free" — is the pass's output invariant. *)
let rec ctrl_ppm_ready (c : circ) : bool =
  match c with
  | CCtrl (_, CRz _) -> true
  | CCtrl _ -> false
  | CSeq (a, b) | CIte (_, a, b) -> ctrl_ppm_ready a && ctrl_ppm_ready b
  | CCif (_, b) | CCifPar (_, _, _, _, b) | CEmbed (_, b) | CForRange (_, _, _, b) | CForRangeH (_, _, _, b)
  | CForRangeDown (_, _, b) ->
      ctrl_ppm_ready b
  | _ -> true

let rec called_names (c : circ) : string list =
  match c with
  | CCall (n, _, _) -> [ n ]
  | CCif (_, b) | CCifPar (_, _, _, _, b) | CCtrl (_, b) | CEmbed (_, b) -> called_names b
  | CSeq (a, b) | CIte (_, a, b) -> called_names a @ called_names b
  | CForRange (_, _, _, b) | CForRangeH (_, _, _, b) | CForRangeDown (_, _, b) -> called_names b
  | _ -> []

(** The gadgets a body calls FROM UNDER a control — the seeds of the twin closure. *)
let rec ctrl_callees (c : circ) : string list =
  match c with
  | CCtrl (_, b) -> called_names b
  | CSeq (a, b) | CIte (_, a, b) -> ctrl_callees a @ ctrl_callees b
  | CCif (_, b) | CCifPar (_, _, _, _, b) | CEmbed (_, b) -> ctrl_callees b
  | CForRange (_, _, _, b) | CForRangeH (_, _, _, b) | CForRangeDown (_, _, b) -> ctrl_callees b
  | _ -> []

(* ── §7.  TWINNING AND ITS CLOSURE. ───────────────────────────────────────── *)

let twin (d : gadget_decl) : gadget_decl option =
  match ctrl_one (Var anc_param) (Var cw_param) d.dbody with
  | Some b ->
      Some
        { dname = ctl_name d.dname
        ; dparams = d.dparams @ [ cw_param; anc_param ]
        ; dwidth = d.dwidth
        ; dcwidth = d.dcwidth
        ; dbody = b }
  | None -> None

(** Close a gadget environment under twinning, following calls.

    FUEL EXHAUSTION IS A REFUSAL, NOT A TRUNCATION: a gadget that transitively
      calls itself under a control has no finite twin closure, and a PARTIAL
      environment would emit calls to twins that do not exist.

    THE RECURSION WALKS [d.dbody], NOT [t.dbody].  [twin] rewrites every call in
      [d] to a call of the twin, so [called_names t.dbody] is a list of ALREADY
      PREFIXED names; recursing on those asks for the twin of [!ctl!leaf] and finds
      nothing.  This one token is what made the Lean closure fail for Shor. *)
let rec ctl_close (genv : gadget_decl list) (fuel : int) (names : string list) :
    gadget_decl list option =
  match names with
  | [] -> Some genv
  | n :: ns ->
      if fuel <= 0 then None
      else if List.exists (fun (g : gadget_decl) -> g.dname = ctl_name n) genv then
        ctl_close genv (fuel - 1) ns
      else (
        match List.find_opt (fun (g : gadget_decl) -> g.dname = n) genv with
        | None -> None
        | Some d -> (
            match twin d with
            | None -> None
            | Some t -> ctl_close (t :: genv) (fuel - 1) (called_names d.dbody @ ns)))

(* ── §8.  THE TOP-LEVEL PASS — `elimCtrlG`. ───────────────────────────────── *)

let rec elim_ctrl_g (anc : gexpr) (c : circ) : circ option =
  match c with
  (* PASS THROUGH — the controlled-phase rung compiles natively downstream. *)
  | CCtrl (cc, CRz (q, k)) -> Some (CCtrl (cc, CRz (q, k)))
  (* NESTED CONTROL IS REFUSED, BY DECISION, and refused HERE on the source
     rather than falling out of some arm's absence: a refusal that happens by
     accident is one nobody can rely on. *)
  | CCtrl (cw, b) ->
      if has_ctrl b then None
      else ( match elim_ctrl_g anc b with Some b' -> ctrl_one anc cw b' | None -> None )
  | CSeq (x, y) -> (
      match (elim_ctrl_g anc x, elim_ctrl_g anc y) with
      | Some x', Some y' -> Some (CSeq (x', y'))
      | _ -> None)
  | CIte (pr, x, y) -> (
      match (elim_ctrl_g anc x, elim_ctrl_g anc y) with
      | Some x', Some y' -> Some (CIte (pr, x', y'))
      | _ -> None)
  | CForRange (v, lo, hi, b) -> (
      match elim_ctrl_g anc b with Some b' -> Some (CForRange (v, lo, hi, b')) | None -> None)
  | CForRangeH (v, lo, hi, b) -> (
      match elim_ctrl_g anc b with Some b' -> Some (CForRangeH (v, lo, hi, b')) | None -> None)
  | CForRangeDown (v, hi, b) -> (
      match elim_ctrl_g anc b with Some b' -> Some (CForRangeDown (v, hi, b')) | None -> None)
  | CCif (cc, b) -> (
      match elim_ctrl_g anc b with Some b' -> Some (CCif (cc, b')) | None -> None)
  | CCifPar (v, n, cc, p, b) -> (
      match elim_ctrl_g anc b with Some b' -> Some (CCifPar (v, n, cc, p, b')) | None -> None)
  | CEmbed (o, b) -> if ctrl_ppm_ready b then Some (CEmbed (o, b)) else None
  | leaf -> Some leaf

(* ── §9.  THE DRIVER, over a whole parsed `.prog`. ────────────────────────── *)

exception Refuse of string

(** Eliminate every eliminable control in the file's programs, and append the
    controlled twins the rewrite cites.  A file with no control comes back
    UNCHANGED and byte-identical, so the other 20 corpus units are untouched. *)
let descend (f : prog_file) : prog_file =
  let needs = List.exists (fun (d : prog_decl) -> has_ctrl d.pbody) f.fprograms in
  if not needs then f
  else
    let seeds = List.concat_map (fun (d : prog_decl) -> ctrl_callees d.pbody) f.fprograms in
    match ctl_close f.fgadgets 64 seeds with
    | None ->
        raise
          (Refuse
             "the controlled twin closure does not terminate (a gadget calls itself under a \
              control), so `!ctl!` calls would name twins that do not exist")
    | Some genv ->
        let twins = List.filter (fun (g : gadget_decl) -> is_ctl g.dname) genv in
        let progs =
          List.map
            (fun (d : prog_decl) ->
              match elim_ctrl_g outer_anc d.pbody with
              | Some b -> { d with pbody = b }
              | None ->
                  raise
                    (Refuse
                       ("`" ^ d.pname
                      ^ "` has a control this pass cannot remove (nested control, or a control \
                         over a measurement, a classical branch or a non-shift window)")))
            f.fprograms
        in
        (* ORIGINALS FIRST, THEN THE TWINS IN REVERSE-CREATION ORDER.  `ctl_close`
           PREPENDS each twin, so `twins` already carries the seed (`modMulMCP`) LAST —
           which is the order the reference emitter produces.  Reversing here put the
           seed first and moved every twin. *)
        { f with fgadgets = f.fgadgets @ twins; fprograms = progs }
