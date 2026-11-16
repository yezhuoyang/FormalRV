(* ────────────────────────────────────────────────────────────────────────────
   ppmc.ml — **`.prog` → `.qppm`, IN OCaml.**

   Mirrors  FormalRV/Descent/CoherentPPM.lean   (the rules and the emitter)
            FormalRV/QParamPPM/Pauli/PauliAlgebra.lean (the commutation decision)
            FormalRV/QParamPPM/RotMerge.lean     (the Clifford merge)
            FormalRV/QParamPPM/Render.lean       (the printer)
            scripts/emitters/EmitQppmExamples.lean        (the file assembly)

   THE ACCEPTANCE TEST IS BYTE IDENTITY WITH THE LEAN EMITTER, ON ALL 22
   SHIPPED ARTIFACTS.  Nothing else would mean anything: a `.qppm` is an INPUT
   TO PROOFS (`qppm_spec_def` reads it off disk and `AllArtifactsCompiled`
   `decide`s against it), so a one-character difference is a different program
   and every theorem about it is about something else.

   THEREFORE EVERY "OBVIOUS IMPROVEMENT" HERE IS A BUG.  The site counter is
   threaded exactly as the Lean emitter threads it, the Clifford merge stops at
   exactly the same undecidable pairs, and the resource count folds in exactly
   the same places.  Where this file is faster it is because OCaml is compiled
   and Lean's emitter runs in the interpreter — not because it does less.

   WHAT THIS DOES NOT DO.  It does not run the CONTROL PRE-PASS
   (`elimCtrlG`/`ctlClose`, `Audit/Textbook/CtrlDescend.lean`), which the two
   Shor units need and whose slot table is a hand-validated INPUT rather than a
   derivation.  Those two REFUSE here, by name, rather than emitting something
   plausible.
   ──────────────────────────────────────────────────────────────────────────── *)

open Gexpr
open Prog
open Qppm_ast

(* ── §1.  THE FOUR LEAF RECIPES, AS SYMBOLIC ROTATIONS. ───────────────────── *)

let zq q : pfactor = { qubit = q; kind = Z; reg = Q; sel = None }
let xq q : pfactor = { qubit = q; kind = X; reg = Q; sel = None }

(** `Rz q k` — ONE `Z[q]` rotation at depth `k+1`, sign NEGATIVE. *)
let rz_rot_sym q k : rot_sym = { rneg = true; rexp = Add (k, Lit 1); raxis = [ zq q ] }

(** `ctrl a (Rz b k)` — the coherent controlled phase, THREE `Z`-type rotations
    at depth `k+2` with signs `−, −, +`. *)
let cp_rung_sym k a b : rot_sym list =
  [ { rneg = true; rexp = Add (k, Lit 2); raxis = [ zq a ] }
  ; { rneg = true; rexp = Add (k, Lit 2); raxis = [ zq b ] }
  ; { rneg = false; rexp = Add (k, Lit 2); raxis = [ zq a; zq b ] } ]

let x_rots_sym q : rot_sym list = [ { rneg = false; rexp = Lit 1; raxis = [ xq q ] } ]

(** `CX c t` — THREE π/4 rotations. *)
let cx_rots_sym c t : rot_sym list =
  [ { rneg = false; rexp = Lit 2; raxis = [ zq c; xq t ] }
  ; { rneg = true; rexp = Lit 2; raxis = [ zq c ] }
  ; { rneg = true; rexp = Lit 2; raxis = [ xq t ] } ]

(** `H q` — the Z-X-Z Euler decomposition. *)
let h_rots_sym q : rot_sym list =
  [ { rneg = false; rexp = Lit 2; raxis = [ zq q ] }
  ; { rneg = false; rexp = Lit 2; raxis = [ xq q ] }
  ; { rneg = false; rexp = Lit 2; raxis = [ zq q ] } ]

(** `CCZ a b c` — SEVEN π/8 rotations. *)
let ccz_rots_sym a b c : rot_sym list =
  [ { rneg = false; rexp = Lit 3; raxis = [ zq a ] }
  ; { rneg = false; rexp = Lit 3; raxis = [ zq b ] }
  ; { rneg = false; rexp = Lit 3; raxis = [ zq c ] }
  ; { rneg = true; rexp = Lit 3; raxis = [ zq a; zq b ] }
  ; { rneg = true; rexp = Lit 3; raxis = [ zq a; zq c ] }
  ; { rneg = true; rexp = Lit 3; raxis = [ zq b; zq c ] }
  ; { rneg = false; rexp = Lit 3; raxis = [ zq a; zq b; zq c ] } ]

(* ── §2.  THE COMMUTATION DECISION — `PauliAlgebra`, three-valued. ────────── *)

type dwires = (gexpr * gexpr) list

let known_distinct (d : dwires) (a : gexpr) (b : gexpr) : bool =
  List.exists (fun (x, y) -> (x = a && y = b) || (x = b && y = a)) d

(** THE `distinct` ARM IS CONSULTED **LAST**, so a caller cannot use it to
    contradict arithmetic: two closed expressions that evaluate equal are the
    SAME wire even if a caller listed them as distinct. *)
let same_wire_d (d : dwires) (a : pfactor) (b : pfactor) : bool option =
  if a.reg <> b.reg then Some false
  else if a.qubit = b.qubit then Some true
  else if closed_e a.qubit && closed_e b.qubit then Some (eval0 a.qubit = eval0 b.qubit)
  else if known_distinct d a.qubit b.qubit then Some false
  else None

(** THE KIND TEST COMES FIRST and it is the one that pays: equal kinds commute
    on every wire, so the (undecidable) wire question is never asked. *)
let factor_anti_d (d : dwires) (a : pfactor) (b : pfactor) : bool option =
  if a.kind = b.kind then Some false else same_wire_d d a b

(** ONE UNDECIDABLE POSITION POISONS THE WHOLE ANSWER — a parity is not
    monotone, so an unknown position cannot be defaulted either way. *)
let commutes_d (d : dwires) (p : pfactor list) (q : pfactor list) : bool option =
  List.fold_left
    (fun acc pf ->
      List.fold_left
        (fun a qf ->
          match (a, factor_anti_d d pf qf) with
          | Some acc', Some true -> Some (not acc')
          | Some acc', Some false -> Some acc'
          | _ -> None)
        acc q)
    (Some true) p

(** EXACT, NOT THE `Bool` VERSION.  `commutesS` answers `true` on two
    syntactically distinct SYMBOLIC wires when the truth is that they
    anticommute, and this decision spends `true` on AUTHORISING a reorder. *)
let commutes_d_exact (d : dwires) p q : bool = commutes_d d p q = Some true

(* ── §3.  THE CLIFFORD MERGE — `RotMerge`. ───────────────────────────────── *)

let mergeable_at (d : int) (r : rot_sym) : bool =
  closed_e r.rexp && eval0 r.rexp = d && d >= 1

(** Walk forward through anything that is KNOWN to commute, looking for a
    partner on the same axis at the same depth.  An undecidable pair stops
    the walk exactly as a genuinely anticommuting one does. *)
let rec find_partner (dist : dwires) (r : rot_sym) (l : rot_sym list) :
    (bool * rot_sym list) option =
  match l with
  | [] -> None
  | s :: t ->
      if s.raxis = r.raxis && s.rexp = r.rexp then Some (s.rneg, t)
      else if commutes_d_exact dist s.raxis r.raxis then
        match find_partner dist r t with
        | Some (n, t') -> Some (n, s :: t')
        | None -> None
      else None

(** Same sign ⇒ ONE rotation at depth `d-1`.  Opposite signs ⇒ BOTH vanish. *)
let rec merge_rots_aux (dist : dwires) (d : int) (fuel : int) (rs : rot_sym list) : rot_sym list =
  if fuel <= 0 then rs
  else
    match rs with
    | [] -> []
    | r :: t ->
        if mergeable_at d r then
          match find_partner dist r t with
          | Some (n, t') ->
              if n = r.rneg then
                { rneg = r.rneg; rexp = Lit (d - 1); raxis = r.raxis }
                :: merge_rots_aux dist d (fuel - 1) t'
              else merge_rots_aux dist d (fuel - 1) t'
          | None -> r :: merge_rots_aux dist d (fuel - 1) t
        else r :: merge_rots_aux dist d (fuel - 1) t

let merge_rots_at_depth dist d rs = merge_rots_aux dist d (List.length rs) rs

(** DEPTH 3 IS DELIBERATELY ABSENT — merging there would change the T-count,
    and the corpus's T-counts are pinned against three published papers. *)
let merge_cliffords (dist : dwires) (rs : rot_sym list) : rot_sym list =
  merge_rots_at_depth dist 1 (merge_rots_at_depth dist 2 rs)

(* ── §4.  ROTATION → PPM. ─────────────────────────────────────────────────── *)

(** **A MEASUREMENT RECORD IS A RESOURCE, AND IT IS SSA LIKE EVERY OTHER ONE.**

    THESE INDICES WERE LITERAL.  `rotToPPM` called `quarterRot site 0 1` at
      EVERY site and `injectTRot` named `m[0]` … `m[5]` at every site, so a gadget
      with three rotations wrote `m[0]` three times and `m[1]` three times — six
      writes into two slots, inside ONE gadget, before a call or a loop is
      involved (`primer.qppm`'s `probe`).  Under the canonical record
      implementation a later write XORs into a wire the earlier one already set,
      so every `when m[0]` below the second rotation guards on a PARITY of two
      outcomes, and the corrections it gates are applied on the wrong branch.

    THE CURSOR IS THREADED EXACTLY AS THE ANCILLA CURSOR IS — through runs,
      conditionals, branches, calls and loop trips — because it is the same kind
      of object: a VM-provided identity that is written once. *)
let m_at (base : gexpr) (k : int) : csite = { cidx = fold_e (Add (base, Lit k)); creg = M }

(** The π/4 gadget: a `|Y+⟩` ancilla, a joint measurement, an `X` measurement,
    and TWO independent `when`s whose XOR parity is the correction.
    [mb] IS THE RECORD BASE, and the two records it writes are `mb` and `mb+1`. *)
let quarter_rot (a : gexpr) (mb : gexpr) (r : rot_sym) : ast =
  seq_all
    ([ PrepMagic (YPlus, a)
     ; MeasP (r.raxis @ [ { qubit = a; kind = Z; reg = Anc; sel = None } ], m_at mb 0)
     ; MeasP ([ { qubit = a; kind = X; reg = Anc; sel = None } ], m_at mb 1)
     ; Cond (m_at mb 0, FrameP r.raxis)
     ; Cond (m_at mb 1, FrameP r.raxis) ]
    @ if r.rneg then [ FrameP r.raxis ] else [])

(** The π/4 gadget with the ancilla coupled in X and read in Z (rule S-HX): for an axis of X
    letters every product has one letter type, where [quarter_rot] measures `X_q Z_anc`.  With the
    Hadamard H on the ancilla, H|Y+> is |Y-> up to a phase, so the two measurements are those of
    [quarter_rot] on |Y->: the opposite rotation, and the unconditional frame, which
    [quarter_rot] adds to a negative rotation, is here on the positive one. *)
let quarter_rot_x (a : gexpr) (mb : gexpr) (r : rot_sym) : ast =
  seq_all
    ([ PrepMagic (YPlus, a)
     ; MeasP (r.raxis @ [ { qubit = a; kind = X; reg = Anc; sel = None } ], m_at mb 0)
     ; MeasP ([ { qubit = a; kind = Z; reg = Anc; sel = None } ], m_at mb 1)
     ; Cond (m_at mb 0, FrameP r.raxis)
     ; Cond (m_at mb 1, FrameP r.raxis) ]
    @ if r.rneg then [] else [ FrameP r.raxis ])

(** The π/8 injection.  THE ORDER IS NOT THE TEXTBOOK ONE: `measure X anc[a]`
    is what FREES the site, so it precedes the S-correction, which then reuses
    that site instead of demanding a second.
    THE NEGATIVE ROTATION IS ONE UNCONDITIONAL S†, not a sign on the
    correction — `|T⟩` is prepared whatever the sign.
    ITS TWO S-CORRECTIONS GET THEIR OWN RECORD BANDS (`mb+2`, `mb+4`), for the
      same reason they get their own ancilla sites. *)
let inject_t_rot (a : gexpr) (b : gexpr) (c : gexpr) (mb : gexpr) (r : rot_sym) : ast =
  seq_all
    ([ PrepMagic (TState, a)
     ; MeasP (r.raxis @ [ { qubit = a; kind = Z; reg = Anc; sel = None } ], m_at mb 0)
     ; MeasP ([ { qubit = a; kind = X; reg = Anc; sel = None } ], m_at mb 1)
     ; Cond (m_at mb 1, FrameP r.raxis)
     ; Cond ( m_at mb 0
            , quarter_rot b (fold_e (Add (mb, Lit 2)))
                { rneg = false; rexp = Lit 2; raxis = r.raxis } ) ]
    @
    if r.rneg then
      [ quarter_rot c (fold_e (Add (mb, Lit 4)))
          { rneg = true; rexp = Lit 2; raxis = r.raxis } ]
    else [])

(** `CZ(u, v)` as three π/4 gadgets, `cp_rung_sym` at depth 0: `(−, Zu)`, `(−, Zv)`,
    `(+, Zu·Zv)`, on sites `s, s+1, s+2` and record bands `k, k+2, k+4`. *)
let cz_quarters (s : gexpr) (k : gexpr) (u : gexpr) (v : gexpr) : ast =
  let at i = fold_e (Add (s, Lit i)) and rec_ i = fold_e (Add (k, Lit i)) in
  seq_all
    [ quarter_rot (at 0) (rec_ 0) { rneg = true; rexp = Lit 2; raxis = [ zq u ] }
    ; quarter_rot (at 1) (rec_ 2) { rneg = true; rexp = Lit 2; raxis = [ zq v ] }
    ; quarter_rot (at 2) (rec_ 4) { rneg = false; rexp = Lit 2; raxis = [ zq u; zq v ] } ]

(** `CCZ(a, b, c)` BY TELEPORTATION THROUGH ONE `|CCZ⟩` STATE (rule S-CCZ,
    docs/design/CCZ_SELECTION_PASS.md).  The state occupies the three sites `s, s+1, s+2`.
    With `m_i` the outcome of `Z_qi Z_anc_i` and `x_i` that of `X_anc_i`, the data receives
    `CCZ · CZ(b,c)^m1 · CZ(a,c)^m2 · CZ(a,b)^m3 · Z_a^(x1 ⊕ m2·m3) · Z_b^(x2 ⊕ m1·m3) ·
    Z_c^(x3 ⊕ m1·m2)`; every factor is diagonal and self-inverse, so the corrections are those
    factors.  12 ancilla sites and 24 records: 3 + 6 for the teleportation, 9 + 18 for the
    three conditional `CZ`s. *)
let ccz_tel (s : gexpr) (mb : gexpr) (a : gexpr) (b : gexpr) (c : gexpr) : ast =
  let site i = fold_e (Add (s, Lit i)) in
  let anc_z i = { qubit = site i; kind = Z; reg = Anc; sel = None } in
  let anc_x i = { qubit = site i; kind = X; reg = Anc; sel = None } in
  let m i = m_at mb i in
  let rb i = fold_e (Add (mb, Lit i)) in
  seq_all
    [ PrepMagic (CczState, s)
    ; MeasP ([ zq a; anc_z 0 ], m 0)
    ; MeasP ([ zq b; anc_z 1 ], m 1)
    ; MeasP ([ zq c; anc_z 2 ], m 2)
    ; MeasP ([ anc_x 0 ], m 3)
    ; MeasP ([ anc_x 1 ], m 4)
    ; MeasP ([ anc_x 2 ], m 5)
    ; Cond (m 3, FrameP [ zq a ])
    ; Cond (m 4, FrameP [ zq b ])
    ; Cond (m 5, FrameP [ zq c ])
    ; Cond (m 0, cz_quarters (site 3) (rb 6) b c)
    ; Cond (m 1, cz_quarters (site 6) (rb 12) a c)
    ; Cond (m 2, cz_quarters (site 9) (rb 18) a b)
    ; Cond (m 0, Cond (m 1, FrameP [ zq c ]))
    ; Cond (m 0, Cond (m 2, FrameP [ zq b ]))
    ; Cond (m 1, Cond (m 2, FrameP [ zq a ])) ]

(** A two-qubit fix-up as three pi/4 gadgets on the factors `u`, `v` (Z or X).  With `u = Z_a`,
    `v = Z_b` it is `CZ(a,b)`: `(-, u)`, `(-, v)`, `(+, u v)`.  With `v = X_t` it is `CNOT(a,t)`
    (the CZ conjugated by H on t), written joint quarter first, `(+, u v)`, `(-, u)`, `(-, v)`:
    the order R1's fused-CX pattern reads.  The three rotations commute. *)
let fix_quarters (s : gexpr) (k : gexpr) (u : pfactor) (v : pfactor) : ast =
  let at i = fold_e (Add (s, Lit i)) and rec_ i = fold_e (Add (k, Lit i)) in
  if v.kind = X then
    seq_all
      [ quarter_rot (at 0) (rec_ 0) { rneg = false; rexp = Lit 2; raxis = [ u; v ] }
      ; quarter_rot (at 1) (rec_ 2) { rneg = true; rexp = Lit 2; raxis = [ u ] }
      ; quarter_rot (at 2) (rec_ 4) { rneg = true; rexp = Lit 2; raxis = [ v ] } ]
  else
    seq_all
      [ quarter_rot (at 0) (rec_ 0) { rneg = true; rexp = Lit 2; raxis = [ u ] }
      ; quarter_rot (at 1) (rec_ 2) { rneg = true; rexp = Lit 2; raxis = [ v ] }
      ; quarter_rot (at 2) (rec_ 4) { rneg = false; rexp = Lit 2; raxis = [ u; v ] } ]

(** CCX(a, b, t) THROUGH ONE PLAIN |CCZ> STATE (rule S-CCX; R1's `lower_ccz ~toffoli:true`):
    the CCZ teleportation conjugated by H on the target, so the target couples through
    M(X_t Z_z), its frames are X_t, and the fix-ups CZ(b,t), CZ(a,t) become CNOT(b,t),
    CNOT(a,t).  12 sites and 24 records, as `ccz_tel`.  Lean: `Allocation.ccxTelAt`,
    `CczTeleport.ccx_channel`, `rotsSound_ccx`. *)
let ccx_tel (s : gexpr) (mb : gexpr) (a : gexpr) (b : gexpr) (t : gexpr) : ast =
  let site i = fold_e (Add (s, Lit i)) in
  let anc_z i = { qubit = site i; kind = Z; reg = Anc; sel = None } in
  let anc_x i = { qubit = site i; kind = X; reg = Anc; sel = None } in
  let m i = m_at mb i in
  let rb i = fold_e (Add (mb, Lit i)) in
  let fa = zq a and fb = zq b and ft = { (zq t) with kind = X } in
  seq_all
    [ PrepMagic (CczState, s)
    ; MeasP ([ fa; anc_z 0 ], m 0)
    ; MeasP ([ fb; anc_z 1 ], m 1)
    ; MeasP ([ ft; anc_z 2 ], m 2)
    ; MeasP ([ anc_x 0 ], m 3)
    ; MeasP ([ anc_x 1 ], m 4)
    ; MeasP ([ anc_x 2 ], m 5)
    ; Cond (m 3, FrameP [ fa ])
    ; Cond (m 4, FrameP [ fb ])
    ; Cond (m 5, FrameP [ ft ])
    ; Cond (m 0, fix_quarters (site 3) (rb 6) fb ft)
    ; Cond (m 1, fix_quarters (site 6) (rb 12) fa ft)
    ; Cond (m 2, fix_quarters (site 9) (rb 18) fa fb)
    ; Cond (m 0, Cond (m 1, FrameP [ ft ]))
    ; Cond (m 0, Cond (m 2, FrameP [ fb ]))
    ; Cond (m 1, Cond (m 2, FrameP [ fa ])) ]

(** CCX(a, b, t) THROUGH ONE |AutoCCZ> STATE (rule S-ACCX; R1's `lower_autoccz ~toffoli:true`,
    Gidney & Fowler 2019).  Nine sites: the CCZ state x y z at s, s+1, s+2 and one routing pair
    per possible CZ fix-up, (s+3, s+4) for (b,t), (s+5, s+6) for (a,t), (s+7, s+8) for (a,b),
    each prepared as CZ|++> and CNOT-linked from its two state qubits.  The target couples
    through M(X_t Z_z), so its frames are X_t.  A pair is read in Z when its choice record is 1
    (applying the fix-up) and in X when it is 0: the fix-ups are measurement bases, and no
    Clifford touches the data.  18 records: 3 surgeries, 3 X readouts, and two slots per
    routing block (its Z and its X reading).

    `auto_ccz_axes` is the template on any three commuting Pauli products (`pauli-autoccz`):
    CCZ on their eigenbits, [neg] saying which axis is measured with the opposite sign. *)
let auto_ccz_axes ?(neg = (false, false, false)) (s : gexpr) (mb : gexpr)
    (fa : pfactor list) (fb : pfactor list) (ft : pfactor list) : ast =
  let site i = fold_e (Add (s, Lit i)) in
  let anc k i = { qubit = site i; kind = k; reg = Anc; sel = None } in
  let m i = m_at mb i in
  let na, nb, nt = neg in
  (* The guard on a port's choice record, read as the bit of the axis it measures. *)
  let on (r, flip) body = if flip then CondNot (r, body) else Cond (r, body) in
  let off (r, flip) body = if flip then Cond (r, body) else CondNot (r, body) in
  let ma = (m 0, na) and mb' = (m 1, nb) and mt = (m 2, nt) in
  (* A pair, branch by branch; each branch's frames read only records written in it, so no
     record is read after the guard that wrote it closes. *)
  let pair choice (u, pu) (v, pv) (k1, k2) r =
    let z1 = m r and x1 = m (r + 1) and z2 = m (r + 2) and x2 = m (r + 3) in
    [ on choice (seq_all
        [ MeasP ([ anc Z k1 ], z1); MeasP ([ anc Z k2 ], z2)
        ; Cond (z2, FrameP u); on pv (FrameP u)
        ; Cond (z1, FrameP v); on pu (FrameP v) ])
    ; off choice (seq_all
        [ MeasP ([ anc X k1 ], x1); MeasP ([ anc X k2 ], x2)
        ; Cond (x1, FrameP u); Cond (x2, FrameP v) ]) ] in
  let pair_bt = pair ma (fb, mb') (ft, mt) (3, 4) 6 in
  let pair_at = pair mb' (fa, ma) (ft, mt) (5, 6) 10 in
  let pair_ab = pair mt (fa, ma) (fb, mb') (7, 8) 14 in
  seq_all
    ([ PrepMagic (AutoCczState, s)
     ; MeasP (fa @ [ anc Z 0 ], m 0)
     ; MeasP (fb @ [ anc Z 1 ], m 1)
     ; MeasP (ft @ [ anc Z 2 ], m 2)
     ; MeasP ([ anc X 0 ], m 3)
     ; MeasP ([ anc X 1 ], m 4)
     ; MeasP ([ anc X 2 ], m 5) ]
     @ pair_bt @ pair_at @ pair_ab
     @ [ on ma (on mb' (FrameP ft))
       ; on ma (on mt (FrameP fb))
       ; on mb' (on mt (FrameP fa)) ]
     (* the readout frames last: the scoper keeps the site bindings only through guards that
        read an ancilla, and the pairs read their sites after the surgeries *)
     @ [ Cond (m 3, FrameP fa); Cond (m 4, FrameP fb); Cond (m 5, FrameP ft) ])

let auto_ccx (s : gexpr) (mb : gexpr) (a : gexpr) (b : gexpr) (t : gexpr) : ast =
  auto_ccz_axes s mb [ zq a ] [ zq b ] [ { (zq t) with kind = X } ]

(** CCX(a, b, t) ON A TARGET THAT IS |0> (rule S-AND): the AND of a and b written to t, through
    one plain |CCZ> state and three |Y+> states, with products of Z letters, single-qubit X
    readouts and two conditional CNOTs.  It is the Toffoli of a machine that measures no product
    with an X letter beside a Z letter, such as the cat-qubit architectures of arXiv:2610.37839,
    whose cell applies a Hadamard to a leg of the magic state and lets that leg become the output.
    IT IS NOT A CCX ON A TARGET IN ANOTHER STATE: the template reads t in X before it writes it.

    Twelve sites: the CCZ state x y z at s, s+1, s+2, |Y+> at s+3, s+4, s+5, and three per
    fix-up.  Twenty-four records:
      0  Z(s+3) Z(s+4) Z(s+5)      1  X(s+5)     the pair (s+3, s+4) becomes CZ|++> up to Z Z
      2  Z(s+2) Z(s+3)             3  X(s+2)     4  X(s+3)     the leg z moves to s+4 through a
                                                               Hadamard: s+4 holds x·y
      5  Z_a Z(s)                  6  Z_b Z(s+1) 7  X(s)       8  X(s+1)     x = a + [5], y = b + [6]
      9  X_t                                                   t leaves |0> for |+> or |->
      10 Z_t Z(s+4)                11 X(s+4)                   t takes the leg
      12..17  CNOT(b, t) under record 5        18..23  CNOT(a, t) under record 6
    The three products 5, 6 and 10 share no qubit and read no record.  With
    k = 1 + [0] + [1] + [2] + [9] + [11] the frames, after the fix-ups, are
    X_t^(1 + [0] + [1] + [3] + [4] + [10] + [5][6]), Z_t^k, Z_a^([7] + [6] k) and
    Z_b^([8] + [5] k) (sums modulo 2). *)
let and_tel (s : gexpr) (mb : gexpr) (a : gexpr) (b : gexpr) (t : gexpr) : ast =
  let site i = fold_e (Add (s, Lit i)) in
  let anc k i = { qubit = site i; kind = k; reg = Anc; sel = None } in
  let m i = m_at mb i in
  let rb i = fold_e (Add (mb, Lit i)) in
  let fa = zq a and fb = zq b and ft = zq t in
  let xt = { ft with kind = X } in
  let on i body = Cond (m i, body) in
  (* k = 1 + [0] + [1] + [2] + [9] + [11], applied to a frame [f] under the guards [under] *)
  let k_frames under f =
    let guarded body = List.fold_right on under body in
    guarded (FrameP f) :: List.map (fun i -> guarded (on i (FrameP f))) [ 0; 1; 2; 9; 11 ] in
  seq_all
    ([ PrepMagic (CczState, s)
     ; PrepMagic (YPlus, site 3); PrepMagic (YPlus, site 4); PrepMagic (YPlus, site 5)
     ; MeasP ([ anc Z 3; anc Z 4; anc Z 5 ], m 0)
     ; MeasP ([ anc X 5 ], m 1)
     ; MeasP ([ anc Z 2; anc Z 3 ], m 2)
     ; MeasP ([ anc X 2 ], m 3)
     ; MeasP ([ anc X 3 ], m 4)
     ; MeasP ([ fa; anc Z 0 ], m 5)
     ; MeasP ([ fb; anc Z 1 ], m 6)
     ; MeasP ([ anc X 0 ], m 7)
     ; MeasP ([ anc X 1 ], m 8)
     ; MeasP ([ xt ], m 9)
     ; MeasP ([ ft; anc Z 4 ], m 10)
     ; MeasP ([ anc X 4 ], m 11)
     ; on 5 (fix_quarters (site 6) (rb 12) fb xt)
     ; on 6 (fix_quarters (site 9) (rb 18) fa xt)
     ; FrameP [ xt ] ]
     @ List.map (fun i -> on i (FrameP [ xt ])) [ 0; 1; 3; 4; 10 ]
     @ [ on 5 (on 6 (FrameP [ xt ])) ]
     @ k_frames [] [ ft ]
     @ [ on 7 (FrameP [ fa ]) ] @ k_frames [ 6 ] [ fa ]
     @ [ on 8 (FrameP [ fb ]) ] @ k_frames [ 5 ] [ fb ])

(** THE RESOURCE FIELDS ARE ARRAY PARAMETERS, NOT NUMBERS THIS FILE CHOSE. *)
let ppm_rot_synth (r : rot_sym) : ast =
  PpmRot
    { pneg = r.rneg
    ; paxis = r.raxis
    ; pexp = r.rexp
    ; pmagic = Arr ("tSynth", r.rexp)
    ; anc_lo = Lit 0
    ; anc_hi = Arr ("synthAnc", r.rexp)
    ; c_lo = Lit 0
    ; c_hi = Arr ("synthBits", r.rexp) }

(** THE EXPONENT IS TESTED BY VALUE, NOT BY CONSTRUCTOR: `rzRotSym` builds
    `exp = k+1`, so a Clifford arrives as an `.add`, not a `.lit`.  Matching the
    constructor misclassified 495 of the corpus's rotations. *)
let rot_to_ppm (site : gexpr) (mb : gexpr) (r : rot_sym) : ast =
  if closed_e r.rexp then
    match eval0 r.rexp with
    | 0 -> Nop                                   (* exp(∓iπP) = −I: a GLOBAL phase *)
    | 1 -> FrameP r.raxis                        (* the Pauli itself — zero operations *)
    | 2 -> quarter_rot site mb r
    | 3 -> inject_t_rot site (Add (site, Lit 1)) (Add (site, Lit 2)) mb r
    | _ -> ppm_rot_synth r
  else ppm_rot_synth r

(** A π/8 INJECTION CONSUMES THREE SITES: the `|T⟩`, and one `|Y+⟩` for each
    of the two S-corrections `injectTRot` may run. *)
let rot_anc_slots (r : rot_sym) : int =
  if closed_e r.rexp then match eval0 r.rexp with 2 -> 1 | 3 -> 3 | _ -> 0 else 0

(** The RECORD slots one rotation consumes — the companion of [rot_anc_slots].
    A π/4 writes two; a π/8 writes two plus two per S-correction it may run. *)
let rot_rec_slots (r : rot_sym) : int =
  if closed_e r.rexp then
    match eval0 r.rexp with 2 -> 2 | 3 -> if r.rneg then 6 else 4 | _ -> 0
  else 0

(** Lay a run of rotations out from [base] (ancilla sites) and [mbase] (records),
    each on its OWN sites, and report how many of each the run consumed. *)
let rots_to_ppm_from (base : gexpr) (mbase : gexpr) (rs : rot_sym list) : ast * int * int =
  let blocks, used, mused =
    List.fold_left
      (fun (acc, n, mn) r ->
        ( acc @ [ rot_to_ppm (Add (base, Lit n)) (fold_e (Add (mbase, Lit mn))) r ]
        , n + rot_anc_slots r
        , mn + rot_rec_slots r ))
      ([], 0, 0) rs
  in
  (seq_all blocks, used, mused)

(* ── §5.  Leaf tables shared by the passes (`Pass_dict`, `Pass_alloc`).  The
   traversal itself is `Passes.to_ppm`. ─────────────────────────────────────── *)

(** `.app` that does not manufacture `Nop` noise. *)
let app_s a b = match (a, b) with Nop, b -> b | a, Nop -> a | a, b -> App (a, b)

(** THE DISTINCTNESS ONE GATE LEAF DECLARES ABOUT ITS OWN OPERANDS — `opsOK`,
    the ground dictionary's own precondition, written as data.  It says
    nothing about wires belonging to two different leaves. *)
let run_distinct : circ -> dwires = function
  | CCXg (a, b) -> [ (a, b) ]
  | CCCX (a, b, c) -> [ (a, b); (a, c); (b, c) ]
  | _ -> []

let gate_rots_sym_of : circ -> rot_sym list = function
  | CX_ q -> x_rots_sym q
  | CCXg (a, b) -> cx_rots_sym a b
  | CCCX (a, b, t) -> h_rots_sym t @ ccz_rots_sym a b t @ h_rots_sym t
  | CH q -> h_rots_sym q
  | CRz (q, k) -> [ rz_rot_sym q k ]
  | CCtrl (a, CRz (b, k)) -> cp_rung_sym k a b
  | _ -> []

exception Refuse of string

let csite_of (e : gexpr) : csite = { cidx = e; creg = C }

(** `Render.mapOf`, applied at LOWERING time: every stored map renders as either
    `@ id()` or `@ shift(X)`, and `Qppm_ast.map_expr` is exactly those two. *)
let to_map_expr : mapx -> map_expr = function
  | MGen (Var v) -> if v = idx_var then MapId else MapShift (Var v)
  | MGen (Add (a, Var v)) -> if v = idx_var then MapShift a else MapShift (Add (a, Var v))
  | MGen (Add (Var v, a)) -> if v = idx_var then MapShift a else MapShift (Add (Var v, a))
  | MGen e -> MapShift e
  | MTable _ -> MapId

(* ── §6.  THE RESOURCE COUNT — `countsWith`, with a MEMO. ─────────────────── *)

(** **`ceil` — WHETHER THIS COUNT IS THE NUMBER OR A CEILING OVER IT.**
                                                                 [2026-09-04]
    THE `bound:` LABEL WAS CHOSEN FROM THE CALL GRAPH, NOT FROM THE COUNTING RULE:
    `progc.ml` said `exact` for any unit that is not recursive.  But three arms of
    this very walk return a CEILING — `Ite` sums BOTH branches, `Cond` charges a
    guarded body unconditionally, and a binder-dependent loop column closes at its
    dominating endpoint — and a fourth returns an UNDERCOUNT (a call whose callee
    is not in the memo).  `PauliCond` therefore declared `frame: n, bound:
    exact` for a body that runs one frame update per SET BIT of `cst`: at
    `n=4, cst=0` it runs ZERO and claimed exactly four.
    THE LABEL NOW FOLLOWS THE RULE THAT PRODUCED THE NUMBER.  Every constructor
      that cannot be exact says so here, and the flag rides through `add`, `scale`,
      `fold` and `subst` so a caller inherits its callee's honesty. *)
type counts =
  { meas : gexpr; frame : gexpr; magic_t : gexpr; synth_eps : gexpr; ceil : bool }

let zero_counts =
  { meas = Lit 0; frame = Lit 0; magic_t = Lit 0; synth_eps = Lit 0; ceil = false }

let add_counts a b =
  { meas = Add (a.meas, b.meas)
  ; frame = Add (a.frame, b.frame)
  ; magic_t = Add (a.magic_t, b.magic_t)
  ; synth_eps = Add (a.synth_eps, b.synth_eps)
  ; ceil = a.ceil || b.ceil }

let scale_counts k a =
  { meas = Mul (k, a.meas)
  ; frame = Mul (k, a.frame)
  ; magic_t = Mul (k, a.magic_t)
  ; synth_eps = Mul (k, a.synth_eps)
  ; ceil = a.ceil }

let fold_counts a =
  { meas = fold_e a.meas
  ; frame = fold_e a.frame
  ; magic_t = fold_e a.magic_t
  ; synth_eps = fold_e a.synth_eps
  ; ceil = a.ceil }

let subst_counts (s : (string * gexpr) list) a =
  { meas = subst_e s a.meas
  ; frame = subst_e s a.frame
  ; magic_t = subst_e s a.magic_t
  ; synth_eps = subst_e s a.synth_eps
  ; ceil = a.ceil }

(** A MEMO TABLE, NOT A RE-EXPANSION.  Counting a call by walking the callee
    again at every site is exponential in the call graph — `Grover` at fuel 24
    did not finish in ten minutes.  Each gadget is counted ONCE, in its own
    parameters; a call then just SUBSTITUTES. *)
type memo = (string * (string list * counts)) list

let rec counts_with (m : memo) (p : ast) : counts =
  match p with
  | Meas _ | MeasP _ -> { zero_counts with meas = Lit 1 }
  | ParityC _ -> zero_counts
  | FrameP _ | FrameC _ -> { zero_counts with frame = Lit 1 }
  (* THE SPECIES DECIDES: `|Y+⟩` is a STABILISER state and costs nothing. *)
  | PrepMagic (sp, _) ->
      if sp = YPlus then zero_counts else { zero_counts with magic_t = Lit 1 }
  | PpmRot r -> { zero_counts with magic_t = r.pmagic; synth_eps = Arr ("synthEps", r.pexp) }
  | App (a, b) -> add_counts (counts_with m a) (counts_with m b)
  (* AN `Embed` IS A PLACEMENT WRAPPER AND IS NOT A CEILING — it shifts wires
     and changes no count.  It shared this arm with `Cond`, which IS one. *)
  | Embed (_, b) -> counts_with m b
  (* A GUARDED BODY IS CHARGED UNCONDITIONALLY.  Whether the outcome fires is a
     RUN-TIME fact; the declaration must cover the branch that does.  A CEILING. *)
  | Cond (_, b) -> { (counts_with m b) with ceil = true }
  | CondNot (_, b) -> { (counts_with m b) with ceil = true }
  (* A BRANCH IS THE **SUM**, NOT THE MAX: this is a resource CEILING. *)
  | Ite (_, x, y) -> { (add_counts (counts_with m x) (counts_with m y)) with ceil = true }
  (* **`trips * body` REQUIRES A BODY COUNT THAT DOES NOT MENTION THE BINDER.**
     It did not.  `Gidney2025`'s `gLoop1` declared `magicT` as
     `W1*((w1-1)*((2^i-1)*7)+(D-1)*14)` — the `i` came from the inner
     power-product loop and was then CAPTURED by the specification's prime-index
     quantifier, so at `W1=1, w1=m=3, D=2, i=0` the declaration reads 14 T states
     for a body whose `powerProduct(3)` alone burns 28.  The law that was applied
     is only valid for a binder-free body; where the body varies, `Σ` is the
     answer and this index language cannot write one.
     SO THE BODY IS BOUNDED OVER ITS BINDER FIRST (`Prog.bound_over_e`, the
       same rule the two lower layers use for a per-trip width) and the CEILING
       is what gets scaled.  A resource column is a ceiling already — `Ite` is
       summed here, not maxed — so over-declaring is the direction this column
       is allowed to move in.  A body no endpoint dominates is REFUSED by name
       rather than priced with the binder still loose inside it. *)
  | ForRange (_, lo, hi, b) as p -> loop_counts m p lo hi b
  | ForRangeH (_, lo, hi, b) as p -> loop_counts m p lo hi b
  | ForRangeDown (_, hi, b) as p -> loop_counts m p (Lit 0) hi b
  (* **A REVERSED CALL IS CHARGED ITS CALLEE'S COST.**          [2026-09-04]

     THE LOOKUP USED THE RAW NAME AND `!rev!g` IS IN NO MEMO, so the miss arm
       charged the uncompute half of every compute/uncompute pair ZERO.
       `GroverLegacy`'s `mcz` declared `magicT: 7+(n-2-1)*7` — the cost of ONE
       direction — for a body that runs `andChain` forwards and backwards: at
       `n=3, anc=3` that is 7 declared against 14 spent, and 14 against 28 for the
       one-iteration program.  An UNDERCOUNT, which is the forbidden direction for
       a resource line.

     THE EQUALITY IS A PROPERTY OF THIS COST MODEL, NOT A PHYSICAL LAW, AND IT
       HOLDS HERE BY CONSTRUCTION: every arm of this walk is blind to direction —
       `PpmRot` reads `r.pmagic` and never `r.pneg`, and the `Meas`/`Frame` arms
       are positional — so `cost(g⁻¹) = cost(g)` in all four columns.  The repo
       proves the magic column of that separately (`CallInv.lean`,
       "REVERSAL IS T-COUNT NEUTRAL"); the other three are neutral because
       nothing in them can see a sign.
     THE MISS ARM STILL SCORES ZERO, and that is now the ONLY way to score zero
       — an undeclared callee or an arity mismatch.  `Progc` marks a unit whose
       count took this arm as a bound rather than `exact` (see `counts.ceil`). *)
  | Call (nm, args, _) -> (
      let entry = match List.assoc_opt nm m with
        | Some _ as entry -> entry
        | None -> List.assoc_opt (callee_of nm) m
      in
      match entry with
      | Some (ps, c) when List.length ps = List.length args ->
          subst_counts (List.combine ps args) c
      | _ -> { zero_counts with ceil = true })
  | Nop | Gate _ | Rot _ -> zero_counts

and loop_counts (m : memo) (p : ast) (lo : gexpr) (hi : gexpr) (b : ast) : counts =
  let v =
    match p with
    | ForRange (v, _, _, _) | ForRangeH (v, _, _, _) | ForRangeDown (v, _, _) -> v
    | _ -> ""
  in
  let c = counts_with m b in
  (* THE BOUND FIRST, THE SUM ONLY WHERE THERE IS NO BOUND.  `(2^i - 1)*7` and
     `n/2^s` close at their dominating endpoint and the column stays a PRODUCT,
     which is what every existing corpus column is; only an array-valued
     parameter read at the binder (`tSynth[i-s+2]`) needs the sum, and it needs
     it because no ceiling this index language can write dominates it. *)
  (* AND EACH COLUMN REPORTS WHETHER IT IS EXACT.  A binder-free body times the
     trip count is EXACT; a body closed at its dominating ENDPOINT is a CEILING;
     the bounded SUM is exact again, because it is the sum itself. *)
  let column (w : gexpr) : gexpr * bool =
    let w = fold_e w in
    if not (mentions_e v w) then (Mul (Sub (hi, lo), w), false)
    else
      match bound_over_e ~v ~lo ~hi w with
      | Some x -> (Mul (Sub (hi, lo), x), true)
      | None ->
          (* THE BINDER IS ALPHA-RENAMED TO THE RESERVED PREFIX.  `Qppm_parse`
             refuses `rv_` in source, so no formal a caller substitutes can ever
             carry this name and `subst_counts` at a call site cannot capture it —
             which is precisely how `i` and `s` came to be read as the
             specification's own prime index.
             AND THE RANGE IS NORMALISED TO `[0, hi-lo)` HERE, because that is the
               range the surface form `\xce\xa3 v < e . body` denotes.  The shift rides
               in the BODY, capture-free, by the same substitution. *)
          let v' = "rv_" ^ v in
          ( Sum ( v'
                 , fold_e (Sub (hi, lo))
                 , subst_e [ (v, fold_e (Add (Var v', lo))) ] w )
          , false )
  in
  let meas, b1 = column c.meas in
  let frame, b2 = column c.frame in
  let magic_t, b3 = column c.magic_t in
  let synth_eps, b4 = column c.synth_eps in
  (* `c.ceil` IS THE LOAD-BEARING DISJUNCT.  A loop whose BODY was already a
     ceiling stays one however exactly this rule scales it — which is exactly
     PauliCond, whose `Lit 1` body never reaches `bound_over_e` at all. *)
  { meas; frame; magic_t; synth_eps; ceil = c.ceil || b1 || b2 || b3 || b4 }

(* ── §7.  THE PRINTER — `Render.lean`, line for line. ──────────────────── *)

let kind_letter = function X -> "X" | Y -> "Y" | Z -> "Z"

(** **THE REGISTER NAMES ARE PINNED HERE, NOT BORROWED FROM `Qppm_ast`.**

`Render.lean` prints `PReg.pretty` (`q`/`anc`) and `CReg.pretty` (`c`/`m`), and those spellings
are part of the `.qppm` GRAMMAR — the reader dispatches on them.  `Qppm_ast.preg_pretty` serves the
`.qec` lane's REPORTS, where the names are that lane's to choose.

THEY WERE THE SAME STRINGS, SO SHARING LOOKED FREE.  It was not: mid-session another change made
`preg_pretty` read `data`/`ancilla`, this renderer followed it silently, and the emitted
`DJ.qppm` became unreadable by its own parser (`line 14: expected `prepare |T> -> anc[e]``).
A printer whose output is a PROOF INPUT must not share a table with a printer whose output is a
human report. *)
let preg_str = function Q -> "q" | Anc -> "anc"

let creg_str = function C -> "c" | M -> "m"

(** `Z q[0] Z anc[1]` — EACH FACTOR NAMES ITS REGISTER. *)
let axis_of (p : pfactor list) : string =
  String.concat " "
    (List.map (fun f -> kind_letter f.kind ^ " " ^ preg_str f.reg ^ "[" ^ pretty f.qubit ^ "]"
      (* Scratch: a record-selected factor `^m[k]` (SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md). *)
      ^ (match f.sel with None -> "" | Some s -> "^" ^ creg_str s.creg ^ "[" ^ pretty s.cidx ^ "]")) p)

(** THE EXPONENT IS PARENTHESISED WHEN IT IS COMPOUND: `rzRotSym` builds
    `exp = k+1`, and `pi/2^0+1` reads as `(pi/2^0)+1`, a different number. *)
let exp_of (e : gexpr) : string =
  match e with Lit _ | Var _ -> pretty e | _ -> "(" ^ pretty e ^ ")"

let gate_of = function
  | GateX q -> "gate X q[" ^ pretty q ^ "]"
  | GateCX (a, b) -> "gate CX q[" ^ pretty a ^ "], q[" ^ pretty b ^ "]"
  | GateCCX (a, b, c) -> "gate CCX q[" ^ pretty a ^ "], q[" ^ pretty b ^ "], q[" ^ pretty c ^ "]"

let rot_of (r : rot_sym) : string =
  "rot " ^ axis_of r.raxis ^ " by " ^ (if r.rneg then "-" else "") ^ "pi/2^" ^ exp_of r.rexp

let map_of = function MapId -> "@ id()" | MapShift e -> "@ shift(" ^ pretty e ^ ")"

let csite_pretty (s : csite) : string = creg_str s.creg ^ "[" ^ pretty s.cidx ^ "]"

let species_pretty = function
  | TState -> "|T>"
  | CczState -> "|CCZ>"
  | YPlus -> "|Y+>"
  | AutoCczState -> "|AutoCCZ>"

let ind n = String.make n ' '

let rec render_body (i : int) (p : ast) : string list =
  match p with
  | Nop -> []
  | Gate g -> [ ind i ^ gate_of g ]
  | Rot r -> [ ind i ^ rot_of r ]
  | Meas (q, c) -> [ ind i ^ "measure Z q[" ^ pretty q ^ "] -> c[" ^ pretty c ^ "]" ]
  | MeasP (pf, dst) -> [ ind i ^ "measure " ^ axis_of pf ^ " -> " ^ csite_pretty dst ]
  | ParityC (v, n, src, p, dst) ->
      [ ind i ^ "parity " ^ csite_pretty dst ^ " <- \xe2\x8a\x95 " ^ v ^ " < " ^ pretty n
        ^ " . (" ^ csite_pretty src ^ " \xe2\x88\xa7 " ^ pred_of p ^ ")" ]
  | FrameP pf -> [ ind i ^ "frame " ^ axis_of pf ]
  (* [!] `Qppm_ast.FrameC` CARRIES NO ANGLE and `Render.frameC` prints one, so this
     arm cannot be rendered faithfully.  `rotToPPM` never emits a `FrameC`, so it
     is unreachable -- and REFUSING is the only honest thing to do with an arm
     whose text would be a guess.  Printing `frame(pi/2^2)` would be a lie that
     round-trips. *)
  | FrameC _ -> raise (Refuse "`frameC` has no faithful surface here (it carries no angle)")
  (* [!!] `anc[`, NOT `ancilla[` -- the same pin as `preg_str`, and it was renamed here too.
     `Render.lean` writes `"prepare " ++ sp.pretty ++ " -> anc[" ++ d.pretty ++ "]"`, and the
     reader dispatches on that literal. *)
  | PrepMagic (sp, d) -> [ ind i ^ "prepare " ^ species_pretty sp ^ " -> anc[" ^ pretty d ^ "]" ]
  | PpmRot r ->
      [ ind i ^ "ppmrot(" ^ (if r.pneg then "-" else "") ^ "pi/2^" ^ exp_of r.pexp ^ ") "
        ^ axis_of r.paxis ^ " with " ^ pretty r.pmagic ^ " magic states" ^ " anc["
        ^ pretty r.anc_lo ^ "," ^ pretty r.anc_hi ^ ")" ^ " c[" ^ pretty r.c_lo ^ ","
        ^ pretty r.c_hi ^ ")" ]
  (* [!] ONE KEYWORD AT EVERY LAYER.  `!rev!g` is the AST convention - the
     direction rides on the NAME because a name survives substitution,
     placement, `peval` and fuel exhaustion - but it has no business in an
     artifact a person reads, and `.prog` already has the word: `uncompute`.
     `.qppm`, `.qec` and `.sysprog` now all spell it that way (`Qec_ast.call_pretty`
     is the same rule one layer down). *)
  | Call (nm, args, m) ->
      let argtxt = String.concat ", " (List.map pretty args) in
      let head =
        if String.length nm > 5 && String.sub nm 0 5 = "!rev!" then
          "uncompute " ^ String.sub nm 5 (String.length nm - 5)
        else nm
      in
      [ ind i ^ head ^ "(" ^ argtxt ^ ") " ^ map_of m ]
  | App (a, b) -> render_body i a @ render_body i b
  | Cond (c, b) -> (ind i ^ "when " ^ csite_pretty c ^ ":") :: render_body (i + 2) b
  | CondNot (c, b) -> (ind i ^ "when !" ^ csite_pretty c ^ ":") :: render_body (i + 2) b
  (* A PLACED BLOCK IS NOT ARTIFACT SYNTAX (owner, 2026-09-21; `Parser.lean` refuses it).
     A placement rides on the instruction: an embedded call takes the offset into its own
     map, and anything else under an `Embed` is refused rather than printed as a block. *)
  | Embed (off, Call (nm, args, MapId)) -> render_body i (Call (nm, args, MapShift off))
  | Embed (off, Call (nm, args, MapShift a)) ->
      render_body i (Call (nm, args, MapShift (fold_e (Add (off, a)))))
  | Embed (off, App (a, b)) -> render_body i (App (Embed (off, a), Embed (off, b)))
  | Embed (_, Nop) -> []
  | Embed (off, _) ->
      raise (Refuse ("a placed block `@ shift(" ^ pretty off ^ "):` is not artifact syntax; the placement must ride on a gadget call"))
  | ForRange (v, lo, hi, b) ->
      (ind i ^ "for " ^ pretty lo ^ " <= " ^ v ^ " < " ^ pretty hi ^ ":") :: render_body (i + 2) b
  | ForRangeH (v, lo, hi, b) ->
      (ind i ^ "for " ^ pretty lo ^ " <= " ^ v ^ " < " ^ pretty hi ^ " headfirst:")
      :: render_body (i + 2) b
  | ForRangeDown (v, hi, b) ->
      (ind i ^ "for " ^ pretty hi ^ " > " ^ v ^ " >= 0:") :: render_body (i + 2) b
  | Ite (p, x, y) ->
      (* AN EMPTY BRANCH MUST NOT BE PRINTED AS AN EMPTY BLOCK — a bare `else:`
         under a one-armed `if` is refused by the reader.  A `Nop` THEN-branch is
         printed by NEGATING the predicate. *)
      let xs = render_body (i + 2) x and ys = render_body (i + 2) y in
      if xs = [] && ys = [] then []
      else if ys = [] then (ind i ^ "if " ^ pred_of p ^ ":") :: xs
      else if xs = [] then (ind i ^ "if not " ^ pred_of p ^ ":") :: ys
      else ((ind i ^ "if " ^ pred_of p ^ ":") :: xs) @ [ ind i ^ "else:" ] @ ys
