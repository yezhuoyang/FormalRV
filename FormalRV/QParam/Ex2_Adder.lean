/-
  FormalRV.QParam.Ex2_Adder — **EXERCISE 2: THE PARAMETRIC RIPPLE-CARRY ADDER, TWO LAYERS.**

  ## The claim, and where each half of it lives

  The gadget is the repo's own Cuccaro adder, written parametrically in the circuit-description
  language (`FormalRV/Shor/Program/Gadgets.lean`, entries `MAJ`/`UMA`/`majChain`/`umaChainRev`/
  `adder`). The claim to prove is arithmetic — `|a⟩|b⟩ ↦ |a⟩|a+b mod 2ⁿ⟩, ∀ n, ∀ a, b` — and it is
  therefore NOT a claim about `Circ` at all. It splits, exactly as the two-layer discipline says:

    LAYER 1 (this file, §3-§5) — ELABORATION, `Circ → Circ`, then LOWERING, ground `Circ → Gate`:

        ∀ n q, ∀ fuel ≥ 8, ∀ env aenv,
          (elabAt genv aenv fuel env (call "adder" [n, q])).toGate? env aenv
            = some (cuccaro_n_bit_adder_full n q)

      Nothing quantum. No state, no ket, no bit value. It is a statement that a parametric term
      denotes a particular concrete gate sequence, proved BY THE LOOP RULE at abstract `n`.

    LAYER 2 (`Ex2_AdderCorrect.lean`) — the ARITHMETIC fact about that gate sequence. It is
      `FormalRV.BQAlgo.cuccaro_adder_correct`, which the repo ALREADY PROVES, ∀ bits, ∀ a, b.
      This file does not restate it, does not re-prove it, and cannot state it: nothing declared
      below has a type mentioning a state.

  The composition of the two is the headline, and it is unconditional.

  ## ⚠ THE TRAP THE BRIEF WARNED ABOUT, AND HOW IT IS AVOIDED

  The repo has competing bit-value semantics because people wrote `Circ → (Nat → Bool) → …`
  functions directly on the syntax (`Circ.applyNat`, `GateLang.lean:238`; `Circ.runAt`:910;
  `Circ.denote`:965). Every arithmetic theorem proved through one of those is a theorem about THAT
  interpretation, and none of them transfers to another.

  Not one declaration in this file mentions any of them. The arithmetic reasoning happens on
  `FormalRV.Framework.Gate`, the target IR, where the repo's proof already lives. `Circ` is left
  where it belongs: as syntax that elaborates and lowers.

  ## WHAT "REUSE THE EXISTING GADGET" MEANS HERE, PRECISELY

  This module may not import the Shor column, so it cannot name `Gadgets.shorGadgets`. It therefore
  does NOT hard-code a private adder: every theorem below is stated for an ARBITRARY `genv`
  satisfying `IsCuccaroEnv` (§2) — five `Defines` clauses, each constraining a gadget's FORMALS and
  BODY and nothing else. `shorGadgets` satisfies all five (its entries are reproduced verbatim in
  §2 and the match is `rfl` from any module that can see both), so a caller in the Shor column
  applies these theorems to the shipped library with no hypothesis left over. `cuccaroGadgets`
  below exists only as the INHABITATION witness that the hypothesis is satisfiable — without it
  `IsCuccaroEnv` could be empty and everything here vacuous.

  Likewise the RIGHT-hand side is not a new object: `cuccaro_n_bit_adder_full` is the repo's own
  `Gate`-level adder (`Arithmetic/Cuccaro/CuccaroAdderDef.lean`), the one its correctness and
  resource theorems are about.
-/
import FormalRV.QParam.Elab
import FormalRV.Arithmetic.Cuccaro.CuccaroAdderDef
import FormalRV.Verifier.ProofGate

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParam.Ex2

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework (Gate)
open FormalRV.BQAlgo (cuccaro_MAJ cuccaro_UMA cuccaro_maj_chain cuccaro_uma_chain_reverse
  cuccaro_n_bit_adder_full)

/-! ## §1. A shape lemma the core was missing: the OUTER peel of a descending loop

`Elab.lean` proves `downFrom_succ`, the SEED peel: one more trip changes the accumulator. That is
the rule that falls out of the definition, and it is the wrong one for an induction against a
structurally-recursive target, because the target (`cuccaro_uma_chain_reverse`) recurses on its
OUTERMOST `seq`, not on its innermost seed.

`downFrom_peel` is the missing companion: one more trip wraps one more cell on the OUTSIDE and
SHIFTS the body, exactly mirroring `unrollHead_succ`. Every descending-loop weld needs it. -/

/-- **THE OUTER PEEL for a descending loop.** `downFrom g seed (n+1)` is `downFrom` of the SHIFTED
    body, followed by cell `0` — at an ABSTRACT body, an ABSTRACT seed and an ABSTRACT trip
    count. This is the descending analogue of `unrollHead_succ`, and it is what makes induction
    against a `q ↦ q+2` structural recursion go through. -/
theorem downFrom_peel (g : Nat → Circ) (seed : Circ) (n : Nat) :
    downFrom g seed (n + 1) = (downFrom (fun k => g (k + 1)) seed n ⨾ g 0) := by
  simp only [downFrom, List.range_succ_eq_map, List.reverse_cons, ← List.map_reverse,
    List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map, Nat.succ_eq_add_one]

theorem unrollDown_peel (g : Nat → Circ) (n : Nat) :
    unrollDown g (n + 1) = (downFrom (fun k => g (k + 1)) .skip n ⨾ g 0) :=
  downFrom_peel g .skip n

/-! ## §2. The gadget interface

The five entries of the shipped Cuccaro library, reproduced VERBATIM from
`FormalRV/Shor/Program/Gadgets.lean:52-79` (bodies, parameter lists and names identical). They are
written out because this module may not import the Shor column; `IsCuccaroEnv` then turns them
from a private copy into a HYPOTHESIS about the caller's environment. -/

private def v (s : String) : GExpr := .var s
private def n1 : GExpr := .lit 1
private def n2 : GExpr := .lit 2

/-- `majority: CX c b ; CX c a ; CCX a b c` (Gadgets.lean:53-54). -/
def majDef : GadgetDef where
  name := "MAJ"; params := ["a","b","c"]
  doc := "majority: CX c b ; CX c a ; CCX a b c"
  body := .CX (v "c") (v "b") ⨾ .CX (v "c") (v "a") ⨾ .CCX (v "a") (v "b") (v "c")

/-- `unmajority-and-add: CCX a b c ; CX c a ; CX a b` (Gadgets.lean:55-56). -/
def umaDef : GadgetDef where
  name := "UMA"; params := ["a","b","c"]
  doc := "unmajority-and-add: CCX a b c ; CX c a ; CX a b"
  body := .CCX (v "a") (v "b") (v "c") ⨾ .CX (v "c") (v "a") ⨾ .CX (v "a") (v "b")

/-- The triple of wire expressions the `k`-th ripple cell acts on: `q+2k`, `q+2k+1`, `q+2k+2`. -/
private def tripleArgs : List GExpr :=
  [ .add (v "q") (.mul n2 (v "k"))
  , .add (.add (v "q") (.mul n2 (v "k"))) n1
  , .add (.add (v "q") (.mul n2 (v "k"))) n2 ]

/-- The same triple AFTER the chain's `q` parameter has been literalised — i.e. what `substE`
    actually leaves inside the loop body. The loop binder `k` is still a `var`: substitution
    filters the binder out, which is the capture-avoidance the language promises. -/
private def tripleAt (q : Nat) : List GExpr :=
  [ .add (.lit q) (.mul n2 (v "k"))
  , .add (.add (.lit q) (.mul n2 (v "k"))) n1
  , .add (.add (.lit q) (.mul n2 (v "k"))) n2 ]

/-- `MAJ` on the triple at `q+2k`, ascending — HEAD-FIRST (Gadgets.lean:61-65). The loop
    CONSTRUCTOR is load-bearing: see `maj_chain_needs_forRangeH` (§6). -/
def majChainDef : GadgetDef where
  name := "majChain"; params := ["n","q"]
  doc := "MAJ on the triple at q+2k, ascending (HEAD-FIRST: matches cuccaro_maj_chain's seq association)"
  body := .forRangeH "k" (.lit 0) (v "n") (.call "MAJ" tripleArgs MapExpr.idM)

/-- `UMA` on the triple at `q+2k`, DESCENDING `k` (Gadgets.lean:71-75). -/
def umaChainRevDef : GadgetDef where
  name := "umaChainRev"; params := ["n","q"]
  doc := "UMA on the triple at q+2k, descending k"
  body := .forRangeDown "k" (v "n") (.call "UMA" tripleArgs MapExpr.idM)

/-- `n`-bit Cuccaro ripple-carry adder at `q` (Gadgets.lean:78-79). -/
def adderDef : GadgetDef where
  name := "adder"; params := ["n","q"]
  doc := "n-bit Cuccaro ripple-carry adder at q"
  body := .call "majChain" [v "n", v "q"] MapExpr.idM ⨾ .call "umaChainRev" [v "n", v "q"] MapExpr.idM

/-- **`genv` DEFINES `nm` WITH THESE FORMALS AND THIS BODY.**

    ⚠ **A LANGUAGE DEFECT THIS EXERCISE EXPOSED, AND THE REPAIR.** The obvious way to say "the
    caller's library contains this gadget" is `genv.find nm = some someGadgetDef`. That is WRONG,
    and it cost a build cycle to find out: `GadgetDef` carries a `doc : String` field in the SAME
    record as `params` and `body`, so record equality is sensitive to PROSE. The first version of
    `IsCuccaroEnv` below was stated that way and failed against the shipped `shorGadgets` on
    `majChain` alone — not because the circuit differed (it is identical) but because I had
    abbreviated a docstring. Editing a comment would silently un-satisfy the hypothesis of every
    weld in the repo stated this way.

    `Defines` constrains exactly what elaboration reads — `params` and `body` — and nothing else. -/
def Defines (genv : GadgetEnv) (nm : String) (ps : List String) (bd : Circ) : Prop :=
  ∃ d, genv.find nm = some d ∧ d.params = ps ∧ d.body = bd

/-- **THE HYPOTHESIS ON THE CALLER'S GADGET LIBRARY.** Everything below is proved for any `genv`
    that defines the five Cuccaro gadgets with the shipped formals and bodies. Nothing here assumes
    `genv` is *only* those five — a library may contain arbitrarily many other gadgets — and
    nothing here constrains their documentation. -/
structure IsCuccaroEnv (genv : GadgetEnv) : Prop where
  maj  : Defines genv "MAJ"         majDef.params         majDef.body
  uma  : Defines genv "UMA"         umaDef.params         umaDef.body
  majC : Defines genv "majChain"    majChainDef.params    majChainDef.body
  umaC : Defines genv "umaChainRev" umaChainRevDef.params umaChainRevDef.body
  add  : Defines genv "adder"       adderDef.params       adderDef.body

/-- **NON-VACUITY WITNESS.** `IsCuccaroEnv` is inhabited, so no theorem below is vacuous. -/
def cuccaroGadgets : GadgetEnv := [majDef, umaDef, majChainDef, umaChainRevDef, adderDef]

theorem isCuccaroEnv_cuccaroGadgets : IsCuccaroEnv cuccaroGadgets :=
  { maj  := ⟨majDef,         rfl, rfl, rfl⟩
  , uma  := ⟨umaDef,         rfl, rfl, rfl⟩
  , majC := ⟨majChainDef,    rfl, rfl, rfl⟩
  , umaC := ⟨umaChainRevDef, rfl, rfl, rfl⟩
  , add  := ⟨adderDef,       rfl, rfl, rfl⟩ }

/-! ## §3. LAYER 1 — elaboration

Everything in this section has type `… → Circ`. Nothing quantum can be said with it. -/

/-- The elaborated MAJ cell: three ground gates on wires `a`, `b`, `c`. -/
def majCell (a b c : Nat) : Circ :=
  .CX (.lit c) (.lit b) ⨾ .CX (.lit c) (.lit a) ⨾ .CCX (.lit a) (.lit b) (.lit c)

/-- The elaborated UMA cell. -/
def umaCell (a b c : Nat) : Circ :=
  .CCX (.lit a) (.lit b) (.lit c) ⨾ .CX (.lit c) (.lit a) ⨾ .CX (.lit a) (.lit b)

/-- The `k`-th MAJ cell of a chain based at `q`. -/
def majCells (q k : Nat) : Circ := majCell (q + 2 * k) (q + 2 * k + 1) (q + 2 * k + 2)

/-- The `k`-th UMA cell of a chain based at `q`. -/
def umaCells (q k : Nat) : Circ := umaCell (q + 2 * k) (q + 2 * k + 1) (q + 2 * k + 2)

variable (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv) (f : Nat)

/-- **THE CALL RULE, THROUGH `Defines`.** `Elab.elab_call` needs a full `GadgetDef` equation; this
    is the same rule under the doc-insensitive hypothesis, and it is the ONLY place `Defines` is
    eliminated. -/
theorem elab_call_of_Defines {nm : String} {ps : List String} {bd : Circ}
    (h : Defines genv nm ps bd) (args : List GExpr) :
    elabAt genv aenv (f + 1) env (.call nm args MapExpr.idM)
      = elabAt genv aenv f env
          (bd.substE (ps.zip (args.map (fun e => GExpr.lit (e.eval env aenv))))) := by
  obtain ⟨d, hf, hp, hb⟩ := h
  rw [elab_call_idM genv aenv f env hf args (m := MapExpr.idM) rfl, hp, hb]

/-- **CELL RULE (MAJ).** Stated at ABSTRACT argument EXPRESSIONS: the call rule literalises them in
    the caller's environment, and the resulting cell depends on the arguments only through their
    values. `f + 4` is the exact fuel a `call` to a depth-3 body costs, and `f` ranges over all of
    `Nat`, so this covers every fuel `≥ 4`. -/
theorem elab_MAJ (h : IsCuccaroEnv genv) (a b c : GExpr) :
    elabAt genv aenv (f + 4) env (.call "MAJ" [a, b, c] MapExpr.idM)
      = majCell (a.eval env aenv) (b.eval env aenv) (c.eval env aenv) := by
  show elabAt genv aenv ((f + 3) + 1) env (.call "MAJ" [a, b, c] MapExpr.idM) = _
  rw [elab_call_of_Defines genv aenv env (f + 3) h.maj]
  rfl

/-- **CELL RULE (UMA).** -/
theorem elab_UMA (h : IsCuccaroEnv genv) (a b c : GExpr) :
    elabAt genv aenv (f + 4) env (.call "UMA" [a, b, c] MapExpr.idM)
      = umaCell (a.eval env aenv) (b.eval env aenv) (c.eval env aenv) := by
  show elabAt genv aenv ((f + 3) + 1) env (.call "UMA" [a, b, c] MapExpr.idM) = _
  rw [elab_call_of_Defines genv aenv env (f + 3) h.uma]
  rfl

/-- The `k`-th cell of a MAJ chain, as the loop body actually presents it: a `call` whose arguments
    are the substituted index expressions, elaborated with the binder bound to `m`. -/
private theorem elab_MAJ_cell (h : IsCuccaroEnv genv) (q m : Nat) :
    elabAt genv aenv (f + 4) (("k", m) :: env) (.call "MAJ" (tripleAt q) MapExpr.idM) = majCells q m := by
  show elabAt genv aenv (f + 4) (("k", m) :: env)
      (.call "MAJ" [ .add (.lit q) (.mul n2 (v "k"))
                   , .add (.add (.lit q) (.mul n2 (v "k"))) n1
                   , .add (.add (.lit q) (.mul n2 (v "k"))) n2 ] MapExpr.idM) = _
  rw [elab_MAJ genv aenv (("k", m) :: env) f h]
  rfl

private theorem elab_UMA_cell (h : IsCuccaroEnv genv) (q m : Nat) :
    elabAt genv aenv (f + 4) (("k", m) :: env) (.call "UMA" (tripleAt q) MapExpr.idM) = umaCells q m := by
  show elabAt genv aenv (f + 4) (("k", m) :: env)
      (.call "UMA" [ .add (.lit q) (.mul n2 (v "k"))
                   , .add (.add (.lit q) (.mul n2 (v "k"))) n1
                   , .add (.add (.lit q) (.mul n2 (v "k"))) n2 ] MapExpr.idM) = _
  rw [elab_UMA genv aenv (("k", m) :: env) f h]
  rfl

/-- **THE LOOP RULE, APPLIED (ascending MAJ chain).** ∀ n — the loop bound is an abstract `Nat` and
    nothing is unrolled by evaluation; `elab_forRangeH` turns the constructor into the shape and the
    cell rule fills in each cell. -/
theorem elab_majChain (h : IsCuccaroEnv genv) (n q : Nat) :
    elabAt genv aenv (f + 6) env (.call "majChain" [.lit n, .lit q] MapExpr.idM)
      = unrollHead (majCells q) n := by
  show elabAt genv aenv ((f + 5) + 1) env (.call "majChain" [.lit n, .lit q] MapExpr.idM) = _
  rw [elab_call_of_Defines genv aenv env (f + 5) h.majC]
  show elabAt genv aenv ((f + 4) + 1) env
        (.forRangeH "k" (.lit 0) (.lit n) (.call "MAJ" (tripleAt q) MapExpr.idM)) = _
  rw [elab_forRangeH genv aenv (f + 4) env]
  show unrollHead (fun k =>
      elabAt genv aenv (f + 4) (("k", 0 + k) :: env) (.call "MAJ" (tripleAt q) MapExpr.idM)) n = _
  congr 1
  funext k
  rw [elab_MAJ_cell genv aenv env f h, Nat.zero_add]

/-- **THE LOOP RULE, APPLIED (descending UMA chain).** -/
theorem elab_umaChainRev (h : IsCuccaroEnv genv) (n q : Nat) :
    elabAt genv aenv (f + 6) env (.call "umaChainRev" [.lit n, .lit q] MapExpr.idM)
      = unrollDown (umaCells q) n := by
  show elabAt genv aenv ((f + 5) + 1) env (.call "umaChainRev" [.lit n, .lit q] MapExpr.idM) = _
  rw [elab_call_of_Defines genv aenv env (f + 5) h.umaC]
  show elabAt genv aenv ((f + 4) + 1) env
        (.forRangeDown "k" (.lit n) (.call "UMA" (tripleAt q) MapExpr.idM)) = _
  rw [elab_forRangeDown genv aenv (f + 4) env]
  show unrollDown (fun k =>
      elabAt genv aenv (f + 4) (("k", k) :: env) (.call "UMA" (tripleAt q) MapExpr.idM)) n = _
  congr 1
  funext k
  rw [elab_UMA_cell genv aenv env f h]

/-- **THE ADDER, ELABORATED — ∀ n.** The whole Layer-1 story in one equation: a `call` to a
    parametric gadget denotes the ascending MAJ shape followed by the descending UMA shape. -/
theorem elab_adder (h : IsCuccaroEnv genv) (n q : Nat) :
    elabAt genv aenv (f + 8) env (.call "adder" [.lit n, .lit q] MapExpr.idM)
      = (unrollHead (majCells q) n ⨾ unrollDown (umaCells q) n) := by
  show elabAt genv aenv ((f + 7) + 1) env (.call "adder" [.lit n, .lit q] MapExpr.idM) = _
  rw [elab_call_of_Defines genv aenv env (f + 7) h.add]
  show elabAt genv aenv ((f + 6) + 1) env
        (.call "majChain" [.lit n, .lit q] MapExpr.idM ⨾ .call "umaChainRev" [.lit n, .lit q] MapExpr.idM) = _
  rw [elab_seq genv aenv (f + 6) env, elab_majChain genv aenv env f h,
    elab_umaChainRev genv aenv env f h]

/-- **FUEL SATURATION FOR A PROGRAM WITH CALLS.** `Elab.elab_saturates` is restricted to the
    call-free fragment and CANNOT be applied here (`(.call "adder" …).hasCall = true`). But
    `elab_adder`'s right-hand side does not mention `f`, so raising the fuel above 8 is a no-op for
    this program — proved, not assumed. -/
theorem elab_adder_saturates (h : IsCuccaroEnv genv) (n q : Nat) (f f' : Nat) :
    elabAt genv aenv (f + 8) env (.call "adder" [.lit n, .lit q] MapExpr.idM)
      = elabAt genv aenv (f' + 8) env (.call "adder" [.lit n, .lit q] MapExpr.idM) := by
  rw [elab_adder genv aenv env f h, elab_adder genv aenv env f' h]

/-! ## §4. LOWERING — ground `Circ` ⟶ the target IR `Gate`

Still nothing quantum: `Circ.toGate?` is the shipped `Circ → Option Gate` lowering, and `Gate` is
a syntax too. This section is the bridge that lets Layer 2 be somebody else's theorem. -/

theorem toGate?_majCell (a b c : Nat) :
    Circ.toGate? env aenv (majCell a b c) = some (cuccaro_MAJ a b c) := rfl

theorem toGate?_umaCell (a b c : Nat) :
    Circ.toGate? env aenv (umaCell a b c) = some (cuccaro_UMA a b c) := rfl

/-- Shifting the base of a MAJ chain by one cell is shifting `q` by two wires. -/
private theorem majCells_shift (q k : Nat) : majCells q (k + 1) = majCells (q + 2) k := by
  have e : q + 2 * (k + 1) = q + 2 + 2 * k := by omega
  simp only [majCells, e]

private theorem umaCells_shift (q k : Nat) : umaCells q (k + 1) = umaCells (q + 2) k := by
  have e : q + 2 * (k + 1) = q + 2 + 2 * k := by omega
  simp only [umaCells, e]

/-- **THE ASCENDING CHAIN LOWERS, ∀ n.** Induction on the trip count, generalising the base wire —
    `unrollHead_succ` peels the head and shifts the body, which is exactly how
    `cuccaro_maj_chain` recurses. No width is instantiated. -/
theorem toGate?_unrollHead_majCells :
    ∀ (n q : Nat), Circ.toGate? env aenv (unrollHead (majCells q) n)
      = some (cuccaro_maj_chain n q) := by
  intro n
  induction n with
  | zero => intro q; rfl
  | succ n ih =>
      intro q
      rw [unrollHead_succ]
      have hshift : (fun k => majCells q (k + 1)) = majCells (q + 2) :=
        funext (majCells_shift q)
      rw [hshift]
      show (match Circ.toGate? env aenv (majCells q 0),
                  Circ.toGate? env aenv (unrollHead (majCells (q + 2)) n) with
            | some g, some h => some (Gate.seq g h)
            | _, _ => none) = _
      rw [ih (q + 2)]
      rfl

/-- **THE DESCENDING CHAIN LOWERS, ∀ n.** This is the one that needed `downFrom_peel` (§1): the
    seed peel `Elab.downFrom_succ` cannot drive this induction. -/
theorem toGate?_unrollDown_umaCells :
    ∀ (n q : Nat), Circ.toGate? env aenv (unrollDown (umaCells q) n)
      = some (cuccaro_uma_chain_reverse n q) := by
  intro n
  induction n with
  | zero => intro q; rfl
  | succ n ih =>
      intro q
      rw [unrollDown_peel]
      have hshift : (fun k => umaCells q (k + 1)) = umaCells (q + 2) :=
        funext (umaCells_shift q)
      rw [hshift]
      show (match Circ.toGate? env aenv (downFrom (umaCells (q + 2)) .skip n),
                  Circ.toGate? env aenv (umaCells q 0) with
            | some g, some h => some (Gate.seq g h)
            | _, _ => none) = _
      rw [show downFrom (umaCells (q + 2)) Circ.skip n = unrollDown (umaCells (q + 2)) n from rfl,
        ih (q + 2)]
      rfl

/-! ## §5. THE LAYER-1 HEADLINE -/

/-- **★ THE PARAMETRIC ADDER DENOTES THE REPO'S CUCCARO ADDER — ∀ n, ∀ q, ∀ fuel ≥ 8, ∀ env, ∀ aenv,
    for ANY gadget library containing the shipped Cuccaro entries.**

    Read it as: elaborate (Layer 1), then lower to the target IR. The right-hand side is
    `FormalRV.BQAlgo.cuccaro_n_bit_adder_full`, the object the repo's arithmetic and resource
    theorems are already about — so this equation is the ONLY thing that had to be proved to give
    the parametric program a correctness theorem.

    Nothing here is instantiated: `n` is an abstract `Nat`, and the proof is the loop rule plus one
    induction per chain. -/
theorem adder_lowers_to_cuccaro (h : IsCuccaroEnv genv) (n q : Nat) :
    Circ.toGate? env aenv (elabAt genv aenv (f + 8) env (.call "adder" [.lit n, .lit q] MapExpr.idM))
      = some (cuccaro_n_bit_adder_full n q) := by
  rw [elab_adder genv aenv env f h]
  show (match Circ.toGate? env aenv (unrollHead (majCells q) n),
              Circ.toGate? env aenv (unrollDown (umaCells q) n) with
        | some g, some h => some (Gate.seq g h)
        | _, _ => none) = _
  rw [toGate?_unrollHead_majCells aenv env n q, toGate?_unrollDown_umaCells aenv env n q]
  rfl

/-! ## §6. NEGATIVE CONTROLS — attributable, and each aimed at a specific way to be wrong

Each control fixes a SINGLE deviation and shows the weld breaks. They are small closed terms; that
is appropriate for a refutation, and they are the only closed terms in the file. -/

/-- **CONTROL 1 — the loop CONSTRUCTOR is load-bearing.** `Gadgets.lean` documents `forRange` and
    `forRangeH` as "identical in action", and they are on any Layer-2 reading. But they elaborate to
    different `seq` ASSOCIATIONS, and `cuccaro_maj_chain` recurses right-nested — so writing
    `majChain` with `forRange` would lower to a `Gate` that is not the repo's chain, and every
    downstream theorem would silently be about a different object. Witnessed at `n = 2`, where the
    only difference is associativity. -/
theorem maj_chain_needs_forRangeH (q : Nat) :
    Circ.toGate? env aenv (unrollAsc (majCells q) 2) ≠ some (cuccaro_maj_chain 2 q) := by
  intro hEq
  simp only [unrollAsc, List.range_succ, List.range_zero, List.foldl_nil, List.foldl_cons,
    List.foldl_append, Circ.toGate?, majCells, majCell, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, cuccaro_maj_chain,
    cuccaro_MAJ] at hEq
  injection hEq with hEq
  injection hEq with h1 _
  injection h1 with h2 _
  exact Gate.noConfusion h2

/-- **CONTROL 2 — the DESCENDING chain is load-bearing.** Running the UMA chain ascending
    (`unrollHead`, the same shape the MAJ chain uses) does NOT give `cuccaro_uma_chain_reverse`:
    the cells come out in the opposite order, so the carries unwind the wrong way. Witnessed at
    `n = 2`. -/
theorem uma_chain_needs_descending (q : Nat) :
    Circ.toGate? env aenv (unrollHead (umaCells q) 2) ≠ some (cuccaro_uma_chain_reverse 2 q) := by
  intro hEq
  simp only [unrollHead, List.range_succ, List.range_zero, List.foldr_nil, List.foldr_cons,
    List.foldr_append, Circ.toGate?, umaCells, umaCell, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, cuccaro_uma_chain_reverse,
    cuccaro_UMA] at hEq
  injection hEq with hEq
  injection hEq with h1 _
  injection h1 with h2 _
  exact Gate.noConfusion h2

/-- **CONTROL 3 — the WIRE ASSIGNMENT inside a cell is load-bearing.** The MAJ cell is
    `CX c b ; CX c a ; CCX a b c`; permuting the two controls of the final Toffoli is a
    same-gate-count, same-T-count mis-wiring, and it is refuted. This is the control a resource
    theorem could never provide. -/
theorem majCell_wiring_is_load_bearing (a b c : Nat) (hab : a ≠ b) :
    Circ.toGate? env aenv (.CX (.lit c) (.lit b) ⨾ .CX (.lit c) (.lit a) ⨾ .CCX (.lit b) (.lit a) (.lit c))
      ≠ some (cuccaro_MAJ a b c) := by
  intro hEq
  simp only [Circ.toGate?, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, cuccaro_MAJ] at hEq
  injection hEq with hEq
  injection hEq with _ h1
  injection h1 with _ h2
  injection h2 with h3 _
  exact hab h3.symm

/-- **CONTROL 4 — `Elab.depth` UNDERESTIMATES THE FUEL BY A FACTOR OF EIGHT, and the failure is
    SILENT.**

    `Elab.lean` records in prose that fuel saturation cannot extend past a `call`. Here is the
    quantified instance, and it is worse than "the bound is loose": `depth` of the whole adder
    program is **1**, the fuel actually required is **8**, and at `depth` fuel the program does not
    merely stay partly parametric — it lowers to `none`. That `none` is the whole content: a TOTAL
    lowering (`Circ.toGate!`, definitionally `(toGate? …).getD .I`) would turn it into `Gate.I`, so
    any correctness theorem stated through the total variant at an under-estimated fuel would be a
    true theorem about the IDENTITY CIRCUIT. The conjunct exhibiting that is deliberately NOT stated
    here: this suite must survive the TIER-1 deletion of `Circ.toGate!` that it licenses.

    The root cause is structural: the fuel a `call` needs is a property of the GADGET ENVIRONMENT,
    and `depth : Circ → Nat` cannot see the environment. No function of the term alone can supply
    it. That is why `elab_adder`'s `f + 8` is written as a fuel SHAPE and not derived from a
    measure. -/
theorem depth_underestimates_fuel_silently (h : IsCuccaroEnv genv) (n q : Nat) :
    depth (Circ.call "adder" [.lit n, .lit q] MapExpr.idM) = 1
    ∧ elabAt genv aenv 1 env (.call "adder" [.lit n, .lit q] MapExpr.idM)
        = (Circ.call "majChain" [.lit n, .lit q] MapExpr.idM ⨾ Circ.call "umaChainRev" [.lit n, .lit q] MapExpr.idM)
    ∧ Circ.toGate? env aenv (elabAt genv aenv 1 env (.call "adder" [.lit n, .lit q] MapExpr.idM)) = none := by
  have hb : elabAt genv aenv 1 env (Circ.call "adder" [.lit n, .lit q] MapExpr.idM)
      = (Circ.call "majChain" [.lit n, .lit q] MapExpr.idM ⨾ Circ.call "umaChainRev" [.lit n, .lit q] MapExpr.idM) := by
    show elabAt genv aenv (0 + 1) env (Circ.call "adder" [.lit n, .lit q] MapExpr.idM) = _
    rw [elab_call_of_Defines genv aenv env 0 h.add]
    rfl
  exact ⟨rfl, hb, by rw [hb]; rfl⟩

/-- **CONTROL 5 — the guard is not vacuous in the other direction: `IsCuccaroEnv` really does
    constrain the environment.** An environment missing `adder` does not satisfy it. -/
theorem not_isCuccaroEnv_nil : ¬ IsCuccaroEnv [] := by
  intro h
  obtain ⟨d, hbad, _, _⟩ := h.add
  simp [GadgetEnv.find] at hbad

end FormalRV.QParam.Ex2

#verify_clean FormalRV.QParam.Ex2.downFrom_peel
#verify_clean FormalRV.QParam.Ex2.unrollDown_peel
#verify_clean FormalRV.QParam.Ex2.isCuccaroEnv_cuccaroGadgets
#verify_clean FormalRV.QParam.Ex2.elab_call_of_Defines
#verify_clean FormalRV.QParam.Ex2.elab_MAJ
#verify_clean FormalRV.QParam.Ex2.elab_UMA
#verify_clean FormalRV.QParam.Ex2.elab_majChain
#verify_clean FormalRV.QParam.Ex2.elab_umaChainRev
#verify_clean FormalRV.QParam.Ex2.elab_adder
#verify_clean FormalRV.QParam.Ex2.elab_adder_saturates
#verify_clean FormalRV.QParam.Ex2.toGate?_majCell
#verify_clean FormalRV.QParam.Ex2.toGate?_umaCell
#verify_clean FormalRV.QParam.Ex2.toGate?_unrollHead_majCells
#verify_clean FormalRV.QParam.Ex2.toGate?_unrollDown_umaCells
#verify_clean FormalRV.QParam.Ex2.adder_lowers_to_cuccaro
#verify_clean FormalRV.QParam.Ex2.maj_chain_needs_forRangeH
#verify_clean FormalRV.QParam.Ex2.uma_chain_needs_descending
#verify_clean FormalRV.QParam.Ex2.majCell_wiring_is_load_bearing
#verify_clean FormalRV.QParam.Ex2.depth_underestimates_fuel_silently
#verify_clean FormalRV.QParam.Ex2.not_isCuccaroEnv_nil
