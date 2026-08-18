import FormalRV.Shor.ProgramAdapters.SignedFeedForwardOrder

/-!
# ★★★★★★ `LoweringCert` — the six vacuity defects BLOCKED BY DESIGN, one field each

This thread produced six distinct ways to state a true-but-empty theorem about the frozen program.
Every one was caught by AUDIT, after the theorem was written and believed.  Documentation does not stop
that; a structure whose fields cannot be supplied vacuously does.

`LoweringCert` is that structure.  **Each field corresponds to exactly one historic defect, and the
defect's characteristic proof cannot inhabit it.**

| # | defect, as it actually occurred | field that blocks it |
|---|---|---|
| 1 | `none = none` — `toBaseCom` refuses `.call`, both sides `none` | `com` + `hLowers : … = some com` |
| 2 | `some Com.cskip` — a zero-trip loop lowers to the empty program | `hOps : 0 < comOps com` |
| 3 | `useq` head / `≠ cskip` — the head comes from the FOLD SEED | `hOps` (a `useq` of `cskip`s has 0 ops) |
| 4 | `∃ u, … Com.embedU u` — an identity `UCom` satisfies it | `com` is a **FIELD**, not an existential |
| 5 | degenerate parameters — measured at `bits = n = D = 1` | `hLoops : loopsRun … = true` |
| 6 | under-fuelled `instantiate` ⇒ leftover calls ⇒ `none` | `hCallFree : … .hasCall = false` |

## The two design moves that do the work

**(a) The witness is a FIELD.**  Defect 4 was an existential that never said what the unitary was.  A
field must be supplied with a concrete term, so the whole `∃`-hiding class disappears — you cannot
write `LoweringCert` without producing the actual `BaseCom`.

**(b) Non-triviality is a COUNT, not a shape.**  `≠ cskip` and "has a `useq` head" are shape tests, and
the repo already retired one for being satisfied by a gateless loop.  `comOps` counts `embedU` and
`meas` LEAVES: `cskip` is 0, and `useq cskip cskip` is 0.  One field retires both shape tests.

## ⚠ WHAT IT DOES NOT BLOCK

Offset-blind wire comparison (the seventh shape, found last) is not a property of the lowering, so it
cannot be a field here.  It is blocked instead by §4 exposing ONLY offset-threading collectors, so an
offset-blind traversal has to be written from scratch rather than reused.

And a `LoweringCert` says the program LOWERS to a non-trivial `BaseCom` at non-degenerate parameters.
It says nothing about what that `BaseCom` computes — the contract gap is orthogonal and untouched.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedTopLevel

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.CircBaseComBridge
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline

set_option autoImplicit false

/-! ## §1. THE NON-TRIVIALITY MEASURE — a count, not a shape -/

/-- Operations in a lowered program: `embedU` and `meas` LEAVES.

⚠ `cskip` is 0 and `useq cskip cskip` is 0, which is exactly why this retires both `≠ Com.cskip` and
"has a `useq` head" — the two shape tests this thread was fooled by. -/
def comOps {dim : Nat} : BaseCom dim → Nat
  | .cskip => 0
  | .useq a b => comOps a + comOps b
  | .embedU _ => 1
  | .meas _ a b => 1 + comOps a + comOps b

/-- **★★★★★ THE COUNT DEFEATS THE TWO RETIRED SHAPE TESTS.**

A nested `useq` of `cskip`s passes `≠ Com.cskip` and has a `useq` head, and `comOps` gives 0.  So the
field `0 < comOps` cannot be discharged by the programs that fooled the earlier controls. -/
theorem comOps_kills_the_shape_tests {dim : Nat} :
    comOps (Com.useq (Com.useq Com.cskip Com.cskip) Com.cskip : BaseCom dim) = 0
      ∧ (Com.useq (Com.useq Com.cskip Com.cskip) Com.cskip : BaseCom dim) ≠ Com.cskip := by
  refine ⟨rfl, ?_⟩
  intro h
  simp at h

/-- **★ AND IT IS POSITIVE ON A REAL GATE**, so the field is satisfiable rather than a wall. -/
theorem comOps_positive_on_a_gate {dim : Nat} (u : UCom BaseUnitary dim) :
    0 < comOps (Com.embedU u : BaseCom dim) := Nat.zero_lt_one

/-! ## §2. THE NON-DEGENERACY CHECK — every loop actually runs -/

/-- Does every loop in `c` have a POSITIVE trip count at `env`?  Walks binders exactly as the lowering
does, so a `#guard`-passing program has no empty loop anywhere.

⚠ This is the field that would have stopped me measuring the frozen program at `bits = n = D = 1`. -/
def loopsRun (aenv : ArrEnv) : VarEnv → Circ → Bool
  | env, .forRange v lo hi b =>
      let l := lo.eval env aenv
      let h := hi.eval env aenv
      decide (l < h) && (List.range (h - l)).all (fun k => loopsRun aenv ((v, l + k) :: env) b)
  | env, .forRangeH v lo hi b =>
      let l := lo.eval env aenv
      let h := hi.eval env aenv
      decide (l < h) && (List.range (h - l)).all (fun k => loopsRun aenv ((v, l + k) :: env) b)
  | env, .forRangeDown v hi b =>
      let h := hi.eval env aenv
      decide (0 < h) && (List.range h).all (fun k => loopsRun aenv ((v, k) :: env) b)
  | env, .seq a b => loopsRun aenv env a && loopsRun aenv env b
  | env, .ite _ a b => loopsRun aenv env a && loopsRun aenv env b
  | env, .cif _ b => loopsRun aenv env b
  | env, .ctrl _ b => loopsRun aenv env b
  | env, .embed _ b => loopsRun aenv env b
  | env, .inv b => loopsRun aenv env b
  | _, _ => true

/-- **★ THE CHECK DISCRIMINATES** — a zero-trip loop is rejected, a positive one accepted. -/
theorem loopsRun_discriminates (aenv : ArrEnv) :
    loopsRun aenv [] (Circ.forRange "i" (.lit 0) (.lit 0) (Circ.X (.lit 0))) = false
      ∧ loopsRun aenv [] (Circ.forRange "i" (.lit 0) (.lit 1) (Circ.X (.lit 0))) = true :=
  ⟨rfl, rfl⟩

/-! ## §3. ★★★★★★ THE CERTIFICATE -/

/-- **★★★★★★ EVERY CLAIM THAT A FROZEN PROGRAM LOWERS MUST CARRY ONE OF THESE.**

Six fields, six historic defects.  None of them can be discharged by the proof that produced the
defect: `none` cannot inhabit `com`, `cskip` and gateless `useq` chains fail `hOps`, an existential
cannot hide behind a field, degenerate parameters fail `hLoops`, and an under-fuelled expansion fails
`hCallFree`. -/
structure LoweringCert (dim : Nat) where
  /-- The source program, as frozen. -/
  src : Circ
  /-- Expansion fuel.  ⚠ `expand`'s fuel is CALL DEPTH — not `instantiate`'s structural depth, nor
  `costN?`'s control depth.  `hCallFree` checks it rather than trusting the choice. -/
  fuel : Nat
  env : VarEnv
  aenv : ArrEnv
  /-- **D6** — the expansion really is call-free.  Blocks the under-fuelling that silently leaves calls
  and makes the lowering `none`. -/
  hCallFree : (Circ.expand envReady fuel src).hasCall = false
  /-- **D1 + D4** — the lowered program, as a FIELD.  `none` cannot inhabit it, and no existential can
  hide what it is. -/
  com : BaseCom dim
  hLowers : (Circ.expand envReady fuel src).toBaseCom aenv dim env 0 = some com
  /-- **D2 + D3** — it actually does something.  Retires `≠ cskip` and the `useq`-head test together. -/
  hOps : 0 < comOps com
  /-- **D5** — no loop is empty at these parameters. -/
  hLoops : loopsRun aenv env (Circ.expand envReady fuel src) = true

/-! ## §4. THE OFFSET-SAFE COLLECTORS — the seventh shape, blocked by exposure -/

/-- **⚠★★★★★ THE ONLY WIRE COLLECTOR THIS LAYER EXPOSES.**

Defect 7 was comparing wire indices across `.embed` frames.  It is not a property of the lowering, so
it cannot be a `LoweringCert` field.  It is blocked instead by making the offset-threading version the
one that is available: `wiresOf` accumulates `o` at every `.embed`, so reusing it is automatically
correct and writing an offset-blind traversal takes deliberate effort.

⚠ `instantiate` PRESERVES `.embed` rather than flattening it, so this matters on real objects — the
frozen program has four non-zero embeds. -/
def wiresOf (off : Nat) : Circ → List Nat
  | .measure q _ => [off + eL q]
  | .X q | .H q => [off + eL q]
  | .Rz q _ => [off + eL q]
  | .CX a b => [off + eL a, off + eL b]
  | .CCX a b c => [off + eL a, off + eL b, off + eL c]
  | .embed o b => wiresOf (off + eL o) b
  | .cif c b => (off + eL c) :: wiresOf off b
  | .ctrl q b => (off + eL q) :: wiresOf off b
  | .inv b => wiresOf off b
  | .seq a b => wiresOf off a ++ wiresOf off b
  | .ite _ a b => wiresOf off a ++ wiresOf off b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => wiresOf off b
  | _ => []

/-- **⚠★★★★★ AND THE OFFSET IS LOAD-BEARING** — the same body under `embed 5` reports different wires.
An offset-blind collector would report the same list for both, which is precisely the defect. -/
theorem the_embed_offset_changes_the_wires :
    wiresOf 0 (Circ.X (.lit 2)) = [2]
      ∧ wiresOf 0 (Circ.embed (.lit 5) (Circ.X (.lit 2))) = [7] := ⟨rfl, rfl⟩

/-! ## §5. ★★★★★★ THE CERTIFICATE IS INHABITED BY A REAL FROZEN GADGET -/

/-- A frozen call site with concrete arguments — `cxCascade` at width 1, the gadget whose lowering was
pinned to a named `CNOT` in `SignedTransportGateWitness`. -/
def cxSrc : Circ := Circ.call "cxCascade" [.lit 1, .lit 1, .lit 4, .lit 1, .lit 9] MapExpr.idM

/-- **★★★★★★ THE SIX FIELDS ARE ALL DISCHARGED BY `rfl` ON A REAL FROZEN GADGET.**

⚠ Inhabitation is the point.  A structure nothing can satisfy blocks defects by blocking everything;
this one is cleared by an actual gadget from the frozen environment, so the six fields are a bar the
real work passes.

⚠ Note which fields the EARLIER rounds could not have supplied: `hOps` (their witnesses were `cskip` or
gateless `useq` chains) and `hLoops` (their parameters made loops empty). -/
def cxCert {dim : Nat} : LoweringCert dim where
  src := cxSrc
  fuel := 1
  env := []
  aenv := []
  hCallFree := rfl
  com := Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT 4 9))
  hLowers := rfl
  hOps := Nat.zero_lt_one
  hLoops := rfl

/-- **★ AND THE CERTIFIED OBJECT REALLY DOES SOMETHING** — one operation, a named `CNOT` between the
wires the arguments name.  Not `cskip`, not a gateless `useq`, not an unexamined `∃ u`. -/
theorem cxCert_is_a_real_gate {dim : Nat} :
    comOps (cxCert (dim := dim)).com = 1
      ∧ (cxCert (dim := dim)).com = Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT 4 9)) :=
  ⟨rfl, rfl⟩

/-! ## §6. ⚠ THE DEFECTS, PROVED UNABLE TO INHABIT IT -/

/-- **⚠★★★★★★ DEFECT 2/3 CANNOT SUPPLY `hOps`.**

The empty-loop lowering and the gateless `useq` chain — the two witnesses that fooled earlier rounds —
both have `comOps = 0`, so neither can be the `com` of a `LoweringCert`. -/
theorem the_degenerate_witnesses_fail_hOps {dim : Nat} :
    comOps (Com.cskip : BaseCom dim) = 0
      ∧ comOps (Com.useq (Com.useq Com.cskip Com.cskip) Com.cskip : BaseCom dim) = 0 :=
  ⟨rfl, rfl⟩

/-- **⚠★★★★★★ DEFECT 5 CANNOT SUPPLY `hLoops`.**

A zero-width loop — the shape `tinyEnv` produced — is rejected by the non-degeneracy field. -/
theorem degenerate_parameters_fail_hLoops (aenv : ArrEnv) :
    loopsRun aenv [("n", 0)] (Circ.forRange "i" (.lit 0) (.var "n") (Circ.X (.lit 0))) = false
      ∧ loopsRun aenv [("n", 2)] (Circ.forRange "i" (.lit 0) (.var "n") (Circ.X (.lit 0))) = true :=
  ⟨rfl, rfl⟩

/-- **⚠★★★★★★ DEFECT 6 CANNOT SUPPLY `hCallFree`.**

An under-fuelled expansion still contains a call, which is exactly what made the lowering `none`.
`gOnePrime` at fuel 6 is the real instance. -/
theorem underfuelled_expansion_fails_hCallFree :
    (Circ.expand envReady 6 (gOnePrime (GExpr.lit 0))).hasCall = true
      ∧ (Circ.expand envReady 7 (gOnePrime (GExpr.lit 0))).hasCall = false := ⟨rfl, rfl⟩

/-! ## §7. ⚠ WHAT A CERTIFICATE DOES AND DOES NOT SAY -/

/-- **⚠★★★★★ IT IS A LOWERING CLAIM, NOT A CONTRACT.**

A `LoweringCert` says: this frozen source expands call-free at the stated fuel, lowers to THIS concrete
`BaseCom`, that `BaseCom` performs at least one operation, and no loop was empty at these parameters.

It does NOT say what the circuit computes.  The contract gap is orthogonal, and a certificate must not
be read as closing it. -/
theorem a_cert_is_not_a_contract {dim : Nat} :
    0 < comOps (cxCert (dim := dim)).com := (cxCert (dim := dim)).hOps

/-- **⚠★★★★★ AND WHOLE-PROGRAM CERTIFICATION NEEDS ONE MORE LEMMA.**

`cxCert` certifies a gadget call.  Certifying `gOnePrime` the same way needs `hOps` for a `BaseCom`
too large to reduce by `rfl`, i.e. a lemma "a source with gates, all of whose loops run, lowers to
something with positive `comOps`" — an induction over `Circ`, not yet written.

Stated as the named residual rather than left as a `sorry`, which is what an earlier draft of this
module contained. -/
theorem whole_program_cert_needs_a_comOps_lemma :
    (Circ.expand envReady 7 (gOnePrime (GExpr.lit 0))).hasCall = false
      ∧ lowerReady (Circ.expand envReady 7 (gOnePrime (GExpr.lit 0))) = true := ⟨rfl, rfl⟩

/-- **⚠⚠★★★★★★ AND THE CERTIFICATE IMMEDIATELY CAUGHT SOMETHING: `gOnePrime` FAILS `hLoops`.**

`loopsRun` is FALSE on the whole frozen program at BOTH parameter sets tried — `tinyEnv`
(`bits = n = D = 1`) and `goodEnv` (`bits = 3, n = 3, D = 2`).  So the program contains a loop with
ZERO trips at every setting tested, and no `LoweringCert` for `gOnePrime` can currently be written.

⚠ THIS IS THE DESIGN WORKING, NOT FAILING.  The field was added because degenerate loops silently
emptied my measurements; the first thing it does is refuse the whole program.  Two readings are open
and I have not distinguished them:

* a loop whose bound is structurally 0 (legitimate — e.g. a window that is empty by construction), in
  which case `hLoops` is too blunt and should be scoped to the region a claim depends on; or
* a loop that is MEANT to run and does not, which would be a real program defect.

Locating the offending loop is the next step, and it is a decidable search.  Recorded as an open
question rather than resolved by weakening the field — weakening it to make the program pass is
exactly the move this whole thread exists to prevent. -/
theorem the_frozen_program_currently_fails_hLoops :
    loopsRun tinyA goodEnv (Circ.expand envReady 7 (gOnePrime (GExpr.lit 0))) = false
      ∧ loopsRun tinyA tinyEnv (Circ.expand envReady 7 (gOnePrime (GExpr.lit 0))) = false :=
  ⟨rfl, rfl⟩

#verify_clean comOps_kills_the_shape_tests
#verify_clean comOps_positive_on_a_gate
#verify_clean loopsRun_discriminates
#verify_clean the_embed_offset_changes_the_wires
#verify_clean cxCert_is_a_real_gate
#verify_clean the_degenerate_witnesses_fail_hOps
#verify_clean degenerate_parameters_fail_hLoops
#verify_clean underfuelled_expansion_fails_hCallFree
#verify_clean a_cert_is_not_a_contract
#verify_clean whole_program_cert_needs_a_comOps_lemma
#verify_clean the_frozen_program_currently_fails_hLoops

end FormalRV.Shor.ProgramAdapters.SignedTopLevel
