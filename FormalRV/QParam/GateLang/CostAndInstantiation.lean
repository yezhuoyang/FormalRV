import FormalRV.QParam.GateLang.GuardsAndSemantics

/-!
# Resource cost and instantiation

The cost vector `Cost` tallied over the program's own AST: the prices of what the control
compiler emits (`ctrlBlocks`, `xCtrlCost`, `hCtrlCost`, `rzCtrlCost`), reversal-safety under
placement (`Circ.revCostOk_place`), the cost walk `Circ.costN?` and `Circ.cost?`, the pinned
values, and the negative controls of the groundness guard. Then `Circ.instantiate`, the boundary
from a parametric program to a concrete circuit.
-/

namespace FormalRV.Shor.Program.GateLang

/-! ## §9. Resource cost, tallied over the program's own AST -/

/-- Cost by gate class. -/
structure Cost where
  t     : Nat := 0   -- T gates (7 per Toffoli, the repo's convention)
  /-- TOFFOLI gates specifically.  `t` alone cannot serve: with `Rz` costed by index a `T` gate
      contributes `t = 1` without being a Toffoli, so `t / 7` is not the Toffoli count in any
      program containing rotations — and the semi-classical QFT is nothing but rotations.  The
      papers' headline metric is Toffolis, so it needs its own field. -/
  toff  : Nat := 0
  cliff : Nat := 0   -- X / CX / H
  rot   : Nat := 0   -- Rz
  meas  : Nat := 0   -- measure
deriving Repr, DecidableEq

/-- Add two cost vectors. -/
def Cost.add (a b : Cost) : Cost :=
  { t := a.t + b.t, toff := a.toff + b.toff, cliff := a.cliff + b.cliff
  , rot := a.rot + b.rot, meas := a.meas + b.meas }

instance : Add Cost := ⟨Cost.add⟩

/-- Two cost vectors agreeing field by field are equal. -/
theorem cost_ext {a b : Cost} (ht : a.t = b.t) (hto : a.toff = b.toff)
    (hc : a.cliff = b.cliff) (hr : a.rot = b.rot) (hm : a.meas = b.meas) : a = b := by
  cases a; cases b; simp_all

/-- The empty cost is a left unit of `+`. -/
theorem cost_zero_add (a : Cost) : ({} : Cost) + a = a := by
  cases a
  show Cost.add _ _ = _
  simp only [Cost.add, Cost.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ### §9a. Pricing what the lowering actually emits

`Circ.toBaseCom`'s `.ctrl` arm does not route the body through `Circ.toGate?`/`Gate.ctrlBy`; it
lowers the body to a `BaseCom` and calls `Com.control?` (`Core/ControlCompile.lean` §4), which
controls each `embedU` leaf with `BaseUCom.control` (`Core/UnitaryOps.lean`).  `{R, CNOT}` is
closed under one control, so there is no depth limit, and the cost walk below prices every control
depth the compiler accepts, `ctrl c (CCX x y z)` included.  `toGate?` survives only on the PPM /
contract-IR rail; `FormalRV/Examples/Shor/R.lean` §2.1 exhibits, on one term for all wires and
`dim`, `toGate? = none` beside `toBaseCom = isSome`.

What `BaseUCom.control` emits, per leaf (this is the whole cost model):

| leaf | image under one control | leaf census of the image |
|---|---|---|
| `app1 (R θ φ λ) t` | `controlled_R q t θ φ λ` (`UnitaryOps.lean`) | 4 `app1` + 2 `app2` |
| `app2 CNOT m n`    | `CCX q m n` (`QuantumGate.lean`)             | 9 `app1` + 6 `app2` |
| `app3 _ _ _ _`     | vacuous — `BaseUnitary 3` is uninhabited     | — |

So one control is the linear map `(a₁, a₂) ↦ (4a₁ + 9a₂, 2a₁ + 6a₂)` on the leaf census, i.e.
`M = [[4,9],[2,6]]`, eigenvalues `5 ± √19` — about 9.36× per control.  `cskip ↦ cskip` costs
nothing and `meas ↦ none` is refused, so the two `none`s that remain are real.

`Descent/CtrlElim.lean` is not priced here.  `Circ.ctrlOne` / `R_CtrlCCX` decompose a controlled
Toffoli into 3 Toffolis with a borrowed ancilla, and `toBaseCom` never calls them; costing that
decomposition would price a different circuit from the one lowered.

The cost domain contains the lowering domain but is not equal to it: `Com.control?` also refuses
when the control wire lies in a leaf's `support`, and `Circ.costSymN` takes no `VarEnv`/`ArrEnv`,
so it cannot evaluate a wire to test that.  The freshness side condition is a `W`-level
obligation.  `FormalRV.QParamSpec.cost_is_total_on_lowerable` proves the inclusion: if the program
lowers, the cost is defined. -/

/-- **The blocks the control compiler emits**, as a pair `(r, x)`: `r` `controlled_R` blocks and
    `x` `CCX` trees.  `ctrlBlocks k p` applies `k` further controls to a term whose current block
    census is `p`.

    One control expands each block into its leaves — `controlled_R` is `4 app1 + 2 app2`, a `CCX`
    tree is `9 app1 + 6 app2` — and then sends each `app1` leaf to a `controlled_R` block and each
    `app2` leaf to a `CCX` tree.  Both steps compose to the single matrix
    `(r, x) ↦ (4r + 9x, 2r + 6x)`. -/
def ctrlBlocks : Nat → Nat × Nat → Nat × Nat
  | 0,     p      => p
  | k + 1, (r, x) => ctrlBlocks k (4 * r + 9 * x, 2 * r + 6 * x)

/-- **The price of a block census.**  A `CCX` tree is the repo's Toffoli — `{ t := 7, toff := 1 }`,
    its 2 `H` and 6 `CNOT` frame folded into that convention exactly as `xCtrlCost 2` always did.
    A `controlled_R` block is charged its literal leaf census: 4 single-qubit rotations + 2 CNOTs.

    **THE DECLARED APPROXIMATION.**  `controlled_R`'s four `app1`s are `Rz((φ+λ)/2)`,
    `Rz((λ−φ)/2)`, `R(−θ/2, 0, −(φ+λ)/2)` and `R(θ/2, φ, 0)`.  When the source leaf is a `Z`-type
    rotation (`θ = 0`, which is every `Rz`, `T`, `T†`, `S`) the fourth is `R 0 0 0 = I` and the
    other three are genuine `Rz`s; when it is an `H` or an `X` (`θ ≠ 0`) two of them are **not**
    `Z`-rotations at all, so `rzCost` — whose entire domain is the angle `−π/2^k` — has nothing to
    say about them and no index-faithful price exists inside `Nat → Option Cost`.  We therefore
    charge every `controlled_R` block uniformly as `rot := 4, cliff := 2`.  This OVER-charges `rot`
    and UNDER-charges `cliff` on the special-angle leaves (`H`, `X`, `S`), and is exact on none of
    them.  It is a convention, declared here, not a measurement. -/
def blocksCost : Nat × Nat → Cost
  | (r, x) => { t := 7 * x, toff := x, cliff := 2 * r, rot := 4 * r }

/-- **An `X` under `n` quantum controls — the price of what `Com.control?` emits.**

    `costN?` reaches this from three call sites via an offset (`.X ↦ n`, `.CX ↦ n+1`,
    `.CCX ↦ n+2`), which ASSERTS that the three lineages coincide as circuits.  Two of them
    genuinely do: `control q (CNOT m n) = CCX q m n` **definitionally**, so a `.CX` under `n−1`
    controls and a `.CCX` under `n−2` controls are the *same term*, and the recursion below is
    exact for both at every `n`.

    Known undercount (`xCtrlCost-undercounts-the-X-lineage`): the `.X` lineage does not
    coincide.  `.X` lowers to a single `app1` leaf, so under `n` controls it emits
    `ctrlBlocks (n−1) (1, 0)` blocks, not `ctrlBlocks (n−2) (0, 1)`: at `n = 3` the real emission is
    `(316, 188)` leaves against the `(90, 54)` charged here, about a 3.5× undercount.  The number
    also diverges at `n = 1` (`{cliff := 1}` charged for a `controlled_R` block that is really
    `{cliff := 2, rot := 4}`) and at `n = 2`.  A lineage-exact price would change `xCtrlCost 1` and
    `xCtrlCost 2`, to which the existing cost theorems are pinned, and needs the three call sites
    split into three functions.

    `xCtrlCost 2` is the `k = 0` instance of the recursion, not a special case (`xCtrlCost_two`,
    below, is `rfl`).  `xCtrlCost` is total; it returns `Option` to keep its callers' signature. -/
def xCtrlCost : Nat → Option Cost
  | 0     => some { cliff := 1 }                       -- X
  | 1     => some { cliff := 1 }                       -- CX
  | n + 2 => some (blocksCost (ctrlBlocks n (0, 1)))   -- CCX tree under `n` further controls

/-- **An `H` under `n` quantum controls.**  `.H q` lowers to ONE `app1` leaf
    (`Circ.toBaseCom` in `FormalRV/Shor/Program/GateLangLower.lean`), so `n ≥ 1` controls emit `ctrlBlocks (n−1) (1, 0)` blocks.
    `n = 0` is the frozen `{ cliff := 1 }`.

    So `ctrl 0 (H 1)`, which `toBaseCom` accepts, has a cost. -/
def hCtrlCost : Nat → Option Cost
  | 0     => some { cliff := 1 }                       -- H
  | n + 1 => some (blocksCost (ctrlBlocks n (1, 0)))   -- controlled_R block under `n` further ctls

/-- **An `Rz q k`** — phase `-π/2^k` on `|1⟩` — costed BY ITS INDEX.

    `k = 0` is `Z` and `k = 1` is `S`: both Clifford, neither a rotation. `k = 2` is `T`: one T
    gate. Only `k ≥ 3` needs synthesis and is a genuine `rot`. Discarding `k` would file every
    `Z`, every `S` and every `T` under `rot`, so in a program containing rotations neither `t` nor
    `cliff` would mean anything. -/
def rzCost (k : Nat) : Cost :=
  match k with
  | 0 => { cliff := 1 }        -- Z
  | 1 => { cliff := 1 }        -- S
  | 2 => { t := 1 }            -- T
  | _ => { rot := 1 }          -- needs synthesis

/-- **A singly-controlled `Rz q k`.**  `CZ` (`k = 0`) is `H · CX · H`. Otherwise the standard
    identity `CRz(θ) = Rz(θ/2) · CX · Rz(-θ/2) · CX`, whose two rotations sit at index `k+1`. -/
def crzCost (k : Nat) : Cost :=
  if k = 0 then { cliff := 3 } else rzCost (k + 1) + rzCost (k + 1) + { cliff := 2 }

/-- Index `1`: two `T` gates and two Cliffords. -/
theorem crzCost_one : crzCost 1 = { t := 2, cliff := 2 } := rfl

/-- **An `Rz` under `n ≥ 2` quantum controls**; the argument is `n − 2`.

    The INNERMOST control does not go through `Com.control?` at all: `.ctrl q (.Rz t k)` has its
    own lowering arm (`Circ.toBaseCom` in `FormalRV/Shor/Program/GateLangLower.lean`), a single `embedU` holding the 5-leaf term
    `Rz(λ/2) cq ⨾ CNOT ⨾ Rz(−λ/2) ct ⨾ CNOT ⨾ Rz(λ/2) ct` — **3 `app1` + 2 `app2`**.  The remaining
    `n − 1` controls are per-leaf, so the block census is `ctrlBlocks (n−2) (3, 2)`.

    **It does not read `k`,** and it cannot: past the first control the rotation indices are the
    halved angles of the ABC blocks, which `rzCost` cannot classify (see `blocksCost`).  That the
    price is a constant in `n` is what lets `costSymN` charge it as a `CostExpr.lit` — no new
    `CostExpr` constructor, hence no spec-syntax change.

    Known undercount (`crzCost-undercounts-by-one-rotation`): the `n = 1` arm above (`crzCost`)
    charges `rzCost (k+1) + rzCost (k+1) + {cliff := 2}` — two rotations — for a term that emits
    three (`Rz(λ/2)` twice on the target and once on the control).  At `k = 0` the emission is
    3 index-1 (S-class) + 2 CNOT = `{cliff := 5}` while `crzCost 0 = { cliff := 3 }`.  Correcting it
    changes the published counts of every `Circ.CZ`, `cphase` and QFT ladder in GE2021/Gidney/Shor. -/
def rzCtrlCost (k : Nat) : Cost := blocksCost (ctrlBlocks k (3, 2))

/-! ### §8b. Loop binders and reversal-safety

`Circ.loopBinders` and `Circ.revCostOk` are defined here, once; `FormalRV/Descent/CallInv.lean`,
`FormalRV/QParam/EmbedIsAMap.lean` and the spec modules use these definitions. -/

/-- Every loop binder a term introduces. -/
def Circ.loopBinders : Circ → List String
  | .cif _ b | .ctrl _ b | .embed _ b => Circ.loopBinders b
  | .ite _ a b | .seq a b => Circ.loopBinders a ++ Circ.loopBinders b
  | .forRange v _ _ b | .forRangeH v _ _ b => v :: Circ.loopBinders b
  | .forRangeDown v _ b => v :: Circ.loopBinders b
  | .cifPar v _ _ _ b => v :: Circ.loopBinders b
  | _ => []

/-- **WHEN `.inv b` COSTS EXACTLY WHAT `b` COSTS.**

    `Circ.reverse` is cost-preserving except on three shapes, and this is the decision procedure
    for "none of them occurs":

    * a NESTED `.inv` — `Circ.reverse (.inv b) = b` PEELS the node, so the two sides differ;
    * an ASCENDING loop whose bounds READ ITS OWN BINDER, or whose bounds mention a name the body
      rebinds.  `Circ.reverse` mirrors the trip index by substituting `v ↦ (lo + hi) - 1 - v`, and
      that expression is evaluated INSIDE the loop, where an inner loop may have rebound one of
      `lo`/`hi`'s variables.

    `forRangeDown` needs NEITHER loop condition — its reverse carries no substitution at all,
    which is the payoff of keeping the descending constructor.

    THIS IS NOT `Circ.reverseOk` (§8 above).  That one asks whether a term is REVERSIBLE AT ALL
    (it refuses `measure`, `Rz`, `call`, `prim`); this one asks whether reversal preserves the COST
    TALLY, which is a weaker and different question — `Rz` reverses to a different angle but the
    same `rot` count. -/
def Circ.revCostOk : Circ → Bool
  | .cif _ b | .ctrl _ b | .embed _ b => Circ.revCostOk b
  | .ite _ a b | .seq a b => Circ.revCostOk a && Circ.revCostOk b
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      (lo.freeVars [] ++ hi.freeVars []).all (fun s => !((Circ.loopBinders b).contains s))
        && !((lo.freeVars [] ++ hi.freeVars []).contains v)
        && !((Circ.loopBinders b).contains v)
        && Circ.revCostOk b
  | .forRangeDown _ _ b => Circ.revCostOk b
  | .cifPar v n _ _ b =>
      (n.freeVars []).all (fun s => !((Circ.loopBinders b).contains s))
        && !((n.freeVars []).contains v)
        && !((Circ.loopBinders b).contains v)
        && Circ.revCostOk b
  | _ => true

/-- **PLACEMENT PRESERVES THE LOOP BINDERS.**  `Circ.place` maps WIRE expressions and leaves
    every loop binder and bound untouched ("BOUNDS ARE NOT WIRES; only the body is placed"), so a
    placed term binds exactly what its source bound.  The `embed` arm DROPS its node — `place`
    composes the shift into the map — and that is still fine here, because
    `loopBinders (.embed o b) = loopBinders b`. -/
theorem Circ.loopBinders_place : ∀ (b c : Circ) (m : MapExpr),
    Circ.place m b = some c → c.loopBinders = b.loopBinders := by
  intro b
  induction b with
  | skip | X _ | H _ | CX _ _ | CCX _ _ _ | Rz _ _ | measure _ _ | prim _ _ | call _ _ _ =>
      intro c m h
      simp only [Circ.place] at h
      -- Every base case yields a LEAF for `c`, so both sides are the leaf value; the three shapes
      -- are: a constant `some`, an `Option.map`, and a multi-way `match`.
      first
        | (cases h; rfl)
        | (simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl)
        -- THE SUCCESS BRANCH MUST BE TRIED FIRST.  `exact absurd h (by simp)` SUCCEEDS
        -- structurally on the success branch too and leaves `¬ CX a' b' = c` behind, which `first`
        -- does not backtrack out of.  `simp at h` closes the refusal branches by itself.
        | (simp at h)
        | (split at h <;>
             first
               | (simp only [Option.some.injEq] at h; subst h;
                  simp [Circ.loopBinders, Circ.revCostOk])
               | (simp at h))
  | cif c0 b ih =>
      intro c m h
      simp only [Circ.place] at h
      -- No `m.apply c0` split: a placement does not touch a record slot, so the guard rides
      --   through unchanged and only the body is placed.
      cases hb : Circ.place m b with
      | none => rw [hb] at h; simp at h
      | some b' =>
          rw [hb] at h
          simp only [Option.map, Option.some.injEq] at h
          subst h
          simp only [Circ.loopBinders]
          exact ih b' m hb
  | ctrl c0 b ih =>
      intro c m h
      simp only [Circ.place] at h
      -- a `ctrl`'s index IS a qubit wire, so it DOES move — unlike the `cif` guard above.
      cases hq : m.apply c0 with
      | none => rw [hq] at h; simp at h
      | some c' =>
          cases hb : Circ.place m b with
          | none => rw [hq, hb] at h; simp at h
          | some b' =>
              rw [hq, hb] at h
              simp only [Option.some.injEq] at h
              subst h
              simp only [Circ.loopBinders]
              exact ih b' m hb
  | embed o b ih =>
      intro c m h
      simp only [Circ.place] at h
      cases hm : m.comp (MapExpr.shift o) <;> rw [hm] at h
      · exact absurd h (by simp)
      · simp only [Circ.loopBinders, ih c _ h]
  | ite p a b iha ihb =>
      intro c m h
      simp only [Circ.place] at h
      cases ha : Circ.place m a with
      | none => rw [ha] at h; simp at h
      | some a' =>
          cases hb : Circ.place m b with
          | none => rw [ha, hb] at h; simp at h
          | some b' =>
              rw [ha, hb] at h
              simp only [Option.some.injEq] at h
              subst h
              simp only [Circ.loopBinders]
              rw [iha a' m ha, ihb b' m hb]
  | seq a b iha ihb =>
      intro c m h
      simp only [Circ.place] at h
      cases ha : Circ.place m a with
      | none => rw [ha] at h; simp at h
      | some a' =>
          cases hb : Circ.place m b with
          | none => rw [ha, hb] at h; simp at h
          | some b' =>
              rw [ha, hb] at h
              simp only [Option.some.injEq] at h
              subst h
              simp only [Circ.loopBinders]
              rw [iha a' m ha, ihb b' m hb]
  | forRange v lo hi b ih =>
      intro c m h
      simp only [Circ.place, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h
      simp only [Circ.loopBinders, ih c' m hc']
  | forRangeH v lo hi b ih =>
      intro c m h
      simp only [Circ.place, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h
      simp only [Circ.loopBinders, ih c' m hc']
  | forRangeDown v hi b ih =>
      intro c m h
      simp only [Circ.place, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h
      simp only [Circ.loopBinders, ih c' m hc']
  | cifPar v n c0 q b ih =>
      intro c m h
      simp only [Circ.place, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h
      simp only [Circ.loopBinders, ih c' m hc']

/-- **PLACEMENT PRESERVES REVERSAL-SAFETY.**  This is the obligation the `.inv` widening
    CREATES: `Circ.costN?`'s `.inv` arm now reads `revCostOk` of its body, so a theorem relating
    `costN?` of a PLACED term to `costN?` of its source needs the guard to survive placement.  It
    does, and for the same reason as `loopBinders_place`: `place` touches wires, and every clause
    of `revCostOk` reads binders and BOUNDS. -/
theorem Circ.revCostOk_place : ∀ (b c : Circ) (m : MapExpr),
    Circ.place m b = some c → c.revCostOk = b.revCostOk := by
  intro b
  induction b with
  | skip | X _ | H _ | CX _ _ | CCX _ _ _ | Rz _ _ | measure _ _ | prim _ _ | call _ _ _ =>
      intro c m h
      simp only [Circ.place] at h
      -- Every base case yields a LEAF for `c`, so both sides are the leaf value; the three shapes
      -- are: a constant `some`, an `Option.map`, and a multi-way `match`.
      first
        | (cases h; rfl)
        | (simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl)
        -- THE SUCCESS BRANCH MUST BE TRIED FIRST.  `exact absurd h (by simp)` SUCCEEDS
        -- structurally on the success branch too and leaves `¬ CX a' b' = c` behind, which `first`
        -- does not backtrack out of.  `simp at h` closes the refusal branches by itself.
        | (simp at h)
        | (split at h <;>
             first
               | (simp only [Option.some.injEq] at h; subst h;
                  simp [Circ.loopBinders, Circ.revCostOk])
               | (simp at h))
  | cif c0 b ih =>
      intro c m h
      simp only [Circ.place] at h
      -- No `m.apply c0` split — see the `loopBinders` twin above.
      cases hb : Circ.place m b with
      | none => rw [hb] at h; simp at h
      | some b' =>
          rw [hb] at h
          simp only [Option.map, Option.some.injEq] at h
          subst h
          simp only [Circ.revCostOk]
          exact ih b' m hb
  | ctrl c0 b ih =>
      intro c m h
      simp only [Circ.place] at h
      -- a `ctrl`'s index IS a qubit wire, so it DOES move — unlike the `cif` guard above.
      cases hq : m.apply c0 with
      | none => rw [hq] at h; simp at h
      | some c' =>
          cases hb : Circ.place m b with
          | none => rw [hq, hb] at h; simp at h
          | some b' =>
              rw [hq, hb] at h
              simp only [Option.some.injEq] at h
              subst h
              simp only [Circ.revCostOk]
              exact ih b' m hb
  | embed o b ih =>
      intro c m h
      simp only [Circ.place] at h
      cases hm : m.comp (MapExpr.shift o) <;> rw [hm] at h
      · exact absurd h (by simp)
      · simp only [Circ.revCostOk, ih c _ h]
  | ite p a b iha ihb =>
      intro c m h
      simp only [Circ.place] at h
      cases ha : Circ.place m a with
      | none => rw [ha] at h; simp at h
      | some a' =>
          cases hb : Circ.place m b with
          | none => rw [ha, hb] at h; simp at h
          | some b' =>
              rw [ha, hb] at h
              simp only [Option.some.injEq] at h
              subst h
              simp only [Circ.revCostOk]
              rw [iha a' m ha, ihb b' m hb]
  | seq a b iha ihb =>
      intro c m h
      simp only [Circ.place] at h
      cases ha : Circ.place m a with
      | none => rw [ha] at h; simp at h
      | some a' =>
          cases hb : Circ.place m b with
          | none => rw [ha, hb] at h; simp at h
          | some b' =>
              rw [ha, hb] at h
              simp only [Option.some.injEq] at h
              subst h
              simp only [Circ.revCostOk]
              rw [iha a' m ha, ihb b' m hb]
  | forRange v lo hi b ih =>
      intro c m h
      simp only [Circ.place, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h
      simp only [Circ.revCostOk, ih c' m hc', Circ.loopBinders_place b c' m hc']
  | forRangeH v lo hi b ih =>
      intro c m h
      simp only [Circ.place, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h
      simp only [Circ.revCostOk, ih c' m hc', Circ.loopBinders_place b c' m hc']
  | forRangeDown v hi b ih =>
      intro c m h
      simp only [Circ.place, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h
      simp only [Circ.revCostOk, ih c' m hc']
  | cifPar v n c0 q b ih =>
      intro c m h
      simp only [Circ.place, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h
      simp only [Circ.revCostOk, ih c' m hc', Circ.loopBinders_place b c' m hc']


/-- **Cost of a circuit under `n` accumulated quantum controls.**

    One function rather than two, because `cost?` and "cost under a control" differ only in `n`,
    and keeping them separate is what let their domains drift apart: an earlier split version
    refused nested `ctrl` (which `Gate.ctrlBy` accepts, so `Circ.ctrl a (Circ.ctrl b (X q))`
    lowered fine yet had no cost) and refused `Rz` under a control, which silently zeroed every
    `CZ` and `cphase` — both defined as `ctrl _ (Rz _ _)`.

    A control RAISES the gate class: `X ↦ CX` stays Clifford but `CX ↦ CCX` is seven T. Costing
    the body unchanged under-counts every controlled `CX` by a whole Toffoli, the wrong direction
    in a repo whose deliverable is a Toffoli count. -/
def Circ.costN? (n : Nat) (env : VarEnv) (aenv : ArrEnv) : Circ → Option Cost
  | .skip        => some {}
  | .X _         => xCtrlCost n
  | .CX _ _      => xCtrlCost (n + 1)
  | .CCX _ _ _   => xCtrlCost (n + 2)
  | .H _         => hCtrlCost n
  | .Rz _ k      =>
      match n with
      | 0     => some (rzCost (k.eval env aenv))
      | 1     => some (crzCost (k.eval env aenv))
      | m + 2 => some (rzCtrlCost m)
  | .measure _ _ => if n == 0 then some { meas := 1 } else none
  | .prim _ _    => none
  | .call _ _ _    => none
  -- REVERSAL PRESERVES THE TALLY, so an `.inv` over a reversal-safe body costs its body.  This
  -- arm used to be `none` outright, which made `Circ.costSym` REFUSE every uncompute — the reason
  -- `FormalRV/QParamSpec/Grover.lean`'s `grover_R_count_symbolic` is open, since `mcz` uncomputes its
  -- AND-chain with `.inv`.  The guard is not decoration: `revCostOk` is FALSE on a nested `.inv`
  -- and on a loop whose bounds read a rebound name, and on those `Circ.reverse` really does change
  -- the tally.
  | .cif _ b     => if n == 0 then b.costN? 0 env aenv else none
  -- A RECORD PARITY CHARGES ITS BODY ONCE — the compiler emits one classical `parity` step and
  --   ONE `when`, and a `when` charges its body unconditionally.  This arm is why `cifPar` is a
  --   constructor (RECORD_PARITY_GUARD.md §7): its per-record lowering would charge the body once
  --   per selected record, a table-dependent count of an operation that runs once.  Unlike `cif` it
  --   is priced at every control depth: its body is a `Circ.parBody` leaf, which has a price there.
  --   The body sits under the binder like every other `cifPar` arm, so it is charged as the
  --   ONE-TRIP loop `v ∈ [0, 1)` — exactly `forRange v 0 1 b`'s fold — which is what lets every
  --   loop lemma (the symbolic walk's soundness, environment congruence, substitution) apply as is.
  | .cifPar v _ _ _ b =>
      (List.range 1).foldl
        (fun acc k =>
          match acc, b.costN? n ((v, (GExpr.lit 0).eval env aenv + k) :: env) aenv with
          | some x, some y => some (x + y)
          | _, _ => none)
        (some {})
  | .ctrl _ b    => b.costN? (n + 1) env aenv
  | .embed _ b   => b.costN? n env aenv
  | .ite p a b   => if p.eval env aenv then a.costN? n env aenv else b.costN? n env aenv
  | .seq a b     =>
      match a.costN? n env aenv, b.costN? n env aenv with
      | some x, some y => some (x + y)
      | _, _ => none
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k =>
          match acc, b.costN? n ((v, lo.eval env aenv + k) :: env) aenv with
          | some x, some y => some (x + y)
          | _, _ => none)
        (some {})
  | .forRangeDown v hi b =>
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun acc k =>
          match acc, b.costN? n ((v, k) :: env) aenv with
          | some x, some y => some (x + y)
          | _, _ => none)
        (some {})

/-- Legacy name: cost of a body under ONE extra control. -/
def Circ.ctrlCost? (env : VarEnv) (aenv : ArrEnv) (c : Circ) : Option Cost := c.costN? 1 env aenv

/-- **Cost of a program, or `none`.**  Zero accumulated controls.

    A `prim`, an un-inlined `call` or an unresolved `inv` makes the whole cost `none` — an opaque
    named unitary must never read as a silent zero.  `cost?` is all-or-nothing: a caller gets a
    complete total or `none`, never a partial one. -/
def Circ.cost? (env : VarEnv) (aenv : ArrEnv) (c : Circ) : Option Cost := c.costN? 0 env aenv

/-- The cost tally is defined (no `prim` / `call` / `inv` anywhere). -/
def Circ.costDefined (env : VarEnv) (aenv : ArrEnv) (c : Circ) : Bool :=
  (c.cost? env aenv).isSome

/-- Cost of a program, with `{}` as the explicit default. Pair every use with a
    `#guard c.costDefined env aenv`; `cost?` is the honest form. -/
def Circ.cost (env : VarEnv) (aenv : ArrEnv) (c : Circ) : Cost := (c.cost? env aenv).getD {}

/-! ### §9c. The agreement pins

The §9a block recursion prices three leaf arms beyond the fixed values — `xCtrlCost` at `n ≥ 3`,
`.H` at `n ≥ 1`, `.Rz` at `n ≥ 2` — and returns the fixed values on the others.  These `rfl` pins
state those values; the existing cost theorems are consequences of them, so if one changed the
build fails here.

`xCtrlCost 2` is the `k = 0` instance of the general recursion, so the Toffoli price follows from
the block arithmetic instead of being a hand-written case.

Not pinned here, because their own consumers pin them: `rzCost`, `crzCost`, `Cost.add`, and every
structural arm (`.skip`, `.seq`, `.ite`, `.embed`, `.ctrl`, `.cif`-at-0, `.measure`-at-0, `.inv`,
the three loop arms). -/

/-- `X` at zero controls — FROZEN. -/
theorem xCtrlCost_zero : xCtrlCost 0 = some { cliff := 1 } := rfl

/-- `CX` — FROZEN. -/
theorem xCtrlCost_one : xCtrlCost 1 = some { cliff := 1 } := rfl

/-- `CCX` — FROZEN, and now the `k = 0` instance of `ctrlBlocks`. -/
theorem xCtrlCost_two : xCtrlCost 2 = some { t := 7, toff := 1 } := rfl

/-- `H` at zero controls — FROZEN. -/
theorem hCtrlCost_zero : hCtrlCost 0 = some { cliff := 1 } := rfl

/-- **THE WIDENING IS CONSERVATIVE ON `xCtrlCost`'s OLD DOMAIN.**  Stated as an inclusion over
    the old domain `{0, 1, 2}` — which is exactly what "no published number moved" means for the
    arm that carried three quarters of the tree's cost equations. -/
theorem xCtrlCost_agrees_on_old_domain :
    ∀ n, n ≤ 2 → xCtrlCost n = (match n with
      | 0 => some ({ cliff := 1 } : Cost)
      | 1 => some { cliff := 1 }
      | _ => some { t := 7, toff := 1 }) := by
  intro n hn
  match n, hn with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

/-- `H`'s cost at zero controls, through the walk. -/
theorem costN?_H_zero (q : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (Circ.H q).costN? 0 env aenv = some { cliff := 1 } := rfl

/-- `Rz`'s indexed cost at zero controls, through the walk. -/
theorem costN?_Rz_zero (q k : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (Circ.Rz q k).costN? 0 env aenv = some (rzCost (k.eval env aenv)) := rfl

/-- `Rz`'s indexed cost at ONE control, through the walk — still `crzCost`, still index-sensitive.
    Only `n ≥ 2` is new. -/
theorem costN?_Rz_one (q k : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (Circ.Rz q k).costN? 1 env aenv = some (crzCost (k.eval env aenv)) := rfl

/-! ### §9d. The new values, pinned so a later edit to `ctrlBlocks` cannot move them silently. -/

/-- **A CONTROLLED TOFFOLI COSTS 6 TOFFOLIS AND 9 CONTROLLED ROTATIONS — NO ANCILLA.**
    (Contrast `Descent/CtrlElim.lean`'s `R_CtrlCCX`: 3 Toffolis with a BORROWED ANCILLA.  That is
    a different circuit and `toBaseCom` does not emit it.) -/
theorem xCtrlCost_three : xCtrlCost 3 = some { t := 42, toff := 6, cliff := 18, rot := 36 } := rfl

theorem xCtrlCost_four : xCtrlCost 4 = some { t := 378, toff := 54, cliff := 180, rot := 360 } := rfl

theorem xCtrlCost_five :
    xCtrlCost 5 = some { t := 3528, toff := 504, cliff := 1692, rot := 3384 } := rfl

theorem hCtrlCost_one : hCtrlCost 1 = some { cliff := 2, rot := 4 } := rfl

theorem hCtrlCost_two : hCtrlCost 2 = some { t := 14, toff := 2, cliff := 8, rot := 16 } := rfl

theorem hCtrlCost_three : hCtrlCost 3 = some { t := 140, toff := 20, cliff := 68, rot := 136 } := rfl

theorem rzCtrlCost_zero : rzCtrlCost 0 = { t := 14, toff := 2, cliff := 6, rot := 12 } := rfl

theorem rzCtrlCost_one : rzCtrlCost 1 = { t := 126, toff := 18, cliff := 60, rot := 120 } := rfl

/-- **THE THREE WIDENED ARMS ARE NOW TOTAL.**  Together with the `.CCX`/`.CX` offsets this is
    what makes `FormalRV.QParamSpec.Norm.cost_is_total_on_lowerable` reachable: no leaf the compiler
    accepts is refused by depth any more.  The `none`s that remain — `.prim`, `.call`,
    `.measure`/`.cif` under a control — are refusals the LOWERING shares. -/
theorem xCtrlCost_isSome (n : Nat) : (xCtrlCost n).isSome := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

/-- An admitted record-parity body (`Circ.parBody`) has a price at EVERY control depth — which is
    why `costN?` can charge a `cifPar` at the ambient depth. -/
theorem Circ.costN?_isSome_of_parBody {b : Circ} (hb : Circ.parBody b = true)
    (n : Nat) (env : VarEnv) (aenv : ArrEnv) : (b.costN? n env aenv).isSome = true := by
  match b, hb with
  | .X _, _ => exact xCtrlCost_isSome n
  | .CX _ _, _ => exact xCtrlCost_isSome (n + 1)
  | .Rz _ _, _ =>
      match n with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => rfl
  | .ctrl _ (.Rz _ _), _ =>
      match n with
      | 0 => rfl
      | _ + 1 => rfl

theorem hCtrlCost_isSome (n : Nat) : (hCtrlCost n).isSome := by
  match n with
  | 0 => rfl
  | _ + 1 => rfl

/-- `blocksCost` never charges a measurement — the control compiler emits unitaries only.  Consumed
    by `GE2021/IdealQFT/Cost.lean`, whose `meas = 0` lemmas used to close on the `none` arms. -/
@[simp] theorem blocksCost_meas (p : Nat × Nat) : (blocksCost p).meas = 0 := by
  obtain ⟨r, x⟩ := p; rfl

@[simp] theorem xCtrlCost_meas_eq_zero {n : Nat} {c : Cost} (h : xCtrlCost n = some c) :
    c.meas = 0 := by
  match n, h with
  | 0, h => cases h; rfl
  | 1, h => cases h; rfl
  | _ + 2, h => cases h; exact blocksCost_meas _

@[simp] theorem hCtrlCost_meas_eq_zero {n : Nat} {c : Cost} (h : hCtrlCost n = some c) :
    c.meas = 0 := by
  match n, h with
  | 0, h => cases h; rfl
  | _ + 1, h => cases h; exact blocksCost_meas _

@[simp] theorem rzCtrlCost_meas (k : Nat) : (rzCtrlCost k).meas = 0 := blocksCost_meas _

section GroundnessControls

/-! **A GUARD WITH NO NEGATIVE CONTROL IS A GUARD NOBODY CAN TRUST.**  Both directions are
checked here, on terms small enough that nothing about them is in doubt. -/

/-- **THE NEGATIVE CONTROL — call-free, and NOT ground.**  A free name in a loop BOUND. -/
private def freeLoopBound : Circ :=
  Circ.forRange "i" (GExpr.lit 0) (GExpr.var "nope") (Circ.X (GExpr.lit 0))

-- `hasCall` ACCEPTS it — this is the defect, exhibited.
#guard freeLoopBound.hasCall = false
-- …and `groundClosed` REFUSES it.  If this line ever reads `true`, the guard is dead.
#guard freeLoopBound.groundClosed = false
-- AND THE NUMBER IT LETS THROUGH IS WRONG, NOT MERELY UNKNOWN — zero trips, silently.
#guard (Circ.cost? [] [] freeLoopBound).map (fun c => c.cliff) = some 0
#guard (Circ.cost? [("nope", 7)] [] freeLoopBound).map (fun c => c.cliff) = some 7
-- …and under the environment that SUPPLIES `nope`, `groundIn` accepts — `known` is the point.
#guard freeLoopBound.groundIn ["nope"] = true

/-- THE SECOND NEGATIVE CONTROL — a free name in a WIRE index.  The cost is right and the
    WIRES are wrong, which is the `qclaCtrlInPlace` shape. -/
private def freeWireIndex : Circ := Circ.X (GExpr.var "nope")

#guard freeWireIndex.hasCall = false
#guard freeWireIndex.groundClosed = false
#guard (Circ.cost? [] [] freeWireIndex).map (fun c => c.cliff) = some 1   -- cost blind to it
#guard Circ.wires [] [] freeWireIndex = [0]                              -- wire silently `0`

/-- THE POSITIVE CONTROL — a genuinely ground term is ACCEPTED, so the guard is not
    vacuously-false.  Without this the two `= false` lines above would also pass on a `groundIn`
    that returned `false` for everything. -/
private def reallyGround : Circ :=
  Circ.forRange "i" (GExpr.lit 0) (GExpr.lit 3) (Circ.X (GExpr.var "i"))

#guard reallyGround.hasCall = false
#guard reallyGround.groundClosed = true
#guard (Circ.cost? [] [] reallyGround).map (fun c => c.cliff) = some 3

-- AND A CALL IS STILL REFUSED — `groundIn` did not lose the half `hasCall` already had.
#guard (Circ.call "anything" [] MapExpr.idM).groundClosed = false

end GroundnessControls

/-! ## §10. Instantiation — the parametric ⟶ concrete boundary -/

/-- **Instantiate**: inline calls, resolve `ite`, unroll loops at concrete bounds, and resolve
    `inv` by reversing the ALREADY-inlined body. This is the boundary between the PARAMETRIC
    program (what gets frozen and hashed) and a CONCRETE circuit (what can be run, counted or
    compared). It is required — not merely convenient — because a recursive gadget whose depth
    is a symbolic expression (the QROM's `w[s]`) can never have its base-case guard resolved
    until the loops around it are concrete. `fuel` bounds nesting depth only.

    Unlike `expand` (which works without an environment and is therefore hygiene-by-naming-
    convention), this is capture-SAFE: call arguments are evaluated to literals before
    substitution, so no free variable ever crosses into a callee that rebinds it. -/
def Circ.instantiate (genv : GadgetEnv) (aenv : ArrEnv) : Nat → VarEnv → Circ → Circ
  | 0,      _,   c => c
  | fuel+1, env, c =>
    match c with
    | .call n args m =>
        -- A REVERSED CALL RESOLVES BY INLINING THE FORWARD GADGET AND REVERSING THE RESULT —
        -- the ordering, BY CONSTRUCTION.  The body is present before `Circ.reverse` touches it, so the
        -- case `Circ.reverse` cannot handle (reversing an un-expanded call) never arises, and
        -- `Circ.reverse` flips any NESTED calls so the direction carries on down.
        match genv.find (if isRev n then dropRev n else n) with
        | some d =>
            let args' := args.map (fun e => GExpr.lit (e.eval env aenv))
            let body := d.body.substE (d.params.zip args')
            let inst := Circ.instantiate genv aenv fuel env
              -- THE FALLBACK STRIPS THE MARKER, AND IT MUST.  When `Circ.place` REFUSES, this
              -- hands the un-inlined call back to the RECURSION.  If it kept the `!rev!` prefix
              -- the inner step would flip the direction AGAIN, and the outer flip below would
              -- flip it a third time — so the result would depend on the PARITY OF REMAINING FUEL
              -- (measured: true,false,true,false,… at fuel 0,1,2,3).  Handing back the FORWARD
              -- call means the inner recursion adds no reversal of its own and the single outer
              -- flip applies exactly once.  This is surface-reachable: `FormalRV/QParamSpec/Parser.lean`
              -- makes a placement MANDATORY on every `uncompute`.
              (if m.isId then body else
                (Circ.place (m.freeze env aenv) body).getD
                  (.call (if isRev n then dropRev n else n) args m))
            -- Instantiate fully, then `Circ.reverse`.  Reversing the instantiated body rather
            -- than the source body fixes the term, not only the circuit: the other order gives the
            -- same circuit with the loop's `skip` seed at the opposite end, and the downstream
            -- `rfl`s need the same term.
            -- Calls can remain in `inst`: `instantiate`'s `| 0, _, c => c` arm returns the argument
            -- untouched, so at low fuel the raw body reaches `Circ.reverse` with its calls intact.
            -- That is correct because `reverse`'s `.call` arm flips the callee's direction.
            if isRev n then Circ.reverse inst else inst
        | none   => .call n args m
    | .prim n args => .prim n (args.map (fun e => GExpr.lit (e.eval env aenv)))
    | .ite p a b =>
        if p.eval env aenv then Circ.instantiate genv aenv fuel env a
        else Circ.instantiate genv aenv fuel env b
    | .seq a b   => .seq (Circ.instantiate genv aenv fuel env a)
                         (Circ.instantiate genv aenv fuel env b)
    | .cif c b   => .cif (.lit (c.eval env aenv)) (Circ.instantiate genv aenv fuel env b)
    -- AN ADMITTED PARITY STAYS ONE NODE.  Its count is literalised and its per-record record
    --   index and selection become literal tables over the binder, so `costN?` still charges the
    --   body once and the lowering is the per-record chain it always was.  A body that is not a
    --   parity leaf, or reads the binder, keeps the per-record `cif` chain (the image of
    --   `forRange v 0 n (ite q (cif c b) skip)`): the only form whose meaning survives there.
    | .cifPar v n c q b =>
        if Circ.parBody b && !((Circ.freeVars [] b).contains v) then
          .cifPar v (.lit (n.eval env aenv))
            (GExpr.parTable v 0 ((List.range (n.eval env aenv)).map fun k => c.eval ((v, k) :: env) aenv))
            (.nonzero (GExpr.parTable v 0 ((List.range (n.eval env aenv)).map fun k =>
              if q.eval ((v, k) :: env) aenv then 1 else 0)))
            (Circ.instantiate genv aenv fuel env b)
        else
        (List.range (n.eval env aenv)).foldl
          (fun acc k => .seq acc
            (if q.eval ((v, k) :: env) aenv
             then .cif (.lit (c.eval ((v, k) :: env) aenv)) (Circ.instantiate genv aenv fuel ((v, k) :: env) b)
             else .skip)) .skip
    | .ctrl q b  => .ctrl (.lit (q.eval env aenv)) (Circ.instantiate genv aenv fuel env b)
    | .embed o b => .embed (.lit (o.eval env aenv)) (Circ.instantiate genv aenv fuel env b)
    | .forRange v lo hi b =>
        let l := lo.eval env aenv
        let h := hi.eval env aenv
        (List.range (h - l)).foldl
          (fun acc k => .seq acc (Circ.instantiate genv aenv fuel ((v, l + k) :: env) b)) .skip
    | .forRangeH v lo hi b =>
        let l := lo.eval env aenv
        let h := hi.eval env aenv
        (List.range (h - l)).foldr
          (fun k acc => .seq (Circ.instantiate genv aenv fuel ((v, l + k) :: env) b) acc) .skip
    | .forRangeDown v hi b =>
        ((List.range (hi.eval env aenv)).reverse).foldl
          (fun acc k => .seq acc (Circ.instantiate genv aenv fuel ((v, k) :: env) b)) .skip
    | .X q       => .X (.lit (q.eval env aenv))
    | .CX a b    => .CX (.lit (a.eval env aenv)) (.lit (b.eval env aenv))
    | .CCX a b d => .CCX (.lit (a.eval env aenv)) (.lit (b.eval env aenv)) (.lit (d.eval env aenv))
    | .H q       => .H (.lit (q.eval env aenv))
    | .Rz q k    => .Rz (.lit (q.eval env aenv)) (.lit (k.eval env aenv))
    | .measure q c => .measure (.lit (q.eval env aenv)) (.lit (c.eval env aenv))
    | .skip      => .skip
    -- inline and resolve the body FIRST, reverse the RESULT.  Reversing before inlining
    -- silently yields the forward circuit, because `reverse` cannot enter a `call`.

end FormalRV.Shor.Program.GateLang
