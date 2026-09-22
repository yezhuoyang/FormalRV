/-
  FormalRV.Descent.PushEmbed
  ──────────────────────────
  **EMBED NORMALISATION: eliminating `Circ.embed` by pushing the accumulated offset into every
  leaf wire index, producing an `embed`-free program with ABSOLUTE indices.**

  ## Why the pass has to exist

  The frozen program (`Shor/Program/ShorFull.lean:33`) is

      forRange "j" 0 m (ctrl (var "j") (embed (var "m") (call "modMulMCP" …)))

  The control `j` is a PHASE qubit, so `j < m`; the `embed` shifts the body UP by `m`.  Any pass
  that wants to move the control INSIDE the embed must rewrite `j` into the embedded frame, i.e.
  `j - m`, which UNDERFLOWS in `Nat` (`GExpr.sub` is truncated subtraction — `Circ.applyNat`
  would silently read wire `0`).  So control elimination cannot be performed under an `embed`;
  the embeds must be normalised away first.  This module is that normalisation.

  ## What is proved, and at which semantics

  Two independent correctness theorems, each developed RULE BY RULE (one named lemma per
  constructor, each carrying its own LOCAL obligation, assembled by one rule application per
  constructor):

   * **§3 rules / §5 assembly, `Gate` level** — `pushEmbed_toGate?` :
        `(c.pushEmbed off).toGate? env aenv = (c.toGate? env aenv).map (gateShift (off.eval env aenv))`
     This is the statement that composes directly with `FormalRV.Descent.SoundAt`
     (`Descent/PPMCompile.lean`), whose `embed` rule is already `S_Embed`.
   * **§6 rules + assembly, `applyNat` level** — `pushEmbed_applyNat` : the basis-state semantics, stated with the
     splice `spliceAt d base g` (below `d` the ambient state is untouched, at and above `d` the
     shifted program runs).  This is the statement the CONTROL-elimination pass needs, because
     `Circ.toGate?` cannot see a `ctrl` over a Toffoli (`Gate.ctrlBy .CCX = none`) while
     `Circ.applyNat` can.

  Both carry the same side condition, and it is a REAL one (§2): the accumulated offset is a
  symbolic `GExpr`, and a loop binder can CAPTURE it.  `Circ.pushSafe off c` is the decidable
  guard — at every loop node, the offset accumulated so far must not mention that node's binder.
  It is checked by `#guard` on the real Shor objects in §7, and `captureWitness_refuted` (§8)
  PROVES it cannot be dropped: with capture, the conclusion is false.

  ## The two constructors the pass CANNOT shift (named, not hidden — §8)

   * `call n args` — a gadget call's arguments are NOT uniformly wire indices.  In
     `shorGadgets`, `call "MAJ" [q+2k, q+2k+1, q+2k+2]` passes three WIRES, while
     `call "modMulConst" [bits, N, a]` passes a width, a modulus and a residue.  Nothing in the
     syntax distinguishes them, so shifting the arguments would corrupt the constants and NOT
     shifting them would leave the wires unshifted.  `pushEmbed` therefore leaves `call`
     untouched — which is exactly right for the two semantics above (`toGate?` and `applyNat`
     both refuse a `call`), and means **the pass must be run AFTER `Circ.expand`**.
     `pushEmbed_call_not_stable` (§8) proves the failure mode concretely rather than asserting
     it.
   * `prim n args` — a named primitive's arguments are register WIDTHS (`prim "QFTinv" [m]`),
     not wire indices, and the primitive's placement is not expressible in its own argument
     list.  `pushEmbed` leaves it untouched; sound for `toGate?`/`applyNat` (both refuse
     `prim`), but NOT for the matrix layer `DenoteU`.  `Circ.embedOpaqueFree` is the decidable
     guard that no `prim`/`call` sits under an `embed`; §7 checks that `shorProgramExpanded`
     satisfies it and the UNEXPANDED `shorProgram` does not.

  ## Section map

  §1 the pass · §2 the capture guard · §2b/§2c ingredients · §3 `Gate` rules · §4 structural
  post-conditions · §5 `Gate` assembly + the PPM integration corollary · §6 `applyNat` rules and
  assembly · §7 `#guard` validation on the real objects · §8 the proved obstructions ·
  §9 the 56 `#verify_clean` gates.
-/
import FormalRV.Shor.Program.Gadgets
import FormalRV.Shor.Program.ShorFull
import FormalRV.Descent.PPMCompile
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.Program.GateLang

/-! ## §1. THE PASS -/

/-- **`e` does not read the variable `v`.**  Structural, so the shadowing lemma
    (`eval_cons_of_avoidsVar`) is a direct induction.  `GExpr.freeVars` exists but returns a
    LIST and is threaded with a `bound` argument that is irrelevant here (`GExpr` has no
    binders); `avoidsVar` is the one-variable Boolean form the capture guard needs, and
    `avoidsVar_iff_not_mem_freeVars` ties the two together so nothing is defined twice. -/
def _root_.FormalRV.Symbolic.NExpr.avoidsVar (v : String) : FormalRV.Symbolic.NExpr → Bool
  | .var s   => s != v
  | .lit _   => true
  | .add a b | .sub a b | .mul a b | .div a b | .pow a b | .mod a b =>
      FormalRV.Symbolic.NExpr.avoidsVar v a && FormalRV.Symbolic.NExpr.avoidsVar v b
  | .idx _ i => FormalRV.Symbolic.NExpr.avoidsVar v i
  | .tableMax _ b => FormalRV.Symbolic.NExpr.avoidsVar v b
  -- ⚠ `ifLt` (`GExpr`'s 4-ary conditional, `edf17cd6`) — "avoids" is FORCED to mean avoiding all
  --   four subexpressions: `eval` reads BOTH comparands and one branch, and which branch is not
  --   known statically, so a `v` occurring anywhere can be read.
  | .ifLt x y a b =>
      FormalRV.Symbolic.NExpr.avoidsVar v x && FormalRV.Symbolic.NExpr.avoidsVar v y && FormalRV.Symbolic.NExpr.avoidsVar v a && FormalRV.Symbolic.NExpr.avoidsVar v b
  -- ⚠ A RECORD BAND (`GExpr.recBand`, `00_GRAMMAR.md` §7) reads all three of its index
  --   expressions — `lo` and `stride` place every bit and `hi` fixes how many there are — so
  --   "avoids" is again forced to mean avoiding all of them.
  | .recBand lo hi st =>
      FormalRV.Symbolic.NExpr.avoidsVar v lo && FormalRV.Symbolic.NExpr.avoidsVar v hi && FormalRV.Symbolic.NExpr.avoidsVar v st

syntax:max "GExpr.avoidsVar" : term
macro_rules | `(GExpr.avoidsVar) => `(FormalRV.Symbolic.NExpr.avoidsVar)

/-- **The program contains no `embed`.**  The post-condition of the pass. -/
def Circ.embedFree : Circ → Bool
  | .embed _ _          => false
  | .cif _ b            => b.embedFree
  | .ctrl _ b           => b.embedFree
  | .ite _ a b          => a.embedFree && b.embedFree
  | .seq a b            => a.embedFree && b.embedFree
  | .forRange _ _ _ b   => b.embedFree
  | .forRangeH _ _ _ b  => b.embedFree
  | .forRangeDown _ _ b => b.embedFree
  | _                   => true

/-- **EMBED NORMALISATION.**  `Circ.pushEmbed off c` runs `c` with every wire index shifted up by
    `off`, as a program with ABSOLUTE indices and no `embed` node.

    Structure preserving: loops stay loops, `ite` stays `ite`, `seq` stays `seq`; only wire
    indices change.  `embed o b` accumulates: the body is pushed at `off + o`.

    Index-vs-parameter discipline, argument by argument:
      * `X`/`CX`/`CCX`/`H` — every argument is a wire, all shifted.
      * `Rz q k` — `q` is a wire, `k` is the PHASE index `-π/2^k`.  Only `q` is shifted.
      * `measure q c` / `cif c b` — this language has no separate classical file: `Circ.mz` is
        `measure q q ; cif q (X q)` and `Circ.classicalOK` REQUIRES `c = q`, i.e. a classical
        slot is named by its own wire.  Both are therefore shifted, which is what keeps
        `classicalOK` invariant under the pass.
      * `ctrl c b` — `c` is a wire, shifted; the body is pushed at the same offset.
      * `prim`/`call` — arguments are parameters resp. mixed; left UNTOUCHED.  See the module
        header and §8. -/
def Circ.pushEmbed : GExpr → Circ → Circ
  | _,   .skip          => .skip
  | off, .X q           => .X (.add off q)
  | off, .CX a b        => .CX (.add off a) (.add off b)
  | off, .CCX a b c     => .CCX (.add off a) (.add off b) (.add off c)
  | off, .H q           => .H (.add off q)
  | off, .Rz q k        => .Rz (.add off q) k
  | off, .measure q c   => .measure (.add off q) (.add off c)
  | off, .cif c b       => .cif (.add off c) (Circ.pushEmbed off b)
  | _,   .prim n args   => .prim n args
  | _,   .call n args m => .call n args m
  | off, .ctrl c b      => .ctrl (.add off c) (Circ.pushEmbed off b)
  | off, .embed o b     => Circ.pushEmbed (.add off o) b
  | off, .ite p a b     => .ite p (Circ.pushEmbed off a) (Circ.pushEmbed off b)
  | off, .seq a b       => .seq (Circ.pushEmbed off a) (Circ.pushEmbed off b)
  | off, .forRange v lo hi b  => .forRange v lo hi (Circ.pushEmbed off b)
  | off, .forRangeH v lo hi b => .forRangeH v lo hi (Circ.pushEmbed off b)
  | off, .forRangeDown v hi b => .forRangeDown v hi (Circ.pushEmbed off b)

/-! ## §2. THE CAPTURE GUARD

The offset is a symbolic `GExpr`, and `pushEmbed` pushes it THROUGH loop binders.  A leaf inside
`forRange "m" …` receives `add (var "m") q`, and `var "m"` there denotes the LOOP INDEX, not the
outer parameter — capture.  `pushSafe` is the decidable guard: at each loop node, the offset
ACCUMULATED SO FAR must not mention that node's binder.  Deeper `embed` offsets may mention it
freely, because the correctness statement is per-environment and those offsets are evaluated in
the same extended environment on both sides. -/

/-- **The capture guard.**  `Circ.pushSafe off c` — at every loop node of `c`, the offset
    accumulated down to that node avoids the node's binder. -/
def Circ.pushSafe : GExpr → Circ → Bool
  | off, .cif _ b             => Circ.pushSafe off b
  | off, .ctrl _ b            => Circ.pushSafe off b
  | off, .ite _ a b           => Circ.pushSafe off a && Circ.pushSafe off b
  | off, .seq a b             => Circ.pushSafe off a && Circ.pushSafe off b
  | off, .embed o b           => Circ.pushSafe (.add off o) b
  | off, .forRange v _ _ b    => GExpr.avoidsVar v off && Circ.pushSafe off b
  | off, .forRangeH v _ _ b   => GExpr.avoidsVar v off && Circ.pushSafe off b
  | off, .forRangeDown v _ b  => GExpr.avoidsVar v off && Circ.pushSafe off b
  | _,   _                    => true

/-- `c` contains a `prim` or an un-inlined `call` somewhere. -/
def Circ.hasOpaque : Circ → Bool
  | .prim _ _           => true
  | .call _ _ _           => true
  | .cif _ b            => b.hasOpaque
  | .ctrl _ b           => b.hasOpaque
  | .embed _ b          => b.hasOpaque
  | .ite _ a b          => a.hasOpaque || b.hasOpaque
  | .seq a b            => a.hasOpaque || b.hasOpaque
  | .forRange _ _ _ b   => b.hasOpaque
  | .forRangeH _ _ _ b  => b.hasOpaque
  | .forRangeDown _ _ b => b.hasOpaque
  | _                   => false

/-- **The honesty guard for the layers above `toGate?`.**  No `prim` and no `call` sits under an
    `embed` — the two constructors `pushEmbed` cannot shift.  At offset `0` leaving them alone is
    exact, so a program satisfying this is normalised faithfully at EVERY semantics, including
    the matrix layer `DenoteU` where `prim "QFTinv"` actually means something. -/
def Circ.embedOpaqueFree : Circ → Bool
  | .embed _ b          => !b.hasOpaque
  | .cif _ b            => b.embedOpaqueFree
  | .ctrl _ b           => b.embedOpaqueFree
  | .ite _ a b          => a.embedOpaqueFree && b.embedOpaqueFree
  | .seq a b            => a.embedOpaqueFree && b.embedOpaqueFree
  | .forRange _ _ _ b   => b.embedOpaqueFree
  | .forRangeH _ _ _ b  => b.embedOpaqueFree
  | .forRangeDown _ _ b => b.embedOpaqueFree
  | _                   => true

/-! ## §2b. The basis-state SPLICE, the shape the `applyNat` theorem needs.

`Circ.applyNat`'s `embed` arm (GateLang.lean:238) is
`fun i => if d ≤ i then b.applyNat env (fun j => f (j+d)) (i-d) else f i` — the body runs on the
SHIFTED VIEW of the state and its result is spliced back in above `d`, with the ambient state
kept below `d`.  `spliceAt` names exactly that splice, and it is the invariant the pass
preserves: `pushEmbed` only ever writes wires `≥ off`, so the part of the state below `off` is
carried through untouched. -/

/-- `spliceAt d base g` — `g` shifted up by `d`, laid over the ambient state `base`. -/
def spliceAt (d : Nat) (base g : Nat → Bool) : Nat → Bool :=
  fun i => if d ≤ i then g (i - d) else base i

/-- Every state is its own trivial splice: `spliceAt d f (shifted view of f) = f`. -/
theorem spliceAt_self (d : Nat) (f : Nat → Bool) :
    spliceAt d f (fun j => f (j + d)) = f := by
  funext i
  simp only [spliceAt]
  by_cases h : d ≤ i
  · simp [h, Nat.sub_add_cancel h]
  · simp [h]

end FormalRV.Shor.Program.GateLang

namespace FormalRV.Descent.PushEmbed
-- Re-opened so references to sibling Descent modules still resolve unqualified.
open FormalRV.Descent

open FormalRV.Shor.Program.GateLang
open FormalRV.PauliRotation
open FormalRV.Framework (Gate)

/-! ## §2c. The three ingredients the rules consume.

`gateShift_gateShift` (two shifts accumulate into one) is REUSED from
`Descent/PPMCompile.lean:125`; nothing here restates it. -/

/-- **Shadowing is harmless when the expression does not read the binder.**  The one substantive
    fact behind the capture guard. -/
theorem eval_cons_of_avoidsVar {v : String} {n : Nat} {env : VarEnv} {aenv : ArrEnv} :
    ∀ {e : GExpr}, GExpr.avoidsVar v e = true →
      e.eval ((v, n) :: env) aenv = e.eval env aenv := by
  intro e
  induction e with
  | var s =>
      intro h
      have hvs : ¬ (v = s) := by
        have : ¬ (s = v) := by simpa [FormalRV.Symbolic.NExpr.avoidsVar] using h
        exact fun hc => this hc.symm
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hvs]
  | lit n => intro _; rfl
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb
  | pow a b iha ihb | mod a b iha ihb =>
      intro h
      have h' := (Bool.and_eq_true _ _).mp h
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, iha h'.1, ihb h'.2]
  | idx nm i ih =>
      intro h
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, ih h]
  | tableMax nm b ih =>
      intro h
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, ih h]
  -- ★ the conditional reads both comparands and one branch; `avoidsVar` is a 4-way `&&`, which
  --   left-associates, hence `h.1.1.1 … h.2`.
  | ifLt x y a b ihx ihy iha ihb =>
      intro h
      simp only [FormalRV.Symbolic.NExpr.avoidsVar, Bool.and_eq_true] at h
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, ihx h.1.1.1, ihy h.1.1.2, iha h.1.2, ihb h.2]
  -- ★ the same, three ways: a 3-way `&&` left-associates, hence `h.1.1 … h.2`.
  | recBand lo hi st ihlo ihhi ihst =>
      intro h
      simp only [FormalRV.Symbolic.NExpr.avoidsVar, Bool.and_eq_true] at h
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, ihlo h.1.1, ihhi h.1.2, ihst h.2]

/-- **Controlling a shifted gate = shifting the controlled gate**, with the control shifted too.
    Needed by `R_Ctrl`; `Gate.ctrlBy` is GateLang's own (GateLang.lean:972). -/
theorem ctrlBy_gateShift (d c : Nat) : ∀ g : Gate,
    Gate.ctrlBy (d + c) (gateShift d g) = (Gate.ctrlBy c g).map (gateShift d) := by
  intro g
  induction g with
  | I => rfl
  | X q => rfl
  | CX a b => rfl
  | CCX a b c => rfl
  | seq g h ihg ihh =>
      show (match Gate.ctrlBy (d + c) (gateShift d g), Gate.ctrlBy (d + c) (gateShift d h) with
            | some g', some h' => some (Gate.seq g' h') | _, _ => none) = _
      rw [ihg, ihh]
      show _ = (match Gate.ctrlBy c g, Gate.ctrlBy c h with
                | some g', some h' => some (Gate.seq g' h') | _, _ => none).map _
      cases Gate.ctrlBy c g with
      | none => rfl
      | some g' => cases Gate.ctrlBy c h with
                   | none => rfl
                   | some h' => rfl

/-- The `foldl` bridge, at the `gateShift` level (`forRange` / `forRangeDown` association). -/
theorem foldl_shift_bridge (d : Nat) (F G : Nat → Option Gate)
    (h : ∀ k, F k = (G k).map (gateShift d)) :
    ∀ (ks : List Nat) (aF aG : Option Gate), aF = aG.map (gateShift d) →
      ks.foldl (fun acc k => match acc, F k with
                             | some g, some h => some (Gate.seq g h) | _, _ => none) aF
        = (ks.foldl (fun acc k => match acc, G k with
                                  | some g, some h => some (Gate.seq g h) | _, _ => none) aG).map
            (gateShift d) := by
  intro ks
  induction ks with
  | nil => intro aF aG hA; exact hA
  | cons k ks ih =>
      intro aF aG hA
      refine ih _ _ ?_
      subst hA
      cases aG with
      | none => simp [h k]
      | some g =>
          cases hg : G k with
          | none => simp [h k, hg]
          | some g' => simp [h k, hg, gateShift]

/-- The `foldr` bridge, at the `gateShift` level (the HEAD-FIRST `forRangeH` association). -/
theorem foldr_shift_bridge (d : Nat) (F G : Nat → Option Gate)
    (h : ∀ k, F k = (G k).map (gateShift d)) :
    ∀ (ks : List Nat) (aF aG : Option Gate), aF = aG.map (gateShift d) →
      ks.foldr (fun k acc => match F k, acc with
                             | some g, some h => some (Gate.seq g h) | _, _ => none) aF
        = (ks.foldr (fun k acc => match G k, acc with
                                  | some g, some h => some (Gate.seq g h) | _, _ => none) aG).map
            (gateShift d) := by
  intro ks
  induction ks with
  | nil => intro aF aG hA; exact hA
  | cons k ks ih =>
      intro aF aG hA
      have hrec := ih aF aG hA
      show (match F k, List.foldr _ aF ks with
            | some g, some h => some (Gate.seq g h) | _, _ => none) = _
      rw [hrec]
      cases hg : G k with
      | none => simp [h k, hg]
      | some g =>
          cases hf : (ks.foldr (fun k acc => match G k, acc with
                    | some g, some h => some (Gate.seq g h) | _, _ => none) aG) with
          | none => simp [h k, hg, hf]
          | some g' => simp [h k, hg, hf, gateShift]

/-! ## §3. CORRECTNESS AT THE `Gate` LEVEL — RULE BY RULE.

**The obligation.**  `PushOK env aenv off c` — normalising `c` at offset `off` and then lowering
is the same as lowering `c` and shifting the resulting `Gate`.  An equation between `Option`s,
so the out-of-fragment cases (`none = none`) are part of the statement, not a side condition.

One lemma per constructor, each with a LOCAL obligation: `R_Seq` assumes its two subprograms are
already normalised correctly and establishes the composite; `R_CX` mentions `CX` and nothing
else; the three loop rules each carry the CAPTURE obligation for their own binder, and nothing
else.  `pushEmbed_toGate?` (§5) is then one rule application per constructor. -/

/-- **The `Gate`-level obligation** of the embed-normalisation pass. -/
def PushOK (env : VarEnv) (aenv : ArrEnv) (off : GExpr) (c : Circ) : Prop :=
  (Circ.pushEmbed off c).toGate? env aenv
    = (c.toGate? env aenv).map (gateShift (off.eval env aenv))

/-! ### Leaf rules.  Each is local: it mentions one constructor and nothing else. -/

theorem R_Skip (env aenv off) : PushOK env aenv off .skip := rfl
theorem R_X (env aenv off) (q : GExpr) : PushOK env aenv off (.X q) := rfl
theorem R_CX (env aenv off) (a b : GExpr) : PushOK env aenv off (.CX a b) := rfl
theorem R_CCX (env aenv off) (a b c : GExpr) : PushOK env aenv off (.CCX a b c) := rfl

/-! ### Out-of-fragment rules.  Both sides are `none`; the boundary is IN the theorem.
`R_Prim` and `R_Call` are exactly where the pass leaves the arguments alone (§7): sound here
because `toGate?` refuses both constructors on EITHER side. -/

theorem R_H (env aenv off) (q : GExpr) : PushOK env aenv off (.H q) := rfl
theorem R_Rz (env aenv off) (q k : GExpr) : PushOK env aenv off (.Rz q k) := rfl
theorem R_Measure (env aenv off) (q c : GExpr) : PushOK env aenv off (.measure q c) := rfl
theorem R_Cif (env aenv off) (c : GExpr) (b : Circ) : PushOK env aenv off (.cif c b) := rfl
theorem R_Prim (env aenv off) (n : String) (args : List GExpr) :
    PushOK env aenv off (.prim n args) := rfl
theorem R_Call (env aenv off) (n : String) (args : List GExpr) :
    PushOK env aenv off (.call n args MapExpr.idM) := rfl
/-! ### Structural rules.  **Each hypothesis is the sub-obligation** — that is the point. -/

/-- `[R-Seq]`  Assume both subprograms normalise correctly; then so does their composition. -/
theorem R_Seq {env aenv off} {a b : Circ}
    (ha : PushOK env aenv off a) (hb : PushOK env aenv off b) :
    PushOK env aenv off (a ⨾ b) := by
  show (match (Circ.pushEmbed off a).toGate? env aenv, (Circ.pushEmbed off b).toGate? env aenv with
        | some g, some h => some (Gate.seq g h) | _, _ => none) = _
  show _ = (match a.toGate? env aenv, b.toGate? env aenv with
            | some g, some h => some (Gate.seq g h) | _, _ => none).map _
  rw [ha, hb]
  cases a.toGate? env aenv with
  | none => rfl
  | some g => cases b.toGate? env aenv with
              | none => rfl
              | some h => rfl

/-- `[R-Embed]`  **The rule that eliminates the constructor.**  Assume the body normalises
correctly at the ACCUMULATED offset `off + o`; the `embed` node itself then disappears.  Two
shifts compose into one — `gateShift_gateShift`, reused from `PPMCompile`. -/
theorem R_Embed {env aenv off} {o : GExpr} {b : Circ}
    (hb : PushOK env aenv (.add off o) b) :
    PushOK env aenv off (.embed o b) := by
  show (Circ.pushEmbed (.add off o) b).toGate? env aenv = _
  rw [hb]
  show ((b.toGate? env aenv).map (gateShift (off.eval env aenv + o.eval env aenv)))
        = (match b.toGate? env aenv with
           | some g => some (gateShift (o.eval env aenv) g) | none => none).map _
  cases b.toGate? env aenv with
  | none => rfl
  | some g => simp [gateShift_gateShift]

/-- `[R-Ctrl]`  Assume the body normalises correctly; the CONTROL WIRE is shifted too, which is
what `ctrlBy_gateShift` says is compatible with `Gate.ctrlBy`.  (`toGate?` still returns `none`
when the controlled body contains a Toffoli — that boundary is `Gate.ctrlBy`'s, and it is
preserved on both sides.) -/
theorem R_Ctrl {env aenv off} {c : GExpr} {b : Circ}
    (hb : PushOK env aenv off b) :
    PushOK env aenv off (.ctrl c b) := by
  show (match (Circ.pushEmbed off b).toGate? env aenv with
        | some g => Gate.ctrlBy ((GExpr.add off c).eval env aenv) g | none => none) = _
  show _ = (match b.toGate? env aenv with
            | some g => Gate.ctrlBy (c.eval env aenv) g | none => none).map _
  rw [hb]
  cases b.toGate? env aenv with
  | none => rfl
  | some g =>
      show Gate.ctrlBy (off.eval env aenv + c.eval env aenv) (gateShift (off.eval env aenv) g)
             = (Gate.ctrlBy (c.eval env aenv) g).map (gateShift (off.eval env aenv))
      exact ctrlBy_gateShift _ _ g

/-- `[R-Ite]`  Assume BOTH branches normalise correctly (the predicate is a PARAMETER, so which
branch survives is decided at instantiation, not by the pass). -/
theorem R_Ite {env aenv off} {p : GPred} {a b : Circ}
    (ha : PushOK env aenv off a) (hb : PushOK env aenv off b) :
    PushOK env aenv off (.ite p a b) := by
  show (if p.eval env aenv then (Circ.pushEmbed off a).toGate? env aenv
        else (Circ.pushEmbed off b).toGate? env aenv) = _
  show _ = (if p.eval env aenv then a.toGate? env aenv else b.toGate? env aenv).map _
  by_cases hp : p.eval env aenv = true
  · rw [if_pos hp, if_pos hp]; exact ha
  · rw [if_neg hp, if_neg hp]; exact hb

/-- `[R-ForRange]`  TWO local obligations, and the second is the whole reason §2 exists:
    * `hoff` — **no capture**: the offset must not read the loop binder, else the shifted leaves
      inside the body would denote the LOOP INDEX instead of the outer parameter;
    * `hb` — the body normalises correctly at every iteration. -/
theorem R_ForRange {env aenv off} {v : String} {lo hi : GExpr} {b : Circ}
    (hoff : ∀ k : Nat, off.eval ((v, lo.eval env aenv + k) :: env) aenv = off.eval env aenv)
    (hb : ∀ k : Nat, PushOK ((v, lo.eval env aenv + k) :: env) aenv off b) :
    PushOK env aenv off (.forRange v lo hi b) := by
  show (List.range _).foldl _ (some Gate.I) = _
  show _ = ((List.range _).foldl _ (some Gate.I)).map _
  refine foldl_shift_bridge (off.eval env aenv) _ _ (fun k => ?_) _ (some Gate.I) (some Gate.I) rfl
  rw [hb k, hoff k]

/-- `[R-ForRangeH]`  Same two obligations; the HEAD-FIRST association (a `foldr`). -/
theorem R_ForRangeH {env aenv off} {v : String} {lo hi : GExpr} {b : Circ}
    (hoff : ∀ k : Nat, off.eval ((v, lo.eval env aenv + k) :: env) aenv = off.eval env aenv)
    (hb : ∀ k : Nat, PushOK ((v, lo.eval env aenv + k) :: env) aenv off b) :
    PushOK env aenv off (.forRangeH v lo hi b) := by
  show (List.range _).foldr _ (some Gate.I) = _
  show _ = ((List.range _).foldr _ (some Gate.I)).map _
  refine foldr_shift_bridge (off.eval env aenv) _ _ (fun k => ?_) _ (some Gate.I) (some Gate.I) rfl
  rw [hb k, hoff k]

/-- `[R-ForRangeDown]`  Same two obligations; the descending range. -/
theorem R_ForRangeDown {env aenv off} {v : String} {hi : GExpr} {b : Circ}
    (hoff : ∀ k : Nat, off.eval ((v, k) :: env) aenv = off.eval env aenv)
    (hb : ∀ k : Nat, PushOK ((v, k) :: env) aenv off b) :
    PushOK env aenv off (.forRangeDown v hi b) := by
  show ((List.range _).reverse).foldl _ (some Gate.I) = _
  show _ = (((List.range _).reverse).foldl _ (some Gate.I)).map _
  refine foldl_shift_bridge (off.eval env aenv) _ _ (fun k => ?_) _ (some Gate.I) (some Gate.I) rfl
  rw [hb k, hoff k]

/-! ## §4. STRUCTURAL POST-CONDITIONS: the `embed` constructor is gone, and the guards survive. -/

/-- **★ THE PASS ELIMINATES `embed`.**  Unconditional and structural. -/
theorem pushEmbed_embedFree : ∀ (c : Circ) (off : GExpr),
    (Circ.pushEmbed off c).embedFree = true := by
  intro c
  induction c with
  | skip | X q | CX a b | CCX a b c | H q | Rz q k | measure q c
  | prim n args | call n args => intro off; rfl
  | cif c b ih => intro off; exact ih off
  | ctrl c b ih => intro off; exact ih off
  | embed o b ih => intro off; exact ih (.add off o)
  | ite p a b iha ihb => intro off; simp [Circ.pushEmbed, Circ.embedFree, iha, ihb]
  | seq a b iha ihb => intro off; simp [Circ.pushEmbed, Circ.embedFree, iha, ihb]
  | forRange v lo hi b ih => intro off; exact ih off
  | forRangeH v lo hi b ih => intro off; exact ih off
  | forRangeDown v hi b ih => intro off; exact ih off

/-- The pass never introduces a quantum control, so `Circ.ctrlFree` — the fragment hypothesis of
    `FormalRV.Descent.soundAt` — survives it.  This is what lets §5's corollary hand the
    normalised program straight to the PPM compiler. -/
theorem pushEmbed_ctrlFree : ∀ (c : Circ) (off : GExpr),
    c.ctrlFree = true → (Circ.pushEmbed off c).ctrlFree = true := by
  intro c
  induction c with
  | skip | X q | CX a b | CCX a b c | H q | Rz q k | measure q c
  | prim n args | call n args => intro off _; rfl
  | cif c b ih => intro off h; exact ih off h
  | ctrl c b ih => intro off h; simp [Circ.ctrlFree] at h
  | embed o b ih => intro off h; exact ih (.add off o) h
  | ite p a b iha ihb =>
      intro off h
      simp only [Circ.pushEmbed, Circ.ctrlFree, Bool.and_eq_true] at h ⊢
      exact ⟨iha off h.1, ihb off h.2⟩
  | seq a b iha ihb =>
      intro off h
      simp only [Circ.pushEmbed, Circ.ctrlFree, Bool.and_eq_true] at h ⊢
      exact ⟨iha off h.1, ihb off h.2⟩
  | forRange v lo hi b ih => intro off h; exact ih off h
  | forRangeH v lo hi b ih => intro off h; exact ih off h
  | forRangeDown v hi b ih => intro off h; exact ih off h

/-- The pass never introduces a `call` or an `inv`, so `Circ.noCall` survives it. -/
theorem pushEmbed_noCall : ∀ (c : Circ) (off : GExpr),
    c.noCall = true → (Circ.pushEmbed off c).noCall = true := by
  intro c
  induction c with
  | skip | X q | CX a b | CCX a b c | H q | Rz q k | measure q c
  | prim n args => intro off _; rfl
  | call n args => intro off h; simp [Circ.noCall] at h
  | cif c b ih => intro off h; exact ih off h
  | ctrl c b ih => intro off h; exact ih off h
  | embed o b ih => intro off h; exact ih (.add off o) h
  | ite p a b iha ihb =>
      intro off h
      simp only [Circ.pushEmbed, Circ.noCall, Bool.and_eq_true] at h ⊢
      exact ⟨iha off h.1, ihb off h.2⟩
  | seq a b iha ihb =>
      intro off h
      simp only [Circ.pushEmbed, Circ.noCall, Bool.and_eq_true] at h ⊢
      exact ⟨iha off h.1, ihb off h.2⟩
  | forRange v lo hi b ih => intro off h; exact ih off h
  | forRangeH v lo hi b ih => intro off h; exact ih off h
  | forRangeDown v hi b ih => intro off h; exact ih off h

/-! ## §5. ★ ASSEMBLY (`Gate` level).  One rule application per constructor. -/

/-- **★ EMBED NORMALISATION IS CORRECT** at the `Gate` semantics.

    ⚠ **HONEST SCOPE (audit 2026-07-28).**  `PushOK` is an `Option` equation, and it reads
    `none = none.map _` at EIGHT constructors (`H`, `Rz`, `measure`, `cif`, `prim`, `call`, `inv`,
    and `ctrl`-over-Toffoli via `Gate.ctrlBy .CCX = none`).  `shorProgramExpanded` contains three
    `prim`s and a `ctrl` over Toffolis, so `shorProgramExpanded.toGate? = none` and THIS THEOREM
    CARRIES NO CONTENT ON THE FROZEN PROGRAM.  The §7 guards on `shorProgram` /
    `shorProgramExpanded` check `embedFree` and structural facts, not semantics.  The theorem with
    content on the frozen program's shape is the basis-state one (`pushEmbed_applyNat`), which
    does not route through `toGate?`.  All the mathematics is in the
    §3 rules; this is bookkeeping, which is what a rule-by-rule presentation is for.  The only
    hypothesis is the decidable capture guard, which §6 checks on the real Shor objects. -/
theorem pushEmbed_toGate? : ∀ (c : Circ) (off : GExpr), Circ.pushSafe off c = true →
    ∀ (env : VarEnv) (aenv : ArrEnv), PushOK env aenv off c := by
  intro c
  induction c with
  | skip => exact fun off _ env aenv => R_Skip env aenv off
  | X q => exact fun off _ env aenv => R_X env aenv off q
  | CX a b => exact fun off _ env aenv => R_CX env aenv off a b
  | CCX a b c => exact fun off _ env aenv => R_CCX env aenv off a b c
  | H q => exact fun off _ env aenv => R_H env aenv off q
  | Rz q k => exact fun off _ env aenv => R_Rz env aenv off q k
  | measure q c => exact fun off _ env aenv => R_Measure env aenv off q c
  | cif c b _ => exact fun off _ env aenv => R_Cif env aenv off c b
  | prim n args => exact fun off _ env aenv => R_Prim env aenv off n args
  | call n args => exact fun off _ env aenv => R_Call env aenv off n args
  | ctrl c b ih => exact fun off h env aenv => R_Ctrl (ih off h env aenv)
  | embed o b ih => exact fun off h env aenv => R_Embed (ih (.add off o) h env aenv)
  | ite p a b iha ihb =>
      intro off h env aenv
      have h' := (Bool.and_eq_true _ _).mp h
      exact R_Ite (iha off h'.1 env aenv) (ihb off h'.2 env aenv)
  | seq a b iha ihb =>
      intro off h env aenv
      have h' := (Bool.and_eq_true _ _).mp h
      exact R_Seq (iha off h'.1 env aenv) (ihb off h'.2 env aenv)
  | forRange v lo hi b ih =>
      intro off h env aenv
      have h' := (Bool.and_eq_true _ _).mp h
      exact R_ForRange (fun _ => eval_cons_of_avoidsVar h'.1) (fun k => ih off h'.2 _ aenv)
  | forRangeH v lo hi b ih =>
      intro off h env aenv
      have h' := (Bool.and_eq_true _ _).mp h
      exact R_ForRangeH (fun _ => eval_cons_of_avoidsVar h'.1) (fun k => ih off h'.2 _ aenv)
  | forRangeDown v hi b ih =>
      intro off h env aenv
      have h' := (Bool.and_eq_true _ _).mp h
      exact R_ForRangeDown (fun _ => eval_cons_of_avoidsVar h'.1) (fun k => ih off h'.2 _ aenv)

/-- **The integration corollary**: the normalised program hands straight to the existing PPM
    compiler.  `soundAt` (`Descent/PPMCompile.lean`) is applied at offset `0` — which is the
    point of the pass: after normalisation there is no offset left to thread. -/
theorem pushEmbed_rots? (c : Circ) (off : GExpr) (hs : Circ.pushSafe off c = true)
    (hf : c.ctrlFree = true) (env : VarEnv) (aenv : ArrEnv) :
    Circ.rots? env aenv 0 (Circ.pushEmbed off c)
      = (c.toGate? env aenv).map (fun g => gateRots (gateShift (off.eval env aenv) g)) := by
  have h1 := soundAt (Circ.pushEmbed off c) (pushEmbed_ctrlFree c off hf) env aenv 0
  rw [h1, pushEmbed_toGate? c off hs env aenv]
  cases c.toGate? env aenv with
  | none => rfl
  | some g => simp [gateShift_gateShift]

/-! ## §6. CORRECTNESS AT THE `applyNat` (BASIS-STATE) LEVEL — RULE BY RULE.

The `Gate` level of §3 is blind to `ctrl` over a Toffoli (`Gate.ctrlBy .CCX = none`, so `toGate?`
returns `none` on BOTH sides and the equation is vacuous there).  `Circ.applyNat` is not blind to
it, and it is the semantics the control-elimination pass reasons in.  So the pass is proved a
second time, independently, against `applyNat`.

**The obligation.**  `PushNatOK env off c` — running the NORMALISED program on a state whose
part at and above `off` is `g` (and below `off` is the untouched ambient `base`) reproduces
running `c` on `g` and splicing the result back at `off`.  `spliceAt_self` (§2b) turns this into
the plain statement for any single input state.

One lemma per constructor.  `N_Seq` is the reason the splice — rather than "agrees above `off`"
— is the right invariant: it composes in one line. -/

/-- Reading a spliced state at a shifted wire is reading the body's own state. -/
@[simp] theorem spliceAt_shift (d : Nat) (base g : Nat → Bool) (q : Nat) :
    spliceAt d base g (d + q) = g q := by
  simp [spliceAt]

/-- **Writing a shifted wire is writing the body's own wire.**  The one substantive fact behind
    every leaf rule. -/
theorem setBit_spliceAt (d q : Nat) (b : Bool) (base g : Nat → Bool) :
    setBit (spliceAt d base g) (d + q) b = spliceAt d base (setBit g q b) := by
  funext i
  simp only [setBit, spliceAt]
  by_cases h : d ≤ i
  · simp only [h, if_pos]
    by_cases hq : i = d + q
    · subst hq; simp
    · have hq' : ¬ (i - d = q) := by omega
      simp [hq, hq']
  · have : ¬ (i = d + q) := by omega
    simp [this, h]

/-- The `foldl` bridge for all three loop forms (`Circ.applyNat` folds LEFT in every one). -/
theorem foldl_splice_bridge (d : Nat) (base : Nat → Bool)
    (F G : Nat → (Nat → Bool) → (Nat → Bool))
    (h : ∀ k g, F k (spliceAt d base g) = spliceAt d base (G k g)) :
    ∀ (ks : List Nat) (g : Nat → Bool),
      ks.foldl (fun acc k => F k acc) (spliceAt d base g)
        = spliceAt d base (ks.foldl (fun acc k => G k acc) g) := by
  intro ks
  induction ks with
  | nil => intro g; rfl
  | cons k ks ih => intro g; show List.foldl _ (F k _) _ = _; rw [h k g]; exact ih (G k g)

/-- **The `applyNat`-level obligation** of the embed-normalisation pass. -/
def PushNatOK (env : VarEnv) (off : GExpr) (c : Circ) : Prop :=
  ∀ base g : Nat → Bool,
    Circ.applyNat env (Circ.pushEmbed off c) (spliceAt (off.eval env) base g)
      = spliceAt (off.eval env) base (Circ.applyNat env c g)

/-! ### Leaf rules. -/

theorem N_Skip (env off) : PushNatOK env off .skip := fun _ _ => rfl

theorem N_X (env off) (q : GExpr) : PushNatOK env off (.X q) := by
  intro base g
  show setBit (spliceAt _ base g) ((GExpr.add off q).eval env)
        (!(spliceAt _ base g ((GExpr.add off q).eval env))) = _
  show setBit (spliceAt _ base g) (off.eval env + q.eval env)
        (!(spliceAt _ base g (off.eval env + q.eval env))) = _
  rw [spliceAt_shift, setBit_spliceAt]
  rfl

theorem N_CX (env off) (a b : GExpr) : PushNatOK env off (.CX a b) := by
  intro base g
  show setBit (spliceAt _ base g) (off.eval env + b.eval env)
        (xor (spliceAt _ base g (off.eval env + b.eval env))
             (spliceAt _ base g (off.eval env + a.eval env))) = _
  rw [spliceAt_shift, spliceAt_shift, setBit_spliceAt]
  rfl

theorem N_CCX (env off) (a b c : GExpr) : PushNatOK env off (.CCX a b c) := by
  intro base g
  show setBit (spliceAt _ base g) (off.eval env + c.eval env)
        (xor (spliceAt _ base g (off.eval env + c.eval env))
             ((spliceAt _ base g (off.eval env + a.eval env))
               && (spliceAt _ base g (off.eval env + b.eval env)))) = _
  rw [spliceAt_shift, spliceAt_shift, spliceAt_shift, setBit_spliceAt]
  rfl

/-! ### Rules for the constructors `applyNat` reads as the identity.  Both sides are the input
state; the boundary is IN the theorem.  `N_Prim`/`N_Call` are where the pass declines to shift
the arguments (§7) — sound here because `applyNat` gives both the identity on EITHER side. -/

theorem N_H (env off) (q : GExpr) : PushNatOK env off (.H q) := fun _ _ => rfl
theorem N_Rz (env off) (q k : GExpr) : PushNatOK env off (.Rz q k) := fun _ _ => rfl
theorem N_Measure (env off) (q c : GExpr) : PushNatOK env off (.measure q c) := fun _ _ => rfl
theorem N_Cif (env off) (c : GExpr) (b : Circ) : PushNatOK env off (.cif c b) := fun _ _ => rfl
theorem N_Prim (env off) (n : String) (args : List GExpr) :
    PushNatOK env off (.prim n args) := fun _ _ => rfl
theorem N_Call (env off) (n : String) (args : List GExpr) :
    PushNatOK env off (.call n args MapExpr.idM) := fun _ _ => rfl
/-! ### Structural rules. -/

/-- `[N-Seq]`  **One line** — which is the payoff of stating the invariant as a splice: the
output of the first subprogram is again a splice, at the same offset, ready for the second. -/
theorem N_Seq {env off} {a b : Circ}
    (ha : PushNatOK env off a) (hb : PushNatOK env off b) :
    PushNatOK env off (a ⨾ b) := by
  intro base g
  show Circ.applyNat env (Circ.pushEmbed off b) (Circ.applyNat env (Circ.pushEmbed off a) _) = _
  rw [ha base g, hb base (Circ.applyNat env a g)]
  rfl

/-- `[N-Ctrl]`  Assume the body normalises correctly.  The CONTROL WIRE is shifted, and reading a
spliced state at the shifted wire is reading the body's own state — so the branch taken is the
same one.  This rule is the reason §6 exists: `toGate?` cannot state it for a Toffoli body. -/
theorem N_Ctrl {env off} {c : GExpr} {b : Circ}
    (hb : PushNatOK env off b) :
    PushNatOK env off (.ctrl c b) := by
  intro base g
  show (if spliceAt _ base g (off.eval env + c.eval env)
        then Circ.applyNat env (Circ.pushEmbed off b) (spliceAt _ base g)
        else spliceAt _ base g) = _
  rw [spliceAt_shift]
  by_cases hc : g (c.eval env) = true
  · simp only [hc, if_true]
    rw [hb base g]
    show _ = spliceAt _ base (if g (c.eval env) then Circ.applyNat env b g else g)
    simp [hc]
  · simp only [Bool.not_eq_true] at hc
    simp only [hc, Bool.false_eq_true, if_false]
    show _ = spliceAt _ base (if g (c.eval env) then Circ.applyNat env b g else g)
    simp [hc]

/-- `[N-Embed]`  **The rule that eliminates the constructor**, at the basis-state semantics.
Assume the body normalises correctly at the ACCUMULATED offset `off + o`.  The content is that
`applyNat`'s own `embed` arm — run the body on the shifted VIEW of the state and splice the
result back above `o` — is exactly a splice at `off + o` of a splice at `off`. -/
theorem N_Embed {env off} {o : GExpr} {b : Circ}
    (hb : PushNatOK env (.add off o) b) :
    PushNatOK env off (.embed o b) := by
  intro base g
  set d := off.eval env with hd
  set ov := o.eval env with hov
  have hview : (fun j => spliceAt d base g (j + (d + ov))) = (fun j => g (j + ov)) := by
    funext j
    simp only [spliceAt]
    have h1 : d ≤ j + (d + ov) := by omega
    have h2 : j + (d + ov) - d = j + ov := by omega
    simp [h1, h2]
  have key : spliceAt (d + ov) (spliceAt d base g) (fun j => g (j + ov)) = spliceAt d base g := by
    funext i
    simp only [spliceAt]
    by_cases h1 : d + ov ≤ i
    · have h2 : d ≤ i := by omega
      have h3 : i - (d + ov) + ov = i - d := by omega
      simp [h1, h2, h3]
    · simp [h1]
  have hIH := hb (spliceAt d base g) (fun j => g (j + ov))
  have hadd : GExpr.eval env [] (GExpr.add off o) = d + ov := rfl
  rw [hadd, key] at hIH
  show Circ.applyNat env (Circ.pushEmbed (.add off o) b) (spliceAt d base g) = _
  rw [hIH]
  funext i
  show spliceAt (d + ov) (spliceAt d base g) (Circ.applyNat env b (fun j => g (j + ov))) i
        = spliceAt d base
            (fun i => if ov ≤ i then Circ.applyNat env b (fun j => g (j + ov)) (i - ov) else g i) i
  simp only [spliceAt]
  by_cases h1 : d + ov ≤ i
  · have h2 : d ≤ i := by omega
    have h3 : ov ≤ i - d := by omega
    have h4 : i - d - ov = i - (d + ov) := by omega
    simp [h1, h2, h3, h4]
  · by_cases h2 : d ≤ i
    · have h3 : ¬ (ov ≤ i - d) := by omega
      simp [h1, h2, h3]
    · simp [h1, h2]

/-- `[N-Ite]`  Assume BOTH branches normalise correctly. -/
theorem N_Ite {env off} {p : GPred} {a b : Circ}
    (ha : PushNatOK env off a) (hb : PushNatOK env off b) :
    PushNatOK env off (.ite p a b) := by
  intro base g
  show (if p.eval env then Circ.applyNat env (Circ.pushEmbed off a) (spliceAt _ base g)
        else Circ.applyNat env (Circ.pushEmbed off b) (spliceAt _ base g)) = _
  show _ = spliceAt _ base (if p.eval env then Circ.applyNat env a g else Circ.applyNat env b g)
  by_cases hp : p.eval env = true
  · rw [if_pos hp, if_pos hp]; exact ha base g
  · simp only [Bool.not_eq_true] at hp
    rw [hp]; simp only [Bool.false_eq_true, if_false]; exact hb base g

/-- `[N-ForRange]`  The same TWO local obligations as `R_ForRange`: no capture, and the body
correct at every iteration. -/
theorem N_ForRange {env off} {v : String} {lo hi : GExpr} {b : Circ}
    (hoff : ∀ k : Nat, off.eval ((v, lo.eval env + k) :: env) = off.eval env)
    (hb : ∀ k : Nat, PushNatOK ((v, lo.eval env + k) :: env) off b) :
    PushNatOK env off (.forRange v lo hi b) := by
  intro base g
  show (List.range _).foldl (fun acc k =>
          Circ.applyNat ((v, lo.eval env + k) :: env) (Circ.pushEmbed off b) acc) _ = _
  show _ = spliceAt _ base
            ((List.range _).foldl (fun acc k => Circ.applyNat ((v, lo.eval env + k) :: env) b acc) g)
  refine foldl_splice_bridge (off.eval env) base _ _ (fun k g' => ?_) _ g
  have := hb k base g'
  rw [hoff k] at this
  exact this

/-- `[N-ForRangeH]`  Identical obligations — `Circ.applyNat` folds LEFT for `forRangeH` too (only
the `Gate` ASSOCIATION differs, and that is §3's problem, not this one). -/
theorem N_ForRangeH {env off} {v : String} {lo hi : GExpr} {b : Circ}
    (hoff : ∀ k : Nat, off.eval ((v, lo.eval env + k) :: env) = off.eval env)
    (hb : ∀ k : Nat, PushNatOK ((v, lo.eval env + k) :: env) off b) :
    PushNatOK env off (.forRangeH v lo hi b) := by
  intro base g
  show (List.range _).foldl (fun acc k =>
          Circ.applyNat ((v, lo.eval env + k) :: env) (Circ.pushEmbed off b) acc) _ = _
  show _ = spliceAt _ base
            ((List.range _).foldl (fun acc k => Circ.applyNat ((v, lo.eval env + k) :: env) b acc) g)
  refine foldl_splice_bridge (off.eval env) base _ _ (fun k g' => ?_) _ g
  have := hb k base g'
  rw [hoff k] at this
  exact this

/-- `[N-ForRangeDown]`  Same obligations; the descending range. -/
theorem N_ForRangeDown {env off} {v : String} {hi : GExpr} {b : Circ}
    (hoff : ∀ k : Nat, off.eval ((v, k) :: env) = off.eval env)
    (hb : ∀ k : Nat, PushNatOK ((v, k) :: env) off b) :
    PushNatOK env off (.forRangeDown v hi b) := by
  intro base g
  show ((List.range _).reverse).foldl (fun acc k =>
          Circ.applyNat ((v, k) :: env) (Circ.pushEmbed off b) acc) _ = _
  show _ = spliceAt _ base
            (((List.range _).reverse).foldl (fun acc k => Circ.applyNat ((v, k) :: env) b acc) g)
  refine foldl_splice_bridge (off.eval env) base _ _ (fun k g' => ?_) _ g
  have := hb k base g'
  rw [hoff k] at this
  exact this

/-! ### ★ ASSEMBLY (`applyNat` level).  One rule application per constructor. -/

/-- **★ EMBED NORMALISATION IS CORRECT** at the basis-state semantics.  Same decidable capture
    guard as §5, no other hypothesis. -/
theorem pushEmbed_applyNat : ∀ (c : Circ) (off : GExpr), Circ.pushSafe off c = true →
    ∀ (env : VarEnv), PushNatOK env off c := by
  intro c
  induction c with
  | skip => exact fun off _ env => N_Skip env off
  | X q => exact fun off _ env => N_X env off q
  | CX a b => exact fun off _ env => N_CX env off a b
  | CCX a b c => exact fun off _ env => N_CCX env off a b c
  | H q => exact fun off _ env => N_H env off q
  | Rz q k => exact fun off _ env => N_Rz env off q k
  | measure q c => exact fun off _ env => N_Measure env off q c
  | cif c b _ => exact fun off _ env => N_Cif env off c b
  | prim n args => exact fun off _ env => N_Prim env off n args
  | call n args => exact fun off _ env => N_Call env off n args
  | ctrl c b ih => exact fun off h env => N_Ctrl (ih off h env)
  | embed o b ih => exact fun off h env => N_Embed (ih (.add off o) h env)
  | ite p a b iha ihb =>
      intro off h env
      have h' := (Bool.and_eq_true _ _).mp h
      exact N_Ite (iha off h'.1 env) (ihb off h'.2 env)
  | seq a b iha ihb =>
      intro off h env
      have h' := (Bool.and_eq_true _ _).mp h
      exact N_Seq (iha off h'.1 env) (ihb off h'.2 env)
  | forRange v lo hi b ih =>
      intro off h env
      have h' := (Bool.and_eq_true _ _).mp h
      exact N_ForRange (fun _ => eval_cons_of_avoidsVar h'.1) (fun k => ih off h'.2 _)
  | forRangeH v lo hi b ih =>
      intro off h env
      have h' := (Bool.and_eq_true _ _).mp h
      exact N_ForRangeH (fun _ => eval_cons_of_avoidsVar h'.1) (fun k => ih off h'.2 _)
  | forRangeDown v hi b ih =>
      intro off h env
      have h' := (Bool.and_eq_true _ _).mp h
      exact N_ForRangeDown (fun _ => eval_cons_of_avoidsVar h'.1) (fun k => ih off h'.2 _)

/-- **The form a consumer uses**: for ANY single input state, the normalised program acts on the
    wires at and above `off` exactly as `c` acts on the wires from `0`, and leaves everything
    below `off` untouched. -/
theorem pushEmbed_applyNat_state (c : Circ) (off : GExpr) (hs : Circ.pushSafe off c = true)
    (env : VarEnv) (f : Nat → Bool) :
    Circ.applyNat env (Circ.pushEmbed off c) f
      = spliceAt (off.eval env) f (Circ.applyNat env c (fun j => f (j + off.eval env))) := by
  have h := pushEmbed_applyNat c off hs env f (fun j => f (j + off.eval env))
  rwa [spliceAt_self] at h

/-- `avoidsVar` is exactly "not free in", stated against the LANGUAGE'S OWN `GExpr.freeVars`, so
    the new Boolean is not a second, unrelated notion of variable occurrence. -/
theorem avoidsVar_iff_not_mem_freeVars (v : String) : ∀ e : GExpr,
    GExpr.avoidsVar v e = true ↔ v ∉ GExpr.freeVars [] e := by
  intro e
  induction e with
  | var s =>
      show (s != v) = true ↔ v ∉ [s]
      simp only [bne_iff_ne, ne_eq, List.mem_singleton]
      exact ⟨fun h hc => h hc.symm, fun h hc => h hc.symm⟩
  | lit n => simp [FormalRV.Symbolic.NExpr.avoidsVar, FormalRV.Symbolic.NExpr.freeVars]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb
  | pow a b iha ihb | mod a b iha ihb =>
      simp [FormalRV.Symbolic.NExpr.avoidsVar, FormalRV.Symbolic.NExpr.freeVars, iha, ihb, not_or]
  | idx nm i ih => simp [FormalRV.Symbolic.NExpr.avoidsVar, FormalRV.Symbolic.NExpr.freeVars, ih]
  | tableMax nm b ih => simp [FormalRV.Symbolic.NExpr.avoidsVar, FormalRV.Symbolic.NExpr.freeVars, ih]
  | ifLt x y a b ihx ihy iha ihb =>
      simp [FormalRV.Symbolic.NExpr.avoidsVar, FormalRV.Symbolic.NExpr.freeVars, ihx, ihy, iha, ihb, not_or, and_assoc]
  | recBand lo hi st ihlo ihhi ihst =>
      simp [FormalRV.Symbolic.NExpr.avoidsVar, FormalRV.Symbolic.NExpr.freeVars, ihlo, ihhi, ihst, not_or, and_assoc]

/-! ## §7. NUMERICAL VALIDATION — exercised on the REAL objects before anything was proved.

A `#guard` that fails is a build error, so every line below is a real check. -/

section Validation

open FormalRV.Shor.Program FormalRV.Shor.Program.Gadgets
open GExpr

/-- The real object the task names: the modular multiplier, gadget-expanded.  It is exactly
    `encodeAdapter ; embed bits (modMulInPlace) ; encodeAdapter`, so it genuinely contains an
    `embed` under two loop binders. -/
def modMulExpanded : Circ :=
  Circ.expand shorGadgets 16 (Circ.call "modMulMCP" [lit 2, lit 3, lit 2, lit 2] MapExpr.idM)

-- it is fully inlined, and it DOES contain an embed (otherwise the guards below are vacuous)
#guard modMulExpanded.hasCall = false
#guard modMulExpanded.embedFree = false
#guard (modMulExpanded.toGate? [] []).isSome = true
-- the pass eliminates the embed, the capture guard passes, and no `prim`/`call` is under an embed
#guard (Circ.pushEmbed (lit 0) modMulExpanded).embedFree = true
#guard (Circ.pushEmbed (var "m") modMulExpanded).embedFree = true
#guard Circ.pushSafe (var "m") modMulExpanded = true
#guard modMulExpanded.embedOpaqueFree = true
-- ★ THE `Gate`-LEVEL STATEMENT, CHECKED NUMERICALLY on the real object at three offsets
#guard ((Circ.pushEmbed (lit 0) modMulExpanded).toGate? [] []
          == (modMulExpanded.toGate? [] []).map (gateShift 0)) = true
#guard ((Circ.pushEmbed (lit 5) modMulExpanded).toGate? [] []
          == (modMulExpanded.toGate? [] []).map (gateShift 5)) = true
#guard ((Circ.pushEmbed (var "m") modMulExpanded).toGate? [("m", 9)] []
          == (modMulExpanded.toGate? [("m", 9)] []).map (gateShift 9)) = true

/-- A small circuit carrying a `ctrl` over an `embed` — the shape `R_Ctrl` exists for, and the
    shape the frozen Shor program actually has. -/
def ctrlOverEmbed : Circ :=
  Circ.ctrl (var "j") (Circ.embed (var "m") (Circ.X (lit 1) ⨾ Circ.CX (lit 0) (lit 1)))

#guard ctrlOverEmbed.embedFree = false
#guard (Circ.pushEmbed (lit 0) ctrlOverEmbed).embedFree = true
#guard Circ.pushSafe (lit 3) ctrlOverEmbed = true
#guard ((Circ.pushEmbed (lit 3) ctrlOverEmbed).toGate? [("j", 1), ("m", 4)] []
          == (ctrlOverEmbed.toGate? [("j", 1), ("m", 4)] []).map (gateShift 3)) = true

/-! The FROZEN program.  Unexpanded it fails `embedOpaqueFree` (its embed body IS a `call`);
expanded, every guard passes.  That is the "expand first" discipline, checked. -/
#guard shorProgram.embedFree = false
#guard Circ.pushSafe (lit 0) shorProgram = true
#guard shorProgram.embedOpaqueFree = false
#guard shorProgramExpanded.hasCall = false
#guard shorProgramExpanded.embedFree = false
#guard shorProgramExpanded.embedOpaqueFree = true
#guard Circ.pushSafe (lit 0) shorProgramExpanded = true
#guard (Circ.pushEmbed (lit 0) shorProgramExpanded).embedFree = true

/-- A circuit exercising EVERY constructor, for the `applyNat` statement (which the big object
    cannot check cheaply: `applyNat` rebuilds the body closure once per queried wire under each
    `embed`, so a nested-embed object is quadratic to sample). -/
def allCtors : Circ :=
  Circ.X (lit 0)
    ⨾ Circ.CX (lit 0) (lit 1)
    ⨾ Circ.CCX (lit 0) (lit 1) (lit 2)
    ⨾ Circ.embed (lit 2) (Circ.X (lit 0) ⨾ Circ.embed (var "d") (Circ.CX (lit 0) (lit 1)))
    ⨾ Circ.ctrl (lit 0) (Circ.embed (lit 1) (Circ.X (lit 3)))
    ⨾ Circ.forRange "k" (lit 0) (lit 3) (Circ.embed (var "k") (Circ.X (lit 4)))
    ⨾ Circ.forRangeH "k" (lit 0) (lit 2) (Circ.X (add (lit 6) (var "k")))
    ⨾ Circ.forRangeDown "k" (lit 3) (Circ.embed (lit 1) (Circ.X (add (lit 7) (var "k"))))
    ⨾ Circ.ite (GPred.isZero (var "z")) (Circ.X (lit 9)) (Circ.X (lit 10))
    ⨾ Circ.Rz (lit 1) (lit 2) ⨾ Circ.H (lit 2) ⨾ Circ.skip
    ⨾ Circ.prim "QFTinv" [lit 4] ⨾ Circ.measure (lit 1) (lit 1)

-- `bitsOf` is REUSED from `Descent/PPMCompile.lean:514`; only the snapshot window is new.
private def snap (f : Nat → Bool) : List Bool := (List.range 24).map f
private def envA : VarEnv := [("d", 1), ("z", 0)]
private def envB : VarEnv := [("d", 2), ("z", 5)]

#guard allCtors.embedFree = false
#guard (Circ.pushEmbed (lit 0) allCtors).embedFree = true
#guard Circ.pushSafe (lit 6) allCtors = true

/-- ★ THE `applyNat` STATEMENT, checked numerically: offsets 0/3/6, two environments, several
    input states.  `spliceAt d f (shifted f)` is the input, `spliceAt d f (result)` the output. -/
def natCheck (env : VarEnv) (d s : Nat) : Bool :=
  snap (Circ.applyNat env (Circ.pushEmbed (lit d) allCtors) (bitsOf s))
    == snap (spliceAt d (bitsOf s) (Circ.applyNat env allCtors (fun j => bitsOf s (j + d))))

#guard natCheck envA 0 0 = true
#guard natCheck envA 0 1 = true
#guard natCheck envA 3 0 = true
#guard natCheck envA 3 1 = true
#guard natCheck envA 3 733 = true
#guard natCheck envA 6 733 = true
#guard natCheck envB 0 733 = true
#guard natCheck envB 3 733 = true
#guard natCheck envB 6 1048575 = true

end Validation

/-! ## §8. THE OBSTRUCTIONS — named, and PROVED, not hedged in prose. -/

section Obstructions

open FormalRV.Shor.Program FormalRV.Shor.Program.Gadgets
open GExpr

/-- **Obstruction 1 — `call` is left untouched.**  Gadget arguments are not uniformly wire
    indices (`call "MAJ" [q+2k, …]` are wires; `call "modMulConst" [bits, N, a]` are a width, a
    modulus and a residue), and the syntax does not distinguish them, so there is no correct way
    to shift them.  The pass therefore declines. -/
theorem pushEmbed_call (off : GExpr) (n : String) (args : List GExpr) :
    Circ.pushEmbed off (.call n args MapExpr.idM) = .call n args MapExpr.idM := rfl

/-- **Obstruction 1, the CONSEQUENCE, on the real object.**  `embedFree` is not stable under
    later expansion: normalising the UNEXPANDED `modMulMCP` call reports `embedFree = true`, and
    then inlining puts the embeds straight back.  So `pushEmbed` must be run AFTER `Circ.expand`
    — this is the falsification test for that discipline, not an assertion about it. -/
theorem pushEmbed_call_not_stable :
    ((Circ.pushEmbed (lit 5) (Circ.call "modMulMCP" [lit 2, lit 3, lit 2, lit 2] MapExpr.idM)).embedFree
      = true)
    ∧ ((Circ.expand shorGadgets 16
          (Circ.pushEmbed (lit 5) (Circ.call "modMulMCP" [lit 2, lit 3, lit 2, lit 2] MapExpr.idM))).embedFree
       = false) := by
  constructor <;> rfl

/-- **Obstruction 2 — `prim` is left untouched.**  A named primitive's arguments are register
    WIDTHS (`prim "QFTinv" [m]`), not wire indices; there is no argument position in which a
    placement could be recorded.  Sound at both semantics proved here (`toGate?` and `applyNat`
    refuse `prim` on either side — `R_Prim`, `N_Prim`), but the pass is therefore NOT faithful to
    the matrix layer `DenoteU` for a `prim` under a nonzero offset.  `Circ.embedOpaqueFree` is
    the guard; §7 shows `shorProgramExpanded` satisfies it and `shorProgram` does not. -/
theorem pushEmbed_prim (off : GExpr) (n : String) (args : List GExpr) :
    Circ.pushEmbed off (.prim n args) = .prim n args := rfl

/-- **Obstruction 3 — the capture guard is NECESSARY, not decorative.**  A loop binder that
    shadows a variable of the accumulated offset makes the conclusion FALSE.  Here the offset
    `0 + m` is pushed into `forRange "m"`, where `m` becomes the loop index: the normalised
    program emits `X(2k)` where the source means `X(7+k)`.  `pushSafe` says `false`, and the
    two `Gate`s really do differ. -/
def captureWitness : Circ :=
  Circ.embed (var "m") (Circ.forRange "m" (lit 0) (lit 3) (Circ.X (var "m")))

theorem captureWitness_refuted :
    Circ.pushSafe (lit 0) captureWitness = false
    ∧ (Circ.pushEmbed (lit 0) captureWitness).toGate? [("m", 7)] []
        ≠ (captureWitness.toGate? [("m", 7)] []).map (gateShift ((lit 0).eval [("m", 7)] [])) := by
  refine ⟨rfl, ?_⟩
  decide

end Obstructions

/-! ## §9. AXIOM-CLEANLINESS GATES.  Build-FAILING (`#verify_clean`), not informational. -/

-- ── the ingredients ──
#verify_clean FormalRV.Shor.Program.GateLang.spliceAt_self
#verify_clean FormalRV.Descent.PushEmbed.eval_cons_of_avoidsVar
#verify_clean FormalRV.Descent.PushEmbed.avoidsVar_iff_not_mem_freeVars
#verify_clean FormalRV.Descent.PushEmbed.ctrlBy_gateShift
#verify_clean FormalRV.Descent.PushEmbed.foldl_shift_bridge
#verify_clean FormalRV.Descent.PushEmbed.foldr_shift_bridge
#verify_clean FormalRV.Descent.PushEmbed.spliceAt_shift
#verify_clean FormalRV.Descent.PushEmbed.setBit_spliceAt
#verify_clean FormalRV.Descent.PushEmbed.foldl_splice_bridge

-- ── §3: the `Gate`-level RULES, each separately checkable ──
#verify_clean FormalRV.Descent.PushEmbed.R_Skip
#verify_clean FormalRV.Descent.PushEmbed.R_X
#verify_clean FormalRV.Descent.PushEmbed.R_CX
#verify_clean FormalRV.Descent.PushEmbed.R_CCX
#verify_clean FormalRV.Descent.PushEmbed.R_H
#verify_clean FormalRV.Descent.PushEmbed.R_Rz
#verify_clean FormalRV.Descent.PushEmbed.R_Measure
#verify_clean FormalRV.Descent.PushEmbed.R_Cif
#verify_clean FormalRV.Descent.PushEmbed.R_Prim
#verify_clean FormalRV.Descent.PushEmbed.R_Call
#verify_clean FormalRV.Descent.PushEmbed.R_Seq
#verify_clean FormalRV.Descent.PushEmbed.R_Embed
#verify_clean FormalRV.Descent.PushEmbed.R_Ctrl
#verify_clean FormalRV.Descent.PushEmbed.R_Ite
#verify_clean FormalRV.Descent.PushEmbed.R_ForRange
#verify_clean FormalRV.Descent.PushEmbed.R_ForRangeH
#verify_clean FormalRV.Descent.PushEmbed.R_ForRangeDown

-- ── §4: the structural post-conditions ──
#verify_clean FormalRV.Descent.PushEmbed.pushEmbed_embedFree
#verify_clean FormalRV.Descent.PushEmbed.pushEmbed_ctrlFree
#verify_clean FormalRV.Descent.PushEmbed.pushEmbed_noCall

-- ── §5: the `Gate`-level assembly and its integration with the PPM compiler ──
#verify_clean FormalRV.Descent.PushEmbed.pushEmbed_toGate?
#verify_clean FormalRV.Descent.PushEmbed.pushEmbed_rots?

-- ── §6: the `applyNat`-level RULES ──
#verify_clean FormalRV.Descent.PushEmbed.N_Skip
#verify_clean FormalRV.Descent.PushEmbed.N_X
#verify_clean FormalRV.Descent.PushEmbed.N_CX
#verify_clean FormalRV.Descent.PushEmbed.N_CCX
#verify_clean FormalRV.Descent.PushEmbed.N_H
#verify_clean FormalRV.Descent.PushEmbed.N_Rz
#verify_clean FormalRV.Descent.PushEmbed.N_Measure
#verify_clean FormalRV.Descent.PushEmbed.N_Cif
#verify_clean FormalRV.Descent.PushEmbed.N_Prim
#verify_clean FormalRV.Descent.PushEmbed.N_Call
#verify_clean FormalRV.Descent.PushEmbed.N_Seq
#verify_clean FormalRV.Descent.PushEmbed.N_Embed
#verify_clean FormalRV.Descent.PushEmbed.N_Ctrl
#verify_clean FormalRV.Descent.PushEmbed.N_Ite
#verify_clean FormalRV.Descent.PushEmbed.N_ForRange
#verify_clean FormalRV.Descent.PushEmbed.N_ForRangeH
#verify_clean FormalRV.Descent.PushEmbed.N_ForRangeDown

-- ── §6: the `applyNat`-level assembly ──
#verify_clean FormalRV.Descent.PushEmbed.pushEmbed_applyNat
#verify_clean FormalRV.Descent.PushEmbed.pushEmbed_applyNat_state

-- ── §8: the obstructions ──
#verify_clean FormalRV.Descent.PushEmbed.pushEmbed_call
#verify_clean FormalRV.Descent.PushEmbed.pushEmbed_call_not_stable
#verify_clean FormalRV.Descent.PushEmbed.pushEmbed_prim
#verify_clean FormalRV.Descent.PushEmbed.captureWitness_refuted

end FormalRV.Descent.PushEmbed