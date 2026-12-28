import FormalRV.QParamSpec.Basis.Rail
import FormalRV.QParamSpec.ExprLemmas
import FormalRV.Arithmetic.Cuccaro.CuccaroAdderCorrectness
import FormalRV.Arithmetic.Adder.Cuccaro
import FormalRV.Arithmetic.Cuccaro.CuccaroAddConst

/-!
# Cuccaro adder facts on the corpus rail

The `DefEnv`-general lemmas that bind the `.prog` Cuccaro adder gadgets to the verified arithmetic
of `FormalRV/Arithmetic/Cuccaro/`, shared by the `Shor.prog` binding (Textbook), `cuccaro.prog`
(`CorpusArithCuccaro`), `CorpusArithGidney` and Grover. The corpus's chain recursions are the
Cuccaro chains as loop trees (`cuccaro_maj_chain_eq_headGate`,
`cuccaro_uma_chain_reverse_eq_downGate`); an adder's three bands and its `assumes` assignment are
Cuccaro's input encoding (`wires_carry`, `wires_odd`, `wires_even`, `adder_basisOf`); the `maj3` and
`carryAt` defines are `maj3N` and `carryAtN`, with `maj3N_eq_majority`; the constant-preparation
cell's fold is `cuccaro_prepareConstRead` (`pcCell`, `pcFold_eq_gateCom`, `wires_pc`); and
`wires_range2` reads a contiguous band, and `val_var` a bound variable. The declarations keep the namespace
`FormalRV.QParamSpec.CorpusShor` of the Textbook binding they come from.
-/

namespace FormalRV.QParamSpec.CorpusShor

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.Arithmetic

/-! ## The Cuccaro chains as loop trees

The corpus's `majChain` recursion is `cuccaro_maj_chain`'s and its `umaChainRev` recursion is
`cuccaro_uma_chain_reverse`'s; the `q ↦ q+2` shift of the head peel is `k ↦ k+1` of the trip
index. -/

/-- **The corpus's `majChain` recursion *is* `cuccaro_maj_chain`'s** — the `q ↦ q+2` shift
    of the head peel is `k ↦ k+1` of the trip index. -/
theorem cuccaro_maj_chain_eq_headGate :
    ∀ (n q : Nat),
      cuccaro_maj_chain n q
        = headGate (fun k => cuccaro_MAJ (q + 2*k) (q + 2*k + 1) (q + 2*k + 2)) n := by
  intro n
  induction n with
  | zero => intro q; rfl
  | succ m ih =>
      intro q
      have hfun : (fun k => cuccaro_MAJ (q + 2*(k+1)) (q + 2*(k+1) + 1) (q + 2*(k+1) + 2))
                = (fun k => cuccaro_MAJ ((q+2) + 2*k) ((q+2) + 2*k + 1) ((q+2) + 2*k + 2)) := by
        funext k
        have e : q + 2*(k+1) = (q+2) + 2*k := by omega
        rw [e]
      show Gate.seq (cuccaro_MAJ q (q+1) (q+2)) (cuccaro_maj_chain m (q+2))
          = Gate.seq (cuccaro_MAJ (q + 2*0) (q + 2*0 + 1) (q + 2*0 + 2))
              (headGate (fun k => cuccaro_MAJ (q + 2*(k+1)) (q + 2*(k+1) + 1) (q + 2*(k+1) + 2)) m)
      rw [hfun, ← ih (q+2)]
      norm_num

/-- **The corpus's `umaChainRev` recursion *is* `cuccaro_uma_chain_reverse`'s.** -/
theorem cuccaro_uma_chain_reverse_eq_downGate :
    ∀ (n q : Nat),
      cuccaro_uma_chain_reverse n q
        = downGate (fun k => cuccaro_UMA (q + 2*k) (q + 2*k + 1) (q + 2*k + 2)) Gate.I n := by
  intro n
  induction n with
  | zero => intro q; rfl
  | succ m ih =>
      intro q
      have hfun : (fun k => cuccaro_UMA (q + 2*(k+1)) (q + 2*(k+1) + 1) (q + 2*(k+1) + 2))
                = (fun k => cuccaro_UMA ((q+2) + 2*k) ((q+2) + 2*k + 1) ((q+2) + 2*k + 2)) := by
        funext k
        have e : q + 2*(k+1) = (q+2) + 2*k := by omega
        rw [e]
      rw [downGate_succ_outer, hfun, ← ih (q+2)]
      show Gate.seq (cuccaro_uma_chain_reverse m (q+2)) (cuccaro_UMA q (q+1) (q+2))
          = Gate.seq (cuccaro_uma_chain_reverse m (q+2))
              (cuccaro_UMA (q + 2*0) (q + 2*0 + 1) (q + 2*0 + 2))
      norm_num

/-! ## Literal call arguments

A pin stated at literal arguments and an arbitrary environment is defeq to every spelling of the
same call, because `elabAt` literalises the arguments of a call. -/

abbrev litTriple (a : Nat) : List GExpr := [GExpr.lit a, GExpr.lit (a+1), GExpr.lit (a+2)]

/-! ## The three bands of an adder and its `assumes` assignment

The carry wire, the odd band `|v⟩_q[base+1, base+2n : 2)` and the even band
`|u⟩_q[base+2, base+2n+1 : 2)` as wire lists, and the assignment they make, which is Cuccaro's input
encoding `cuccaro_input_F`. -/

/-- the carry wire.  Since §9e's `wires_one_q` this is a corollary, not a second derivation. -/
theorem wires_carry (de : DefEnv) (F : Nat) (c : Ctx) (B : Nat)
    (hb : SExpr.evalF de F c (SExpr.var "base") = (B : ℂ)) :
    Band.wires de F c (Band.one Space.q (SExpr.var "base")) = [B] :=
  wires_one_q de F c _ B hb

theorem wires_odd (de : DefEnv) (F : Nat) (c : Ctx) (B N : Nat)
    (hb : SExpr.evalF de F c (SExpr.var "base") = (B : ℂ))
    (hn : SExpr.evalF de F c (SExpr.var "n") = (N : ℂ)) :
    Band.wires de F c
        (Band.strided Space.q (SExpr.add (SExpr.var "base") (SExpr.lit 1))
          (SExpr.add (SExpr.var "base") (SExpr.mul (SExpr.lit 2) (SExpr.var "n")))
          (SExpr.lit 2))
      = strideWires (B+1) 2 N := by
  rw [wires_strided_q de F c _ _ _ (B+1) (B+2*N) 2
        (evalF_add_nat _ _ _ _ _ B 1 hb (evalF_lit_any _ _ _ _))
        (evalF_add_nat _ _ _ _ _ B (2*N) hb
          (evalF_mul_nat _ _ _ _ _ 2 N (evalF_lit_any _ _ _ _) hn))
        (evalF_lit_any _ _ _ _) (by omega)]
  congr 1
  omega

theorem wires_even (de : DefEnv) (F : Nat) (c : Ctx) (B N : Nat)
    (hb : SExpr.evalF de F c (SExpr.var "base") = (B : ℂ))
    (hn : SExpr.evalF de F c (SExpr.var "n") = (N : ℂ)) :
    Band.wires de F c
        (Band.strided Space.q (SExpr.add (SExpr.var "base") (SExpr.lit 2))
          (SExpr.add (SExpr.add (SExpr.var "base") (SExpr.mul (SExpr.lit 2) (SExpr.var "n")))
            (SExpr.lit 1))
          (SExpr.lit 2))
      = strideWires (B+2) 2 N := by
  rw [wires_strided_q de F c _ _ _ (B+2) (B+2*N+1) 2
        (evalF_add_nat _ _ _ _ _ B 2 hb (evalF_lit_any _ _ _ _))
        (evalF_add_nat _ _ _ _ _ (B+2*N) 1
          (evalF_add_nat _ _ _ _ _ B (2*N) hb
          (evalF_mul_nat _ _ _ _ _ 2 N (evalF_lit_any _ _ _ _) hn)) (evalF_lit_any _ _ _ _))
        (evalF_lit_any _ _ _ _) (by omega)]
  congr 1
  omega

theorem adder_basisOf (de : DefEnv) (F : Nat) (c : Ctx) (B N u v : Nat)
    (hb : SExpr.evalF de F c (SExpr.var "base") = (B : ℂ))
    (hn : SExpr.evalF de F c (SExpr.var "n") = (N : ℂ))
    (hu : SExpr.evalF de F c (SExpr.var "u") = (u : ℂ))
    (hv : SExpr.evalF de F c (SExpr.var "v") = (v : ℂ))
    (hul : u < 2^N) (hvl : v < 2^N) :
    basisOf de F c
        (Writer.tensor
          (Writer.tensor (Writer.ketConst false (Band.one Space.q (SExpr.var "base")))
            (Writer.ketE (SExpr.var "v")
              (Band.strided Space.q (SExpr.add (SExpr.var "base") (SExpr.lit 1))
                (SExpr.add (SExpr.var "base") (SExpr.mul (SExpr.lit 2) (SExpr.var "n")))
                (SExpr.lit 2))))
          (Writer.ketE (SExpr.var "u")
            (Band.strided Space.q (SExpr.add (SExpr.var "base") (SExpr.lit 2))
              (SExpr.add (SExpr.add (SExpr.var "base") (SExpr.mul (SExpr.lit 2) (SExpr.var "n")))
                (SExpr.lit 1))
              (SExpr.lit 2))))
        (fun _ => false)
      = cuccaro_input_F B false u v := by
  funext w
  show writeBits (Band.wires de F c _) (toN (SExpr.evalF de F c (SExpr.var "u")))
        (writeBits (Band.wires de F c _) (toN (SExpr.evalF de F c (SExpr.var "v")))
          ((Band.wires de F c _).foldl (fun g q => setAt g q false) (fun _ => false))) w = _
  rw [wires_carry de F c B hb, wires_odd de F c B N hb hn, wires_even de F c B N hb hn,
      valN_toN hu, valN_toN hv]
  -- the carry wire's write is the only non-band one
  show writeBits (strideWires (B+2) 2 N) u
        (writeBits (strideWires (B+1) 2 N) v (setAt (fun _ => false) B false)) w = _
  have hzero : setAt (fun _ => false) B false = (fun _ => false) := by
    funext x; simp [setAt]
  rw [hzero]
  unfold cuccaro_input_F
  by_cases hlt : w < B
  · rw [ite_eq_left hlt]
    rw [writeBits_stride_off (B+2) 2 u N _ w (fun i _ => by omega),
        writeBits_stride_off (B+1) 2 v N _ w (fun i _ => by omega)]
  · rw [ite_eq_right hlt]
    simp only []
    by_cases hi0 : w - B = 0
    · rw [ite_eq_left hi0]
      rw [writeBits_stride_off (B+2) 2 u N _ w (fun i _ => by omega),
          writeBits_stride_off (B+1) 2 v N _ w (fun i _ => by omega)]
    · rw [ite_eq_right hi0]
      by_cases hpar : (w - B) % 2 = 1
      · -- Odd offset: the `v` band, if in range
        rw [ite_eq_left hpar]
        rw [writeBits_stride_off (B+2) 2 u N _ w (fun i _ => by omega)]
        by_cases hrange : (w - B - 1)/2 < N
        · have hw : w = (B+1) + 2 * ((w - B - 1)/2) := by omega
          rw [hw, writeBits_stride_at (B+1) 2 v (by omega) N _ ((w - B - 1)/2) hrange]
          congr 1
          omega
        · rw [writeBits_stride_off (B+1) 2 v N _ w (fun i hi => by omega),
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hvl (Nat.pow_le_pow_right (by omega)
                (by omega)))]
      · -- Even offset: the `u` band, if in range
        rw [ite_eq_right hpar]
        by_cases hrange : (w - B - 2)/2 < N
        · have hw : w = (B+2) + 2 * ((w - B - 2)/2) := by omega
          rw [hw, writeBits_stride_at (B+2) 2 u (by omega) N _ ((w - B - 2)/2) hrange]
          congr 1
          omega
        · rw [writeBits_stride_off (B+2) 2 u N _ w (fun i hi => by omega),
              writeBits_stride_off (B+1) 2 v N _ w (fun i hi => by omega),
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hul (Nat.pow_le_pow_right (by omega)
                (by omega)))]

/-! ## The `maj3` and `carryAt` defines as natural numbers -/

def maj3N (u v w : Nat) : Nat := Nat.xor w ((Nat.xor u w) * (Nat.xor v w))

/-- the corpus's arithmetic majority is `Boolean.majority` on bits. -/
theorem maj3N_eq_majority (a b cc : Bool) :
    maj3N (if a then 1 else 0) (if b then 1 else 0) (if cc then 1 else 0)
      = if Boolean.majority a b cc then 1 else 0 := by
  unfold maj3N Boolean.majority
  cases a <;> cases b <;> cases cc <;> rfl

def carryAtN : Nat → Nat → Nat → Nat → Nat
  | 0,     _, _, cin => cin
  | k + 1, u, v, cin => maj3N (carryAtN k u v cin) (bitN v k) (bitN u k)

/-- The parsed body of `define carryAt(k, u, v, cin)`, the same in `cuccaro.prog`, `Shor.prog` and
`CainXu2026.prog`: `cin` at `k = 0`, else
`maj3(carryAt(k - 1, u, v, cin), bit(v, k - 1), bit(u, k - 1))`; `carryAtN` is its value. -/
abbrev carryAtBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (.var "k") (.lit 0) (.var "cin")
    (SExpr.app "maj3"
      [SExpr.app "carryAt" [SExpr.sub (.var "k") (.lit 1), .var "u", .var "v", .var "cin"],
       SExpr.app "bit" [.var "v", SExpr.sub (.var "k") (.lit 1)],
       SExpr.app "bit" [.var "u", SExpr.sub (.var "k") (.lit 1)]])

/-! ## The constant-preparation cell

The loop `for b < bits: if bit b of cst: X(base+2b+2)` and its controlled form `CX(fl, base+2b+2)`;
the fold of the cell is `cuccaro_prepareConstRead`, lowered. -/

noncomputable def pcCell (dim off B C : Nat) (k : Nat) : BaseCom dim :=
  if Nat.testBit C k then Com.embedU (BaseUCom.X (off + (B + 2*k + 2))) else Com.cskip

/-- The fold of `pcCell` is `cuccaro_prepareConstRead`, lowered. The semantics of the whole loop is
then `c_eval_gateCom`, with no per-cell basis lemma and no induction on the partial value. In the
proof `cond` is a `match`, not an `if`, so the scrutinee is rewritten with `rw [hb]`; `ite_eq_left`
does not apply. -/
theorem pcFold_eq_gateCom (dim B C : Nat) : ∀ bits : Nat,
    (List.range bits).foldl (fun acc k => Com.useq acc (pcCell dim 0 B C k)) Com.cskip
      = gateCom dim (cuccaro_prepareConstRead bits B C) := by
  intro bits
  induction bits with
  | zero => rfl
  | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      show Com.useq _ (pcCell dim 0 B C m)
        = Com.useq (gateCom dim (cuccaro_prepareConstRead m B C))
            (gateCom dim (cond (C.testBit m) (Gate.X (B + 2 * m + 2)) Gate.I))
      congr 1
      unfold pcCell cond
      by_cases hb : Nat.testBit C m
      · rw [ite_eq_left hb, hb]
        show Com.embedU (BaseUCom.X (0 + (B + 2*m + 2))) = _
        rw [Nat.zero_add]
        rfl
      · rw [ite_eq_right hb]
        simp only [Bool.not_eq_true] at hb
        rw [hb]
        rfl

abbrev pcBodyL (B C : Nat) : Circ :=
  Circ.ite (GPred.testBit (GExpr.lit C) (GExpr.var "b"))
    (Circ.X (GExpr.add (GExpr.add (GExpr.lit B) (GExpr.mul (GExpr.lit 2) (GExpr.var "b")))
              (GExpr.lit 2)))
    Circ.skip

theorem wires_pc (de : DefEnv) (F : Nat) (c : Ctx) (B bits : Nat)
    (hb : SExpr.evalF de F c (SExpr.var "base") = (B : ℂ))
    (hn : SExpr.evalF de F c (SExpr.var "bits") = (bits : ℂ)) :
    Band.wires de F c
        (Band.strided Space.q (SExpr.add (SExpr.var "base") (SExpr.lit 2))
          (SExpr.add (SExpr.add (SExpr.var "base") (SExpr.mul (SExpr.lit 2) (SExpr.var "bits")))
            (SExpr.lit 1)) (SExpr.lit 2))
      = strideWires (B+2) 2 bits := by
  rw [wires_strided_q de F c _ _ _ (B+2) (B+2*bits+1) 2
        (evalF_add_nat _ _ _ _ _ B 2 hb (evalF_lit_any _ _ _ _))
        (evalF_add_nat _ _ _ _ _ (B+2*bits) 1
          (evalF_add_nat _ _ _ _ _ B (2*bits) hb
            (evalF_mul_nat _ _ _ _ _ 2 bits (evalF_lit_any _ _ _ _) hn)) (evalF_lit_any _ _ _ _))
        (evalF_lit_any _ _ _ _) (by omega)]
  congr 1
  omega

abbrev pmBodyL (B C FL : Nat) : Circ :=
  Circ.ite (GPred.testBit (GExpr.lit C) (GExpr.var "b"))
    (Circ.CX (GExpr.lit FL)
      (GExpr.add (GExpr.add (GExpr.lit B) (GExpr.mul (GExpr.lit 2) (GExpr.var "b")))
        (GExpr.lit 2)))
    Circ.skip

/-! ## A contiguous band at two endpoint expressions -/

/-- a contiguous band, at any two endpoint expressions. -/
theorem wires_range2 (de : DefEnv) (F : Nat) (c : Ctx) (lo hi : SExpr) (o n : Nat)
    (hlo : SExpr.evalF de F c lo = (o : ℂ))
    (hhi : SExpr.evalF de F c hi = ((o + n : Nat) : ℂ)) :
    Band.wires de F c (Band.range Space.q lo hi) = strideWires o 1 n := by
  rw [wires_range_q de F c lo hi o (o+n) hlo hhi]
  congr 1
  omega

/-- A variable bound to the natural number `j` evaluates to `j`. -/
theorem val_var (de : DefEnv) (fuel : Nat) (c : Ctx) (s : String) (j : Nat)
    (h : c.lookupVar s = (j:ℂ)) : toN (SExpr.evalF de fuel c (SExpr.var s)) = j := by
  simp only [SExpr.evalF, h]; exact toN_natCast _

end FormalRV.QParamSpec.CorpusShor
