/-
  **THE `shor` ROW, CLOSED — GOAL 2 WIRED TO THE REAL LOOP (route A, via `ControlLift`).**

  `ProgramRow.lean` §12h left the row on exactly ONE hypothesis, `ShorWorkClean` (GOAL 2).  This
  file discharges it and ships `shor_correct`.

  ## THE ONE PIECE THAT WAS MISSING, AND WHY IT WAS NOT OBVIOUS
  `ControlLift.outerRelabel_control?` consumes `Relabels C g` (a VECTOR-level predicate) and
  `Com.LeafWT C` — **not** `OuterRelabel`, which §6 of that file proves is too weak (a control
  turns a global phase into a relative one).  `SlEmbedClosure` ships the `.embed`-closed transport
  at `OuterRelabel` strength and at `c_equiv` strength, and NEITHER feeds `Relabels`: `c_equiv` is
  a CHANNEL equivalence, so it says nothing about the term `Com.control?` is handed.

  ★ §1 closes that gap: on the `slEmbed` fragment the lowering is not merely `c_equiv` to a single
  `Com.embedU` — it **IS** `gateCom dim (gateShift off g)`, syntactically.  `Circ.toBaseCom`'s four
  leaf arms and `CorpusRail.gateCom`'s four are the same arms (`Gate.toUCom_CCX` is `rfl`), and the
  three loop arms fold the same way.  With that, `relabels_gateCom` / `leafWT_gateCom` fill
  `outerRelabel_control?`'s two remaining slots FOR FREE, exactly as the task predicted.

  ⚠ `outerRelabel_control?_gate` is NOT used and could not be: it routes through `Gate.ctrlBy`,
  whose `.CCX` arm is `none`, and `modmult_MCP_gate` is 722 gates full of Toffolis.

  ## §2 IS THE OTHER HALF NOBODY HAD WRITTEN
  `Circ.toBaseCom`'s general `.ctrl` arm returns `none` when `Com.control?` refuses, so without a
  proof that the compile SUCCEEDS every `∀ C, lowering = some C → …` in this lane is satisfiable
  only vacuously.  `control?_gateCom_gateShift` proves it: every wire of `gateShift m G` is `≥ m`
  and the trip control is `j < m`.  ⚠ the bound is load-bearing —
  `control?_gateCom_gateShift_needs_the_bound` exhibits the refusal one wire over.

  ## THE CHAIN
      §1 gateCom lowering  ─┐
      §2 control? succeeds ─┼→ §5 per-trip `OuterRelabel`  →  §6 `outerRelabel_modexpLoop`
      ControlLift §4       ─┘        (= (R2_Residual))
      §6 + Modexp.shor_hR2 + §7 tail `KZ`  →  §8 `ShorWorkClean`  →  §9 `shor_correct`

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Corpus.Shor.ProgramRow
import FormalRV.QParamSpec.Corpus.Shor.ModexpInduction
import FormalRV.QParamSpec.Corpus.Shor.SlEmbedClosure
import FormalRV.QParamSpec.Corpus.Shor.ControlLift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.QParamSpec.CorpusShorRow.WireA

/-! ## §0 THE BLOCK THIS FILE CLOSES, BOUND HERE

⚠ `scripts/survey_basis_rows.py` only scans lean files that THEMSELVES bind a `Corpus/` `.prog`
(`_CORPUS_LEAN_BYDIR` / `_lean_binding_a_corpus_prog`). This file inherits `shShorReq` through an
import, so without the line below its `shor_correct` is invisible to the ledger — the row would be
proved and uncounted, which is the mirror image of the false greens this corpus keeps producing.
★ The `rfl` pin is the point: it proves the locally bound `Req` IS the one `Corpus/Shor/Proof.lean`
binds, so the binding is documentation, not a second source of truth. -/

qparmspec_def shShorReqRow from "FormalRV/QParamSpec/Corpus/Shor/50_Shor.prog" for "shor"

theorem shShorReqRow_is_the_corpus_req :
    shShorReqRow = FormalRV.QParamSpec.CorpusShor.shShorReq := rfl


open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (embed_toBaseCom)
open FormalRV.QParamSpec.CorpusShorRow.SlEmbed
open FormalRV.QParamSpec.CorpusRail (gateCom)
open FormalRV.QParam (elabAt)
open FormalRV.BQAlgo

/-! # §1  THE FRAGMENT LOWERS TO A `gateCom`, NOT MERELY `c_equiv` TO ONE -/

theorem foldl_gateCom_shift (dim off : Nat) (gt : Nat → Gate) :
    ∀ (l : List Nat) (sG : Gate),
      l.foldl (fun a k => Com.useq a (gateCom dim (gateShift off (gt k))))
          (gateCom dim (gateShift off sG))
        = gateCom dim (gateShift off (l.foldl (fun a k => Gate.seq a (gt k)) sG)) := by
  intro l
  induction l with
  | nil => intro sG; rfl
  | cons x xs ih => intro sG; exact ih (Gate.seq sG (gt x))

theorem foldr_gateCom_shift (dim off : Nat) (gt : Nat → Gate) :
    ∀ (l : List Nat) (sG : Gate),
      l.foldr (fun k a => Com.useq (gateCom dim (gateShift off (gt k))) a)
          (gateCom dim (gateShift off sG))
        = gateCom dim (gateShift off (l.foldr (fun k a => Gate.seq (gt k) a) sG)) := by
  intro l
  induction l with
  | nil => intro sG; rfl
  | cons x xs ih => intro sG; rw [List.foldr_cons, List.foldr_cons, ih sG]; rfl

/-- ★★★★★★ **THE `.embed`-CLOSED FRAGMENT LOWERS TO THE `gateCom` OF ITS OWN `Gate`.**
    Strictly stronger than `SlEmbed.slEmbed_toBaseCom_c_equiv`, which only gives `c_equiv` to a
    single `Com.embedU`. -/
theorem slEmbed_toBaseCom_gateCom (dim : Nat) (aenv : ArrEnv) :
    ∀ (c : Circ), slEmbed c = true → ∀ (env : VarEnv) (off : Nat) (g : Gate),
      c.toGate? env aenv = some g →
      c.toBaseCom aenv dim env off = some (gateCom dim (gateShift off g)) := by
  intro c
  induction c with
  | skip =>
      intro _ env off g hg
      have hgI : g = Gate.I := (Option.some.inj hg).symm
      subst hgI; rfl
  | X q =>
      intro _ env off g hg
      have hh : g = Gate.X (q.eval env aenv) := (Option.some.inj hg).symm
      subst hh; rfl
  | CX a b =>
      intro _ env off g hg
      have hh : g = Gate.CX (a.eval env aenv) (b.eval env aenv) := (Option.some.inj hg).symm
      subst hh; rfl
  | CCX a b c =>
      intro _ env off g hg
      have hh : g = Gate.CCX (a.eval env aenv) (b.eval env aenv) (c.eval env aenv) :=
        (Option.some.inj hg).symm
      subst hh; rfl
  | seq a b iha ihb =>
      intro hfrag env off g hg
      have hfa : slEmbed a = true := by
        have := hfrag; simp only [slEmbed, Bool.and_eq_true] at this; exact this.1
      have hfb : slEmbed b = true := by
        have := hfrag; simp only [slEmbed, Bool.and_eq_true] at this; exact this.2
      obtain ⟨ga, gb, hga, hgb, hgsplit⟩ := toGate_seq_split env aenv a b g hg
      subst hgsplit
      exact FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq dim aenv env off a b
        _ _ (iha hfa env off ga hga) (ihb hfb env off gb hgb)
  | ite p a b iha ihb =>
      intro hfrag env off g hg
      have hfa : slEmbed a = true := by
        have := hfrag; simp only [slEmbed, Bool.and_eq_true] at this; exact this.1
      have hfb : slEmbed b = true := by
        have := hfrag; simp only [slEmbed, Bool.and_eq_true] at this; exact this.2
      have hlow : (Circ.ite p a b).toBaseCom aenv dim env off
          = (if p.eval env aenv then a.toBaseCom aenv dim env off
             else b.toBaseCom aenv dim env off) := rfl
      have hgi : (if p.eval env aenv then a.toGate? env aenv else b.toGate? env aenv)
          = some g := hg
      rw [hlow]
      by_cases hp : p.eval env aenv
      · rw [if_pos hp]; rw [if_pos hp] at hgi; exact iha hfa env off g hgi
      · rw [if_neg hp]; rw [if_neg hp] at hgi; exact ihb hfb env off g hgi
  | forRange v lo hi b ih =>
      intro hfrag env off g hg
      have hfb : slEmbed b = true := by
        have := hfrag; simp only [slEmbed] at this; exact this
      have hsG : ∀ k, (b.toGate? ((v, lo.eval env aenv + k) :: env) aenv).isSome = true := by
        intro k
        obtain ⟨gk, hgk⟩ := slEmbed_translates aenv b hfb ((v, lo.eval env aenv + k) :: env)
        rw [hgk]; rfl
      have hbodyG := fun k => (Option.some_get (hsG k)).symm
      have hbodyC : ∀ k, b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off
          = some (gateCom dim (gateShift off
              ((b.toGate? ((v, lo.eval env aenv + k) :: env) aenv).get (hsG k)))) :=
        fun k => ih hfb ((v, lo.eval env aenv + k) :: env) off _ (hbodyG k)
      rw [FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRange_foldl dim aenv env off
        v lo hi b _ hbodyC]
      have hgg := Option.some.inj (hg.symm.trans (toGate_forRange_foldl env aenv v lo hi b _ hbodyG))
      subst hgg
      exact congrArg some
        (foldl_gateCom_shift dim off _ (List.range (hi.eval env aenv - lo.eval env aenv)) Gate.I)
  | forRangeH v lo hi b ih =>
      intro hfrag env off g hg
      have hfb : slEmbed b = true := by
        have := hfrag; simp only [slEmbed] at this; exact this
      have hsG : ∀ k, (b.toGate? ((v, lo.eval env aenv + k) :: env) aenv).isSome = true := by
        intro k
        obtain ⟨gk, hgk⟩ := slEmbed_translates aenv b hfb ((v, lo.eval env aenv + k) :: env)
        rw [hgk]; rfl
      have hbodyG := fun k => (Option.some_get (hsG k)).symm
      have hbodyC : ∀ k, b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off
          = some (gateCom dim (gateShift off
              ((b.toGate? ((v, lo.eval env aenv + k) :: env) aenv).get (hsG k)))) :=
        fun k => ih hfb ((v, lo.eval env aenv + k) :: env) off _ (hbodyG k)
      rw [FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRangeH_foldr dim aenv env off
        v lo hi b _ hbodyC]
      have hgg := Option.some.inj (hg.symm.trans
        (toGate_forRangeH_foldr env aenv v lo hi b _ hbodyG))
      subst hgg
      exact congrArg some
        (foldr_gateCom_shift dim off _ (List.range (hi.eval env aenv - lo.eval env aenv)) Gate.I)
  | forRangeDown v hi b ih =>
      intro hfrag env off g hg
      have hfb : slEmbed b = true := by
        have := hfrag; simp only [slEmbed] at this; exact this
      have hsG : ∀ k, (b.toGate? ((v, k) :: env) aenv).isSome = true := by
        intro k
        obtain ⟨gk, hgk⟩ := slEmbed_translates aenv b hfb ((v, k) :: env)
        rw [hgk]; rfl
      have hbodyG := fun k => (Option.some_get (hsG k)).symm
      have hbodyC : ∀ k, b.toBaseCom aenv dim ((v, k) :: env) off
          = some (gateCom dim (gateShift off
              ((b.toGate? ((v, k) :: env) aenv).get (hsG k)))) :=
        fun k => ih hfb ((v, k) :: env) off _ (hbodyG k)
      rw [FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRangeDown_foldl dim aenv env
        off v hi b _ hbodyC]
      have hgg := Option.some.inj (hg.symm.trans
        (toGate_forRangeDown_foldl env aenv v hi b _ hbodyG))
      subst hgg
      exact congrArg some
        (foldl_gateCom_shift dim off _ ((List.range (hi.eval env aenv)).reverse) Gate.I)
  | embed o b ih =>
      intro hfrag env off g hg
      have hfb : slEmbed b = true := by
        have := hfrag; simp only [slEmbed] at this; exact this
      obtain ⟨gb, hgb, hgeq⟩ := toGate_embed_split env aenv o b g hg
      subst hgeq
      rw [embed_toBaseCom, gateShift_add]
      exact ih hfb env (off + o.eval env aenv) gb hgb
  | H _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])
  | Rz _ _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])
  | measure _ _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])
  | cif _ _ _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])
  | prim _ _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])
  | call _ _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])
  | ctrl _ _ _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])

/-! # §2  `Com.control?` SUCCEEDS ON A `gateCom` WHOSE WIRES ALL SIT ABOVE THE CONTROL

⚠ This is what makes the loop's lowering a THEOREM rather than a hypothesis: `Circ.toBaseCom`'s
general `.ctrl` arm returns `none` whenever `Com.control?` refuses, so without this the row's
`hC2` could be satisfiable only vacuously. -/

/-- the compiled control of a `Gate` tree, arm for arm — `Com.control?`'s own output, named. -/
noncomputable def ctrlGateCom (dim c : Nat) : Gate → BaseCom dim
  | .I         => Com.cskip
  | .X q       => Com.embedU (BaseUCom.control c (BaseUCom.X q))
  | .CX a b    => Com.embedU (BaseUCom.control c (BaseUCom.CNOT a b))
  | .CCX a b t => Com.embedU (BaseUCom.control c (BaseUCom.CCX a b t))
  | .seq g h   => Com.useq (ctrlGateCom dim c g) (ctrlGateCom dim c h)

/-- ★★★★★ **THE COMPILE SUCCEEDS.**  Every wire of `gateShift m G` is `≥ m`, and the control
    is `< m`, so no `embedU` leaf's guard `c ∉ u.support` can fire. -/
theorem control?_gateCom_gateShift (dim m c : Nat) (hc : c < m) :
    ∀ (G : Gate),
      Com.control? c (gateCom dim (gateShift m G))
        = some (ctrlGateCom dim c (gateShift m G)) := by
  intro G
  induction G with
  | I => rfl
  | X q =>
      refine Com.control?_embedU_of_not_mem c (BaseUCom.X (m + q)) ?_
      simp only [BaseUCom.X, UCom.support_app1, List.mem_singleton]
      omega
  | CX a b =>
      refine Com.control?_embedU_of_not_mem c (BaseUCom.CNOT (m + a) (m + b)) ?_
      simp only [BaseUCom.CNOT, UCom.support_app2, List.mem_cons, List.not_mem_nil, or_false]
      omega
  | CCX a b t =>
      refine Com.control?_embedU_of_not_mem c (BaseUCom.CCX (m + a) (m + b) (m + t)) ?_
      intro hmem
      rcases FormalRV.Framework.mem_support_CCX (m + a) (m + b) (m + t) c hmem with h | h | h <;>
        omega
  | seq g h ihg ihh => exact Com.control?_useq c ihg ihh

/-! # §3  THE LOOP'S BODY, PINNED -/

open FormalRV.QParamSpec.CorpusShor
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning (specTriple)
open FormalRV.QParamSpec.GroverAncilla (KZ PZ kz_seq lower_seq_inv)
open FormalRV.QParam.Ex1 (hBandCom bandAssign)
open FormalRV.QParamSpec.CorpusShorRow
  (shModLoop shorEnv shProgC shProgTerm shProgC_eq ShorWorkClean shor_row_one_goal
   kz_qftInv_call kz_measurePhase_call sh_rowC_at_the_smallest_legal_setting
   sh_loop_lowers_at_the_smallest_legal_setting)
open FormalRV.QParamSpec.CorpusShorRow.Modexp
open FormalRV.QParamSpec.CorpusShorRow.ControlLift
open FormalRV.QParamSpec.CorpusShorRow.WorkBand (OuterRelabel)

/-- the `for 0 ≤ j < m` body of `shModLoop`, named. -/
def shModCell : Circ :=
  Circ.ctrl (GExpr.var "j")
    (Circ.embed (GExpr.var "m")
      (Circ.call "modMulMCP"
        [GExpr.var "bits", GExpr.var "N",
          ((GExpr.var "a").pow ((GExpr.lit 2).pow
            (((GExpr.var "m").sub (GExpr.lit 1)).sub (GExpr.var "j")))).mod (GExpr.var "N"),
          ((GExpr.var "ainv").pow ((GExpr.lit 2).pow
            (((GExpr.var "m").sub (GExpr.lit 1)).sub (GExpr.var "j")))).mod (GExpr.var "N")]
        (MapExpr.gen (GExpr.var "#i"))))

theorem shModLoop_eq :
    shModLoop = Circ.forRange "j" (GExpr.lit 0) (GExpr.var "m") shModCell := rfl

/-- the cell's own environment: the loop binder pushed onto the program's parameters. -/
def envJ (m bits N aa ainv rec k : Nat) : VarEnv :=
  ("j", 0 + k) :: shorEnv m bits N aa ainv rec

theorem envJ_m (m bits N aa ainv rec k : Nat) :
    (GExpr.var "m").eval (envJ m bits N aa ainv rec k) [] = m := rfl

theorem envJ_bits (m bits N aa ainv rec k : Nat) :
    (GExpr.var "bits").eval (envJ m bits N aa ainv rec k) [] = bits := rfl

theorem envJ_j (m bits N aa ainv rec k : Nat) :
    (GExpr.var "j").eval (envJ m bits N aa ainv rec k) [] = k := Nat.zero_add k

theorem envJ_cst (m bits N aa ainv rec k : Nat) :
    (((GExpr.var "a").pow ((GExpr.lit 2).pow
        (((GExpr.var "m").sub (GExpr.lit 1)).sub (GExpr.var "j")))).mod (GExpr.var "N")).eval
        (envJ m bits N aa ainv rec k) []
      = mcpCst m N aa k := by
  show aa ^ 2 ^ (m - 1 - (0 + k)) % N = _
  rw [Nat.zero_add]
  rfl

theorem envJ_cstinv (m bits N aa ainv rec k : Nat) :
    (((GExpr.var "ainv").pow ((GExpr.lit 2).pow
        (((GExpr.var "m").sub (GExpr.lit 1)).sub (GExpr.var "j")))).mod (GExpr.var "N")).eval
        (envJ m bits N aa ainv rec k) []
      = mcpCst m N ainv k := by
  show ainv ^ 2 ^ (m - 1 - (0 + k)) % N = _
  rw [Nat.zero_add]
  rfl

/-! # §4  THE CELL'S ELABORATION AND ITS LOWERING -/

/-- the ground cell, at trip `k`: `ctrl k (embed m (modMulMCP(bits, N, cst_k, cstinv_k) @ id()))`.
    ⚠ the fuel arithmetic is FORCED — `elabAt` spends one unit at the `forRange`, one at the
    `ctrl` and one at the `embed`, so the call sits at `F + 27`, which is the fuel every
    `Gate`-arrow lemma in `Corpus/Shor/Proof.lean` is stated at. -/
theorem elab_shModCell (m bits N aa ainv rec F k : Nat) :
    elabAt shGadgets [] (F + 29) (envJ m bits N aa ainv rec k) shModCell
      = Circ.ctrl (GExpr.lit k) (Circ.embed (GExpr.lit m)
          (elabAt shGadgets [] (F + 27) (envJ m bits N aa ainv rec k)
            (Circ.call "modMulMCP"
              [GExpr.lit bits, GExpr.lit N,
               GExpr.lit (mcpCst m N aa k), GExpr.lit (mcpCst m N ainv k)] MapExpr.idM))) := by
  show elabAt shGadgets [] (F + 28 + 1) (envJ m bits N aa ainv rec k)
      (Circ.ctrl (GExpr.var "j") _) = _
  rw [FormalRV.QParam.elab_ctrl, envJ_j]
  show Circ.ctrl (GExpr.lit k) (elabAt shGadgets [] (F + 27 + 1) (envJ m bits N aa ainv rec k)
      (Circ.embed (GExpr.var "m") _)) = _
  rw [FormalRV.QParam.elab_embed, envJ_m,
      FormalRV.QParamSpec.CorpusShorRow.mcp_call_lits (envJ m bits N aa ainv rec k) F,
      envJ_bits, envJ_cst, envJ_cstinv]
  rfl

/-- ★★★ the `@ shift(m)`-placed `modMulMCP` call lowers to the `gateCom` of the SHIFTED gate.
    This is §1 landed on the corpus's own body. -/
theorem cell_body_lowers (dim m bits N a ainv F : Nat) (env venv : VarEnv) :
    (Circ.embed (GExpr.lit m)
      (elabAt shGadgets [] (F + 27) env
        (Circ.call "modMulMCP" [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
          MapExpr.idM))).toBaseCom [] dim venv 0
      = some (gateCom dim (gateShift m (modmult_MCP_gate bits N a ainv))) := by
  have hg : (Circ.embed (GExpr.lit m)
      (elabAt shGadgets [] (F + 27) env
        (Circ.call "modMulMCP" [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
          MapExpr.idM))).toGate? venv []
      = some (gateShift m (modmult_MCP_gate bits N a ainv)) :=
    toGate?_embed venv [] (GExpr.lit m) _ _ (modMulMCP_toGate bits N a ainv F env venv)
  have h := slEmbed_toBaseCom_gateCom dim [] _
    (slEmbed_embed (GExpr.lit m) _ (slEmbed_accepts_modMulMCP bits N a ainv F env)) venv 0 _ hg
  rwa [gateShift_add, Nat.zero_add] at h

/-! # §5  THE COMPILED TRIP CELL, AND ITS `OuterRelabel` -/

/-- the compiled trip cell — `Com.control?`'s own output on the trip's `gateCom`. -/
noncomputable def shCell (dim m bits N aa ainv : Nat) (k : Nat) : BaseCom dim :=
  ctrlGateCom dim k
    (gateShift m (modmult_MCP_gate bits N (mcpCst m N aa k) (mcpCst m N ainv k)))

/-- ★★★★★ **THE CELL LOWERS** — `Circ.toBaseCom`'s general `.ctrl` arm does NOT refuse here.
    ⚠ the bound `k < m` is load-bearing: at `k ≥ m` the control wire can land inside the body's
    own footprint and `Com.control?` answers `none`. -/
theorem cell_lowers (dim m bits N aa ainv rec F k : Nat) (hk : k < m) (venv : VarEnv) :
    (elabAt shGadgets [] (F + 29) (envJ m bits N aa ainv rec k) shModCell).toBaseCom
        [] dim venv 0
      = some (shCell dim m bits N aa ainv k) := by
  rw [elab_shModCell]
  show (match (Circ.embed (GExpr.lit m)
          (elabAt shGadgets [] (F + 27) (envJ m bits N aa ainv rec k)
            (Circ.call "modMulMCP"
              [GExpr.lit bits, GExpr.lit N,
               GExpr.lit (mcpCst m N aa k), GExpr.lit (mcpCst m N ainv k)]
              MapExpr.idM))).toBaseCom [] dim venv 0 with
        | some bc => Com.control? (0 + (GExpr.lit k).eval venv []) bc
        | none => none) = _
  rw [cell_body_lowers dim m bits N (mcpCst m N aa k) (mcpCst m N ainv k) F
        (envJ m bits N aa ainv rec k) venv]
  show Com.control? (0 + k) _ = _
  rw [Nat.zero_add]
  exact control?_gateCom_gateShift dim m k hk _

/-- the shifted trip gate is well typed at the row's own width.  ⚠ the width used is the CORPUS
    block width `4·bits+3`, not `modmult_total_dim bits = 4·bits+11`: the wider one would need
    `m + 4·bits + 11 ≤ dim`, which the row's `requires` does NOT give at every `m`. -/
theorem mcp_shift_wt (dim m bits N a ainv : Nat) (hb1 : 1 ≤ bits)
    (hdim : m + (4 * bits + 3) ≤ dim) :
    Gate.WellTyped dim (gateShift m (modmult_MCP_gate bits N a ainv)) := by
  rw [gateShift_eq_shift]
  refine FormalRV.QParamSpec.CorpusRail.gate_wellTyped_mono
    (dim := m + (4 * bits + 3)) ?_ hdim
  exact Gate.shift_wellTyped
    (modmult_MCP_gate_wellTyped_at_corpus_width (4 * bits + 3) bits N a ainv hb1 (le_refl _)
      (encode_to_mult_adapter_wellTyped_tight bits (4 * bits + 3) hb1 (le_refl _)))

/-- ★★★★★★ **THE PER-TRIP OBLIGATION `outerRelabel_modexpLoop` ASKS FOR.**
    Fed by `ControlLift.outerRelabel_control?` through `relabels_gateCom` — ⚠ NOT through
    `outerRelabel_control?_gate`, whose `Gate.ctrlBy` route answers `none` on every `.CCX`. -/
theorem cell_outerRelabel (dim m bits N aa ainv k : Nat) (hk : k < m)
    (hb1 : 1 ≤ bits) (hdim : m + (4 * bits + 3) ≤ dim) :
    OuterRelabel dim (shCell dim m bits N aa ainv k)
      (ctrlAct k (Gate.applyNat (mcpTripG m bits N aa ainv k))) := by
  have hwt : Gate.WellTyped dim
      (gateShift m (modmult_MCP_gate bits N (mcpCst m N aa k) (mcpCst m N ainv k))) :=
    mcp_shift_wt dim m bits N (mcpCst m N aa k) (mcpCst m N ainv k) hb1 hdim
  have h := (outerRelabel_control?
      (gateCom dim (gateShift m (modmult_MCP_gate bits N (mcpCst m N aa k) (mcpCst m N ainv k))))
      (shCell dim m bits N aa ainv k)
      (Gate.applyNat
        (gateShift m (modmult_MCP_gate bits N (mcpCst m N aa k) (mcpCst m N ainv k))))
      (show k < dim by omega)
      (control?_gateCom_gateShift dim m k hk _)
      (leafWT_gateCom _ hwt) (relabels_gateCom _ hwt)).1
  rw [mcpTripG_gateShift m bits N aa ainv k] at h
  exact h

/-! # §6  THE LOOP — `(R2_Residual)`, DISCHARGED

⚠ the cell hypothesis is **BOUNDED** (`∀ k < n`), matching `outerRelabel_modexpLoop`.  The two
shipped `toBaseCom_unrollAsc`s both demand `∀ k`, which is FALSE here past `k = m`. -/

theorem toBaseCom_unrollAsc_bounded {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (g : Nat → Circ) (cell : Nat → BaseCom dim) :
    ∀ n, (∀ k, k < n → (g k).toBaseCom aenv dim env off = some (cell k)) →
      (FormalRV.QParam.unrollAsc g n).toBaseCom aenv dim env off = some (loopCom cell n) := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro h
      rw [FormalRV.QParam.unrollAsc_succ]
      exact FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq dim aenv env off _ _
        _ _ (ih (fun k hk => h k (by omega))) (h n (by omega))

/-- ★★★★★ **THE CONTROLLED-MODMULT LOOP LOWERS**, to the left-associated chain of compiled
    trip cells.  (Not a hypothesis: `Com.control?` is shown to succeed at every trip.) -/
theorem shModLoop_lowers (dim m bits N aa ainv rec F : Nat) (venv : VarEnv) :
    (elabAt shGadgets [] (F + 20 + 10) (shorEnv m bits N aa ainv rec) shModLoop).toBaseCom
        [] dim venv 0
      = some (loopCom (shCell dim m bits N aa ainv) m) := by
  show (elabAt shGadgets [] (F + 29 + 1) (shorEnv m bits N aa ainv rec)
      (Circ.forRange "j" (GExpr.lit 0) (GExpr.var "m") shModCell)).toBaseCom [] dim venv 0 = _
  rw [FormalRV.QParam.elab_forRange]
  exact toBaseCom_unrollAsc_bounded [] venv 0 _ _ m
    (fun k hk => cell_lowers dim m bits N aa ainv rec F k hk venv)

/-- ★★★★★★ **(R2_Residual).**  The `shor` program's controlled-modmult loop, at its OWN
    elaboration and lowering, relabels every basis PAIR by `Modexp.modexpLoop`. -/
theorem shModLoop_outerRelabel (dim m bits N aa ainv rec F : Nat) (venv : VarEnv)
    (hb1 : 1 ≤ bits) (hdim : m + (4 * bits + 3) ≤ dim) (C2 : BaseCom dim)
    (hC2 : (elabAt shGadgets [] (F + 20 + 10) (shorEnv m bits N aa ainv rec) shModLoop).toBaseCom
        [] dim venv 0 = some C2) :
    OuterRelabel dim C2 (modexpLoop m bits N aa ainv m) := by
  have hEq : C2 = loopCom (shCell dim m bits N aa ainv) m :=
    Option.some.inj (hC2.symm.trans (shModLoop_lowers dim m bits N aa ainv rec F venv))
  subst hEq
  exact outerRelabel_modexpLoop m bits N aa ainv (shCell dim m bits N aa ainv) m
    (fun j hj => cell_outerRelabel dim m bits N aa ainv j hj hb1 hdim)

/-! # §7  THE TAIL (`qftInv ⨾ measurePhase`) ONLY HAS TO PRESERVE `ZeroAt`

⚠ This is the SAME `KZ` calculus `kz_shProgC` already runs, but at a WORK-BAND wire rather than a
band-3 one — and it applies there for exactly the same two reasons: `qftInv(m,0)` and
`measurePhase(m,0,rec,rec+m)` touch only `[0,m)` and the record slots `[rec+m, rec+2m)`, and a
work-band `q` is in neither. -/

theorem kz_tail (dim q m bits N aa ainv rec G : Nat) (hqm : m ≤ q)
    (hqrec : ∀ w : Nat, w < m → q ≠ rec + m + w) :
    KZ dim q [] (shorEnv m bits N aa ainv rec) 0
      (elabAt shGadgets [] (G + 9 + 1) (shorEnv m bits N aa ainv rec)
        (Circ.call "qftInv" [GExpr.var "m", GExpr.lit 0] (MapExpr.gen (GExpr.var "#i"))
          ⨾ Circ.call "measurePhase"
              [GExpr.var "m", GExpr.lit 0, GExpr.var "rec",
               (GExpr.var "rec").add (GExpr.var "m")] (MapExpr.gen (GExpr.var "#i")))) := by
  rw [FormalRV.QParam.elab_seq]
  refine kz_seq (kz_qftInv_call _ _ (G + 1) _ _ (fun w hw => ?_))
    (kz_measurePhase_call _ _ (G + 2) _ _ _ _ (fun w hw => ?_) (fun w hw => ?_))
  · have hwm : w < m := by simpa [GExpr.eval, shorEnv] using hw
    simpa [GExpr.eval] using (by omega : q ≠ 0 + w)
  · have hwm : w < m := by simpa [GExpr.eval, shorEnv] using hw
    simpa [GExpr.eval] using (by omega : q ≠ 0 + w)
  · have hwm : w < m := by simpa [GExpr.eval, shorEnv] using hw
    have hne := hqrec w hwm
    simpa [GExpr.eval, shorEnv] using hne

/-! # §8  ★★★★★★ **GOAL 2 (`ShorWorkClean`), DISCHARGED** -/

/-- the program's lowering, split into `nparH ⨾ (loop ⨾ tail)` — a `rfl` (`elab_seq` is one). -/
theorem shProgC_elab_split (m bits N aa ainv rec F : Nat) :
    elabAt shGadgets [] (F + 20 + 12) (shorEnv m bits N aa ainv rec) shProgC
      = (elabAt shGadgets [] (F + 20 + 11) (shorEnv m bits N aa ainv rec)
            (Circ.call "nparH" [GExpr.var "m", GExpr.lit 0] (MapExpr.gen (GExpr.var "#i")))
          ⨾ (elabAt shGadgets [] (F + 20 + 10) (shorEnv m bits N aa ainv rec) shModLoop
              ⨾ elabAt shGadgets [] (F + 20 + 9 + 1) (shorEnv m bits N aa ainv rec)
                  (Circ.call "qftInv" [GExpr.var "m", GExpr.lit 0]
                      (MapExpr.gen (GExpr.var "#i"))
                    ⨾ Circ.call "measurePhase"
                        [GExpr.var "m", GExpr.lit 0, GExpr.var "rec",
                         (GExpr.var "rec").add (GExpr.var "m")]
                        (MapExpr.gen (GExpr.var "#i"))))) := rfl

/-- ★★★★★★ **THE OPEN HALF OF THE `shor` ROW, CLOSED.**  Generic in `dim m bits N a ainv rec R F`.
    Every hypothesis is either the block's own `requires` or the row's own reading of `R`. -/
theorem shorWorkClean_proved (dim m bits N aa ainv rec R F : Nat) (C : BaseCom dim)
    (hbits : 1 ≤ bits) (hrec : m + 4 * bits + 3 ≤ rec) (hdim : rec + m + m ≤ dim)
    (hN : 1 < N) (h2N : 2 * N ≤ 2 ^ bits) (hinv : (aa * ainv) % N = 1)
    (hRv : R = revN bits 1)
    (hC : (elabAt shGadgets [] (F + 20 + 12) (shorEnv m bits N aa ainv rec) shProgC).toBaseCom
            [] dim (shorEnv m bits N aa ainv rec) 0 = some C) :
    ShorWorkClean dim m bits R C := by
  rw [shProgC_elab_split] at hC
  obtain ⟨Cn, Crest, hCn, hCrest, rfl⟩ := lower_seq_inv [] hC
  obtain ⟨C2, C3, hC2, hC3, rfl⟩ := lower_seq_inv [] hCrest
  have hCn' : Cn = hBandCom dim 0 m :=
    Option.some.inj (hCn.symm.trans
      (FormalRV.QParamSpec.CorpusShorRow.NparHPin.nparH_call_lowers_at_shor dim (F + 20 + 8) m
        (shorEnv m bits N aa ainv rec) (shorEnv m bits N aa ainv rec) rfl))
  subst hCn'
  intro q hq1 hq2
  refine shorWorkClean_wire_of_modexp dim m bits N aa ainv R q (by omega) (by omega) hq1
    hbits hN h2N hinv hRv C2 C3
    (shModLoop_outerRelabel dim m bits N aa ainv rec F _ hbits (by omega) C2 hC2)
    (kz_tail dim q m bits N aa ainv rec (F + 20) (by omega) (fun w hw => by omega) C3 hC3)

/-! # §9  ★★★★★★ **THE ROW** -/

/-- ★★★★★★ **`shor`, THE PROGRAM ROW OF `50_Shor.prog`.**

    Generic in `de, Fs, c, dim, m, bits, N, a, ainv, rec, R, F` and the command `C`.  The
    hypotheses are, in order: the block's own `requires` (`1 ≤ bits`, the record/dimension
    budget, `1 < N`, `2N ≤ 2^bits`, `(a·ainv) % N = 1`), the row's own `R = rev(bits,1)` (the
    value its `assumes` writes — `Modexp.shor_R_is_revN` proves the corpus's binder produces
    exactly it), the six `SExpr.evalF` readings `shor_row_one_goal` already carried, and the
    lowering.  **No hypothesis carries the band-2 obligation** — `shorWorkClean_proved` is a
    theorem, not an argument. -/
theorem shor_correct (de : DefEnv) (Fs : Nat) (c : Ctx)
    (dim m bits N aa ainv rec R F : Nat) (C : BaseCom dim)
    (hbits : 1 ≤ bits) (hrec : m + 4 * bits + 3 ≤ rec) (hdim : rec + m + m ≤ dim)
    (hN : 1 < N) (h2N : 2 * N ≤ 2 ^ bits) (hinv : (aa * ainv) % N = 1)
    (hRv : R = revN bits 1)
    (hm : ∀ z : ℂ, SExpr.evalF de Fs (c.withVar "r" z) (SExpr.var "m") = (m : ℂ))
    (hmb : ∀ z : ℂ, SExpr.evalF de Fs (c.withVar "r" z)
      ((SExpr.var "m").add (SExpr.var "bits")) = ((m + bits : Nat) : ℂ))
    (hd : ∀ z : ℂ, SExpr.evalF de Fs (c.withVar "r" z) (SExpr.var "dim") = (dim : ℂ))
    (hw : ∀ z : ℂ, SExpr.evalF de Fs (c.withVar "r" z)
      (((SExpr.var "m").add ((SExpr.lit 4).mul (SExpr.var "bits"))).add (SExpr.lit 3))
        = ((m + 4 * bits + 3 : Nat) : ℂ))
    (hrm : ∀ z : ℂ, SExpr.evalF de Fs (c.withVar "r" z)
      ((SExpr.var "rec").add (SExpr.var "m")) = ((rec + m : Nat) : ℂ))
    (hR : ∀ z : ℂ, toN (SExpr.evalF de Fs (c.withVar "r" z)
      (SExpr.app "rev" [SExpr.var "bits", SExpr.lit 1])) = R)
    (hC : (elabAt shGadgets [] (F + 20 + 12) (shorEnv m bits N aa ainv rec) shProgC).toBaseCom
            [] dim (shorEnv m bits N aa ainv rec) 0 = some C) :
    specTriple shShorReq de Fs c dim C :=
  shor_row_one_goal de Fs c dim m bits N aa ainv rec R F C hbits hrec hdim
    hm hmb hd hw hrm hR hC
    (shorWorkClean_proved dim m bits N aa ainv rec R F C hbits hrec hdim hN h2N hinv hRv hC)

/-! # §10  ⚠⚠ ANTI-VACUITY

Four things could make the above green and empty, and each gets a witness:
  (a) the loop might not LOWER at all — `KZ`/`ShorWorkClean` both read `∀ C, lowering = some C → …`,
      and `Circ.toBaseCom`'s `.ctrl` arm returns `none` whenever `Com.control?` refuses;
  (b) `Com.control?` might refuse at some trip — §2's bound `k < m` is what rules that out, and a
      NEGATIVE control shows the bound is not decoration;
  (c) the relabel might be the IDENTITY, making (R2) a statement about a channel that does nothing;
  (d) `hRv : R = rev(bits,1)` might be an extra assumption rather than the row's own binder. -/

/-- (a) ★★★★★ **THE WHOLE OF GOAL 2, AT A REAL LOWERING**, at the smallest `requires`-legal
    setting (`m=4, bits=3, N=3, a=2, ainv=2, rec=19, dim=27`, forced by the block's own
    `requires`).  `0 < comOps C` rules out the empty command. -/
theorem sh_workClean_at_the_smallest_legal_setting :
    ∃ C : BaseCom 27,
      (elabAt shGadgets [] (8 + 20 + 12) (shorEnv 4 3 3 2 2 19) shProgC).toBaseCom
        [] 27 (shorEnv 4 3 3 2 2 19) 0 = some C
      ∧ 0 < FormalRV.QParamSpec.comOps C
      ∧ ShorWorkClean 27 4 3 (revN 3 1) C := by
  obtain ⟨C, hC, hops⟩ := sh_rowC_at_the_smallest_legal_setting
  exact ⟨C, hC, hops,
    shorWorkClean_proved 27 4 3 3 2 2 19 (revN 3 1) 8 C (by omega) (by omega) (by omega)
      (by omega) (by norm_num) (by norm_num) rfl hC⟩

/-- (a′) ★★★ …and the LOOP itself lowers and relabels — so `Com.control?` really did succeed at
    all four trips, on a body of 722 gates full of Toffolis. -/
theorem sh_loop_relabels_at_the_smallest_legal_setting :
    ∃ C2 : BaseCom 27,
      (elabAt shGadgets [] (8 + 20 + 10) (shorEnv 4 3 3 2 2 19) shModLoop).toBaseCom
        [] 27 (shorEnv 4 3 3 2 2 19) 0 = some C2
      ∧ 0 < FormalRV.QParamSpec.comOps C2
      ∧ OuterRelabel 27 C2 (modexpLoop 4 3 3 2 2 4) := by
  obtain ⟨C2, hC2, hops⟩ := sh_loop_lowers_at_the_smallest_legal_setting
  exact ⟨C2, hC2, hops,
    shModLoop_outerRelabel 27 4 3 3 2 2 19 8 _ (by omega) (by omega) C2 hC2⟩

/-- (b) ⚠⚠ **THE NEGATIVE CONTROL FOR §2** — drop `k < m` and `Com.control?` REFUSES.  At `m = 1`,
    `G = X 0`, the shifted gate is `X 1` and the control wire `1` is inside its own footprint, so
    the compile is `none` and the cell would not lower.  ⇒ the bound is load-bearing. -/
theorem control?_gateCom_gateShift_needs_the_bound :
    Com.control? 1 (gateCom 4 (gateShift 1 (Gate.X 0))) = (none : Option (BaseCom 4)) :=
  Com.control?_embedU_of_mem 1 (BaseUCom.X 1) (by simp [BaseUCom.X])

/-- (c) ⚠⚠ **THE RELABEL IS NOT THE IDENTITY** at that setting — `Modexp.modexpLoop_moves_the_state`
    restated at the wire it moves, so (R2) is not about a channel that does nothing. -/
theorem sh_loop_is_not_the_identity :
    modexpLoop 4 3 3 2 2 4 (mcpState 4 3 8 1) 6 ≠ mcpState 4 3 8 1 6 :=
  modexpLoop_moves_the_state.2.2.2

/-- (d) ⚠⚠ **`hRv` IS THE ROW'S OWN BINDER, NOT AN EXTRA ASSUMPTION.**  At the corpus's own
    `shDefs` and the fuel `Corpus/Shor/Proof.lean` states its `rev` value at, `shor_correct`'s
    `hRv` is DERIVED from `hR` — the same hypothesis `shor_row_one_goal` already carried. -/
theorem shor_hRv_from_the_rows_own_binder (F : Nat) (c : Ctx) (bits R : Nat)
    (hn : ∀ z : ℂ, SExpr.evalF shDefs (F + (bits + 1)) (c.withVar "r" z)
      (SExpr.var "bits") = (bits : ℂ))
    (hR : ∀ z : ℂ, toN (SExpr.evalF shDefs (F + (bits + 2)) (c.withVar "r" z)
      (SExpr.app "rev" [SExpr.var "bits", SExpr.lit 1])) = R) :
    R = revN bits 1 := by
  rw [← hR 0]
  exact Modexp.shor_R_is_revN F (c.withVar "r" 0) bits (hn 0)

/-- (e) ★ **§1 IS STRICTLY STRONGER THAN THE SHIPPED COLLAPSE**, and fires on `modMulMCP`'s own
    body: the lowering IS a `gateCom`, not merely `c_equiv` to a single `Com.embedU`. -/
theorem slEmbed_gateCom_fires_on_modMulMCP :
    (Circ.embed (GExpr.lit 4)
      (elabAt shGadgets [] (0 + 27) ([] : VarEnv)
        (Circ.call "modMulMCP" [GExpr.lit 1, GExpr.lit 1, GExpr.lit 0, GExpr.lit 0]
          MapExpr.idM))).toBaseCom [] 19 [] 0
      = some (gateCom 19 (gateShift 4 (modmult_MCP_gate 1 1 0 0))) :=
  cell_body_lowers 19 4 1 1 0 0 0 [] []

end FormalRV.QParamSpec.CorpusShorRow.WireA

/-! # `#print axioms` -/

#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.foldl_gateCom_shift
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.foldr_gateCom_shift
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.slEmbed_toBaseCom_gateCom
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.control?_gateCom_gateShift
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.shModLoop_eq
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.envJ_j
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.envJ_cst
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.envJ_cstinv
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.elab_shModCell
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.cell_body_lowers
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.cell_lowers
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.mcp_shift_wt
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.cell_outerRelabel
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.toBaseCom_unrollAsc_bounded
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.shModLoop_lowers
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.shModLoop_outerRelabel
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.kz_tail
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.shProgC_elab_split
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.shorWorkClean_proved
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.shor_correct
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.sh_workClean_at_the_smallest_legal_setting
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.sh_loop_relabels_at_the_smallest_legal_setting
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.control?_gateCom_gateShift_needs_the_bound
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.sh_loop_is_not_the_identity
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.shor_hRv_from_the_rows_own_binder
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.slEmbed_gateCom_fires_on_modMulMCP
