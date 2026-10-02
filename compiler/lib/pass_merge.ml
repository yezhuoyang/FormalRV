(* ────────────────────────────────────────────────────────────────────────────
   pass_merge.ml — P4, THE CLIFFORD MERGE:  rotation IR -> rotation IR.

   Judgement  ⊢ R ⇒M R'.  Structural rules are the skeleton's congruence
   (`Pass_ir.map_leaves`); the one leaf rule is

     [M-Run]  ⊢ Leaf ⟨rs, d⟩ ⇒M Leaf ⟨mergeCliffords d rs, d⟩

   and `mergeCliffords` is the rewrite strategy over three local laws, applied at
   depth 2 then depth 1 (never 3: that would change the T-count):

     [M-Merge]  (s,e,P)·(s,e,P)   → (s,e−1,P)          e ∈ {1,2}, closed
     [M-Cancel] (s,e,P)·(¬s,e,P)  → ε
     [M-Comm]   r·r' → r'·r       axis r, axis r' commute, decided EXACTLY
                                  (`Ppmc.commutes_d_exact`, with the run's own
                                   distinctness facts; an undecidable pair blocks)

   ★ SEMANTIC CONTRACT: exact equality of the rotation product, under the run's
     distinctness facts — `QParamPPM/RotMergeSoundness.lean` proves it for the Lean
     twin of this very function.
   ──────────────────────────────────────────────────────────────────────────── *)

open Pass_dict

let merge_run (r : run) : run = { r with rots = Ppmc.merge_cliffords r.dist r.rots }

let run (p : rot_ir) : rot_ir = Pass_ir.map_leaves merge_run p
