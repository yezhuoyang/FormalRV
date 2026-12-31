(* Source and target parameter-index languages.

   The target supports literals, variables, addition, truncated subtraction,
   multiplication, powers, division, remainder, and array reads, matching the
   current Lean IdxExpr. Conditional expressions and all three predicates are
   translated using 0/1 Iverson brackets. Runtime record-band reads and bounded
   resource sums have no target index image and are refused by name.

   idx_eval is a witness/testing helper over OCaml machine integers. It raises on
   division or remainder by zero and refuses overflowing addition, multiplication,
   and powers. Lean's Nat evaluators instead define a / 0 = 0 and a % 0 = a.
   Arithmetic agreement requires natural inputs and nonzero divisors; overflow is
   an explicit refusal. Array elements are supplied through the witness environment.

   One file per subject: [Index_expr] the type, its arithmetic and its printing; [Index_memo] equality and memos over
   a shared graph; [Index_fold] folding; [Index_subst] substitution; [Index_bounds] bounds over a loop. *)

include Index_expr
include Index_memo
include Index_fold
include Index_subst
include Index_bounds
