(* The check behind `over FAM[PLO, PHI)` (Expand_extract.range_covers): the block range holds every
   member's block.

   A family over the wires `rv_database + b + v`, 0 <= v < n, on blocks of k wires.  The base is a
   formal, so n wires may start anywhere in a block and span `(n - 1)/k + 2` blocks.  Checked:
   - the range R1 prints, `PLO + (n - 1)/k + 2`, is proved, and one block fewer is not;
   - the same range in a copy of the gadget with the family's size pinned, where the width has
     folded to a literal (2,086 wires of 36: 59 blocks), is proved, and 58 blocks are not;
   - 59 blocks hold 2,089 wires wherever they start (58 * 36 + 1) and not 2,090;
   - a range that starts above the first member is not proved. *)
open Formalrv_compile
open Gexpr

let check label ok =
  if not ok then (
    Printf.printf "FAIL family range: %s\n" label;
    exit 1)

let fan ~(base : int) (hi : idx) : Qec_ast.fan =
  let wire = Add (Add (Var "rv_database", Var "v"), Lit base) in
  {
    Qec_ast.fbinder = "v";
    flo = Lit 0;
    fhi = hi;
    fmask = Lit 1;
    ffactor = Qec_ast.block_factor "LogicData" (Div (wire, Lit 36));
    finput = false;
    fsrc = None;
    frec = None;
  }

let covers fn plo phi = Expand_extract.range_covers ~unit_name:"family_range" fn plo phi

let () =
  let plo b = Div (Add (Var "rv_database", Lit b), Lit 36) in
  let lit b c = Add (plo b, Lit c) in
  (* the width of R1, the family's size a formal *)
  let sym c = Add (Add (plo 49717, Div (Sub (Var "n", Lit 1), Lit 36)), Lit c) in
  check "the printed range of a family of n wires" (covers (fan ~base:49717 (Var "n")) (plo 49717) (sym 2));
  check "one block fewer than the printed range"
    (not (covers (fan ~base:49717 (Var "n")) (plo 49717) (sym 1)));
  (* the family's size pinned: the width is a literal *)
  check "2,086 wires of 36 in 59 blocks" (covers (fan ~base:49717 (Lit 2086)) (plo 49717) (lit 49717 59));
  check "2,086 wires of 36 in 58 blocks"
    (not (covers (fan ~base:49717 (Lit 2086)) (plo 49717) (lit 49717 58)));
  check "2,089 wires of 36 in 59 blocks" (covers (fan ~base:49717 (Lit 2089)) (plo 49717) (lit 49717 59));
  check "2,090 wires of 36 in 59 blocks"
    (not (covers (fan ~base:49717 (Lit 2090)) (plo 49717) (lit 49717 59)));
  check "one wire in two blocks" (covers (fan ~base:7 (Lit 1)) (plo 7) (lit 7 2));
  check "a range that starts above the first member"
    (not (covers (fan ~base:49717 (Lit 2086)) (plo 49753) (lit 49753 59)));
  print_endline "family range: 8 checks pass"
