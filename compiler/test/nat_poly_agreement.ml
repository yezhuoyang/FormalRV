(* nat_poly_agreement.ml — the twin's SELF-CHECKS and its CORPUS DIFFERENTIAL driver.

   Without arguments: the shape pins of `FormalRV/Core/Symbolic/Pins.lean`, mirrored, so a rule
   that drifts between the two implementations fails here before it reaches an artifact.

   With `--canon IN.tsv OUT.tsv`: every line of IN is `dialect<TAB>expression`, dialect `g`
   (the `.prog`/`.qppm` grammar, `Prog.parse_expr`) or `i` (the `.qec`/`.sysprog` grammar,
   `Resource_expr.parse ~tables:true`); OUT gets `dialect<TAB>expression<TAB>canonical` with the
   canonical text printed by the dialect's own printer, or `REFUSED: reason`.  The Lean checker
   `scripts/CheckNatPolyAgreement.lean` reads OUT and verifies, per row, that Lean's normal form
   of the source equals Lean's normal form of the canonical text (a SOUND check: equal normal
   forms mean equal values by `eq_of_norm_eq`) and that Lean's own canonical bytes are these. *)

open Formalrv_compile
open Gexpr
open Nat_poly

let v s = NVar s
let n k = NLit k

let checks : (string * bool) list =
  let indicator = NSub (n 1, NSub (n 1, NAdd (NAdd (v "rec", v "n"), n 1))) in
  [ "grover indicator folds to 1", norm indicator = [([], 1)];
    "guarded term folds to its weight", norm (NMul (indicator, n 26000)) = [([], 26000)];
    "a maybe-zero guard stays an atom",
      List.length (norm (NSub (n 1, NSub (n 1, NSub (NAdd (v "rec", v "n"), n 1))))) = 1;
    "like terms collect",
      norm (NAdd (NMul (v "a", v "p"), NMul (v "a", v "q"))) = norm (NMul (v "a", NAdd (v "p", v "q")));
    "coefficients sum",
      norm (NAdd (NAdd (NMul (v "m", n 144), NMul (v "m", n 9)), NMul (n 144, v "m"))) = norm (NMul (n 297, v "m"));
    "D1: constant exponent splits", norm (NPow (n 2, NAdd (v "w", n 1))) = norm (NMul (n 2, NPow (n 2, v "w")));
    "2^(2w3) is one atom", norm (NPow (n 2, NMul (n 2, v "w3"))) = [([(NPow (n 2, NMul (n 2, v "w3")), 1)], 1)];
    "powers never nest", norm (NMul (NPow (n 2, v "w"), NPow (n 2, v "w"))) = norm (NPow (n 2, NMul (n 2, v "w")));
    "(2w)/2 = w", norm (NDiv (NMul (n 2, v "w"), n 2)) = norm (v "w");
    "(6w) mod 3 = 0", norm (NMod (NMul (n 6, v "w"), n 3)) = [];
    "a/0 = 0", norm (NDiv (NAdd (v "a", n 1), n 0)) = [];
    "a mod 0 = a", norm (NMod (v "a", n 0)) = norm (v "a");
    "(a+1)^2 expands",
      norm (NPow (NAdd (v "a", n 1), n 2)) = norm (NAdd (NAdd (NMul (v "a", v "a"), NMul (n 2, v "a")), n 1));
    "a - b + b is not a", norm (NAdd (NSub (v "a", v "b"), v "b")) <> norm (v "a");
    "a + b - b = a", norm (NSub (NAdd (v "a", v "b"), v "b")) = norm (v "a");
    "monus reassociates", norm (NSub (NSub (v "a", v "b"), v "c")) = norm (NSub (v "a", NAdd (v "b", v "c")));
    "symbolic ifLt stays",
      List.length (norm (NIfLt (v "i", v "n", v "i", NAdd (v "anc", NSub (v "i", v "n"))))) = 1;
    "i < i+1 decides", norm (NIfLt (v "i", NAdd (v "i", n 1), v "a", v "b")) = norm (v "a");
    "i+1 < i decides", norm (NIfLt (NAdd (v "i", n 1), v "i", v "a", v "b")) = norm (v "b");
    "le: cb+w <= cb+w+x", poly_le (norm (NAdd (v "cb", v "w"))) (norm (NAdd (NAdd (v "cb", v "w"), v "x")));
    "le: cb <= 3cb+1", poly_le (norm (v "cb")) (norm (NAdd (NMul (n 3, v "cb"), n 1)));
    "not le: cb+1 <= cb", not (poly_le (norm (NAdd (v "cb", n 1))) (norm (v "cb")));
    "idempotent on the indicator", norm (poly_to_expr (norm indicator)) = norm indicator ]

let run_checks () =
  let failed = List.filter (fun (_, ok) -> not ok) checks in
  List.iter (fun (name, _) -> Printf.printf "FAIL: %s\n" name) failed;
  Printf.printf "nat_poly self-checks: %d of %d pass\n" (List.length checks - List.length failed) (List.length checks);
  if failed <> [] then exit 1

let canon_line (line : string) : string =
  match String.index_opt line '\t' with
  | None -> line ^ "\tREFUSED: no dialect"
  | Some i ->
      let dialect = String.sub line 0 i and expr = String.sub line (i + 1) (String.length line - i - 1) in
      let result =
        try
          match dialect with
          | "g" ->
              (match canon_gexpr (Prog.parse_expr expr) with
               | Some c -> Prog.pretty c
               | None -> "REFUSED: no gexpr image")
          | "i" ->
              (match canon_idx (Resource_expr.parse ~tables:true expr) with
               | Some c -> Gexpr.pp c
               | None -> "REFUSED: no idx image")
          | _ -> "REFUSED: unknown dialect"
        with
        | Refused msg -> "REFUSED: " ^ msg
        | Failure msg -> "REFUSED: " ^ msg
        | Stack_overflow -> "REFUSED: stack overflow"
        | e -> "REFUSED: " ^ Printexc.to_string e in
      dialect ^ "\t" ^ expr ^ "\t" ^ result

let () =
  if Array.length Sys.argv = 4 && Sys.argv.(1) = "--canon" then begin
    let ic = open_in_bin Sys.argv.(2) and oc = open_out_bin Sys.argv.(3) in
    let count = ref 0 and refused = ref 0 in
    (try
       while true do
         let line = input_line ic in
         let line = if String.length line > 0 && line.[String.length line - 1] = '\r'
                    then String.sub line 0 (String.length line - 1) else line in
         if line <> "" then begin
           let out = canon_line line in
           incr count;
           (try ignore (Str.search_forward (Str.regexp_string "\tREFUSED") out 0); incr refused with Not_found -> ());
           output_string oc (out ^ "\n")
         end
       done
     with End_of_file -> ());
    close_in ic; close_out oc;
    Printf.printf "nat_poly --canon: %d rows, %d refused, written to %s\n" !count !refused Sys.argv.(3)
  end else run_checks ()
