(* canon_service_test.ml — the compiler's door to the verified normaliser, exercised.

   Without arguments: the shape pins of `FormalRV/Core/Symbolic/Pins.lean`, asked of the
   service and compared as canonical structures, so a protocol or printer drift fails here.
   The test is skipped (exit 0 with a notice) when `nexpr_canon` is not built, because the
   Lean build is not a prerequisite of the OCaml suite.

   With `--canon IN.tsv OUT.tsv`: every line of in is `dialect<TAB>expression` (`g` = the
   `.prog`/`.qppm` grammar, `i` = the `.qec`/`.sysprog` grammar); OUT gets
   `dialect<TAB>expression<TAB>canonical` with the canonical text printed by the dialect's own
   printer, or `REFUSED: reason`.  `scripts/lean_checks/CheckNatPolyAgreement.lean` then reparses each row
   in Lean and checks that the compiler's printed bytes are Lean's own canonical bytes. *)

open Formalrv_compile
open Gexpr

let v s = Var s
let n k = Lit k
let canon = Canon_service.canon_idx
let le = Canon_service.le_idx

let checks () : (string * bool) list =
  let indicator = Sub (n 1, Sub (n 1, Add (Add (v "rec", v "n"), n 1))) in
  [ "grover indicator folds to 1", canon indicator = Lit 1;
    "guarded term folds to its weight", canon (Mul (indicator, n 26000)) = Lit 26000;
    "a maybe-zero guard stays symbolic", canon (Sub (n 1, Sub (n 1, Sub (Add (v "rec", v "n"), n 1)))) <> Lit 1;
    "like terms collect", canon (Add (Mul (v "a", v "p"), Mul (v "a", v "q"))) = canon (Mul (v "a", Add (v "p", v "q")));
    "coefficients sum", canon (Add (Add (Mul (v "m", n 144), Mul (v "m", n 9)), Mul (n 144, v "m"))) = canon (Mul (n 297, v "m"));
    "D1: constant exponent splits", canon (Pow (n 2, Add (v "w", n 1))) = canon (Mul (n 2, Pow (n 2, v "w")));
    "powers never nest", canon (Mul (Pow (n 2, v "w"), Pow (n 2, v "w"))) = canon (Pow (n 2, Mul (n 2, v "w")));
    "(2w)/2 = w", canon (Div (Mul (n 2, v "w"), n 2)) = canon (v "w");
    "(6w) mod 3 = 0", canon (Mod (Mul (n 6, v "w"), n 3)) = Lit 0;
    "a/0 = 0", canon (Div (Add (v "a", n 1), n 0)) = Lit 0;
    "a mod 0 = a", canon (Mod (v "a", n 0)) = canon (v "a");
    "(a+1)^2 expands", canon (Pow (Add (v "a", n 1), n 2)) = canon (Add (Add (Mul (v "a", v "a"), Mul (n 2, v "a")), n 1));
    "a - b + b is not a", canon (Add (Sub (v "a", v "b"), v "b")) <> canon (v "a");
    "a + b - b = a", canon (Sub (Add (v "a", v "b"), v "b")) = canon (v "a");
    "monus reassociates", canon (Sub (Sub (v "a", v "b"), v "c")) = canon (Sub (v "a", Add (v "b", v "c")));
    "le: cb+w <= cb+w+x", le (Add (v "cb", v "w")) (Add (Add (v "cb", v "w"), v "x"));
    "le: cb <= 3cb+1", le (v "cb") (Add (Mul (n 3, v "cb"), n 1));
    "not le: cb+1 <= cb", not (le (Add (v "cb", n 1)) (v "cb"));
    "idempotent on the indicator", canon (canon indicator) = canon indicator;
    "idempotent on a record width",
      (let w = Add (Add (v "cb", Mul (v "W1", Sub (Sub (Add (Pow (n 2, v "w1"), Mul (n 2, v "D")), v "w1"), n 2))),
                    Mul (Sub (v "D", v "cl"), Sub (Add (v "D", v "cl"), n 2))) in
       canon (canon w) = canon w) ]

let run_checks () =
  if not (Canon_service.available ()) then begin
    print_endline "canon_service: nexpr_canon is not built (lake build nexpr_canon); self-checks skipped";
    exit 0
  end;
  let cs = checks () in
  let failed = List.filter (fun (_, ok) -> not ok) cs in
  List.iter (fun (name, _) -> Printf.printf "FAIL: %s\n" name) failed;
  Printf.printf "canon_service self-checks: %d of %d pass\n" (List.length cs - List.length failed) (List.length cs);
  if failed <> [] then exit 1

let canon_line (line : string) : string =
  match String.index_opt line '\t' with
  | None -> line ^ "\tREFUSED: no dialect"
  | Some i ->
      let dialect = String.sub line 0 i and expr = String.sub line (i + 1) (String.length line - i - 1) in
      let result =
        try
          match dialect with
          | "g" -> Prog.pretty (Canon_service.canon_gexpr (Prog.parse_expr expr))
          | "i" -> Gexpr.pp (Canon_service.canon_idx (Resource_expr.parse ~tables:true expr))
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
    Printf.printf "canon_service --canon: %d rows, %d refused, written to %s\n" !count !refused Sys.argv.(3)
  end else run_checks ()
