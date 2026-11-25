(* `split-conditions` (Split_conditions): loops split at the threshold of a conditional of their
   binder, and short loops that take a remainder of their binder unrolled.

   1. Both rewrites keep the program: at every point tried, the statements the original and the
      rewritten program run (each measurement's and frame's wires, its record, in order) are the same.
   2. A wire that moves from one family to another at a trip (an operand and its zero padding) is
      refused by the layout before the split and lowered after it, one loop a family.
   3. The rewrites leave alone what they do not apply to: a condition whose binder is on its right,
      a descending loop, a loop of a symbolic bound for the unrolling. *)
open Formalrv_compile
open Qppm_ast

let fails = ref 0
let check what ok = if not ok then (incr fails; Printf.printf "FAIL %s\n" what) else Printf.printf "ok   %s\n" what

(* the statements a body runs at a point: (kind, wires, record), in order *)
let trace (point : (string * int) list) (p : ast) : (string * int list * int) list =
  let out = ref [] in
  let value env e = Gexpr.idx_eval (fun v -> match List.assoc_opt v env with
      | Some n -> n | None -> failwith ("trace: unbound " ^ v)) (Gexpr.of_gexpr e) in
  let rec run env = function
    | Nop -> ()
    | App (a, b) -> run env a; run env b
    | ForRange (v, lo, hi, b) -> for i = value env lo to value env hi - 1 do run ((v, i) :: env) b done
    | ForRangeDown (v, hi, b) -> for i = value env hi - 1 downto 0 do run ((v, i) :: env) b done
    | Cond (s, b) -> out := ("when", [], value env s.cidx) :: !out; run env b
    | CondNot (s, b) -> out := ("unless", [], value env s.cidx) :: !out; run env b
    | Ite (c, a, b) ->
        let holds = match c with
          | Gexpr.PNonzero e -> value env e <> 0 | Gexpr.PIsZero e -> value env e = 0
          | Gexpr.PTestBit (e, k) -> (value env e lsr value env k) land 1 = 1 in
        run env (if holds then a else b)
    | MeasP (fs, dst) -> out := ("measure", List.map (fun f -> value env f.qubit) fs, value env dst.cidx) :: !out
    | FrameP fs -> out := ("frame", List.map (fun f -> value env f.qubit) fs, -1) :: !out
    | _ -> () in
  run point p;
  List.rev !out

let program text = Qppm_parse.parse_file text

let padded = String.concat "\n" [
  "params n";
  "program[q: 8, c: 16]:";
  "  for 0 <= j < n:";
  "    measure Z q[if j < 2 then j else 4 + (j - 2)] -> c[j]";
  "    when c[j]:";
  "      frame X q[if j < 2 then j else 4 + (j - 2)]";
  "    measure Z q[if 3·j + 1 < 7 then 1 else 5] -> c[j + 8]";
  "" ]

let store = String.concat "\n" [
  "gadget store(j):";
  "  for 0 <= b < 5:";
  "    measure Z q[(1-(b+5·j) mod 2)·(8-((b+5·j)/2+1))+(16-((b+5·j)/2+1))·((b+5·j) mod 2)] -> m[b]";
  "program[q: 16, c: 8]:";
  "  for 0 <= j < 2:";
  "    store(j)";
  "" ]

let () =
  (* 1: thresholds *)
  let f = program padded in
  let split, log = Split_conditions.apply f in
  let b = Option.get f.prog_body and b' = Option.get split.prog_body in
  check "two thresholds split the loop, the second in both halves" (log = [ "program: 3 loops split at a threshold" ]);
  check "the split program runs the same statements at n = 0 .. 6"
    (List.for_all (fun n -> trace [ ("n", n) ] b = trace [ ("n", n) ] b') [ 0; 1; 2; 3; 4; 5; 6 ]);
  let rec wires = function
    | App (a, b) -> wires a @ wires b
    | ForRange (_, _, _, b) | Cond (_, b) -> wires b
    | MeasP (fs, _) | FrameP fs -> List.map (fun f -> f.qubit) fs
    | _ -> [] in
  check "no wire is conditional any more" (List.for_all (function Gexpr.IfLt _ -> false | _ -> true) (wires b'));
  let shifted_threshold = program
      "program[q: 16, c: 8]:\n  for 1 <= j < 5:\n    measure Z q[if 3·(j - 1) + 2 < 7 then j else 8 + j] -> c[j]\n" in
  let st, slog = Split_conditions.apply shifted_threshold in
  check "a threshold of 3(j - 1) + 2 in a loop from 1 splits it (j < 3), the same statements"
    (slog = [ "program: 1 loops split at a threshold" ]
     && trace [] (Option.get shifted_threshold.prog_body) = trace [] (Option.get st.prog_body));
  let in_arm = program (String.concat "\n" [
      "program[q: 16, c: 8]:"; "  for 0 <= i < 5:"; "    if i != 0:";
      "      measure Z q[(if 3·(i - 1) + 2 < 7 then i else 8 + i) + (3·(i - 1) + 2) mod 3] -> c[i]"; "" ]) in
  let ia, ilog = Split_conditions.apply in_arm in
  check "under `if i != 0` in a loop from 0, i - 1 is exact: the threshold splits, the same statements"
    (ilog = [ "program: 1 loops split at a threshold" ]
     && trace [] (Option.get in_arm.prog_body) = trace [] (Option.get ia.prog_body));
  (* 1: residues *)
  let g = program store in
  let unrolled, ulog = Split_conditions.unroll_residues g in
  let gbody (f : qppm_file) = (List.hd f.gadgets).gbody in
  check "the store's loop of five trips is unrolled" (ulog = [ "store: 1 loops unrolled (a remainder of the binder)" ]);
  check "the unrolled store runs the same statements at j = 0 .. 3"
    (List.for_all (fun j -> trace [ ("j", j) ] (gbody g) = trace [ ("j", j) ] (gbody unrolled)) [ 0; 1; 2; 3 ]);
  (* 2: the layout *)
  let codes, _ = Qec_text_input.parse_catalog (String.concat "\n" [
      "codes:"; "  SixTwoTwo [[6,2,2]]:"; "    stab    X[0]X[1]X[3]X[4]"; "    stab    X[1]X[2]X[4]X[5]";
      "    stab    Z[0]Z[1]Z[3]Z[4]"; "    stab    Z[1]Z[2]Z[4]Z[5]"; "    logX[0] X[0]X[2]X[4]";
      "    logX[1] X[1]X[3]X[5]"; "    logZ[0] Z[0]Z[2]Z[4]"; "    logZ[1] Z[1]Z[3]Z[5]"; "" ]) in
  let code = List.hd codes in
  let layout = Code_layout.parse ~declared:codes "A SixTwoTwo d=2 wires=[0, 4)\nB SixTwoTwo d=2 wires=[4, 8)\n" in
  let fixed = program (String.concat "\n" [
      "program[q: 8, c: 8]:"; "  for 0 <= j < 4:"; "    measure Z q[if j < 2 then j else 4 + (j - 2)] -> c[j]"; "" ]) in
  let lower f = Lower_passes.compile ~layout code { f with codes_decl = codes } in
  check "the padded wire is refused by the layout as it is"
    (match lower fixed with _ -> false | exception Rules1.Refuse1 m ->
       let has s sub = let n = String.length sub in
         let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in go 0 in
       has m "crosses a family boundary");
  (match lower (fst (Split_conditions.apply fixed)) with
   | r ->
       let fams = List.sort_uniq compare (List.concat_map (fun s -> List.map (fun (f : Qec_ast.lfactor) -> f.lfam)
           (Qec_operand_families.factors s)) (let rec stmts = function
             | Qec_ast.Stmt s -> [ s ] | Seq (a, b) -> stmts a @ stmts b
             | ForRange (_, _, _, b) | Guard (_, b) -> stmts b | _ -> [] in stmts r.Rules1.file.body)) in
       check "after the split it is lowered, one loop in A and one in B"
         (r.Rules1.refusals = [] && fams = [ "A"; "B" ])
   | exception e -> check ("after the split it is lowered (" ^ Printexc.to_string e ^ ")") false);
  (* 1: remainders and quotients of multiples *)
  let open Gexpr in
  let three_i_plus k = Add (Mul (Lit 3, Var "i"), Lit k) in
  check "(3i + 1) mod 3 is 1 and (3i + 1)/3 is i"
    (Split_conditions.simplify (Mod (three_i_plus 1, Lit 3)) = Lit 1
     && Split_conditions.simplify (Div (three_i_plus 1, Lit 3)) = Var "i");
  check "a remainder of a sum that is not a multiple, or of a difference, is left"
    (Split_conditions.simplify (Mod (Add (Var "i", Lit 1), Lit 3)) = Mod (Add (Var "i", Lit 1), Lit 3)
     && Split_conditions.simplify (Mod (Sub (Mul (Lit 3, Var "i"), Lit 1), Lit 3))
        = Mod (Sub (Mul (Lit 3, Var "i"), Lit 1), Lit 3));
  let shifted = Mod (Add (Mul (Lit 3, Sub (Var "j", Lit 1)), Lit 2), Lit 3) in
  check "(3(j - 1) + 2) mod 3 is 2 where j >= 1, and is left where j may be 0"
    (Split_conditions.simplify ~floors:[ ("j", 1) ] shifted = Lit 2
     && Split_conditions.simplify shifted = shifted);
  let from_one = program "program[q: 16, c: 8]:\n  for 1 <= j < 4:\n    measure Z q[(3·(j-1)+2) mod 3 + 3·((3·(j-1)+2)/3)] -> c[j]\n" in
  check "a loop from 1 with a lane choice of j - 1 runs the same statements"
    (trace [] (Option.get from_one.prog_body) = trace [] (Option.get (fst (Split_conditions.apply from_one)).prog_body));
  let lane = program "program[q: 8, c: 8]:\n  for 0 <= i < 3:\n    measure Z q[(3·i+1) mod 3 + 2·((3·i+2)/3)] -> c[i]\n" in
  check "a lane's register choice made a number runs the same statements"
    (trace [] (Option.get lane.prog_body) = trace [] (Option.get (fst (Split_conditions.apply lane)).prog_body));
  (* 1 and 2: family boundaries *)
  let across = program "program[q: 8, c: 8]:\n  for 0 <= k < 6:\n    frame X q[2 + k]\n" in
  let cut, clog = Split_conditions.split_at_boundaries [ 0; 4; 8 ] across in
  check "a frame across the boundary 4 is split at k = 2"
    (clog = [ "program: 1 loops split at a family boundary" ]
     && (match cut.prog_body with
         | Some (App (ForRange (_, Lit 0, Lit 2, _), ForRange (_, Lit 2, Lit 6, _))) -> true | _ -> false));
  check "the cut loop runs the same statements"
    (trace [] (Option.get across.prog_body) = trace [] (Option.get cut.prog_body));
  check "a loop within one family is not split"
    (snd (Split_conditions.split_at_boundaries [ 0; 8 ] across) = []);
  (* a callee's descending wire of the caller's binder: evaluated at each trip *)
  let through = program "gadget st(j):\n  measure Z q[7 - j] -> m[0]\nprogram[q: 8, c: 8]:\n  for 0 <= j < 6:\n    st(j)\n" in
  check "a callee's wire 7 - j leaves [4, 8) at j = 4: the caller's loop is cut there"
    (match (fst (Split_conditions.split_at_boundaries [ 0; 4; 8 ] through)).prog_body with
     | Some (App (ForRange (_, Lit 0, Lit 4, _), ForRange (_, Lit 4, Lit 6, _))) -> true | _ -> false);
  (* 3: what is left alone *)
  let right = program "params n\nprogram[q: 8, c: 8]:\n  for 0 <= j < 4:\n    measure Z q[if n < j then 1 else 2] -> c[j]\n" in
  check "a condition with the binder on its right is not split" (snd (Split_conditions.apply right) = []);
  let down = program "program[q: 8, c: 8]:\n  for 4 > j >= 0:\n    measure Z q[if j < 2 then 1 else 5] -> c[j]\n" in
  check "a descending loop is not split" (snd (Split_conditions.apply down) = []);
  let long = program "params n\nprogram[q: 8, c: 8]:\n  for 0 <= b < n:\n    measure Z q[b mod 2] -> c[0]\n" in
  check "a loop of a symbolic bound is not unrolled" (snd (Split_conditions.unroll_residues long) = []);
  if !fails > 0 then (Printf.printf "%d FAILED\n" !fails; exit 1) else print_endline "split conditions: all checks hold"
