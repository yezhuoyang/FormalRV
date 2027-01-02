(* The reader of an index expression in a listing (`Index_text`): what each printed form means, what it refuses, and
   long expressions; and the base and length of a long record band, read back from its two printed ends. *)
open Formalrv_compile
open Gexpr

let failures = ref 0

let check what ok =
  if not ok then (
    incr failures;
    Printf.printf "FAIL %s\n" what)

let reads text meaning = check ("`" ^ text ^ "`") (Index_text.read text = meaning)

let refuses text =
  match Index_text.read text with
  | _ -> check (Printf.sprintf "`%s` is refused" text) false
  | exception Index_text.Refused _ -> ()

let a = Var "a"
let b = Var "b'"

let forms () =
  reads " 12 " (Lit 12);
  reads "-3 + a" (Add (Lit (-3), a));
  reads "a - b' + 1" (Add (Sub (a, b), Lit 1));
  reads "a - (b' + 1)" (Sub (a, Add (b, Lit 1)));
  reads "a*b'/2%3" (Mod (Div (Mul (a, b), Lit 2), Lit 3));
  reads "a + 2*b'^2^a" (Add (a, Mul (Lit 2, Pow (b, Pow (Lit 2, a)))));
  reads "a*-2" (Mul (a, Lit (-2)));
  reads "T[a + 1]" (Arr ("T", Add (a, Lit 1)));
  reads "tablemax(T, a)*2" (Mul (TableMax ("T", a), Lit 2));
  reads "tablemax" (Var "tablemax");
  reads "2^(Σ j < a . j*T[j]) - 1" (Sub (Pow (Lit 2, Sum ("j", a, Mul (Var "j", Arr ("T", Var "j")))), Lit 1))

let refusals () =
  List.iter refuses
    [
      "";
      "a +";
      "+ a";
      "a b";
      "(a";
      "a)";
      "(a]";
      "T[a";
      "[a]";
      "- a";
      "a ** 2";
      "f(a)";
      "tablemax(T)";
      "tablemax(, a)";
      "(Σ < a . 1)";
      "(Σ j < a)";
      "Σ j < a . j";
      "99999999999999999999";
      "a#";
    ]

let long () =
  let depth = 20_000 in
  let text = String.concat "" (List.init depth (fun _ -> "(a + ")) ^ "1" ^ String.make depth ')' in
  let rec nested n = if n = 0 then Lit 1 else Add (a, nested (n - 1)) in
  reads text (nested depth)

(* the printed ends of a band give back its base and length *)
let band () =
  let terms = List.init 1200 (fun i -> Mul (Lit (i + 2), Var (Printf.sprintf "v%d" i))) in
  let base = List.fold_left (fun sum t -> Add (sum, t)) (Var "start") terms in
  let text = Sys_ast.band_pretty { Sys_ast.rreg = Sys_ast.CRec; rbase = base; rlen = Lit 7 } in
  let band = Sys_text_input.band text in
  check "a band of 1,200 terms" (band.rlen = Lit 7 && Sys_ast.band_pretty band = text)

let () =
  forms ();
  refusals ();
  long ();
  band ();
  if !failures > 0 then exit 1;
  print_endline "ok   index expressions of a listing: forms, refusals and long ones"
