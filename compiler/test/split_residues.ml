(* Specialisation by residue (Split_residues, `--opt split-residues`): the rewritten program has the same trace as
   the source at every parameter value (the shared interpreter Qppm_oracle), the choice by residue becomes a
   literal in the copies, the loop is unrolled in order, and a program without such a choice is unchanged. *)
open Formalrv_compile
open Qppm_ast

let parse = Qppm_parse.parse_file
let check label value = if not value then (Printf.printf "FAIL split residues: %s\n" label; exit 1)

let rec mentions_mod = function
  | Gexpr.Mod _ -> true
  | Gexpr.Lit _ | Gexpr.Var _ -> false
  | Gexpr.Add (a, b) | Gexpr.Sub (a, b) | Gexpr.Mul (a, b) | Gexpr.Pow (a, b) | Gexpr.Div (a, b) -> mentions_mod a || mentions_mod b
  | Gexpr.Arr (_, a) | Gexpr.TableMax (_, a) -> mentions_mod a
  | Gexpr.IfLt (a, b, c, d) -> mentions_mod a || mentions_mod b || mentions_mod c || mentions_mod d
  | Gexpr.RecBand (a, b, c) -> mentions_mod a || mentions_mod b || mentions_mod c
  | Gexpr.Sum (_, n, b) -> mentions_mod n || mentions_mod b

let body_has_mod (b : ast) =
  let found = ref false in
  ignore (map_exprs (fun e -> if mentions_mod e then found := true; e) b); !found

let () =
  (* CainXu's shape: the register is chosen by (m + pass) mod 2, two calls below the loop over m *)
  let text = String.concat "\n" [
    "params n";
    "gadget leaf(b):";
    "  frame X data[b]";
    "gadget choose(m, pass):";
    "  leaf(1 + 2*((m + pass) mod 2))";
    "  leaf(m)";
    "gadget layer(m):";
    "  choose(m, 0)";
    "  choose(m, 1)";
    "program[q: n + 8, c: 1]:";
    "  for 0 <= m < n:";
    "    layer(m)";
    "" ] in
  let source = parse text in
  let rewritten, log = Split_residues.apply source in
  List.iter (fun l -> Printf.printf "  %s\n" l) log;
  for n = 0 to 7 do
    check (Printf.sprintf "same trace at n = %d" n)
      (Qppm_oracle.execute source [ ("n", n) ] 0 = Qppm_oracle.execute rewritten [ ("n", n) ] 0)
  done;
  let names = List.map (fun g -> g.gname) rewritten.gadgets in
  let copies = List.filter (fun n -> String.length n > 8 && String.sub n 0 8 = "choose__") names in
  check "four copies of the choosing gadget (m parity x pass)" (List.length copies >= 4);
  let contains s sub = let n = String.length sub in
    let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in go 0 in
  let both = List.filter (fun n -> contains n "m_r" && contains n "pass_v") copies in
  check "copies with both facts exist" (List.length both = 4);
  List.iter (fun n -> match find_gadget rewritten n with
      | Some g -> check (n ^ ": the choice is a literal (no mod left)") (not (body_has_mod g.gbody))
      | None -> check (n ^ " missing") false) both;
  check "the loop over m is unrolled (log)" (List.exists (fun l -> String.length l > 8 && String.sub l 0 8 = "loop ove") log);
  (* a program without a choice by residue on a formal comes back unchanged *)
  let plain = parse "params n\ngadget leaf(b):\n  frame X data[b]\nprogram[q: n + 2, c: 1]:\n  for 0 <= m < n:\n    leaf(m)\n" in
  let same, log2 = Split_residues.apply plain in
  check "no choice by residue: unchanged" (same == plain && log2 = []);
  (* a residue the call site cannot decide (an argument of unknown parity) leaves the call alone *)
  let undecided = parse "params n, x\ngadget leaf(b):\n  frame X data[b]\ngadget choose(m):\n  leaf(m mod 2)\nprogram[q: n + 2, c: 1]:\n  choose(x)\n" in
  let kept, _ = Split_residues.apply undecided in
  for x = 0 to 3 do
    check "undecided residue: same trace" (Qppm_oracle.execute undecided [ ("n", 1); ("x", x) ] 0 = Qppm_oracle.execute kept [ ("n", 1); ("x", x) ] 0)
  done;
  check "undecided residue: the call keeps the source gadget"
    (match kept.prog_body with Some (Call ("choose", _, _)) -> true | _ -> false);
  print_endline "split residues: same traces at n = 0..7, copies made, loop unrolled in order, unchanged without a residue choice"
