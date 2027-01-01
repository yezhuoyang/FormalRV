(* What the tests of code layouts share: the two-family layouts, sources and refusals. *)

open Formalrv_compile
open Qec_ast

let check name yes = if not yes then failwith ("multi-code layout: " ^ name)

(* a literal layout of two codes and a source over it *)
let source_text =
  "code steane d=3\n\
   program[q: 3, c: 2]:\n\
  \  measure X data[0] Z data[2] -> c[0]\n\
  \  when c[0]:\n\
  \    frame X data[2]\n\
  \  for 0 <= i < 2:\n\
  \    measure Z data[i] -> c[1]\n"

let layout_text = "Memory steane d=3 wires=[0,2)\nProcessor surface d=5 wires=[2,3)\n"
let source = Qppm_parse.parse_file source_text
let layout = Code_layout.parse ~declared:[] layout_text

let rec statements = function
  | Skip | Call _ -> []
  | Stmt s -> [ s ]
  | Seq (a, b) -> statements a @ statements b
  | ForRange (_, _, _, b) | Guard (_, b) -> statements b

let read_file = Artifact_io.read_file

let contains text sub =
  let n = String.length text and m = String.length sub in
  let rec at i = i + m <= n && (String.sub text i m = sub || at (i + 1)) in
  at 0

(* the refusals counted, so that a test can report how many it saw *)
let refusals = ref 0

let refused_with name sub f =
  match
    try
      f ();
      None
    with Code_layout.Invalid m | Qec_families.Invalid m | Lowering_context.Refuse1 m -> Some m
  with
  | Some m when contains m sub -> incr refusals
  | Some m -> failwith ("multi-code layout: " ^ name ^ ": unexpected refusal: " ^ m)
  | None -> failwith ("multi-code layout: " ^ name ^ ": accepted")

let compiles_whole (r : Rules1.result) = r.refusals = [] && r.unresolved = [] && drops_lost r.drops = 0

(* the P1 yoked fixture (k = 2) and the surface code of distance 3 *)
let yoked = (Qec_text_input.parse (read_file "../../fixtures/yoked/YokedSurface2D_d3_w4.qec")).codes
let surface = Code.resolve ~declared:[] "surface" 3
let parse_with_yoked text = { (Qppm_parse.parse_file text) with Qppm_ast.codes_decl = yoked }

let rec calls = function
  | Call (name, args) -> [ (name, args) ]
  | Seq (a, b) -> calls a @ calls b
  | ForRange (_, _, _, b) | Guard (_, b) -> calls b
  | _ -> []

(* Hot = [0, n), Cold = [n, top): wire n + 1 is in Cold only if n + 2 <= top *)
let facts_layout =
  Code_layout.parse ~declared:yoked
    "Hot surface d=3 wires=[0, n)\nCold YokedSurface2D_d3_w4 d=12 wires=[n, top)\n"

let facts_src body =
  {
    (Qppm_parse.parse_file
       ("params n, top, m\ncode surface d=3\n"
       ^ (if String.sub body 2 1 = "g" then "gadget g():\n  measure Z data[n + 1] -> c[0]\n" else "")
       ^ (if String.length body > 4 && String.sub body 2 2 = "lp" then
            "gadget lp():\n  for 0 <= b < m:\n    measure Z data[n + b + 1] -> c[0]\n"
          else "")
       ^ (if String.sub body 2 2 = "h(" then "gadget h(a):\n  measure Z data[n + a + 1] -> c[0]\n" else "")
       ^ (if String.sub body 2 2 = "k(" then "gadget k(m):\n  measure Z data[n + m + 1] -> c[0]\n" else "")
       ^ (if String.length body > 5 && String.sub body 2 3 = "one" then
            "gadget one():\n  measure Z data[0] -> c[0]\n"
          else "")
       ^ "program[q: top, c: 1]:\n" ^ body))
    with
    Qppm_ast.codes_decl = yoked;
  }

let formals_of = function "h" -> [ "a" ] | "k" -> [ "m" ] | _ -> []

let with_requires specs f =
  Code_layout.requires_source :=
    Code_layout.requires_hook ~params:[ "n"; "top"; "m" ] ~formals_of ~bind:[] (Requires.of_qppm_text specs);
  Fun.protect ~finally:(fun () -> Code_layout.requires_source := fun _ -> []) f

(* Hot = [0, 4), Cold = [4, 8), and a program over it *)
let clone_layout =
  Code_layout.parse ~declared:yoked
    "Hot surface d=3 wires=[0, 4)\nCold YokedSurface2D_d3_w4 d=12 wires=[4, 8)\n"

let g_h = "gadget h(a):\n  measure Z data[a] -> c[0]\n"
let g_pair = "gadget span(a):\n  for 0 <= i < 3:\n    measure Z data[a+i] -> c[0]\n"

let clone_src ?(gadgets = g_h) body =
  parse_with_yoked ("code surface d=3\n" ^ gadgets ^ "program[q: 8, c: 1]:\n" ^ body)
