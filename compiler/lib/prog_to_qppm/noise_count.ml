(* The logical-error counts of a .qppm, as specification defines.

   Mirrors FormalRV/Descent/Passes/Noise/NoiseRender.lean: `sidx` (index arithmetic),
   `renderPred`, `renderLoop`, `renderLin` and `Lin.toExpr`, tree for tree.  The
   Lean side parses the defines this module prints and checks them against its
   own rendering of the parsed artifact (`tableOKB`), so a divergence here is a
   failed kernel check, not a wrong bound.

   N_L counts the steps charged the logical rate pL: every logical measurement and
   every |Y+> preparation (conditional bodies included).  N_T counts the distilled
   magic states, charged pT.  A synthesis request of depth d is charged the
   program's own declarations, synthBits[d] and tSynth[d].  N_I is the number of idle
   locations (one logical carrier for one round), charged pI; a `.qppm` has no time,
   so it is the free quantity V, which the schedule bounds. *)

open Gexpr
open Qppm_ast

exception Refused of string

(* The specification expressions the counts use. *)

type cmp = Eq | Ne | Lt

type sx =
  | SLit of int
  | SVar of string
  | SAdd of sx * sx
  | SSub of sx * sx
  | SMul of sx * sx
  | SFdiv of sx * sx
  | SMod of sx * sx
  | SPow of sx * sx
  | SMax of sx * sx
  | SIdx of string * sx
  | SIte of cmp * sx * sx * sx * sx
  | SSum of string * sx * sx
  | SApp of string * sx list

(* The parser's levels: 1 atoms, 2 `^` (right), 4 `* // %` (left), 5 `+ -` (left), 15 the
   binders `Σ` and `if`, whose bodies extend to the right. *)
let level = function
  | SLit _ | SVar _ | SMax _ | SIdx _ | SApp _ -> 1
  | SPow _ -> 2
  | SMul _ | SFdiv _ | SMod _ -> 4
  | SAdd _ | SSub _ -> 5
  | SIte _ | SSum _ -> 15

let cmp_str = function Eq -> " = " | Ne -> " ≠ " | Lt -> " < "

let rec pp (s : sx) : string =
  match s with
  | SLit n -> string_of_int n
  | SVar v -> v
  | SAdd (a, b) -> at 5 a ^ " + " ^ at 4 b
  | SSub (a, b) -> at 5 a ^ " - " ^ at 4 b
  | SMul (a, b) -> at 4 a ^ " * " ^ at 2 b
  | SFdiv (a, b) -> at 4 a ^ " // " ^ at 2 b
  | SMod (a, b) -> at 4 a ^ " % " ^ at 2 b
  | SPow (a, b) -> at 1 a ^ "^" ^ at 2 b
  | SMax (a, b) -> "max(" ^ pp a ^ ", " ^ pp b ^ ")"
  | SIdx (n, i) -> n ^ "[" ^ pp i ^ "]"
  | SIte (op, l, r, a, b) -> "if " ^ at 1 l ^ cmp_str op ^ at 1 r ^ " then " ^ at 1 a ^ " else " ^ at 1 b
  | SSum (v, bd, body) -> "Σ " ^ v ^ " < " ^ at 1 bd ^ " . " ^ at 1 body
  | SApp (f, args) -> f ^ "(" ^ String.concat ", " (List.map pp args) ^ ")"

and at (l : int) (s : sx) : string = if level s <= l then pp s else "(" ^ pp s ^ ")"

(* Index arithmetic: `NoiseRender.sidx`. *)

let rec sidx (e : gexpr) : sx =
  match e with
  | Var v -> SVar v
  | Lit n -> SLit n
  | Add (a, b) -> SAdd (sidx a, sidx b)
  | Sub (a, b) -> SMax (SLit 0, SSub (sidx a, sidx b))
  | Mul (a, b) -> SMul (sidx a, sidx b)
  | Div (a, b) -> SFdiv (sidx a, sidx b)
  | Pow (a, b) -> SPow (sidx a, sidx b)
  | Mod (a, b) ->
      let a = sidx a and b = sidx b in
      SIte (Eq, b, SLit 0, a, SMod (a, b))
  | Arr (n, i) -> SIdx (n, sidx i)
  | IfLt (a, b, x, y) -> SIte (Lt, sidx a, sidx b, sidx x, sidx y)
  | TableMax _ -> raise (Refused "a table maximum has no index image in a count")
  | RecBand _ -> raise (Refused "a record band has no index image in a count")
  | Sum _ -> raise (Refused "a bounded sum has no index image in a count")

(* The counts: `NoiseRender.renderLin`. *)

type kind = L | T

(** A derived gadget's name spelled as an identifier: each marker `!m!` becomes the prefix `m_`, so
    `!rev!!at0!g` is `rev_at0_g`. Lean's `NoiseRender.countName` spells `!rev!` and `!ctl!`, the markers of
    the programs that it certifies, and leaves any other. *)
let ident_of (n : string) : string =
  let rec go = function "" :: marker :: rest -> marker ^ "_" ^ go rest | parts -> String.concat "!" parts in
  go (String.split_on_char '!' n)

let fname (k : kind) (n : string) : string =
  let n = ident_of n in
  let ok =
    String.length n > 0
    && String.for_all
         (fun c -> (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c = '_')
         n
  in
  if not ok then raise (Refused ("gadget name `" ^ n ^ "` is not an identifier"));
  (match k with L -> "NL_" | T -> "NT_") ^ n

let arr (k : kind) : string = match k with L -> "synthBits" | T -> "tSynth"

let leaf (k : kind) (p : ast) : int =
  match (k, p) with
  | L, (Meas _ | MeasP _) -> 1
  | L, PrepMagic (YPlus, _) -> 1
  | T, PrepMagic ((TState | CczState | AutoCczState), _) -> 1
  | _ -> 0

type lin = int * sx list

let lin_add ((c1, t1) : lin) ((c2, t2) : lin) : lin = (c1 + c2, t1 @ t2)

(* `Lin.toExpr`: `c + t₁ + t₂`, left-nested; `t₁ + t₂` when `c = 0`. *)
let to_expr ((c, ts) : lin) : sx =
  match (c, ts) with
  | c, [] -> SLit c
  | 0, t :: ts -> List.fold_left (fun a b -> SAdd (a, b)) t ts
  | c, ts -> List.fold_left (fun a b -> SAdd (a, b)) (SLit c) ts

let render_pred (p : gpred) (a : sx) (b : sx) : sx =
  match p with
  | PIsZero e -> SIte (Eq, sidx e, SLit 0, a, b)
  | PNonzero e -> SIte (Ne, sidx e, SLit 0, a, b)
  | PTestBit (c, n) -> SIte (Eq, SMod (SFdiv (sidx c, SPow (SLit 2, sidx n)), SLit 2), SLit 1, a, b)

let render_loop (v : string) (lo : gexpr) (hi : gexpr) (body : lin) : lin =
  match body with
  | 0, [] -> (0, [])
  | _ -> (
      let h = sidx hi in
      match lo with
      | Lit 0 -> (0, [ SSum (v, h, to_expr body) ])
      | _ -> (0, [ SSum (v, h, SIte (Lt, SVar v, sidx lo, SLit 0, to_expr body)) ]))

let rec render_lin (k : kind) (p : ast) : lin =
  match p with
  | Nop -> (0, [])
  | Meas _ | MeasP _ | FrameP _ | PrepMagic _ -> (leaf k p, [])
  | App (a, b) -> lin_add (render_lin k a) (render_lin k b)
  | Cond (_, b) -> render_lin k b
  | CondNot (_, b) -> render_lin k b
  | Embed (_, b) -> render_lin k b
  | Ite (pr, a, b) ->
      let x = render_lin k a and y = render_lin k b in
      (0, [ render_pred pr (to_expr x) (to_expr y) ])
  | ForRange (v, lo, hi, b) | ForRangeH (v, lo, hi, b) -> render_loop v lo hi (render_lin k b)
  | ForRangeDown (v, hi, b) -> render_loop v (Lit 0) hi (render_lin k b)
  | Call (n, args, _) -> (0, [ SApp (fname k n, List.map sidx args) ])
  | PpmRot r -> (0, [ SIdx (arr k, sidx r.pexp) ])
  | ParityC _ -> (0, []) (* a classical step: no logical measurement, no preparation *)
  | Gate _ -> raise (Refused "a gate leaf has no count")
  | Rot _ -> raise (Refused "a rotation leaf has no count")
  | FrameC _ -> raise (Refused "a Clifford frame has no count")

(* What the artifact prints: the global noise specification. *)

(** The indent of the noise block's continuation lines. They must not begin with `define`: the program reader
    takes any line that does as a file-level `define`. *)
let cont = "        "

(** One line per gadget and count, `NL_g(params) = …`, each on one line. *)
let count_lines (gs : (string * string list * ast) list) : string list =
  let spelled = Hashtbl.create 32 in
  List.iter
    (fun (n, _, _) ->
      let name = ident_of n in
      (match Hashtbl.find_opt spelled name with
      | Some other ->
          raise
            (Refused
               (Printf.sprintf "the gadgets `%s` and `%s` share the count function `NL_%s`" other n name))
      | None -> ());
      Hashtbl.add spelled name n)
    gs;
  List.concat_map
    (fun (n, ps, body) ->
      List.map
        (fun k -> cont ^ fname k n ^ "(" ^ String.concat ", " ps ^ ") = " ^ pp (to_expr (render_lin k body)))
        [ L; T ])
    gs

(** The logical-error term of the program's row, in the names the noise block binds: one located fault per
    charged step and per idle location, so the terms add (`Descent/Passes/LocatedNoise.lean`). An outcome
    probability moves by at most this; the trace norm by at most twice this. *)
let lterm : string = "pL * N_L + pT * N_T + pI * N_I"

(** The logical-error term of one gadget's row: its own counts at its formals, and the idle locations of the
    realisation the row is read for. *)
let gadget_lterm (name : string) (params : string list) : string =
  let args = "(" ^ String.concat ", " params ^ ")" in
  "pL * " ^ fname L name ^ args ^ " + pT * " ^ fname T name ^ args ^ " + pI * N_I"

(** The global noise specification, shared by every gadget. `Φ~` is the machine's realisation of one
    instruction whose ideal channel is `Φ`: the ideal step followed by a noise channel `N` at that step's own
    location. An idle location is a noise channel on its own. Each `N` is within `2·p` of the identity in
    trace norm on every state `ρ` (a fault of probability `p` is). `N_L`, `N_T` are the program's step counts,
    from every gadget's count function `NL_g`, `NT_g`; `N_I` is the number of idle locations. *)
let noise_block ?(faults : string list = []) (prog : ast) (gs : (string * string list * ast) list) :
    string list =
  [
    "noise   measure, prepare |Y+>      : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pL·tr(ρ)";
    cont ^ "prepare |T>, prepare |CCZ> : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pT·tr(ρ)";
    cont ^ "idle                       : ||(N - id)(ρ)||_1 <= 2·pI·tr(ρ)";
    cont ^ "frame                      : Φ~ = Φ";
    cont ^ "N_L = " ^ pp (to_expr (render_lin L prog));
    cont ^ "N_T = " ^ pp (to_expr (render_lin T prog));
    cont ^ "N_I = V";
  ]
  @ faults @ count_lines gs

(** The fault-free obligations of a paper program, the noise block's lines after `N_I`. Under independent
    stochastic faults (every location, whatever happened before it, runs its ideal step with probability at
    least `1 - q`, `q` its rate, and otherwise any channel) whose budget `Λ` is at least `Σ q/(1 - q)` over
    the run's locations, the run keeps its fault-free branch: the row's outcome `Pr[ P ] ≥ b`, `b` its source
    bound less its synthesis error, holds as `Pr[ P ] ≥ exp(-Λ) * (b)`
    (`Descent/Passes/LocatedStochastic.lean`, `fault_event_ge`), and the expected number of runs up to the
    first that meets `P` is at most the reciprocal of that bound (`Shor/OrderFinding/RepeatedRuns.lean`,
    `expected_shots_le`). [pr] is `Pr[ P ]`, [b] the bound. *)
let fault_model =
  "faults                     : Φ~ = (1-q)·Φ + q·Ψ at every location, independently, Ψ any channel; Λ >= Σ \
   q/(1-q)"

let fault_lines (pr : string) (b : string) : string list =
  let bound = "exp(-Λ) * (" ^ b ^ ")" in
  [
    cont ^ fault_model;
    cont ^ "success                    : " ^ pr ^ "  ≥  " ^ bound;
    cont ^ "shots                      : <= 1 / (" ^ bound ^ ")";
  ]
