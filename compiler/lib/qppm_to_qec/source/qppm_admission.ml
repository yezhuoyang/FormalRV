open Qppm_ast
open Gexpr

exception Refused of string

let refuse fmt = Printf.ksprintf (fun s -> raise (Refused s)) fmt

type named = Named of qppm_file
type scoped = Scoped of qppm_file
type analyzed = { input : scoped; writes : Qppm_effects.table }
type selected = { analysis : analyzed; code : Code.block }

let unique what names =
  let rec walk seen = function
    | [] -> ()
    | name :: rest ->
        if List.mem name seen then refuse "duplicate %s `%s`" what name;
        walk (name :: seen) rest
  in
  walk [] names

(* Public AST callers bypass the text parser. Check every source identifier,
   including free occurrences, before generated rv_* bindings enter a scope. *)
let check_reserved_names (f : qppm_file) : unit =
  let name s =
    if String.length s >= 3 && String.sub s 0 3 = "rv_" then
      refuse
        "source identifier `%s` uses the reserved compiler prefix rv_; free occurrences can capture \
         generated call/loop bindings"
        s
  in
  let rec expr = function
    | Var s -> name s
    | Lit _ -> ()
    | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) ->
        expr a;
        expr b
    | Arr (s, e) | TableMax (s, e) ->
        name s;
        expr e
    | IfLt (a, b, x, y) -> List.iter expr [ a; b; x; y ]
    | RecBand (a, b, c) -> List.iter expr [ a; b; c ]
    | Sum (v, hi, body) ->
        name v;
        expr hi;
        expr body
  in
  let pred = function
    | PIsZero e | PNonzero e -> expr e
    | PTestBit (a, b) ->
        expr a;
        expr b
  in
  let factors = List.iter (fun f -> List.iter expr (Qppm_scope.of_factor f)) in
  let rec body = function
    | Nop -> ()
    | App (a, b) ->
        body a;
        body b
    | ForRange (v, lo, hi, b) | ForRangeH (v, lo, hi, b) ->
        name v;
        expr lo;
        expr hi;
        body b
    | ForRangeDown (v, hi, b) ->
        name v;
        expr hi;
        body b
    | Ite (p, a, b) ->
        pred p;
        body a;
        body b
    | Cond (s, b) ->
        expr s.cidx;
        body b
    | CondNot (s, b) ->
        expr s.cidx;
        body b
    | Embed (e, b) ->
        expr e;
        body b
    | Call (nm, args, mp) -> (
        name nm;
        List.iter expr args;
        match mp with MapId -> () | MapShift e -> expr e)
    | MeasP (fs, s) ->
        factors fs;
        expr s.cidx
    | ParityC (v, n, src, p, dst) ->
        name v;
        expr n;
        expr src.cidx;
        pred p;
        expr dst.cidx
    | Meas (q, c) ->
        expr q;
        expr c
    | PrepMagic (_, e) -> expr e
    | PpmRot r ->
        factors r.paxis;
        List.iter expr [ r.pexp; r.pmagic; r.anc_lo; r.anc_hi; r.c_lo; r.c_hi ]
    | FrameP fs | FrameC fs -> factors fs
    | Gate (GateX e) -> expr e
    | Gate (GateCX (a, b)) ->
        expr a;
        expr b
    | Gate (GateCCX (a, b, c)) -> List.iter expr [ a; b; c ]
    | Rot r ->
        expr r.rexp;
        factors r.raxis
  in
  List.iter name f.params;
  List.iter
    (fun (g : Qppm_ast.gadget) ->
      name g.gname;
      List.iter name g.gparams;
      body g.gbody)
    f.gadgets;
  Option.iter expr f.prog_qubits;
  Option.iter expr f.prog_bits;
  Option.iter body f.prog_body;
  Option.iter (List.iter (fun (s, _) -> name s)) f.witness_decl

(* A wire of the program's body that is outside `program[q: W]` at every size (`Register_range`).
   A gadget declares no register, so its wires are judged by the VM. *)
let check_wires (f : qppm_file) : unit =
  let within width =
    let rec body loops shift p =
      let wire q =
        let index = Register_range.folded (Add (shift, q)) in
        if Register_range.outside (List.rev loops) width index then
          refuse "wire `%s` of the program is outside its declared register of %s" (Prog.pretty index)
            (Prog.pretty width)
      in
      let factors = List.iter (fun (f : pfactor) -> if f.reg = Q then wire f.qubit) in
      let loop binder first stop = body (Register_range.loop binder first stop :: loops) shift in
      match p with
      | Nop | Call _ | PrepMagic _ | ParityC _ -> ()
      | App (a, b) ->
          body loops shift a;
          body loops shift b
      | ForRange (v, lo, hi, b) | ForRangeH (v, lo, hi, b) -> loop v lo hi b
      | ForRangeDown (v, hi, b) -> loop v (Lit 0) hi b
      | Ite (p, a, b) ->
          let read = match p with PIsZero e | PNonzero e -> [ e ] | PTestBit (a, b) -> [ a; b ] in
          let arm = body (Register_range.under_branch read loops) shift in
          arm a;
          arm b
      | Cond (_, b) | CondNot (_, b) -> body loops shift b
      | Embed (e, b) -> body loops (Add (e, shift)) b
      | MeasP (axis, _) | FrameP axis | FrameC axis -> factors axis
      | PpmRot r -> factors r.paxis
      | Rot r -> factors r.raxis
      | Meas (q, _) | Gate (GateX q) -> wire q
      | Gate (GateCX (a, b)) -> List.iter wire [ a; b ]
      | Gate (GateCCX (a, b, c)) -> List.iter wire [ a; b; c ]
    in
    Option.iter (body [] (Lit 0)) f.prog_body
  in
  Option.iter (fun width -> within (Register_range.folded width)) f.prog_qubits

let check_names f =
  unique "program parameter" f.params;
  unique "code declaration" (List.map (fun (c : Code.block) -> String.lowercase_ascii c.name) f.codes_decl);
  unique "gadget declaration" (List.map (fun g -> g.gname) f.gadgets);
  List.iter (fun g -> unique ("formal in gadget `" ^ g.gname ^ "`") g.gparams) f.gadgets;
  check_reserved_names f;
  check_wires f;
  Named f

let normalize (Named source) =
  (match Qppm_call_scope.check source with
  | None -> ()
  | Some conflict ->
      refuse
        "call scope: %s calls `%s`, whose implicit scalar `%s` can be captured by a caller local; pass this \
         dependency as an explicit callee argument before system lowering"
        conflict.caller conflict.callee conflict.scalar);
  let source = Qppm_hygiene.normalize source in
  (match Qppm_scope.check source with
  | None -> ()
  | Some binder -> refuse "automatic renaming left a shadowed loop binder `%s`" binder);
  Scoped source

let analyze (Scoped source as input) = { input; writes = Qppm_effects.infer source.gadgets }
let prepare source = analyze (normalize (check_names source))
let source { input = Scoped source; _ } = source
let effects analysis = analysis.writes
let declared analysis = List.map (fun g -> g.gname) (source analysis).gadgets

(* Bind the full signed code to its source before any resource sizing. The API's
   explicit code remains available for sources with no selection header. *)
let select code analysis =
  let input = source analysis in
  (match input.code_decl with
  | None -> ()
  | Some (name, distance) ->
      let expected =
        try Code.resolve ~declared:input.codes_decl name distance with Failure why -> refuse "%s" why
      in
      (* declared transversal gates are additions to the code, certified on their own
          (`Sysc_transversal`), so they take no part in the match *)
      if { code with Code.tgates = [] } <> { expected with Code.tgates = [] } then
        refuse
          "supplied code `%s` differs from source-selected `%s`; use its complete declared checks and \
           logical representatives"
          code.Code.name name);
  { analysis; code }

let selected_source selected = selected.analysis
let selected_code selected = selected.code
