(* The rewrites that copy gadgets and unroll loops change no statement: random programs run the same statements, with
   the same indices in the same order, before and after each of them (`Statements`).  Half of the programs use a few
   names again and again: a loop hides another loop or a formal, a formal hides a parameter. *)
open Formalrv_compile
open Gexpr
open Qppm_ast

let rng = Random.State.make [| 20270103 |]
let below n = Random.State.int rng n
let pick l = List.nth l (below (List.length l))

let rec index scope depth =
  let sub () = index scope (depth - 1) in
  match if depth = 0 then below 3 else below 12 with
  | 0 -> Lit (below 6)
  | 1 | 2 -> Var (pick scope)
  | 3 | 4 -> Add (sub (), sub ())
  | 5 -> Mul (Lit (1 + below 4), sub ())
  | 6 | 7 -> Mod (sub (), Lit (pick [ 2; 2; 3; 4; 1; 9 ]))
  | 8 -> Sub (sub (), sub ())
  | 9 -> Div (sub (), Lit (1 + below 3))
  | 10 -> Sub (Lit (10 + below 10), sub ())
  | _ -> IfLt (sub (), sub (), sub (), sub ())

let expr scope = index scope (below 3)
let small scope = Mod (expr scope, Lit 7)
let bound scope = match below 4 with 0 | 1 -> Lit (below 7) | 2 -> Var (pick scope) | _ -> small scope
let record scope = { creg = pick [ C; M ]; cidx = expr scope }
let selected_by scope = if below 6 = 0 then Some (record scope) else None
let data scope = { reg = Q; kind = pick [ X; Z ]; qubit = expr scope; sel = selected_by scope }
let anc scope = { reg = Anc; kind = Z; qubit = expr scope; sel = None }

let test scope =
  match below 3 with
  | 0 -> PIsZero (expr scope)
  | 1 -> PNonzero (expr scope)
  | _ -> PTestBit (expr scope, small scope)

let placement scope = if below 5 = 0 then MapShift (small scope) else MapId

(* [callees]: names and numbers of formals; `r` calls itself, its first argument being how deep *)
let leaf callees scope =
  match if callees = [] then below 4 else below 9 with
  | 0 -> FrameP [ data scope ]
  | 1 -> MeasP ([ data scope; anc scope ], record scope)
  | 2 -> Gate (GateCX (expr scope, expr scope))
  | 3 -> Meas (expr scope, expr scope)
  | _ ->
      let name, formals = pick callees in
      let args = List.init formals (fun i -> if name = "r" && i = 0 then small scope else expr scope) in
      Call (name, args, placement scope)

let params = [ "n"; "base" ]
let few_names = [ "a"; "b"; "n"; "base"; "i" ]
let hiding = ref false
let loops = ref 0

(* the variable of a loop: its own, or one of a few *)
let variable () =
  incr loops;
  if !hiding then pick few_names else Printf.sprintf "i%d" !loops

let rec distinct n names =
  if n = 0 then []
  else
    let x = pick names in
    x :: distinct (n - 1) (List.filter (( <> ) x) names)

(* a loop over a product that a surgery window may take, and a fan-out *)
let window scope v =
  let qubit = Add (pick [ Lit 0; Mul (Lit 4, expr scope); expr scope ], Var v) in
  let product = MeasP ([ { (data scope) with qubit }; anc scope ], { creg = M; cidx = Var v }) in
  let hi = pick [ Lit 4; Lit 8; Lit 6; Var (pick scope) ] in
  if below 2 = 0 then ForRange (v, Lit 0, hi, product) else ForRangeDown (v, hi, product)

let fan_out scope v =
  let gate = Gate (GateCX (expr scope, Add (Var v, expr scope))) in
  ForRange (v, Lit 0, bound scope, Ite (test (v :: scope), gate, Nop))

let rec body callees scope depth =
  let inside scope = body callees scope (depth - 1) in
  match if depth = 0 then 0 else below 12 with
  | 0 | 1 -> leaf callees scope
  | 2 | 3 | 4 -> App (inside scope, inside scope)
  | 5 -> if below 2 = 0 then Cond (record scope, inside scope) else CondNot (record scope, inside scope)
  | 6 -> Ite (test scope, inside scope, if below 3 = 0 then Nop else inside scope)
  | 7 -> Embed (small scope, inside scope)
  | 8 -> window scope (variable ())
  | 9 -> fan_out scope (variable ())
  | _ -> (
      let v = variable () in
      match below 4 with
      | 0 -> ForRangeDown (v, bound scope, inside (v :: scope))
      | 1 -> ForRangeH (v, Lit (below 2), bound scope, inside (v :: scope))
      | _ -> ForRange (v, bound scope, bound scope, inside (v :: scope)))

(* `r(d, x)` calls itself twice at d - 1 *)
let recursive =
  let call = Call ("r", [ Sub (Var "d", Lit 1); Add (Var "x", Lit 2) ], MapId) in
  let measure = MeasP ([ data [ "x" ] ], { creg = C; cidx = Var "d" }) in
  {
    gname = "r";
    gparams = [ "d"; "x" ];
    gbody = Ite (PNonzero (Var "d"), seq_all [ call; measure; call ], FrameP [ data [ "x"; "n" ] ]);
  }

(* gadgets that call those before them, and a program that calls all of them *)
let program ~recursion =
  loops := 0;
  let gadget gadgets i =
    let callees = List.map (fun g -> (g.gname, List.length g.gparams)) gadgets in
    let gparams = distinct (1 + below 3) (if !hiding then few_names else [ "a"; "b"; "c" ]) in
    { gname = Printf.sprintf "g%d" i; gparams; gbody = body callees (gparams @ params) (2 + below 3) }
    :: gadgets
  in
  let gadgets =
    List.fold_left gadget (if recursion then [ recursive ] else []) (List.init (1 + below 4) Fun.id)
  in
  let callees = List.map (fun g -> (g.gname, List.length g.gparams)) gadgets in
  {
    params;
    gadgets;
    prog_qubits = Some (Lit 500);
    prog_bits = Some (Lit 500);
    prog_body = Some (body callees params (2 + below 3));
    code_decl = None;
    codes_decl = [];
    witness_decl = None;
  }

let point = [ ("n", 3); ("base", 5) ]
let points = [ point; [ ("n", 0); ("base", 2) ]; [ ("n", 4); ("base", 1) ]; [ ("n", 1); ("base", 0) ] ]

type rewrite = {
  name : string;
  options : Optional_passes.t list;
  at_point : bool;  (** the result is the program at [point] alone *)
  recursion : bool;  (** it ends on a gadget that calls itself *)
  run : qppm_file -> qppm_file;
}

let rewrites =
  let everywhere ?(recursion = true) name options run = { name; options; at_point = false; recursion; run } in
  let at_point ?(recursion = true) name options run = { name; options; at_point = true; recursion; run } in
  let residues f = fst (Split_residues.apply f) in
  let at_numbers f = fst (Qppm_specialize.apply ~bindings:point f) in
  Optional_passes.
    [
      everywhere ~recursion:false "split-residues" [ split_residues ] residues;
      everywhere ~recursion:false "clone-by-value"
        [ split_residues; clone_by_value; literal_choices ]
        residues;
      at_point ~recursion:false "window-copies" [ window_copies; clone_fan_widths ] residues;
      everywhere "split-conditions, loops" [ split_conditions ] (fun f ->
          fst (Split_conditions.unroll_residues f));
      everywhere "split-conditions" [ split_conditions ] (fun f -> fst (Split_conditions.apply f));
      at_point "rank-copies" [ rank_copies ] (fun f -> fst (Rank_copies.apply f));
      at_point "shape-copies" [ shape_copies ] (fun f -> fst (Shape_copies.apply f));
      everywhere "distinct variables" [] Qppm_hygiene.distinct_variables;
      everywhere "distinct names" [] Qppm_hygiene.normalize;
      everywhere "loops-from-zero" [ loops_from_zero ] (fun f -> fst (Loops_from_zero.apply f));
      everywhere "root-inline" [ root_inline ] (fun f -> fst (Root_inline.apply f));
      everywhere "constants in calls" [] (fun f -> fst (Qppm_specialize.apply ~calls_only:true f));
      at_point "specialize" [] at_numbers;
      at_point "written-out" [ written_out ] (fun f ->
          Option.value ~default:f (Written_out.apply (at_numbers f)));
    ]

let selected (r : rewrite) f =
  let set b = List.iter (fun (o : Optional_passes.t) -> o.cell := b) r.options in
  set true;
  Fun.protect ~finally:(fun () -> set false) (fun () -> r.run f)

let () =
  Residue_copies.point := point;
  Residue_copies.orbits := Some { Surgery_windows.k = 4; ell = 4; nfree = 1 };
  Rank_copies.point := point;
  Shape_copies.point := point;
  let changed = Hashtbl.create 16 in
  for i = 1 to 2_000 do
    let recursion = i mod 4 = 0 in
    hiding := i mod 2 = 1;
    let written = program ~recursion in
    let statements = List.map (fun params -> (params, Statements.run ~params written)) points in
    (* the rewrites take a program in which no loop hides a name (`Prepare`) *)
    let source = Qppm_hygiene.distinct_variables written in
    let check r =
      match selected r (if r.name = "distinct variables" then written else source) with
      | exception (Gexpr.Refused _ | Residue_copies.Refused _ | Qppm_specialize.Refused _) -> ()
      | rewritten ->
          if rewritten <> written then Table_lists.add changed r.name ();
          List.iter
            (fun (params, before) ->
              if ((not r.at_point) || params == point) && Statements.run ~params rewritten <> before then
                failwith (Printf.sprintf "kept statements: %s changes program %d" r.name i))
            statements
    in
    (* a call that a loop could capture is refused *)
    if Qppm_call_scope.check written = None then
      List.iter (fun r -> if r.recursion || not recursion then check r) rewrites
  done;
  List.iter
    (fun r ->
      let n = List.length (Table_lists.find changed r.name) in
      if n < 100 then failwith (Printf.sprintf "kept statements: %s rewrote only %d programs" r.name n);
      Printf.printf "kept statements: %s rewrote %d programs, each to the same statements\n" r.name n)
    rewrites
