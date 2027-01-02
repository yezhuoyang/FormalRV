(* A negated guard (`when !c[k]:`) is a guard.  Each random program here is taken twice, with its guards plain and
   with every one of them negated: the scope check, the renaming of shadowed names, the rewrites and the lowering
   must do the same to both. *)
open Formalrv_compile
open Gexpr
open Qppm_ast

let fail fmt = Printf.ksprintf (fun s -> failwith ("negated guards: " ^ s)) fmt
let rng = Random.State.make [| 20270102 |]
let below n = Random.State.int rng n
let pick l = List.nth l (below (List.length l))

(* Few names, so that loops, formals and parameters often share one. *)
let index scope =
  match below 3 with 0 -> Lit (below 4) | 1 -> Var (pick scope) | _ -> Add (Var (pick scope), Lit (below 3))

let data scope kind = { reg = Q; kind; qubit = index scope; sel = None }
let record scope = { creg = C; cidx = index scope }

let leaf scope =
  match below 5 with
  | 0 | 1 -> FrameP [ data scope (pick [ X; Z ]) ]
  | 2 | 3 -> MeasP ([ data scope (pick [ X; Y; Z ]) ], record scope)
  | _ -> Call (pick [ "g"; "h" ], [ index scope ], pick [ MapId; MapId; MapShift (Lit (below 2)) ])

let rec body ~calls scope depth =
  match if depth = 0 then 0 else below 8 with
  | 0 | 1 -> ( match leaf scope with Call _ when not calls -> Nop | p -> p)
  | 2 | 3 | 4 -> App (body ~calls scope (depth - 1), body ~calls scope (depth - 1))
  | 5 -> Cond (record scope, body ~calls scope (depth - 1))
  | 6 -> Ite (PNonzero (index scope), body ~calls scope (depth - 1), body ~calls scope (depth - 1))
  | _ ->
      let v = pick [ "i"; "j"; "n" ] in
      let hi = pick [ Lit (1 + below 3); Var (pick scope) ] in
      let inside = body ~calls (v :: scope) (depth - 1) in
      if below 3 = 0 then ForRangeDown (v, hi, inside) else ForRange (v, Lit (below 2), hi, inside)

let program () =
  let gadget name ~calls formal =
    { gname = name; gparams = [ formal ]; gbody = body ~calls [ formal; "n" ] 3 }
  in
  {
    params = [ "n" ];
    gadgets =
      [ gadget "g" ~calls:false (pick [ "a"; "n"; "j" ]); gadget "h" ~calls:false (pick [ "a"; "n" ]) ];
    prog_qubits = Some (Lit 12);
    prog_bits = Some (Lit 12);
    prog_body = Some (body ~calls:true [ "n" ] 5);
    code_decl = None;
    codes_decl = [];
    witness_decl = None;
  }

let rec negated_body = function Cond (s, b) -> CondNot (s, negated_body b) | p -> map_bodies negated_body p

let negated (f : qppm_file) =
  {
    f with
    gadgets = List.map (fun g -> { g with gbody = negated_body g.gbody }) f.gadgets;
    prog_body = Option.map negated_body f.prog_body;
  }

let result f x = match f x with r -> Ok r | exception e -> Error (Printexc.to_string e)
let plain_text = Str.global_replace (Str.regexp_string "\xc2\xac") ""
let code = Code.rotated_surface 3

let lowered f =
  let r = Qec_lowering.compile_with Qec_lowering.Chain code f in
  plain_text
    (String.concat "\n"
       (List.map (fun (u, m) -> u ^ ": " ^ m) r.Rules1.refusals @ [ Qec_print.render r.Rules1.file ]))

let rewrites =
  [
    ("renaming", Qppm_hygiene.normalize);
    ( "grids",
      fun f ->
        Grid_layers.counter := 0;
        fst (Grid_layers.apply f) );
    ("loops from zero", fun f -> fst (Loops_from_zero.apply f));
  ]

let bodies f = List.map (fun g -> g.gbody) f.gadgets @ Option.to_list f.prog_body
let has_guard f = List.exists (exists (function Cond _ -> true | _ -> false)) (bodies f)
let shown f = String.concat "\n" (List.concat_map (Ppmc.render_body 0) (bodies f))

let () =
  let guarded = ref 0 and shadowing = ref 0 and renamed = ref 0 in
  for _ = 1 to 20_000 do
    let plain = program () in
    let other = negated plain in
    let clash = Qppm_scope.check plain in
    if Qppm_scope.check other <> clash then fail "the scope check differs on\n%s" (shown plain);
    if has_guard plain then incr guarded;
    if clash <> None then incr shadowing;
    List.iter
      (fun (name, rewrite) ->
        let here = result rewrite plain in
        if result rewrite other <> Result.map negated here then fail "%s: differs on\n%s" name (shown plain);
        if name = "renaming" && here <> Ok plain then incr renamed)
      rewrites
  done;
  let accepted = ref 0 in
  for _ = 1 to 400 do
    let plain = program () in
    let here = result lowered plain in
    if result lowered (negated plain) <> here then fail "the lowering differs on\n%s" (shown plain);
    if Result.is_ok here then incr accepted
  done;
  Printf.printf
    "negated guards: 20000 programs, %d with a guard, %d with a shadowed name, %d renamed; %d of 400 lowered\n"
    !guarded !shadowing !renamed !accepted
