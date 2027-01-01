(* Pinnacle: the lowering of a symbolic body, and the measurements that can start. *)

open Formalrv_compile
module A = Surgery_algebra
open Pinnacle_pauli
open Pinnacle_placement

(* Compatibility adapter: data cells in one contiguous allocation only.
   Symbolic destination indices retain their exact C/M register and become
   explicit helper formals; they are not grounded at an arbitrary record. *)
let lower_measp ~name ~rounds ~logical_base ~physical_base ~blocks family ast =
  if logical_base < 0 then invalid_arg "negative Pinnacle logical allocation base";
  let placement =
    List.init (Gexpr.checked_mul blocks family.Pinnacle.k) (fun logical ->
        { register = Qppm_ast.Q; index = Gexpr.checked_add logical_base logical; logical })
  in
  lower_measp_placed ~name ~rounds ~physical_base ~blocks ~placement family ast

(* A supplied physical-family binding is a caller contract, not a paper layout.
   L4 owns logical-family admission. All k residues receive checked templates;
   physical block addresses, source loops and measured controls stay symbolic. *)
type symbolic_family = { layout : Code_layout.family; physical_base : Gexpr.idx; family : Pinnacle.code }

type symbolic_physical = {
  units : Sysc_ir.unit_ list;
  required : Requires.t;
  checked_template_rows : int;
  measurement_templates : int;
  layout_obligations : string list;
}

let bind_symbolic_call (file : Qppm_ast.qppm_file) = function
  | Qppm_ast.Call (name, args, Qppm_ast.MapId) ->
      let g =
        match Qppm_ast.find_gadget file name with
        | Some g -> g
        | None -> invalid_arg "Pinnacle symbolic call has no source definition"
      in
      if
        List.length args <> List.length g.gparams
        || List.length (List.sort_uniq compare g.gparams) <> List.length g.gparams
      then invalid_arg "Pinnacle symbolic call arity or duplicate parameters";
      let scope = g.gparams @ List.concat_map (Qppm_scope.expr []) args in
      (match Qppm_scope.body scope g.gbody with
      | Some _ -> invalid_arg "Pinnacle symbolic call substitution would capture a source loop binder"
      | None -> ());
      Qppm_ast.map_exprs (Prog.subst_e (List.combine g.gparams args)) g.gbody
  | _ -> invalid_arg "Pinnacle symbolic call requires an explicit identity data map"

let lower_symbolic_data ~name ~rounds ~families ~requires body =
  let open Gexpr in
  let module V = Lower_ir in
  let module S = Sysc_ir in
  if families = [] then invalid_arg "Pinnacle symbolic lowering needs an explicit family binding";
  let layout = List.map (fun f -> f.layout) families in
  let facts = Code_layout.facts_of_requires requires in
  let le a b = Nat_inequality.le ~hyps:facts ~monus:true a b in
  let ambient =
    List.concat_map
      (fun f -> List.concat_map S.expr_vars [ f.layout.lo; f.layout.hi; f.physical_base ])
      families
    @ List.concat_map (fun (a, b) -> S.expr_vars a @ S.expr_vars b) facts
  in
  (match Qppm_scope.body ambient body with
  | Some _ -> invalid_arg "Pinnacle symbolic placement contract would capture a source loop binder"
  | None -> ());
  List.iter
    (fun f ->
      if f.layout.code <> packed_code ~blocks:1 f.family then
        invalid_arg "Pinnacle symbolic family does not match the published checked GB basis";
      if not (le (Lit 0) f.physical_base) then
        invalid_arg "Pinnacle symbolic physical base is not nonnegative";
      if not (le (Add (f.layout.lo, Lit 1)) f.layout.hi) then
        invalid_arg "Pinnacle symbolic requires do not establish a nonempty family")
    families;
  let finish f = Add (f.physical_base, Mul (Lit f.family.n, Code_layout.blocks f.layout)) in
  List.iteri
    (fun i a ->
      List.iteri
        (fun j b ->
          if i < j && not (le (finish a) b.physical_base || le (finish b) a.physical_base) then
            invalid_arg "Pinnacle symbolic physical families may overlap")
        families)
    families;
  (* The library's obligation state is process-global. Keep this component's
     obligations and facts separate from any surrounding compiler invocation. *)
  let saved = (!Code_layout.obligations, !Code_layout.carried, !Code_layout.unreadable, !Code_layout.facts) in
  let selected, layout_obligations =
    Fun.protect
      ~finally:(fun () ->
        let o, c, u, f = saved in
        Code_layout.obligations := o;
        Code_layout.carried := c;
        Code_layout.unreadable := u;
        Code_layout.facts := f)
      (fun () ->
        Code_layout.reset_obligations ();
        Code_layout.facts := [];
        Code_layout.with_facts facts (fun () ->
            Code_layout.validate layout;
            let first = List.hd layout in
            let context =
              {
                (Lowering_context.ctx_of_code ~fam:first.name first.code) with
                q_band = { Lowering_context.fam = first.name; base = first.lo; per_block = first.code.k };
                layout = Some layout;
              }
            in
            let env = Lower_gadget.selection_env context ~gadget:false in
            (Lower_select.select env (Lower_desugar.desugar body), !Code_layout.obligations)))
  in
  let helpers = ref [] and rows = ref 0 and templates = ref 0 in
  let cache = Hashtbl.create 8 in
  let source_band (s : Qppm_ast.csite) =
    if s.creg <> Qppm_ast.C then invalid_arg "Pinnacle symbolic data route needs scoped private M placement";
    S.BS (s.creg, of_gexpr s.cidx)
  in
  let operand = function
    | V.Data (f, None) when f.Qec_ast.lsel = None ->
        let family =
          match List.find_opt (fun b -> b.layout.name = f.lfam) families with
          | Some b -> b
          | None -> invalid_arg "Pinnacle symbolic L4 family is absent"
        in
        (family, f, fold (Add (family.physical_base, Mul (Lit family.family.n, f.patch))))
    | V.Unmapped (message, _) | V.Bad message -> invalid_arg ("Pinnacle symbolic placement: " ^ message)
    | V.Port _ -> invalid_arg "Pinnacle symbolic Anc/engine placement is not supplied"
    | V.Data _ -> invalid_arg "Pinnacle symbolic record-selected factor is not supplied"
  in
  let helper family kind measure =
    let key = (family.layout.name, kind, measure) in
    match Hashtbl.find_opt cache key with
    | Some n -> n
    | None ->
        let n =
          name ^ "_" ^ family.layout.name ^ "_"
          ^ (if measure then "measure" else "frame")
          ^ Qppm_ast.pkind_pretty kind
        in
        let u =
          if not measure then
            { (Expand_ladders.frame_helper family.layout.code kind ~port:false []) with S.uname = n }
          else begin
            let arms =
              List.init family.family.k (fun j ->
                  let arm = n ^ "_" ^ string_of_int j in
                  let t = make family.family (Code.uniform (A.code_pauli kind) [ j ]) in
                  let unit_, checked = measurement ~name:arm ~rounds t in
                  rows := !rows + checked;
                  incr templates;
                  let unit_ =
                    relocate_measurement_idx ~physical_base:(Var "pinnacle_dbase")
                      ~destination:(S.BS (Qppm_ast.C, Var "pinnacle_destination"))
                      unit_
                  in
                  helpers :=
                    !helpers @ [ { unit_ with S.uformals = [ "pinnacle_dbase"; "pinnacle_destination" ] } ];
                  (j, S.Call (arm, [ Var "dbase"; Var "destination" ])))
            in
            {
              S.uname = n;
              uformals = [ "sel"; "dbase"; "destination" ];
              uprogram = false;
              ubody = S.Cases (Var "sel", arms);
            }
          end
        in
        helpers := !helpers @ [ u ];
        Hashtbl.add cache key n;
        n
  in
  let frame fs =
    match fs with
    | [ f ] ->
        let family, f, base = operand f in
        S.Call (helper family f.lkind false, [ f.logical; base ])
    | _ -> invalid_arg "Pinnacle symbolic frame needs one data factor"
  in
  let rec lower = function
    | V.Skip | V.Dead -> S.Skip
    | V.Seq (a, b) ->
        let a = lower a in
        let b = lower b in
        S.seq a b
    | V.For (v, lo, hi, b, _) -> S.For (v, lo, hi, lower b)
    | V.If (e, a, b) ->
        let a = lower a in
        let b = lower b in
        S.Cases (e, [ (0, b); (1, a) ])
    | V.When (s, b) -> S.Guard ([ source_band s ], lower b)
    | V.Leaf (V.Measure { operands = [ f ]; dst; _ }) ->
        let family, f, base = operand f in
        ignore (source_band dst);
        S.Call (helper family f.lkind true, [ f.logical; base; of_gexpr dst.cidx ])
    | V.Leaf (V.Frame fs) -> frame fs
    | V.Leaf (V.CondFrame (s, fs)) -> S.Guard ([ source_band s ], frame fs)
    | V.Stop m | V.Leaf (V.Refused { message = m; _ }) -> invalid_arg ("Pinnacle symbolic source: " ^ m)
    | _ ->
        invalid_arg
          "Pinnacle symbolic route requires single-data Pauli measurements/frames and supported source \
           controls"
  in
  let ubody = lower selected in
  let formals = List.sort_uniq compare (ambient @ Qppm_scope.free [] body) in
  {
    units = !helpers @ [ { S.uname = name; uformals = formals; uprogram = false; ubody } ];
    required = requires;
    checked_template_rows = !rows;
    measurement_templates = !templates;
    layout_obligations;
  }

(* A structural inventory of the entire parsed stage. Each source node is
   visited once, including unreachable declarations and both parameter arms.
   It is not an execution count or a physical compilation. Calls retain their
   actual arguments/maps; no representative trip substitutes for a loop. *)
type measurement_site = {
  owner : string;
  ordinal : int;
  context : string list;
  factors : Qppm_ast.pfactor list;
  destination : Qppm_ast.csite;
  requirements : string list;
}

type call_site = {
  caller : string;
  call_ordinal : int;
  call_context : string list;
  callee : string;
  arguments : Gexpr.gexpr list;
  map : Qppm_ast.map_expr;
}

type measurement_frontier = {
  measurements : measurement_site list;
  calls : call_site list;
  nodes : (string * int) list;
  reachable_units : string list;
  missing_callees : string list;
}

let measurement_frontier (file : Qppm_ast.qppm_file) =
  let open Qppm_ast in
  (match duplicate_gadget file.gadgets with
  | Some name -> invalid_arg ("Pinnacle frontier has duplicate gadget " ^ name)
  | None -> ());
  if List.exists (fun g -> g.gname = "program") file.gadgets then
    invalid_arg "Pinnacle frontier gadget uses reserved report unit name program";
  let measurements = ref [] and calls = ref [] and counts = Hashtbl.create 24 in
  let bump kind = Hashtbl.replace counts kind (1 + Option.value ~default:0 (Hashtbl.find_opt counts kind)) in
  let record s = creg_pretty s.creg ^ "[" ^ Prog.pretty s.cidx ^ "]" in
  let literal e =
    try match Gexpr.fold (Gexpr.of_gexpr e) with Gexpr.Lit n when n >= 0 -> true | _ -> false
    with Gexpr.Refused _ -> false
  in
  let walk owner body =
    let rec go ordinal = function
      | [] -> ()
      | (p, context) :: rest -> (
          let next children = go (ordinal + 1) (children @ rest) in
          let under text child = (child, context @ [ text ]) in
          match p with
          | Nop ->
              bump "Nop";
              next []
          | App (a, b) ->
              bump "App";
              next [ (a, context); (b, context) ]
          | ForRange (v, lo, hi, b) ->
              bump "ForRange";
              next [ under (Pass_ir.loop_head Pass_ir.Asc v lo hi) b ]
          | ForRangeH (v, lo, hi, b) ->
              bump "ForRangeH";
              next [ under (Pass_ir.loop_head Pass_ir.Head v lo hi) b ]
          | ForRangeDown (v, hi, b) ->
              bump "ForRangeDown";
              next [ under (Pass_ir.loop_head Pass_ir.Desc v (Gexpr.Lit 0) hi) b ]
          | Ite (pred, a, b) ->
              bump "Ite";
              next [ under ("if " ^ Prog.pred_of pred) a; under ("else " ^ Prog.pred_of pred) b ]
          | Cond (s, b) ->
              bump "Cond";
              next [ under ("when " ^ record s) b ]
          | CondNot (s, b) ->
              bump "CondNot";
              next [ under ("when !" ^ record s) b ]
          | Embed (e, b) ->
              bump "Embed";
              next [ under ("embed " ^ Prog.pretty e) b ]
          | Call (callee, arguments, map) ->
              bump "Call";
              calls :=
                { caller = owner; call_ordinal = ordinal; call_context = context; callee; arguments; map }
                :: !calls;
              next []
          | MeasP (factors, destination) ->
              bump "MeasP";
              let requirement yes text = if yes then [ text ] else [] in
              let cells =
                List.map
                  (fun f ->
                    (f.reg, try Gexpr.fold (Gexpr.of_gexpr f.qubit) with Gexpr.Refused _ -> f.qubit))
                  factors
              in
              let requirements =
                requirement (List.exists (fun f -> not (literal f.qubit)) factors) "symbolic-logical-operands"
                @ requirement (List.exists (fun f -> f.sel <> None) factors) "record-selected-factors"
                @ requirement
                    (List.length cells <> List.length (List.sort_uniq compare cells))
                    "repeated-source-operand"
                @ requirement (List.exists (fun f -> f.reg = Q) factors) "data-placement-not-supplied"
                @ requirement
                    (List.exists (fun f -> f.reg = Anc) factors)
                    "ancilla-engine-placement-not-supplied"
                @ (try
                     ignore (Gexpr.of_gexpr destination.cidx);
                     []
                   with Gexpr.Refused _ -> [ "record-destination-has-no-index-image" ])
                @ requirement (factors = []) "identity-measurement-not-lowered"
              in
              measurements := { owner; ordinal; context; factors; destination; requirements } :: !measurements;
              next []
          | ParityC _ ->
              bump "ParityC";
              next []
          | Meas _ ->
              bump "Meas";
              next []
          | PrepMagic (YPlus, _) ->
              bump "PrepYPlus";
              next []
          | PrepMagic (TState, _) ->
              bump "PrepT";
              next []
          | PrepMagic (CczState, _) ->
              bump "PrepCCZ";
              next []
          | PrepMagic (AutoCczState, _) ->
              bump "PrepAutoCCZ";
              next []
          | PpmRot _ ->
              bump "PpmRot";
              next []
          | FrameP _ ->
              bump "FrameP";
              next []
          | FrameC _ ->
              bump "FrameC";
              next []
          | Gate _ ->
              bump "Gate";
              next []
          | Rot _ ->
              bump "Rot";
              next [])
    in
    go 0 [ (body, []) ]
  in
  List.iter (fun g -> walk g.gname g.gbody) file.gadgets;
  Option.iter (walk "program") file.prog_body;
  let calls = List.rev !calls in
  let rec closure seen = function
    | [] -> List.sort_uniq compare seen
    | name :: rest when List.mem name seen -> closure seen rest
    | name :: rest ->
        let children = List.filter_map (fun c -> if c.caller = name then Some c.callee else None) calls in
        closure (name :: seen) (children @ rest)
  in
  let reachable_units = closure [] (if file.prog_body = None then [] else [ "program" ]) in
  let missing_callees =
    List.filter (fun name -> name <> "program" && find_gadget file name = None) reachable_units
  in
  {
    measurements = List.rev !measurements;
    calls;
    nodes = Hashtbl.fold (fun k n acc -> (k, n) :: acc) counts [] |> List.sort compare;
    reachable_units;
    missing_callees;
  }
