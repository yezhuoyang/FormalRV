(* One statement of a stage as logical operations (Operation_trace). *)

open Gexpr
open Qec_ast
open Logical_operation
open Trace_state

(* A window or a family merge measures its products at once, so no two of them may share an operand. *)
let operands_once (refuse : unit -> unit) : operand -> unit =
  let seen = Hashtbl.create 64 in
  fun operand ->
    if Hashtbl.mem seen operand then refuse ();
    Hashtbl.replace seen operand ()

(* the trips of a family's binder, from [lo] on *)
let family_trips env (lo, hi) : int list =
  let a = need "a family bound" env lo in
  let b = need "a family bound" env hi in
  List.init (max 0 (b - a)) (fun i -> a + i)

(* a merge's outcome is the last two bits of its record band *)
let merge_outcome env (m : merged_blk) =
  let hi = need "a merge's record band" env m.mout.hi in
  (hi - 2, hi)

(* `merge P * PROD j .. if MASK`: one measurement, each member under the letter `X if MASK at j` *)
let family_merge (t : t) ~conds env (factors : ltarget) (m : merged_blk) (fan : fan) : unit =
  if fan.frec <> None then unsupported "a family merge selected by records";
  let outcome = merge_outcome env m in
  let trips = family_trips env (fan.flo, fan.fhi) in
  let outer = List.remove_assoc fan.fbinder env in
  let members =
    List.map
      (fun j ->
        let at = (fan.fbinder, Lit j) :: outer in
        let x, role = operand t at fan.ffactor in
        (x, role ^ " if " ^ text at fan.fmask))
      trips
  in
  let all = List.map (operand t env) factors @ members in
  let once = operands_once (fun () -> unsupported "a family merge names an operand twice") in
  List.iter (fun (o, _) -> once o) all;
  t.seam <- Some (measure t ~conds "measure" all [ outcome ])

(* whether the product acts on labels alone that the code's declared symmetry leaves out *)
let on_idle_labels (t : t) ops : bool =
  let idle_label = idle_label ~residual:t.residual in
  ops <> []
  && List.for_all
       (fun (o, _) ->
         match o with
         | OData (f, _, l) | OOuter (f, _, l) -> idle_label f l
         | OFresh (c, _, l) -> idle_label (areg_pretty ALogical) l || Hashtbl.mem t.idle_creation c)
       ops

(* A window: its product j is bit j of its outcome band. *)
let window (t : t) ~conds env ~(out : band) ~name ~products ~family : unit =
  t.windows <- t.windows + 1;
  let lo = need "a window's outcome band" env out.lo in
  let members =
    match family with
    | None -> []
    | Some (v, flo, fhi, product) ->
        List.map (fun j -> ((v, Lit j) :: env, product)) (family_trips env (flo, fhi))
  in
  let once = operands_once (fun () -> unsupported "window `%s`: two of its products share an operand" name) in
  List.iteri
    (fun j (env, factors) ->
      let ops, under = product t env factors in
      List.iter (fun (o, _) -> once o) ops;
      let idle = on_idle_labels t ops in
      t.products <- t.products + 1;
      ignore (measure ~idle t ~conds:(conds @ under) "measure" ops [ (lo + j, lo + j + 1) ]))
    (List.map (fun factors -> (env, factors)) products @ members)

let selective_merge (t : t) ~conds env selectors first second : unit =
  let o = fresh_outcome t [] in
  t.seam <- Some o;
  let side which =
    List.map (fun f ->
        let x, letter = operand t env f in
        (x, which ^ letter))
  in
  emit ~outcome:o t ~conds "selective merge"
    (side "first " first @ side "second " second)
    (List.map (read t env) selectors)

(* A parity of source cells is a classical operation with an outcome of its own: it acts on its record band, and
   its mask and what its selectors read over its range are part of what it is. Over a literal range every cell it
   reads is a read; over a symbolic one (a word width left a formal) the range and the selectors are in its name,
   and the unit must not store into the source register (checked after the walk), so no store can have moved
   across it. *)
let record_parity (t : t) ~conds env (v, n, mask, selectors, (b : band)) : unit =
  let lo, hi = band_of "a parity's band" env b in
  let inner = List.remove_assoc v env in
  let text = text inner in
  if List.exists (function SelSrc _ -> false | _ -> true) selectors then
    unsupported "a record parity over records";
  let o = fresh_outcome t [ (lo, hi) ] in
  let written = [ (OOuter ("c", lo, hi - lo), "written") ] in
  match lit_of env n with
  | Some count ->
      let reads =
        List.concat (List.init count (fun i -> List.map (read t ((v, Lit i) :: inner)) selectors))
      in
      emit ~outcome:o t ~conds ("parity " ^ text mask) written reads
  | None ->
      t.open_parities <- t.open_parities + 1;
      let cell = function
        | SelSrc (r, i) -> Printf.sprintf "%s[%s]" (Qppm_ast.creg_pretty r) (text i)
        | _ -> ""
      in
      emit ~outcome:o t ~conds
        (Printf.sprintf "parity over %s < %s of %s and %s" v (text n)
           (String.concat " " (List.map cell selectors))
           (text mask))
        written []

let stmt (t : t) ~(conds : conditions) env (s : stmt) : unit =
  match s with
  | Alloc _ | PrepPlus _ | Request _ | Release | Decode _ | Extract _ | Split _ | ExtractSurgery _
  | SplitSurgery _ ->
      ()
  | MergeOp (factors, Some m) -> (
      match m.mfan with
      | Some fan -> family_merge t ~conds env factors m fan
      | None ->
          let outcome = merge_outcome env m in
          let ops, under = product t env factors in
          t.seam <- Some (measure t ~conds:(conds @ under) "measure" ops [ outcome ]))
  | MergeOp (_, None) -> unsupported "a merge without its block"
  | Surgery x -> window t ~conds env ~out:x.sout ~name:x.wname ~products:x.products ~family:x.pfam
  | Magic (k, n, Some b) ->
      create_blocks t ~conds env
        (Printf.sprintf "%d %s" (need "a magic count" env n) (Qec_print.magic_pretty k))
        b
  | Magic (_, _, None) -> unsupported "a magic state without a destination"
  | PrepState (p, (PFresh b | PFreshOf (_, b))) -> prepare_blocks t ~conds env (Qec_print.pstate_pretty p) b
  | PrepState (p, PLogical f) ->
      emit t ~conds ("prepare " ^ Qec_print.pstate_pretty p) [ (fst (operand t env f), "reset") ] []
  | Frame factors -> emit t ~conds "frame" (List.map (operand t env) factors) []
  | CondFrame (selectors, factors) ->
      emit t ~conds "frame" (List.map (operand t env) factors) (List.map (read t env) selectors)
  | CondMerge (selectors, first, second) -> selective_merge t ~conds env selectors first second
  | MeasLogical (f, b) ->
      let band = band_of "a readout band" env b in
      ignore (measure t ~conds "read out" [ operand t env f ] [ band ])
  | StoreSrc (r, i, sel) ->
      t.stores <- t.stores + 1;
      emit ~writes:(cell t env r i) t ~conds "store" [] [ read t env sel ]
  | ParityRec (v, n, mask, selectors, b) -> record_parity t ~conds env (v, n, mask, selectors, b)
  | PpmRot _ -> unsupported "a rotation"
  | Transversal _ | TransversalFan _ -> unsupported "a transversal gate"
  | CatMeasure _ -> unsupported "a cat-state measurement"
  | CliffordFrame _ -> unsupported "a run-time Clifford frame"
  | MergeBatch _ -> unsupported "a merge batch"
