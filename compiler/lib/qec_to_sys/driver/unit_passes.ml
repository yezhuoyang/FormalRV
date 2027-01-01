(* The rewrites of the expanded units between C2 and P4, in the order [apply] gives; all but the first are optional. *)

open Gexpr
open Sysc_ir
open Stage_trace
open Compile_job

let on_bodies (rewrite : prog -> prog) (units : unit_ list) : unit_ list =
  List.map (fun (u : unit_) -> { u with ubody = rewrite u.ubody }) units

(* [rewrite] a unit under its carried preconditions *)
let under_requires (rewrite : unit_ -> unit_) (u : unit_) : unit_ =
  match Hashtbl.find_opt Expand_env.unit_requires u.uname with
  | None -> rewrite u
  | Some r ->
      let ge, ne = Linear_bounds.facts_of_requires r in
      Presence_split.split_pre := Linear_bounds.ge_pairs r;
      Fun.protect
        ~finally:(fun () -> Presence_split.split_pre := [])
        (fun () -> Linear_bounds.with_facts ~ge ~ne (fun () -> rewrite u))

(* presences the carried preconditions decide (always on; Unit_rewrites.decide_presences): the
   body is the same program at every call, where the precondition holds *)
let decide_presences (units : unit_ list) : unit_ list =
  List.map
    (fun (u : unit_) ->
      if not (Hashtbl.mem Expand_env.unit_requires u.uname) then u
      else
        under_requires
          (fun u ->
            {
              u with
              ubody =
                Unit_rewrites.monus_bounds
                  (Unit_rewrites.map_idx_prog (fun x -> Unit_rewrites.decide_presences x) u.ubody);
            })
          u)
    units

(* `cat-gates`: the controls of product measurements and the merge qubits in the conjugate basis,
   so that a unit holds CNOT gates, X and Z readouts and preparations of |0> and |+> only
   (Sysc_cat_gates; after C2, which checked the units as P2 wrote them) *)
let cat_gates (job : t) (units : unit_ list) : unit_ list =
  (* `cat-rotations-outside`: the item gadgets of a rotation's Clifford+T word (`synthItem..`) hold
     Hadamard, S and Y-controlled gates, which a cat qubit does not have and the pass cannot
     rewrite.  With the option they stay as P2 wrote them and are counted; the listing's census
     (`gate_alphabet --cat`) then reports their gates outside the alphabet.  Without it such a
     unit refuses the compile.  On a block with several logical qubits an item's factor is a call
     of its row's ladder (Sysc_cat_gates.left_as_written): an item that calls a Z ladder is
     rewritten with it, and a Y ladder only kept items call stays as written with them, its
     contract printed over every arm (Derived_contract.every_arm). *)
  let is_item = Expand_env.has_prefix "synthItem" in
  let items, ladders =
    if not (has job "cat-rotations-outside") then ([], [])
    else Sysc_cat_gates.left_as_written ~item:is_item (List.map (fun (u : unit_) -> (u.uname, u.ubody)) units)
  in
  Derived_contract.every_arm := ladders;
  let units =
    List.map
      (fun (u : unit_) ->
        if List.mem u.uname items || List.mem u.uname ladders then u
        else
          try { u with ubody = Sysc_cat_gates.apply u.uname u.ubody }
          with Sysc_cat_gates.Not_cat m -> refuse "cat-gates refused: %s" m)
      units
  in
  if items <> [] then
    Printf.eprintf
      "[sysc] cat-rotations-outside: %d rotation item gadgets left as written, outside a cat qubit's \
       operations%s\n\
       %!"
      (List.length items)
      (if ladders = [] then "" else Printf.sprintf ", with %d Y ladders they call" (List.length ladders));
  Printf.eprintf
    "[sysc] cat-gates: %d product measurements with their control in the conjugate basis, %d merge groups \
     conjugated, %d Hadamards kept as preparations of |+> on fresh qubits%s\n\
     %!"
    !Sysc_cat_gates.windows !Sysc_cat_gates.conjugated !Sysc_cat_gates.plus_preparations
    (if !Sysc_cat_gates.dispatched = 0 then ""
     else Printf.sprintf ", %d Z ladders with their alternatives conjugated" !Sysc_cat_gates.dispatched);
  units

(* `record-cases`: a guard and the negated guard on one band, one after the other, as a record case
   (Sysc_record_cases) *)
let record_cases (units : unit_ list) : unit_ list =
  let units = on_bodies Sysc_record_cases.apply units in
  Printf.eprintf "[sysc] record-cases: %d guard pairs as record cases\n%!" !Sysc_record_cases.count;
  units

(* `table-cert`: a word of a bounded table written bit by bit runs its set bits only, from the table's set-bit
   certificate the point gives (Sysc_table_cert; Pinnacle F22) *)
let table_cert (units : unit_ list) : unit_ list =
  let scalars = Option.value ~default:[] !Parameter_point.point in
  if
    Sysc_table_cert.configure ~scalars ~tables:!Parameter_point.point_tables
      ~texts:!Parameter_point.point_texts
    = []
  then refuse "table-cert: the point gives no set-bit certificate (TcertBase, TcertWidth, Tpop, Tpos)";
  let env = List.map (fun (k, v) -> (k, Gexpr.Lit v)) scalars in
  let value e = match Gexpr.fold (Gexpr.subst_env env e) with Gexpr.Lit n -> Some n | _ -> None in
  let units = on_bodies (Sysc_table_cert.apply ~value) units in
  Printf.eprintf "[sysc] table-cert: %d bit nests run their certified set bits, %d left as they were\n%!"
    !Sysc_table_cert.rewritten !Sysc_table_cert.left;
  units

(* `table-slots`: a table bit's if/else in R1's presence form (Unit_rewrites.table_presences), before P5
   reserves and P6 schedules it *)
let table_slots (units : unit_ list) : unit_ list =
  Unit_rewrites.table_slots := 0;
  let units = timed "opt table-slots" (fun () -> on_bodies Unit_rewrites.table_presences units) in
  Printf.eprintf "[sysc] table-slots: %d loops on a table bit in presence form\n%!" !Unit_rewrites.table_slots;
  units

(* `split-parities`: a parity too wide for the classical link in steps that fit (Split_parities) *)
let split_parities ({ machine; _ } : t) (units : unit_ list) : unit_ list =
  Split_parities.count := 0;
  let reads = Split_parities.reads machine in
  let units = on_bodies (Split_parities.apply ~reads) units in
  Printf.eprintf "[sysc] split-parities: %d parities in steps of at most %d records\n%!" !Split_parities.count
    reads;
  units

(* `presence-split`: loops cut at a presence's breakpoint, under the unit's carried preconditions
   (after unroll-small: a one-trip binder is substituted first, so the presence reads the
   outer index) *)
let presence_split (units : unit_ list) : unit_ list =
  let units =
    timed "opt presence-split" (fun () ->
        List.map (under_requires (fun u -> { u with ubody = Presence_split.presence_split u.ubody })) units)
  in
  Printf.eprintf
    "[sysc] presence-split: %d loops cut, %d cuts not taken (the second proof or the work census disagreed)\n\
     %!"
    !Presence_split.presence_splits
    !Presence_split.presence_split_refused;
  units

(* a unit of this list by name, its formals and its body *)
let callee (units : unit_ list) name =
  Option.map
    (fun (u : unit_) -> (u.uformals, u.ubody))
    (List.find_opt (fun (u : unit_) -> u.uname = name) units)

(* `distance-loops`: a nest whose inner trips call word walks at the distance to the outer index is cut
   so that the distance is the inner index, and a far trip's call of an empty walk is written
   at the walk's first empty index (after presence-split; the walks are units of this list) *)
let distance_loops (units : unit_ list) : unit_ list =
  let cut (u : unit_) =
    let before = !Distance_split.distance_cuts + !Distance_split.depth_cuts in
    let body = Distance_split.distance_loops (callee units) u.ubody in
    if !Distance_split.distance_cuts + !Distance_split.depth_cuts > before then
      Distance_split.distance_units := u.uname :: !Distance_split.distance_units;
    { u with ubody = body }
  in
  let units = timed "opt distance-loops" (fun () -> List.map (under_requires cut) units) in
  Printf.eprintf
    "[sysc] distance-loops: %d nests cut, %d loops cut at the depth their walks are empty, %d calls of an \
     empty walk written at its first empty index, %d cuts not taken (a proof or the work census disagreed)\n\
     %!"
    !Distance_split.distance_cuts !Distance_split.depth_cuts !Distance_split.distance_empty_calls
    (!Distance_split.distance_refused + !Distance_split.depth_refused);
  units

(* `call-ranges`: a loop of one call printed as ranges of its index (after distance-loops, which
   gives a callee the forms the ranges separate).  The points are found at the parameter
   point, in a unit whose formals have one value each over its call sites; they decide the
   cost only (Range_split.cut_ranges prints the same program for any points) *)
let call_ranges (units : unit_ list) : unit_ list =
  Range_split.range_cuts := 0;
  Range_split.range_refused := 0;
  let units =
    timed "opt call-ranges" (fun () ->
        let params =
          match !Parameter_point.point with
          | Some p -> p
          | None -> refuse "`call-ranges` chooses its ranges at one parameter point: give the point (--point)"
        in
        let callee = callee units in
        (* a unit's formals at the point: the program's are the point; a gadget's are known when
       it is called at one place, a statement of its caller's body outside any loop or
       `case`, with arguments that have numbers there *)
        (* a name's number in an environment; a cell `t[k]` of one of the compiler's own tables *)
        let lookup (env : (string * int) list) (x : string) : int =
          match List.assoc_opt x env with
          | Some v -> v
          | None -> (
              match String.index_opt x '[' with
              | Some i when x.[String.length x - 1] = ']' ->
                  let t = String.sub x 0 i
                  and k = int_of_string (String.sub x (i + 1) (String.length x - i - 2)) in
                  (Hashtbl.find Sys_ast.listing_tables t).(k)
              | _ -> raise Not_found)
        in
        let rec numbers (u : unit_) (depth : int) : (string * int) list option =
          if u.uprogram then Some params
          else if depth > 8 then None
          else begin
            let sites =
              List.concat_map
                (fun (c : unit_) ->
                  let top =
                    List.filter_map
                      (function Call (g, args) when g = u.uname -> Some args | _ -> None)
                      (items c.ubody)
                  in
                  let all =
                    fold_prog (fun n -> function Call (g, _) when g = u.uname -> n + 1 | _ -> n) 0 c.ubody
                  in
                  if all = 0 then []
                  else if all = List.length top then List.map (fun a -> Some (c, a)) top
                  else [ None ])
                units
            in
            match sites with
            | [ Some (c, args) ] when List.length args = List.length u.uformals ->
                (* a formal whose argument has no number there (an address that reads a group)
               is left without one; a formal hides a parameter of its name *)
                Option.map
                  (fun env ->
                    let known =
                      List.concat
                        (List.map2
                           (fun f a ->
                             match idx_eval (lookup env) a with v -> [ (f, v) ] | exception _ -> [])
                           u.uformals args)
                    in
                    known @ List.filter (fun (k, _) -> not (List.mem k u.uformals)) params)
                  (numbers c (depth + 1))
            | _ -> None
          end
        in
        List.map
          (fun (u : unit_) ->
            let callees = !Distance_split.distance_units in
            if
              not
                (List.exists
                   (function For (_, Lit _, _, Call (g, _)) -> List.mem g callees | _ -> false)
                   (items u.ubody))
            then u
            else
              match numbers u 0 with
              | None -> u
              | Some env ->
                  let lookup = lookup env in
                  let points v lo hi body =
                    let ps = Range_split.regime_points callee lookup v lo hi body in
                    if Sys.getenv_opt "SYSC_SPLIT_TRACE" <> None then
                      Printf.eprintf "[ranges] %s, loop %s from %d: %d points%s\n%!" u.uname v lo
                        (List.length ps)
                        (if ps = [] then "" else ": " ^ String.concat "," (List.map string_of_int ps));
                    ps
                  in
                  { u with ubody = Range_split.call_ranges ~callees points u.ubody })
          units)
  in
  Printf.eprintf
    "[sysc] call-ranges: %d loops printed as ranges, %d not (an order proof or the work census disagreed)\n%!"
    !Range_split.range_cuts !Range_split.range_refused;
  units

let apply (job : t) (units : unit_ list) : unit_ list =
  let optional name pass units = if has job name then pass units else units in
  if has job "scaled-presences" && not (has job "presence-split") then
    refuse "scaled-presences extends presence-split; name both";
  Presence_split.presence_splits := 0;
  Presence_split.presence_split_refused := 0;
  Presence_split.scaled_presences := has job "scaled-presences";
  (* a one-trip binder is substituted before a presence is cut, so the presence reads the outer index *)
  let unroll =
    if has job "unroll-small" then Some Unit_rewrites.unroll_small
    else if has job "empty-ranges" then Some Unit_rewrites.settled_loops
    else None
  in
  units |> decide_presences
  |> optional "cat-gates" (cat_gates job)
  |> optional "record-cases" record_cases |> optional "table-cert" table_cert
  |> optional "table-slots" table_slots (* before P5 reserves and P6 schedules a table's bit *)
  |> optional "peel-first" (fun units ->
         timed "opt peel-first" (fun () -> on_bodies Sysc_opt.peel_first units))
  |> optional "split-parities" (split_parities job)
  |> (fun units ->
  match unroll with
  | Some unroll -> timed "opt unroll-small" (fun () -> on_bodies unroll units)
  | None -> units)
  |> optional "presence-split" presence_split
  |> optional "distance-loops" distance_loops (* gives a callee the forms the ranges separate *)
  |> optional "call-ranges" call_ranges
