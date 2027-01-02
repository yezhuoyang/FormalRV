(* L1: every helper of a listing, and a route before every two-qubit gate of the other units. *)

open Gexpr
module S = Sys_ast
module M = Sysc_machine
open Listing_walk
open Round_helper_check
open Fan_helper_check

(* A check limited to the named units (`only`), for a replay of one unit; and its time per
   unit under SYSC_PROFILE=1 (units over 1 s), on stderr. *)
let selected (only : string list option) (name : string) : bool =
  match only with None -> true | Some l -> List.mem name l

let prof (what : string) (name : string) (f : unit -> 'a) : 'a =
  if Sys.getenv_opt "SYSC_PROFILE" <> Some "1" then f ()
  else begin
    let t0 = Unix.gettimeofday () in
    let r = f () in
    let dt = Unix.gettimeofday () -. t0 in
    if dt >= 1.0 then Printf.eprintf "[sysc]   %s %-22s %8.2f s\n%!" what name dt;
    r
  end

(* L1 *)

type templates = { round_checks : int; alternatives : int; fan_calls : int }

let templates ?only ?(local_rounds = false) ~(machine : M.t) ~(code : Code.block) (f : S.sys_file) : templates
    =
  Hashtbl.reset fan_cells;
  List.fold_left
    (fun acc (g : S.gadget) ->
      let body () = Sys_census.gadget_body_for_export ~gadgets:f.S.gadgets g in
      if not (selected only g.S.gname) then acc
      else
        prof "L1" g.S.gname @@ fun () ->
        if Expand_env.is_round_helper g.S.gname then
          { acc with round_checks = acc.round_checks + check_round ~local_rounds machine code g (body ()) }
        else if Expand_env.is_dispatch_helper g.S.gname then
          { acc with alternatives = acc.alternatives + check_dispatch machine code g (body ()) }
        else acc)
    { round_checks = 0; alternatives = 0; fan_calls = 0 }
    f.S.gadgets
  |> fun acc ->
  (* the callers of the fan helpers, once every helper is checked *)
  if Hashtbl.length fan_cells = 0 then acc
  else
    let calls =
      List.fold_left
        (fun n (g : S.gadget) ->
          if (not (selected only g.S.gname)) || Expand_env.is_local_helper g.S.gname then n
          else n + check_fan_callers g.S.gname (Sys_census.gadget_body_for_export ~gadgets:f.S.gadgets g))
        0 f.S.gadgets
    in
    let calls = if selected only "program" then calls + check_fan_callers "program" f.S.body else calls in
    { acc with fan_calls = calls }

(* L1r: a route before every two-qubit gate of the other units

   In every unit that is not a compiler helper (the helpers' bodies are walked above), every
   two-qubit gate has, in its own scope (a unit's body, a loop body, a guard body or a dispatch
   arm: routes never cross into or out of one, design 4.4), a route over both its operands that
   is complete when the gate starts: `start(route) + route latency <= start(gate)` for every
   valuation (`Sysc_prove`).  A round helper's patch-local exemption (`local-rounds`) never
   applies here.  Which route licenses a gate, and that nothing invalidates it in between, is
   C4's judgement on the VSC; K6 carries the VSC's operations and C6 their per-qubit order to the
   listing.  This check reads the listing alone, so a route a later pass dropped is seen here. *)
let routes_present ~(machine : M.t) (f : S.sys_file) : int =
  let latency = Lit machine.M.route_ns in
  let checked = ref 0 in
  let unit_ name (body : S.prog) =
    let proved a b =
      (match Exact_forms.lit_diff a b with Some d -> d >= 0 | None -> false) || Sysc_prove.geq a b
    in
    (* does route site s cover the gate operand (reg, index)? *)
    let covers (s : S.site) (q : qubit) =
      reg_name name s.S.sreg = q.reg
      &&
      match s.S.shi with
      | None ->
          Exact_forms.lit_diff s.S.sidx q.index = Some 0
          || (proved s.S.sidx q.index && proved q.index s.S.sidx)
      | Some h -> proved q.index s.S.sidx && proved h q.index
    in
    let rec scope (p : S.prog) =
      let ops = ref [] in
      let rec collect = function
        | S.Skip | S.Call _ -> ()
        | S.Seq (a, b) ->
            collect a;
            collect b
        | S.Op o -> ops := o :: !ops
        | S.ForRange (_, _, _, _, b) | S.Guard (_, b) | S.GuardNot (_, b) -> scope b
        | S.Case (_, arms) -> List.iter (fun (_, b) -> scope b) arms
      in
      collect p;
      let routes = List.filter (fun (o : S.op) -> o.S.kind = S.Route) !ops in
      List.iter
        (fun (o : S.op) ->
          match o.S.kind with
          | S.Gate2q g ->
              let qs = site_qubits name o.S.sites in
              if
                not
                  (List.exists
                     (fun (r : S.op) ->
                       List.for_all (fun q -> List.exists (fun s -> covers s q) r.S.sites) qs
                       && proved o.S.at (fold (Add (r.S.at, latency))))
                     routes)
              then
                refusal "%s: %s %s at %s ns has no completed route over both operands in its scope" name g
                  (String.concat ", " (List.map (fun q -> q.reg ^ "[" ^ pp q.index ^ "]") qs))
                  (pp o.S.at);
              incr checked
          | _ -> ())
        !ops
    in
    scope body
  in
  List.iter
    (fun (g : S.gadget) ->
      if not (Expand_env.is_local_helper g.S.gname) then
        unit_ g.S.gname (Sys_census.gadget_body_for_export ~gadgets:f.S.gadgets g))
    f.S.gadgets;
  unit_ "program" f.S.body;
  !checked
