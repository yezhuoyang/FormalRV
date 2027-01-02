(* P2 expand, the round helpers: one round of every declared check of a block, as a gadget. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_checks

(* The round helper: one round of every declared check on the block at `dbase`
   (in `data`, or in `ancilla` for a logical-ancilla block), check ancilla j at
   `abase + j`, outcome j at `syndrome[cbase + j]`.  Built frame-local: the
   printer adds `abase` and `cbase` (Sys_census.extraction_body_for_export).
   With a check phase, one round of that phase's checks only: check j of the phase
   (declared check lo + j) at `abase + j`, its outcome at `syndrome[cbase + j]`. *)
let round_helper ?(phase : string option) (code : Code.block) ~(port : bool) : unit_ =
  let name = round_helper_name ?code:(code_tag code) ~port phase in
  let checks = Code.phase_checks code phase in
  let safe = Array.of_list (Hook_safe.ladders code checks) in
  let stabs = Array.map fst safe in
  let size = Array.length stabs in
  let split j = if snd safe.(j) then Some 2 else None in
  let order = if !colour_rounds then colour_order ~checks code else List.init size Fun.id in
  let dq i =
    let e = fold (Add (Var "dbase", Lit i)) in
    if port then QP e else QD e
  in
  let group j = "c" ^ string_of_int j in
  let circuits =
    Array.mapi
      (fun j h -> Check_circuit.of_check ~anc:(QG (group j, Lit 0)) ~dq ~out:(BA (Syn, Lit j, Lit 1)) h)
      stabs
  in
  (* the checks [order] together: every check qubit prepared, the ladders' gates, every check qubit read *)
  let round order gates =
    List.map (fun j -> Def (group j, Lit 1, GPhys)) order
    @ List.concat_map (fun j -> circuits.(j).Check_circuit.prep) order
    @ gates
    @ List.concat_map (fun j -> circuits.(j).Check_circuit.read) order
  in
  let in_turn order = round order (List.concat_map (fun j -> Check_circuit.gates circuits.(j)) order) in
  let by_steps given rows =
    let order, gates =
      Layered_round.place ~split (Layered_round.orders stabs ~given rows) (fun j -> circuits.(j).ladder)
    in
    round order gates
  in
  let grouped = !route_rounds && match !round_room name with Some r -> r >= size | None -> true in
  let heavy, light = List.partition (fun j -> List.length stabs.(j).Code.sites > heavy_weight) order in
  (* `heavy-route`: the heavy checks' qubits fit one route *)
  let heavy_fit () =
    let qubits = List.sort_uniq compare (List.concat_map (fun j -> Code.support stabs.(j)) heavy) in
    heavy <> [] && List.length qubits + List.length heavy <= !route_capacity
  in
  let body =
    if not grouped then List.concat_map (fun j -> in_turn [ j ]) order
    else if not !layered_rounds then in_turn order
    else if code.Code.n + size <= !route_capacity then by_steps order (List.init size Fun.id)
    else if !heavy_route && heavy_fit () then in_turn light @ by_steps heavy heavy
    else in_turn order
  in
  { uname = name; uformals = [ "dbase"; "abase"; "cbase" ]; ubody = seq_all body; uprogram = false }

(* The round helper a name denotes: its register, its code (multi-code files; else [default]) and
   its phase. *)
let rec round_helper_named (default : Code.block) (name : string) : unit_ =
  match Hashtbl.find_opt contact_variants name with
  | Some (base, contacts) ->
      (* the base round with its contacts first *)
      let u = round_helper_named default base in
      let port = match round_helper_info base with Some k -> k.hport | None -> false in
      let dq i =
        let e = fold (Add (Var "dbase", Lit i)) in
        if port then QP e else QD e
      in
      let ops =
        List.map (fun (g, i, j) -> Op (G2 (g, QP (fold (Add (Var "kbase", Lit j))), dq i))) contacts
      in
      { u with uname = name; uformals = u.uformals @ [ "kbase" ]; ubody = seq_all (ops @ [ u.ubody ]) }
  | None -> (
      match round_helper_info name with
      | Some k ->
          let u = round_helper ?phase:k.hphase (helper_code default name) ~port:k.hport in
          if u.uname <> name then refuse "`%s` names no round helper of this file's codes" name;
          u
      | None -> refuse "`%s` is not a round helper" name)

(* The variant of round helper [base] with [contacts], registered *)
let contact_variant (base : string) (contacts : (string * int * int) list) : string =
  let rec name k =
    let n =
      Printf.sprintf "%s__ct%07x%s" base
        (Hashtbl.hash (base, contacts) land 0xfffffff)
        (if k = 0 then "" else string_of_int k)
    in
    match Hashtbl.find_opt contact_variants n with
    | Some (b, c) when b = base && c = contacts -> n
    | Some _ -> name (k + 1)
    | None ->
        Hashtbl.replace contact_variants n (base, contacts);
        n
  in
  name 0

(* The qubits a program names, and whether it reaches others this does not read (a call, a magic state,
   a route). *)
let prog_qubits (p : prog) : qubit list * bool =
  let qs = ref [] and opaque = ref false in
  let rec go = function
    | Skip -> ()
    | Op (G1 (_, q)) | Op (Meas (_, q, _)) -> qs := q :: !qs
    | Op (G2 (_, a, b)) -> qs := a :: b :: !qs
    | Op (Frame (_, sites)) | Op (Rotate (_, _, _, _, _, sites)) ->
        List.iter (fun (q, _) -> qs := q :: !qs) sites
    | Op (Premise (_, q, _)) -> qs := List.rev_append q !qs
    | Op (Magic _) | Op (Route _) -> opaque := true
    | Op _ -> ()
    | Seq (a, b) ->
        go a;
        go b
    | For (_, _, _, b) | Guard (_, b) | GuardNot (_, b) -> go b
    | Cases (_, arms) -> List.iter (fun (_, b) -> go b) arms
    | Call _ | Def _ | IDef _ -> opaque := true
  in
  go p;
  (!qs, !opaque)

(* `contact-rounds`, on a fused trip [rest] (the product check without the cat's preparation) and
   [rounds] (the blocks' rounds): each contact of [rest] with a block whose round [rounds] calls at
   its top level moves into that call's variant.  Returns (pre, rounds', post): [pre] the rest's
   statements that touch a block (the members' contacts), [post] those that touch none (the root's
   read-out, the cat's reads), which commute with the rounds; None when nothing moves or a
   statement's order cannot be kept. *)
let contact_trip (e : env) ~(rest : prog) ~(rounds : prog) : (prog * prog * prog) option =
  if not !contact_rounds then None
  else
    let calls =
      List.filter_map
        (function
          | Call (h, [ db; _; _ ]) when is_round_helper h && not (Hashtbl.mem contact_variants h) ->
              let port = match round_helper_info h with Some k -> k.hport | None -> false in
              Some (h, db, port, (helper_code e.code h).Code.n)
          | _ -> None)
        (items rounds)
    in
    (* a qubit's address as a round call names its block: data[x], or a port group's element *)
    let address = function
      | QD x -> Some (false, x)
      | QP x -> Some (true, x)
      | QG (g, x) -> Some (true, fold (Add (Var (base_var g), x)))
      | QA _ -> None
    in
    let diff x db =
      try Some (Linear_facts.fsub (Linear_bounds.form_of x) (Linear_bounds.form_of db)) with _ -> None
    in
    let site_of q =
      match address q with
      | Some (port, x) ->
          List.find_map
            (fun (h, db, p, n) ->
              if p <> port then None
              else match diff x db with Some ([], i) when i >= 0 && i < n -> Some (h, i) | _ -> None)
            calls
      | None -> None
    in
    (* may a qubit lie in a block a round of [rounds] names: provably inside one, or not provably outside *)
    let may_touch q =
      match (q, address q) with
      | QG (g, _), Some (_, x) ->
          List.exists
            (fun (_, db, p, n) ->
              p
              &&
              match diff x db with
              | Some ([], i) -> i >= 0 && i < n
              | Some _ -> List.mem (base_var g) (expr_vars db)
              | None -> true)
            calls
      | (QD _ | QP _), Some (port, x) ->
          List.exists
            (fun (_, db, p, n) ->
              p = port && match diff x db with Some ([], i) -> i >= 0 && i < n | _ -> true)
            calls
      | _ -> false
    in
    let contact = function
      | Op (G2 ((("CNOT" | "CZ" | "CY") as g), (QG (cg, ci) as k), q)) when site_of k = None ->
          Option.map (fun (h, i) -> (h, (g, i, cg, ci))) (site_of q)
      | _ -> None
    in
    let its = items rest in
    let moved = List.filter_map contact its in
    if moved = [] then None
    else
      let others = List.filter (fun it -> contact it = None) its in
      (* the statements that reach a block a round names, then those that do not: their order is kept *)
      let touches it =
        let qs, opaque = prog_qubits it in
        opaque || List.exists may_touch qs
      in
      let rec split pre = function
        | it :: rest when touches it -> split (it :: pre) rest
        | rest -> (List.rev pre, rest)
      in
      let pre, post = split [] others in
      if List.exists touches post then None
      else
        (* a statement of [pre] that may reach a moved call's block: nothing moves *)
        let moved_calls = List.sort_uniq compare (List.map fst moved) in
        let clash it =
          let qs, _ = prog_qubits it in
          List.exists
            (fun q ->
              match address q with
              | Some (port, x) ->
                  List.exists
                    (fun (h, db, p, n) ->
                      List.mem h moved_calls && p = port
                      &&
                      match diff x db with
                      | Some ([], i) -> i >= 0 && i < n
                      | Some (_, _) -> (
                          match q with QG (g, _) -> List.mem (base_var g) (expr_vars db) | _ -> true)
                      | None -> true)
                    calls
              | None -> false)
            qs
        in
        if List.exists clash pre then None
        else
          (* per call: one cat group, offsets from the least *)
          let per =
            List.map
              (fun h ->
                let cs = List.filter_map (fun (h', c) -> if h' = h then Some c else None) moved in
                let groups = List.sort_uniq compare (List.map (fun (_, _, cg, _) -> cg) cs) in
                match (groups, cs) with
                | [ cg ], (_, _, _, c0) :: _ ->
                    let off c = match diff c c0 with Some ([], k) -> Some k | _ -> None in
                    let offs =
                      List.map (fun (g, i, _, ci) -> Option.map (fun k -> (g, i, k, ci)) (off ci)) cs
                    in
                    if List.mem None offs then None
                    else
                      let offs = List.map Option.get offs in
                      let lo = List.fold_left (fun m (_, _, k, _) -> min m k) max_int offs in
                      let _, _, _, cmin = List.find (fun (_, _, k, _) -> k = lo) offs in
                      let contacts = List.map (fun (g, i, k, _) -> (g, i, k - lo)) offs in
                      if
                        List.length (List.sort_uniq compare (List.map (fun (_, _, j) -> j) contacts))
                        <> List.length contacts
                      then None
                      else Some (h, (contacts, fold (Add (Var (base_var cg), cmin))))
                | _ -> None)
              moved_calls
          in
          if List.mem None per then None
          else
            let per = List.map Option.get per in
            let rounds' =
              seq_all
                (List.map
                   (function
                     | Call (h, [ db; ab; cb ]) as c when List.mem_assoc h per -> (
                         match List.assoc_opt h per with
                         | Some (contacts, kbase) ->
                             let v = contact_variant h contacts in
                             if not (List.mem v e.helpers) then e.helpers <- e.helpers @ [ v ];
                             Call (v, [ db; ab; cb; kbase ])
                         | None -> c)
                     | it -> it)
                   (items rounds))
            in
            Some (seq_all pre, rounds', seq_all post)

let use_helper (e : env) (name : string) =
  if not (List.mem name e.helpers) then e.helpers <- e.helpers @ [ name ]
