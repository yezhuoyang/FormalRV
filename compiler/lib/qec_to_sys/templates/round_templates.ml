(* C2, round helpers: one round measures every declared check. *)

open Gexpr
open Sysc_ir
open Fragment_simulation

(* Round helpers *)

(* `contact-rounds`: a variant's body less its contacts, which must be its first operations, exactly the
   registry's (each from cat qubit kbase + j onto site i), with no other operation on a cat qubit: then each
   contact precedes every operation of a check on its qubit, as in the trip before the move *)
let contact_offset (q : qubit) (base : string) : int option =
  match q with
  | QD e | QP e -> (
      match
        try Some (Linear_facts.fsub (Linear_bounds.form_of e) (Linear_bounds.form_of (Var base)))
        with _ -> None
      with
      | Some ([], k) -> Some k
      | _ -> None)
  | _ -> None

let without_contacts (u : unit_) (contacts : (string * int * int) list) : prog =
  let on_cat q = match q with QP _ -> contact_offset q "kbase" <> None | _ -> false in
  let rec lead acc = function
    | Op (G2 (g, (QP _ as k), q)) :: rest when on_cat k -> (
        match (contact_offset k "kbase", contact_offset q "dbase") with
        | Some j, Some i -> lead ((g, i, j) :: acc) rest
        | _ -> mismatch "%s: a contact does not reach a site of the block" u.uname)
    | rest -> (List.rev acc, rest)
  in
  let found, rest = lead [] (Sysc_ir.items u.ubody) in
  if found <> contacts then
    mismatch "%s: its first operations are not its %d contacts" u.uname (List.length contacts);
  let rec stray = function
    | Op (G1 (_, q)) | Op (Meas (_, q, _)) -> on_cat q
    | Op (G2 (_, a, b)) -> on_cat a || on_cat b
    | Seq (a, b) -> stray a || stray b
    | For (_, _, _, b) | Guard (_, b) | GuardNot (_, b) -> stray b
    | Cases (_, arms) -> List.exists (fun (_, b) -> stray b) arms
    | _ -> false
  in
  if List.exists stray rest then
    mismatch
      "%s: a contact after a check's operation: a contact must come before every operation of the round"
      u.uname;
  seq_all rest

let rec check_helper (code : Code.block) (u : unit_) : int =
  match Hashtbl.find_opt Expand_env.contact_variants u.uname with
  | Some (base, contacts) -> check_helper code { u with uname = base; ubody = without_contacts u contacts }
  | None ->
      (* A phase's round helper (`surfaceRound__<phase>`) is matched against exactly that phase's
     checks, in declared order: its check j is the phase's j-th declared check. *)
      let port = match Expand_env.round_helper_kind u.uname with Some (p, _) -> p | None -> false in
      let checks = Expand_env.helper_checks code u.uname in
      let items = Sysc_ir.items in
      let body = items u.ubody in
      let defs = List.filter_map (function Def (a, _, _) -> Some a | _ -> None) body in
      let n_defs = List.length defs in
      (* a round whose checks are not each an ancilla's definition followed by its own operations:
     two definitions in a row (`route-rounds`: every ancilla first; `heavy-route`: the light
     checks' ancillas and operations, then the heavy checks' ancillas and theirs) *)
      let grouped =
        let rec adjacent = function
          | Def _ :: Def _ :: _ -> true
          | _ :: rest -> adjacent rest
          | [] -> false
        in
        n_defs > 1 && adjacent body
      in
      let chunks =
        if not grouped then
          List.fold_left
            (fun acc it ->
              match (it, acc) with
              | Def _, _ -> [ it ] :: acc
              | _, c :: rest -> (c @ [ it ]) :: rest
              | _, [] -> mismatch "%s: an operation before any check ancilla" u.uname)
            [] body
          |> List.rev
        else begin
          (* `route-rounds`: every ancilla first, then the operations (`heavy-route`: in two such
         blocks).  Each operation acts on exactly one check ancilla, defined before it, and is
         returned to that check; the grouped round equals the checks one after another, in
         the order of their definitions, when every qubit sees its operations in the checks'
         order (the two circuits then have one dependency graph). *)
          let rank = Hashtbl.create ((2 * n_defs) + 1) in
          List.iteri
            (fun i a ->
              if Hashtbl.mem rank a then mismatch "%s: ancilla `%s` defined twice" u.uname a;
              Hashtbl.replace rank a i)
            defs;
          let per = Array.make n_defs [] in
          let last = Hashtbl.create 1024 in
          let defined = Hashtbl.create ((2 * n_defs) + 1) in
          List.iteri
            (fun pos it ->
              match it with
              | Def (a, _, _) -> Hashtbl.replace defined a ()
              | Op o ->
                  let qs =
                    match o with
                    | G1 (_, x) | Meas (_, x, _) -> [ x ]
                    | G2 (_, x, y) -> [ x; y ]
                    | _ ->
                        mismatch "%s: operation %d of a grouped round is not a gate or measurement" u.uname
                          pos
                  in
                  let owners =
                    List.sort_uniq compare
                      (List.filter_map
                         (function
                           | QG (a, _) ->
                               if (not (Hashtbl.mem defined a)) && Hashtbl.mem rank a then
                                 mismatch "%s: operation %d uses the check ancilla `%s` before its definition"
                                   u.uname pos a;
                               Some
                                 (match Hashtbl.find_opt rank a with
                                 | Some r -> r
                                 | None -> mismatch "%s: `%s` is not a check ancilla of the round" u.uname a)
                           | _ -> None)
                         qs)
                  in
                  let r =
                    match owners with
                    | [ r ] -> r
                    | _ ->
                        mismatch "%s: operation %d of a grouped round must act on one check ancilla" u.uname
                          pos
                  in
                  (* the Pauli the operation applies to each of its qubits ('O': not a Pauli
               action); operations of one Pauli on a qubit commute, so only operations of
               different ones must keep the checks' order *)
                  let cls =
                    match o with
                    | G2 ("CNOT", _, _) -> [ 'Z'; 'X' ]
                    | G2 ("CY", _, _) -> [ 'Z'; 'Y' ]
                    | G2 ("CZ", _, _) -> [ 'Z'; 'Z' ]
                    | _ -> List.map (fun _ -> 'O') qs
                  in
                  List.iter2
                    (fun q c ->
                      let k = raw_key [] q in
                      List.iter
                        (fun c' ->
                          if c' <> c || c = 'O' then
                            match Hashtbl.find_opt last (k, c') with
                            | Some r' when r' > r ->
                                mismatch "%s: qubit %s sees check %d after check %d" u.uname k r r'
                            | _ -> ())
                        [ 'X'; 'Y'; 'Z'; 'O' ];
                      Hashtbl.replace last (k, c)
                        (max r (Option.value ~default:r (Hashtbl.find_opt last (k, c)))))
                    qs cls;
                  per.(r) <- it :: per.(r)
              | _ -> mismatch "%s: item %d of a grouped round is not an operation" u.uname pos)
            body;
          List.mapi
            (fun r a ->
              List.nth (List.filter (function Def (b, _, _) -> b = a | _ -> false) body) 0
              :: List.rev per.(r))
            defs
        end
      in
      if List.length chunks <> List.length checks then
        mismatch "%s: %d checks emitted for %d declared" u.uname (List.length chunks) (List.length checks);
      let is_data k = String.length k > 2 && (String.sub k 0 2 = "d:" || String.sub k 0 2 = "p:") in
      (* A check is identified by the one outcome it writes, not by its position (a round may be
     emitted in any order, `colour-rounds`); every declared check must be written exactly once. *)
      let n = List.length checks in
      let seen = Array.make n false in
      let index = Hashtbl.create ((2 * n) + 1) in
      List.iter
        (fun j -> Hashtbl.replace index ("syndrome:" ^ Polynomial_forms.canon_key (Lit j)) j)
        (List.init n Fun.id);
      List.iteri
        (fun pos chunk ->
          let sim = simulate ~key:raw_key ~is_data (unroll [] (seq_all chunk)) in
          let j, out =
            match List.of_seq (Hashtbl.to_seq sim.outs) with
            | [ (k, o) ] ->
                let j =
                  match Hashtbl.find_opt index k with
                  | Some j -> j
                  | None ->
                      mismatch "%s: emitted check %d writes %s, not a declared syndrome bit" u.uname pos k
                in
                if seen.(j) then mismatch "%s: check %d is emitted twice" u.uname j;
                seen.(j) <- true;
                (j, o)
            | _ -> mismatch "%s: emitted check %d must write exactly one syndrome bit" u.uname pos
          in
          let h = List.nth checks j in
          let site i =
            (if port then "p:" else "d:") ^ Polynomial_forms.canon_key (Add (Var "dbase", Lit i))
          in
          if List.length sim.data <> List.length h.Code.sites then
            mismatch "%s: check %d touches %d data qubits, its row has weight %d" u.uname j
              (List.length sim.data) (List.length h.Code.sites);
          against
            ~what:(Printf.sprintf "%s check %d (%s)" u.uname j (Code.oper_pretty h))
            sim
            (List.map (fun (i, p) -> (site i, p)) h.Code.sites)
            h.Code.negative out)
        chunks;
      List.length chunks
