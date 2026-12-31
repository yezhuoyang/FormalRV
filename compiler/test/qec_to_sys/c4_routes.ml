(* C4's route rule (Sysc_check.syscalls): a two-qubit gate needs a live route over both operands; a
   route ends when a later route shares a qubit with it, when a request or release (or a magic
   workspace) names a group of one of its qubits, and at a loop, guard, case or call boundary.
   Sysc_check keeps the live routes indexed by qubit key and group; this test compares it, on
   random programs, with the rule read directly: the live routes as a list, each a list of keys.
   Both must accept the same programs and refuse the others with the same message. *)
open Formalrv_compile
open Sysc_ir

let fails = ref 0

(* the rule as written: live groups, live routes as key lists *)
let reference (u : unit_) : (unit, string) result =
  let where = u.uname in
  let key = Sysc_syscall.qubit_key in
  let exception V of string in
  let violation fmt = Printf.ksprintf (fun s -> raise (V s)) fmt in
  let kinds = fold_prog (fun acc -> function Def (g, _, k) -> (g, k) :: acc | _ -> acc) [] u.ubody in
  let kind g =
    match List.assoc_opt g kinds with
    | Some k -> k
    | None -> violation "%s: group `%s` is used but never defined" where g
  in
  let is_live live = function QG (g, _) -> List.mem g live | _ -> true in
  let need live what q =
    if not (is_live live q) then
      violation "%s: %s uses %s, which is not between its request and its release" where what (qubit_pretty q)
  in
  let kill routes gs =
    List.filter
      (fun r ->
        not
          (List.exists
             (fun k ->
               List.exists
                 (fun g ->
                   String.length k > String.length g && String.sub k 0 (String.length g + 1) = g ^ ":")
                 gs)
             r))
      routes
  in
  let kill_keys routes ks = List.filter (fun r -> not (List.exists (fun k -> List.mem k ks) r)) routes in
  let rec go (live, routes) p =
    match p with
    | Skip | Def _ | IDef _ -> (live, routes)
    | Seq _ -> List.fold_left go (live, routes) (items p)
    | For (_, _, _, b) | Guard (_, b) ->
        let live', _ = go (live, []) b in
        if List.sort compare live' <> List.sort compare live then
          violation "%s: a loop or guard body changes the live groups (entry {%s}, exit {%s})" where
            (String.concat "," live) (String.concat "," live');
        (live, [])
    | Op (Req g) ->
        if kind g <> GPhys then violation "%s: request of non-physical group `%s`" where g;
        if List.mem g live then violation "%s: group `%s` requested twice" where g;
        (g :: live, kill routes [ g ])
    | Op (Rel g) ->
        if not (List.mem g live) then violation "%s: release of `%s`, which is not live" where g;
        (List.filter (( <> ) g) live, kill routes [ g ])
    | Op (Route qs) ->
        if List.length qs < 2 then violation "%s: a route names fewer than two qubits" where;
        List.iter (need live "a route") qs;
        let ks = List.map key qs in
        (live, ks :: kill_keys routes ks)
    | Op (G2 (g, a, b)) ->
        need live g a;
        need live g b;
        let ka = key a and kb = key b in
        if ka = kb then violation "%s: %s acts on one qubit twice" where g;
        if not (List.exists (fun r -> List.mem ka r && List.mem kb r) routes) then
          violation "%s: %s %s, %s has no live route covering both operands" where g (qubit_pretty a)
            (qubit_pretty b);
        (live, routes)
    | _ -> failwith "reference: not generated"
  in
  match go ([], []) u.ubody with
  | live, _ ->
      if live <> [] then
        Error (Printf.sprintf "%s: groups never released: %s" where (String.concat ", " live))
      else Ok ()
  | exception V m -> Error m

let actual (u : unit_) : (unit, string) result =
  match Sysc_check.syscalls u with () -> Ok () | exception Sysc_check.Violation m -> Error m

let () =
  let rng = Random.State.make [| 4 |] in
  let pick l = List.nth l (Random.State.int rng (List.length l)) in
  let groups = [ "g"; "h"; "anc" ] in
  let qubit () =
    if Random.State.int rng 3 = 0 then QD (Gexpr.Lit (Random.State.int rng 4))
    else QG (pick groups, Gexpr.Lit (Random.State.int rng 3))
  in
  let rec stmt depth =
    match Random.State.int rng (if depth > 1 then 9 else 10) with
    | 0 -> if Random.State.int rng 3 = 0 then Op (Req (pick groups)) else Op (G2 ("CZ", qubit (), qubit ()))
    | 1 -> if Random.State.int rng 3 = 0 then Op (Rel (pick groups)) else Op (Route [ qubit (); qubit () ])
    | 2 | 3 -> Op (Route (List.init (2 + Random.State.int rng 3) (fun _ -> qubit ())))
    | 4 | 5 | 6 | 7 | 8 -> (
        (* mostly a gate under a route over its operands (and maybe more), sometimes ended first *)
        let a = qubit ()
        and b = qubit () in
        let gate = Op (G2 ("CNOT", a, b)) in
        match Random.State.int rng 6 with
        | 0 -> gate
        | 1 ->
            seq_all
              [
                Op (Route ([ a; b ] @ List.init (Random.State.int rng 2) (fun _ -> qubit ())));
                stmt depth;
                gate;
              ]
        | _ ->
            seq_all [ Op (Route ([ a; b ] @ List.init (Random.State.int rng 2) (fun _ -> qubit ()))); gate ])
    | _ -> For ("v", Gexpr.Lit 0, Gexpr.Lit 2, block (depth + 1))
  and block depth = seq_all (List.init (1 + Random.State.int rng 8) (fun _ -> stmt depth)) in
  let accepted = ref 0 and refused = ref 0 in
  for i = 1 to 20000 do
    (* well-formed bodies mostly: every group requested first and released last *)
    let open_all = Random.State.int rng 4 <> 0 in
    let defs = List.map (fun g -> Def (g, Gexpr.Lit 3, GPhys)) groups in
    let body =
      if open_all then
        seq_all
          (defs @ List.map (fun g -> Op (Req g)) groups @ [ block 0 ] @ List.map (fun g -> Op (Rel g)) groups)
      else seq_all (defs @ [ block 0 ])
    in
    let u = { uname = Printf.sprintf "t%d" i; uformals = []; ubody = body; uprogram = false } in
    let r = reference u and a = actual u in
    (match r with Ok () -> incr accepted | Error _ -> incr refused);
    if r <> a then begin
      incr fails;
      if !fails <= 5 then
        Printf.printf "FAIL %s: reference %s, Sysc_check %s\n" u.uname
          (match r with Ok () -> "accepts" | Error m -> "refuses: " ^ m)
          (match a with Ok () -> "accepts" | Error m -> "refuses: " ^ m)
    end
  done;
  if !fails > 0 then (
    Printf.printf "c4 routes: %d of 20000 programs differ\n" !fails;
    exit 1);
  Printf.printf
    "c4 routes: 20000 random programs (%d accepted, %d refused), the indexed check equals the rule read \
     directly, messages included\n"
    !accepted !refused
