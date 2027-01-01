(* Random valid programs of the `.prog` language: every statement, gate, loop, condition, placement and form of
   index of `FormalRV/QParamSpec/QParam/GRAMMAR.md` section 9.  A choice is kept where it is valid in every
   environment that reaches it, which the generator holds as a list. *)
open Prog_model

(** Where a statement stands. *)
type scope = {
  envs : env list;
      (** every environment in which it runs; for a statement that never runs, those of a run that is near *)
  names : string list;  (** the variables it can use *)
  width : expr;
  banned : string list;  (** the wires of the controls around it, see [fix] *)
  depth : int;
}

(** The scope with the value that [e] has now under [name], a name that no program has: a loop inside can hide
    a variable that [e] reads. *)
let fix name e scope = { scope with envs = List.map (fun env -> (name, e.value env) :: env) scope.envs }

let register = "#width"

(** Slots that are written already: [slot k] for [k < count]. *)
type family = { count : expr option; slot : expr -> expr }

(** No valid choice was found: the caller makes another one. *)
exception Stuck

type t = { rng : Random.State.t; params : env }

let below g n = Random.State.int g.rng n
let chance g percent = below g 100 < percent
let pick g choices = List.nth choices (below g (List.length choices))

(** The first name of a loop that is free here. People write `i` in every gadget, so a gadget and its caller
    often have loops over variables of the same name. *)
let fresh scope = List.find (fun v -> not (List.mem v scope.names)) [ "i"; "j"; "k"; "l"; "s"; "t"; "u"; "w" ]

let everywhere scope holds = List.for_all holds scope.envs

(* Sums without a zero, as a person writes them. *)
let plus a b = match (a.text, b.text) with "0", _ -> b | _, "0" -> a | _ -> add a b
let times a b = match (a.text, b.text) with "1", _ -> b | _, "1" -> a | _ -> mul a b

(** An index with no promise about its value. *)
let rec index g scope =
  let small () = lit (below g 4) in
  let name () = if scope.names = [] then small () else var (pick g scope.names) in
  match below g 16 with
  | 0 | 1 | 2 -> small ()
  | 3 | 4 | 5 -> name ()
  | 6 | 7 -> add (name ()) (lit (1 + below g 2))
  | 8 -> sub scope.width (lit (1 + below g 2))
  | 9 -> sub (sub scope.width (lit 1)) (name ())
  | 10 -> add (mul (lit 2) (name ())) (small ())
  | 11 -> modulo (add (name ()) (small ())) (lit (2 + below g 2))
  | 12 -> div (add (name ()) (small ())) (lit 2)
  | 13 -> (if chance g 50 then minimum else maximum) (name ()) (small ())
  | 14 -> if_less (name ()) (lit (1 + below g 2)) (small ()) (name ())
  | _ -> if chance g 50 then sub (small ()) (name ()) else add (name ()) (index g scope)

(** An index that satisfies [ok] in every environment, else a literal that does. *)
let index_where g scope ok =
  let good e = everywhere scope (fun env -> ok env (e.value env)) in
  let rec search tries =
    if tries = 0 then
      match List.filter good (List.init 6 lit) with [] -> raise Stuck | literals -> pick g literals
    else
      let e = index g scope in
      if good e then e else search (tries - 1)
  in
  search 12

let wire g scope avoid =
  index_where g scope (fun env q ->
      q < List.assoc register env
      && List.for_all (fun a -> a.value env <> q) avoid
      && List.for_all (fun b -> List.assoc b env <> q) scope.banned)

let condition g scope ~positive =
  let e = index g scope in
  let bit = below g 2 in
  let forms =
    [
      { ptext = Printf.sprintf "%s ≠ 0" e.text; holds = (fun s -> e.value s <> 0) };
      { ptext = Printf.sprintf "%s = 0" e.text; holds = (fun s -> e.value s = 0) };
      {
        ptext = Printf.sprintf "(%s >> %d) %% 2 = 1" (at 2 e) bit;
        holds = (fun s -> (e.value s lsr bit) land 1 = 1);
      };
    ]
  in
  let negative =
    [
      {
        ptext = Printf.sprintf "(%s >> %d) %% 2 = 0" (at 2 e) bit;
        holds = (fun s -> (e.value s lsr bit) land 1 = 0);
      };
      { ptext = Printf.sprintf "not %s = 0" e.text; holds = (fun s -> e.value s <> 0) };
    ]
  in
  pick g (if positive then forms else forms @ negative)

let gate g scope =
  let rec wires n chosen = if n = 0 then List.rev chosen else wires (n - 1) (wire g scope chosen :: chosen) in
  match below g 12 with
  | 0 | 1 -> Gate (H, wires 1 [])
  | 2 -> Gate (X, wires 1 [])
  | 3 -> Gate (Z, wires 1 [])
  | 4 | 5 -> Gate (CX, wires 2 [])
  | 6 -> Gate (CZ, wires 2 [])
  | 7 | 8 -> Gate (CCX, wires 3 [])
  | _ -> Gate (Rz (index_where g scope (fun _ j -> j <= 5)), wires 1 [])

(** The scope inside a loop over [v], which runs from [lo] to [hi - 1]. *)
let inside scope v lo hi =
  let runs env = List.init (max 0 (hi.value env - lo.value env)) (fun k -> (v, lo.value env + k) :: env) in
  let envs =
    match List.concat_map runs scope.envs with
    | [] -> List.map (fun env -> (v, 0) :: env) scope.envs
    | envs -> envs
  in
  { scope with envs; names = v :: scope.names; depth = scope.depth + 1 }

let loop_end g scope = index_where g scope (fun _ n -> n <= 3)

(* Placements: the images of the callee's wires are different wires of the caller. *)

let maps =
  [
    "map id()(i) = i";
    "map shift(b)(i) = b + i";
    "map back(b)(i) = b - i";
    "map stride(b, s)(i) = b + s * i";
    "map gap(b, g)(i) = b + (if i < g then i else i + 1)";
    "map one(a) = [a]";
    "map two(a, b) = [a, b]";
    "map three(a, b, c) = [a, b, c]";
  ]

let placement g scope width =
  let fits p =
    everywhere scope (fun env ->
        let images = List.init (width env) (p.wire env) in
        distinct images
        && List.for_all
             (fun q ->
               q >= 0
               && q < List.assoc register env
               && List.for_all (fun b -> List.assoc b env <> q) scope.banned)
             images)
  in
  let table names =
    let wires = List.fold_left (fun chosen _ -> wire g scope chosen :: chosen) [] names in
    let shown =
      Printf.sprintf "%s(%s)" (List.nth [ "one"; "two"; "three" ] (List.length names - 1)) (texts wires)
    in
    { shown; wire = (fun env i -> (List.nth wires i).value env) }
  in
  let candidate () =
    let b = index g scope in
    match below g 6 with
    | 0 -> { shown = "id()"; wire = (fun _ i -> i) }
    | 1 -> { shown = Printf.sprintf "shift(%s)" b.text; wire = (fun env i -> b.value env + i) }
    | 2 -> { shown = Printf.sprintf "back(%s)" b.text; wire = (fun env i -> b.value env - i) }
    | 3 -> { shown = Printf.sprintf "stride(%s, 2)" b.text; wire = (fun env i -> b.value env + (2 * i)) }
    | 4 ->
        let hole = below g 3 in
        {
          shown = Printf.sprintf "gap(%s, %d)" b.text hole;
          wire = (fun env i -> b.value env + if i < hole then i else i + 1);
        }
    | _ -> (
        let widths = List.sort_uniq compare (List.map width scope.envs) in
        match widths with
        | [ n ] when n >= 1 && n <= 3 -> table (List.init n Fun.id)
        | _ -> { shown = "id()"; wire = (fun _ i -> i) })
  in
  let rec search tries =
    if tries = 0 then raise Stuck
    else
      let p = candidate () in
      if fits p then p else search (tries - 1)
  in
  search 20

(* Calls.  A gadget comes with the values its formals may take. *)

type available = { gadget : gadget; domain : (string * int list) list }

let call g scope (callee : available) ~inverse ~base =
  let { name; formals; width; _ } = callee.gadget in
  let argument formal =
    match base with
    | Some slot when formal = "cb" -> slot
    | _ -> index_where g scope (fun _ v -> List.mem v (List.assoc formal callee.domain))
  in
  let arguments = List.map argument formals in
  let callee_width env =
    width.value (List.combine formals (List.map (fun a -> a.value env) arguments) @ g.params)
  in
  Call { inverse; name; arguments; placement = placement g scope callee_width }

(* Statements without a measurement. *)

let rec quiet g scope gadgets readable =
  let several scope = List.init (1 + below g 2) (fun _ -> quiet g scope gadgets readable) in
  let deep = scope.depth >= 3 in
  let readable =
    if scope.banned = [] then readable else []
    (* no `when` under a control *)
  in
  (* a slot is written in the names of the unit, so none of them is hidden where a slot is read *)
  let binder () =
    if readable = [] && scope.names <> [] && chance g 25 then pick g scope.names else fresh scope
  in
  match below g 24 with
  | (0 | 1) when not deep ->
      let v = binder () and hi = loop_end g scope in
      let lo =
        if chance g 70 || List.mem v scope.names then lit 0 else index_where g scope (fun _ n -> n <= 2)
      in
      For (v, lo, hi, chance g 20, several (inside scope v lo hi))
  | 2 when not deep ->
      let v = binder () and hi = loop_end g scope in
      Down (v, hi, several (inside scope v (lit 0) hi))
  | (3 | 4) when not deep ->
      let c = condition g scope ~positive:false in
      let where holds =
        let envs = match List.filter holds scope.envs with [] -> scope.envs | envs -> envs in
        { scope with envs; depth = scope.depth + 1 }
      in
      let yes = several (where c.holds) in
      If (c, yes, if chance g 50 then [] else several (where (fun env -> not (c.holds env))))
  | (5 | 6) when not deep ->
      let q = wire g scope [] in
      let name = Printf.sprintf "#control%d" (List.length scope.banned) in
      let scope = fix name q scope in
      Ctrl (q, several { scope with banned = name :: scope.banned; depth = scope.depth + 1 })
  | (7 | 8 | 9) when readable <> [] && not deep ->
      When (slot g scope readable, several { scope with depth = scope.depth + 1 })
  | (10 | 11) when readable <> [] -> parity g scope readable
  | (12 | 13 | 14) when gadgets <> [] -> call g scope (pick g gadgets) ~inverse:(chance g 35) ~base:None
  | _ -> gate g scope

(** A slot that is written before this point. *)
and slot g scope readable =
  let f = pick g readable in
  match f.count with
  | None -> f.slot (lit 0)
  | Some n -> f.slot (index_where g scope (fun env k -> k < n.value env))

and parity g scope readable =
  let f = pick g readable in
  let v = fresh scope in
  let count =
    match f.count with
    | None -> lit 1
    | Some n -> if chance g 60 then n else index_where g scope (fun env k -> k <= n.value env)
  in
  let c = condition g (inside scope v (lit 0) count) ~positive:true in
  let one =
    match below g 4 with
    | 0 -> Gate (X, [ wire g scope [] ])
    | 1 -> Gate (Z, [ wire g scope [] ])
    | k ->
        let a = wire g scope [] in
        Gate ((if k = 2 then CX else CZ), [ a; wire g scope [ a ] ])
  in
  When_parity (v, count, f.slot (if f.count = None then lit 0 else var v), c, one)

(** The statement, or a gate where the choice led nowhere. *)
let rec retry g tries make = try make () with Stuck when tries > 0 -> retry g (tries - 1) make

(* A unit that measures.  Its slots start at [base]. *)

let measuring g scope quiet_gadgets loud_gadgets base =
  let next = ref base and readable = ref [] in
  let known family = readable := family :: !readable in
  let measure scope slot = Measure (wire g scope [], slot) in
  let single () =
    let here = !next in
    let m = measure scope here in
    next := plus here (lit 1);
    known { count = None; slot = (fun _ -> here) };
    [ m ]
  in
  let two_backwards () =
    let first = !next and second = plus !next (lit 1) in
    let later = measure scope second in
    let sooner = measure scope first in
    next := plus !next (lit 2);
    List.iter (fun here -> known { count = None; slot = (fun _ -> here) }) [ first; second ];
    [ later; sooner ]
  in
  let loop () =
    let here = !next and descending = chance g 30 in
    let v = fresh scope and hi = index_where g scope (fun _ n -> n >= 1 && n <= 3) in
    let each = 1 + below g 2 in
    let scope' = inside scope v (lit 0) hi in
    let at k j = plus (plus here (times (lit each) k)) (lit j) in
    let body =
      List.concat
        (List.init each (fun j ->
             let measured = List.init (j + 1) (fun j -> { count = None; slot = (fun _ -> at (var v) j) }) in
             [ measure scope' (at (var v) j); quiet g scope' quiet_gadgets measured ]))
    in
    next := plus here (times (lit each) hi);
    List.iter (fun j -> known { count = Some hi; slot = (fun k -> at k j) }) (List.init each Fun.id);
    [ (if descending then Down (v, hi, body) else For (v, lit 0, hi, chance g 20, body)) ]
  in
  let gadget () =
    let callee = pick g loud_gadgets in
    let here = !next in
    let made = call g scope callee ~inverse:false ~base:(Some here) in
    (match (made, callee.gadget.slots) with
    | Call { arguments; _ }, Some slots ->
        (* The number of slots of these gadgets is a literal. *)
        ignore arguments;
        let n = slots.value [] in
        next := plus here (lit n);
        known { count = Some (lit n); slot = (fun k -> plus here k) }
    | _ -> ());
    [ made ]
  in
  let some_quiet () = [ quiet g scope quiet_gadgets !readable ] in
  let item () =
    match below g 10 with
    | 0 -> single ()
    | 1 -> two_backwards ()
    | 2 | 3 -> loop ()
    | (4 | 5) when loud_gadgets <> [] -> gadget ()
    | _ -> some_quiet ()
  in
  let before = List.init (below g 3) (fun _ -> retry g 20 (fun () -> [ quiet g scope quiet_gadgets [] ])) in
  let first =
    retry g 20 (if loud_gadgets <> [] && chance g 30 then gadget else if chance g 30 then loop else single)
  in
  let rest = List.init (2 + below g 5) (fun _ -> retry g 20 item) in
  (List.concat (before @ (first :: rest)), !next)

let product_envs domain params =
  List.fold_left
    (fun envs (name, values) -> List.concat_map (fun env -> List.map (fun v -> (name, v) :: env) values) envs)
    [ params ] domain

let attempt rng : Prog_model.t =
  let below_ n = Random.State.int rng n in
  let params = List.filteri (fun i _ -> i < below_ 3) [ ("n", 1 + below_ 3); ("m", 1 + below_ 2) ] in
  let g = { rng; params } in
  let unit_scope names envs width =
    fix register width { envs; names = names @ List.map fst params; width; banned = []; depth = 0 }
  in
  let gadget_scope () =
    let formals = List.filteri (fun i _ -> i < below g 3) [ "a"; "b" ] in
    let domain = List.map (fun f -> (f, [ 0; 1; 2 ])) formals in
    let width =
      if formals <> [] && chance g 30 then add (var (List.hd formals)) (lit (1 + below g 2))
      else lit (1 + below g 3)
    in
    (formals, domain, width)
  in
  let quiet_gadgets =
    List.fold_left
      (fun known name ->
        let formals, domain, width = gadget_scope () in
        let scope = unit_scope formals (product_envs domain params) width in
        let body = List.init (1 + below g 3) (fun _ -> retry g 20 (fun () -> quiet g scope known [])) in
        { gadget = { name; formals; width; slots = None; body }; domain } :: known)
      []
      (List.filteri (fun i _ -> i < below g 4) [ "alpha"; "beta"; "gamma" ])
  in
  let loud_gadgets =
    List.fold_left
      (fun known name ->
        let formals, domain, width = gadget_scope () in
        let formals = formals @ [ "cb" ] and domain = domain @ [ ("cb", [ 0; 3 ]) ] in
        let scope = unit_scope formals (product_envs domain params) width in
        let body, last =
          measuring g
            { scope with names = List.filter (( <> ) "cb") scope.names }
            quiet_gadgets known (var "cb")
        in
        let count env = last.value env - List.assoc "cb" env in
        let counts = List.sort_uniq compare (List.map count scope.envs) in
        match counts with
        | [ n ] -> { gadget = { name; formals; width; slots = Some (lit n); body }; domain } :: known
        | _ -> known)
      []
      (List.filteri (fun i _ -> i < below g 3) [ "read"; "check" ])
  in
  let base = 2 + below g 2 in
  let wires =
    match params with
    | (v, n) :: _ when chance g 60 && base + n <= 5 -> add (var v) (lit base)
    | _ -> lit (base + below g 3)
  in
  let main, records = measuring g (unit_scope [] [ params ] wires) quiet_gadgets loud_gadgets (lit 0) in
  {
    params;
    maps;
    gadgets = List.rev_map (fun a -> a.gadget) quiet_gadgets @ List.rev_map (fun a -> a.gadget) loud_gadgets;
    wires;
    records;
    main;
  }

let program seed : Prog_model.t =
  let rec go n =
    match attempt (Random.State.make [| seed; n |]) with p -> p | exception Stuck -> go (n + 1)
  in
  go 0
