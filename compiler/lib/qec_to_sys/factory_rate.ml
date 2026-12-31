(* The factory rate check (FACTORY_RATE): does production keep up with a listing's magic demand?

   The VM charges a `request_magic` for its hold on one factory slot.  A listing compiled against buffered factories
   (the latencies of `Sysc_machine` set near zero, so a state is on hand when asked for) keeps that check but
   does not hold a factory for the time a state takes, so nothing in it bounds the rate.  This evaluator
   reads the listing and the machine with the true latencies:
   - a request of kind k weighs L_k, the factory time it costs (`latency` of its contract);
   - a loop of n >= 2 trips with pitch P sustains (the most a trip weighs) / P;
   - loops and calls overlapping in a unit add;
   - utilization is that rate over `factories`: above 1, production falls behind over that loop, and the states it
     falls behind by are the buffer the machine must have;
   - a request outside a repeated loop is a burst, and counts toward the buffer through the loop it sits in or the
     program's total.
   It works at a parameter point.  A selector it cannot read takes its heaviest arm, a guard counts as taken, a long
   loop is read at four sample trips with the heaviest taken for all of them.  So its figures are estimates, not a
   proof of the peak: a heavier trip between the samples is missed.  A loop bound or a pitch it cannot read makes the
   verdict INCONCLUSIVE. *)
open Gexpr

type item =
  | Req of int * int (* kind, indentation key unused *)
  | Call of string * string list * string (* name, argument texts, start *)
  | Loop of { v : string; lo : string; hi : string; every : string; body : timed list }
  | Arms of timed list list
  | Block of timed list

and timed = { at : string; it : item }

type unit_ = { formals : string list; span : string; body : timed list }

let starts p s = String.length s >= String.length p && String.sub s 0 (String.length p) = p

let find_sub ?(from = 0) (w : string) (s : string) : int option =
  let k = String.length w and n = String.length s in
  let rec go i = if i + k > n then None else if String.sub s i k = w then Some i else go (i + 1) in
  go from

let split_top (s : string) : string list =
  let parts = ref [] and buf = Buffer.create 32 and depth = ref 0 in
  String.iter
    (fun c ->
      (match c with '(' | '[' -> incr depth | ')' | ']' -> decr depth | _ -> ());
      if c = ',' && !depth = 0 then (
        parts := Buffer.contents buf :: !parts;
        Buffer.clear buf)
      else Buffer.add_char buf c)
    s;
  parts := Buffer.contents buf :: !parts;
  List.rev_map String.trim !parts |> List.filter (( <> ) "")

(* the text between the parenthesis at [i] and the one closing it, and the position after *)
let paren (s : string) (i : int) : string * int =
  let rec go j depth =
    if j >= String.length s then failwith "factory rate: an unclosed parenthesis"
    else
      match s.[j] with
      | '(' -> go (j + 1) (depth + 1)
      | ')' -> if depth = 1 then (String.sub s (i + 1) (j - i - 1), j + 1) else go (j + 1) (depth - 1)
      | _ -> go (j + 1) depth
  in
  go i 0

let indent l =
  let rec go i = if i < String.length l && l.[i] = ' ' then go (i + 1) else i in
  go 0

let kind_of (l : string) : int =
  if find_sub "state=|T>" l <> None then 0
  else if find_sub "state=|CCZ>" l <> None then 1
  else if find_sub "state=|AutoCCZ>" l <> None then 2
  else 3

(* `@T ns  ...`: T and the rest *)
let timed_line (t : string) : (string * string) option =
  if not (starts "@" t) then None
  else
    match find_sub " ns" t with
    | Some i -> Some (String.sub t 1 (i - 1), String.sub t (i + 3) (String.length t - i - 3))
    | None -> None

(* The statements at indentation [ind] from the head of the list, and the lines left. *)
let rec parse_block (ind : int) (lines : string list) : timed list * string list =
  match lines with
  | l :: rest when String.trim l = "" -> if rest = [] then ([], []) else parse_block ind rest
  | l :: rest when indent l >= ind && indent l = ind ->
      let t = String.trim l in
      let item, rest = parse_line ind t rest in
      let more, rest = parse_block ind rest in
      ((match item with Some x -> x :: more | None -> more), rest)
  | _ -> ([], lines)

and parse_line ind t rest : timed option * string list =
  match timed_line t with
  | Some (at, body) -> (
      match find_sub "request_magic" body with
      | Some _ -> (Some { at; it = Req (kind_of body, 0) }, rest)
      | None ->
          let b = String.trim body in
          if starts "call " b then
            let open_at = String.index b '(' in
            let name = String.trim (String.sub b 5 (open_at - 5)) in
            let args, _ = paren b open_at in
            (Some { at; it = Call (name, split_top args, at) }, rest)
          else (None, rest))
  | None ->
      if
        starts "for " t && String.ends_with ~suffix:":" t
        && find_sub " every " t <> None
        && find_sub " <= " t <> None
      then begin
        (* for LO <= v < HI every P ns: *)
        let le = Option.get (find_sub " <= " t) in
        let lt =
          match find_sub ~from:le " < " t with
          | Some i -> i
          | None -> failwith ("factory rate: a loop line: " ^ t)
        in
        let every = Option.get (find_sub " every " t) in
        let lo = String.sub t 4 (le - 4) in
        let v = String.sub t (le + 4) (lt - le - 4) in
        let hi = String.sub t (lt + 3) (every - lt - 3) in
        let p = String.sub t (every + 7) (String.length t - every - 7) in
        let p = match find_sub " ns" p with Some i -> String.sub p 0 i | None -> p in
        let body, rest = parse_block (ind + 2) rest in
        (Some { at = "0"; it = Loop { v; lo; hi; every = p; body } }, rest)
      end
      else if starts "for " t && String.ends_with ~suffix:":" t && find_sub " <= " t <> None then begin
        (* a loop with no pitch: its trips are timed inside it, one after another *)
        let le = Option.get (find_sub " <= " t) in
        let lt =
          match find_sub ~from:le " < " t with
          | Some i -> i
          | None -> failwith ("factory rate: a loop line: " ^ t)
        in
        let lo = String.sub t 4 (le - 4) in
        let v = String.sub t (le + 4) (lt - le - 4) in
        let hi = String.sub t (lt + 3) (String.length t - lt - 4) in
        (* `for 0 <= v < n step S ns:` a pitch that varies with the trip, read at the middle trip *)
        let hi, step =
          match find_sub " step " hi with
          | Some i -> (
              let s = String.sub hi (i + 6) (String.length hi - i - 6) in
              (String.sub hi 0 i, match find_sub " ns" s with Some j -> String.sub s 0 j | None -> s))
          | None -> (hi, "")
        in
        let body, rest = parse_block (ind + 2) rest in
        (Some { at = "0"; it = Loop { v; lo; hi; every = "@" ^ step; body } }, rest)
      end
      else if starts "case " t && String.ends_with ~suffix:":" t then begin
        let rec arms acc = function
          | l :: more when indent l = ind + 2 && String.ends_with ~suffix:":" (String.trim l) ->
              let body, more = parse_block (ind + 4) more in
              arms (body :: acc) more
          | lines -> (List.rev acc, lines)
        in
        let a, rest = arms [] rest in
        (Some { at = "0"; it = Arms a }, rest)
      end
      else if String.ends_with ~suffix:":" t then begin
        let body, rest = parse_block (ind + 2) rest in
        (Some { at = "0"; it = Block body }, rest)
      end
      else (None, rest)

(* the words of an expression's text (identifiers) *)
let words (s : string) : string list =
  let is_id c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c = '_' in
  let out = ref [] and buf = Buffer.create 16 in
  let flush () =
    if Buffer.length buf > 0 then (
      out := Buffer.contents buf :: !out;
      Buffer.clear buf)
  in
  String.iter (fun c -> if is_id c then Buffer.add_char buf c else flush ()) s;
  flush ();
  !out

let parse_listing (text : string) : (string, unit_) Hashtbl.t * timed list =
  let units = Hashtbl.create 64 in
  let program = ref [] in
  let rec go = function
    | [] -> ()
    | l :: rest when starts "gadget " l ->
        let open_at = match find_sub "](" l with Some i -> i + 1 | None -> String.index l '(' in
        let name_end = String.index l '[' in
        let name = String.sub l 7 (name_end - 7) in
        let formals, after = paren l open_at in
        let tail = String.sub l after (String.length l - after) in
        let span =
          match (find_sub " spans " tail, find_sub " ns:" tail) with
          | Some a, Some b -> String.trim (String.sub tail (a + 7) (b - a - 7))
          | _ -> "0"
        in
        let body, rest = parse_block 2 rest in
        Hashtbl.replace units name { formals = split_top formals; span; body };
        go rest
    | l :: rest when starts "program" l ->
        let body, rest = parse_block 2 rest in
        program := body;
        go rest
    | _ :: rest -> go rest
  in
  go (String.split_on_char '\n' text);
  (units, !program)

type report = {
  states : float; (* states the program requests, an upper bound *)
  weight_ns : float; (* their factory time *)
  runtime_ns : float; (* the program's end, as the listing times it *)
  average_utilization : float;
  peak_utilization : float; (* over a repeated loop or overlapping loops *)
  peak_where : string;
  buffer_states : float; (* the states production falls behind by over the worst loop *)
  unresolved : int;
  coarse : int; (* loops read at one trip, calls read at a heaviest measure, recursions cut *)
  verdict : string; (* PASS, FAIL or INCONCLUSIVE *)
}

type measure = { n : float; w : float; rate : float; dur : float; deficit : float }

let zero = { n = 0.; w = 0.; rate = 0.; dur = 0.; deficit = 0. }

(* Sampling a loop inside a sampled loop multiplies the walk by four per level, through calls as well.  Past this
   many sampled levels, or this many measures, a loop whose body reads its binder is read at its middle trip alone,
   and the report says how many loops were. *)
let max_sample_depth = 2
let max_measures = 200_000

(* Past this many walks of a unit, a call of a unit already measured takes the heaviest measure it has had. *)
let max_walks = 2_000_000

exception Unknown

(* An expression at a point of numbers: no term is built, so nothing is kept.  A read of a table, or a name not
   bound, is not a number here. *)
let eval_at ?(tables : (string, int array) Hashtbl.t = Hashtbl.create 1) (env : (string * int) list) (e : idx)
    : int option =
  let safe_mul a b = if a <> 0 && abs b > max_int / abs a then raise Unknown else a * b in
  let rec go env = function
    | Lit n -> n
    | Var v -> ( match List.assoc_opt v env with Some n -> n | None -> raise Unknown)
    | Add (a, b) -> go env a + go env b
    | Sub (a, b) -> max 0 (go env a - go env b)
    | Mul (a, b) ->
        let x = go env a in
        if x = 0 then 0 else safe_mul x (go env b)
    | Pow (a, b) ->
        let x = go env a and n = go env b in
        if n < 0 || n > 4096 then raise Unknown
        else
          let rec pw acc i = if i = 0 then acc else pw (safe_mul acc x) (i - 1) in
          pw 1 n
    | Div (a, b) ->
        let y = go env b in
        if y = 0 then 0 else go env a / y
    | Mod (a, b) ->
        let y = go env b in
        let x = go env a in
        if y = 0 then x else x mod y
    | IfLt (a, b, x, y) -> if go env a < go env b then go env x else go env y
    (* a sum over a long range is read at a few trips and scaled: these are start times, not a bound *)
    | Sum (v, bound, body) ->
        let n = go env bound in
        if n <= 64 then begin
          let t = ref 0 in
          for i = 0 to n - 1 do
            t := !t + go ((v, i) :: env) body
          done;
          !t
        end
        else begin
          let t = ref 0 in
          for i = 0 to 15 do
            t := !t + go ((v, i * n / 16) :: env) body
          done;
          safe_mul (!t / 16) n
        end
    | Arr (t, i) -> (
        match Hashtbl.find_opt tables t with
        | Some a ->
            let i = go env i in
            if i >= 0 && i < Array.length a then a.(i) else raise Unknown
        | None -> raise Unknown)
    (* the largest of the table's first [i] entries *)
    | TableMax (t, i) -> (
        match Hashtbl.find_opt tables t with
        | Some a ->
            let i = min (go env i) (Array.length a) in
            let m = ref 0 in
            for j = 0 to i - 1 do
              m := max !m a.(j)
            done;
            !m
        | None -> raise Unknown)
    | RecBand _ -> raise Unknown
  in
  try Some (go env e) with Unknown -> None

(* An expression as a listing prints it (`Gexpr.show`): `Prog.parse_expr` is the source language's, which has
   neither `tablemax` nor a sum. *)
let parse_listing_expr (s : string) : idx =
  let n = String.length s in
  let pos = ref 0 in
  let skip () =
    while !pos < n && s.[!pos] = ' ' do
      incr pos
    done
  in
  let is_id c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c = '_' in
  let ident () =
    skip ();
    let i = !pos in
    while !pos < n && is_id s.[!pos] do
      incr pos
    done;
    if !pos = i then failwith "factory rate: an expression" else String.sub s i (!pos - i)
  in
  let expect c =
    skip ();
    if !pos < n && s.[!pos] = c then incr pos else failwith "factory rate: an expression"
  in
  let at_keyword w =
    skip ();
    let k = String.length w in
    if !pos + k <= n && String.sub s !pos k = w then (
      pos := !pos + k;
      true)
    else false
  in
  let rec sum () =
    let rec go a =
      skip ();
      if !pos < n && s.[!pos] = '+' then (
        incr pos;
        go (Add (a, product ())))
      else if !pos < n && s.[!pos] = '-' then (
        incr pos;
        go (Sub (a, product ())))
      else a
    in
    go (product ())
  and product () =
    let rec go a =
      skip ();
      if !pos < n && s.[!pos] = '*' then (
        incr pos;
        go (Mul (a, power ())))
      else if !pos < n && s.[!pos] = '/' then (
        incr pos;
        go (Div (a, power ())))
      else if !pos < n && s.[!pos] = '%' then (
        incr pos;
        go (Mod (a, power ())))
      else a
    in
    go (power ())
  and power () =
    let a = atom () in
    skip ();
    if !pos < n && s.[!pos] = '^' then (
      incr pos;
      Pow (a, power ()))
    else a
  and atom () =
    skip ();
    if !pos < n && s.[!pos] = '(' then begin
      incr pos;
      if at_keyword "\xce\xa3" then begin
        let v = ident () in
        expect '<';
        let bound = sum () in
        expect '.';
        let body = sum () in
        expect ')';
        Sum (v, bound, body)
      end
      else begin
        let e = sum () in
        expect ')';
        e
      end
    end
    else begin
      let w = ident () in
      skip ();
      if w = "tablemax" && !pos < n && s.[!pos] = '(' then begin
        incr pos;
        let t = ident () in
        expect ',';
        let e = sum () in
        expect ')';
        TableMax (t, e)
      end
      else if !pos < n && s.[!pos] = '[' then begin
        incr pos;
        let e = sum () in
        expect ']';
        Arr (w, e)
      end
      else match int_of_string_opt w with Some k -> Lit k | None -> Var w
    end
  in
  let e = sum () in
  skip ();
  if !pos <> n then failwith "factory rate: an expression";
  e

(* the `table NAME = [a, b, ...]` lines a listing prints *)
let listing_tables (text : string) : (string, int array) Hashtbl.t =
  let out = Hashtbl.create 16 in
  List.iter
    (fun l ->
      if starts "table " l then
        match (String.index_opt l '=', String.index_opt l '[', String.rindex_opt l ']') with
        | Some e, Some a, Some b when a < b ->
            let cells = String.split_on_char ',' (String.sub l (a + 1) (b - a - 1)) in
            let ns = List.filter_map (fun c -> int_of_string_opt (String.trim c)) cells in
            if List.length ns = List.length cells then
              Hashtbl.replace out (String.trim (String.sub l 6 (e - 6))) (Array.of_list ns)
        | _ -> ())
    (String.split_on_char '\n' text);
  out

let evaluate ~(machine : Sysc_machine.t) ~(point : (string * int) list) (text : string) : report =
  let units, program = parse_listing text in
  let tables = listing_tables text in
  let unresolved = ref 0 and peak = ref 0. and where = ref "" and worst_deficit = ref 0. in
  let factories = float_of_int (max 1 machine.Sysc_machine.factories) in
  let latency k =
    match try Sysc_machine.factory_field (Sysc_machine.factory_for machine k) "latency" with _ -> 0 with
    | l when l > 0 -> float_of_int l
    | _ -> float_of_int machine.Sysc_machine.magic_ns
  in
  let mean_latency = latency 1 in
  let parsed = Hashtbl.create 1024 in
  let expr (s : string) =
    match Hashtbl.find_opt parsed s with
    | Some e -> e
    | None ->
        let e = try Some (parse_listing_expr s) with _ -> None in
        Hashtbl.replace parsed s e;
        e
  in
  let lit env (s : string) : int option =
    match int_of_string_opt s with
    | Some n -> Some n
    | None -> ( match expr s with None -> None | Some e -> eval_at ~tables env e)
  in
  let num env s =
    match lit env s with
    | Some n -> n
    | None ->
        if Sys.getenv_opt "FACTORY_RATE_DEBUG" <> None then Printf.eprintf "unresolved: %s\n%!" s;
        incr unresolved;
        1
  in
  (* the units that request a state, directly or through a call; only they are walked *)
  let rec names acc (b : timed list) =
    List.fold_left
      (fun acc (t : timed) ->
        match t.it with
        | Req _ -> "" :: acc
        | Call (n, _, _) -> n :: acc
        | Loop { body; _ } | Block body -> names acc body
        | Arms arms -> List.fold_left names acc arms)
      acc b
  in
  let calls = Hashtbl.create 64 in
  Hashtbl.iter (fun n (u : unit_) -> Hashtbl.replace calls n (names [] u.body)) units;
  let requesting = Hashtbl.create 64 in
  let changed = ref true in
  while !changed do
    changed := false;
    Hashtbl.iter
      (fun n cs ->
        if (not (Hashtbl.mem requesting n)) && List.exists (fun c -> c = "" || Hashtbl.mem requesting c) cs
        then (
          Hashtbl.replace requesting n ();
          changed := true))
      calls
  done;
  (* the formals that can change a unit's measure: read by its loops, or passed on to one that is *)
  let rec texts acc (b : timed list) =
    List.fold_left
      (fun acc (t : timed) ->
        match t.it with
        | Req _ -> acc
        | Call _ -> acc
        | Loop { lo; hi; every; body; _ } -> texts (lo :: hi :: every :: acc) body
        | Block body -> texts acc body
        | Arms arms -> List.fold_left texts acc arms)
      acc b
  in
  let relevant : (string, string list) Hashtbl.t = Hashtbl.create 64 in
  Hashtbl.iter
    (fun n (u : unit_) ->
      if Hashtbl.mem requesting n then begin
        let read = List.concat_map words (texts [] u.body) in
        Hashtbl.replace relevant n (List.filter (fun f -> List.mem f read) u.formals)
      end)
    units;
  let rec passed (b : timed list) =
    List.fold_left
      (fun acc (t : timed) ->
        match t.it with
        | Call (n, args, _) when Hashtbl.mem requesting n -> (n, List.map words args) :: acc
        | Call _ | Req _ -> acc
        | Loop { body; _ } | Block body -> passed body @ acc
        | Arms arms -> List.concat_map passed arms @ acc)
      [] b
  in
  let passes = Hashtbl.create 64 in
  Hashtbl.iter
    (fun n (u : unit_) -> if Hashtbl.mem requesting n then Hashtbl.replace passes n (passed u.body))
    units;
  let changed = ref true in
  while !changed do
    changed := false;
    Hashtbl.iter
      (fun n (u : unit_) ->
        if Hashtbl.mem requesting n then begin
          let mine = Hashtbl.find relevant n in
          let fresh =
            List.filter
              (fun f ->
                (not (List.mem f mine))
                && List.exists
                     (fun (c, args) ->
                       match (Hashtbl.find_opt relevant c, Hashtbl.find_opt units c) with
                       | Some rel, Some cu when List.length cu.formals = List.length args ->
                           List.exists2 (fun fc a -> List.mem fc rel && List.mem f a) cu.formals args
                       | _ -> false)
                     (Hashtbl.find passes n))
              u.formals
          in
          if fresh <> [] then (
            Hashtbl.replace relevant n (fresh @ mine);
            changed := true)
        end)
      units
  done;
  (* A recursive unit is measured once per rank: its key keeps only the formals its self calls pass unchanged or
     lower by a number (`d - 1`); an address that moves with the recursion would make every node a walk of its own.
     The values of the others are those of the first node of that rank reached. *)
  let self_keys : (string, string list) Hashtbl.t = Hashtbl.create 16 in
  Hashtbl.iter
    (fun n (u : unit_) ->
      let rec self_args (b : timed list) =
        List.concat_map
          (fun (t : timed) ->
            match t.it with
            | Call (c, args, _) when c = n -> [ args ]
            | Call _ | Req _ -> []
            | Loop { body; _ } | Block body -> self_args body
            | Arms arms -> List.concat_map self_args arms)
          b
      in
      match self_args u.body with
      | [] -> ()
      | calls ->
          let lowered f a =
            let a = String.concat "" (String.split_on_char ' ' a) in
            a = f
            || starts (f ^ "-") a
               && int_of_string_opt
                    (String.sub a (String.length f + 1) (String.length a - String.length f - 1))
                  <> None
          in
          Hashtbl.replace self_keys n
            (List.filteri
               (fun i f ->
                 List.for_all
                   (fun args -> match List.nth_opt args i with Some a -> lowered f a | None -> false)
                   calls)
               u.formals))
    units;
  let memo = Hashtbl.create 256
  and active = Hashtbl.create 16
  and coarse = ref 0
  and sampled = ref 0
  and walks = ref 0
  and heaviest = Hashtbl.create 64 in
  let note rate label =
    if rate > !peak then (
      peak := rate;
      where := label)
  in
  let rec unit_measure name (values : int option list) : measure =
    match Hashtbl.find_opt units name with
    | None -> zero
    | Some _ when not (Hashtbl.mem requesting name) -> zero
    | Some u -> (
        let rel = Hashtbl.find relevant name in
        (* the walk sees every value it has; the key only those that can change the measure *)
        let all_values = values in
        let values =
          try List.map2 (fun f v -> if List.mem f rel then v else None) u.formals values
          with Invalid_argument _ -> values
        in
        (* a string: `Hashtbl.hash` reads only the first few values of a list, and the rest would collide *)
        let keyed =
          match Hashtbl.find_opt self_keys name with
          | None -> values
          | Some keep -> (
              try List.map2 (fun f v -> if List.mem f keep then v else None) u.formals all_values
              with Invalid_argument _ -> values)
        in
        let key =
          String.concat "," (name :: List.map (function Some v -> string_of_int v | None -> "?") keyed)
        in
        match Hashtbl.find_opt memo key with
        | Some m -> m
        | None ->
            let env =
              List.filter_map
                (fun (f, v) -> Option.map (fun v -> (f, v)) v)
                (try List.combine u.formals all_values with Invalid_argument _ -> [])
              @ point
            in
            (* the same call under itself: a guard read as taken (rank 0's `d - 1` is 0 again) *)
            if Hashtbl.mem active key then (
              incr coarse;
              zero)
            else if !walks > max_walks && Hashtbl.mem heaviest name then (
              incr coarse;
              Hashtbl.find heaviest name)
            else begin
              incr walks;
              Hashtbl.replace active key ();
              let m = body_measure name env u.body in
              Hashtbl.remove active key;
              let span = match lit env u.span with Some s -> float_of_int s | None -> m.dur in
              let m = { m with dur = max m.dur span } in
              Hashtbl.replace memo key m;
              Hashtbl.replace heaviest name
                (match Hashtbl.find_opt heaviest name with
                | None -> m
                | Some a ->
                    {
                      n = max a.n m.n;
                      w = max a.w m.w;
                      rate = max a.rate m.rate;
                      dur = max a.dur m.dur;
                      deficit = max a.deficit m.deficit;
                    });
              m
            end)
  and body_measure name env (body : timed list) : measure =
    (* items with their windows; the rate is the most that overlap *)
    let items =
      List.map
        (fun (t : timed) ->
          let start = match lit env t.at with Some s -> float_of_int s | None -> 0. in
          (start, item_measure name env t.it))
        body
    in
    let n = List.fold_left (fun a (_, m) -> a +. m.n) 0. items in
    let w = List.fold_left (fun a (_, m) -> a +. m.w) 0. items in
    let dur = List.fold_left (fun a (s, m) -> max a (s +. m.dur)) 0. items in
    let events =
      List.concat_map
        (fun (s, m) -> if m.rate > 0. then [ (s, m.rate); (s +. m.dur, -.m.rate) ] else [])
        items
    in
    let events = List.sort (fun (a, x) (b, y) -> compare (a, y) (b, x)) events in
    let rate, _ =
      List.fold_left
        (fun (best, cur) (_, d) ->
          let cur = cur +. d in
          (max best cur, cur))
        (0., 0.) events
    in
    let deficit = List.fold_left (fun a (_, m) -> a +. m.deficit) 0. items in
    { n; w; rate; dur; deficit }
  and item_measure name env = function
    | Req (k, _) -> { zero with n = 1.; w = latency k }
    | Call (callee, args, _) -> unit_measure callee (List.map (lit env) args)
    | Block b -> body_measure name env b
    | Arms arms ->
        List.fold_left
          (fun a b ->
            let m = body_measure name env b in
            {
              n = max a.n m.n;
              w = max a.w m.w;
              rate = max a.rate m.rate;
              dur = max a.dur m.dur;
              deficit = max a.deficit m.deficit;
            })
          zero arms
    | Loop { body; _ } when not (List.exists (fun c -> c = "" || Hashtbl.mem requesting c) (names [] body)) ->
        zero
    | Loop { v; lo; hi; every; body } ->
        let lo = num env lo and hi = num env hi in
        let trips = max 0 (hi - lo) in
        if trips = 0 then zero
        else begin
          let at i = body_measure name ((v, i) :: List.remove_assoc v env) body in
          (* a binder the body does not read: one trip is every trip *)
          let reads_v =
            let rec go (b : timed list) =
              List.exists
                (fun (t : timed) ->
                  List.mem v (words t.at)
                  ||
                  match t.it with
                  | Req _ -> false
                  | Call (_, args, _) -> List.exists (fun a -> List.mem v (words a)) args
                  | Loop { lo; hi; every; body; _ } ->
                      List.mem v (words lo) || List.mem v (words hi) || List.mem v (words every) || go body
                  | Block body -> go body
                  | Arms arms -> List.exists go arms)
                b
            in
            go body
          in
          let samples =
            if not reads_v then [ lo ]
            else if trips > 1 && (!sampled >= max_sample_depth || Hashtbl.length memo >= max_measures) then (
              incr coarse;
              [ lo + (trips / 2) ])
            else if trips <= 4 then List.init trips (fun i -> lo + i)
            else [ lo; lo + 1; lo + (trips / 2); hi - 1 ]
          in
          let many = List.length samples > 1 in
          if many then incr sampled;
          let ms = List.map at samples in
          if many then decr sampled;
          let heavy =
            List.fold_left
              (fun a m ->
                {
                  n = max a.n m.n;
                  w = max a.w m.w;
                  rate = max a.rate m.rate;
                  dur = max a.dur m.dur;
                  deficit = max a.deficit m.deficit;
                })
              zero ms
          in
          let pitch =
            if starts "@" every then
              let step = String.sub every 1 (String.length every - 1) in
              (* its trips run one after another *)
              match lit ((v, lo + (trips / 2)) :: List.remove_assoc v env) step with
              | Some p -> float_of_int p
              | None -> heavy.dur
            else float_of_int (num env every)
          in
          let t = float_of_int trips in
          let dur = ((t -. 1.) *. pitch) +. heavy.dur in
          (* a step loop's trips do not overlap, so its rate is no more than a trip's over its own span *)
          let pitch = if starts "@" every then max pitch heavy.dur else pitch in
          if trips = 1 then { heavy with dur }
          else begin
            let sustained =
              if pitch > 0. then heavy.w /. pitch
              else if heavy.dur > 0. then t *. heavy.w /. heavy.dur
              else 0.
            in
            let overlap = if pitch > 0. then ceil (heavy.dur /. pitch) else t in
            let rate = max sustained (heavy.rate *. overlap) in
            note (rate /. factories) (Printf.sprintf "%s: loop over %s" name v);
            let deficit = max 0. ((t *. heavy.w) -. (factories *. dur)) /. mean_latency in
            if deficit > !worst_deficit then worst_deficit := deficit;
            { n = t *. heavy.n; w = t *. heavy.w; rate; dur; deficit = max deficit (t *. heavy.deficit) }
          end
        end
  in
  let m = body_measure "program" point program in
  let average = if m.dur > 0. then m.w /. (factories *. m.dur) else 0. in
  let peak_util = max !peak average in
  let verdict = if !unresolved > 0 then "INCONCLUSIVE" else if peak_util <= 1. then "PASS" else "FAIL" in
  {
    states = m.n;
    weight_ns = m.w;
    runtime_ns = m.dur;
    average_utilization = average;
    peak_utilization = peak_util;
    peak_where = !where;
    buffer_states = !worst_deficit;
    unresolved = !unresolved;
    coarse = !coarse;
    verdict;
  }

let render (r : report) : string =
  Printf.sprintf
    "states %.0f; runtime %.0f ns; utilization: average %.4f, peak %.4f (%s); buffer %.1f states; unresolved \
     %d;%s %s"
    r.states r.runtime_ns r.average_utilization r.peak_utilization r.peak_where r.buffer_states r.unresolved
    (if r.coarse > 0 then Printf.sprintf " coarse %d;" r.coarse else "")
    r.verdict

(* the `name = value` lines of a parameter point *)
let read_point (path : string) : (string * int) list =
  List.filter_map
    (fun line ->
      let line =
        String.trim (match String.index_opt line '#' with Some i -> String.sub line 0 i | None -> line)
      in
      match String.split_on_char '=' line with
      | [ name; v ] -> Option.map (fun n -> (String.trim name, n)) (int_of_string_opt (String.trim v))
      | _ -> None)
    (String.split_on_char '\n' (Artifact_io.read_file path))
