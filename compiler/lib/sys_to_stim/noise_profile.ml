(* The `.noise` profile: the hardware assumption under which a schedule is turned into a noisy circuit
   (docs/design/STIM_LER_EXPORT.md, sections 3 to 5).

   A profile is a list of rules, one per trigger. `idle`, `busy KIND` and `spectator KIND RELATION` carry
   continuous Pauli-Lindblad rates; `before KIND` and `after KIND` carry discrete channels and state
   updates; `program` carries burst rates. A gate-name trigger (`after CZ`) takes precedence over its kind
   (`after gate2q`). A spectator rule marked `replaces idle` suspends the idle rate of the qubits it
   exposes for the window. Every profile has an idle rule and a route rule, and at a bound machine both must have
   an effect: a slow schedule and a route are never free. Leakage is refused until phase 2.

   Entry points: [parse] and [read] give a [t]; [bind] evaluates it against a machine's latencies;
   [continuous], [discrete] and [bursts] answer the exporter's queries for one operation. *)

module PL = Pauli_lindblad

exception Profile_error of int * string

let fail line fmt = Printf.ksprintf (fun s -> raise (Profile_error (line, s))) fmt

type kind = Gate1q | Gate2q | Measure | Reset | Route | Gate of string
type relation = All_live | Routed_with | Parallel_ops
type trigger = Idle | Busy of kind | Before of kind | After of kind | Spectator of kind * relation | Program

type expr =
  | Num of float
  | Ref of string
  | Neg of expr
  | Bin of char * expr * expr
  | Fn of string * expr list

type channel =
  | Relax of expr * expr (* T1, T2 in ns *)
  | Dephase of expr (* T2 in ns *)
  | Depolarize1_per of expr * expr (* p, duration in ns *)
  | Pauli1_per of expr * expr * expr * expr (* px, py, pz, duration in ns *)
  | Depolarize1 of expr
  | Depolarize2 of expr
  | Pauli1 of expr * expr * expr
  | Pauli2 of expr list (* 15 probabilities, Stim's order *)
  | Flip of expr
  | Erase of expr * bool (* probability, heralded *)
  | Erase_per of expr * expr * bool (* probability, duration in ns, heralded: a loss rate *)
  | Set of string * expr
  | Incr of string * expr
  | Burst of expr * expr (* events per duration in ns *)
  | Replaces_idle (* a spectator window replaces the idle rate *)

type rule = { trigger : trigger; channels : channel list; line : int }
type t = { name : string; consts : (string * expr) list; states : (string * expr) list; rules : rule list }

let kind_name = function
  | Gate1q -> "gate1q"
  | Gate2q -> "gate2q"
  | Measure -> "measure"
  | Reset -> "reset"
  | Route -> "route"
  | Gate g -> g

let relation_name = function
  | All_live -> "all_live"
  | Routed_with -> "routed_with"
  | Parallel_ops -> "parallel_ops"

let trigger_name = function
  | Idle -> "idle"
  | Program -> "program"
  | Busy k -> "busy " ^ kind_name k
  | Before k -> "before " ^ kind_name k
  | After k -> "after " ^ kind_name k
  | Spectator (k, r) -> "spectator " ^ kind_name k ^ " " ^ relation_name r

(* Expressions *)

let trim = String.trim
let is_ident_start c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '_'
let is_ident_char c = is_ident_start c || (c >= '0' && c <= '9')

type token = TNum of float | TId of string | TOp of char

let tokenize line (s : string) : token list =
  let n = String.length s in
  let rec go i acc =
    if i >= n then List.rev acc
    else
      let c = s.[i] in
      if c = ' ' || c = '\t' then go (i + 1) acc
      else if (c >= '0' && c <= '9') || c = '.' then begin
        let j = ref i in
        let exp_ok () =
          !j + 1 < n
          && (s.[!j] = 'e' || s.[!j] = 'E')
          &&
          let c2 = s.[!j + 1] in
          (c2 >= '0' && c2 <= '9') || c2 = '-' || c2 = '+'
        in
        while !j < n && ((s.[!j] >= '0' && s.[!j] <= '9') || s.[!j] = '.') do
          incr j
        done;
        if exp_ok () then begin
          j := !j + 2;
          while !j < n && s.[!j] >= '0' && s.[!j] <= '9' do
            incr j
          done
        end;
        let text = String.sub s i (!j - i) in
        match float_of_string_opt text with
        | Some v -> go !j (TNum v :: acc)
        | None -> fail line "bad number `%s`" text
      end
      else if is_ident_start c then begin
        let j = ref i in
        while !j < n && is_ident_char s.[!j] do
          incr j
        done;
        go !j (TId (String.sub s i (!j - i)) :: acc)
      end
      else if String.contains "+-*/^()," c then go (i + 1) (TOp c :: acc)
      else fail line "unexpected character `%c` in `%s`" c s
  in
  go 0 []

let parse_expr line (s : string) : expr =
  let toks = ref (tokenize line s) in
  let peek () = match !toks with t :: _ -> Some t | [] -> None in
  let advance () = match !toks with _ :: r -> toks := r | [] -> () in
  let expect c =
    match peek () with Some (TOp c') when c' = c -> advance () | _ -> fail line "expected `%c` in `%s`" c s
  in
  let rec sum () =
    let l = ref (product ()) in
    let rec loop () =
      match peek () with
      | Some (TOp (('+' | '-') as o)) ->
          advance ();
          l := Bin (o, !l, product ());
          loop ()
      | _ -> ()
    in
    loop ();
    !l
  and product () =
    let l = ref (unary ()) in
    let rec loop () =
      match peek () with
      | Some (TOp (('*' | '/') as o)) ->
          advance ();
          l := Bin (o, !l, unary ());
          loop ()
      | _ -> ()
    in
    loop ();
    !l
  and unary () =
    match peek () with
    | Some (TOp '-') ->
        advance ();
        Neg (unary ())
    | _ -> power ()
  and power () =
    let b = atom () in
    match peek () with
    | Some (TOp '^') ->
        advance ();
        Bin ('^', b, unary ())
    | _ -> b
  and atom () =
    match peek () with
    | Some (TNum v) ->
        advance ();
        Num v
    | Some (TId f) -> (
        advance ();
        match peek () with
        | Some (TOp '(') ->
            advance ();
            let rec args acc =
              let a = sum () in
              match peek () with
              | Some (TOp ',') ->
                  advance ();
                  args (a :: acc)
              | _ ->
                  expect ')';
                  List.rev (a :: acc)
            in
            Fn (f, args [])
        | _ -> Ref f)
    | Some (TOp '(') ->
        advance ();
        let e = sum () in
        expect ')';
        e
    | _ -> fail line "expected a number, a name or `(` in `%s`" s
  in
  let e = sum () in
  if !toks <> [] then fail line "trailing text in expression `%s`" s;
  e

(* A duration in ns: `EXPR UNIT` with UNIT one of ns, us, ms, s, min, or an expression already in ns
   (a latency name such as `measure_ns`, or `tau`). *)
let parse_duration line (s : string) : expr =
  let s = trim s in
  let units = [ ("ns", 1.); ("us", 1e3); ("ms", 1e6); ("s", 1e9); ("min", 6e10) ] in
  match String.rindex_opt s ' ' with
  | Some k -> (
      let u = String.sub s (k + 1) (String.length s - k - 1) in
      match List.assoc_opt u units with
      | Some f -> Bin ('*', parse_expr line (String.sub s 0 k), Num f)
      | None -> parse_expr line s)
  | None -> parse_expr line s

(* Rules *)

let starts_with p s = String.length s >= String.length p && String.sub s 0 (String.length p) = p
let after p s = trim (String.sub s (String.length p) (String.length s - String.length p))

(* Split on a separator at parenthesis depth 0. *)
let split_top (sep : string) (s : string) : string list =
  let n = String.length s and ls = String.length sep in
  let out = ref [] and start = ref 0 and depth = ref 0 and i = ref 0 in
  while !i < n do
    let c = s.[!i] in
    if c = '(' then (
      incr depth;
      incr i)
    else if c = ')' then (
      decr depth;
      incr i)
    else if !depth = 0 && !i + ls <= n && String.sub s !i ls = sep then begin
      out := String.sub s !start (!i - !start) :: !out;
      i := !i + ls;
      start := !i
    end
    else incr i
  done;
  List.rev (String.sub s !start (n - !start) :: !out)

let split_per line s =
  match split_top " per " s with
  | [ a ] -> (a, None)
  | [ a; d ] -> (a, Some (parse_duration line d))
  | _ -> fail line "more than one `per` in `%s`" s

let parse_kind line = function
  | "gate1q" -> Gate1q
  | "gate2q" -> Gate2q
  | "measure" -> Measure
  | "reset" -> Reset
  | "route" -> Route
  | g when g <> "" && g.[0] >= 'A' && g.[0] <= 'Z' && String.for_all is_ident_char g -> Gate g
  | k -> fail line "unknown operation kind `%s` (gate1q, gate2q, measure, reset, route or a gate name)" k

let parse_relation line = function
  | "all_live" -> All_live
  | "routed_with" -> Routed_with
  | "parallel_ops" -> Parallel_ops
  | r -> fail line "unknown relation `%s` (all_live, routed_with, parallel_ops)" r

let parse_trigger line (s : string) : trigger =
  match List.filter (( <> ) "") (String.split_on_char ' ' (trim s)) with
  | [ "idle" ] -> Idle
  | [ "program" ] -> Program
  | [ "busy"; k ] -> Busy (parse_kind line k)
  | [ "before"; k ] -> Before (parse_kind line k)
  | [ "after"; k ] -> After (parse_kind line k)
  | [ "spectator"; k; r ] -> Spectator (parse_kind line k, parse_relation line r)
  | _ -> fail line "unknown trigger `%s`" s

(* `t1=100 us t2=80 us` (comma optional) *)
let keyed line keys (s : string) : (string * string) list =
  let positions =
    List.map
      (fun k ->
        let pat = k ^ "=" in
        let n = String.length s and lp = String.length pat in
        let rec find i =
          if i + lp > n then fail line "missing `%s` in `%s`" pat s
          else if String.sub s i lp = pat && (i = 0 || s.[i - 1] = ' ' || s.[i - 1] = ',') then i
          else find (i + 1)
        in
        (k, find 0))
      keys
  in
  let sorted = List.sort (fun (_, a) (_, b) -> compare a b) positions in
  let rec cut = function
    | [] -> []
    | (k, p) :: rest ->
        let start = p + String.length k + 1 in
        let stop = match rest with (_, q) :: _ -> q | [] -> String.length s in
        let v = trim (String.sub s start (stop - start)) in
        let v =
          if v <> "" && v.[String.length v - 1] = ',' then trim (String.sub v 0 (String.length v - 1)) else v
        in
        (k, v) :: cut rest
  in
  cut sorted

let parse_channel line states (s : string) : channel =
  let s = trim s in
  let word = match String.index_opt s ' ' with Some k -> String.sub s 0 k | None -> s in
  let args () = after word s in
  let exprs t = List.map (parse_expr line) (split_top "," t) in
  match word with
  | "leak" | "seep" | "leakage" ->
      fail line
        "leakage is phase 2 (docs/design/STIM_LER_EXPORT.md, section 8); this profile cannot use it yet"
  | "relax" ->
      let kv = keyed line [ "t1"; "t2" ] (args ()) in
      Relax (parse_duration line (List.assoc "t1" kv), parse_duration line (List.assoc "t2" kv))
  | "dephase" -> Dephase (parse_duration line (List.assoc "t2" (keyed line [ "t2" ] (args ()))))
  | "depolarize1" -> (
      match split_per line (args ()) with
      | p, None -> Depolarize1 (parse_expr line p)
      | p, Some d -> Depolarize1_per (parse_expr line p, d))
  | "pauli1" -> (
      match split_per line (args ()) with
      | ps, d -> (
          match (exprs ps, d) with
          | [ x; y; z ], None -> Pauli1 (x, y, z)
          | [ x; y; z ], Some d -> Pauli1_per (x, y, z, d)
          | _ -> fail line "pauli1 takes three probabilities: `%s`" s))
  | "depolarize2" -> Depolarize2 (parse_expr line (args ()))
  | "pauli2" ->
      let ps = exprs (args ()) in
      if List.length ps <> 15 then fail line "pauli2 takes 15 probabilities in Stim's order: `%s`" s;
      Pauli2 ps
  | "flip" -> Flip (parse_expr line (args ()))
  | "erase" -> (
      let a = args () in
      match String.rindex_opt a ' ' with
      | Some k -> (
          let mode = String.sub a (k + 1) (String.length a - k - 1) in
          let heralded =
            match mode with
            | "heralded" -> true
            | "unheralded" -> false
            | m -> fail line "erase ends with heralded or unheralded, not `%s`" m
          in
          match split_per line (String.sub a 0 k) with
          | p, None -> Erase (parse_expr line p, heralded)
          | p, Some d -> Erase_per (parse_expr line p, d, heralded))
      | None -> fail line "erase needs a probability and heralded or unheralded: `%s`" s)
  | "replaces" when trim (args ()) = "idle" -> Replaces_idle
  | "burst" -> (
      match split_per line (args ()) with
      | r, Some d -> Burst (parse_expr line r, d)
      | _, None -> fail line "burst is `burst RATE per DURATION`: `%s`" s)
  | _ -> (
      match split_top "+=" s with
      | [ v; e ] when List.mem_assoc (trim v) states -> Incr (trim v, parse_expr line e)
      | [ _; _ ] -> fail line "`%s` updates an undeclared state" s
      | _ -> (
          match split_top "=" s with
          | [ v; e ] when List.mem_assoc (trim v) states -> Set (trim v, parse_expr line e)
          | _ -> fail line "unknown channel `%s`" s))

let continuous = function
  | Relax _ | Dephase _ | Depolarize1_per _ | Pauli1_per _ | Erase_per _ -> true
  | _ -> false

let check_rule (r : rule) =
  let line = r.line in
  List.iter
    (fun c ->
      match (r.trigger, c) with
      | (Idle | Busy _ | Spectator _), c when continuous c -> ()
      | Spectator _, Replaces_idle -> ()
      | (Idle | Busy _ | Spectator _), _ ->
          fail line
            "%s takes continuous channels only (relax, dephase, depolarize1 … per, pauli1 … per, erase … per)"
            (trigger_name r.trigger)
      | (Before _ | After _), c when continuous c ->
          fail line "%s takes discrete channels and state updates" (trigger_name r.trigger)
      | (Before _ | After _), Burst _ -> fail line "burst belongs to the program trigger"
      | (Before _ | After _), Replaces_idle -> fail line "replaces idle belongs to spectator rules"
      | (Before k | After k), (Depolarize2 _ | Pauli2 _)
        when k <> Gate2q && match k with Gate _ -> false | _ -> true ->
          fail line "%s: a two-qubit channel needs a two-qubit operation" (trigger_name r.trigger)
      | (Before _ | After _), _ -> ()
      | Program, Burst _ -> ()
      | Program, _ -> fail line "the program trigger takes burst only")
    r.channels

let parse (text : string) : t =
  let lines = String.split_on_char '\n' text in
  let name = ref None and consts = ref [] and states = ref [] and rules = ref [] in
  List.iteri
    (fun i raw ->
      let line = i + 1 in
      let s = trim raw in
      if s = "" then ()
      else if String.contains s '#' then
        fail line "a profile carries no `#` comments; put provenance in an adjacent file"
      else if starts_with "noise " s then begin
        if !name <> None then fail line "one profile per file";
        let rest = after "noise " s in
        if rest = "" || rest.[String.length rest - 1] <> ':' then fail line "the header is `noise NAME:`";
        name := Some (trim (String.sub rest 0 (String.length rest - 1)))
      end
      else begin
        if !name = None then fail line "the file starts with `noise NAME:`";
        let defined n = List.mem_assoc n !consts || List.mem_assoc n !states in
        if starts_with "const " s || starts_with "state " s then begin
          let decl = if starts_with "const " s then `Const else `State in
          match split_top "=" (after (if decl = `Const then "const " else "state ") s) with
          | [ v; e ] ->
              let v = trim v in
              if not (v <> "" && is_ident_start v.[0] && String.for_all is_ident_char v) then
                fail line "bad name `%s`" v;
              if defined v then fail line "`%s` is declared twice" v;
              let e = parse_expr line e in
              if decl = `Const then consts := !consts @ [ (v, e) ] else states := !states @ [ (v, e) ]
          | _ -> fail line "a declaration is `const NAME = EXPR` or `state NAME = EXPR`"
        end
        else
          match String.index_opt s ':' with
          | None -> fail line "a rule is `TRIGGER: CHANNEL; CHANNEL; …`"
          | Some k ->
              let trigger = parse_trigger line (String.sub s 0 k) in
              let body = trim (String.sub s (k + 1) (String.length s - k - 1)) in
              if body = "" then fail line "%s has no channel" (trigger_name trigger);
              if trigger <> Program && List.exists (fun r -> r.trigger = trigger) !rules then
                fail line "%s has a rule already; a profile has one rule per trigger" (trigger_name trigger);
              let channels = List.map (parse_channel line !states) (split_top ";" body) in
              let r = { trigger; channels; line } in
              check_rule r;
              rules := !rules @ [ r ]
      end)
    lines;
  let name = match !name with Some n -> n | None -> fail 1 "empty profile" in
  let has p = List.exists (fun r -> p r.trigger) !rules in
  if not (has (( = ) Idle)) then fail 0 "profile %s has no idle rule: idle qubits always decohere" name;
  if not (has (function Busy Route | Before Route | After Route -> true | _ -> false)) then
    fail 0 "profile %s has no route rule: every route carries noise" name;
  { name; consts = !consts; states = !states; rules = !rules }

let read (path : string) : t = parse (Artifact_io.read_file path)

(* Evaluation against a machine *)

type bound = {
  profile : t;
  const_values : (string * float) list;
  latencies : (string * float) list; (* machine latency name -> ns *)
}

let rec eval (b : bound) ~(state : string -> float) ~(tau : float) line (e : expr) : float =
  let ev = eval b ~state ~tau line in
  match e with
  | Num v -> v
  | Neg a -> -.ev a
  | Bin (o, x, y) -> (
      let x = ev x and y = ev y in
      match o with
      | '+' -> x +. y
      | '-' -> x -. y
      | '*' -> x *. y
      | '/' -> x /. y
      | '^' -> x ** y
      | _ -> fail line "operator %c" o)
  | Fn (f, args) -> (
      let vs = List.map ev args in
      match (f, vs) with
      | "exp", [ x ] -> exp x
      | "ln", [ x ] -> log x
      | "sqrt", [ x ] -> sqrt x
      | "min", x :: r -> List.fold_left Float.min x r
      | "max", x :: r -> List.fold_left Float.max x r
      | _ -> fail line "unknown function %s/%d" f (List.length vs))
  | Ref "tau" -> tau
  | Ref v -> (
      match List.assoc_opt v b.const_values with
      | Some x -> x
      | None -> (
          if List.mem_assoc v b.profile.states then state v
          else
            match List.assoc_opt v b.latencies with
            | Some x -> x
            | None -> fail line "unknown name `%s` (a const, a state, a machine latency in ns or tau)" v))

(* A machine value `80 ns` / `1.5 us` in ns; other fields (`20000000 total`) are not latencies. *)
let latency_ns (v : string) : float option =
  match String.split_on_char ' ' (trim v) with
  | [ x; u ] -> (
      let f =
        match u with "ns" -> Some 1. | "us" -> Some 1e3 | "ms" -> Some 1e6 | "s" -> Some 1e9 | _ -> None
      in
      match (float_of_string_opt x, f) with Some x, Some f -> Some (x *. f) | _ -> None)
  | _ -> None

let initial_state (b : bound) name =
  match List.assoc_opt name b.profile.states with
  | Some e -> eval b ~state:(fun _ -> 0.) ~tau:0. 0 e
  | None -> 0.

let kind_duration (b : bound) = function
  | Gate1q | Gate _ -> List.assoc_opt "gate1q_ns" b.latencies
  | Gate2q -> List.assoc_opt "gate2q_ns" b.latencies
  | Measure -> List.assoc_opt "measure_ns" b.latencies
  | Reset -> List.assoc_opt "reset_ns" b.latencies
  | Route -> List.assoc_opt "route_latency_ns" b.latencies

(* The rule of a trigger for an operation of kind [k] and gate name [gate]: the gate-name rule first. *)
let find_rule (p : t) (mk : kind -> trigger) (k : kind) (gate : string option) : rule option =
  let by t = List.find_opt (fun r -> r.trigger = t) p.rules in
  match gate with
  | Some g -> ( match by (mk (Gate g)) with Some r -> Some r | None -> by (mk k))
  | None -> by (mk k)

let continuous_rates (b : bound) ~state ~tau (r : rule) : PL.rates =
  List.fold_left
    (fun acc c ->
      let ev = eval b ~state ~tau r.line in
      let rates =
        try
          match c with
          | Relax (t1, t2) -> PL.of_relax ~t1_ns:(ev t1) ~t2_ns:(ev t2)
          | Dephase t2 -> PL.of_dephase ~t2_ns:(ev t2)
          | Depolarize1_per (p, d) -> PL.of_depolarize_per (ev p) ~duration_ns:(ev d)
          | Pauli1_per (x, y, z, d) -> PL.of_pauli_per (ev x, ev y, ev z) ~duration_ns:(ev d)
          | Erase_per (p, d, heralded) -> PL.of_erase_per (ev p) ~duration_ns:(ev d) ~heralded
          | _ -> PL.zero_rates
        with PL.Not_representable m -> fail r.line "%s" m
      in
      PL.add_rates acc rates)
    PL.zero_rates r.channels

type discrete =
  | D_depolarize1 of float
  | D_depolarize2 of float
  | D_pauli1 of float * float * float
  | D_pauli2 of float array
  | D_flip of float
  | D_erase of float * bool

type update = U_set of string * float | U_incr of string * float

let probability line what p =
  if not (Float.is_finite p && p >= 0. && p <= 1.) then
    fail line "%s evaluates to %g, not a probability" what p;
  p

let discrete_of (b : bound) ~state ~tau (r : rule) : discrete list * update list =
  let ev = eval b ~state ~tau r.line in
  let pr what e = probability r.line what (ev e) in
  List.fold_right
    (fun c (ds, us) ->
      match c with
      | Depolarize1 p -> (D_depolarize1 (pr "depolarize1" p) :: ds, us)
      | Depolarize2 p -> (D_depolarize2 (pr "depolarize2" p) :: ds, us)
      | Pauli1 (x, y, z) -> (D_pauli1 (pr "pauli1" x, pr "pauli1" y, pr "pauli1" z) :: ds, us)
      | Pauli2 ps -> (D_pauli2 (Array.of_list (List.map (pr "pauli2") ps)) :: ds, us)
      | Flip p -> (D_flip (pr "flip" p) :: ds, us)
      | Erase (p, h) -> (D_erase (pr "erase" p, h) :: ds, us)
      | Set (v, e) -> (ds, U_set (v, ev e) :: us)
      | Incr (v, e) -> (ds, U_incr (v, ev e) :: us)
      | _ -> (ds, us))
    r.channels ([], [])

let discrete_effect = function
  | D_depolarize1 p | D_depolarize2 p | D_flip p | D_erase (p, _) -> p > 0.
  | D_pauli1 (x, y, z) -> x +. y +. z > 0.
  | D_pauli2 a -> Array.exists (fun p -> p > 0.) a

(* Queries for one operation. [state] reads a counter (the largest over the operation's operands). *)
let busy_rates (b : bound) ~state ~tau k gate =
  match find_rule b.profile (fun k -> Busy k) k gate with
  | Some r -> continuous_rates b ~state ~tau r
  | None -> PL.zero_rates

let idle_rates (b : bound) ~state =
  match List.find_opt (fun r -> r.trigger = Idle) b.profile.rules with
  | Some r -> continuous_rates b ~state ~tau:0. r
  | None -> PL.zero_rates

(* Whether a spectator rule's window replaces the idle rate of the qubits it exposes. *)
let spectator_replaces_idle (b : bound) k gate rel =
  match find_rule b.profile (fun k -> Spectator (k, rel)) k gate with
  | Some r -> List.mem Replaces_idle r.channels
  | None -> false

(* Whether a spectator rule covers an operation of kind [k] (gate [gate]) in relation [rel], and whether
   any rule uses [rel] at all: the exporter skips the neighbourhoods no rule charges. *)
let has_spectator_rule (b : bound) k gate rel =
  find_rule b.profile (fun k -> Spectator (k, rel)) k gate <> None

let uses_relation (b : bound) rel =
  List.exists (fun r -> match r.trigger with Spectator (_, x) -> x = rel | _ -> false) b.profile.rules

let spectator_rates (b : bound) ~state ~tau k gate rel =
  match find_rule b.profile (fun k -> Spectator (k, rel)) k gate with
  | Some r -> continuous_rates b ~state ~tau r
  | None -> PL.zero_rates

let before (b : bound) ~state ~tau k gate =
  match find_rule b.profile (fun k -> Before k) k gate with
  | Some r -> discrete_of b ~state ~tau r
  | None -> ([], [])

let after_op (b : bound) ~state ~tau k gate =
  match find_rule b.profile (fun k -> After k) k gate with
  | Some r -> discrete_of b ~state ~tau r
  | None -> ([], [])

let bind (p : t) ~(machine : (string * string) list) : bound =
  let latencies = List.filter_map (fun (k, v) -> Option.map (fun x -> (k, x)) (latency_ns v)) machine in
  let b0 = { profile = p; const_values = []; latencies } in
  let b =
    List.fold_left
      (fun b (v, e) ->
        { b with const_values = b.const_values @ [ (v, eval b ~state:(fun _ -> 0.) ~tau:0. 0 e) ] })
      b0 p.consts
  in
  let state = initial_state b in
  (* A slow schedule and a route are never free. *)
  let PL.{ rx; ry; rz; re } = idle_rates b ~state in
  if rx +. ry +. rz +. re <= 0. then fail 0 "profile %s: the idle rule has no effect" p.name;
  let tau = Option.value ~default:0. (kind_duration b Route) in
  let PL.{ rx; ry; rz; re } = busy_rates b ~state ~tau Route None in
  let transit = rx +. ry +. rz +. re > 0. in
  let has_discrete mk =
    let ds, us =
      match find_rule p mk Route None with Some r -> discrete_of b ~state ~tau r | None -> ([], [])
    in
    List.exists discrete_effect ds || us <> []
  in
  if not (transit || has_discrete (fun k -> Before k) || has_discrete (fun k -> After k)) then
    fail 0 "profile %s: the route rule has no effect at this machine; every route carries noise" p.name;
  b
