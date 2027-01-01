(* Written runtime specifications and the service durations they rest on.

   A `.runtime` file is the written runtime specification of one program stage:

     runtime <label>
     layer prog | qppm | qec
     program <stage path>
     inputs <inputs path>
     services <services path, relative to this file>
     bound <exact ns> ns

   and how the stage is planned, which is the paper's and never in the tool:

     paper <id>                    the paper's name in reports (default: its Audit folder)
     source <source .prog path>    the source program whose Toffolis every layer must cover
                                   (required for prog and qec stages)
     timed <macro> [<service>]     a source macro run as one unit at every layer; at the prog
                                   layer its Toffolis take <service> (required there)
     reserve <table>               an input table whose every entry is reserved both ways
     specialize <file>             `--specialize name=value` options that fix inputs
     decompose <gadget>            a gadget walked through its loops and calls from the start,
                                   as the planner does on its own when the gadget is too large
                                   for one unit (each such find restarts the plan); finer
                                   units keep every dependency, so the longest path is the same
     split <gadget> <depth>        a gadget whose runs of statements are walked <depth> loop
                                   levels deep from the start, as the planner does on its own
                                   when a run is too large for one unit (prog and qppm layers;
                                   a run the prog planner finds too large has every level walked)
     walk <option>                 an opt-in rule of the walk; a spec without one walks as
                                   before. `marks`: a unit's record marks join its wires as
                                   the reference of the lagging-wire rule (a frame-limited
                                   stage, whose record chains run ahead of its wires, then
                                   recurs); raising a wire only delays, so the result is
                                   still a checked upper bound. `wide-parities`: a parity over
                                   more than 65,536 program records reads every program record
                                   at once (the latest write of any; every later program
                                   record write waits for it), which only adds dependencies.
                                   `wide-inputs` (QEC stages): a merge whose family selects
                                   its members by host-input source cells (`mask=input`)
                                   reads every source cell at once in the same way, so a
                                   stage whose input bands overlap the source cells it
                                   stores still plans its loops relocated.
                                   `free-table-indices` (read by the count walks: a PPM
                                   stage's census and --expected-attempts'): an index into
                                   an unavailable table keys nothing, since the table's
                                   value is unavailable at every index.
                                   `loop-runs` (QEC stages): a loop whose body makes no call
                                   joins its run of statements as one unit, as the PPM
                                   planner's runs include loops; merged units keep every
                                   dependency, and the lagging-wire rule applied at a unit's
                                   entry only delays, so the result is a checked upper bound.
                                   `shared-calls` (QEC stages): a walked gadget called again
                                   with the same arguments is one shared plan, found again by
                                   its relative frontier, as at the prog and PPM layers (the
                                   textbook program's 4,096 multiplications)
     walk one-record <gadget>      (PPM stages) every source cell named inside the call
                                   subtree of <gadget> is one record, raw and settled. The
                                   planner first runs the program at the inputs and refuses
                                   unless no cell named under a call of <gadget> is named
                                   anywhere else, and no other gadget of the subtree is
                                   called from outside it; the merge is then a renaming of
                                   records, which only adds dependencies, so the bound is an
                                   upper bound of the stage's longest path (not of an exact
                                   walk, which may cut the stage otherwise)

   Its meaning (Lean: FormalRV.Resource.Runtime.longestPath) is that the
   longest path of the stage's dependency graph at the inputs, every primitive
   priced by the services, times the tick, is at most the bound. The planning
   lines change how the stage is cut into units, never its graph (a unit may
   be any part of the program; Lean: depsOK_append_frontier).

   A `.services` file states the layer's assumptions, never computed from the
   bound: the running time of each primitive.

     services <label>
     tick <exact ns> ns
     service <name> <exact ns> ns
     assumption <name> source <citation> text <the rest of the line>

   Finite limits (concurrency caps, factories, batches) are System
   assumptions and are not part of this grammar. Every quantity is an exact
   rational in nanoseconds; a negative or missing value, another unit, a
   duplicate name or a duration that is not a whole number of ticks is refused. *)

let fail fmt = Printf.ksprintf (fun s -> invalid_arg ("runtime spec: " ^ s)) fmt

type service = { sname : string; duration_ns : Q.t }
type assumption = { aname : string; source : string; text : string }
type services = { label : string; tick_ns : Q.t; services : service list; assumptions : assumption list }
type layer = Prog | Qppm | Qec

type spec = {
  rlabel : string;
  layer : layer;
  program : string;
  inputs : string;
  services_path : string;
  bound_ns : Q.t;
  paper : string option;
  source : string option;
  timed : (string * string option) list; (* macro, the prog layer's service *)
  reserve : string list;
  specialize : string list;
  walk : string list;
  decompose : string list;
  split : (string * int) list;
}

let lines text =
  String.split_on_char '\n' (String.concat "" (String.split_on_char '\r' text))
  |> List.map String.trim
  |> List.filter (( <> ) "")

let words s = List.filter (( <> ) "") (String.split_on_char ' ' s)

let exact_ns what = function
  | [ v; "ns" ] ->
      let q = try Q.of_string v with _ -> fail "%s: not an exact number: %s" what v in
      if (not (Q.is_real q)) || Q.sign q < 0 then fail "%s: negative or undefined: %s" what v;
      q
  | [ _; u ] -> fail "%s: unit %s is not ns" what u
  | _ -> fail "%s: expected `<value> ns`" what

let parse_services text =
  let label = ref None and tick = ref None and services = ref [] and assumptions = ref [] in
  List.iter
    (fun line ->
      match words line with
      | [ "services"; l ] ->
          if !label <> None then fail "duplicate services header";
          label := Some l
      | "tick" :: rest ->
          if !tick <> None then fail "duplicate tick";
          let t = exact_ns "tick" rest in
          if Q.sign t <= 0 then fail "tick must be positive";
          tick := Some t
      | [ "service"; name; v; "ns" ] ->
          if List.exists (fun s -> s.sname = name) !services then fail "duplicate service %s" name;
          services := !services @ [ { sname = name; duration_ns = exact_ns ("service " ^ name) [ v; "ns" ] } ]
      | "service" :: name :: _ -> fail "service %s: expected `service <name> <value> ns`" name
      | "assumption" :: name :: "source" :: src :: "text" :: _ ->
          let i =
            try Str.search_forward (Str.regexp_string " text ") line 0
            with Not_found -> fail "assumption %s" name
          in
          if List.exists (fun a -> a.aname = name) !assumptions then fail "duplicate assumption %s" name;
          assumptions :=
            !assumptions
            @ [ { aname = name; source = src; text = String.sub line (i + 6) (String.length line - i - 6) } ]
      | w :: _ -> fail "unknown services line: %s" w
      | [] -> ())
    (lines text);
  let label = match !label with Some l -> l | None -> fail "missing services header" in
  let tick_ns = match !tick with Some t -> t | None -> fail "missing tick" in
  if !services = [] then fail "no services";
  List.iter
    (fun s ->
      let t = Q.div s.duration_ns tick_ns in
      if not (Z.equal (Q.den t) Z.one) then
        fail "service %s: %s ns is not a whole number of %s-ns ticks" s.sname (Q.to_string s.duration_ns)
          (Q.to_string tick_ns))
    !services;
  { label; tick_ns; services = !services; assumptions = !assumptions }

(* A `.success` file states the paper's own success model, the first rows of
   the success hierarchy (export_hierarchy --expected-attempts): what the
   paper reports, and the locations, rates and factors it rests on, each with
   its citation. The rows below it are computed from the paper's programs.

     success <label>
     reported <p> [rounding error up|down|nearest <step>] source <citation> text ...
     attempt <exact ns> ns source <citation> text ...
     idle <count> at <rate> by union|product [rounded up|down|nearest <step>] source <citation> text ...
     locations <count> at <rate> by union|product [rounded ...] source <citation> text ...
     factor <value> source <citation> text ...

   `idle` is the paper's idle exposure; `locations` its other charged
   locations, and `factor` its other success factors (any number of each). The
   paper's own formula: a line `by union` survives with 1 - count*rate (the
   union bound over its locations), one `by product` with (1 - rate)^count;
   `rounded` rounds that survival to a multiple of <step>, as the paper prints
   it. The paper's success is the product of the lines' survivals and the
   factors, its error rounded as `rounding error` states; it must equal
   `reported` exactly (paper_success).

   A missing line is a quantity the paper does not state. Quantities are exact
   rationals (an integer or a fraction a/b); a rate outside [0, 1), a factor or
   a reported success outside (0, 1], or a duplicate line is refused. *)

type rounding = { mode : [ `Up | `Down | `Nearest ]; step : Q.t }
type cited = { value : Q.t; csource : string; ctext : string }

type located = {
  count : Q.t;
  rate : Q.t;
  rule : [ `Union | `Product ];
  rounded : rounding option;
  lsource : string;
  ltext : string;
}

type success_model = {
  slabel : string;
  reported : cited option;
  reported_rounding : rounding option;
  attempt_ns : cited option;
  idle : located option;
  locations : located list;
  factors : cited list;
}

let parse_success text =
  let label = ref None
  and reported = ref None
  and reported_rounding = ref None
  and attempt = ref None
  and idle = ref None
  and locations = ref []
  and factors = ref [] in
  let rational what v = try Q.of_string v with _ -> fail "%s: %s is not an exact rational" what v in
  let cite what line =
    match Str.search_forward (Str.regexp " source \\([^ ]+\\) text ") line 0 with
    | _ ->
        let src = Str.matched_group 1 line in
        let t = Str.match_end () in
        (src, String.sub line t (String.length line - t))
    | exception Not_found -> fail "%s: expected `source <citation> text <text>`" what
  in
  (* A rate lies in [0, 1); a factor or a success in (0, 1]. *)
  let unit_interval what v ~closed_low =
    let out = if closed_low then Q.sign v < 0 || Q.geq v Q.one else Q.sign v <= 0 || Q.gt v Q.one in
    if out then fail "%s out of range: %s" what (Q.to_string v)
  in
  let once what r v =
    if !r <> None then fail "duplicate %s" what;
    r := Some v
  in
  let rounding what mode step =
    let mode =
      match mode with
      | "up" -> `Up
      | "down" -> `Down
      | "nearest" -> `Nearest
      | m -> fail "%s: rounding %s is not up, down or nearest" what m
    in
    let step = rational what step in
    if Q.sign step <= 0 then fail "%s: the rounding step must be positive" what;
    { mode; step }
  in
  (* <count> at <rate> by <rule> [rounded <mode> <step>] source ... *)
  let located what rest line =
    match rest with
    | count :: "at" :: rate :: "by" :: rule :: tail ->
        let count = rational what count and rate = rational what rate in
        if Q.sign count < 0 then fail "%s: negative count" what;
        unit_interval (what ^ " rate") rate ~closed_low:true;
        let rule =
          match rule with
          | "union" -> `Union
          | "product" -> `Product
          | r -> fail "%s: the rule %s is not union or product" what r
        in
        let rounded =
          match tail with
          | "rounded" :: mode :: step :: "source" :: _ -> Some (rounding what mode step)
          | "source" :: _ -> None
          | _ -> fail "%s: expected `[rounded <mode> <step>] source <citation> text <text>`" what
        in
        let lsource, ltext = cite what line in
        { count; rate; rule; rounded; lsource; ltext }
    | _ -> fail "%s: expected `<count> at <rate> by union|product`" what
  in
  List.iter
    (fun line ->
      match words line with
      | [ "success"; l ] -> once "success header" label l
      | "reported" :: v :: tail ->
          let value = rational "reported" v in
          unit_interval "reported success" value ~closed_low:false;
          (match tail with
          | "rounding" :: "error" :: mode :: step :: "source" :: _ ->
              once "reported rounding" reported_rounding (rounding "reported" mode step)
          | "source" :: _ -> ()
          | _ -> fail "reported: expected `[rounding error <mode> <step>] source <citation> text <text>`");
          let csource, ctext = cite "reported" line in
          once "reported" reported { value; csource; ctext }
      | "attempt" :: v :: "ns" :: "source" :: _ ->
          let value = rational "attempt" v in
          if Q.sign value <= 0 then fail "attempt must be positive";
          let csource, ctext = cite "attempt" line in
          once "attempt" attempt { value; csource; ctext }
      | "idle" :: rest -> once "idle" idle (located "idle" rest line)
      | "locations" :: rest -> locations := !locations @ [ located "locations" rest line ]
      | "factor" :: v :: "source" :: _ ->
          let value = rational "factor" v in
          unit_interval "factor" value ~closed_low:false;
          let csource, ctext = cite "factor" line in
          factors := !factors @ [ { value; csource; ctext } ]
      | w :: _ -> fail "unknown success line: %s" w
      | [] -> ())
    (lines text);
  let slabel = match !label with Some l -> l | None -> fail "missing success header" in
  {
    slabel;
    reported = !reported;
    reported_rounding = !reported_rounding;
    attempt_ns = !attempt;
    idle = !idle;
    locations = !locations;
    factors = !factors;
  }

(* [x] rounded to a multiple of [r.step]. *)
let round_to (r : rounding) x =
  let k = Q.div x r.step in
  let n = Q.num k and d = Q.den k in
  let z =
    match r.mode with
    | `Up -> Z.cdiv n d
    | `Down -> Z.fdiv n d
    | `Nearest -> Z.fdiv (Z.add (Z.mul n (Z.of_int 2)) d) (Z.mul d (Z.of_int 2))
  in
  Q.mul (Q.of_bigint z) r.step

(* The paper's own formula over its stated lines: the product of each line's
   survival (1 - count*rate by union, (1 - rate)^count by product, rounded as
   the paper prints it) and its factors, the error rounded as it states.
   Returns the success before the paper's rounding (a float) and after it
   (exact; a product line not rounded by the paper is its float value). *)
let paper_success (m : success_model) =
  let survival (l : located) =
    let s =
      match l.rule with
      | `Union -> Q.sub Q.one (Q.mul l.count l.rate)
      | `Product -> Q.of_float (exp (Q.to_float l.count *. Float.log1p (-.Q.to_float l.rate)))
    in
    let printed = match l.rounded with Some r -> round_to r s | None -> s in
    (Q.to_float s, printed)
  in
  let lines = (match m.idle with Some l -> [ l ] | None -> []) @ m.locations in
  let raw, printed =
    List.fold_left
      (fun (a, b) l ->
        let x, y = survival l in
        (a *. x, Q.mul b y))
      (1., Q.one) lines
  in
  let f = List.fold_left (fun a (c : cited) -> Q.mul a c.value) Q.one m.factors in
  let raw = raw *. Q.to_float f and printed = Q.mul printed f in
  let printed =
    match m.reported_rounding with
    | Some r -> Q.sub Q.one (round_to r (Q.sub Q.one printed))
    | None -> printed
  in
  (raw, printed)

let parse_spec text =
  let get key =
    List.filter_map
      (fun l -> match words l with k :: rest when k = key -> Some rest | _ -> None)
      (lines text)
  in
  let one key =
    match get key with
    | [ [ v ] ] -> v
    | [] -> fail "missing %s" key
    | [ _ ] -> fail "%s takes one value" key
    | _ -> fail "duplicate %s" key
  in
  List.iter
    (fun l ->
      match words l with
      | k :: _
        when List.mem k
               [
                 "runtime";
                 "layer";
                 "program";
                 "inputs";
                 "services";
                 "bound";
                 "paper";
                 "source";
                 "timed";
                 "reserve";
                 "specialize";
                 "walk";
                 "decompose";
                 "split";
               ] ->
          ()
      | k :: _ -> fail "unknown runtime-spec line: %s" k
      | [] -> ())
    (lines text);
  let optional key =
    match get key with
    | [] -> None
    | [ [ v ] ] -> Some v
    | [ _ ] -> fail "%s takes one value" key
    | _ -> fail "duplicate %s" key
  in
  let each key = List.map (function [ v ] -> v | _ -> fail "%s takes one value" key) (get key) in
  let timed =
    List.map
      (function
        | [ m ] -> (m, None)
        | [ m; service ] -> (m, Some service)
        | _ -> fail "timed takes a macro and an optional service")
      (get "timed")
  in
  let rec duplicate = function a :: rest -> List.mem a rest || duplicate rest | [] -> false in
  if duplicate (List.map fst timed) then fail "a macro is timed twice";
  let reserve = each "reserve" in
  if duplicate reserve then fail "a table is reserved twice";
  let walk =
    List.map
      (function
        | [ o ] -> o
        | [ "one-record"; g ] -> "one-record " ^ g
        | _ -> fail "walk takes one option (one-record takes a gadget)")
      (get "walk")
  in
  List.iter
    (fun o ->
      if
        not
          (List.mem o
             [ "marks"; "wide-parities"; "wide-inputs"; "free-table-indices"; "loop-runs"; "shared-calls" ]
          || String.starts_with ~prefix:"one-record " o)
      then fail "unknown walk option %s" o)
    walk;
  if duplicate walk then fail "a walk option is given twice";
  if List.length (List.filter (String.starts_with ~prefix:"one-record ") walk) > 1 then
    fail "one-record is given twice";
  let decompose = each "decompose" in
  if duplicate decompose then fail "a gadget is decomposed twice";
  let split =
    List.map
      (function
        | [ g; d ] -> (
            match int_of_string_opt d with
            | Some k when k >= 1 -> (g, k)
            | _ -> fail "split %s takes a loop depth of at least 1" g)
        | _ -> fail "split takes a gadget and a loop depth")
      (get "split")
  in
  if duplicate (List.map fst split) then fail "a gadget is split twice";
  let layer =
    match one "layer" with "prog" -> Prog | "qppm" -> Qppm | "qec" -> Qec | l -> fail "unknown layer %s" l
  in
  if layer <> Qppm && List.exists (String.starts_with ~prefix:"one-record ") walk then
    fail "one-record is a walk option of PPM stages";
  let bound_ns =
    match get "bound" with
    | [ v ] -> exact_ns "bound" v
    | [] -> fail "missing bound"
    | _ -> fail "duplicate bound"
  in
  {
    rlabel = one "runtime";
    layer;
    program = one "program";
    inputs = one "inputs";
    services_path = one "services";
    bound_ns;
    paper = optional "paper";
    source = optional "source";
    timed;
    reserve;
    specialize = each "specialize";
    walk;
    decompose;
    split;
  }

(* The root of `walk one-record <gadget>`, if the spec gives one. *)
let one_record spec =
  List.find_map
    (fun o -> match String.split_on_char ' ' o with [ "one-record"; g ] -> Some g | _ -> None)
    spec.walk

let ticks (s : services) what ns =
  let t = Q.div ns s.tick_ns in
  if not (Z.equal (Q.den t) Z.one) then fail "%s is not a whole number of ticks" what;
  Z.to_int (Q.num t)

let find (s : services) name =
  match List.find_opt (fun x -> x.sname = name) s.services with
  | Some x -> x
  | None -> fail "services %s declare no %s" s.label name

(* The Source_events service for a declared one: a duration, nothing else. *)
let event_service (s : services) name : Event_services.service =
  let x = find s name in
  { name; ticks = ticks s name x.duration_ns }
