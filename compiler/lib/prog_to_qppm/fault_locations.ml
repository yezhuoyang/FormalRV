(* Where a `.qppm` can fail, and what one fault does.

   The locations are those of FormalRV/Descent/Passes/Noise/LocatedNoise.lean, with the charges of
   [Noise_count]: a measurement and a |Y+> are charged the logical rate, a |T>, |CCZ> and |AutoCCZ>
   the magic rate, a synthesised rotation the counts of its word, and a frame update nothing.

   [spread] follows one fault through the run.  The run is a list of steps, and a fault is a Pauli
   operator after a step, or a wrong outcome.  It is moved to the end past every later step:

     E, then a measurement of P   the outcome is wrong if E and P anticommute, and E stays;
     E, then a frame update       E stays (up to a sign);
     `when r: frame P`, r wrong   P is applied when it should not be, or not applied: E becomes E·P;
     a new state on a site        what E did there is gone.

   So the faulty run with its outcomes is the ideal run with the outcomes that differ in the listed
   records, with E applied at the end.  Where a wrong record or E changes which other steps run, or
   E turns a rotation, the fault is no longer a Pauli operator, and it is followed no further.
   compiler/test/prog_to_qppm/fault_locations_tests.ml compares both runs on a state-vector simulator. *)

open Gexpr
open Qppm_ast

exception Refused of string

let refuse fmt = Printf.ksprintf (fun s -> raise (Refused s)) fmt

(* The statements of a body in the order of the text, without the loops and conditions around them. *)
let rec statements = function
  | Nop -> []
  | App (a, b) | Ite (_, a, b) -> statements a @ statements b
  | ForRange (_, _, _, b)
  | ForRangeH (_, _, _, b)
  | ForRangeDown (_, _, b)
  | Cond (_, b)
  | CondNot (_, b)
  | Embed (_, b) ->
      statements b
  | p -> [ p ]

type site = preg * int
type record = creg * int
type pauli = (site * pkind) list

type action =
  | Measure of pauli * record
  | Prepare of magic_species * site list
  | Frame of pauli
  | Rotate of pauli
  | Parity of record list * record
  | When of record * bool * step list (* the steps run if the record has this value *)

(* [place]: the unit (0 for the program, then the gadgets) and its statement; [trip]: the values of
   the loops around it, outermost first. *)
and step = { place : int * int; trip : (string * int) list; action : action }

let states = function YPlus | TState -> 1 | CczState -> 3 | AutoCczState -> 9

(* The run at the point [values], which gives the sizes and the entries of tables (`synthBits[3]`).
   It is refused beyond [limit] steps. *)
let run ?(limit = 20_000) (file : qppm_file) (values : (string * int) list) : step list =
  let left = ref limit in
  let number env e =
    let value name =
      match List.assoc_opt name env with
      | Some n -> n
      | None -> refuse "%s has no value: give every size of the program" name
    in
    try idx_eval value (of_gexpr e) with Failure why | Gexpr.Refused why -> refuse "%s" why
  in
  let holds env = function
    | PIsZero e -> number env e = 0
    | PNonzero e -> number env e <> 0
    | PTestBit (e, k) -> (number env e lsr number env k) land 1 = 1
  in
  let units =
    (match file.prog_body with Some b -> b | None -> Nop) :: List.map (fun g -> g.gbody) file.gadgets
  in
  (* the first statement of a body has the number [first]; the numbers do not depend on the branch *)
  let rec walk unit env trip shift first p : step list =
    let site (f : pfactor) =
      if f.sel <> None then refuse "a factor that depends on a record";
      ((f.reg, (if f.reg = Q then shift else 0) + number env f.qubit), f.kind)
    in
    let step action =
      decr left;
      if !left < 0 then refuse "the run has more than %d steps" limit;
      [ { place = (unit, first); trip = List.rev trip; action } ]
    in
    let record (c : csite) = (c.creg, number env c.cidx) in
    let trips v ks b =
      List.concat_map (fun k -> walk unit ((v, k) :: env) ((v, k) :: trip) shift first b) ks
    in
    let range lo hi = List.init (max 0 (hi - lo)) (fun k -> lo + k) in
    match p with
    | Nop -> []
    | App (a, b) ->
        let before = walk unit env trip shift first a in
        before @ walk unit env trip shift (first + List.length (statements a)) b
    | ForRange (v, lo, hi, b) | ForRangeH (v, lo, hi, b) -> trips v (range (number env lo) (number env hi)) b
    | ForRangeDown (v, hi, b) -> trips v (List.rev (range 0 (number env hi))) b
    | Ite (c, a, b) ->
        if holds env c then walk unit env trip shift first a
        else walk unit env trip shift (first + List.length (statements a)) b
    | Cond (r, b) -> step (When (record r, true, walk unit env trip shift first b))
    | CondNot (r, b) -> step (When (record r, false, walk unit env trip shift first b))
    | Embed (e, b) -> walk unit env trip (shift + number env e) first b
    | Call (name, args, map) ->
        let rec find k = function
          | g :: _ when String.equal g.gname name -> (k, g)
          | _ :: rest -> find (k + 1) rest
          | [] -> refuse "no gadget %s" name
        in
        let k, g = find 1 file.gadgets in
        let shift = shift + match map with MapId -> 0 | MapShift e -> number env e in
        walk k (List.combine g.gparams (List.map (number env) args) @ values) trip shift 0 (List.nth units k)
    | Meas (q, c) -> step (Measure ([ ((Q, shift + number env q), Z) ], (C, number env c)))
    | MeasP (fs, c) -> step (Measure (List.map site fs, record c))
    | ParityC (v, n, from, mask, into) ->
        let read k =
          let env = (v, k) :: env in
          if holds env mask then Some (from.creg, number env from.cidx) else None
        in
        step (Parity (List.filter_map read (range 0 (number env n)), record into))
    | PrepMagic (species, a) ->
        let a = number env a in
        step (Prepare (species, List.init (states species) (fun i -> (Anc, a + i))))
    | FrameP fs | FrameC fs -> step (Frame (List.map site fs))
    | PpmRot r -> step (Rotate (List.map site r.paxis))
    | Gate _ | Rot _ -> refuse "a statement that is no Pauli measurement"
  in
  walk 0 values [] 0 0 (List.hd units)

(* What a fault does. *)

type fault = Error of pauli | Flip of record

type event =
  | Wrong_outcome of record (* this step writes the wrong value *)
  | Wrong_frame of pauli (* this update is applied when it should not be, or left out *)

type spread = {
  events : (step * event) list;
  records : record list (* that hold the wrong value at the end *);
  error : pauli; (* that is left at the end *)
  lost : (step * string) option;
}
(* where the fault stops being a Pauli operator *)

let times (a : pauli) (b : pauli) : pauli =
  let put error (site, kind) =
    match List.assoc_opt site error with
    | None -> (site, kind) :: error
    | Some k when k = kind -> List.remove_assoc site error
    | Some k -> (site, List.find (fun x -> x <> k && x <> kind) [ X; Y; Z ]) :: List.remove_assoc site error
  in
  List.fold_left put a b

let anticommute (a : pauli) (b : pauli) =
  let differ (site, k) = match List.assoc_opt site b with Some l -> k <> l | None -> false in
  List.length (List.filter differ a) land 1 = 1

exception Lost of step * string

let spread (later : step list) (fault : fault) : spread =
  let error = ref [] and wrong = Hashtbl.create 8 and events = ref [] in
  let is_wrong r = Hashtbl.mem wrong r in
  let mark step r bad =
    if bad then (
      Hashtbl.replace wrong r ();
      events := (step, Wrong_outcome r) :: !events)
    else Hashtbl.remove wrong r
  in
  (match fault with Error e -> error := e | Flip r -> Hashtbl.replace wrong r ());
  let rec follow step =
    match step.action with
    | Measure (p, r) -> (
        mark step r (anticommute !error p);
        (* the sites that a measurement of one Pauli fixes: that Pauli does nothing there *)
        match p with
        | [ factor ] when List.mem factor !error -> error := List.filter (( <> ) factor) !error
        | _ -> ())
    | Prepare (_, sites) -> error := List.filter (fun (s, _) -> not (List.mem s sites)) !error
    | Frame _ -> ()
    | Rotate p -> if anticommute !error p then raise (Lost (step, "it turns this rotation the other way"))
    | Parity (from, into) -> mark step into (List.length (List.filter is_wrong from) land 1 = 1)
    | When (r, _, body) ->
        let frames =
          List.filter_map (fun s -> match s.action with Frame p -> Some (s, p) | _ -> None) body
        in
        if List.length frames = List.length body then begin
          if is_wrong r then
            List.iter
              (fun (s, p) ->
                events := (s, Wrong_frame p) :: !events;
                error := times !error p)
              frames
        end
        else if is_wrong r then raise (Lost (step, "the other branch runs here"))
        else begin
          (* The branch runs in some runs only, so the fault must pass it unchanged. *)
          let before = !error and seen = !events and held = Hashtbl.length wrong in
          List.iter follow body;
          if !error <> before || !events != seen || Hashtbl.length wrong <> held then
            raise (Lost (step, "what follows depends on this record"))
        end
  in
  let lost =
    try
      List.iter follow later;
      None
    with Lost (step, why) -> Some (step, why)
  in
  {
    events = List.rev !events;
    records = List.sort compare (List.of_seq (Hashtbl.to_seq_keys wrong));
    error = List.sort compare !error;
    lost;
  }

(* The faults at a location: every Pauli operator on one of its qubits, and a wrong outcome. *)
let faults (s : step) : fault list =
  let on sites = List.concat_map (fun site -> List.map (fun k -> Error [ (site, k) ]) [ X; Y; Z ]) sites in
  match s.action with
  | Measure (p, r) -> Flip r :: on (List.map fst p)
  | Prepare (_, sites) -> on sites
  | Rotate p -> on (List.map fst p)
  | Frame _ | Parity _ | When _ -> []

(* Every location of the run with the steps after it.  In a branch, what comes after the branch
   follows its own later steps. *)
let rec locations (steps : step list) : (step * step list) list =
  match steps with
  | [] -> []
  | s :: later ->
      (match s.action with
      | When (_, _, body) -> List.map (fun (t, rest) -> (t, rest @ later)) (locations body)
      | _ -> [ (s, later) ])
      @ locations later

(* The report. *)

let kind = function
  | Meas _ | MeasP _ -> "measure"
  | PrepMagic _ -> "prepare"
  | PpmRot _ -> "rotate"
  | FrameP _ | FrameC _ -> "frame"
  | ParityC _ -> "parity"
  | Call _ -> "call"
  | _ -> refuse "a statement that is no Pauli measurement"

let register = function Q -> "q" | Anc -> "anc"
let record_text ((c, n) : record) = Printf.sprintf "%s[%d]" (creg_pretty c) n

let pauli_text (p : pauli) =
  String.concat " "
    (List.map (fun ((r, n), k) -> Printf.sprintf "%s %s[%d]" (pkind_pretty k) (register r) n) p)

open Json_text

let step_fields (s : step) =
  [
    ("unit", number (fst s.place));
    ("statement", number (snd s.place));
    ("trip", record (List.map (fun (v, k) -> (v, number k)) s.trip));
  ]

let spread_json (fault, s) =
  let event (step, what) =
    record
      (step_fields step
      @ [
          (match what with
          | Wrong_outcome r -> ("record", quoted (record_text r))
          | Wrong_frame p -> ("frame", quoted (pauli_text p)));
        ])
  in
  record
    [
      ("fault", quoted (match fault with Error p -> pauli_text p | Flip r -> record_text r));
      ("events", list event s.events);
      ("records", list (fun r -> quoted (record_text r)) s.records);
      ("error", quoted (pauli_text s.error));
      ("lost", option (fun (step, why) -> record (step_fields step @ [ ("why", quoted why) ])) s.lost);
    ]

(* [followed]: how many locations of the run get their faults followed, from the first on. *)
let json ?(followed = 400) (file : qppm_file) values =
  let units =
    ("program", "", match file.prog_body with Some b -> b | None -> Nop)
    :: List.map (fun g -> ("gadget", g.gname, g.gbody)) file.gadgets
  in
  let charges p =
    List.map
      (fun (name, k) -> (name, quoted Noise_count.(pp (to_expr (render_lin k p)))))
      [ ("logical", Noise_count.L); ("magic", Noise_count.T) ]
  in
  let steps, why =
    match run file values with steps -> (locations steps, None) | exception Refused why -> ([], Some why)
  in
  let executed = Hashtbl.create 64 in
  let times place = Option.value ~default:0 (Hashtbl.find_opt executed place) in
  List.iter (fun ((s : step), _) -> Hashtbl.replace executed s.place (1 + times s.place)) steps;
  let unit (u, (kind_, name, body)) =
    let statement (n, p) =
      record
        ([ ("kind", quoted (kind p)); ("times", if why = None then number (times (u, n)) else "null") ]
        @ charges p)
    in
    record
      ([ ("kind", quoted kind_); ("name", quoted name) ]
      @ charges body
      @ [ ("statements", list statement (List.mapi (fun n p -> (n, p)) (statements body))) ])
  in
  let location (n, (s, later)) =
    let faults = if n < followed then List.map (fun f -> (f, spread later f)) (faults s) else [] in
    record (step_fields s @ [ ("faults", list spread_json faults) ])
  in
  let charged = List.filter (fun (s, _) -> faults s <> []) steps in
  record
    [
      ("units", list unit (List.mapi (fun u x -> (u, x)) units));
      ("locations", list location (List.mapi (fun n x -> (n, x)) charged));
      ("refused", option quoted why);
    ]
  ^ "\n"
