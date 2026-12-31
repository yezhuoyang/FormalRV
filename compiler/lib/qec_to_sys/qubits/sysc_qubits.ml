(* The `qubits` of a derived contract (optimization `derive-contracts`).

   The VM compares a gadget's `qubits` with the footprint of its body at each called instance:
   the most qubits the body holds live at once (its own requests, the workspace of its magic
   requests, the peaks of the calls that run then, and for a maintained patch its blocks'
   measure qubits) plus the sites it touches that its caller lends (data qubits, and ancillas
   an ancestor opened).  This module bounds the same two numbers from what the compiler emits:

   * live: the peak of the scheduled body, read from the listing.  Every request, release and
     call is an event at its printed time, evaluated over an environment of intervals (an
     instance of the unit); a holder is taken from the earliest time it can start to the latest
     it can end; a loop of few trips at known positions is laid out trip by trip, any other
     loop holds its overlapping trips, `min(trips, ceil(extent / period))`, each at one trip's
     peak; a callee is charged its own live peak at the call's arguments.  The instances are
     the listing's own: the walk starts at the program and follows every call, a recursion
     down its rank;
   * lent: the quantum sites of the unit's footprint (Footprints.summarize) that lie
     outside its own ancilla frame and that it does not open, per register, as the measure of
     the union of their address ranges at the instance (or the sum of their lengths, when that
     is smaller), and never more than the register can lend: the program's data register for
     data sites; for ancilla sites what the callers of the unit hold when they call it.

   A call's footprint is part of its caller's: the value of a unit at an instance is at least
   the value of every call it makes there, so a caller is never printed below a callee that
   only it calls (`check` states that for printed numbers).

   Nothing here is read by a scheduling decision. *)

open Gexpr
module S = Sys_ast
module B = Sysc_box
open Qubit_scopes
open Qubit_events

(* The contracts *)

type bound = {
  qubits : (int, string) result (* the bound, or why there is none *);
  instances : int; (* the instances of the unit in the listing *)
  live : int option;
  data : int option;
  ancilla : int option (* its parts at the largest instance *);
  lendable : int option (* the ancilla sites its callers can lend it *);
}

type derived = {
  bounds : (string * bound) list (* per gadget the walk reached *);
  program_live : (int, string) result;
  called : (string * string) list (* caller, callee: every call the walk met *);
  from_program : string list (* the gadgets the program calls itself *);
}

(* The bound of every gadget the listing calls and the program's live peak.  [roots]: gadgets
   called outside the program (a maintenance contract's round), at zero arguments;
   [footprint name]: its footprint, when known; [fixed name]: a bound of a gadget's
   footprint known by its construction, at every instance; [data_register]: the program's
   data qubits. *)
let derive (c : ctx) ~(roots : string list) ~(footprint : string -> Footprints.fp list option)
    ~(fixed : string -> int option) ~(data_register : int option) (gadgets : S.gadget list) (program : S.prog)
    : derived =
  (* 1. what every instance holds, from the program down (fills the memo) *)
  let program_lends = ref [] and program_calls = Hashtbl.create 8 in
  let program_live =
    try
      let peak, _, lends = sweep (fst (events c program_calls (scope c.params) program)) in
      program_lends := lends;
      Ok peak
    with Unknown m -> Error ("no bound of " ^ m)
  in
  List.iter
    (fun name ->
      match Hashtbl.find_opt c.gadgets name with
      | Some g -> (
          try ignore (held_at c g (List.map (fun _ -> B.point 0) g.S.gformals)) with Unknown _ -> ())
      | None -> ())
    roots;
  let boxes : (string, B.itv list list) Hashtbl.t = Hashtbl.create 64 in
  Hashtbl.iter
    (fun (name, box) _ ->
      Hashtbl.replace boxes name (box :: Option.value ~default:[] (Hashtbl.find_opt boxes name)))
    c.memo;
  (* 2. what the callers of a unit can lend it, callers first: what a caller holds when it
        calls, and what was lent to the caller.  A unit that calls itself lends each level
        what the levels above hold: its instances times what one level holds at the call. *)
  let from_caller : (string, (string * int) list) Hashtbl.t = Hashtbl.create 64 in
  (* an instance with no bound of what it holds lends no bound to anything called after it *)
  let unbounded = ref (match program_live with Error _ -> true | Ok _ -> false) in
  Hashtbl.iter
    (fun (name, _) r ->
      match r with
      | Ok h ->
          List.iter
            (fun (callee, k) ->
              let l = Option.value ~default:[] (Hashtbl.find_opt from_caller callee) in
              let k = max k (Option.value ~default:0 (List.assoc_opt name l)) in
              Hashtbl.replace from_caller callee ((name, k) :: List.remove_assoc name l))
            h.lends
      | Error _ -> ())
    c.memo;
  let lendable : (string, int option) Hashtbl.t = Hashtbl.create 64 in
  List.iter
    (fun (g : S.gadget) ->
      let name = g.S.gname in
      if Hashtbl.mem boxes name then begin
        let callers = Option.value ~default:[] (Hashtbl.find_opt from_caller name) in
        let outside =
          List.fold_left
            (fun acc (caller, k) ->
              if caller = name then acc
              else
                match (acc, Option.join (Hashtbl.find_opt lendable caller)) with
                | Some a, Some l -> Some (max a (k + l))
                | _ -> None)
            (Some (Option.value ~default:0 (List.assoc_opt name !program_lends)))
            callers
        in
        let own =
          match List.assoc_opt name callers with
          | Some k -> k * List.length (Hashtbl.find boxes name)
          | None -> 0
        in
        Hashtbl.replace lendable name (if !unbounded then None else Option.map (fun a -> a + own) outside);
        if
          List.exists
            (fun box -> match Hashtbl.find_opt c.memo (name, box) with Some (Error _) -> true | _ -> false)
            (Hashtbl.find boxes name)
        then unbounded := true
      end)
    (List.rev gadgets);
  (* 3. the value at an instance, callees first: live + lent, and at least every call's *)
  let values : (string * B.itv list, (int * int * int * int, string) result) Hashtbl.t = Hashtbl.create 256 in
  let rec at (g : S.gadget) (box : B.itv list) : (int * int * int * int, string) result =
    match Hashtbl.find_opt values (g.S.gname, box) with
    | Some r -> r
    | None ->
        let name = g.S.gname in
        let r =
          match Hashtbl.find_opt c.memo (name, box) with
          | None -> Error "an instance the walk did not reach"
          | Some (Error m) -> Error ("no bound of " ^ m)
          | Some (Ok h) -> (
              let sc = scope (List.combine g.S.gformals box @ c.params) in
              let data_fps, anc_fps =
                match footprint name with
                | Some fps ->
                    let d, a = lent_entries fps in
                    (Some d, Some a)
                | None -> (None, None)
              in
              let cap a b =
                match (a, b) with
                | Some x, Some y -> Some (min x y)
                | Some x, None | None, Some x -> Some x
                | None, None -> None
              in
              (* a gadget called outside the program is lent what that caller has: no cap *)
              let outside = List.mem name roots in
              (* per instance: the lent sites of the register (the smaller of the bound of all
                 entries together and the sum of the bounds of the two groups below), at most
                 what the register can lend.
                 Per region: an entry whose address moves over the box (the index of a loop
                 the call is in) is counted on top, at its full length: a VM that measures the
                 callee once for the loop adds such a site to the others without merging it,
                 beyond the register's size when the others already fill it *)
              let lent fps limit =
                match fps with
                | None -> if outside then None else limit
                | Some l ->
                    (* the entries at one address over the box, and those whose address moves *)
                    let still, moving =
                      List.partition
                        (fun (x : Footprints.fp) ->
                          match value sc (fold x.Footprints.fbase) with lo, Some hi -> lo = hi | _ -> false)
                        l
                    in
                    if c.region then begin
                      let extra =
                        List.fold_left
                          (fun acc (x : Footprints.fp) ->
                            match (acc, snd (value sc (fold x.Footprints.flen))) with
                            | Some a, Some k -> Some (a + k)
                            | _ -> None)
                          (Some 0) moving
                      in
                      match ((if outside then sites sc still else cap (sites sc still) limit), extra) with
                      | Some a, Some b -> Some (a + b)
                      | _ -> None
                    end
                    else begin
                      (* each group is bounded on its own; the two bounds add *)
                      let split =
                        match (sites sc still, sites sc moving) with
                        | Some a, Some b -> Some (a + b)
                        | _ -> None
                      in
                      let whole = cap (sites sc l) split in
                      if outside then whole else cap whole limit
                    end
              in
              let data = lent data_fps data_register in
              let ancilla = lent anc_fps (Option.join (Hashtbl.find_opt lendable name)) in
              match (data, ancilla) with
              | None, _ ->
                  Error "data sites with no bound (no footprint, and the data register does not evaluate)"
              | _, None ->
                  Error "lent ancilla sites with no bound (no footprint, and a caller's holdings have none)"
              | Some d, Some a ->
                  List.fold_left
                    (fun acc (callee, cbox) ->
                      match (acc, Hashtbl.find_opt c.gadgets callee) with
                      | Ok (q, lv, d, a), Some cg -> (
                          match at cg cbox with
                          | Ok (cq, _, _, _) -> Ok (max q cq, lv, d, a)
                          | Error m -> Error ("a call of " ^ callee ^ ": " ^ m))
                      | acc, _ -> acc)
                    (Ok (h.peak + d + a, h.peak, d, a))
                    h.calls)
        in
        let r =
          match (fixed name, r) with
          | Some q, Ok (v, lv, d, a) -> Ok (min v q, lv, d, a)
          | Some q, Error _ -> Ok (q, 0, 0, 0)
          | None, r -> r
        in
        Hashtbl.replace values (name, box) r;
        r
  in
  let bounds =
    List.filter_map
      (fun (g : S.gadget) ->
        let name = g.S.gname in
        match Hashtbl.find_opt boxes name with
        | None -> None
        | Some l ->
            let lendable = Option.join (Hashtbl.find_opt lendable name) in
            Some
              ( name,
                List.fold_left
                  (fun acc box ->
                    match (acc.qubits, at g box) with
                    | Error _, _ -> acc
                    | Ok _, Error m -> { acc with qubits = Error m }
                    | Ok q, Ok (v, lv, d, a) ->
                        if v > q || acc.live = None then
                          { acc with qubits = Ok (max q v); live = Some lv; data = Some d; ancilla = Some a }
                        else acc)
                  {
                    qubits = Ok 0;
                    instances = List.length l;
                    live = None;
                    data = None;
                    ancilla = None;
                    lendable;
                  }
                  l ))
      gadgets
  in
  let called =
    Hashtbl.fold
      (fun (name, _) r acc ->
        match r with Ok h -> List.map (fun (callee, _) -> (name, callee)) h.calls @ acc | Error _ -> acc)
      c.memo []
  in
  {
    bounds;
    program_live;
    called = List.sort_uniq compare called;
    from_program =
      List.sort_uniq compare (Hashtbl.fold (fun (name, _) () acc -> name :: acc) program_calls []);
  }

(* The stated invariant on printed numbers: a gadget's `qubits` is at most the largest
   `qubits` of the gadgets that call it (a printed value is the largest over the unit's
   instances, and each instance's footprint is part of its caller's).  Gadgets the program
   calls directly have no printed caller and are not compared.  The pairs that violate it:
   (the largest caller, its qubits, the callee, its qubits). *)
let check ~(called : (string * string) list) ~(from_program : string list) (printed : (string * int) list) :
    (string * int * string * int) list =
  List.filter_map
    (fun (callee, q) ->
      if List.mem callee from_program then None
      else
        let callers =
          List.sort_uniq compare
            (List.filter_map (fun (a, b) -> if b = callee && a <> callee then Some a else None) called)
        in
        let known =
          List.filter_map (fun a -> Option.map (fun v -> (a, v)) (List.assoc_opt a printed)) callers
        in
        if callers = [] || List.length known < List.length callers then None
        else
          let best, bq =
            List.fold_left (fun (n, m) (a, v) -> if v > m then (a, v) else (n, m)) ("", -1) known
          in
          if bq < q then Some (best, bq, callee, q) else None)
    printed

(* The root's services *)

(* The most of each service the program's own statements hold at once, as the VM charges
   them: a call holds its callee's printed services over the callee's printed window, an
   operation of the program its own load while it lasts ([own]: the load and the hold, None
   when it is not known here).  With each peak, the callees that hold a share of it.  Error:
   a statement this reading does not cover (a loop or a selection at the program's level, a
   call at no bounded time). *)
let root_peaks (c : ctx) ~(services : int) ~(callee : string -> (int array * int * int) option)
    ~(own : (idx -> int option) -> guard:S.rec_band list -> S.op -> (int array * int) option)
    (program : S.prog) : (int array * string list array, string) result =
  let sc = scope c.params in
  let held = ref [] in
  let hold who lo hi v =
    if hi > lo && Array.exists (fun x -> x <> 0) v then held := (who, lo, hi, v) :: !held
  in
  (* the work list: a statement and the record bands that guard it *)
  let rec go (work : (S.rec_band list * S.prog) list) =
    match work with
    | [] -> ()
    | (_, S.Skip) :: rest -> go rest
    | (g, S.Seq (a, b)) :: rest -> go ((g, a) :: (g, b) :: rest)
    | (g, (S.Guard (bands, body) | S.GuardNot (bands, body))) :: rest -> go ((g @ bands, body) :: rest)
    | (_, S.Call (name, _, at)) :: rest ->
        (match callee name with
        | None -> raise (Unknown ("the contract of " ^ name))
        | Some (v, lo, hi) ->
            hold name (lower sc at + lo) (upper ("the time of a call of " ^ name) sc at + hi) v);
        go rest
    | (g, S.Op o) :: rest ->
        (match own (fun e -> snd (value sc e)) ~guard:g o with
        | None -> raise (Unknown ("the load of the program's own " ^ S.opkind_pretty o.S.kind))
        | Some (v, dur) ->
            hold "program" (lower sc o.S.at) (upper "the time of an operation" sc o.S.at + dur) v);
        go rest
    | (_, (S.ForRange _ | S.Case _)) :: _ -> raise (Unknown "a loop or a selection at the program's level")
  in
  try
    go [ ([], program) ];
    let peaks = Array.make services 0 and at_peak = Array.make services [] in
    for i = 0 to services - 1 do
      (* a hold is the half-open [lo, hi): at one time the ends count first *)
      let evs =
        List.sort compare
          (List.concat_map
             (fun (who, lo, hi, (v : int array)) ->
               if v.(i) = 0 then [] else [ (lo, 1, who, v.(i)); (hi, 0, who, -v.(i)) ])
             !held)
      in
      ignore
        (List.fold_left
           (fun (sum, active) (_, start, who, d) ->
             let sum = sum + d in
             let active =
               if start = 1 then who :: active
               else
                 let rec drop = function [] -> [] | x :: l -> if x = who then l else x :: drop l in
                 drop active
             in
             if sum > peaks.(i) then (
               peaks.(i) <- sum;
               at_peak.(i) <- List.sort_uniq compare active);
             (sum, active))
           (0, []) evs)
    done;
    Ok (peaks, at_peak)
  with Unknown m -> Error m
