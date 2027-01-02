(* L3: every decode reads the records that were written for it. *)

(* L3: the record discipline

   Every band a decode reads is written, bit for bit, by measurements (or record parities)
   that finish before the decode starts; and every syndrome bit written is read by a decode.
   With the writes pairwise disjoint (single assignment of records: C5), a decode band tiled
   exactly by write bands that no other decode uses is read by that decode only.

   A unit is summarized by the bands it writes and the bands its decodes read, as symbolic
   intervals `[lo, lo + len)` per register.  Inside a scope (a sequence), a decode band is
   tiled by a chain of write bands: the next band starts where the chain ends, or is empty
   there (`len * |lo - end| = 0`, which covers a band under a 0/1 presence).  What a scope
   does not match goes up:
   - through a loop whose trips lay a band end to end (the band's base advances by its
     length), as one band over all trips; through a loop of at most one trip, as the band
     times the trip count; otherwise as a family over the loop's range.  A family of decodes
     is matched against the families of writes over the same range, trip by trip;
   - through an arm of a dispatch, with its length times "the selector names this arm";
   - through a call, with the callee's formals replaced by the arguments.
   At the top of the program every decode must be tiled and no syndrome write may remain.

   Times: a write band is ready when its last write ends, a decode band starts when its
   first decode does; `ready <= start` is proved by `Sysc_prove.geq` where the clocks are
   `every` loops, and reported as open otherwise. *)

open Gexpr
module S = Sys_ast
module M = Sysc_machine
open Listing_walk
open Helper_check
open Record_items
open Record_rewrites

(* the writes and the decode reads that a body leaves over *)
type left = ritem list * ritem list

let some_syndrome : ritem list -> bool = List.exists has_syndrome
let without_syndrome : ritem list -> ritem list = List.filter (fun x -> not (has_syndrome x))

(* every syndrome record is written and decoded inside the body *)
let closed ((w, r) : left) : bool = not (some_syndrome w || some_syndrome r)

(* syndrome records are left on both sides: the body did not match inside itself *)
let unmatched ((w, r) : left) : bool = some_syndrome w && some_syndrome r

type state = {
  machine : M.t;
  file : S.sys_file;
  total : records;
  mutable current : records; (* the statistics of the attempt in progress *)
  summaries : (string, left) Hashtbl.t;
  active : (string, unit) Hashtbl.t; (* the units whose summary is being made *)
}

let no_records () : records =
  {
    tiled = 0;
    order_proved = 0;
    order_open = [];
    untiled = [];
    undecoded = [];
    open_units = [];
    masked_units = [];
    unmatched_units = [];
  }

let absorb (total : records) (a : records) : unit =
  total.tiled <- total.tiled + a.tiled;
  total.order_proved <- total.order_proved + a.order_proved;
  total.order_open <- a.order_open @ total.order_open

(* [run] with its statistics counted in [local] *)
let counting (st : state) (local : records) (run : unit -> 'a) : 'a =
  let saved = st.current in
  st.current <- local;
  Fun.protect ~finally:(fun () -> st.current <- saved) run

(* the records that an operation writes, and those it decodes *)
let of_operation (machine : M.t) (o : S.op) : left =
  let band time origin (r : S.rec_band) =
    let item reg = Some (RB { reg; lo = r.S.rbase; len = r.S.rlen; time = Some time; origin }) in
    match r.S.rreg with S.CSyn -> item "syndrome" | S.CRec -> item "c" | S.CSrc _ -> None
  in
  let written duration origin =
    List.filter_map (band (fold (Add (o.S.at, Lit duration))) origin) o.S.writes
  in
  match o.S.kind with
  | S.Measure _ -> (written machine.M.measure_ns "a measurement", [])
  | S.ParityRecord _ -> (written machine.M.frame_ns "a record parity", [])
  | S.Premise n -> (written (Premise_decl.field (M.premise machine n) "latency") "a premise", [])
  | S.DecodeSyndrome _ | S.DecodeSyndromeInput _ | S.DecodeSyndromeStreamed _ ->
      ([], List.filter_map (band o.S.at "a decode") o.S.reads)
  | _ -> ([], [])

(* what a call leaves over: the callee's, at the call's arguments and time *)
let of_call (g : S.gadget) (args : idx list) (at : idx) ((w, r) : left) : left =
  let bind = List.combine g.S.gformals args in
  let sub e = fold (subst_idx bind e) in
  let item (it : ritem) =
    match map_item ~time:(fun t -> fold (Add (at, sub t))) sub it with
    | RB b -> RB { b with origin = "a call of " ^ g.S.gname }
    | RF _ as x -> x
  in
  let w = List.map item w in
  (w, List.map item r)

(* in an arm of a dispatch: there when the selector names the arm *)
let of_arm (sel : idx) (arm : int) : ritem list -> ritem list =
  let here = Qec_ast.idx_equal sel (Lit arm) in
  List.map (function RB x -> RB { x with len = fold (Mul (here, x.len)) } | RF _ as x -> x)

(* What a unit hands to its callers.  One that did not match inside itself is refused
   (Listing_report.listing_report), and its syndrome records are not handed up: they would only grow there, call
   by call. *)
let handed_up (total : records) (name : string) ((w, r) as left : left) : left =
  let helper = Expand_env.is_round_helper name in
  let text (w, r) =
    let items l = String.concat " | " (List.map item_text l) in
    Printf.sprintf "%s: writes %s; decode reads %s" name (items w) (items r)
  in
  let failed = (not helper) && unmatched left in
  if failed then total.unmatched_units <- text left :: total.unmatched_units;
  let ((w, r) as left) = if failed then (without_syndrome w, without_syndrome r) else left in
  if (w <> [] || r <> []) && not helper then total.open_units <- text left :: total.open_units;
  left

(* The 0/1 indicators that the indices of a body read and that are fixed in it (`1 - y`, y reading no index the body
   binds: a pair of qubits that straddles a block, a presence), those of equal value together: equal canonical keys,
   else equal by the prover. *)
let indicator_groups (p : S.prog) : idx list list =
  let bound = S.binders p in
  let exprs = ref [] in
  ignore
    (S.map_indices
       (fun e ->
         exprs := e :: !exprs;
         e)
       p);
  let fixed =
    List.filter (fun i -> not (List.exists (fun v -> Gexpr.mentions v i) bound)) (indicators !exprs)
  in
  (* the groups, the latest first, each with a member and its key *)
  let add groups i =
    let key = canon i in
    let same (member, key', _) = key' = key || try Sysc_prove.equal member i with _ -> false in
    match List.find_opt same groups with
    | None -> (i, key, [ i ]) :: groups
    | Some ((member, key, members) as found) ->
        List.map (fun g -> if g == found then (member, key, i :: members) else g) groups
  in
  List.rev_map (fun (_, _, members) -> members) (List.fold_left add [] fixed)

let rec unit_ (st : state) (g : S.gadget) : left =
  let name = g.S.gname in
  match Hashtbl.find_opt st.summaries name with
  | Some left -> left
  | None ->
      Hashtbl.replace st.active name ();
      let body = Sys_census.gadget_body_for_export ~gadgets:st.file.S.gadgets g in
      let w, r = prof "L3" name (fun () -> attempt st name body) in
      let w = l3t "merge_adjacent" (fun () -> merge_adjacent w) in
      (* a callee's leftover `c` writes are not followed: no caller decodes them (an extractor's round unit
         writes its vertex and flux rows to a record band its caller decodes: Extractor_round_unit) *)
      let w =
        if Expand_env.is_round_helper name || Hashtbl.mem Window_slots.extractor_unit_records name then w
        else List.filter has_syndrome w
      in
      Hashtbl.remove st.active name;
      let left = handed_up st.total name (w, r) in
      Hashtbl.replace st.summaries name left;
      left

(* A unit body: matched exactly, or, when syndrome records stay unmatched, again with 0/1-trip writes taken as
   present. *)
and attempt (st : state) (name : string) (body : S.prog) : left =
  let run masked =
    let was = !masked_slots and local = no_records () in
    masked_slots := masked;
    let left =
      Fun.protect
        ~finally:(fun () -> masked_slots := was)
        (fun () -> counting st local (fun () -> scope st name body))
    in
    (local, left)
  in
  let exact, left = run false in
  let masked = if closed left then None else Some (run true) in
  match masked with
  | Some (local, left) when closed left ->
      absorb st.total local;
      st.total.masked_units <- name :: st.total.masked_units;
      left
  | _ ->
      absorb st.total exact;
      left

(* A body.  One that does not match inside itself is tried again by its indicators: at every valuation of its free
   indices each is 0 or 1, so its records match when they do in every assignment of 0 or 1 to the groups (at most 4,
   16 cases), each substituted everywhere in the body.  Its other leftovers are kept as they are.  A case that does
   not match leaves the body as it was (refused by the caller's check when it stays open). *)
and scope (st : state) (name : string) (p : S.prog) : left =
  let ((w, r) as left) = matched st name p in
  if not (unmatched left) then left
  else
    let groups = indicator_groups p in
    let k = List.length groups in
    let all_cases () = List.for_all (case_matches st name p groups) (List.init (1 lsl k) Fun.id) in
    if k > 0 && k <= 4 && all_cases () then (without_syndrome w, without_syndrome r) else left

(* the body with the indicators of group g at bit g of [mask] *)
and case_matches (st : state) (name : string) (p : S.prog) (groups : idx list list) (mask : int) : bool =
  let values = List.concat (List.mapi (fun g -> List.map (fun i -> (i, (mask lsr g) land 1))) groups) in
  let case = unroll_small (S.map_indices (fun e -> fold (put_indicators values (fold e))) p) in
  let local = no_records () in
  let left = counting st local (fun () -> matched st name case) in
  (* a case's open orders (a decode not proved after its writes) are the body's *)
  st.current.order_open <-
    List.map (fun m -> Printf.sprintf "%s (indicator case %d)" m mask) local.order_open
    @ st.current.order_open;
  closed left

(* the leftover writes and decode reads of a body, after matching inside it *)
and matched (st : state) (name : string) (p : S.prog) : left =
  let ws = ref [] and rs = ref [] in
  let add (w, r) =
    ws := List.rev_append w !ws;
    rs := List.rev_append r !rs
  in
  let rec go : S.prog -> unit = function
    | S.Skip -> ()
    | S.Seq (a, b) ->
        go a;
        go b
    | S.Op o ->
        let w, r = of_operation st.machine o in
        ws := w @ !ws;
        rs := r @ !rs
    | S.ForRange (v, lo, hi, per, b) ->
        let w, r = scope st name b in
        let per = if S.declared_step v per || List.mem v (Sysc_ir.expr_vars per) then None else Some per in
        l3t "lift_loop" (fun () ->
            let w = lift_loop ~write:true v lo hi per w in
            add (w, lift_loop ~write:false v lo hi per r))
    | S.Guard (_, b) | S.GuardNot (_, b) -> add (scope st name b)
    | S.Case (sel, arms) ->
        List.iter
          (fun (j, b) ->
            let w, r = scope st name b in
            let w = of_arm sel j w in
            add (w, of_arm sel j r))
          arms
    | S.Call (n, _, _) when Hashtbl.mem st.active n -> () (* a self call: closed if this unit is *)
    | S.Call (n, args, at) -> (
        match List.find_opt (fun (g : S.gadget) -> g.S.gname = n) st.file.S.gadgets with
        | None -> refusal "%s calls `%s`, which the listing does not define" name n
        | Some g -> (
            match unit_ st g with
            | [], [] -> ()
            | left ->
                if List.length g.S.gformals <> List.length args then
                  refusal "%s calls `%s` with %d arguments for %d formals" name n (List.length args)
                    (List.length g.S.gformals);
                l3t "call inst" (fun () -> add (of_call g args at left))))
  in
  go p;
  let fused = l3t "fuse_families" (fun () -> fuse_families (List.rev !ws)) in
  l3t "cancel" (fun () -> cancel st.current name fused (List.rev !rs))

let records ?only ~(machine : M.t) (f : S.sys_file) : records =
  let total = no_records () in
  let st =
    { machine; file = f; total; current = total; summaries = Hashtbl.create 64; active = Hashtbl.create 8 }
  in
  List.iter (fun (g : S.gadget) -> if selected only g.S.gname then ignore (unit_ st g)) f.S.gadgets;
  if Sys.getenv_opt "SYSC_PROFILE" = Some "1" then
    Hashtbl.iter (fun k v -> Printf.eprintf "[sysc]   L3 step %-20s %8.2f s\n%!" k v) l3_clock;
  if selected only "program" then begin
    let w, r = prof "L3" "program" (fun () -> attempt st "program" f.S.body) in
    List.iter (fun i -> total.untiled <- ("program: " ^ item_text i) :: total.untiled) r;
    List.iter
      (fun i -> if has_syndrome i then total.undecoded <- ("program: " ^ item_text i) :: total.undecoded)
      (merge_adjacent w)
  end;
  total
