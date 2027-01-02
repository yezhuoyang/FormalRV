(* Check `cover-overlap`: two covering blocks that face one data qubit are not alive at once.

   A statement `transversal CX F[e] X[G[b][j]] ..` (its mirror with Z rows, its family form) lays the
   block F[e], the cover, over logical rows of the block G[b]: one CNOT between a covering qubit and
   the data qubit it faces (docs/design/COVER_ACCESS_PROPOSAL.md).  On a machine where the qubit that
   faces a data qubit is one fixed qubit (the LDPC-cat chip of arXiv:2610.37839, Sec.
   `sec:ldpc-cat-zaccess` of its source), two covers that face one data qubit hold that same qubit, so
   they cannot be alive together.  The listing gives each cover ancilla qubits of its own, and the
   resource VM keeps two gates on one data qubit apart and no more.  This check reads the schedule P6
   wrote and refuses a compile in which two such covers can be alive at once.  It changes no unit.

   The words, as the compiler holds them:

   - A cover is a group of qubits a unit requests (`alloc LogicalAncilla[..]`, `LogicalAncilla@CODE`)
     that holds a covering block: P2 records the group at the statement (`Expand_env.cover_groups`); a
     copy of the group that a loop pass makes is a cover too (`Sysc_ir.group_origin`).
   - Its support is every qubit of another block that a two-qubit gate couples to one of its qubits,
     anywhere in the unit, taken or not: the pairs of a row that is a number, the pairs of a family
     under its masks, and for a row that is not a number in the unit (a call of
     `coverLayer<K>__<Code>`) the sites of every row of the code.  A gate with a qubit of a plain
     group (a check qubit of a merge) is not a coupling to a block.
   - It is alive from the start of the request of its group (the reset of its qubits) to the end of
     the last readout of its qubits when every one of them is read in the sequence of the request,
     else to the release of the group, which follows every use of its qubits.
   - Time is the printed start of each operation in the schedule of P6: an operation in a loop runs at
     its printed start plus the trips before it times the loop's period, a call's operations at the
     call's start plus their own.

   What is decided, unit by unit, callees first, each unit under its carried precondition as P6
   scheduled it ([check]):

   - in one sequence, two lifetimes in one frame of time: one ends no later than the other starts, or
     their supports share no qubit, or the compile is refused;
   - a loop: the covers of two trips, one period apart or more; then the loop stands in the sequence
     around it for its covers, from the first trip's start to the last trip's end, a time that reads
     the index bounded over the trips (`Gexpr.extremes`);
   - a call: the callee's covers at its arguments, moved to the call's start;
   - the alternatives of a `case` exclude each other and are not compared; a guard's body is taken.

   Two supports share a qubit when two addresses of one register are equal: addresses with one
   symbolic part (`Linear_terms.split`) by their constants, others apart only where one provably lies
   above the other (`Address_separation.geq_by`).  Two times are ordered by their constants when their symbolic
   parts are one, else by `Polynomial_forms.geq`.  An end that reads a count written as a minimum with an arm
   that is a number (a callee's loop of `min(6, m - 6j)` trips, `[x >= 1]*a + [x = 0]*b` with
   `x = b - a`, the identity proved by `Presence_bounds.min_arms`) has a second end with the minimum taken at
   that number, where the end grows with it ([raised]); a refusal that still stands names the bound.

   Refused as undecided, never accepted: times the provers do not order; supports not shown apart
   (a row that is not a number against any row of its block; addresses that read the index of a loop
   whose range is not a number); the trips of a loop with a declared step; a unit that calls itself
   and holds a cover; a cover that is a stored block; a cover handed to a unit other than a round
   helper or a dispatch helper, or to a premise; a cover whose request and release are not in one
   sequence.

   What stands behind an acceptance:
   - P4, P5 and P6 keep each unit's operations in the order of the unit (K4, K5 and K6 check the
     content), so the n-th operation of the unit after P4, where groups have names, is the n-th of its
     schedule, where they have times.  The walk checks it as far as it reads: the kinds agree one by
     one, and every operation of a cover names qubits of that cover's request.
   - One operation of a unit that P6 lists twice is read as the one it is: a decode whose width is not a
     number and may pass the widest band that fits the decoder's latency (`Service_demand.decode_fit`) is
     listed in its plain form and in its form with an input phase, one after the other, each alone under
     its presence.  The pair is that decode only where both read the same records over the same rounds
     from the same start and their two counts are the scheduler's for the width of those records at the
     machine's threshold, computed again here ([split_decode]); the counts exclude each other.  P6 puts
     nothing between the two and reorders nothing around them (the segment before is flushed and the pair
     is one barrier); a pair that is not this one is two operations, and the walk refuses it.
   - A unit's carried precondition holds at its calls, as P5, P6 and C6 take it.
   - The VM runs the printed schedule: no operation before its printed start, a readout for the
     machine's `measure_ns`.

   Entry points: [roles] on the units after P4, [check] on the units P6 scheduled. *)

open Gexpr
open Cover_verdict
module S = Sys_ast
module Track = Cover_track
module Lives = Cover_lives

exception Overlap = Cover_verdict.Overlap

let covers = Cover_verdict.covers
let units_with_covers = Cover_verdict.units_with_covers
let together = Cover_verdict.together
let reset = Cover_verdict.reset
let roles = Cover_roles.of_units

(* One decode of the unit in P6's two forms (Sysc_schedule, `Decode` under `present`): a decode whose width is not
   a number and may pass [decode_fit] bits is listed twice, one after the other at one start, the plain form under
   `[bits >= 1]*[bits <= fit]` trips and the form with an input phase under `[bits > fit]` trips.  Read here as
   that one decode only where it is checked to be: the two loops follow each other, each holds one decode and
   nothing else, the two decodes read the same records over the same rounds from the same start, and the two
   counts are P6's for the width of those records, computed again here; they exclude each other at every width.
   Anything else is two operations. *)
let split_decode ~decode_fit (p : S.prog) (q : S.prog) : S.op option =
  match (decode_fit, p, q) with
  | ( Some fit,
      S.ForRange (_, Lit 0, small, _, S.Op ({ kind = S.DecodeSyndrome r; _ } as plain)),
      S.ForRange (_, Lit 0, big, _, S.Op ({ kind = S.DecodeSyndromeInput (r', _); _ } as wide)) )
    when fold r = fold r'
         && plain.reads <> [] && plain.reads = wide.reads && plain.sites = wide.sites
         && plain.writes = wide.writes
         && fold plain.at = fold wide.at ->
      let bits = List.fold_left (fun a (b : S.rec_band) -> fold (Add (a, b.rlen))) (Lit 0) plain.reads in
      let positive e = Sub (Lit 1, Sub (Lit 1, e)) in
      let present = fold (positive bits) in
      if
        fold small = fold (Mul (present, positive (Sub (Lit (fit + 1), bits))))
        && fold big = fold (positive (Sub (bits, Lit fit)))
      then Some plain
      else None
  | _ -> None

(* What the walk of the units shares: the lives of the units read before, each with its formals. *)
type units = {
  decode_fit : int option;
  helpers : (string, int array) Hashtbl.t;
  summaries : (string, string list * Lives.life list) Hashtbl.t;
}

(* The callee's covers at the arguments of a call, moved to its start. *)
let lives_of_call units ~caller callee args at : Lives.life list =
  match Hashtbl.find_opt units.summaries callee with
  | None -> fail "%s: it calls %s, whose schedule the check has not read" caller callee
  | Some (_, []) -> []
  | Some (formals, lives) ->
      if List.length args < List.length formals then
        fail "%s: the call of %s has %d arguments for %d formals" caller callee (List.length args)
          (List.length formals);
      let env = List.mapi (fun k f -> (f, List.nth args k)) formals in
      let moved (l : Lives.life) =
        Lives.map l ~called:true
          ~who:(if l.called then l.who else Printf.sprintf "%s in %s" l.who callee)
          ~time:(fun e -> Add (at, subst_idx env e))
          ~supp:(Cover_supports.subst env l.supp) ()
      in
      List.map moved lives

let rec flat (p : S.prog) (rest : S.prog list) =
  match p with S.Skip -> rest | S.Seq (a, b) -> flat a (flat b rest) | p -> p :: rest

(* The lives of a sequence, in its frame: its own covers and those of the statements in it. *)
let rec sequence units (t : Track.t) (p : S.prog) : Lives.life list =
  let scope = Track.enter t in
  let rec groups = function
    | [] -> []
    | p :: q :: rest when split_decode ~decode_fit:units.decode_fit p q <> None ->
        Option.iter (Track.listed t scope) (split_decode ~decode_fit:units.decode_fit p q);
        groups rest
    | p :: rest ->
        let lives = statement units t scope p in
        let others = groups rest in
        if lives = [] then others else lives :: others
  in
  let within = groups (flat p []) in
  let own = List.map (fun l -> [ l ]) (Track.close t scope) in
  let groups = own @ within in
  Lives.compare_groups t.name groups;
  List.concat groups

and statement units t scope (p : S.prog) : Lives.life list =
  match p with
  | S.Skip | S.Seq _ -> [] (* [flat] leaves neither *)
  | S.Op o ->
      Track.listed t scope o;
      []
  | S.ForRange (_, _, _, _, S.Op o) when Ancilla_prepare.allocation p <> None ->
      (* one request in batches: the request of the whole range, at its first batch *)
      Option.iter
        (fun (_, _, whole) -> Track.listed t scope { o with sites = [ whole ] })
        (Ancilla_prepare.allocation p);
      []
  | S.ForRange (var, lo, hi, period, body) ->
      let lives = Track.in_loop t (var, lo, hi) (fun () -> sequence units t body) in
      if lives = [] then [] else Cover_trips.expand { unit_name = t.name; var; lo; hi; period } lives
  | S.Guard (_, body) | S.GuardNot (_, body) -> sequence units t body
  | S.Case (_, arms) -> List.concat_map (fun (_, arm) -> sequence units t arm) arms
  | S.Call (callee, args, at) ->
      Track.called t units.helpers callee args;
      if callee = t.name then [] else lives_of_call units ~caller:t.name callee args at

let rec calls_itself name : S.prog -> bool = function
  | S.Call (callee, _, _) -> callee = name
  | S.Seq (a, b) -> calls_itself name a || calls_itself name b
  | S.ForRange (_, _, _, _, b) | S.Guard (_, b) | S.GuardNot (_, b) -> calls_itself name b
  | S.Case (_, arms) -> List.exists (fun (_, b) -> calls_itself name b) arms
  | S.Skip | S.Op _ -> false

(* Every unit P6 scheduled, callees before callers, each with its formals, its scheduled body and the name the
   roles were recorded under. *)
let check ~(measure_ns : int) ?(decode_fit : int option)
    ((by_unit, helpers) : (string, Cover_roles.t) Hashtbl.t * (string, int array) Hashtbl.t)
    (scheduled : (string * string list * S.prog) list) : unit =
  let units = { decode_fit; helpers; summaries = Hashtbl.create 64 } in
  let read (name, formals, body) =
    let t = Track.start ~measure_ns name (Hashtbl.find_opt by_unit name) in
    let lives = sequence units t body in
    Track.finish t;
    if lives <> [] && calls_itself name body then
      fail "%s: it calls itself and %s is alive in it: the covers of two of its levels are not compared" name
        (List.hd lives).who;
    Hashtbl.replace units.summaries name (formals, lives)
  in
  List.iter (fun ((name, _, _) as unit_) -> Expand_env.under_requires name (fun () -> read unit_)) scheduled
