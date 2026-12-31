(* Clifford frames, the quarter rotations that a frame holds, and conjugation by them. *)

open Gexpr
open Qppm_ast

exception Refused of string

let refuse message = raise (Refused message)

(* `frame-contracts` (C-frame): a quarter a callee exports and a caller imports has no capsule in
   the caller's scope; its [original] is this marker, and materializing it raises [Import_failed] with the callee,
   which then keeps its own exit flush. *)
exception Import_failed of string

let import_prefix = "frame-import:"
let import_marker callee = Call (import_prefix ^ callee, [], MapId)

let imported_from = function
  | Call (n, [], MapId)
    when String.length n > String.length import_prefix
         && String.sub n 0 (String.length import_prefix) = import_prefix ->
      Some (String.sub n (String.length import_prefix) (String.length n - String.length import_prefix))
  | _ -> None

(* `frame-families` (C-frame).  A frame element is a quarter alone ([Plain]), one quarter of
   a family over a loop index ([Fam]: the product over [fv] in [[flo, fhi)) of the family's quarters at [fv], whose
   trips commute: their wires are disjoint, or every axis is Z), or one quarter of an arm of a classically selected
   frame ([Sel]: the quarters of arm [true] apply when the selector holds, those of arm [false] when it does not).
   The quarters of one family, or of one selection, are adjacent in a frame and share its [fid] or [sid]. *)
type selector = Index of gpred | Record of csite

type ctx =
  | Plain
  | Fam of { fv : string; flo : gexpr; fhi : gexpr; fid : int }
  | Sel of { sel : selector; arm : bool; sid : int }

type quarter = { rotation : rot_sym; original : ast; ctx : ctx }

let plain q = q.ctx = Plain

type report = {
  absorbed : int;
  materialized : int;
  cancelled : int;
  conjugated_measurements : int;
  signed_measurements : int;
  boundaries : (string * int) list;
  families : int; (* `frame-families`: loops whose frame was carried as a family *)
  selections : int; (* joins whose arms' frames were carried as a selected frame *)
  splits : int; (* operations read as a classical choice the frame could not decide *)
}

let empty_report =
  {
    absorbed = 0;
    materialized = 0;
    cancelled = 0;
    conjugated_measurements = 0;
    signed_measurements = 0;
    boundaries = [];
    families = 0;
    selections = 0;
    splits = 0;
  }

let combine a b =
  {
    absorbed = a.absorbed + b.absorbed;
    materialized = a.materialized + b.materialized;
    cancelled = a.cancelled + b.cancelled;
    conjugated_measurements = a.conjugated_measurements + b.conjugated_measurements;
    signed_measurements = a.signed_measurements + b.signed_measurements;
    families = a.families + b.families;
    selections = a.selections + b.selections;
    splits = a.splits + b.splits;
    boundaries =
      List.fold_left
        (fun out (name, n) ->
          (name, n + Option.value ~default:0 (List.assoc_opt name out)) :: List.remove_assoc name out)
        a.boundaries b.boundaries;
  }

let canonical e = Prog.fold_e e
let site f = (f.reg, canonical f.qubit)
let unselected fs = List.for_all (fun f -> f.sel = None) fs

(* Only unconditional singleton clauses justify separation. Do not discard a
   quantifier, implication premise, or alternative of a disjunction. *)
let distinct_from_requires (clauses : Requires.t) =
  List.filter_map
    (fun clause ->
      match (clause.Requires.qvars, clause.premise, clause.disj) with
      | [], [], [ { Requires.rel = Requires.Ne | Requires.Lt; lhs; rhs } ] ->
          Some (canonical lhs, canonical rhs)
      | _ -> None)
    clauses

(* Only justified equality/separation may identify symbolic wires. Distinctness
   comes from the original P3 run's gate preconditions, not differing names. *)
let sites ?(distinct = []) ?(bounds = []) axes =
  let all = List.sort_uniq compare (List.concat_map (List.map site) axes) in
  let rec check = function
    | [] -> ()
    | (reg, a) :: rest ->
        List.iter
          (fun (reg', b) ->
            if reg = reg' then
              let closed e = Prog.closed_e e in
              if closed a && closed b then (
                if Prog.eval0 a = Prog.eval0 b then refuse "different expressions name the same closed wire")
              else if
                not
                  (Ppmc.known_distinct distinct a b
                  ||
                  try
                    Nat_inequality.le ~hyps:bounds ~monus:true (Add (a, Lit 1)) b
                    || Nat_inequality.le ~hyps:bounds ~monus:true (Add (b, Lit 1)) a
                  with Gexpr.Refused _ -> false)
              then refuse "symbolic wire separation is unresolved")
          rest;
        check rest
  in
  check all;
  all

let pauli keys fs =
  if not (unselected fs) then refuse "record-selected Pauli factors need a runtime frame";
  let p = Surgery_algebra.mk (List.length keys) in
  List.iter
    (fun f ->
      let rec index i = function
        | [] -> refuse "Pauli support is absent from the frame basis"
        | x :: xs -> if x = site f then i else index (i + 1) xs
      in
      Surgery_algebra.add_letter p (index 0 keys) (Surgery_algebra.code_pauli f.kind))
    fs;
  p

let factors keys p =
  let y = ref 0 in
  let fs =
    List.filter_map
      (fun (i, (reg, qubit)) ->
        let x = Surgery_algebra.get p.Surgery_algebra.x i and z = Surgery_algebra.get p.Surgery_algebra.z i in
        if x && z then incr y;
        if x || z then Some { reg; qubit; sel = None; kind = (if x && z then Y else if x then X else Z) }
        else None)
      (List.mapi (fun i k -> (i, k)) keys)
  in
  match (p.Surgery_algebra.e - !y) land 3 with
  | 0 -> (false, fs)
  | 2 -> (true, fs)
  | _ -> refuse "conjugation produced a non-Hermitian Pauli"

(* A guarded body, dropped when it is empty (the reader refuses an empty `when`). *)
let cond c b = if Passes.flat b = Nop then Nop else Cond (c, b)
let cond_not c b = if Passes.flat b = Nop then Nop else CondNot (c, b)

(* A leaf the frame does not decide is read as a classical choice ([split_leaf] in [fixed]): [Choose] on a selected
   frame's selector, each arm read under that arm's quarters; [Range (g, b, lo, hi)] on whether wire [g] is one of a
   family's wires b + fv, fv in [lo, hi), each arm read with that fact. *)
type split = Choose of selector * int | Range of gexpr * gexpr * gexpr * gexpr

exception Split of split

(* The quarters of [frame] (newest first) that share its head's family or selection, and the rest. *)
let take_group frame =
  let same a b =
    match (a.ctx, b.ctx) with Fam x, Fam y -> x.fid = y.fid | Sel x, Sel y -> x.sid = y.sid | _ -> false
  in
  match frame with
  | [] -> ([], [])
  | q :: _ ->
      let rec go acc = function
        | x :: rest when same q x -> go (x :: acc) rest
        | rest -> (List.rev acc, rest)
      in
      go [] frame

(* A family's wires are b + fv on the data register; its bases b. *)
let family_bases fv (group : quarter list) =
  List.sort_uniq compare
    (List.concat_map
       (fun q ->
         List.filter_map
           (fun (f : pfactor) ->
             if f.reg = Q && Prog.mentions_e fv f.qubit then
               Some (canonical (Grid_layers.subst fv (Lit 0) f.qubit))
             else None)
           q.rotation.raxis)
       group)

(* Whether wire [g] is b + fv for some fv in [lo, hi), decided under [bounds]; [In] gives that fv as g - b. *)
type member = In of gexpr | Out | Unknown

let member ~bounds b lo hi g =
  let le a c = try Nat_inequality.le ~hyps:bounds ~monus:true a c with Gexpr.Refused _ -> false in
  let low = Add (b, lo) and high = Add (b, hi) in
  if le low g && le (Add (g, Lit 1)) high then In (canonical (Sub (g, b)))
  else if le (Add (g, Lit 1)) low || le high g then Out
  else Unknown

(* The rotation IR uses U=exp(-/+ i pi A/4) for rneg=false/true
   (PauliRotation.Correctness.SingleQubitRows). U^dag P U=P when commuting
   and +/- i A P otherwise. Newest frame rotation is conjugated first. *)
let conjugate_one ~distinct ~bounds q (negative, fs) =
  if Ppmc.commutes_d distinct q.rotation.raxis fs = Some true then (negative, fs)
  else begin
    let keys = sites ~distinct ~bounds [ fs; q.rotation.raxis ] in
    let p = pauli keys fs and a = pauli keys q.rotation.raxis in
    if Surgery_algebra.commute a p then (negative, fs)
    else begin
      Surgery_algebra.mul_into a p;
      a.e <- (a.e + if q.rotation.rneg then 3 else 1) land 3;
      let sign, fs = factors keys a in
      (negative <> sign, fs)
    end
  end

(* A family's trips commute, so a product is read through the trips whose wires it touches, each trip its quarters
   at fv = g - b, the wire b + fv written as g itself.  A product with a wire the family may or may not hold raises
   [Split (Range ...)]; two trips not proved equal or apart are refused. *)
let conjugate_family ~distinct ~bounds fv flo fhi group (negative, fs) =
  let bases = family_bases fv group in
  let trips = ref [] in
  List.iter
    (fun (x : pfactor) ->
      if x.reg = Q then
        List.iter
          (fun b ->
            match member ~bounds b flo fhi x.qubit with
            | In t ->
                if not (List.exists (fun (t', _, _) -> t' = t) !trips) then trips := (t, b, x.qubit) :: !trips
            | Out -> ()
            | Unknown -> raise (Split (Range (x.qubit, b, flo, fhi))))
          bases)
    fs;
  let le a c = try Nat_inequality.le ~hyps:bounds ~monus:true a c with Gexpr.Refused _ -> false in
  List.iteri
    (fun i (t, _, _) ->
      List.iteri
        (fun j (t', _, _) ->
          if i < j && not (le (Add (t, Lit 1)) t' || le (Add (t', Lit 1)) t) then
            refuse "two trips of a family are not proved apart")
        !trips)
    !trips;
  List.fold_left
    (fun acc (t, b, g) ->
      let facts = (Add (b, flo), g) :: (Add (g, Lit 1), Add (b, fhi)) :: bounds in
      let at (f : pfactor) =
        if f.reg <> Q || not (Prog.mentions_e fv f.qubit) then f
        else
          let b' = canonical (Grid_layers.subst fv (Lit 0) f.qubit) in
          { f with qubit = (if b' = b then g else canonical (Add (b', t))) }
      in
      let instance =
        List.map
          (fun q ->
            { q with rotation = { q.rotation with raxis = List.map at q.rotation.raxis }; ctx = Plain })
          group
      in
      List.fold_left (fun acc q -> conjugate_one ~distinct ~bounds:facts q acc) acc instance)
    (negative, fs) !trips

let conjugate ?(distinct = []) ?(bounds = []) (frame : quarter list) fs =
  if not (unselected fs) then refuse "record-selected Pauli factors need a runtime frame";
  let rec go acc = function
    | [] -> acc
    | q :: rest when plain q -> go (conjugate_one ~distinct ~bounds q acc) rest
    | q :: _ as frame -> (
        let group, rest = take_group frame in
        match q.ctx with
        | Sel { sel; sid; _ } -> raise (Split (Choose (sel, sid)))
        | Fam { fv; flo; fhi; _ } -> go (conjugate_family ~distinct ~bounds fv flo fhi group acc) rest
        | Plain -> assert false)
  in
  go (false, fs) frame

(* A Clifford whose symplectic action fixes every X/Z generator is a Pauli,
   up to global phase. Its signs give the Pauli's Z/X components respectively.
   Reuse the same exact signed conjugation as identity recognition; unresolved
   aliases or a genuinely non-Pauli Clifford remain materialized capsules. *)
let pauli_frame ?(distinct = []) ?(bounds = []) frame =
  if not (List.for_all plain frame) then None
  else
    try
      let keys = sites ~distinct ~bounds (List.map (fun q -> q.rotation.raxis) frame) in
      let factors =
        List.filter_map
          (fun (reg, qubit) ->
            let sign kind =
              let f = { reg; qubit; kind; sel = None } in
              let negative, axis = conjugate ~distinct ~bounds frame [ f ] in
              if axis <> [ f ] then refuse "Clifford frame is not a Pauli";
              negative
            in
            let z = sign X and x = sign Z in
            if (not x) && not z then None
            else Some { reg; qubit; sel = None; kind = (if x && z then Y else if x then X else Z) })
          keys
      in
      Some factors
    with Refused _ -> None

let identity ?(distinct = []) ?(bounds = []) frame = pauli_frame ~distinct ~bounds frame = Some []

(* Reuse R1's existing quarter recognizer. Require the generated private M
   records and unselected data axes; no ancilla frame may cross preparation.
   The inventory may opt into ancilla axes; transformation callers never do. *)
let take_quarter ?(data_only = true) p =
  match Fused_two_qubit.spine_take 5 p with
  | Some ((PrepMagic (YPlus, _) :: MeasP (fs, r0) :: MeasP (_, r1) :: _ as five), rest)
    when List.length fs >= 2 && r0.creg = M && r1.creg = M ->
      let axis = List.filteri (fun i _ -> i < List.length fs - 1) fs in
      if
        (not (List.for_all (fun f -> ((not data_only) || f.reg = Q) && f.sel = None) axis))
        || not (Fused_ccz.quarter_items axis false five)
      then None
      else begin
        match Fused_two_qubit.spine_take 1 rest with
        | Some ([ FrameP fs' ], tail) when fs' = axis ->
            Some
              ( {
                  rotation = { rneg = true; rexp = Lit 2; raxis = axis };
                  original = seq_all (five @ [ FrameP fs' ]);
                  ctx = Plain;
                },
                tail )
        | _ ->
            Some
              ( {
                  rotation = { rneg = false; rexp = Lit 2; raxis = axis };
                  original = seq_all five;
                  ctx = Plain;
                },
                rest )
      end
  | _ -> None

let signed_measure negative fs dst =
  if not negative then MeasP (fs, dst)
  else
    match fs with
    | [] -> refuse "negative identity measurement needs an explicit constant record"
    | f :: _ ->
        (* Q anticommutes with P, so Q (I +/- P) Q = I -/+ P. This preserves
         the recorded bit and post-measurement state without a record rewrite. *)
        let anti = { f with kind = (match f.kind with X -> Z | Y | Z -> X) } in
        seq_all [ FrameP [ anti ]; MeasP (fs, dst); FrameP [ anti ] ]
