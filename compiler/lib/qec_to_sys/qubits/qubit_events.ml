(* The qubits of a schedule: the events of a body, its sites and what it lends to its callers. *)

open Gexpr
open Sysc_ir
module S = Sys_ast
module B = Sysc_box
open Qubit_scopes

let rec events (c : ctx) (calls : (string * B.itv list, unit) Hashtbl.t) (sc : scope) (p : S.prog) :
    event list * (int * int) =
  let out = ref [] in
  let here = ref 0 in
  let first = ref max_int and last = ref 0 in
  let spans lo hi =
    first := min !first lo;
    last := if hi = never || !last = never then never else max !last hi
  in
  let emit ?(notes = []) t d =
    if d <> 0 || notes <> [] then out := { at = t; order = !here; change = d; notes } :: !out
  in
  let late e = match snd (value sc e) with Some h -> h | None -> never in
  let after t d = if t = never || d = never then never else t + d in
  let next () =
    c.order <- c.order + 1;
    here := c.order
  in
  (* a closed region: its peak from [lo] to [hi]; [held]: its events swept (none: no event) *)
  let closed held lo hi =
    if lo <= hi then spans lo hi;
    match held with
    | Some (peak, net, lends) when lo <= hi ->
        emit ~notes:lends lo peak;
        if hi <> never then emit hi (net - peak)
    | _ -> ()
  in
  let swept evs = if evs = [] then None else Some (sweep evs) in
  let region (evs, (lo, hi)) = closed (swept evs) lo hi in
  let rec go (work : S.prog list) =
    match work with
    | [] -> ()
    | S.Skip :: rest -> go rest
    | S.Seq (a, b) :: rest -> go (a :: b :: rest)
    | S.Op o :: rest ->
        next ();
        let maintained = List.exists (fun (s : S.site) -> s.S.spauli <> None) o.S.sites in
        spans (lower sc o.S.at) (after (late o.S.at) (match c.hold o with Some d -> late d | None -> never));
        (match o.S.kind with
        | S.RequestAncilla n ->
            let k = upper "a request's size" sc n in
            let k =
              match c.patch with
              | Some (block, measure) when maintained && block > 0 -> k + ((k + block - 1) / block * measure)
              | _ -> k
            in
            emit (lower sc o.S.at) k
        | S.ReleaseAncilla n ->
            let k = lower sc n in
            let k =
              match c.patch with
              | Some (block, measure) when maintained && block > 0 -> k + (k / block * measure)
              | _ -> k
            in
            let t = late o.S.at in
            if t <> never then emit t (-k)
        | S.RequestMagic _ -> emit (lower sc o.S.at) (site_count sc o.S.work)
        | S.Premise n ->
            (* its declared workspace, from its start to its end *)
            let w = c.premise_workspace n in
            if w > 0 then begin
              emit (lower sc o.S.at) w;
              match c.hold o with
              | Some d ->
                  let t = after (late o.S.at) (late d) in
                  if t <> never then emit t (-w)
              | None -> ()
            end
        | _ -> ());
        go rest
    | (S.Guard (_, body) | S.GuardNot (_, body)) :: rest ->
        next ();
        let mine = !here in
        let inner = events c calls sc body in
        here := mine;
        region inner;
        go rest
    | S.Call (name, args, at) :: rest ->
        next ();
        let callee =
          match Hashtbl.find_opt c.gadgets name with
          | Some g -> g
          | None -> raise (Unknown ("a call of " ^ name))
        in
        if List.length args <> List.length callee.S.gformals then raise (Unknown ("the arity of " ^ name));
        let box = List.map (value sc) args in
        Hashtbl.replace calls (name, box) ();
        let h = held_at c callee box in
        let cenv = List.combine callee.S.gformals box @ c.params in
        let stop =
          match (snd (value sc at), B.upper cenv (fold callee.S.gspan)) with
          | Some t, Some s -> t + s
          | _ -> never
        in
        spans (lower sc at) stop;
        emit ~notes:[ (name, 0) ] (lower sc at) h.peak;
        if stop <> never then emit stop (h.net - h.peak);
        go rest
    | (S.ForRange (v, lo, hi, per, body) as loop) :: rest ->
        next ();
        let mine = !here in
        (* the trips: the bounds' difference simplified exactly, so that a base both share cancels *)
        let count_lo, count_hi = pointwise sc (Span_bounds.clean (Sub (hi, lo))) in
        (* a loop of zero or one trip over the enclosing loops' ranges (a presence loop, `x/2^k%2` of an
           enclosing index k) is one trip, as the VM's compressed walk charges it (its optional loop): a
           trip walked at its own index may read the bit 0 there *)
        let count_lo, count_hi =
          match count_hi with
          | Some 0
            when c.ranges <> []
                 && pointwise (over_ranges c sc) (Span_bounds.clean (Sub (hi, lo))) = (0, Some 1) ->
              (0, Some 1)
          | _ -> (count_lo, count_hi)
        in
        let first_lo, first_hi = value sc lo in
        let serial = S.declared_step v per in
        (match count_hi with
        | Some 0 -> ()
        | Some n
          when n = count_lo && first_hi = Some first_lo && n <= trip_limit && n * weight c body <= trip_work
          ->
            (* few trips at known positions: each at its own index, after the trips before it,
                a closed region like any trip (its peak from its first statement's start to
                its last statement's end); a trip starts no earlier than [early] and no later
                than [late] *)
            let early = ref 0 and late = ref (Some 0) in
            (* trips that are alike (`trips_alike`): the first is walked *)
            let alike = n > 1 && trips_alike c loop v per body in
            let first = ref None in
            for k = first_lo to first_lo + n - 1 do
              let trip () =
                let inner = scope ((v, B.point k) :: sc.env) in
                let evs, (lo, hi) =
                  inside c v (first_lo, Some (first_lo + n - 1)) (fun () -> events c calls inner body)
                in
                here := mine;
                (swept evs, lo, hi, value inner per)
              in
              let held, lo, hi, (p_lo, p_hi) =
                match !first with
                | Some t when not c.check_shared -> t
                | known ->
                    let t = trip () in
                    (match known with
                    | Some t0 when t0 <> t ->
                        failwith
                          (Printf.sprintf
                             "Sysc_qubits (SYSC_QUBITS_CHECK): trip %d of the loop over %s is not its first \
                              trip"
                             k v)
                    | _ -> ());
                    if alike then first := Some t;
                    t
              in
              closed held (lo + !early) (match !late with Some s when hi <> never -> hi + s | _ -> never);
              early := !early + p_lo;
              late := match (!late, p_hi) with Some s, Some p -> Some (s + p) | _ -> None
            done;
            (* per region: the calls of the body also over the loop's whole range *)
            if c.region && n > 1 then begin
              ignore (events c calls (scope ((v, (first_lo, Some (first_lo + n - 1))) :: sc.env)) body);
              here := mine
            end
        | _ ->
            let inner =
              scope ((v, (first_lo, Option.map (fun h -> max first_lo (h - 1)) (snd (value sc hi)))) :: sc.env)
            in
            let evs, (lo, hi) = inside c v (List.assoc v inner.env) (fun () -> events c calls inner body) in
            here := mine;
            if lo <= hi then begin
              let trips =
                match count_hi with
                | Some n -> n
                | None -> raise (Unknown ("the trips of the loop over " ^ v))
              in
              let stop =
                if hi = never then never
                else match snd (value inner per) with Some p -> hi + ((trips - 1) * p) | None -> never
              in
              spans lo stop;
              if evs <> [] then begin
                let peak, net, lends = sweep evs in
                (* a declared step: each trip lasts its own step, so the trips are serial *)
                let pitch = lower inner per in
                let overlap =
                  if serial then 1
                  else if hi = never || pitch <= 0 then trips
                  else min trips (max 1 ((hi - lo + pitch - 1) / pitch))
                in
                let kept = max 0 net in
                let others = ((overlap - 1) * peak) + ((trips - 1) * kept) in
                let total = if net >= 0 then trips * net else count_lo * net in
                emit ~notes:(List.map (fun (name, h) -> (name, h + others)) lends) lo (peak + others);
                if stop <> never then emit stop (total - (peak + others))
              end
            end);
        go rest
    | S.Case (sel, arms) :: rest ->
        next ();
        let mine = !here in
        let takes = B.selects sc.env sel in
        let blocks =
          List.filter_map
            (fun (j, body) ->
              if not (takes j) then None
              else
                match events c calls sc body with
                | evs, (lo, hi) when lo <= hi ->
                    let peak, net, lends = sweep evs in
                    Some (peak, net, lends, (lo, hi))
                | _ -> None)
            arms
        in
        here := mine;
        if blocks <> [] then begin
          let peak = List.fold_left (fun m (p, _, _, _) -> max m p) 0 blocks
          and net = List.fold_left (fun m (_, n, _, _) -> max m n) min_int blocks
          and lo = List.fold_left (fun m (_, _, _, (f, _)) -> min m f) max_int blocks
          and hi =
            List.fold_left
              (fun m (_, _, _, (_, l)) -> if m = never || l = never then never else max m l)
              0 blocks
          in
          spans lo hi;
          emit ~notes:(List.concat_map (fun (_, _, l, _) -> l) blocks) lo peak;
          if hi <> never then emit hi (net - peak)
        end;
        go rest
  in
  go [ p ];
  (!out, (!first, !last))

(* what one call of [g] whose formals lie in [box] holds *)
and held_at (c : ctx) (g : S.gadget) (box : B.itv list) : held =
  match Hashtbl.find_opt c.memo (g.S.gname, box) with
  | Some (Ok r) -> r
  | Some (Error m) -> raise (Unknown m)
  | None -> (
      if c.depth > 512 then raise (Unknown ("the depth of the calls under " ^ g.S.gname));
      let key = shared_key c g box in
      match Option.bind key (Hashtbl.find_opt c.shared) with
      | Some r when not c.check_shared ->
          Hashtbl.replace c.memo (g.S.gname, box) (Ok r);
          r
      | known -> (
          c.depth <- c.depth + 1;
          let r =
            try
              let calls = Hashtbl.create 8 in
              let saved = c.ranges in
              c.ranges <- [];
              let walked =
                Fun.protect
                  ~finally:(fun () -> c.ranges <- saved)
                  (fun () -> events c calls (scope (List.combine g.S.gformals box @ c.params)) g.S.gbody)
              in
              let peak, net, lends = sweep (fst walked) in
              Ok { peak; net; lends; calls = Hashtbl.fold (fun k () acc -> k :: acc) calls [] }
            with Unknown m -> Error m
          in
          c.depth <- c.depth - 1;
          Hashtbl.replace c.memo (g.S.gname, box) r;
          (match (known, r) with
          | Some k, Ok w when k = w -> ()
          | Some k, _ ->
              failwith
                (Printf.sprintf
                   "Sysc_qubits (SYSC_QUBITS_CHECK): %s at (%s) holds %s, and the walk it shares held peak \
                    %d, net %d"
                   g.S.gname
                   (String.concat ", " (List.map B.pretty box))
                   (match r with
                   | Ok w -> Printf.sprintf "peak %d, net %d" w.peak w.net
                   | Error m -> "no bound of " ^ m)
                   k.peak k.net)
          | None, _ -> ());
          (* a walk with no bound is not shared: each such instance is walked *)
          (match (key, r) with Some k, Ok r -> Hashtbl.replace c.shared k r | _ -> ());
          match r with Ok r -> r | Error m -> raise (Unknown m)))

(* Lent sites *)

(* The measure of a union of ranges [lo, hi). *)
let union (ranges : (int * int) list) : int =
  let total, _ =
    List.fold_left
      (fun (sum, reach) (lo, hi) -> if hi <= reach then (sum, reach) else (sum + hi - max lo reach, hi))
      (0, min_int) (List.sort compare ranges)
  in
  total

(* The sites of one register among [fps], at most: the sum of the entries' lengths or the
   union of their address ranges over [sc], whichever is smaller (None: an entry with no bound). *)
let sites sc (fps : Footprints.fp list) : int option =
  let sum =
    List.fold_left
      (fun acc (x : Footprints.fp) ->
        match (acc, snd (value sc (fold x.Footprints.flen))) with Some s, Some k -> Some (s + k) | _ -> None)
      (Some 0) fps
  in
  let ranges =
    List.fold_left
      (fun acc (x : Footprints.fp) ->
        match (acc, value sc (fold x.Footprints.fbase), snd (value sc (fold x.Footprints.flen))) with
        | Some l, (lo, Some hi), Some k -> Some ((lo, hi + k) :: l)
        | _ -> None)
      (Some []) fps
  in
  match (sum, Option.map union ranges) with
  | Some a, Some b -> Some (min a b)
  | Some a, None | None, Some a -> Some a
  | None, None -> None

(* The lent entries of a footprint: (data, ancilla).  An ancilla entry inside the unit's own
   frame (its address reads the frame formal) or inside a band the unit opens is private: it
   is counted live.  A data site is always lent. *)
let lent_entries (fps : Footprints.fp list) : Footprints.fp list * Footprints.fp list =
  let opened =
    List.filter (fun (x : Footprints.fp) -> x.Footprints.fspace = "ancilla" && x.Footprints.fopen) fps
  in
  let within (x : Footprints.fp) =
    List.exists
      (fun (o : Footprints.fp) ->
        let a = Linear_terms.span_of x.Footprints.fbase x.Footprints.flen
        and b = Linear_terms.span_of o.Footprints.fbase o.Footprints.flen in
        a.Linear_terms.sig_ = b.Linear_terms.sig_
        &&
        match (a.Linear_terms.len, b.Linear_terms.len) with
        | Some la, Some lb ->
            b.Linear_terms.lo <= a.Linear_terms.lo && a.Linear_terms.lo + la <= b.Linear_terms.lo + lb
        | _ ->
            a.Linear_terms.lo = b.Linear_terms.lo
            && Gexpr.equal_shared (fold x.Footprints.flen) (fold o.Footprints.flen))
      opened
  in
  let own (x : Footprints.fp) = List.mem Sysc_alloc.frame_anc (expr_vars x.Footprints.fbase) in
  ( List.filter (fun (x : Footprints.fp) -> x.Footprints.fspace = "data") fps,
    List.filter
      (fun (x : Footprints.fp) ->
        x.Footprints.fspace = "ancilla" && (not x.Footprints.fopen) && (not (own x)) && not (within x))
      fps )
