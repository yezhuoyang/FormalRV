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

type unit_records = { uw : ritem list; ur : ritem list }

let records ?only ~(machine : M.t) (f : S.sys_file) : records =
  let fresh () =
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
  in
  let st = fresh () in
  (* the statistics of the attempt in progress *)
  let cur = ref st in
  let absorb (a : records) =
    st.tiled <- st.tiled + a.tiled;
    st.order_proved <- st.order_proved + a.order_proved;
    st.order_open <- a.order_open @ st.order_open
  in
  let summaries : (string, unit_records) Hashtbl.t = Hashtbl.create 64 in
  let active : (string, unit) Hashtbl.t = Hashtbl.create 8 in
  let reg_of (r : S.rec_band) : string option =
    match r.S.rreg with S.CSyn -> Some "syndrome" | S.CRec -> Some "c" | S.CSrc _ -> None
  in
  let rec unit_ (g : S.gadget) : unit_records =
    match Hashtbl.find_opt summaries g.S.gname with
    | Some s -> s
    | None ->
        Hashtbl.replace active g.S.gname ();
        let body = Sys_census.gadget_body_for_export ~gadgets:f.S.gadgets g in
        let w, r = prof "L3" g.S.gname (fun () -> attempt g.S.gname body) in
        let w = l3t "merge_adjacent" (fun () -> merge_adjacent w) in
        if Sys.getenv_opt "SYSC_L3_TRACE" = Some g.S.gname then
          Printf.eprintf "[l3] %s\n  writes: %s\n  reads: %s\n%!" g.S.gname
            (String.concat "\n          " (List.map item_text w))
            (String.concat "\n          " (List.map item_text r));
        (* a callee's leftover `c` writes are not followed: no caller decodes them (an extractor's round unit
           writes its vertex and flux rows to a record band its caller decodes: Expand_extractor.extractor_unit) *)
        let w =
          if Expand_env.is_round_helper g.S.gname || Hashtbl.mem Window_slots.extractor_unit_records g.S.gname
          then w
          else List.filter has_syndrome w
        in
        Hashtbl.remove active g.S.gname;
        (* A unit that leaves both decode reads and writes of syndrome records unmatched failed
           to match inside itself: it is refused (Listing_report.listing_report), and its syndrome records
           are not handed to its callers (they would only grow there, call by call). *)
        let unmatched =
          (not (Expand_env.is_round_helper g.S.gname))
          && List.exists has_syndrome w && List.exists has_syndrome r
        in
        if unmatched then
          st.unmatched_units <-
            Printf.sprintf "%s: writes %s; decode reads %s" g.S.gname
              (String.concat " | " (List.map item_text w))
              (String.concat " | " (List.map item_text r))
            :: st.unmatched_units;
        let w = if unmatched then List.filter (fun x -> not (has_syndrome x)) w else w
        and r = if unmatched then List.filter (fun x -> not (has_syndrome x)) r else r in
        if (w <> [] || r <> []) && not (Expand_env.is_round_helper g.S.gname) then
          st.open_units <-
            Printf.sprintf "%s: writes %s; decode reads %s" g.S.gname
              (String.concat " | " (List.map item_text w))
              (String.concat " | " (List.map item_text r))
            :: st.open_units;
        let s = { uw = w; ur = r } in
        Hashtbl.replace summaries g.S.gname s;
        s
  (* A unit body: matched exactly, or, when syndrome records stay unmatched, again with
     0/1-trip writes taken as present. *)
  and attempt (name : string) (body : S.prog) : ritem list * ritem list =
    let run masked =
      let saved = !cur and was = !masked_slots in
      let local = fresh () in
      cur := local;
      masked_slots := masked;
      let res =
        Fun.protect
          ~finally:(fun () ->
            cur := saved;
            masked_slots := was)
          (fun () -> scope name body)
      in
      (local, res)
    in
    let closed (w, r) = (not (List.exists has_syndrome w)) && not (List.exists has_syndrome r) in
    let a, res = run false in
    if closed res then (
      absorb a;
      res)
    else begin
      let a', res' = run true in
      if closed res' then (
        absorb a';
        st.masked_units <- name :: st.masked_units;
        res')
      else (
        absorb a;
        res)
    end
  (* A body that leaves both decode reads and syndrome writes unmatched, whose index
     expressions read 0/1 indicators fixed in the body (`1 - y`, y reading no index the body
     binds: a pair of qubits that straddles a block, a presence): at every valuation of the
     body's free indices each indicator is 0 or 1.  The indicators are grouped by value (equal
     canonical keys, else equal by the prover), and the body's records match when they do in
     every assignment of 0 or 1 to the groups (at most 4, 16 cases), each substituted
     everywhere in the body.  Its other leftovers are kept as they are.  A case that does not
     match leaves the body as it was (refused by the caller's check when it stays open). *)
  and scope (name : string) (p : S.prog) : ritem list * ritem list =
    let res = scope_once name p in
    let local_failure (w, r) = List.exists has_syndrome w && List.exists has_syndrome r in
    let closed (w, r) = (not (List.exists has_syndrome w)) && not (List.exists has_syndrome r) in
    if not (local_failure res) then res
    else begin
      let bound = ref [] in
      let rec binders (q : S.prog) =
        match q with
        | S.Seq (a, b) ->
            binders a;
            binders b
        | S.ForRange (v, _, _, _, b) ->
            bound := v :: !bound;
            binders b
        | S.Guard (_, b) | S.GuardNot (_, b) -> binders b
        | S.Case (_, arms) -> List.iter (fun (_, b) -> binders b) arms
        | _ -> ()
      in
      binders p;
      let exprs = ref [] in
      ignore
        (S.map_indices
           (fun e ->
             exprs := e :: !exprs;
             e)
           p);
      let inds =
        List.filter (fun i -> not (List.exists (fun v -> Gexpr.mentions v i) !bound)) (indicators !exprs)
      in
      (* groups of equal value: the same canonical key, else proved equal *)
      let groups = ref [] in
      List.iter
        (fun i ->
          let ci = canon i in
          match
            List.find_opt
              (fun (rep, crep, _) -> crep = ci || try Sysc_prove.equal rep i with _ -> false)
              !groups
          with
          | Some (rep, crep, members) ->
              groups :=
                List.map (fun ((r', _, _) as g) -> if r' == rep then (rep, crep, i :: members) else g) !groups
          | None -> groups := (i, ci, [ i ]) :: !groups)
        inds;
      let groups = List.rev !groups in
      let k = List.length groups in
      if Sys.getenv_opt "SYSC_L3_CASES" = Some name then
        Printf.eprintf "[l3 cases] %s: %d indicators in %d groups%s%!" name (List.length inds) k
          (String.make 1 (Char.chr 10));
      if k = 0 || k > 4 then res
      else begin
        let saved = !cur in
        let all =
          List.for_all
            (fun mask ->
              let assign =
                List.concat
                  (List.mapi
                     (fun g (_, _, members) -> List.map (fun i -> (i, (mask lsr g) land 1)) members)
                     groups)
              in
              let q = unroll_small (S.map_indices (fun e -> fold (put_indicators assign (fold e))) p) in
              let local = fresh () in
              cur := local;
              let r = Fun.protect ~finally:(fun () -> cur := saved) (fun () -> scope_once name q) in
              (* a case's open orders (a decode not proved after its writes) are the body's *)
              saved.order_open <-
                List.map (fun m -> Printf.sprintf "%s (indicator case %d)" m mask) local.order_open
                @ saved.order_open;
              if Sys.getenv_opt "SYSC_L3_CASES" = Some name then
                Printf.eprintf "[l3 cases] %s case %d: %s%s%!" name mask
                  (if closed r then "closed"
                   else String.concat " | " (List.map item_text (List.filter has_syndrome (fst r @ snd r))))
                  (String.make 1 (Char.chr 10));
              closed r)
            (List.init (1 lsl k) Fun.id)
        in
        if all then
          ( List.filter (fun x -> not (has_syndrome x)) (fst res),
            List.filter (fun x -> not (has_syndrome x)) (snd res) )
        else res
      end
    end
  (* the leftover writes and decode reads of a body, after matching inside it *)
  and scope_once (name : string) (p : S.prog) : ritem list * ritem list =
    let ws = ref [] and rs = ref [] in
    let rec go (p : S.prog) =
      match p with
      | S.Skip -> ()
      | S.Seq (a, b) ->
          go a;
          go b
      | S.Op o -> (
          let band time origin (r : S.rec_band) =
            match reg_of r with
            | Some reg -> Some (RB { reg; lo = r.S.rbase; len = r.S.rlen; time = Some time; origin })
            | None -> None
          in
          match o.S.kind with
          | S.Measure _ ->
              ws :=
                List.filter_map
                  (band (fold (Add (o.S.at, Lit machine.M.measure_ns))) "a measurement")
                  o.S.writes
                @ !ws
          | S.ParityRecord _ ->
              ws :=
                List.filter_map
                  (band (fold (Add (o.S.at, Lit machine.M.frame_ns))) "a record parity")
                  o.S.writes
                @ !ws
          | S.Premise n ->
              let latency = Premise_decl.field (M.premise machine n) "latency" in
              ws := List.filter_map (band (fold (Add (o.S.at, Lit latency))) "a premise") o.S.writes @ !ws
          | S.DecodeSyndrome _ | S.DecodeSyndromeInput _ | S.DecodeSyndromeStreamed _ ->
              rs := List.filter_map (band o.S.at "a decode") o.S.reads @ !rs
          | _ -> ())
      | S.ForRange (v, lo, hi, per, b) ->
          let w, r = scope name b in
          let per = if S.declared_step v per || List.mem v (Sysc_ir.expr_vars per) then None else Some per in
          l3t "lift_loop" (fun () ->
              ws := List.rev_append (lift_loop ~write:true v lo hi per w) !ws;
              rs := List.rev_append (lift_loop ~write:false v lo hi per r) !rs)
      | S.Guard (_, b) | S.GuardNot (_, b) ->
          let w, r = scope name b in
          ws := List.rev_append w !ws;
          rs := List.rev_append r !rs
      | S.Case (sel, arms) ->
          List.iter
            (fun (j, b) ->
              let w, r = scope name b in
              let here = Qec_ast.idx_equal sel (Lit j) in
              let scale =
                List.map (function RB x -> RB { x with len = fold (Mul (here, x.len)) } | RF _ as x -> x)
              in
              ws := List.rev_append (scale w) !ws;
              rs := List.rev_append (scale r) !rs)
            arms
      | S.Call (n, args, at) -> (
          if Hashtbl.mem active n then () (* a self call: closed if this unit is (checked at its end) *)
          else
            match List.find_opt (fun (g : S.gadget) -> g.S.gname = n) f.S.gadgets with
            | None -> refusal "%s calls `%s`, which the listing does not define" name n
            | Some g ->
                let s = unit_ g in
                if s.uw <> [] || s.ur <> [] then begin
                  if List.length g.S.gformals <> List.length args then
                    refusal "%s calls `%s` with %d arguments for %d formals" name n (List.length args)
                      (List.length g.S.gformals);
                  let bind = List.combine g.S.gformals args in
                  let sub e = fold (subst_idx bind e) in
                  let inst (it : ritem) =
                    match map_item ~time:(fun t -> fold (Add (at, sub t))) sub it with
                    | RB b -> RB { b with origin = "a call of " ^ n }
                    | RF _ as x -> x
                  in
                  l3t "call inst" (fun () ->
                      ws := List.rev_append (List.map inst s.uw) !ws;
                      rs := List.rev_append (List.map inst s.ur) !rs)
                end)
    in
    go p;
    (* SYSC_L3_TRACE=<unit> (the program too): each scope's writes and decode reads before they
       are matched *)
    if Sys.getenv_opt "SYSC_L3_TRACE" = Some name then
      Printf.eprintf "[l3 scope] %s\n  writes: %s\n  reads: %s\n%!" name
        (String.concat " | " (List.map item_text (List.rev !ws)))
        (String.concat " | " (List.map item_text (List.rev !rs)));
    let fused = l3t "fuse_families" (fun () -> fuse_families (List.rev !ws)) in
    l3t "cancel" (fun () -> cancel !cur name fused (List.rev !rs))
  in
  List.iter (fun (g : S.gadget) -> if selected only g.S.gname then ignore (unit_ g)) f.S.gadgets;
  if Sys.getenv_opt "SYSC_PROFILE" = Some "1" then
    Hashtbl.iter (fun k v -> Printf.eprintf "[sysc]   L3 step %-20s %8.2f s\n%!" k v) l3_clock;
  if selected only "program" then begin
    let w, r = prof "L3" "program" (fun () -> attempt "program" f.S.body) in
    List.iter (fun i -> st.untiled <- ("program: " ^ item_text i) :: st.untiled) r;
    List.iter
      (fun i -> if has_syndrome i then st.undecoded <- ("program: " ^ item_text i) :: st.undecoded)
      (merge_adjacent w)
  end;
  st
