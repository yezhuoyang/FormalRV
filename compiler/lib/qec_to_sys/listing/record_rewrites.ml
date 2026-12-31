(* The measurement records of a listing: cancelling pairs, merging neighbours, lifting loops and fusing families. *)

open Gexpr
open Record_items

let rec cancel (st : records) (unit_name : string) (ws : ritem list) (rs : ritem list) :
    ritem list * ritem list =
  if rs = [] then (ws, rs)
  else begin
    let pool = Array.of_list ws in
    let used = Array.make (Array.length pool) false in
    let extra = ref [] in
    (* write bands by register and canonical base, for the common exact step *)
    let index : (string * string, int list) Hashtbl.t = Hashtbl.create 64 in
    Array.iteri
      (fun i w ->
        match w with
        | RB b ->
            let k = (b.reg, canon b.lo) in
            Hashtbl.replace index k (i :: Option.value ~default:[] (Hashtbl.find_opt index k))
        | RF _ -> ())
      pool;
    let symbolic =
      List.filter
        (fun i ->
          match pool.(i) with RB b -> ( match fold b.len with Lit _ -> false | _ -> true) | RF _ -> false)
        (List.init (Array.length pool) Fun.id)
    in
    let order (d : rband) (w : rband) =
      l3t "order" @@ fun () ->
      match (d.time, w.time) with
      | Some start, Some ready
        when by_cases `Ge start ready
             (* or one of the two bands is empty there *)
             || Sysc_prove.equal (Mul (Mul (d.len, w.len), Sub (ready, start))) (Lit 0) ->
          st.order_proved <- st.order_proved + 1
      | _ ->
          (* SYSC_L3_ORDER_TRACE=1: the two clocks of an open order, in full *)
          if Sys.getenv_opt "SYSC_L3_ORDER_TRACE" = Some "1" then
            Printf.eprintf "[l3 order] %s: %s written by %s\n  decode starts %s\n  write ready  %s\n%!"
              unit_name (band_text d) w.origin
              (match d.time with Some t -> pp (fold t) | None -> "(no clock)")
              (match w.time with Some t -> pp (fold t) | None -> "(no clock)");
          st.order_open <-
            Printf.sprintf "%s: %s decoded, written by %s" unit_name (band_text d) w.origin :: st.order_open
    in
    (* A group: decode bands laid end to end from `d`, and write bands laid end to end from
       the same base, until the two chains end together.  The writes are extended first; a
       longer group than needed is still an exact tiling of its decodes by its writes. *)
    let reads = Array.of_list rs in
    let read_used = Array.make (Array.length reads) false in
    (* a base equal to `at` in another form (canonical keys of large expressions differ with
       their nesting): proved equal, tried only when the canonical lookup finds nothing *)
    let eq_memo : (idx * idx, bool) Hashtbl.t = Hashtbl.create 64 in
    let proved_at (b : rband) (at : idx) =
      match Hashtbl.find_opt eq_memo (b.lo, at) with
      | Some r -> r
      | None ->
          let r = (not (refuted (fun ev -> ev b.lo <> ev at) [ b.lo; at ])) && by_cases `Eq b.lo at in
          Hashtbl.replace eq_memo (b.lo, at) r;
          r
    in
    let read_canon = Array.map (function RB b -> canon b.lo | RF _ -> "") reads in
    (* `starts_at` (one or two prover equalities) once per band and position *)
    let starts_memo : (idx * idx * idx, bool) Hashtbl.t = Hashtbl.create 64 in
    let starts_at (b : rband) (at : idx) =
      match Hashtbl.find_opt starts_memo (b.lo, b.len, at) with
      | Some r -> r
      | None ->
          let r = starts_at b at in
          Hashtbl.replace starts_memo (b.lo, b.len, at) r;
          r
    in
    let next_read (reg : string) (at : idx) : int option =
      let found = ref None in
      let ca = canon at in
      l3t "next_read canon" (fun () ->
          Array.iteri
            (fun i r ->
              if !found = None && not read_used.(i) then
                match r with
                | RB b when b.reg = reg && (read_canon.(i) = ca || starts_at b at) -> found := Some i
                | _ -> ())
            reads);
      if !found = None then
        l3t "next_read proved" (fun () ->
            Array.iteri
              (fun i r ->
                if !found = None && not read_used.(i) then
                  match r with RB b when b.reg = reg && proved_at b at -> found := Some i | _ -> ())
              reads);
      !found
    in
    let next_write (reg : string) (at : idx) : int option =
      l3t "next_write" @@ fun () ->
      match
        l3t "nw index" (fun () ->
            List.find_opt
              (fun i -> not used.(i))
              (Option.value ~default:[] (Hashtbl.find_opt index (reg, canon at))))
      with
      | Some i -> Some i
      | None -> (
          match
            l3t "nw symbolic" (fun () ->
                List.find_opt
                  (fun i ->
                    (not used.(i))
                    && match pool.(i) with RB b -> b.reg = reg && starts_at b at | RF _ -> false)
                  symbolic)
          with
          | Some i -> Some i
          | None ->
              l3t "nw proved" (fun () ->
                  List.find_opt
                    (fun i ->
                      (not used.(i))
                      && match pool.(i) with RB b -> b.reg = reg && proved_at b at | RF _ -> false)
                    (List.init (Array.length pool) Fun.id)))
    in
    let tile (self : int) (d : rband) : bool =
      let taken = ref [] and joined = ref [ self ] in
      read_used.(self) <- true;
      let rec step r_end w_end fuel =
        if l3t "step equal" (fun () -> canon r_end = canon w_end || by_cases `Eq r_end w_end) then true
        else if fuel = 0 then false
        else begin
          let write () =
            match next_write d.reg w_end with
            | Some i -> (
                used.(i) <- true;
                taken := i :: !taken;
                match pool.(i) with RB b -> Some (r_end, fold (Add (w_end, b.len))) | RF _ -> None)
            | None -> None
          in
          let read () =
            match next_read d.reg r_end with
            | Some j -> (
                read_used.(j) <- true;
                joined := j :: !joined;
                match reads.(j) with RB b -> Some (fold (Add (r_end, b.len)), w_end) | RF _ -> None)
            | None -> None
          in
          (* the chain that is behind is extended; the writes when that is not known *)
          let next =
            if l3t "step geq" (fun () -> by_cases `Ge w_end r_end) then
              match read () with Some x -> Some x | None -> write ()
            else match write () with Some x -> Some x | None -> read ()
          in
          match next with Some (r, w) -> step r w (fuel - 1) | None -> false
        end
      in
      (* an empty decode band reads nothing *)
      if step (fold (Add (d.lo, d.len))) d.lo 1_000_000 then begin
        List.iter
          (fun j ->
            match reads.(j) with
            | RB r -> List.iter (fun i -> match pool.(i) with RB b -> order r b | RF _ -> ()) !taken
            | RF _ -> ())
          !joined;
        st.tiled <- st.tiled + List.length !joined - 1;
        true
      end
      else begin
        List.iter (fun i -> used.(i) <- false) !taken;
        List.iter (fun j -> read_used.(j) <- false) !joined;
        false
      end
    in
    let family (fr : rfam) : bool =
      let candidates =
        List.filter
          (fun i ->
            (not used.(i))
            &&
            match pool.(i) with
            | RF fw -> Sysc_prove.equal fw.flo fr.flo && Sysc_prove.equal fw.fhi fr.fhi
            | RB _ -> false)
          (List.init (Array.length pool) Fun.id)
      in
      if candidates = [] then false
      else begin
        let bodies =
          List.concat_map
            (fun i ->
              match pool.(i) with
              | RF fw ->
                  List.map
                    (map_item (fun e -> if fw.fv = fr.fv then e else subst_idx [ (fw.fv, Var fr.fv) ] e))
                    fw.fbody
              | RB _ -> [])
            candidates
        in
        let before = st.order_proved in
        let left_w, left_r = cancel st unit_name bodies fr.fbody in
        if left_r <> [] then false
        else begin
          (* trip by trip the decode starts after the writes when it does at the first trip
             and its period is at least theirs *)
          List.iter
            (fun i ->
              match pool.(i) with
              | RF fw -> (
                  match (fr.fper, fw.fper) with
                  | Some pd, Some pw when Sysc_prove.geq pd pw -> ()
                  | _ ->
                      if st.order_proved > before then
                        st.order_open <-
                          Printf.sprintf
                            "%s: a decode loop over %s and its write loop have clocks not compared" unit_name
                            fr.fv
                          :: st.order_open)
              | RB _ -> ())
            candidates;
          List.iter (fun i -> used.(i) <- true) candidates;
          if left_w <> [] then extra := RF { fr with fbody = left_w } :: !extra;
          true
        end
      end
    in
    let left_r =
      List.filteri
        (fun j r ->
          read_used.(j)
          ||
          (* already part of an earlier group *)
          let ok = match r with RB d -> tile j d | RF fr -> family fr in
          if ok then (
            st.tiled <- st.tiled + 1;
            read_used.(j) <- true);
          ok)
        rs
    in
    let left_r =
      List.filteri (fun j _ -> not read_used.(j)) rs |> fun l ->
      ignore left_r;
      l
    in
    let left_w = List.filteri (fun i _ -> not used.(i)) (Array.to_list pool) @ List.rev !extra in
    (left_w, left_r)
  end

(* Adjacent write bands of literal length become one (a helper's bits `cbase + j`). *)
let merge_adjacent (ws : ritem list) : ritem list =
  let bands, rest =
    List.partition
      (function RB b -> ( match fold b.len with Lit _ -> true | _ -> false) | RF _ -> false)
      ws
  in
  let keyed =
    List.filter_map
      (function
        | RB b ->
            let t, c = Exact_forms.exact (fold b.lo) in
            Some ((b.reg, List.sort compare t), c, b)
        | RF _ -> None)
      bands
  in
  let sorted = List.stable_sort (fun (k, c, _) (k', c', _) -> compare (k, c) (k', c')) keyed in
  let latest a b =
    match (a, b) with
    | Some x, Some y -> (
        match (fold x, fold y) with
        | Lit p, Lit q -> Some (Lit (max p q))
        | _ -> if Sysc_prove.geq x y then Some x else if Sysc_prove.geq y x then Some y else None)
    | _ -> None
  in
  let merged =
    List.fold_left
      (fun acc (k, c, b) ->
        match acc with
        | (k', c', b') :: tl when k = k' && match fold b'.len with Lit n -> c' + n = c | _ -> false ->
            (k', c', { b' with len = fold (Add (b'.len, b.len)); time = latest b'.time b.time }) :: tl
        | _ -> (k, c, b) :: acc)
      [] sorted
  in
  List.rev_map (fun (_, _, b) -> RB b) merged @ rest

(* A scope's leftover, seen from outside the loop `for v in [lo, hi) every per`. *)
let lift_loop ~(write : bool) (v : string) (lo : idx) (hi : idx) (per : idx option) (items : ritem list) :
    ritem list =
  let count = fold (Sub (hi, lo)) in
  let mentions e = List.mem v (Sysc_ir.expr_vars e) in
  let at_first e = fold (subst_idx [ (v, lo) ] e) in
  let single = Sysc_ir.at_most_one lo hi in
  List.map
    (fun it ->
      let family () =
        let w = fresh_binder () in
        RF
          {
            fv = w;
            flo = lo;
            fhi = hi;
            fper = per;
            fbody = [ map_item (fun e -> if mentions e then subst_idx [ (v, Var w) ] e else e) it ];
          }
      in
      match it with
      | RF _ when single ->
          (* at most one trip: the family at that trip, every band times the trip count *)
          let count = if write && !masked_slots then Lit 1 else count in
          let rec scale = function
            | RB b ->
                RB
                  {
                    b with
                    lo = at_first b.lo;
                    len = fold (Mul (count, at_first b.len));
                    time = Option.map at_first b.time;
                  }
            | RF f -> RF { f with flo = at_first f.flo; fhi = at_first f.fhi; fbody = List.map scale f.fbody }
          in
          scale it
      | RF f
        when List.for_all (function RB _ -> true | RF _ -> false) f.fbody
             && (not (mentions f.flo))
             && not (mentions f.fhi) ->
          (* The two loops interchanged: a band of the inner family that the outer loop's trips
           lay end to end is one band per inner trip; if the inner trips then lay those end to
           end too, it is one band. *)
          let over_outer =
            List.map
              (function
                | RB b
                  when mentions b.lo
                       && (not (mentions b.len))
                       && starts_at
                            { b with lo = subst_idx [ (v, Add (Var v, Lit 1)) ] b.lo }
                            (Add (b.lo, b.len)) ->
                    Some
                      {
                        b with
                        lo = at_first b.lo;
                        len = fold (Mul (count, b.len));
                        time =
                          (match (b.time, per) with
                          | Some t, Some p when (not (mentions t)) && not (mentions p) ->
                              Some (if write then fold (Add (t, Mul (Sub (count, Lit 1), p))) else t)
                          | _ -> None);
                      }
                | _ -> None)
              f.fbody
          in
          if List.exists (fun x -> x = None) over_outer then family ()
          else begin
            let bands = List.filter_map Fun.id over_outer in
            let inner e = List.mem f.fv (Sysc_ir.expr_vars e) in
            let n_inner = fold (Sub (f.fhi, f.flo)) in
            let collapsed =
              List.map
                (fun b ->
                  if
                    inner b.lo
                    && (not (inner b.len))
                    && starts_at
                         { b with lo = subst_idx [ (f.fv, Add (Var f.fv, Lit 1)) ] b.lo }
                         (Add (b.lo, b.len))
                  then
                    Some
                      (RB
                         {
                           b with
                           lo = fold (subst_idx [ (f.fv, f.flo) ] b.lo);
                           len = fold (Mul (n_inner, b.len));
                           time =
                             (match (b.time, f.fper) with
                             | Some t, Some p when (not (inner t)) && not (inner p) ->
                                 Some (if write then fold (Add (t, Mul (Sub (n_inner, Lit 1), p))) else t)
                             | _ -> None);
                         })
                  else None)
                bands
            in
            if List.for_all (fun x -> x <> None) collapsed && List.length collapsed = 1 then
              Option.get (List.hd collapsed)
            else RF { f with fbody = List.map (fun b -> RB b) bands }
          end
      | RF _ -> family ()
      | RB b ->
          let timed = match b.time with Some t when not (mentions t) -> true | _ -> false in
          if single && write && !masked_slots then
            RB { b with lo = at_first b.lo; len = at_first b.len; time = (if timed then b.time else None) }
          else if single then
            RB
              {
                b with
                lo = at_first b.lo;
                len = fold (Mul (count, at_first b.len));
                time = (if timed then b.time else None);
              }
          else if
            mentions b.lo
            && (not (mentions b.len))
            && starts_at { b with lo = subst_idx [ (v, Add (Var v, Lit 1)) ] b.lo } (Add (b.lo, b.len))
          then
            RB
              {
                b with
                lo = at_first b.lo;
                len = fold (Mul (count, b.len));
                time =
                  (match (b.time, per) with
                  | Some t, Some p when timed && not (mentions p) ->
                      (* the last trip's write; the first trip's decode *)
                      Some (if write then fold (Add (t, Mul (Sub (count, Lit 1), p))) else t)
                  | _ -> None);
              }
          else family ())
    items

(* Write families over one range, trip by trip: their bands are merged where adjacent
   (two loops writing the even and the odd bits of one band), and a merged band whose base
   advances by its length over the trips becomes one band. *)
let fuse_families (ws : ritem list) : ritem list =
  let fams, rest =
    List.partition
      (function RF f -> List.for_all (function RB _ -> true | RF _ -> false) f.fbody | RB _ -> false)
      ws
  in
  let groups : (string * string, rfam list) Hashtbl.t = Hashtbl.create 8 in
  let order = ref [] in
  List.iter
    (function
      | RF f ->
          let k = (canon f.flo, canon f.fhi) in
          if not (Hashtbl.mem groups k) then order := k :: !order;
          Hashtbl.replace groups k (f :: Option.value ~default:[] (Hashtbl.find_opt groups k))
      | RB _ -> ())
    fams;
  let fused =
    List.concat_map
      (fun k ->
        match List.rev (Hashtbl.find groups k) with
        | [ f ] -> [ RF f ]
        | f0 :: _ as fs ->
            let count = fold (Sub (f0.fhi, f0.flo)) in
            (* every band under the first family's binder, its time the end of its last trip *)
            let bodies =
              List.concat_map
                (fun f ->
                  List.map
                    (fun it ->
                      match
                        map_item (fun e -> if f.fv = f0.fv then e else subst_idx [ (f.fv, Var f0.fv) ] e) it
                      with
                      | RB b ->
                          RB
                            {
                              b with
                              time =
                                (match (b.time, f.fper) with
                                | Some t, Some p when not (List.mem f0.fv (Sysc_ir.expr_vars t)) ->
                                    Some (fold (Add (t, Mul (Sub (count, Lit 1), p))))
                                | _ -> None);
                            }
                      | x -> x)
                    f.fbody)
                fs
            in
            let merged = merge_adjacent bodies in
            let mentions e = List.mem f0.fv (Sysc_ir.expr_vars e) in
            let whole, partial =
              List.partition
                (function
                  | RB b ->
                      mentions b.lo
                      && (not (mentions b.len))
                      && starts_at
                           { b with lo = subst_idx [ (f0.fv, Add (Var f0.fv, Lit 1)) ] b.lo }
                           (Add (b.lo, b.len))
                  | RF _ -> false)
                merged
            in
            List.map
              (function
                | RB b ->
                    RB
                      {
                        b with
                        lo = fold (subst_idx [ (f0.fv, f0.flo) ] b.lo);
                        len = fold (Mul (count, b.len));
                      }
                | x -> x)
              whole
            @
            if partial = [] then []
            else
              (* what does not close stays a family; its times are per trip no longer *)
              [
                RF
                  {
                    f0 with
                    fper = None;
                    fbody = List.map (function RB b -> RB { b with time = None } | x -> x) partial;
                  };
              ]
        | [] -> [])
      (List.rev !order)
  in
  rest @ fused
