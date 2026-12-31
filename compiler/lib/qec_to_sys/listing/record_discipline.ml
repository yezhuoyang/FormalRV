(* L3: every decode reads the records that were written for it. *)

open Gexpr
module S = Sys_ast
module M = Sysc_machine
open Listing_walk
open Helper_check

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

type rband = { reg : string; lo : idx; len : idx; time : idx option; origin : string }

type ritem = RB of rband | RF of rfam
and rfam = { fv : string; flo : idx; fhi : idx; fper : idx option; fbody : ritem list }

let band_text (b : rband) = Printf.sprintf "%s[%s +%s]" b.reg (pp (fold b.lo)) (pp (fold b.len))

let rec item_text = function
  | RB b -> band_text b
  | RF f ->
      Printf.sprintf "for %s in [%s, %s): %s" f.fv (pp f.flo) (pp f.fhi)
        (String.concat ", " (List.map item_text f.fbody))

type records = {
  mutable tiled : int; (* decode bands tiled exactly by writes *)
  mutable order_proved : int;
  mutable order_open : string list (* a decode not proved to start after its writes *);
  mutable untiled : string list (* a decode band no chain of writes covers *);
  mutable undecoded : string list (* syndrome bits written and read by no decode *);
  mutable open_units : string list (* units whose leftover goes to their callers *);
  mutable masked_units : string list (* units matched with 0/1-trip writes taken as present *);
  mutable unmatched_units : string list (* units whose own decodes and writes stay unmatched *);
}

(* When set, a write under a loop of at most one trip counts as written.  A family extraction
   skips the members its mask excludes, and its decode still reads the whole declared band:
   the slots of excluded members are decoded and never written.  A unit that does not match
   exactly is matched again this way, and reported. *)
let masked_slots = ref false

let rec map_item ?time (f : idx -> idx) (i : ritem) : ritem =
  let ft = match time with Some g -> g | None -> f in
  match i with
  | RB b -> RB { b with lo = f b.lo; len = f b.len; time = Option.map ft b.time }
  | RF fm ->
      RF
        {
          fm with
          flo = f fm.flo;
          fhi = f fm.fhi;
          fper = Option.map f fm.fper;
          fbody = List.map (map_item ?time f) fm.fbody;
        }

let rec has_syndrome = function RB b -> b.reg = "syndrome" | RF f -> List.exists has_syndrome f.fbody
let binder_counter = ref 0

let fresh_binder () =
  incr binder_counter;
  Printf.sprintf "rv_l3_%d" !binder_counter

(* `len * |lo - at|` is zero: the band starts at `at` or is empty. *)
(* A valuation that separates two indices refutes their identity, so the prover need not be
   asked (it proves only identities true at every valuation; L3 asks it with no facts).  Two
   fixed valuations, each variable a value in 1..997 drawn from its name; an index that reads
   a table, divides by zero there or overflows is not evaluated. *)
let refuted (test : (idx -> int) -> bool) (es : idx list) : bool =
  let rec tables (e : idx) =
    match e with
    | Arr _ | TableMax _ | IfLt _ | RecBand _ -> true
    | Lit _ | Var _ -> false
    | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> tables a || tables b
    | Sum (_, n, b) -> tables n || tables b
  in
  (not (List.exists tables es))
  && List.exists
       (fun seed ->
         let env x = 1 + (Hashtbl.hash (x, seed) mod 997) in
         try test (Sysc_prove.eval_bounded env) with _ -> false)
       [ 1; 2 ]

(* A comparison of two indices that read 0/1 indicators `1 - y` (a presence, a block-boundary
   crossing `(x + 1)/B - x/B`, a level `1 - (s - 1)`): at every valuation each indicator is 0 or
   1, so the comparison holds when it holds with each indicator replaced by 0 and by 1, the same
   value on both sides (at most 3 indicators, 8 cases).  A case a valuation refutes ends the
   attempt without the prover. *)
let indicators (es : idx list) : idx list =
  let acc = ref [] in
  let rec go (e : idx) =
    match e with
    | Sub (Lit 1, y) when match y with Lit _ -> false | _ -> true ->
        if not (List.mem e !acc) then acc := e :: !acc
    | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) ->
        go a;
        go b
    | _ -> ()
  in
  List.iter (fun e -> go (fold e)) es;
  List.rev !acc

let rec put_indicators (assign : (idx * int) list) (e : idx) : idx =
  match List.assoc_opt e assign with
  | Some c -> Lit c
  | None -> (
      match e with
      | Add (a, b) -> Add (put_indicators assign a, put_indicators assign b)
      | Sub (a, b) -> Sub (put_indicators assign a, put_indicators assign b)
      | Mul (a, b) -> Mul (put_indicators assign a, put_indicators assign b)
      | Div (a, b) -> Div (put_indicators assign a, put_indicators assign b)
      | Mod (a, b) -> Mod (put_indicators assign a, put_indicators assign b)
      | Pow (a, b) -> Pow (put_indicators assign a, put_indicators assign b)
      | e -> e)

(* a = b (`Eq) or a >= b (`Ge), proved directly or by cases on the indicators *)
let by_cases (rel : [ `Eq | `Ge ]) (a : idx) (b : idx) : bool =
  let prove a b = match rel with `Eq -> Sysc_prove.equal a b | `Ge -> Sysc_prove.geq a b in
  let fails ev x y = match rel with `Eq -> ev x <> ev y | `Ge -> ev x < ev y in
  prove a b
  ||
  let fa = fold a and fb = fold b in
  let inds = indicators [ fa; fb ] in
  let k = List.length inds in
  k > 0 && k <= 3
  &&
  let cases =
    List.init (1 lsl k) (fun mask ->
        let assign = List.mapi (fun i ind -> (ind, (mask lsr i) land 1)) inds in
        (fold (put_indicators assign fa), fold (put_indicators assign fb)))
  in
  (not (List.exists (fun (x, y) -> refuted (fun ev -> fails ev x y) [ x; y ]) cases))
  && List.for_all (fun (x, y) -> prove x y) cases

(* A body's times shifted by k (its operations' and calls' starts; a loop's trips are placed
   from the loop's start, so its body's times shift with it). *)
let rec shift_times (k : idx) (p : S.prog) : S.prog =
  match p with
  | S.Skip -> S.Skip
  | S.Seq (a, b) -> S.Seq (shift_times k a, shift_times k b)
  | S.Op o -> S.Op { o with S.at = fold (Add (o.S.at, k)) }
  | S.ForRange (v, lo, hi, per, b) -> S.ForRange (v, lo, hi, per, shift_times k b)
  | S.Guard (bs, b) -> S.Guard (bs, shift_times k b)
  | S.GuardNot (bs, b) -> S.GuardNot (bs, shift_times k b)
  | S.Case (sel, arms) -> S.Case (sel, List.map (fun (j, b) -> (j, shift_times k b)) arms)
  | S.Call (n, args, at) -> S.Call (n, args, fold (Add (at, k)))

(* Loops of at most 4 literal trips written out: trip i is the body at v := i, its times
   shifted by (i - lo) periods (`flatten`'s reading of a loop). *)
let rec unroll_small (p : S.prog) : S.prog =
  match p with
  | S.Seq (a, b) -> S.Seq (unroll_small a, unroll_small b)
  | S.ForRange (v, lo, hi, per, b) when not (S.declared_step v per) -> (
      let b = unroll_small b in
      match (fold lo, fold hi) with
      | Lit l, Lit h when h - l <= 4 ->
          if h <= l then S.Skip
          else
            List.fold_left
              (fun acc i ->
                let trip =
                  shift_times
                    (fold (Mul (Lit (i - l), per)))
                    (S.map_indices (fun e -> fold (subst_idx [ (v, Lit i) ] e)) b)
                in
                match acc with S.Skip -> trip | _ -> S.Seq (acc, trip))
              S.Skip
              (List.init (h - l) (fun j -> l + j))
      | _ -> S.ForRange (v, lo, hi, per, b))
  | S.ForRange (v, lo, hi, per, b) -> S.ForRange (v, lo, hi, per, unroll_small b)
  | S.Guard (bs, b) -> S.Guard (bs, unroll_small b)
  | S.GuardNot (bs, b) -> S.GuardNot (bs, unroll_small b)
  | S.Case (sel, arms) -> S.Case (sel, List.map (fun (j, b) -> (j, unroll_small b)) arms)
  | p -> p

let starts_at (b : rband) (at : idx) : bool =
  (* refuted at a valuation where b starts elsewhere and is not empty *)
  (not
     (refuted
        (fun ev -> ev b.lo <> ev at && match fold b.len with Lit _ -> true | l -> ev l <> 0)
        [ b.lo; at; b.len ]))
  && (by_cases `Eq b.lo at
     ||
     match fold b.len with
     | Lit _ -> false
     | _ -> Sysc_prove.equal (Mul (b.len, Add (Sub (b.lo, at), Sub (at, b.lo)))) (Lit 0))

let canon (e : idx) : string = Polynomial_forms.canon_key (fold e)

(* Match the decode items of a scope against its write items; what is left of each. *)
(* SYSC_PROFILE=1: time inside L3's matching, by step (printed after the check) *)
let l3_clock : (string, float) Hashtbl.t = Hashtbl.create 8

let l3t (what : string) (f : unit -> 'a) : 'a =
  if Sys.getenv_opt "SYSC_PROFILE" <> Some "1" then f ()
  else begin
    let t0 = Unix.gettimeofday () in
    let r = f () in
    Hashtbl.replace l3_clock what
      (Unix.gettimeofday () -. t0 +. Option.value ~default:0.0 (Hashtbl.find_opt l3_clock what));
    r
  end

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
          if
            Expand_env.is_round_helper g.S.gname
            || Hashtbl.mem Expand_windows.extractor_unit_records g.S.gname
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

let reset () =
  masked_slots := false;
  binder_counter := 0;
  Hashtbl.reset l3_clock
