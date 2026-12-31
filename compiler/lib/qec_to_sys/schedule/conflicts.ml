(* P6 schedule, conflicts between the items of a segment. *)

open Gexpr
open Sysc_ir
open Service_demand
open Dependences
open Footprints
open Packed_items

type placed = {
  p_item : item;
  p_t : int;
  p_dur : int;
  p_end : int; (* a route: the end of the last gate it licenses *)
  p_d : int array;
  p_dl : int;
}
(* services; live-ancilla change at its start *)

(* How long before a segment's start its items hold decoders *)
let seg_lead (seg : placed list) : int =
  List.fold_left (fun m x -> if x.p_d.(2) > 0 then max m (item_lead x.p_item - x.p_t) else m) 0 seg

(* What the last `schedule` produced: its number of barriers and its segments' operations
   (a packed call's live release is a separate entry of zero duration). *)
let last_body : (int * placed list list) ref = ref (0, [])

(* The one segment of the last loop of at most one trip (a presence) that was scheduled,
   when its body was one segment: a loop whose trip is only such a presence may be pipelined
   as if the presence were taken (absent trips only lighten the load). *)
let last_presence : placed list option ref = ref None

let call_accesses ctx (name : string) (args : idx list) : access list =
  match Hashtbl.find_opt footprints name with
  | Some (Some fps) ->
      let sub = List.combine (Hashtbl.find ctx.formals name) args in
      List.map
        (fun f ->
          {
            space = f.fspace;
            write = f.fwrite;
            sp = Linear_terms.span_of (fold (subst_idx sub f.fbase)) (fold (subst_idx sub f.flen));
          })
        fps
  | _ -> refuse "a packed call `%s` has no footprint" name

let item_accesses ctx ?(shift = []) (it : item) : access list =
  match it with
  | SOp (o, _) ->
      let o =
        match shift with
        | [] -> o
        | sub -> ( match Unit_rewrites.subst_prog sub (Op o) with Op o' -> o' | _ -> o)
      in
      accesses ctx o
  | SCall pk ->
      if shift = [] then pk.pacc
      else
        let memo = IndexNodes.create 16 in
        call_accesses ctx pk.pname (List.map (fun a -> fold (subst_idx ~memo shift a)) pk.pargs)
  | SLoop lp ->
      if shift = [] then lp.lacc
      else
        (* one memo over the entries: their shared subterms are substituted once *)
        let memo = IndexNodes.create 64 in
        List.map
          (fun f ->
            {
              space = f.fspace;
              write = f.fwrite;
              sp =
                Linear_terms.span_of
                  (fold (subst_idx ~memo shift f.fbase))
                  (fold (subst_idx ~memo shift f.flen));
            })
          lp.lfps

(* An item's accesses for a window log (`entry_windows`): an operation's are read off its footprint,
   so that they carry the signatures of the footprint's entries.  `accesses` reads a parity family
   with its binder in the signature, where the footprint has the hull over the binder. *)
let window_accesses ctx (it : item) : access list =
  match it with
  | SOp (o, _) -> (
      match op_footprint o with Some fps -> List.map access_of fps | None -> item_accesses ctx it)
  | SCall _ | SLoop _ -> item_accesses ctx it

let conflict ?(member_a = fun _ -> false) ?(member_b = fun _ -> false) (a : access list) (b : access list) :
    bool =
  (* `member_a p` / `member_b q`: the access is to its trip's member block of a family loop;
     two trips' member blocks are distinct *)
  let ai = List.mapi (fun i x -> (i, x)) a and bi = List.mapi (fun i x -> (i, x)) b in
  List.exists
    (fun (i, (x : access)) ->
      List.exists
        (fun (j, (y : access)) ->
          x.space = y.space && (x.write || y.write)
          && Address_separation.may_overlap x.sp y.sp
          && not (member_a i && member_b j))
        bi)
    ai

(* Conflicts of many items at once

   `conflict_matrix` answers `conflict` for every pair of two item lists together, without
   comparing every access of one with every access of the other.  `Address_separation.may_overlap` is
   decided by the two spans' lengths and signatures:
   * a length 0 never overlaps;
   * a symbolic length (`None`) overlaps every span of nonzero length;
   * two positive literal lengths of one signature overlap exactly when their intervals do;
   * two positive literal lengths of different signatures overlap unless `separated` proves
     them apart (the prover, one call per distinct pair of spans);
   * a negative literal length overlaps nothing of its own signature and every nonzero span
     of another (`may_overlap`'s last case).
   Accesses are grouped by space; within a space the same-signature intervals are swept in
   coordinate order (each interval start meets the intervals open there), and the prover is
   asked only about distinct span pairs whose item pairs are not settled yet.  An access pair
   counts when one of the two writes and not both are member blocks (`conflict`'s rule), so
   the result is `conflict ~member_a:(member_a i) ~member_b:(member_b j) a.(i) b.(j)` for every
   pair, the same answer, with `may_overlap` asked only where that answer needs it. *)
type centry = { c_item : int; c_w : bool; c_m : bool; c_sp : Linear_terms.span }

(* A matrix of booleans, a bit an entry.  `bool array array` takes a word an entry, 8 n^2 bytes for
   a loop body of n items (IonQ's bodies of thousands of items: gigabytes for one loop). *)
module Bitmat = struct
  type t = { cols : int; bits : Bytes.t }

  let create (rows : int) (cols : int) : t = { cols; bits = Bytes.make (((rows * cols) + 7) / 8) '\000' }

  let get (m : t) (i : int) (j : int) : bool =
    let k = (i * m.cols) + j in
    Char.code (Bytes.get m.bits (k lsr 3)) land (1 lsl (k land 7)) <> 0

  let set (m : t) (i : int) (j : int) : unit =
    let k = (i * m.cols) + j in
    let b = k lsr 3 in
    Bytes.set m.bits b (Char.unsafe_chr (Char.code (Bytes.get m.bits b) lor (1 lsl (k land 7))))

  (* the bits past the last entry are never set *)
  let any (m : t) : bool = Bytes.exists (fun c -> c <> '\000') m.bits

  let count (m : t) : int =
    let n = ref 0 in
    Bytes.iter
      (fun c ->
        let x = ref (Char.code c) in
        while !x <> 0 do
          incr n;
          x := !x land (!x - 1)
        done)
      m.bits;
    !n
end

let conflict_matrix ?(member_a = fun _ _ -> false) ?(member_b = fun _ _ -> false) ~(skip_a : int -> bool)
    ~(skip_b : int -> bool) (a : access list array) (b : access list array) : Bitmat.t =
  let na = Array.length a and nb = Array.length b in
  let res = Bitmat.create na nb in
  (* per space: the entries of each side, zero lengths dropped (they overlap nothing) *)
  let spaces : (string, centry list ref * centry list ref) Hashtbl.t = Hashtbl.create 8 in
  let side sp =
    match Hashtbl.find_opt spaces sp with
    | Some s -> s
    | None ->
        let s = (ref [], ref []) in
        Hashtbl.replace spaces sp s;
        s
  in
  let gather skip member (arr : access list array) pick =
    Array.iteri
      (fun i l ->
        if not (skip i) then
          List.iteri
            (fun p (x : access) ->
              if x.sp.Linear_terms.len <> Some 0 then begin
                let r = pick (side x.space) in
                r := { c_item = i; c_w = x.write; c_m = member i p; c_sp = x.sp } :: !r
              end)
            l)
      arr
  in
  gather skip_a member_a a fst;
  gather skip_b member_b b snd;
  let eligible (x : centry) (y : centry) = (x.c_w || y.c_w) && not (x.c_m && y.c_m) in
  (* the four classes of an entry: write, member *)
  let cls (e : centry) = (if e.c_w then 2 else 0) + if e.c_m then 1 else 0 in
  let cls_ok ca cb = (ca >= 2 || cb >= 2) && not (ca land 1 = 1 && cb land 1 = 1) in
  Hashtbl.iter
    (fun _ (xs, ys) ->
      let xs = List.rev !xs and ys = List.rev !ys in
      if xs <> [] && ys <> [] then begin
        let kind (e : centry) =
          match e.c_sp.Linear_terms.len with None -> `Sym | Some n when n > 0 -> `Pos | Some _ -> `Neg
        in
        (* a negative length (never seen in practice): every pair it takes part in, directly *)
        let negx = List.filter (fun e -> kind e = `Neg) xs
        and negy = List.filter (fun e -> kind e = `Neg) ys in
        List.iter
          (fun x ->
            List.iter
              (fun y ->
                if
                  (not (Bitmat.get res x.c_item y.c_item))
                  && eligible x y
                  && Address_separation.may_overlap x.c_sp y.c_sp
                then Bitmat.set res x.c_item y.c_item)
              ys)
          negx;
        List.iter
          (fun y ->
            List.iter
              (fun x ->
                if
                  kind x <> `Neg
                  && (not (Bitmat.get res x.c_item y.c_item))
                  && eligible x y
                  && Address_separation.may_overlap x.c_sp y.c_sp
                then Bitmat.set res x.c_item y.c_item)
              xs)
          negy;
        let xs = List.filter (fun e -> kind e <> `Neg) xs and ys = List.filter (fun e -> kind e <> `Neg) ys in
        (* symbolic lengths: every eligible pair with a nonzero span *)
        let items_of side_l n =
          let all = Array.init 4 (fun _ -> Array.make n false)
          and sym = Array.init 4 (fun _ -> Array.make n false) in
          List.iter
            (fun e ->
              all.(cls e).(e.c_item) <- true;
              if kind e = `Sym then sym.(cls e).(e.c_item) <- true)
            side_l;
          (all, sym)
        in
        let has_sym = List.exists (fun e -> kind e = `Sym) in
        if has_sym xs || has_sym ys then begin
          let ax, sx = items_of xs na and ay, sy = items_of ys nb in
          for ca = 0 to 3 do
            for cb = 0 to 3 do
              if cls_ok ca cb then begin
                for i = 0 to na - 1 do
                  if sx.(ca).(i) then
                    for j = 0 to nb - 1 do
                      if ay.(cb).(j) then Bitmat.set res i j
                    done
                  else if ax.(ca).(i) then
                    for j = 0 to nb - 1 do
                      if sy.(cb).(j) then Bitmat.set res i j
                    done
                done
              end
            done
          done
        end;
        (* positive literal lengths, by signature *)
        let by_sig l =
          let t = Hashtbl.create 8 in
          List.iter
            (fun e ->
              if kind e = `Pos then begin
                let s = e.c_sp.Linear_terms.sig_ in
                Hashtbl.replace t s (e :: Option.value ~default:[] (Hashtbl.find_opt t s))
              end)
            l;
          t
        in
        let sx = by_sig xs and sy = by_sig ys in
        (* one signature: a sweep over interval ends and starts (an end before a start at one
         coordinate: [lo, hi) are half open); a start meets every item open on the other side *)
        Hashtbl.iter
          (fun s xl ->
            match Hashtbl.find_opt sy s with
            | None -> ()
            | Some yl ->
                let ev = ref [] in
                let add side (e : centry) =
                  let lo = e.c_sp.Linear_terms.lo and n = Option.get e.c_sp.Linear_terms.len in
                  ev := (lo + n, 0, side, e) :: (lo, 1, side, e) :: !ev
                in
                List.iter (add 0) xl;
                List.iter (add 1) yl;
                let ev =
                  List.sort
                    (fun (c1, k1, _, _) (c2, k2, _, _) -> if c1 <> c2 then compare c1 c2 else compare k1 k2)
                    !ev
                in
                let open_x = Array.init 4 (fun _ -> Array.make na 0)
                and open_y = Array.init 4 (fun _ -> Array.make nb 0) in
                let live_x = Array.make 4 0 and live_y = Array.make 4 0 in
                List.iter
                  (fun (_, k, side, e) ->
                    let c = cls e in
                    if k = 0 then begin
                      if side = 0 then (
                        open_x.(c).(e.c_item) <- open_x.(c).(e.c_item) - 1;
                        live_x.(c) <- live_x.(c) - 1)
                      else (
                        open_y.(c).(e.c_item) <- open_y.(c).(e.c_item) - 1;
                        live_y.(c) <- live_y.(c) - 1)
                    end
                    else begin
                      if side = 0 then begin
                        for cb = 0 to 3 do
                          if live_y.(cb) > 0 && cls_ok c cb then
                            Array.iteri (fun j k -> if k > 0 then Bitmat.set res e.c_item j) open_y.(cb)
                        done;
                        open_x.(c).(e.c_item) <- open_x.(c).(e.c_item) + 1;
                        live_x.(c) <- live_x.(c) + 1
                      end
                      else begin
                        for ca = 0 to 3 do
                          if live_x.(ca) > 0 && cls_ok ca c then
                            Array.iteri (fun i k -> if k > 0 then Bitmat.set res i e.c_item) open_x.(ca)
                        done;
                        open_y.(c).(e.c_item) <- open_y.(c).(e.c_item) + 1;
                        live_y.(c) <- live_y.(c) + 1
                      end
                    end)
                  ev)
          sx;
        (* different signatures: the prover, once per distinct pair of spans whose item pairs
         are not all settled *)
        let distinct t =
          Hashtbl.fold
            (fun s l acc ->
              let d = Hashtbl.create 16 in
              List.iter
                (fun (e : centry) ->
                  let key = (e.c_sp.Linear_terms.lo, Option.get e.c_sp.Linear_terms.len) in
                  Hashtbl.replace d key (e :: Option.value ~default:[] (Hashtbl.find_opt d key)))
                l;
              (s, Hashtbl.fold (fun k es acc -> (k, es) :: acc) d []) :: acc)
            t []
        in
        let dx = distinct sx and dy = distinct sy in
        List.iter
          (fun (s, xk) ->
            List.iter
              (fun (s', yk) ->
                if s <> s' then begin
                  (* `separated` holds when y lies above x (`geq_by s x.hi s' y.lo`) or below it
           (`geq_by s' y.hi s x.lo`).  When the first form is `rising` (Sysc_lin), its answer
           at a constant settles every larger one: the least constant it proves, found by
           bisection, separates every pair whose y.lo - x.hi reaches it, with no call per
           pair (the same answer: `separated` is true as soon as one direction is).
           Likewise below, in x.lo - y.hi. *)
                  let his = List.map (fun ((lo, n), _) -> lo + n) xk
                  and los = List.map (fun ((lo, _), _) -> lo) xk in
                  let his' = List.map (fun ((lo, n), _) -> lo + n) yk
                  and los' = List.map (fun ((lo, _), _) -> lo) yk in
                  let mn = List.fold_left min max_int and mx = List.fold_left max min_int in
                  (* the least c in [a, b] with `prove c`, for a monotone `prove` (None: none) *)
                  let least prove a b =
                    if a > b || not (prove b) then None
                    else begin
                      let rec go a b =
                        if a >= b then a
                        else
                          let m = a + ((b - a) / 2) in
                          if prove m then go a m else go (m + 1) b
                      in
                      Some (go a b)
                    end
                  in
                  let above =
                    if Address_separation.rising s s' then
                      least (fun c -> Address_separation.geq_by s 0 s' c) (mn los' - mx his) (mx los' - mn his)
                    else None
                  in
                  let below =
                    if Address_separation.rising s' s then
                      least (fun c -> Address_separation.geq_by s' 0 s c) (mn los - mx his') (mx los - mn his')
                    else None
                  in
                  let settled lo n lo' n' =
                    (match above with Some c -> lo' - (lo + n) >= c | None -> false)
                    || match below with Some c -> lo - (lo' + n') >= c | None -> false
                  in
                  (* y sorted by its start: above a threshold, the pairs left for x are a prefix *)
                  let yk = List.sort (fun ((a, _), _) ((b, _), _) -> compare a b) yk in
                  List.iter
                    (fun ((lo, n), xes) ->
                      let rec walk = function
                        | [] -> ()
                        | ((lo', n'), yes) :: rest -> (
                            match (above, below) with
                            | Some c, None when lo' - (lo + n) >= c -> () (* every later y too *)
                            | _ ->
                                if not (settled lo n lo' n') then begin
                                  let open_pair =
                                    List.exists
                                      (fun x ->
                                        List.exists
                                          (fun y -> (not (Bitmat.get res x.c_item y.c_item)) && eligible x y)
                                          yes)
                                      xes
                                  in
                                  if
                                    open_pair
                                    && Address_separation.may_overlap
                                         { Linear_terms.sig_ = s; lo; len = Some n }
                                         { Linear_terms.sig_ = s'; lo = lo'; len = Some n' }
                                  then
                                    List.iter
                                      (fun x ->
                                        List.iter
                                          (fun y -> if eligible x y then Bitmat.set res x.c_item y.c_item)
                                          yes)
                                      xes
                                end;
                                walk rest)
                      in
                      walk yk)
                    xk
                end)
              dy)
          dx
      end)
    spaces;
  res

(* The least start of a later conflicting item

   The late placement asks, for an item i, the least start of an item j > i with
   `conflict acc_i acc_j`.  `Late_index` holds the items already passed (each with its final
   start) and answers that question from the cases of `may_overlap` above: the least start
   among the symbolic spans of the space, among the same signature's intervals that meet the
   query's (a cell table for short intervals, a list for long ones), among another
   signature's negative lengths, and among another signature's distinct positive spans in
   increasing start, the prover asked until the first that is not proved apart.  A read
   meets only writes; a write meets every access (`conflict` without member blocks). *)
module IS = Set.Make (Int)

module SpanSet = Set.Make (struct
  type t = int * int * int

  let compare = compare
end)

type lsig = {
  mutable s_min_nz : int; (* any nonzero span *)
  mutable s_min_neg : int; (* a negative literal length *)
  s_cells : (int, int) Hashtbl.t (* short positive intervals: cell -> least start *);
  mutable s_long : (int * int * int) list (* long positive intervals: lo, hi, start *);
  s_spans : (int * int, int) Hashtbl.t (* distinct positive spans (lo, len) -> least start *);
  mutable s_order : SpanSet.t;
}
(* the same, as (start, lo, len) *)

type lstore = { mutable l_min_any : int; mutable l_min_sym : int; l_sigs : (string, lsig) Hashtbl.t }

let late_cells = 4096

module Late_index = struct
  type t = (string, lstore * lstore) Hashtbl.t (* per space: every access, the writes *)

  let create () : t = Hashtbl.create 8
  let store () = { l_min_any = max_int; l_min_sym = max_int; l_sigs = Hashtbl.create 8 }

  let add_to (st : lstore) (sp : Linear_terms.span) (start : int) =
    match sp.Linear_terms.len with
    | Some 0 -> ()
    | len -> (
        st.l_min_any <- min st.l_min_any start;
        let s =
          match Hashtbl.find_opt st.l_sigs sp.Linear_terms.sig_ with
          | Some s -> s
          | None ->
              let s =
                {
                  s_min_nz = max_int;
                  s_min_neg = max_int;
                  s_cells = Hashtbl.create 64;
                  s_long = [];
                  s_spans = Hashtbl.create 16;
                  s_order = SpanSet.empty;
                }
              in
              Hashtbl.replace st.l_sigs sp.Linear_terms.sig_ s;
              s
        in
        s.s_min_nz <- min s.s_min_nz start;
        match len with
        | None -> st.l_min_sym <- min st.l_min_sym start
        | Some n when n < 0 -> s.s_min_neg <- min s.s_min_neg start
        | Some n -> (
            let lo = sp.Linear_terms.lo in
            if n <= late_cells then
              for c = lo to lo + n - 1 do
                match Hashtbl.find_opt s.s_cells c with
                | Some v when v <= start -> ()
                | _ -> Hashtbl.replace s.s_cells c start
              done
            else s.s_long <- (lo, lo + n, start) :: s.s_long;
            match Hashtbl.find_opt s.s_spans (lo, n) with
            | Some v when v <= start -> ()
            | old ->
                (match old with Some v -> s.s_order <- SpanSet.remove (v, lo, n) s.s_order | None -> ());
                Hashtbl.replace s.s_spans (lo, n) start;
                s.s_order <- SpanSet.add (start, lo, n) s.s_order))

  let add (t : t) (acc : access list) (start : int) =
    List.iter
      (fun (a : access) ->
        let all, w =
          match Hashtbl.find_opt t a.space with
          | Some p -> p
          | None ->
              let p = (store (), store ()) in
              Hashtbl.replace t a.space p;
              p
        in
        add_to all a.sp start;
        if a.write then add_to w a.sp start)
      acc

  (* the least start of an access passed that `may_overlap` x and meets it (max_int: none) *)
  let query_one (t : t) (x : access) : int =
    match (Hashtbl.find_opt t x.space, x.sp.Linear_terms.len) with
    | None, _ | _, Some 0 -> max_int
    | Some (all, w), len ->
        let st = if x.write then all else w in
        let best = ref st.l_min_sym in
        (match len with
        | None -> best := min !best st.l_min_any
        | Some n when n < 0 ->
            Hashtbl.iter
              (fun s' s -> if s' <> x.sp.Linear_terms.sig_ then best := min !best s.s_min_nz)
              st.l_sigs
        | Some n ->
            let lo = x.sp.Linear_terms.lo and hi = x.sp.Linear_terms.lo + n in
            Hashtbl.iter
              (fun s' s ->
                if s' = x.sp.Linear_terms.sig_ then begin
                  if n <= late_cells then
                    for c = lo to hi - 1 do
                      match Hashtbl.find_opt s.s_cells c with Some v -> best := min !best v | None -> ()
                    done
                  else Hashtbl.iter (fun c v -> if lo <= c && c < hi then best := min !best v) s.s_cells;
                  List.iter (fun (l, h, v) -> if l < hi && lo < h then best := min !best v) s.s_long
                end
                else begin
                  best := min !best s.s_min_neg;
                  if s.s_min_nz < !best then begin
                    let exception Found in
                    try
                      SpanSet.iter
                        (fun (v, l, n') ->
                          if v >= !best then raise Found;
                          if
                            Address_separation.may_overlap x.sp
                              { Linear_terms.sig_ = s'; lo = l; len = Some n' }
                          then begin
                            best := v;
                            raise Found
                          end)
                        s.s_order
                    with Found -> ()
                  end
                end)
              st.l_sigs);
        !best

  let query (t : t) (acc : access list) : int = List.fold_left (fun m x -> min m (query_one t x)) max_int acc
end

let reset () =
  last_body := (0, []);
  last_presence := None
