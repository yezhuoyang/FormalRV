(* The longest path, the floor of the lagging-wire rule. *)

let fail s = invalid_arg ("longest path: " ^ s)

(* The charge whose count is the instance of a guard's records. *)
let guard_tag = Unit_keys.guard_tag

(* The frame of the cells that move with the trips of relocated loop [id]. *)
let loop_scope id = Printf.sprintf "loop:%d" id

(* Two records of a placed instance are one program record. *)
exception Named_alike of string

let imax (a : int) b = if a >= b then a else b
let imin (a : int) b = if a <= b then a else b

(* The floor of the lagging-wire rule over reference points [refs] (whose
   least and greatest values are [lo] and [hi]), for a unit of alone length
   [a]: with [refs] sorted, the lowest value above the highest gap wider than
   [a], less [a]; [None] when no gap is wider than [a]. Linear, with no sort:
   below [hi] the values fall in buckets of width [a]; consecutive values in
   one bucket are less than [a] apart, and an empty bucket between two values
   puts them more than [a] apart, so the values above the highest gap are a run
   of non-empty buckets from bucket 0, each within [a] of the next. Such a run
   holds at most [n] buckets, so buckets past [n] are not kept. The buckets
   are scratch arrays reused across calls (one set per domain: a check can
   run beside its generation), told apart by a stamp. The values are given by
   an iterator ([iter see] calls [see] on each of the [n] values), so that no
   array of them is built. *)
type gap_scratch = {
  mutable bmin : int array;
  mutable bmax : int array;
  mutable stamp : int array;
  mutable s : int;
}

let gap_scratch = Domain.DLS.new_key (fun () -> { bmin = [||]; bmax = [||]; stamp = [||]; s = 0 })

let gap_floor_of ~n ~lo ~hi a (iter : (int -> unit) -> unit) =
  if n < 2 || hi - lo <= a then None
  else if a <= 0 then Some hi
  else begin
    let nb = imin (n + 1) (((hi - lo) / a) + 1) in
    let g = Domain.DLS.get gap_scratch in
    if Array.length g.stamp < nb then begin
      let c = imax nb (2 * Array.length g.stamp) in
      g.bmin <- Array.make c 0;
      g.bmax <- Array.make c 0;
      g.stamp <- Array.make c 0
    end;
    let bmin = g.bmin and bmax = g.bmax and stamp = g.stamp in
    g.s <- g.s + 1;
    let s = g.s in
    iter (fun t ->
        let b = (hi - t) / a in
        if b < nb then
          if stamp.(b) <> s then begin
            stamp.(b) <- s;
            bmin.(b) <- t;
            bmax.(b) <- t
          end
          else begin
            if t < bmin.(b) then bmin.(b) <- t;
            if t > bmax.(b) then bmax.(b) <- t
          end);
    let k = ref 0 in
    while !k + 1 < nb && stamp.(!k + 1) = s && bmin.(!k) - bmax.(!k + 1) <= a do
      incr k
    done;
    let m = bmin.(!k) in
    if m = lo then None else Some (m - a)
  end

(* [gap_floor_of] over the first [n] values of an array (all by default). *)
let gap_floor ?n (refs : int array) ~lo ~hi a =
  let n = match n with Some n -> n | None -> Array.length refs in
  gap_floor_of ~n ~lo ~hi a (fun see ->
      for i = 0 to n - 1 do
        see refs.(i)
      done)

(* The same floor by sorting, the rule's definition (kept for the regression cases). *)
let gap_floor_sorted (refs : int array) a =
  let lo = Array.fold_left imin max_int refs and hi = Array.fold_left imax min_int refs in
  if Array.length refs < 2 || hi - lo <= a then None
  else
    let sorted = Array.copy refs in
    Array.sort Int.compare sorted;
    let cut = ref (-1) in
    for i = Array.length sorted - 1 downto 1 do
      if !cut < 0 && sorted.(i) - sorted.(i - 1) > a then cut := i
    done;
    if !cut < 0 then None else Some (sorted.(!cut) - a)
