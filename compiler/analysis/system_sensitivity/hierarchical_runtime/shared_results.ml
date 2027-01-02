(* The longest path: the results of shared calls, each found again under the relative frontier it was walked from.

   Memory: a shared plan is memoized from its second visit on, in a table of its own that restarts once it holds [cap]
   entries.  All the tables together hold at most [budget] key and result entries (FORMALRV_HRS_SHARED_MEMO_INTS): calls
   whose frontier is as wide as a lookup's (thousands of wires and records) otherwise keep a few entries each for every
   call of the walk, below [cap], and grow without bound (Jacinto2026's PPM stage: 5,829 calls, 4.7e8 key entries after
   1.7e5 units).  None of this changes a result.  Past the budget the tables of the deepest calls go first, down to half
   of it: the textbook program's multiplications (4,096 calls of one gadget) make 10^4 distinct inner calls each, keyed
   by 6*10^4 entries, and restarting every table would lose the multiplication's own entry before its next call, so that
   no call would ever be found again. *)

open Gap_floor
open Unit_forms
open Unit_schedule

(* What a call does, relative to its base. *)
type result = {
  exits : int array; (* the ready tick of each wire after it *)
  writes : int array; (* the write mark of each record after it *)
  accesses : int array;
  finish : int;
  counts : (int * Z.t) list; (* services *)
}

(* The result of [call], walked from a frontier of base [base]; its finishes are tracked apart. *)
let of_call st ~(base : int) wires recs (call : unit -> unit) : result =
  let outer = st.makespan and before = snapshot st in
  st.makespan <- 0;
  call ();
  let exits =
    fresh (Array.length wires) (fun a -> Array.iteri (fun i w -> a.(i) <- ready st w - base) wires)
  in
  let marks (of_record : int array) =
    fresh (Array.length recs) (fun a -> Array.iteri (fun i id -> a.(i) <- of_record.(id) - base) recs)
  in
  let writes = marks st.wmark in
  let accesses = marks st.amark in
  let finish = st.makespan - base in
  let counts = counts_since st before in
  st.makespan <- imax st.makespan outer;
  { exits; writes; accesses; finish; counts }

(* The same call from another frontier with the same key, of base [base]. *)
let apply lp st ~(base : int) wires recs (r : result) : unit =
  Array.iteri (fun k w -> set_ready st w (r.exits.(k) + base)) wires;
  Array.iteri (fun i id -> raise_marks lp st id (r.writes.(i) + base) (r.accesses.(i) + base)) recs;
  st.makespan <- imax st.makespan (r.finish + base);
  add_zcounts st r.counts

type table = {
  memo : result Unit_memo.t;
  mutable words : int; (* in its keys and results *)
  mutable depth : int; (* of its calls *)
}

type t = { budget : int; mutable words : int; tables : (int, table) Hashtbl.t (* by shared call *) }

let cap = 32

let create () : t =
  let budget =
    match Sys.getenv_opt "FORMALRV_HRS_SHARED_MEMO_INTS" with
    | Some v -> int_of_string v
    | None -> 100_000_000
  in
  { budget; words = 0; tables = Hashtbl.create 256 }

let find (t : t) (call : int) (key : Relative_frontier.t) : result option =
  Option.bind (Hashtbl.find_opt t.tables call) (fun table -> Unit_memo.find table.memo key.hash 0 key.equal)

let evict (t : t) : unit =
  let tables = Hashtbl.fold (fun call table acc -> (call, table) :: acc) t.tables [] in
  let deepest_first (_, (a : table)) (_, (b : table)) = Int.compare b.depth a.depth in
  let drop (call, (table : table)) =
    if t.words > t.budget / 2 then begin
      t.words <- t.words - table.words;
      Hashtbl.remove t.tables call
    end
  in
  List.iter drop (List.stable_sort deepest_first tables)

let store (t : t) (call : int) ~(depth : int) ~(hash : int) (key : int array) (result : result) : unit =
  let table =
    match Hashtbl.find_opt t.tables call with
    | Some table -> table
    | None ->
        let table = { memo = Unit_memo.create 8; words = 0; depth } in
        Hashtbl.add t.tables call table;
        table
  in
  if Unit_memo.length table.memo >= cap then begin
    Unit_memo.reset table.memo;
    t.words <- t.words - table.words;
    table.words <- 0
  end;
  Unit_memo.add table.memo hash 0 key result;
  let words = Array.length key + Array.length result.exits + (2 * Array.length result.writes) in
  t.words <- t.words + words;
  table.words <- table.words + words;
  table.depth <- depth;
  if t.words > t.budget then evict t
