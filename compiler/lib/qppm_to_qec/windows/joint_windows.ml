(* Surgery windows, two loops side by side as one (`joint-windows`). *)

open Gexpr
open Qec_ast
open Window_affine
open Window_operands
open Window_groups
open Window_shapes
open Window_plan
open Window_ports
open Window_rewrite

(* `joint-windows`: two loops of a unit side by side *)

(* Two consecutive windowed loops of a unit that share nothing (no data wire, no fresh block, no band) are the
   same program in any order that keeps each loop's own order.  They are written piece by piece, side by side, and
   where a piece of each is a window group with a window on one data block, written alone in both, the two
   windows are one: it lists the products of both, logically disjoint since the loops share no wire.  Each loop
   then has its windows on that block at the times the other has its own, where one loop's windows followed the
   other's (the two levels of a trip of a carry tree, whose regions meet inside a block: `pair-levels`). *)

(* One window for the windows [members] of several loops on one data block: each its product group, its moved
   merge, its window and its loop's binder.  The products are listed, a member's in trip order after those of
   the members before it, so a member's trip r1 + i has the bit (products before the member) + i of the outcome
   band.  None, with nothing taken, when no joint shape is built. *)
let joint_one env (cur : cursor) rounds (members : (product * moved * win * string) list) : prog option =
  let k = env.wires in
  let nrounds = Option.get (lit rounds) in
  let blk =
    let _, _, (w : win), _ = List.hd members in
    w.wblk
  in
  let trips ((pr : product), (mv : moved), (w : win), v) =
    List.init
      (w.wr2 - w.wr1 + 1)
      (fun i ->
        let r = w.wr1 + i in
        ( {
            pr.dfac with
            patch = Lit blk;
            logical = Lit (mv.b + (mv.a * r) - (k * blk));
            bound_depth = 0;
            lsel = None;
          },
          Option.map
            (fun (p : lfactor) ->
              { p with patch = fold_ (subst_idx [ (v, Lit r) ] p.patch); bound_depth = 0; lsel = None })
            pr.pfac ))
  in
  let all = List.concat_map trips members in
  let item ((d : lfactor), p) =
    match (lit d.logical, p) with
    | Some l, None -> Some (d.lkind, l, None)
    | Some l, Some (p : lfactor) -> Option.map (fun pi -> (d.lkind, l, Some (p.lkind, pi))) (lit p.logical)
    | None, _ -> None
  in
  let items = List.map item all in
  match if List.mem None items then None else joint_shape env (List.filter_map Fun.id items) with
  | None -> None
  | Some sh ->
      env.count <- env.count + 1;
      env.windows <- env.windows + 1;
      if not (List.mem sh.sys env.used) then env.used <- env.used @ [ sh.sys ];
      let wname = Printf.sprintf "%s_%d" sh.sys env.count in
      let sanc = take cur `P sh.anc in
      let chk = take cur `P sh.rows in
      let syn = take cur `S (nrounds * sh.rows) in
      let sout = take cur `R (List.length all) in
      let rd = take cur `R sh.anc in
      ignore
        (List.fold_left
           (fun at (_, (mv : moved), (w : win), _) ->
             mv.segs <- (w.wr1, w.wr2, fold_ (Add (sout.lo, Lit at)), 1) :: mv.segs;
             at + (w.wr2 - w.wr1 + 1))
           0 members);
      let products = List.map (fun (d, p) -> d :: Option.to_list p) all in
      let blocks =
        (env.data, Lit blk)
        :: List.filter_map (fun (_, p) -> Option.map (fun (p : lfactor) -> (p.lfam, p.patch)) p) all
      in
      env.log <-
        Printf.sprintf "window %s: %d products of block %d, of %d loops (%s)" wname (List.length all) blk
          (List.length members)
          (String.concat "; "
             (List.map (fun (_, _, (w : win), v) -> Printf.sprintf "%s in %d .. %d" v w.wr1 w.wr2) members))
        :: env.log;
      Some
        (seq
           (window_statements ~rounds ~sys:sh.sys ~wname ~products ~blocks ~fam:None ~bfam:None ~sanc ~chk
              ~syn ~sout ~rd))

(* the pieces of a planned loop in its body's order: a window group, or a run [i, j) of groups that are no window *)
type piece = PWin of int | PRun of int * int

(* `trip-bodies`: from a group that is no window, the longest run of such groups that name no data wire and whose
   trips are independent is one loop, in the body's order; otherwise each group is a loop.  (A frame on a data
   block is left out: the trips of a loop that holds one follow one another on that block.)  With `data-first`
   the delivery of a magic state stays a loop of its own: the preparations that now follow it are not held to
   its trips. *)
let pieces_of env v l h (pl : plan) : piece list =
  let n = Array.length pl.gs in
  let planned i j = List.concat (List.init (j - i) (fun d -> pl.gs0.(i + d).items)) in
  let delivers i =
    !(Optional_passes.data_first.cell)
    && List.exists (function Stmt (Magic _) -> true | _ -> false) pl.gs0.(i).items
  in
  let rec go i =
    if i >= n then []
    else if Option.is_some pl.per.(i) then PWin i :: go (i + 1)
    else
      let rec last j =
        if
          !(Optional_passes.trip_bodies.cell) && j < n
          && Option.is_none pl.per.(j)
          && (not (delivers i || delivers j))
          && List.for_all off_data (planned i (j + 1))
          && independent ~wire:(wire_of env) v l h (planned i (j + 1))
        then last (j + 1)
        else j
      in
      let j = last (i + 1) in
      PRun (i, j) :: go j
  in
  go 0

(* What a loop touches over its trips: per register the extent of every band, and every operand as its family
   and affine form.  None for a loop with a statement this pass does not know, a nested loop, a call, a store
   into a source register, or a band or operand that is not affine in the trip. *)
type touched = { tbands : (reg * int * int) list; tops : (string * (int * int)) list }

let loop_touches ~wire v lo hi (items : prog list) : touched option =
  let ok = ref (hi > lo) and bands = ref [] and ops = ref [] in
  let band r (b : band) =
    match (affine ~range:(lo, hi) v b.lo, affine ~range:(lo, hi) v b.hi) with
    | Some (p, l), Some (p', h) ->
        let x = (r, min ((p * lo) + l) ((p * (hi - 1)) + l), max ((p' * lo) + h) ((p' * (hi - 1)) + h)) in
        if not (List.mem x !bands) then bands := x :: !bands
    | _ -> ok := false
  in
  let rec walk = function
    | Stmt s -> (
        match stmt_info ~wire s with
        | None -> ok := false
        | Some (bs, os) ->
            List.iter (fun (r, b) -> band r b) bs;
            List.iter
              (fun (fam, e) ->
                if String.length fam > 7 && String.sub fam 0 7 = "source:" then ok := false
                else
                  match affine ~range:(lo, hi) v e with
                  | Some f -> if not (List.mem (fam, f) !ops) then ops := (fam, f) :: !ops
                  | None -> ok := false)
              os)
    | Seq (a, b) ->
        walk a;
        walk b
    | Guard (ss, b) ->
        if List.for_all sel_known ss then (
          List.iter (fun (r, x) -> band r x) (List.concat_map sel_reads ss);
          walk b)
        else ok := false
    | ForRange _ | Call _ -> ok := false
    | Skip -> ()
  in
  List.iter walk items;
  if !ok then Some { tbands = !bands; tops = !ops } else None

(* two loops share nothing: no two bands of one register overlap, no two operand forms take one value *)
let apart (x : touched) (lo1, hi1) (y : touched) (lo2, hi2) : bool =
  let meet (a, b) (a', b') =
    let rec at u =
      u < hi1
      &&
      let d = (a * u) + b - b' in
      (if a' = 0 then d = 0 else d mod a' = 0 && lo2 <= d / a' && d / a' < hi2) || at (u + 1)
    in
    at lo1
  in
  List.for_all
    (fun (r, l, h) -> List.for_all (fun (r', l', h') -> r <> r' || h <= l' || h' <= l) y.tbands)
    x.tbands
  && List.for_all
       (fun (fam, f) -> List.for_all (fun (fam', f') -> fam <> fam' || not (meet f f')) y.tops)
       x.tops

(* two loops side by side: the order of their pieces ([true]: a piece of the second loop) and the window groups
   whose windows on the listed blocks are one window, as (group of the first, group of the second, blocks) *)
type twin = {
  ta : prog;
  tb : prog;
  torder : (bool * piece) list;
  fused : (int * int * int list) list;
  joined : (int * int, unit) Hashtbl.t (* (group of the second, block): its window is in a joint one *);
}

(* The order: both loops' pieces in their own order.  Two window groups at the heads with windows written alone
   on a common block are placed together and joined there; else a head with no window that the other loop could
   still join goes first. *)
let twin_order env (va, la, ha, (pa : plan)) (vb, lb, hb, (pb : plan)) :
    (bool * piece) list * (int * int * int list) list =
  let ua = Array.of_list (pieces_of env va la ha pa) and ub = Array.of_list (pieces_of env vb lb hb pb) in
  let alone (pl : plan) = function
    | PWin i -> (
        match pl.per.(i) with
        | Some (pr, _, _, _) when pr.mask <> None || pr.shared <> None || pr.serial -> (None, [])
        | Some (pr, _, rounds, mv) ->
            let rs = runs_of env pr mv in
            ( Some (pr.pfac <> None, lit rounds),
              List.filter_map
                (fun (w : win) ->
                  if w.dummies = [] && not (Hashtbl.mem shape_extras (rs.shape w).sys) then Some w.wblk
                  else None)
                (singles_of env pr mv) )
        | None -> (None, []))
    | PRun _ -> (None, [])
  in
  let sa = Array.map (alone pa) ua and sb = Array.map (alone pb) ub in
  let na = Array.length ua and nb = Array.length ub in
  let later (s : (_ * int list) array) from =
    List.concat (List.init (Array.length s - from) (fun d -> snd s.(from + d)))
  in
  let meets l l' = List.exists (fun x -> List.mem x l') l in
  let rec go a b acc fused =
    if a >= na then (List.rev_append acc (List.init (nb - b) (fun d -> (true, ub.(b + d)))), List.rev fused)
    else if b >= nb then
      (List.rev_append acc (List.init (na - a) (fun d -> (false, ua.(a + d)))), List.rev fused)
    else
      let common =
        if fst sa.(a) <> None && fst sa.(a) = fst sb.(b) then
          List.filter (fun x -> List.mem x (snd sb.(b))) (snd sa.(a))
        else []
      in
      match (ua.(a), ub.(b)) with
      | PWin i, PWin j when common <> [] ->
          go (a + 1) (b + 1) ((true, ub.(b)) :: (false, ua.(a)) :: acc) ((i, j, common) :: fused)
      | _ ->
          if not (meets (snd sa.(a)) (later sb b)) then go (a + 1) b ((false, ua.(a)) :: acc) fused
          else if not (meets (snd sb.(b)) (later sa a)) then go a (b + 1) ((true, ub.(b)) :: acc) fused
          else go (a + 1) b ((false, ua.(a)) :: acc) fused
  in
  go 0 0 [] []
