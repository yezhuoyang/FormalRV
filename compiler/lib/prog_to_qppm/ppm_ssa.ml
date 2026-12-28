(* ────────────────────────────────────────────────────────────────────────────
   ppm_ssa.ml — the allocation contract (P6), executed at one parameter POINT.

   P6's theorem is: in every execution, distinct template instances receive
   disjoint ancilla sites and disjoint outcome records.  This module checks that
   statement on the ground unfolding of one compiled body at one environment:

     • every `prepare … -> anc[k]` names a site no other instance prepared;
     • every write `… -> m[k]` (measurement or parity) names a fresh record;
     • every read `when m[k]` names a record already written in this body.

   A guarded body (`when …:`) is walked once, as if it fires: the claim is about
   static instances, so the over-approximation is exact for disjointness.  Calls
   are skipped (a callee has its own resource namespace) and a synthesised
   rotation's band is local to its service invocation (lowered by the next layer).

   This is a validator, not a proof: it samples the universally quantified
   statement at the points it is given.
   ──────────────────────────────────────────────────────────────────────────── *)

open Gexpr
open Prog
open Qppm_ast

type report =
  { anc : int list            (* prepared sites, in execution order *)
  ; writes : int list         (* m records written, in execution order *)
  ; dup_anc : int list
  ; dup_writes : int list
  ; unwritten_reads : int list }

let ok (r : report) = r.dup_anc = [] && r.dup_writes = [] && r.unwritten_reads = []

let pred_holds (env : (string * int) list) : gpred -> bool = function
  | PIsZero e -> eval_e env e = 0
  | PNonzero e -> eval_e env e <> 0
  | PTestBit (c, k) ->
      let k = eval_e env k in
      k < 62 && (eval_e env c lsr k) land 1 = 1

exception Out_of_fuel

(** [fuel] bounds the number of visited nodes; exhausting it raises [Out_of_fuel]. *)
let check ?(fuel = 5_000_000) (env : (string * int) list) (p : ast) : report =
  let steps = ref 0 in
  let tick () = incr steps; if !steps > fuel then raise Out_of_fuel in
  let seen_anc = Hashtbl.create 64 and seen_m = Hashtbl.create 64 in
  let anc = ref [] and writes = ref [] and dup_anc = ref [] and dup_w = ref [] and bad_r = ref [] in
  let prep k =
    if Hashtbl.mem seen_anc k then dup_anc := k :: !dup_anc else Hashtbl.add seen_anc k ();
    anc := k :: !anc
  in
  let write k =
    if Hashtbl.mem seen_m k then dup_w := k :: !dup_w else Hashtbl.add seen_m k ();
    writes := k :: !writes
  in
  let read k = if not (Hashtbl.mem seen_m k) then bad_r := k :: !bad_r in
  let rec walk env p = tick (); match p with
    | Nop | Gate _ | Rot _ | FrameP _ | FrameC _ | Meas _ | Call _ | PpmRot _ -> ()
    | App (a, b) -> walk env a; walk env b
    | PrepMagic (CczState, d) ->
        (* one `|CCZ⟩` occupies three consecutive sites *)
        let k = eval_e env d in
        prep k; prep (k + 1); prep (k + 2)
    | PrepMagic (AutoCczState, d) ->
        (* one `|AutoCCZ>` occupies nine consecutive sites *)
        let k = eval_e env d in
        for i = 0 to 8 do prep (k + i) done
    | PrepMagic (_, d) -> prep (eval_e env d)
    | MeasP (_, dst) -> if dst.creg = M then write (eval_e env dst.cidx)
    | ParityC (v, n, src, _, dst) ->
        if src.creg = M then
          for i = 0 to eval_e env n - 1 do read (eval_e ((v, i) :: env) src.cidx) done;
        if dst.creg = M then write (eval_e env dst.cidx)
    | Cond (c, b) ->
        if c.creg = M then read (eval_e env c.cidx);
        walk env b
    | CondNot (c, b) ->
        if c.creg = M then read (eval_e env c.cidx);
        walk env b
    | Embed (_, b) -> walk env b
    | Ite (p, x, y) -> if pred_holds env p then walk env x else walk env y
    | ForRange (v, lo, hi, b) | ForRangeH (v, lo, hi, b) ->
        for i = eval_e env lo to eval_e env hi - 1 do walk ((v, i) :: env) b done
    | ForRangeDown (v, hi, b) ->
        for i = eval_e env hi - 1 downto 0 do walk ((v, i) :: env) b done
  in
  walk env p;
  { anc = List.rev !anc
  ; writes = List.rev !writes
  ; dup_anc = List.rev !dup_anc
  ; dup_writes = List.rev !dup_w
  ; unwritten_reads = List.rev !bad_r }

let describe (r : report) : string =
  let l xs = String.concat "," (List.map string_of_int xs) in
  Printf.sprintf "%d sites, %d records; duplicate sites [%s], duplicate records [%s], unwritten reads [%s]"
    (List.length r.anc) (List.length r.writes) (l r.dup_anc) (l r.dup_writes) (l r.unwritten_reads)
