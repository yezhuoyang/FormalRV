(* Jones's four-T Toffoli, using only the existing source constructors.
   Input is elaborated. The generated helper owns a prepared scratch ancilla
   and private measurement records through existing P6 call scoping.
   This is an opt-in transformation, not a change to production compiler rules. *)
open Gexpr
open Prog

exception Refused of string

let refuse s = raise (Refused ("Jones Toffoli: " ^ s))
let seq xs = List.fold_right (fun x y -> CSeq (x, y)) xs CSkip

(* Source Rz(q,k) is diag(1, exp(-i*pi/2^k)). The positive T is
   T-dagger followed by S; S is three negative quarter phases. *)
let sdg q = CRz (q, Lit 1)
let s q = seq [ sdg q; sdg q; sdg q ]
let tdg q = CRz (q, Lit 2)
let t q = seq [ tdg q; s q ]

let body ~a ~b ~target ~scratch ~record =
  seq
    [
      CH scratch;
      t scratch;
      CCXg (b, scratch);
      tdg scratch;
      CCXg (a, scratch);
      t scratch;
      CCXg (b, scratch);
      tdg scratch;
      CH scratch;
      sdg scratch;
      CCXg (scratch, target);
      CH scratch;
      CMeasure (scratch, record);
      CCif (record, CCtrl (a, CRz (b, Lit 0)));
      CCif (record, CX_ scratch);
    ]

let helper_name = "jonesFourT"
let scratch_name = "jonesPrivateScratch"
let reset_name = "jonesPrivateReset"
let outcome_name = "jonesPrivateOutcome"
let params = [ "jA"; "jB"; "jTarget" ]

let reset_body ~scratch ~reset ~record ~a ~b ~target =
  seq [ CMeasure (scratch, reset); CCif (reset, CX_ scratch); body ~a ~b ~target ~scratch ~record ]

(* Keep the source call graph. The generated helper owns its ancilla and M
   outcomes, as every existing P6 helper does; no source C record is touched. *)
let rec calls = function
  | CCCX (a, b, t) -> CCall (helper_name, [ a; b; t ], map_id)
  | CSeq (a, b) -> CSeq (calls a, calls b)
  | CIte (p, a, b) -> CIte (p, calls a, calls b)
  | CCif (r, b) -> CCif (r, calls b)
  | CCifPar (v, n, r, p, b) -> CCifPar (v, n, r, p, calls b)
  | CForRange (v, l, h, b) -> CForRange (v, l, h, calls b)
  | CForRangeH (v, l, h, b) -> CForRangeH (v, l, h, calls b)
  | CForRangeDown (v, h, b) -> CForRangeDown (v, h, calls b)
  | CEmbed (e, b) -> CEmbed (e, calls b)
  | CCtrl (_, b) as c ->
      if calls b = b then c else refuse "eliminate quantum control before measured Toffoli lowering"
  | c -> c

let helper () =
  let open Qppm_ast in
  let source =
    reset_body ~scratch:(Var scratch_name) ~reset:(Var reset_name) ~record:(Var outcome_name) ~a:(Var "jA")
      ~b:(Var "jB") ~target:(Var "jTarget")
  in
  let template = Pass_select.run (Pass_merge.run (Pass_dict.run source)) in
  let allocated, foot = Pass_alloc.body { anc = Lit 1; recd = Lit 2 } template in
  let factor (f : pfactor) =
    if f.reg = Q && f.qubit = Var scratch_name then { f with reg = Anc; qubit = Lit 0 } else f
  in
  let record (s : csite) =
    match (s.creg, s.cidx) with
    | C, Var n when n = reset_name -> { creg = M; cidx = Lit 0 }
    | C, Var n when n = outcome_name -> { creg = M; cidx = Lit 1 }
    | C, _ -> refuse "unexpected source record in generated helper"
    | M, _ -> s
  in
  let rec relocate = function
    | App (a, b) -> App (relocate a, relocate b)
    | Cond (s, b) -> Cond (record s, relocate b)
    | CondNot (s, b) -> CondNot (record s, relocate b)
    | Meas (q, r) ->
        MeasP ([ factor { qubit = q; kind = Z; reg = Q; sel = None } ], record { creg = C; cidx = r })
    | MeasP (fs, s) -> MeasP (List.map factor fs, record s)
    | FrameP fs -> FrameP (List.map factor fs)
    | FrameC fs -> FrameC (List.map factor fs)
    | PrepMagic _ as p -> p
    | Nop -> Nop
    | _ -> refuse "unexpected constructor in generated helper"
  in
  let gbody = App (PrepMagic (YPlus, Lit 0), relocate allocated) in
  ({ gname = helper_name; gparams = params; gbody }, foot)
