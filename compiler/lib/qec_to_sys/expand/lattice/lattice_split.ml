(* Lattice surgery: the split. The strip or bus is read in Z and decoded, the helper is read in Z as in the canonical split,
   the turned blocks are turned back, and each byproduct (a block's logical of the product's letter: its factor's own letter
   once turned back) is applied on the parity of its line. A member's line is the first block's riser, the run along the bus
   to its segment, and its own riser. *)

open Gexpr
open Sysc_ir
open Expand_env
open Window_parities

let parity (e : env) (from : band) (into : band) (width : idx) : prog =
  Op (Parity (fresh e "rv_parity", Lit 1, Lit 1, [ from ], into, width))

let on_logical_0 (f : Qec_ast.lfactor) : Qec_ast.lfactor = { f with logical = Lit 0 }

(* The readout of the strip or bus into [record]. A strip's is written out: a loop is a barrier of P6, and it would wait for
   the classical work before it, a decoder latency. *)
let read_out (e : env) (m : Lattice_records.merge) ~(record : string) : prog list =
  let v = fresh e "rv_read" in
  let measure i = Op (Meas (Sys_ast.BZ, QG (m.group, i), BI (record, i, Lit 1))) in
  let reads =
    match fold m.size with
    | Lit k when k <= 64 -> seq_all (List.init k (fun i -> measure (Lit i)))
    | _ -> For (v, Lit 0, m.size, measure (Var v))
  in
  [ IDef (record, m.size, Rec); reads; Op (Decode (Lit 1, [ BI (record, Lit 0, m.size) ], None)) ]

(* The fixed blocks' byproducts: the parities of their lines, then (once turned back) their frames *)
let of_fixed (e : env) (m : Lattice_records.merge) ~(record : string) : prog list * prog list =
  let fixed (block, line) = block < Array.length m.fixed && line <> [] in
  let lines = List.filter fixed m.construction.byproduct in
  let parities = fresh e "sby" in
  let condition j = BI (parities, Lit j, Lit 1) in
  let frame j (block, _) =
    let target = [ on_logical_0 m.fixed.(block) ] and emit = window_frame_calls e (condition j) in
    if !defer_frames then begin
      e.held <- e.held @ [ { hcond = condition j; htgt = target; hemit = emit } ];
      Skip
    end
    else emit target
  in
  let line_parity j (_, line) =
    parity_of_bits e ~at:(fun k width -> BI (record, k, width)) line (condition j)
  in
  if lines = [] then ([], [])
  else
    let frames = List.mapi frame lines in
    let line_parities = List.mapi line_parity lines in
    (IDef (parities, Lit (List.length lines), Rec) :: line_parities, frames)

(* The members' byproducts. The bands of a record parity are ANDed, so each sum below reads one band: [prefix] holds, for
   segment j, at 2j the prefix (the first block's riser and the run up to j) and at 2j + 1 segment j's run; [risers] holds,
   for member i, at 2i the prefix at its segment and at 2i + 1 its riser. *)
let of_members (e : env) (m : Lattice_records.merge) (fan : Qec_ast.fan) (bus : Seam_surgery.bus)
    ~(record : string) : prog list * prog list =
  let fixed = Array.length m.fixed and columns = bus.gap + m.construction.w in
  let members = fold (Sub (fan.fhi, fan.flo)) in
  let segments = fold (Add (Lit fixed, members)) in
  let prefix = fresh e "sbpre" in
  let risers = fresh e "sbris" in
  let lines = fresh e "sbm" in
  let j = fresh e "rv_seg" in
  let column = fresh e "rv_parity" in
  let v = fresh e "rv_fan" in
  let member = fold (Sub (Var v, fan.flo)) in
  let segment = fold (Add (Lit fixed, member)) in
  let first_riser = bus.riser.(0) and riser = bus.riser.(fixed) in
  (* a block's logical of the other letter ends on a face of its interface *)
  if first_riser = [] || riser = [] then refuse "%s: a lattice riser is empty" e.unit_name;
  let pair i = fold (Mul (i, Lit 2)) in
  let second i = fold (Add (Mul (i, Lit 2), Lit 1)) in
  let frames =
    let v = fresh e "rv_fan" in
    let patch = fold (subst_idx [ (fan.fbinder, Var v) ] fan.ffactor.patch) in
    let condition = BI (lines, fold (Sub (Var v, fan.flo)), Lit 1) in
    let frame = window_frame_calls e condition [ on_logical_0 { fan.ffactor with patch } ] in
    For (v, fan.flo, fan.fhi, Expand_operands.member_present e fan (Var v) frame)
  in
  let of_member =
    let whole = parity e (BI (risers, pair member, Lit 2)) (BI (lines, member, Lit 1)) (Lit 2) in
    let at k width = BI (record, fold (Add (Mul (segment, Lit m.segment), k)), width) in
    let own_riser = parity_of_bits e ~at riser (BI (risers, second member, Lit 1)) in
    let to_segment = parity e (BI (prefix, pair segment, Lit 1)) (BI (risers, pair member, Lit 1)) (Lit 1) in
    For
      ( v,
        fan.flo,
        fan.fhi,
        Expand_operands.member_present e fan (Var v) (seq_all [ to_segment; own_riser; whole ]) )
  in
  let along_bus =
    let next =
      parity e (BI (prefix, pair (Var j), Lit 2)) (BI (prefix, pair (Add (Var j, Lit 1)), Lit 1)) (Lit 2)
    in
    let qubit = Add (Mul (Add (Mul (Var j, Lit columns), Var column), Lit bus.depth), Lit bus.run_row) in
    let run =
      Op
        (Parity
           ( column,
             Lit columns,
             Lit 1,
             [ BI (record, fold qubit, Lit 1) ],
             BI (prefix, second (Var j), Lit 1),
             Lit columns ))
    in
    For (j, Lit 0, fold (Sub (segments, Lit 1)), seq_all [ run; next ])
  in
  let first =
    parity_of_bits e ~at:(fun k width -> BI (record, k, width)) first_riser (BI (prefix, Lit 0, Lit 1))
  in
  ( [
      IDef (prefix, pair segments, Rec);
      IDef (risers, pair members, Rec);
      IDef (lines, members, Rec);
      first;
      along_bus;
      of_member;
    ],
    [ frames ] )

(* The outcome of each round: its raw product and the held frames' conditions that flip it. One loop, as the rounds write
   the band's other bits (L3 reads the band as tiled by the two). *)
let corrected_outcomes (e : env) (m : Lattice_records.merge) : prog list =
  match m.raw with
  | None -> []
  | Some (raw, rounds) ->
      let terms = Lit (1 + List.length m.folded) in
      let group = fresh e "seamfix" in
      let round = fresh e "rv_fix" in
      let first = Mul (Var round, terms) in
      let term j = BI (group, fold (Add (first, Lit j)), Lit 1) in
      let copy from j = parity e from (term j) (band_len from) in
      let outcome = BQ (Rec, fold (Add (m.outcome.lo, Mul (Var round, Lit 2))), Lit 1) in
      let corrected = parity e (BI (group, fold first, terms)) outcome terms in
      let conditions = List.mapi (fun j condition -> copy condition (j + 1)) m.folded in
      let product = copy (BI (raw, Var round, Lit 1)) 0 in
      [
        IDef (group, fold (Mul (rounds, terms)), Rec);
        For (round, Lit 0, rounds, seq_all ((product :: conditions) @ [ corrected ]));
      ]

let expand (e : env) (m : Lattice_records.merge) (site : Qec_ast.split_site option) : prog =
  let seam = Merge_split.close e site in
  let record = fresh e "seamrd" in
  let read = read_out e m ~record in
  let helper = Merge_split.read_helper e seam.helper in
  let fixed_parities, fixed_frames = of_fixed e m ~record in
  let member_parities, member_frames =
    match (m.fan, m.construction.bus) with
    | Some fan, Some bus -> of_members e m fan bus ~record
    | _ -> ([], [])
  in
  let outcomes = corrected_outcomes e m in
  seq_all
    (List.concat
       [
         read;
         helper;
         fixed_parities;
         member_parities;
         Lattice_merges.turn e m;
         fixed_frames;
         member_frames;
         outcomes;
         m.decodes;
       ])
