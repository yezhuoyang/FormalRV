(* The event of each statement of a .qec unit.

   A logical measurement is one readout; a decode settles each band it names after reading the Pauli frames of the
   blocks that wrote it.  A magic request fills freshly allocated logical-ancilla blocks.  Guards are all-taken and
   undecided fan-out masks select every member. *)

open Formalrv_compile
open Event_index
open Qec_ast
open Unit_scope
open Joint_events

let prepare u s wires ~reads : unit = emit u "prep" ~quantum:wires ~reads:(reads @ s.reads) ~writes:[]

let magic u s kind states : unit =
  let wires = ancilla_wires u s (band u s states) in
  match kind with
  | MTState -> emit u "magic:T" ~quantum:wires ~reads:s.reads ~writes:[]
  | MCczState -> Event_log.request_state u.log "magic:CCZ" ~wires ~reads:s.reads
  | MAutoCczState -> Event_log.request_state u.log "magic:AutoCCZ" ~wires ~reads:s.reads

let readout u s (f : lfactor) outcome : unit =
  let w = wire u s f and outcome = band u s outcome in
  emit u
    (gate "readout" (code_of u f.lfam) None 1)
    ~quantum:[ w ]
    ~reads:(factor_reads u s [ f ] @ s.reads)
    ~writes:(written u s [ (CRec, outcome) ] [ w ])

let decode u s rounds reg range : unit =
  let place = (s.frame, reg) in
  let rounds = Unit_scope.rounds u s rounds and ((lo, hi) as range) = band u s range in
  (* which blocks wrote the bits of another unit is not known here *)
  if u.crossing && Record_bands.gaps u.bands place range <> [] then
    refuse "a decode in %s of bits [%d,%d) an earlier unit wrote" (List.hd s.stack) lo hi;
  match Record_bands.meeting u.bands place range with
  | [] -> ()
  | bands ->
      let frames =
        List.concat_map
          (fun (_, (b : Record_bands.band)) -> List.map (Unit_records.frame u.records) b.wires)
          bands
      in
      let raw = List.map (fun (_, (b : Record_bands.band)) -> b.raw) bands in
      let settle (_, (b : Record_bands.band)) =
        let record = Unit_records.fresh u.records in
        b.settled <- Some record;
        record
      in
      let settled = List.map settle bands in
      (* later units read the settled bits *)
      let name (start, (b : Record_bands.band)) =
        Unit_records.named u.records (Band_write (reg, start, b.hi))
      in
      let named = if u.crossing then List.map name bands else [] in
      emit u (Printf.sprintf "decode:%d" rounds) ~quantum:[]
        ~reads:(raw @ List.sort_uniq compare frames @ s.reads)
        ~writes:(settled @ named)

(* A classical update of the Pauli frames of an operand's blocks; a run-time Clifford frame (`frame clifford`) too. *)
let frame u s ?(condition = []) (operand : ltarget) : unit =
  let reads = selectors u s condition @ factor_reads u s operand @ s.reads in
  let frame_writes = List.map (fun f -> Unit_records.frame u.records (wire u s f)) operand in
  Event_log.emit u.log "frame" ~quantum:[] ~reads ~writes:[] ~frame_writes

let parity u s binder count sels outcome : unit =
  let count = plain u s "parity count" count in
  let of_source = function SelSrc _ | SelNot (SelSrc _) -> true | _ -> false in
  let sources =
    if count > u.wide_parity && List.for_all of_source sels then begin
      u.log.wide <- true;
      [ Unit_records.intern u.records All_sources ]
    end
    else
      let term i = selectors u { s with env = (binder, Known (const i)) :: s.env } sels in
      List.concat (List.init count term)
  in
  let outcome = band u s outcome in
  emit u "parity" ~quantum:[] ~reads:(sources @ s.reads) ~writes:(written u s [ (CRec, outcome) ] [])

let store u s reg index sel : unit =
  let cell = source_cell u s reg index in
  emit u "store" ~quantum:[] ~reads:(selector u s sel @ s.reads) ~writes:[ cell ]

(* A transversal gate is one layer of physical gates between syndrome rounds: it orders the blocks it acts on, and its
   time is in the extraction rounds the stage writes after it (`extract ... rounds=1`,
   docs/design/TRANSVERSAL_GATES.md).  So its event has no duration.

   A covering statement (`transversal CX F[e] X[G[b][j]] ..`, a block laid over listed rows of a block of another code,
   docs/design/COVER_ACCESS_PROPOSAL.md, A) is the same event: its operands are the cover and the rows, and a row's wire
   is its block's, so the event is on the cover and on the covered block.  The bound stays an upper bound: holding the
   whole block for a cover over some of its rows only adds dependencies. *)
let transversal u s (operands : ltarget) ~wires ~reads : unit =
  emit u
    (gate "transversal" (joint_code u operands) None 0)
    ~quantum:wires ~reads:(reads @ s.reads) ~writes:[]

(* The family form of a covering statement (COVER_ACCESS_PROPOSAL.md, D): the cover is laid over the union of the
   family's rows whatever the masks, so the event is that of a covering [transversal] on the cover and on the block of
   every member, selected or not.  It reads the guards around it and the selectors of its factors.  Its mask is a
   parameter expression (a table word): a host input no event writes, which orders nothing, so it is not evaluated.  A
   member the word does not select adds its block to the event, which only adds dependencies.  A family with an input or
   record mask is not this statement and is refused: the cells and records it would read are not known here. *)
let covering_family u s (cover : lfactor) (f : fan) : unit =
  if f.finput || f.fsrc <> None || f.frec <> None then
    refuse "a covering family with an input or record mask in %s" (List.hd s.stack);
  let lo = plain u s "fan bound" f.flo and hi = plain u s "fan bound" f.fhi in
  let member i = { s with env = (f.fbinder, Known (const (lo + i))) :: s.env } in
  let members = List.init (max 0 (hi - lo)) member in
  transversal u s [ cover; f.ffactor ]
    ~wires:(wire u s cover :: List.map (fun at -> wire u at f.ffactor) members)
    ~reads:(factor_reads u s [ cover ] @ List.concat_map (fun at -> factor_reads u at [ f.ffactor ]) members)

let statement (u : Unit_scope.t) (s : scope) (stmt : stmt) : unit =
  match stmt with
  | Alloc ((ALogical | ALogicalOf _), blocks) ->
      let lo, hi = band u s blocks in
      for block = lo to hi - 1 do
        ignore (allocate_block s block)
      done
  | Alloc (APhys, _) | PrepPlus _ | Request _ | Release -> ()
  | Magic (kind, _, Some states) -> magic u s kind states
  | PrepState (_, (PFresh blocks | PFreshOf (_, blocks))) ->
      prepare u s (ancilla_wires u s (band u s blocks)) ~reads:[]
  | PrepState (_, PLogical f) -> prepare u s [ wire u s f ] ~reads:(factor_reads u s [ f ])
  | MergeOp (target, Some m) -> open_merge u s target m
  | Extract (rounds, Some site) -> extract u s rounds site
  | Split (Some x) -> split s x.sblk
  | MeasLogical (f, outcome) -> readout u s f outcome
  | Decode (rounds, Some (reg, range)) -> decode u s rounds reg range
  | Frame operand | CliffordFrame { cfaxis = operand; _ } -> frame u s operand
  | CondFrame (condition, operand) -> frame u s ~condition operand
  | ParityRec (binder, count, _, sels, outcome) -> parity u s binder count sels outcome
  | StoreSrc (reg, index, sel) -> store u s reg index sel
  | PpmRot r -> rotation u s ~axis:r.raxis ~rounds:r.rrounds ~states:r.rmagic
  | Surgery x ->
      let products = surgery_products ~products:x.products ~pfam:x.pfam in
      open_surgery u s ~name:x.wname ~products
        ~blocks:(surgery_blocks ~blocks:x.blocks ~bfam:x.bfam)
        ~outcome:x.sout
  | ExtractSurgery (name, rounds, _, syndromes) -> extract_surgery u s name rounds syndromes
  | SplitSurgery (_, _, name, outcome) -> split_surgery u s name outcome
  | CatMeasure c ->
      cat_measure u s ~products:c.cmproducts ~blocks:c.cmblocks ~rounds:c.cmrounds ~outcome:c.cmout
  | Transversal x ->
      transversal u s x.tblocks ~wires:(List.map (wire u s) x.tblocks) ~reads:(factor_reads u s x.tblocks)
  | TransversalFan x -> covering_family u s x.ucover x.ufan
  | Magic (_, _, None) | MergeOp (_, None) | Extract (_, None) | Split None | Decode (_, None) ->
      refuse "QEC statement without its bands in %s" (List.hd s.stack)
  | CondMerge _ | MergeBatch _ -> refuse "unsupported QEC construct in timed macro %s" (List.hd s.stack)
