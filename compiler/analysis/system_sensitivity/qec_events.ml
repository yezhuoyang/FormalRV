(* The timed events of one .qec unit. *)

open Formalrv_compile
open Gexpr
open Event_index
open Prog_events
open Event_services

(* Installed QEC bodies. A merge and its extraction form one joint event on the
   merged blocks, lasting its rounds; a logical measurement is one readout; a
   decode settles each band it names after reading the Pauli frames of the
   blocks that wrote it. A magic request fills freshly allocated
   logical-ancilla blocks. Data block q is wire 2q; logical-ancilla blocks are
   local to their call frame and fresh at each allocation (odd wires, as in
   ppm_extract). Records are bands local to their frame, plus absolute source
   cells. Guards are all-taken and undecided fan-out masks select every
   member. An event belongs to a Toffoli request when it touches the blocks a
   CCZ or AutoCCZ request filled, or reads an outcome such an event wrote;
   [classify] receives that flag. Gate names carry the rounds they take.
   Each magic request is a zero-time "request" event on the data blocks its
   Toffoli touches, followed by the production of the state on its own
   blocks: a state is asked for when its data are free, never ahead.
   The blocks of a request are those of the events on its state's blocks (the
   state never leaves its unit, so these are the same in every cut of a
   stage) and, beyond them, those of every event of the unit that reads,
   through any chain of records, what such an event wrote: an
   over-approximation, which only adds dependencies and whose reach ends with
   the unit, so a coarser cut of a stage can give a longer path than a finer one.
   Program qubits are the blocks of LogicData, from the macro's placement 0.
   With [intern_data], every block of a
   family other than the fresh-block families is its own wire, a block holding
   several logical qubits included (operations on one block never overlap), and
   a logical-ancilla block allocated outside this unit is fresh on first use.
   The fresh-block families are `LogicalAncilla` and `LogicalAncilla@CODE`
   (blocks of a declared code); their blocks are numbered in one frame, so an
   index names one block whatever its code.
   A transversal statement is one zero-time event on its blocks; a covering
   statement (a block laid over logical rows of a block of another code, rows
   listed or a family a parameter expression selects) is that event on the
   cover and on the covered block: the cover holds the whole block, as every
   operation on some logical qubits of a block does. The rounds after it are
   the stage's own extractions.
   [segment] runs a list of statements with explicit bindings instead of a
   gadget. Merges, extractions and readouts are named
   `kind:CODE[/PHASE]:ROUNDS` after the code of their blocks. *)

let qec_family_codes (file : Qec_ast.qec_file) =
  let codes = Hashtbl.create 8 in
  let add =
    List.iter (function Qec_ast.FFam (code, _, name) -> Hashtbl.replace codes name code | FIdx _ -> ())
  in
  add file.prog_formals;
  List.iter (fun (g : Qec_ast.gadget) -> add g.gformals) file.gadgets;
  codes

let qec_gate kind code phase rounds =
  Printf.sprintf "%s:%s%s:%d" kind code (match phase with Some p -> "/" ^ p | None -> "") rounds

type qec_band = { band_hi : int; raw : int; mutable settled : int option; band_wires : int list }

type qec_merge = {
  merge_name : string;
  merge_wires : int list;
  merge_reads : int list;
  outcome : int * int;
  merge_code : string;
}

let qec_logical_ancilla k =
  {
    Qec_ast.lfam = "LogicalAncilla";
    patch = Gexpr.Lit k;
    logical = Gexpr.Lit 0;
    lkind = Qppm_ast.Z;
    bound_depth = 0;
    lsel = None;
  }

(* What a record stands for, for a caller composing units ([record_names]):
   the Pauli frame of a wire of this extraction, a source cell (register c,
   origin-relative, index), or, in a run of statements ([segment]), bits
   [lo, hi) of a band of the run's call frame that the run reads before it
   writes them, or that one of its events writes. Records not named live
   inside the unit. *)
type qec_record_name =
  | Qec_frame of int
  | Qec_source of bool * bool * int
  (* a source cell that moves with the unit's placement: register c, the
     coefficient of each placement, the index at placements 0 ([Moved]) *)
  | Qec_cell of bool * (int * int) list * int
  | Qec_band_read of Qec_ast.creg * int * int
  | Qec_band_write of Qec_ast.creg * int * int
  | Qec_all_sources (* every source cell at once: a wide parity's read (`walk wide-parities`) *)

(* [cell_needs] receives the needs of the unit's moved source cells ([Moved]). *)
(* [data_names] receives each interned data wire's (family, block); [outside]
   receives each logical-ancilla wire first used here but allocated elsewhere;
   [record_names] the names of records other units may access. With
   [record_names], a run of statements refuses a decode of bits it did not
   write: which blocks wrote them is not known here. *)
(* [globals] as for [extract]: a QEC gadget may read `params` it does not take
   (an entry contract's declared sizes do). *)
(* [wide_parity]: a parity over more than this many source cells reads every
   source cell at once (Qec_all_sources); a source cell written after it in the
   same unit is refused, since nothing in the unit would order the two. One
   written before it in the unit is read by it as well: across units
   Qec_all_sources stands for every source cell, but inside a unit only the
   records an event names order it.
   [wide_inputs] (`walk wide-inputs`): a merge whose family selects its members
   by host-input source cells (`mask=input`) reads every source cell at once
   (Qec_all_sources) instead of the cells, which only adds dependencies. A
   source cell written after such a merge, or after a wide parity, in the same
   unit is then not refused: it reads a record the latest wide event wrote, and
   each wide event reads the one before it, so the write follows every wide
   event of the unit. *)
let qec_extract ?(wide_parity = max_int) ?(wide_inputs = false) ?(globals = []) ?(event_limit = 8_000_000)
    ?(intern_data = false) ?data_names ?outside ?record_names ?cell_needs ?segment ?call_values
    ~unknown_tables ~arrays ~(classify : template:bool -> string -> int) (file : Qec_ast.qec_file) ~gadget
    ~arguments =
  let open Qec_ast in
  let data_families = [ ("LogicData", 0) ] and data_base = 0 in
  let module IM = Map.Make (Int) in
  let declarations = Hashtbl.create 64 in
  List.iter
    (fun (g : gadget) ->
      if Hashtbl.mem declarations g.gname then refuse "duplicate QEC gadget: %s" g.gname;
      Hashtbl.add declarations g.gname g)
    file.gadgets;
  let unknown = unknown_tables in
  let value env e =
    try symbolic ~arrays ~unknown env e
    with Withheld x -> refuse "unavailable input %s determines a QEC operand, bound or record" x
  in
  let plain env what e = natural what (value env e) in
  let next_id = ref 0 in
  let fresh () =
    incr next_id;
    !next_id
  in
  let interned = Hashtbl.create 1024 in
  let name i n = match record_names with Some t -> Hashtbl.replace t i n | None -> () in
  let intern key =
    match Hashtbl.find_opt interned key with
    | Some i -> i
    | None ->
        let i = fresh () in
        Hashtbl.add interned key i;
        (match key with
        | `Frame w -> name i (Qec_frame w)
        | `Source (c, o, b) -> name i (Qec_source (c, o, b))
        | `Cell (c, cs, z) -> name i (Qec_cell (c, cs, z))
        | `All_sources -> name i Qec_all_sources);
        i
  in
  let source_ids = Hashtbl.create 64 and wide_read = ref false in
  (* under [wide_inputs]: a record the latest wide event of the unit wrote *)
  let wide_marker = ref None in
  (* the source cells written so far in the unit, for a wide parity after them *)
  let sources_written = Hashtbl.create 64 and sources_written_list = ref [] in
  (* A run of statements composed with other units names its bands. *)
  let crossing = record_names <> None && segment <> None in
  let band_name reg lo hi read =
    if not crossing then []
    else begin
      let i = fresh () in
      name i (if read then Qec_band_read (reg, lo, hi) else Qec_band_write (reg, lo, hi));
      [ i ]
    end
  in
  let frame_record wire = intern (`Frame wire) in
  let codes = qec_family_codes file in
  (* A family of fresh blocks of a declared code names its code; no formal declares it. *)
  let code_of fam =
    match lanc_code fam with
    | Some code -> code
    | None -> Option.value ~default:"Surface" (Hashtbl.find_opt codes fam)
  in
  let data_wires = Hashtbl.create 1024 in
  let data_wire fam block =
    match Hashtbl.find_opt data_wires (fam, block) with
    | Some w -> w
    | None ->
        let w = 2 * Hashtbl.length data_wires in
        Hashtbl.add data_wires (fam, block) w;
        (match data_names with Some t -> Hashtbl.replace t w (fam, block) | None -> ());
        w
  in
  let records = ref None in
  (* The needs already in [cell_needs] (earlier extractions of the unit), as a set. *)
  let needs_seen =
    lazy
      (let s = Form_set.create 16 in
       Option.iter (fun t -> List.iter (fun n -> Form_set.replace s n ()) !t) cell_needs;
       s)
  in
  let source_cell ?(index = Gexpr.Lit 0) reg (v : value) =
    (match !records with
    | None -> records := Some v.origin
    | Some o when o <> v.origin -> refuse "QEC macro mixes origin-relative and absolute records"
    | Some _ -> ());
    let i =
      intern
        (match v.rel with
        | Fixed -> `Source (reg = Qppm_ast.C, v.origin, v.base)
        | Moved (cs, z, needs) ->
            (match cell_needs with
            | Some t -> add_needs (Lazy.force needs_seen) t needs
            | None ->
                if needs <> [] then refuse "a source cell's index may truncate at another record placement");
            `Cell (reg = Qppm_ast.C, cs, z)
        | Unmovable ->
            refuse "a source cell's index (%s) does not move with its record placement" (Gexpr.pp index))
    in
    Hashtbl.replace source_ids i ();
    i
  in
  (* Bands of one frame and register, keyed by their lower end. *)
  let bands = Hashtbl.create 1024 in
  let band_map frame reg = Option.value ~default:IM.empty (Hashtbl.find_opt bands (frame, reg)) in
  let covering_entries frame reg lo hi =
    let m = band_map frame reg in
    let first = match IM.find_last_opt (fun k -> k <= lo) m with Some (k, _) -> k | None -> lo in
    Seq.fold_left
      (fun acc (k, b) -> if b.band_hi > lo then (k, b) :: acc else acc)
      []
      (Seq.take_while (fun (k, _) -> k < hi) (IM.to_seq_from first m))
    |> List.rev
  in
  let covering frame reg lo hi = List.map snd (covering_entries frame reg lo hi) in
  (* The parts of [lo, hi) no band of this unit covers. *)
  let gaps frame reg lo hi =
    let cursor, acc =
      List.fold_left
        (fun (cursor, acc) (k, b) ->
          let acc = if k > cursor then (cursor, min k hi) :: acc else acc in
          (max cursor b.band_hi, acc))
        (lo, []) (covering_entries frame reg lo hi)
    in
    List.rev (if cursor < hi then (cursor, hi) :: acc else acc)
  in
  (* A later write to an overlapping band replaces the earlier writer. *)
  let write_band frame reg lo hi wires =
    if hi <= lo then refuse "empty record band";
    let m = band_map frame reg in
    let first = match IM.find_last_opt (fun k -> k <= lo) m with Some (k, _) -> k | None -> lo in
    let stale =
      Seq.fold_left
        (fun acc (k, b) -> if b.band_hi > lo then k :: acc else acc)
        []
        (Seq.take_while (fun (k, _) -> k < hi) (IM.to_seq_from first m))
    in
    let m = List.fold_left (fun m k -> IM.remove k m) m stale in
    let b = { band_hi = hi; raw = fresh (); settled = None; band_wires = wires } in
    Hashtbl.replace bands (frame, reg) (IM.add lo b m);
    b.raw
  in
  let current b = Option.value ~default:b.raw b.settled in
  let frames = ref 0 in
  let events = ref [] and count = ref 0 and calls = ref 0 and envelopes = ref 0 and guarded = ref 0 in
  let invocations = Hashtbl.create 16 in
  (* Request: the index of its zero-time event and the data blocks of its
     Toffoli, keyed by the request's identifier. *)
  let template_wires = Hashtbl.create 1024 and template_records = Hashtbl.create 1024 in
  let requests = Hashtbl.create 1024 in
  (* Frame writes order classical updates but never mark a later event as
     part of a Toffoli request. *)
  let emit ?starts ?(frame_writes = []) gate quantum reads writes =
    incr count;
    if !count > event_limit then refuse "QEC event limit exceeded";
    (* Interned data wires are whole blocks: logicals of one multi-logical block
       (LP24) are one operand, so a block takes part in one operation at a time. *)
    let quantum = if intern_data then List.sort_uniq compare quantum else quantum in
    if List.length (List.sort_uniq compare quantum) <> List.length quantum then
      refuse "QEC %s aliases its operands" gate;
    if reads <> [] then incr guarded;
    let reads =
      if !wide_read && List.exists (Hashtbl.mem source_ids) writes then
        match !wide_marker with
        | Some m when wide_inputs -> m :: reads
        | _ -> refuse "a source cell written after a wide parity in one unit"
      else reads
    in
    let wide =
      match Hashtbl.find_opt interned `All_sources with Some a -> List.mem a reads | None -> false
    in
    let reads = if wide then reads @ List.rev !sources_written_list else reads in
    let reads = match !wide_marker with Some m when wide && wide_inputs -> m :: reads | _ -> reads in
    if wide && wide_inputs then begin
      wide_read := true;
      match writes with w :: _ -> wide_marker := Some w | [] -> wide_marker := None
    end;
    List.iter
      (fun w ->
        if Hashtbl.mem source_ids w && not (Hashtbl.mem sources_written w) then begin
          Hashtbl.add sources_written w ();
          sources_written_list := w :: !sources_written_list
        end)
      writes;
    let owners =
      List.sort_uniq compare
        (Option.to_list starts
        @ List.filter_map (Hashtbl.find_opt template_wires) quantum
        @ List.filter_map (Hashtbl.find_opt template_records) reads)
    in
    (match starts with
    | Some t -> List.iter (fun w -> Hashtbl.replace template_wires w t) quantum
    | None -> ());
    List.iter
      (fun t ->
        List.iter (fun r -> Hashtbl.replace template_records r t) writes;
        let index, data = Hashtbl.find requests t in
        Hashtbl.replace requests t (index, List.filter (fun w -> w land 1 = 0) quantum @ data))
      owners;
    events :=
      {
        gate;
        quantum = Array.of_list quantum;
        reads = Array.of_list reads;
        writes = Array.of_list (writes @ frame_writes);
        service = classify ~template:(owners <> []) gate;
      }
      :: !events
  in
  let rec run fuel env frame stack ancillas merges reads p =
    let continue_with = run fuel env frame stack ancillas merges in
    (* A fresh block (`LogicalAncilla`, or `LogicalAncilla@CODE` of a declared code) is the
       ancilla wire its `alloc` made: the two forms share one numbering, so the index alone
       names the block. Every other family's block is a program wire. *)
    let wire env (f : lfactor) =
      if (not (is_lanc f.lfam)) && intern_data then data_wire f.lfam (plain env "data block" f.patch)
      else begin
        if plain env "logical index" f.logical <> 0 then
          refuse "logical index in %s: multi-logical blocks are unsupported" f.lfam;
        match List.assoc_opt f.lfam data_families with
        | Some first ->
            let q = checked_add first (plain env "data block" f.patch) in
            if q < data_base then refuse "data block %s below the macro's placement" f.lfam;
            2 * (q - data_base)
        | None ->
            if is_lanc f.lfam then begin
              let k = plain env "logical-ancilla block" f.patch in
              match Hashtbl.find_opt ancillas k with
              | Some i -> anc_wire frame i
              | None when intern_data ->
                  let instance = 1 + Option.value ~default:0 (Hashtbl.find_opt ancillas (-1)) in
                  Hashtbl.replace ancillas (-1) instance;
                  Hashtbl.replace ancillas k instance;
                  (match outside with Some t -> Hashtbl.replace t (anc_wire frame instance) () | None -> ());
                  anc_wire frame instance
              | None -> refuse "logical ancilla %d used before it is allocated" k
            end
            else refuse "unsupported QEC family %s" f.lfam
      end
    in
    (* The code of a merge: a non-surface family's when one takes part. *)
    let merge_code (t : ltarget) =
      List.fold_left
        (fun acc (f : lfactor) ->
          let c = code_of f.lfam in
          if c <> "Surface" then c else acc)
        "Surface" t
    in
    let rec selector env = function
      | SelBits (reg, b, _) ->
          let lo = plain env "record band" b.lo and hi = plain env "record band" b.hi in
          List.map current (covering frame reg lo hi)
          @
          if crossing then List.concat_map (fun (a, b) -> band_name reg a b true) (gaps frame reg lo hi)
          else []
      | SelSeam -> (
          match !merges with
          | m :: _ -> List.map current (covering frame CRec (fst m.outcome) (snd m.outcome))
          | [] -> refuse "seam selector outside a merge")
      | SelSrc (reg, i) -> [ source_cell ~index:i reg (value env i) ]
      | SelNot s -> selector env s
    in
    let selectors env sels = List.concat_map (selector env) sels in
    let factor_reads env (fs : ltarget) =
      List.concat_map (fun (f : lfactor) -> match f.lsel with Some s -> selector env s | None -> []) fs
    in
    let band env (b : band) = (plain env "band" b.lo, plain env "band" b.hi) in
    let fan_members env = function
      | None -> ([], [])
      | Some (f : fan) ->
          let lo = plain env "fan bound" f.flo and hi = plain env "fan bound" f.fhi in
          let picked = ref [] and inputs = ref [] in
          for v = lo to hi - 1 do
            let env = (f.fbinder, Known (const v)) :: env in
            let selected =
              try natural "fan mask" (symbolic ~arrays ~unknown env f.fmask) <> 0
              with Withheld _ ->
                incr envelopes;
                true
            in
            if selected then begin
              picked := wire env f.ffactor :: !picked;
              (* Selection bits are host-input cells, which no event writes;
                 one at an unavailable address orders nothing. *)
              match f.fsrc with
              | Some _ when f.finput && wide_inputs -> if !inputs = [] then inputs := [ intern `All_sources ]
              | Some s when f.finput -> (
                  match symbolic ~arrays ~unknown env (Gexpr.Add (s, Gexpr.Lit (v - lo))) with
                  | cell -> inputs := source_cell Qppm_ast.C cell :: !inputs
                  | exception Withheld _ -> ())
              | _ -> ()
            end
          done;
          (List.rev !picked, List.rev !inputs)
    in
    match p with
    | Skip -> ()
    | Seq (a, b) ->
        continue_with reads a;
        continue_with reads b
    | ForRange (v, lo, hi, b) ->
        (* A trip count read from an unavailable table is reserved at its
           largest value, as a guard is reserved as taken. *)
        let hi =
          match symbolic ~arrays ~unknown env hi with
          | n -> natural "loop bound" n
          | exception Withheld x -> (
              match try Some (interval ~arrays ~unknown env hi) with Withheld _ -> None with
              | Some (_, Some upper) ->
                  incr envelopes;
                  upper
              | _ -> refuse "unavailable input %s gives a QEC loop no finite bound" x)
        in
        let lo = plain env "loop bound" lo in
        for i = lo to hi - 1 do
          run fuel ((v, Known (const i)) :: List.remove_assoc v env) frame stack ancillas merges reads b
        done
    | Guard (sels, b) -> continue_with (selectors env sels @ reads) b
    | Call (name, args) ->
        let g =
          match Hashtbl.find_opt declarations name with
          | Some g -> g
          | None -> refuse "unknown QEC gadget: %s" name
        in
        if List.length args <> List.length g.gformals then refuse "QEC call arity: %s" name;
        (* A family formal receives a family name, not a number. *)
        invoke (fuel - 1) stack reads name
          (List.map2
             (fun f a -> match f with FFam _ -> Hidden | FIdx _ -> known_or_hidden ~arrays ~unknown env a)
             g.gformals args)
    | Stmt s -> (
        match s with
        | Alloc ((ALogical | ALogicalOf _), b) ->
            let lo, hi = band env b in
            for k = lo to hi - 1 do
              let instance = 1 + Option.value ~default:0 (Hashtbl.find_opt ancillas (-1)) in
              Hashtbl.replace ancillas (-1) instance;
              Hashtbl.replace ancillas k instance
            done
        | Alloc (APhys, _) | PrepPlus _ | Request _ | Release -> ()
        | Magic (kind, _, Some b) -> (
            let lo, hi = band env b in
            let wires = List.init (hi - lo) (fun i -> wire env (qec_logical_ancilla (lo + i))) in
            match kind with
            | MTState -> emit "magic:T" wires reads []
            | MAutoCczState | MCczState ->
                let asked = fresh () in
                Hashtbl.replace requests asked (!count, []);
                emit "request" [] reads [ asked ];
                emit ~starts:asked
                  (if kind = MCczState then "magic:CCZ" else "magic:AutoCCZ")
                  wires (asked :: reads) [])
        | PrepState (_, (PFresh b | PFreshOf (_, b))) ->
            let lo, hi = band env b in
            emit "prep" (List.init (hi - lo) (fun i -> wire env (qec_logical_ancilla (lo + i)))) reads []
        | PrepState (_, PLogical f) -> emit "prep" [ wire env f ] (factor_reads env [ f ] @ reads) []
        | MergeOp (t, Some m) ->
            let members, inputs = fan_members env m.mfan in
            merges :=
              {
                merge_name = m.mname;
                merge_wires = List.map (wire env) t @ members;
                merge_reads = factor_reads env t @ inputs;
                outcome = band env m.mout;
                merge_code = merge_code (t @ match m.mfan with Some f -> [ f.ffactor ] | None -> []);
              }
              :: !merges
        | Extract (rounds, Some site) -> (
            let rounds = plain env "rounds" rounds and lo, hi = band env site.edst in
            match List.find_opt (fun m -> m.merge_name = site.eblk.fam) !merges with
            | Some m ->
                let olo, ohi = m.outcome in
                let out = write_band frame CRec olo ohi m.merge_wires
                and syn = write_band frame CSyn lo hi m.merge_wires in
                emit
                  (qec_gate "merge" m.merge_code site.ephase rounds)
                  m.merge_wires (m.merge_reads @ reads)
                  ([ out; syn ] @ band_name CRec olo ohi false @ band_name CSyn lo hi false)
            | None ->
                let w =
                  wire env
                    {
                      lfam = site.eblk.fam;
                      patch = site.eblk.blk;
                      logical = site.eblk.log;
                      lkind = Qppm_ast.Z;
                      bound_depth = 0;
                      lsel = None;
                    }
                in
                emit
                  (qec_gate "extract" (code_of site.eblk.fam) site.ephase rounds)
                  [ w ] reads
                  (write_band frame CSyn lo hi [ w ] :: band_name CSyn lo hi false))
        | Split (Some sp) ->
            if not (List.exists (fun m -> m.merge_name = sp.sblk) !merges) then
              refuse "split of %s, which is not open" sp.sblk;
            merges := List.filter (fun m -> m.merge_name <> sp.sblk) !merges
        | MeasLogical (f, b) ->
            let w = wire env f and lo, hi = band env b in
            emit
              (qec_gate "readout" (code_of f.lfam) None 1)
              [ w ]
              (factor_reads env [ f ] @ reads)
              (write_band frame CRec lo hi [ w ] :: band_name CRec lo hi false)
        | Decode (rounds, Some (reg, b)) -> (
            let rounds = plain env "rounds" rounds and lo, hi = band env b in
            if crossing && gaps frame reg lo hi <> [] then
              refuse "a decode in %s of bits [%d,%d) an earlier unit wrote" (List.hd stack) lo hi;
            match covering_entries frame reg lo hi with
            | [] -> ()
            | entries ->
                let frames_read =
                  List.sort_uniq compare
                    (List.concat_map (fun (_, e) -> List.map frame_record e.band_wires) entries)
                in
                let raw = List.map (fun (_, e) -> e.raw) entries in
                let settled =
                  List.map
                    (fun (_, e) ->
                      let s = fresh () in
                      e.settled <- Some s;
                      s)
                    entries
                in
                (* Later units read the settled bits. *)
                let named = List.concat_map (fun (k, e) -> band_name reg k e.band_hi false) entries in
                emit (Printf.sprintf "decode:%d" rounds) [] (raw @ frames_read @ reads) (settled @ named))
        | Frame t ->
            emit "frame" []
              (factor_reads env t @ reads)
              []
              ~frame_writes:(List.map (fun f -> frame_record (wire env f)) t)
        (* a run-time Clifford frame (`frame clifford`): a classical update of its block's frame, as a frame *)
        | CliffordFrame { cfaxis = t; _ } ->
            emit "frame" []
              (factor_reads env t @ reads)
              []
              ~frame_writes:(List.map (fun f -> frame_record (wire env f)) t)
        | CondFrame (sels, t) ->
            emit "frame" []
              (selectors env sels @ factor_reads env t @ reads)
              []
              ~frame_writes:(List.map (fun f -> frame_record (wire env f)) t)
        | ParityRec (_, n, _, sels, b)
          when plain env "parity count" n > wide_parity
               && List.for_all (function SelSrc _ | SelNot (SelSrc _) -> true | _ -> false) sels ->
            let lo, hi = band env b in
            wide_read := true;
            emit "parity" [] (intern `All_sources :: reads)
              (write_band frame CRec lo hi [] :: band_name CRec lo hi false)
        | ParityRec (v, n, _, sels, b) ->
            let sources =
              List.concat
                (List.init (plain env "parity count" n) (fun i ->
                     selectors ((v, Known (const i)) :: env) sels))
            in
            let lo, hi = band env b in
            emit "parity" [] (sources @ reads) (write_band frame CRec lo hi [] :: band_name CRec lo hi false)
        | StoreSrc (reg, i, sel) ->
            emit "store" [] (selector env sel @ reads) [ source_cell ~index:i reg (value env i) ]
        | Magic (_, _, None) | MergeOp (_, None) | Extract (_, None) | Split None | Decode (_, None) ->
            refuse "QEC statement without its bands in %s" (List.hd stack)
        | PpmRot r ->
            (* A parametric rotation consumes its declared T states one at a
           time: each is injected by a merge of its rounds with the axis
           blocks and decoded before the next, as synthesis is adaptive. *)
            let axis = List.map (wire env) r.raxis and base_reads = factor_reads env r.raxis @ reads in
            let rounds = plain env "rounds" r.rrounds and code = merge_code r.raxis in
            let previous = ref [] in
            for _ = 1 to plain env "rotation T count" r.rmagic do
              let instance = 1 + Option.value ~default:0 (Hashtbl.find_opt ancillas (-1)) in
              Hashtbl.replace ancillas (-1) instance;
              let t = anc_wire frame instance in
              emit "magic:T" [ t ] base_reads [];
              let outcome = fresh () and settled = fresh () in
              emit (qec_gate "merge" code None rounds) (axis @ [ t ]) (!previous @ base_reads) [ outcome ];
              emit (Printf.sprintf "decode:%d" rounds) [] [ outcome ] [ settled ];
              previous := [ settled ]
            done
        (* Native surgery of a multi-logical code: `surgery` opens it on its
       products' blocks and the blocks it names (whole blocks), `extract surgery`
       is its rounds, timed as a merge's extract, and `split` closes it: its
       readout writes the split's band and takes no time at this layer, as a
       merge's split does. *)
        | Surgery s ->
            let products = Qec_ast.surgery_products ~products:s.products ~pfam:s.pfam in
            let blocks = Qec_ast.surgery_blocks ~blocks:s.blocks ~bfam:s.bfam in
            let factors = List.concat products in
            let block (fam, patch) =
              {
                Qec_ast.lfam = fam;
                patch;
                logical = Gexpr.Lit 0;
                lkind = Qppm_ast.Z;
                bound_depth = 0;
                lsel = None;
              }
            in
            merges :=
              {
                merge_name = s.wname;
                merge_wires =
                  List.sort_uniq compare
                    (List.map (wire env) factors @ List.map (fun b -> wire env (block b)) blocks);
                merge_reads = List.concat_map (factor_reads env) products;
                outcome = band env s.sout;
                merge_code = merge_code factors;
              }
              :: !merges
        | ExtractSurgery (name, rounds, _, syn) -> (
            let rounds = plain env "rounds" rounds and lo, hi = band env syn in
            match List.find_opt (fun m -> m.merge_name = name) !merges with
            | Some m ->
                let olo, ohi = m.outcome in
                let out = write_band frame CRec olo ohi m.merge_wires
                and syn = write_band frame CSyn lo hi m.merge_wires in
                emit
                  (qec_gate "merge" m.merge_code None rounds)
                  m.merge_wires (m.merge_reads @ reads)
                  ([ out; syn ] @ band_name CRec olo ohi false @ band_name CSyn lo hi false)
            | None -> refuse "extract surgery of %s, which is not open" name)
        | SplitSurgery (_, _, name, b) -> (
            match List.find_opt (fun m -> m.merge_name = name) !merges with
            | Some m ->
                let lo, hi = band env b in
                emit "split" m.merge_wires reads
                  (write_band frame CRec lo hi m.merge_wires :: band_name CRec lo hi false);
                merges := List.filter (fun x -> x.merge_name <> name) !merges
            | None -> refuse "split of %s, which is not open" name)
        | CatMeasure c ->
            (* A cat-state measurement holds its block for its cycles, one syndrome round of the block
           each, and writes its outcome bits: timed as a merge's extraction of that many rounds. *)
            let factors = List.concat c.cmproducts in
            let block (fam, patch) =
              {
                Qec_ast.lfam = fam;
                patch;
                logical = Gexpr.Lit 0;
                lkind = Qppm_ast.Z;
                bound_depth = 0;
                lsel = None;
              }
            in
            let wires = List.sort_uniq compare (List.map (wire env) (factors @ List.map block c.cmblocks)) in
            let rounds = plain env "rounds" c.cmrounds and lo, hi = band env c.cmout in
            emit
              (qec_gate "merge" (merge_code factors) None rounds)
              wires
              (List.concat_map (factor_reads env) c.cmproducts @ reads)
              (write_band frame CRec lo hi wires :: band_name CRec lo hi false)
        | Transversal x ->
            (* A transversal gate is one layer of physical gates between syndrome rounds: it orders
           the blocks it acts on, and its time is in the extraction rounds the stage writes after
           it (`extract ... rounds=1`, docs/design/TRANSVERSAL_GATES.md).
           A covering statement (`transversal CX F[e] X[G[b][j]] ..`, a block laid over listed
           rows of a block of another code, docs/design/COVER_ACCESS_PROPOSAL.md, A) is the same
           event: its operands are the cover and the rows, and a row's wire is its block's, so
           the event is on the cover and on the covered block. The rounds of the block and of
           the cover are the extractions the stage writes after it. The bound stays an upper
           bound: the layer has no duration of its own at this layer, and holding the whole
           block for a cover over some of its rows only adds dependencies. *)
            emit
              (qec_gate "transversal" (merge_code x.tblocks) None 0)
              (List.map (wire env) x.tblocks)
              (factor_reads env x.tblocks @ reads)
              []
        | TransversalFan x ->
            (* The family form of a covering statement (COVER_ACCESS_PROPOSAL.md, D): the cover is
           laid over the union of the family's rows whatever the masks, so the event is that of
           a covering [Transversal] on the cover and on the block of every member, selected or
           not, with no duration: its time is in the extraction rounds the stage writes after
           it. It reads the guards around it and the selectors of its factors. Its mask is a
           parameter expression (a table word): a host input no event writes, which orders
           nothing, so it is not evaluated. The bound stays an upper bound: a member the word
           does not select adds its block to the event, which only adds dependencies. A family
           with an input or record mask is not this statement and is refused: the cells and
           records it would read are not known here. *)
            let f = x.ufan in
            if f.finput || f.fsrc <> None || f.frec <> None then
              refuse "a covering family with an input or record mask in %s" (List.hd stack);
            let lo = plain env "fan bound" f.flo and hi = plain env "fan bound" f.fhi in
            let members = List.init (max 0 (hi - lo)) (fun i -> (f.fbinder, Known (const (lo + i))) :: env) in
            emit
              (qec_gate "transversal" (merge_code [ x.ucover; f.ffactor ]) None 0)
              (wire env x.ucover :: List.map (fun env -> wire env f.ffactor) members)
              (factor_reads env [ x.ucover ]
              @ List.concat_map (fun env -> factor_reads env [ f.ffactor ]) members
              @ reads)
              []
        | CondMerge _ | MergeBatch _ -> refuse "unsupported QEC construct in timed macro %s" (List.hd stack))
  and invoke fuel stack reads name values =
    if fuel <= 0 then refuse "recursive QEC macro or excessive call depth";
    incr calls;
    incr frames;
    let frame = !frames in
    Hashtbl.replace invocations name (1 + Option.value ~default:0 (Hashtbl.find_opt invocations name));
    let g =
      match Hashtbl.find_opt declarations name with
      | Some g -> g
      | None -> refuse "unknown QEC gadget: %s" name
    in
    if g.gmagic_in <> [] then refuse "QEC gadget %s expects a prefetched magic state" name;
    if List.length values <> List.length g.gformals then refuse "QEC call arity: %s" name;
    (* A gadget body may name a program parameter; [globals] are their values,
       after the formals, which shadow them. *)
    let env =
      List.concat
        (List.map2 (fun f v -> match f with FIdx x -> [ (x, v) ] | FFam _ -> []) g.gformals values)
      @ globals
    in
    run fuel env frame (name :: stack) (Hashtbl.create 16) (ref []) reads g.gbody
  in
  (match segment with
  | Some (name, bindings, body) ->
      incr frames;
      run 128 (bindings @ globals) !frames [ name ] (Hashtbl.create 16) (ref []) [] body
  | None when call_values <> None -> invoke 128 [] [] gadget (Option.get call_values)
  | None ->
      (* The macro's own formals: its source parameters, then the five relocation
     bases, which are zero in the macro's frame; family formals are names. *)
      let g =
        match Hashtbl.find_opt declarations gadget with
        | Some g -> g
        | None -> refuse "unknown QEC gadget: %s" gadget
      in
      let indices = List.filter_map (function FIdx x -> Some x | FFam _ -> None) g.gformals in
      let bases, params = List.partition (fun x -> String.starts_with ~prefix:"rv_" x) indices in
      if List.length bases <> 5 || List.length params <> List.length arguments then
        refuse "QEC macro %s: %d parameters and %d relocation bases for %d source arguments" gadget
          (List.length params) (List.length bases) (List.length arguments);
      if List.length (List.filter (( = ) Record_origin) arguments) > 1 then
        refuse "more than one record origin";
      let source = List.combine params (List.map argument_slot arguments) in
      let values =
        List.map
          (function
            | FIdx x when List.mem_assoc x source -> List.assoc x source
            | FIdx "rv_database" -> Known (const data_base)
            | FIdx _ -> Known (const 0)
            | FFam _ -> Hidden)
          g.gformals
      in
      invoke 128 [] [] gadget values);
  let events = Array.of_list (List.rev !events) in
  Hashtbl.iter
    (fun _ (index, data) ->
      events.(index) <- { (events.(index)) with quantum = Array.of_list (List.sort_uniq compare data) })
    requests;
  {
    events;
    calls = !calls;
    invocations = Hashtbl.fold (fun k v acc -> (k, v) :: acc) invocations [] |> List.sort compare;
    envelopes = !envelopes;
    guarded_events = !guarded;
    relative_records = !records = Some true;
  }
