(* The .qec tree, shifts: every register of a body moved by the base that its caller passes. *)

open Gexpr
open Qec_ast

(* Band shifting — the machinery SSA needs.

   A gadget body is lowered with its cursors starting at zero, so its bands read
   `c[0,72) c[72,96) ...` — pure offsets.  It is then shifted by a symbolic base,
   and the base is a formal the call site supplies.  A call inside a loop passes
   `base + (v - lo) * W`, so trip `v` writes a band no other trip writes.

   Without this a gadget called twice writes the same bits.  In
     MeasAdder, `gidneyInterior(i)` is called inside `for i`; with absolute bands
     in its body every trip would decode the same `c[9912,9936)`.  Single
     assignment is not a style rule here — two trips' syndromes landing in one
     band is a decoder reading one trip's data as another's. *)

(** Apply [f] to the element [k] places from the end (0 = last). *)
let shift_nth_from_end (k : int) (xs : idx list) (f : idx -> idx) : idx list =
  List.rev (List.mapi (fun i e -> if i = k then f e else e) (List.rev xs))

(* docs/design/SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md, addition A: a record-selected factor's
   selector names a band like a guard's, so every walk that moves the guard's register moves it too. *)

(** Add [base] to every classical band the program writes. *)
let map_factor_sels (g : csel list -> csel list) (s : stmt) : stmt =
  let f (x : lfactor) =
    match x.lsel with
    | None -> x
    | Some sel -> ( match g [ sel ] with [ sel ] -> { x with lsel = Some sel } | _ -> x)
  in
  let t = List.map f in
  match s with
  | MergeOp (tg, m) ->
      MergeOp
        ( t tg,
          Option.map
            (fun m -> { m with mfan = Option.map (fun fan -> { fan with ffactor = f fan.ffactor }) m.mfan })
            m )
  | MergeBatch (ts, m) -> MergeBatch (List.map t ts, m)
  | Extract (r, Some e) -> Extract (r, Some { e with eparents = Option.map t e.eparents })
  | Split (Some sp) -> Split (Some { sp with yields = t sp.yields })
  | PrepState (state, PLogical x) -> PrepState (state, PLogical (f x))
  | Frame tg -> Frame (t tg)
  | CondFrame (l, tg) -> CondFrame (l, t tg)
  | MeasLogical (x, bd) -> MeasLogical (f x, bd)
  | CondMerge (l, t1, t2) -> CondMerge (l, t t1, t t2)
  | PpmRot r -> PpmRot { r with raxis = t r.raxis }
  | Surgery s ->
      Surgery
        {
          s with
          products = List.map t s.products;
          pfam = Option.map (fun (v, lo, hi, p) -> (v, lo, hi, t p)) s.pfam;
        }
  | SplitSurgery (ps, pfam, w, b) ->
      SplitSurgery (List.map t ps, Option.map (fun (v, lo, hi, p) -> (v, lo, hi, t p)) pfam, w, b)
  | CatMeasure c -> CatMeasure { c with cmproducts = List.map t c.cmproducts }
  | CliffordFrame c -> CliffordFrame { c with cfaxis = t c.cfaxis }
  | x -> x

let rec shift_syn (base : idx) (above : int) (p : prog) : prog =
  let b (x : band) : band = { lo = Add (base, x.lo); hi = Add (base, x.hi) } in
  (* A guard's selector is a band, so it moves with the band it names.
     Missed here, a guard reads bits nobody wrote:
       the measurement's band shifts per trip and the guard's does not, so
       `check_bits` reports `c[9396] READ UNWRITTEN` inside a loop whose writer is two lines up.
     Only its own register.  A `CRec` selector moves with the `c` base and a `CSyn` one with the
       syndrome base; `SelSeam` names bits the system layer owns and moves with neither. *)
  let selm (want : creg) (l : csel list) : csel list =
    List.map
      (function
        (* `d > above` — the same test `shift_lanc` applies to a factor, and the same reason. *)
        | SelBits (r, bd, d) when r = want && d > above -> SelBits (r, b bd, d)
        | SelNot (SelBits (r, bd, d)) when r = want && d > above -> SelNot (SelBits (r, b bd, d))
        | x -> x)
      l
  in
  let st : stmt -> stmt = function
    | CondFrame (l, tg) -> CondFrame (selm CSyn l, tg)
    | CondMerge (l, tt, te) -> CondMerge (selm CSyn l, tt, te)
    | Extract (r, Some si) -> Extract (r, Some { si with edst = b si.edst })
    | ExtractSurgery (w, r, checks, syn) -> ExtractSurgery (w, r, checks, b syn)
    (* A `c`-register decode must not be shifted twice.  If this arm matched every decode
       — `Some (rg, bd)` for any register — then, as `shift_rec` matches the `CRec`
       ones too, a logical readout's decode would move by the syndrome base and the
       `c` base: `measure X[…] -> c[i*9, i*9+3)` followed by
       `decode rounds=3 c[i*9 + i*144, …)`, reading bits nobody wrote.
       The syndrome base has no business in the `c` index space — this walk
       moves the syndrome register only, exactly as the note below says of
       `MeasLogical`. *)
    | Decode (r, Some (CSyn, bd)) -> Decode (r, Some (CSyn, b bd))
    | StoreSrc (r, i, s) -> StoreSrc (r, i, List.hd (selm CSyn [ s ]))
    (* A measurement record shifts too.  If no walk moves `MeasLogical`,
       every gadget's outcome bit stays at its zero-relative offset: two
       gadgets called at different bases both write bit 48.  The SSA checker
       catches it — which is the whole reason it grounds the program instead of
       trusting the by-construction argument. *)
    (* `shift_syn` moves the syndrome register only.  A logical measurement's
       outcome lives in `c`, a different index space with its own base — see
       `shift_c`.  Shifting it here would move it by the wrong base. *)
    | x -> x
  in
  match p with
  | Skip -> Skip
  | Stmt x -> Stmt (map_factor_sels (selm CSyn) (st x))
  | Seq (a, c) -> Seq (shift_syn base above a, shift_syn base above c)
  | ForRange (v, lo, hi, body) -> ForRange (v, lo, hi, shift_syn base above body)
  (* A guard is a scope, not a statement: its selector moves with the register
     the guard reads, exactly as `CondFrame`'s does, and its body is shifted like
     any other block. *)
  | Guard (sel, body) -> Guard (selm CSyn sel, shift_syn base above body)
  (* A call's base argument must shift too, and forgetting it is invisible.
     Every emitted call ends with the bases the
     callee's own bands are written relative to, then the registers.  Returning the call
     unchanged leaves `gidneyInterior(i, 0, 0)` on every trip of its loop: the gadget is
     correctly parameterised, the loop correctly advances its cursor, and the two
     never meet.  The text parses, the widths are right, and every trip decodes
     the same bits. *)
  (* The register arguments are appended last.
     The reader partitions a gadget's formals into index formals and register declarations and
     rebuilds the binding order as `indexFormals ++ registerBases` - so wherever the declaration
     sits in the signature, the call must pass the register last. *)
  (* The convention, with two ancilla registers and two register arguments:
       …, rv_ancillabase, rv_logicalancillabase, rv_synbase, rv_recbase,
          <LogicData>, <LogicalAncilla>
     counted from the end: 0 LogicalAncilla, 1 LogicData, 2 rec, 3 syn, 4 lanc, 5 anc. *)
  | Call (nm, args) -> Call (nm, shift_nth_from_end 3 args (fun e -> Add (base, e)))

(** Add [base] to every physical ancilla band — corridors and the merge chain. Two registers, two shifts: a
    logical-ancilla band must not move with a corridor, or a gadget's T-port lands wherever its routing
    happens to. *)
let rec shift_anc (base : idx) (p : prog) : prog =
  let b (x : band) : band = { lo = Add (base, x.lo); hi = Add (base, x.hi) } in
  let st : stmt -> stmt = function
    | Alloc (APhys, bd) -> Alloc (APhys, b bd)
    | PrepPlus bd -> PrepPlus (b bd)
    | Surgery s -> Surgery { s with sanc = b s.sanc }
    | CatMeasure c -> CatMeasure { c with cmanc = b c.cmanc }
    | ExtractSurgery (w, r, checks, syn) -> ExtractSurgery (w, r, b checks, syn)
    | PpmRot r -> PpmRot { r with ranc = b r.ranc }
    | MergeOp (t, Some m) -> MergeOp (t, Some { m with manc = b m.manc; mcheck_anc = b m.mcheck_anc })
    | MergeBatch (t, Some m) -> MergeBatch (t, Some { m with manc = b m.manc; mcheck_anc = b m.mcheck_anc })
    | Extract (r, Some si) -> Extract (r, Some { si with eanc = Option.map b si.eanc })
    | x -> x
  in
  match p with
  | Skip -> Skip
  | Stmt x -> Stmt (st x)
  | Seq (a, c) -> Seq (shift_anc base a, shift_anc base c)
  | ForRange (v, lo, hi, body) -> ForRange (v, lo, hi, shift_anc base body)
  | Guard (sel, body) -> Guard (sel, shift_anc base body)
  (* Positional convention (stated in `shift_syn`): the physical ancilla base
     is 5 from the end. *)
  | Call (nm, args) -> Call (nm, shift_nth_from_end 5 args (fun e -> Add (base, e)))

(* Add [base] to every logical ancilla band — encoded ancilla blocks and the magic
    destination that names one — and to every `LogicalAncilla` factor whose patch
    was bound deeper than [above], i.e. inside the body being shifted.

    If the factors are not shifted the `.qec` contradicts itself: inside a
      loop the `alloc` says `LogicalAncilla[i*3, i*3 + 1)` and the merge three lines
      later says `LogicalAncilla[0]`, on every trip.  See `lfactor.bound_depth` for
      what that does one layer down.  A patch bound outside the loop (depth <=
      [above]) is not the body's to move: its `alloc` was not shifted, so its uses
      must not be either. *)
let rec shift_lanc (base : idx) (above : int) (p : prog) : prog =
  let b (x : band) : band = { lo = Add (base, x.lo); hi = Add (base, x.hi) } in
  let f (x : lfactor) : lfactor =
    if is_lanc x.lfam && x.bound_depth > above then { x with patch = Add (base, x.patch) } else x
  in
  let t (xs : ltarget) : ltarget = List.map f xs in
  let st : stmt -> stmt = function
    | Alloc (ALogical, bd) -> Alloc (ALogical, b bd)
    | Alloc (ALogicalOf code, bd) -> Alloc (ALogicalOf code, b bd)
    (* It moves with its own alloc, or the pair comes apart.  A prepare that
       stays put while the alloc shifts names a block nothing has brought
       online, and the whole unit is refused by name - which is the right failure
       and the wrong cause. *)
    | PrepState (sp, PFresh bd) -> PrepState (sp, PFresh (b bd))
    | PrepState (sp, PFreshOf (code, bd)) -> PrepState (sp, PFreshOf (code, b bd))
    | PrepState (sp, PLogical x) -> PrepState (sp, PLogical (f x))
    | Magic (k, c, Some bd) -> Magic (k, c, Some (b bd))
    | MergeOp (tg, m) ->
        MergeOp
          ( t tg,
            Option.map
              (fun m -> { m with mfan = Option.map (fun fn -> { fn with ffactor = f fn.ffactor }) m.mfan })
              m )
    | Extract (r, Some si) ->
        (* a direct extraction of an encoded ancilla block names it twice, in its address and as
           its one parent: the address follows the parent *)
        let parents = Option.map t si.eparents in
        let eblk =
          match parents with
          | Some [ p ] when is_lanc si.eblk.fam && String.equal p.lfam si.eblk.fam ->
              { si.eblk with blk = p.patch }
          | _ -> si.eblk
        in
        Extract (r, Some { si with eparents = parents; eblk })
    | Surgery s ->
        (* A slot has no separate depth tag: recover it from the exact original
           product factors bound to that slot, before moving either side. *)
        let originals = List.concat s.products @ match s.pfam with None -> [] | Some (_, _, _, xs) -> xs in
        let block (fam, patch) =
          if fam <> areg_pretty ALogical then (fam, patch)
          else
            let depths =
              List.filter_map
                (fun (x : lfactor) ->
                  if x.lfam = fam && fold x.patch = fold patch then Some x.bound_depth else None)
                originals
              |> List.sort_uniq compare
            in
            match depths with
            | [ depth ] -> (fam, if depth > above then Add (base, patch) else patch)
            | _ -> invalid_arg "shift_lanc: surgery slot has no unambiguous product binding depth"
        in
        let bfam =
          match s.bfam with
          | Some (_, _, _, fam, _) when fam = areg_pretty ALogical ->
              invalid_arg "shift_lanc: logical-ancilla block family has no binding depth"
          | bfam -> bfam
        in
        Surgery
          {
            s with
            products = List.map t s.products;
            blocks = List.map block s.blocks;
            bfam;
            pfam = Option.map (fun (v, lo, hi, xs) -> (v, lo, hi, t xs)) s.pfam;
          }
    | SplitSurgery (ps, pfam, w, rd) ->
        SplitSurgery (List.map t ps, Option.map (fun (v, lo, hi, xs) -> (v, lo, hi, t xs)) pfam, w, rd)
    | CatMeasure c ->
        (* a block moves as the factors bound to it do (the rule of a surgery slot, above) *)
        let block (fam, patch) =
          if fam <> areg_pretty ALogical then (fam, patch)
          else
            let depths =
              List.filter_map
                (fun (x : lfactor) ->
                  if x.lfam = fam && fold x.patch = fold patch then Some x.bound_depth else None)
                (List.concat c.cmproducts)
              |> List.sort_uniq compare
            in
            match depths with
            | [ depth ] -> (fam, if depth > above then Add (base, patch) else patch)
            | _ -> invalid_arg "shift_lanc: a catmeasure block has no unambiguous product binding depth"
        in
        CatMeasure { c with cmproducts = List.map t c.cmproducts; cmblocks = List.map block c.cmblocks }
    | CliffordFrame c -> CliffordFrame { c with cfaxis = t c.cfaxis }
    | CondMerge (l, t1, t2) -> CondMerge (l, t t1, t t2)
    | MergeBatch (ts, m) -> MergeBatch (List.map t ts, m)
    | Split (Some s) -> Split (Some { s with yields = t s.yields })
    | Frame tg -> Frame (t tg)
    | CondFrame (l, tg) -> CondFrame (l, t tg)
    | MeasLogical (x, bd) -> MeasLogical (f x, bd)
    | PpmRot r -> PpmRot { r with raxis = t r.raxis }
    | Transversal x -> Transversal { x with tblocks = t x.tblocks }
    | TransversalFan x ->
        TransversalFan { x with ucover = f x.ucover; ufan = { x.ufan with ffactor = f x.ufan.ffactor } }
    | x -> x
  in
  match p with
  | Skip -> Skip
  | Stmt x -> Stmt (st x)
  | Seq (a, c) -> Seq (shift_lanc base above a, shift_lanc base above c)
  | ForRange (v, lo, hi, body) -> ForRange (v, lo, hi, shift_lanc base above body)
  | Guard (sel, body) -> Guard (sel, shift_lanc base above body)
  (* one further from the end than the physical base: the convention is
     `…, rv_ancillabase, rv_logicalancillabase, rv_synbase, rv_recbase, <registers>` *)
  | Call (nm, args) -> Call (nm, shift_nth_from_end 4 args (fun e -> Add (base, e)))

(* The synthetic formals every gadget gains.  No source line can write one:
    they carry the reserved prefix below. *)
(* Generated names carry no special character.

    `#` is the comment character.  `QParamQEC/Parser.lean`
      :56 is `((l.splitOn "#").headD "").trim`, so every emitted line containing
      a name such as `#ab` is truncated on read:

          alloc ancilla[#ab,#ab + 5)   ->   alloc ancilla[

      The round-trip breaks for every gadget.  A `#` name looks safe because
      the reader strips everything from `#`
      to end of line, so no source line can name one.  That makes the names
      unforgeable in source and unreadable in the artifact, which is the wrong
      half of the trade.

    Unforgeability is enforced, not lexical: the reserved prefix `rv_` is
      a perfectly ordinary identifier, and `Qppm_parse` refuses it in source. *)
let reserved_prefix : string = "rv_"

(* Spelled out.  The name is `ancilla`, not `anc`, and the rule is
   not only about registers: a formal named `rv_ancbase` is an abbreviation a reader
   has to expand, in a file whose whole purpose is being read. *)
let anc_base_formal : string = "rv_ancillabase"

(** The logical ancilla register's base — its own, because its index space is its own. A gadget called twice
    needs disjoint encoded ancillas exactly as it needs disjoint corridors, and one base cannot separate both.
*)
let lanc_base_formal : string = "rv_logicalancillabase"

let syn_base_formal : string = "rv_synbase"

(** The `c` register's base. Without it `gidFirstRevPatched` and its callee `gidFirstRev` both write
    `c[0..2]`, which the checker catches. If syndrome and answers shared one register they would share one
    base and one cursor; splitting the registers without splitting the bases would be a silent regression. *)
let rec_base_formal : string = "rv_recbase"

(** The source frame base (S1 phase 2a, option A): a gadget whose body (or a callee's) reads host-input
    selection bits (`mask=input`) gets this formal, right after its source formals; its cells are `rv_srcbase
    \+ k`, absolute, so nothing below the .qec relocates them. *)
let src_base_formal : string = "rv_srcbase"

(** **The data register's base — the view an enclosing `@ shift(e)` gives the callee.**

    Without it the shift is dropped at every call. R1.17 applies `@ shift(e)` to the source's flat index
    through `ctx.wire_off`, and `of_factor` reads it — but if the call constructor does not pass it, a gadget
    invoked under a shift is compiled as if there were none. `Gidney2025` calls `gidneyAddNoCarry` inside `@
    shift(dlogBase):`; following its callees reaches `gidneyFirst` acting on `LogicData[2]` where the source
    says `dlogBase + 2`. At `dlogBase = 1356` the emitted program would touch block 2 and the source's block
    1358 — two different qubits, no diagnostic anywhere.

    It is a formal, not a rewrite. A gadget body is compiled once with its data indices written `rv_database +
    k`; the caller supplies its own accumulated offset, so nested shifts compose by addition exactly as the
    three other bases do, and every existing grounded walk gets the absolute index for free because the formal
    is bound positionally like any other.

    First in the synthetic block, so `shift_syn`/`shift_anc`/`shift_lanc`/ `shift_rec` — which count from the
    end — keep their positions. *)
let data_base_formal : string = "rv_database"

(** Add [base] to every `c`-register band — logical-measurement outcomes and the decodes that read them. *)
let rec shift_rec (base : idx) (above : int) (p : prog) : prog =
  let b (x : band) : band = { lo = Add (base, x.lo); hi = Add (base, x.hi) } in
  (* A guard's selector is a band, so it moves with the band it names.
     Missed here, a guard reads bits nobody wrote:
       the measurement's band shifts per trip and the guard's does not, so
       `check_bits` reports `c[9396] READ UNWRITTEN` inside a loop whose writer is two lines up.
     Only its own register.  A `CRec` selector moves with the `c` base and a `CSyn` one with the
       syndrome base; `SelSeam` names bits the system layer owns and moves with neither. *)
  let selm (want : creg) (l : csel list) : csel list =
    List.map
      (function
        (* `d > above` — the same test `shift_lanc` applies to a factor, and the same reason. *)
        | SelBits (r, bd, d) when r = want && d > above -> SelBits (r, b bd, d)
        | SelNot (SelBits (r, bd, d)) when r = want && d > above -> SelNot (SelBits (r, b bd, d))
        | x -> x)
      l
  in
  let st : stmt -> stmt = function
    | PpmRot r -> PpmRot { r with rbits = b r.rbits }
    | MeasLogical (f, bd) -> MeasLogical (f, b bd)
    | Surgery s -> Surgery { s with sout = b s.sout }
    | CatMeasure c -> CatMeasure { c with cmout = b c.cmout }
    | SplitSurgery (ts, pfam, w, rd) -> SplitSurgery (ts, pfam, w, b rd)
    | ParityRec (v, n, m, s, bd) -> ParityRec (v, n, m, selm CRec s, b bd)
    | StoreSrc (r, i, s) -> StoreSrc (r, i, List.hd (selm CRec [ s ]))
    | MergeOp (t, Some m) ->
        let fan fn = { fn with frec = Option.map (fun e -> Add (base, e)) fn.frec } in
        MergeOp (t, Some { m with mout = b m.mout; mfan = Option.map fan m.mfan })
    | MergeBatch (t, Some m) -> MergeBatch (t, Some { m with mout = b m.mout })
    | Decode (r, Some (CRec, bd)) -> Decode (r, Some (CRec, b bd))
    | CondFrame (l, tg) -> CondFrame (selm CRec l, tg)
    | CondMerge (l, tt, te) -> CondMerge (selm CRec l, tt, te)
    | x -> x
  in
  match p with
  | Skip -> Skip
  | Stmt x -> Stmt (map_factor_sels (selm CRec) (st x))
  | Seq (a, c) -> Seq (shift_rec base above a, shift_rec base above c)
  | ForRange (v, lo, hi, body) -> ForRange (v, lo, hi, shift_rec base above body)
  | Guard (sel, body) -> Guard (selm CRec sel, shift_rec base above body)
  | Call (nm, args) -> Call (nm, shift_nth_from_end 2 args (fun e -> Add (base, e)))

(** Add [base] to every source-frame address the program names: a `mask=input` family's cell base, and the
    `rv_srcbase` argument of a call to a gadget that has one ([has_source]). That argument stands right after
    the callee's source formals, so it is the 8th from the end (the seven frame roles follow it). Nothing else
    moves: source cells written or read by `source c[..]` statements keep their absolute addresses, as below
    the .qec. *)
let rec shift_src ~(has_source : string -> bool) (base : idx) (p : prog) : prog =
  let st : stmt -> stmt = function
    | MergeOp (t, Some ({ mfan = Some fn; _ } as m)) when fn.fsrc <> None ->
        MergeOp (t, Some { m with mfan = Some { fn with fsrc = Option.map (fun s -> Add (base, s)) fn.fsrc } })
    | x -> x
  in
  match p with
  | Skip -> Skip
  | Stmt x -> Stmt (st x)
  | Seq (a, c) -> Seq (shift_src ~has_source base a, shift_src ~has_source base c)
  | ForRange (v, lo, hi, body) -> ForRange (v, lo, hi, shift_src ~has_source base body)
  | Guard (sel, body) -> Guard (sel, shift_src ~has_source base body)
  | Call (nm, args) when has_source nm -> Call (nm, shift_nth_from_end 7 args (fun e -> Add (base, e)))
  | Call _ -> p
