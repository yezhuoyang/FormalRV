(* P2 expand, one statement of any kind. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Expand_ladders
open Expand_merge
open Expand_extract
open Expand_states
open Expand_rotations
open Window_parities
open Lattice_templates
open Lattice_merges
open Lattice_extraction
open Expand_lattice

let allocate (e : env) (kind : Qec_ast.areg) (b : Qec_ast.band) : prog =
  match kind with
  | APhys ->
      let w = width_of b and g = fresh e "a" in
      e.anc <- (key "ancilla" b.lo, (g, Lit 0, w)) :: e.anc;
      Def (g, w, GPhys)
  | ALogical -> Logical_ports.of_file_code e b
  | ALogicalOf code -> Logical_ports.of_declared_code e code b

let prepare_plus (e : env) (b : Qec_ast.band) : prog =
  let g, off = anc_group e b in
  let v = fresh e "rv_plus" in
  For (v, Lit 0, width_of b, Op (G1 ("H", QG (g, fold (Add (off, Var v))))))

let merge (e : env) (tgt : Qec_ast.ltarget) (m : Qec_ast.merged_blk) : prog =
  match lattice_of e tgt m with
  | Some (t, edge, turned) ->
      let pre, folds = Held_frames.before_lattice_merge e tgt m.Qec_ast.mfan in
      seq pre (expand_lattice_merge ~folds e t edge turned tgt m)
  | None -> seq (release_held e ~keep:(fun h -> meets h tgt = `Pass)) (expand_merge e tgt m)

let decode (e : env) (rounds : idx) (reg : Qec_ast.creg) (b : Qec_ast.band) : prog =
  match if reg = CSyn then window_of_syndrome e b else None with
  | Some (n, w) ->
      Sysc_ir.timed_hook ("window decode " ^ n) (fun () -> Decode_windows.decode_window e rounds n w)
  | None -> Band_decode.expand e rounds reg b

(* A frame update under one record band and no other selector is held with `defer-frames`. *)
let conditional_frame (e : env) (sels : Qec_ast.csel list) (tgt : Qec_ast.ltarget) : prog =
  match sel_bands e sels with
  | [ cond ] when !defer_frames && List.for_all (fun (f : Qec_ast.lfactor) -> f.Qec_ast.lsel = None) tgt ->
      e.held <- e.held @ [ { hcond = cond; htgt = tgt; hemit = frame_ops e [ cond ] } ];
      Skip
  | reads -> frame_ops e reads tgt

let store_source (e : env) (r : Qppm_ast.creg) (i : idx) (sel : Qec_ast.csel) : prog =
  let band = sel_band e sel in
  (match band with BS _ -> refuse "a source record store reads a measured band" | _ -> ());
  Op (Parity (fresh e "rv_parity", Lit 1, Lit 1, [ band ], BS (r, i), band_len band))

let expand_stmt (e : env) (s : Qec_ast.stmt) : prog =
  match s with
  | Alloc (kind, b) -> allocate e kind b
  | PrepPlus b -> prepare_plus e b
  | MergeOp (tgt, Some m) -> merge e tgt m
  | MergeOp (_, None) -> refuse "merge requires an explicit canonical-product descriptor"
  | Extract (rounds, site) -> (
      match e.seam with
      | Some { lattice = Some l; _ } when l.lsyn = None -> expand_lattice_extract e l rounds site
      | _ -> expand_extract e rounds site)
  | Split site -> (
      match e.seam with
      | Some { lattice = Some l; _ } -> expand_lattice_split e l site
      | _ -> Merge_split.expand_split e site)
  | Decode (_, None) -> refuse "decode requires an explicit record band"
  | Decode (rounds, Some (reg, b)) -> decode e rounds reg b
  | Magic (k, count, dst) -> expand_magic e k count dst
  | PrepState (st, dst) -> expand_prepare e st dst
  | Frame tgt -> frame_ops e [] tgt
  | CondFrame (sels, tgt) -> conditional_frame e sels tgt
  | MeasLogical (f, b) ->
      let pre = Held_frames.before_readout e f in
      seq pre (Block_readout.expand_measure e f b)
  | Transversal { tgate; tblocks } -> expand_transversal e tgate tblocks
  | TransversalFan { ugate; ucover; ufan } -> expand_cover_fan e ugate ucover ufan
  | CatMeasure { cmcats; cmname; cmproducts; cmblocks; cmstitch; cmanc; cmrounds; cmout; cmvia; _ } ->
      Cat_measurement.expand e ~via:cmvia ~cats:cmcats ~wname:cmname ~products:cmproducts ~blocks:cmblocks
        ~stitch:cmstitch ~anc:cmanc ~rounds:cmrounds ~out:cmout
  | CliffordFrame { cfaxis; _ } -> Expand_premise.clifford_frame e cfaxis
  | ParityRec (v, n, mask, sels, dst) -> Parity_record.expand e v n mask sels dst
  | StoreSrc (r, i, sel) -> store_source e r i sel
  | PpmRot { rneg; raxis; rexp; rmagic; rrounds; _ } ->
      expand_rotation e ~neg:rneg ~axis:raxis ~exp:rexp ~magic:rmagic ~rounds:rrounds
  | Surgery { sys; wname; products; blocks; pfam; bfam; sanc; sout; _ } ->
      (* families expanded to the literal lists (Qec_ast.surgery_products / surgery_blocks) *)
      Sysc_ir.timed_hook ("window open " ^ wname) (fun () ->
          Open_windows.open_window e ~sys ~wname
            ~products:(Qec_ast.surgery_products ~products ~pfam)
            ~blocks:(Qec_ast.surgery_blocks ~blocks ~bfam)
            ~sanc ~sout)
  | ExtractSurgery (w, rounds, u, s) ->
      Sysc_ir.timed_hook ("window extract " ^ w) (fun () -> Extract_windows.extract_window e w rounds u s)
  | SplitSurgery (_, _, w, b) ->
      Sysc_ir.timed_hook ("window split " ^ w) (fun () -> Split_windows.split_window e w b)
  | MergeBatch (ts, Some m) -> seq_all (expand_batch e ts m)
  | MergeBatch (_, None) -> refuse "a mergebatch requires an explicit descriptor"
  | CondMerge _ -> refuse "legacy condmerge has no explicit resource descriptor"
  | Request _ -> refuse "legacy region request has no physical operand binding"
  | Release -> refuse "legacy release has no named ownership boundary"
