(* One trip of the spacelike MAJ/UMA sweep
   (AutoCCZ s.5), generated from the box gadget's own `.qec` body.

   A trip gadget has the box's formals (a, b, cin, the synthetic bases and the two
   registers).  In the trip, `a` names the previous carry block C; the box itself
   reads its carry on B, half of a fresh Bell pair.  Program order, before
   [Spacelike.rewrite]:

     imports   the previous trip's exported frames on C (condition bits at local
               [0, e), written there by the previous trip)
     bell      LogicalAncilla A, B in |+>; merge Z_A Z_B; frame X_B
     box       the box on (B, b, cin); its frames on cin are exported: their
               condition bits are copied to local [w, w + e), the next trip's
               import area, and the frames are not applied here
     out       merge X_C X_A; read Z_C, Z_A; frames X_B, X_B, Z_B
     back      reset C to |+>; A' in |+>; merge Z_A' Z_C; frame X_C;
               merge X_B X_A'; read Z_B, Z_A'; frames X_C, X_C, Z_C

   The rewrite then moves the box ahead of the Bell measurement (I1) and defers
   every frame (I2), so the Bell measurement of C waits for no classical tail.
   Merges and reads are cloned from the box's own statements, so rounds and
   ancilla sizes are the code's.

   A box lowered by transversal gates (`transversal-gates`: no two-factor merge, a
   transversal CX) teleports by transversal gates instead (Zhou2025 F14, its bridge
   qubits B0, B1):

     bell      A in |+>, B in |0>; transversal CX A B
     out       transversal CX C A, then the box's rounds on C; read Z_A, X_C;
               frames X_B, Z_B; C prepared in |0> at once
     back      A' in |+>; transversal CX A' C, rounds on C; transversal CX B A';
               read Z_A', X_B; frames X_C, Z_C

   The rounds after a gate on C are the box's own first extraction and decode,
   cloned; a LogicalAncilla block has none, as in the box. *)

open Gexpr
open Qec_ast
open Qec_shift
open Qec_totals

exception Unsupported of string

let unsupported fmt = Printf.ksprintf (fun s -> raise (Unsupported s)) fmt
let lit e = match fold e with Lit n -> n | e -> unsupported "non-literal local band %s" (pp e)

(* An upper bound of a natural expression whose variables are unknown naturals
   (the box's band sizes carry `[a <> b]` brackets). *)
let inf = max_int / 4

let rec upper e =
  match e with
  | Lit n -> n
  | Var _ -> inf
  | Add (a, b) -> min inf (upper a + upper b)
  | Sub (a, b) -> max 0 (upper a - lower b)
  | Mul (a, b) ->
      let x = upper a and y = upper b in
      if x = 0 || y = 0 then 0 else if x >= inf / max 1 y then inf else x * y
  | _ -> inf

and lower e =
  match e with
  | Lit n -> n
  | Var _ -> 0
  | Add (a, b) -> lower a + lower b
  | Sub (a, b) ->
      let u = upper b in
      if u >= inf then 0 else max 0 (lower a - u)
  | Mul (a, b) -> lower a * lower b
  | _ -> 0

let bound_hi e =
  match fold e with
  | Lit n -> n
  | e ->
      let u = upper e in
      if u >= inf then unsupported "an unbounded local band %s" (pp e) else u

(* Highest local extent of each register in a straight-line body. *)
type extents = { bits : int; la : int; anc : int; syn : int }

let extents (p : prog) : extents =
  let e = ref { bits = 0; la = 0; anc = 0; syn = 0 } in
  let hi (b : band) = bound_hi b.hi in
  let rec walk = function
    | Skip | Call _ -> ()
    | Seq (a, b) ->
        walk a;
        walk b
    | ForRange (_, _, _, b) | Guard (_, b) -> walk b
    | Stmt s -> (
        let x = !e in
        e :=
          match s with
          | Alloc (ALogical, b) | PrepState (_, PFresh b) | Magic (_, _, Some b) ->
              { x with la = max x.la (hi b) }
          | Alloc (APhys, b) | PrepPlus b -> { x with anc = max x.anc (hi b) }
          | MergeOp (_, Some m) ->
              { x with bits = max x.bits (hi m.mout); anc = max x.anc (max (hi m.manc) (hi m.mcheck_anc)) }
          | Extract (_, Some si) ->
              {
                x with
                syn = max x.syn (hi si.edst);
                anc = (match si.eanc with Some a -> max x.anc (hi a) | None -> x.anc);
              }
          | Decode (_, Some (CSyn, b)) -> { x with syn = max x.syn (hi b) }
          | Decode (_, Some (CRec, b)) | MeasLogical (_, b) | ParityRec (_, _, _, _, b) ->
              { x with bits = max x.bits (hi b) }
          | _ -> x)
  in
  walk p;
  !e

(* Move every local band of a body by the given offsets. *)
let shift_all ~bits ~la ~anc ~syn (p : prog) : prog =
  let p = if la = 0 then p else shift_lanc (Lit la) (-1) p in
  let p = if anc = 0 then p else shift_anc (Lit anc) p in
  let p = if syn = 0 then p else shift_syn (Lit syn) (-1) p in
  let p = if bits = 0 then p else shift_rec (Lit bits) (-1) p in
  p

let rec flatten = function Skip -> [] | Seq (a, b) -> flatten a @ flatten b | p -> [ p ]
let seq_of = Spacelike.seq_of

(* Templates cloned from the box. *)

(* The first two-factor merge group: corridor allocation, preparation, check
   allocation, merge, rounds, decodes, split. *)
let merge2_template (box : prog) : prog list =
  let items = flatten box in
  let rec find acc = function
    | [] -> unsupported "the box has no two-factor merge to clone"
    | (Stmt (MergeOp ([ _; _ ], Some _)) as m) :: rest ->
        let rec tail acc = function
          | (Stmt (Split _) as s) :: _ -> List.rev (s :: acc)
          | (Stmt (Extract _ | Decode _) as s) :: r -> tail (s :: acc) r
          | _ -> unsupported "a merge group without its split"
        in
        (* The corridor statements just before the merge. *)
        let rec lead acc = function
          | (Stmt (Alloc (APhys, _) | PrepPlus _) as s) :: r -> lead (s :: acc) r
          | _ -> acc
        in
        lead [] acc @ tail [ m ] rest
    | x :: rest -> find (x :: acc) rest
  in
  find [] items

(* The first single-factor logical read with its decode. *)
let read_template (box : prog) : prog list =
  let rec find = function
    | [] -> unsupported "the box has no logical read to clone"
    | (Stmt (MeasLogical _) as m) :: (Stmt (Decode (_, Some (CRec, _))) as d) :: _ -> [ m; d ]
    | _ :: rest -> find rest
  in
  find (flatten box)

let counter = ref 0

(* Instantiate a merge group on new factors, its bands moved by the offsets. *)
let merge2 template ~bits ~anc ~syn (f1 : lfactor) (f2 : lfactor) : prog list =
  incr counter;
  let rename = Printf.sprintf "SpacelikeMerged%d" !counter in
  let g = shift_all ~bits ~la:0 ~anc ~syn (seq_of template) in
  List.map
    (function
      | Stmt (MergeOp (_, Some m)) -> Stmt (MergeOp ([ f1; f2 ], Some { m with mname = rename }))
      | Stmt (Extract (r, Some si)) ->
          Stmt
            (Extract
               ( r,
                 Some
                   {
                     si with
                     eblk = { si.eblk with fam = rename };
                     eparents = Option.map (fun _ -> [ f1; f2 ]) si.eparents;
                   } ))
      | Stmt (Split (Some _)) -> Stmt (Split (Some { sblk = rename; yields = [ f1; f2 ] }))
      | s -> s)
    (flatten g)

let read template ~bits (f : lfactor) : prog list =
  List.map
    (function
      | Stmt (MeasLogical (_, b)) ->
          Stmt (MeasLogical (f, { lo = fold (Add (b.lo, Lit bits)); hi = fold (Add (b.hi, Lit bits)) }))
      | Stmt (Decode (r, Some (CRec, b))) ->
          Stmt
            (Decode (r, Some (CRec, { lo = fold (Add (b.lo, Lit bits)); hi = fold (Add (b.hi, Lit bits)) })))
      | s -> s)
    template

let merge_out (group : prog list) =
  match List.find_map (function Stmt (MergeOp (_, Some m)) -> Some m.mout | _ -> None) group with
  | Some b -> b
  | None -> unsupported "no merge outcome"

let read_out (group : prog list) =
  match List.find_map (function Stmt (MeasLogical (_, b)) -> Some b | _ -> None) group with
  | Some b -> b
  | None -> unsupported "no read outcome"

(* One trip. *)

type trip = {
  body : prog; (* the rewritten trip, local bands *)
  width : int; (* local record width: the next trip's base is this far on *)
  exports : (int list * ltarget) list; (* export bit offsets (from [width]) and targets on cin *)
}

(* [box]: the box body; [data_fam]: the data family; [a]/[cin]: the carry-in and
   carry-out formals' patch expressions in the box; [imports]: the previous trip's
   exports ([] for the first trip), read at local [import_at + offset].  This
   trip's own records start at local [own_at]; its exports are copied to
   [export_at + index] (default: right after its own records). *)
let trip ~(box : prog) ~(data_fam : string) ~(a : idx) ~(cin : idx) ~(imports : (int list * ltarget) list)
    ?(own_at = 0) ?(import_at = 0) ?export_at () : trip =
  (* Frames conditioned on a negated selector are XORs of positive ones; the
     rewrite reasons about positive conditions only. *)
  let box = expand_negated_frames box in
  let lanc = areg_pretty ALogical in
  let ext = extents box in
  let transversal =
    match merge2_template box with
    | _ -> false
    | exception Unsupported _ ->
        List.exists (function Stmt (Transversal { tgate = "CX"; _ }) -> true | _ -> false) (flatten box)
  in
  let m2 = if transversal then [] else merge2_template box and rd = read_template box in
  let depth = 0 in
  let la i k = { lfam = lanc; patch = Lit i; logical = Lit 0; lkind = k; bound_depth = depth; lsel = None } in
  let data p k = { lfam = data_fam; patch = p; logical = Lit 0; lkind = k; bound_depth = 0; lsel = None } in
  let is_data_at p (f : lfactor) = f.lfam = data_fam && fold f.patch = fold p in
  (* Local layout: this trip's records from [own_at]: the box, then the rest. *)
  let box_bits = own_at in
  let box' = shift_all ~bits:box_bits ~la:0 ~anc:0 ~syn:0 box in
  (* The box's carry input becomes B. *)
  let ia = ext.la and ib = ext.la + 1 and ia' = ext.la + 2 in
  let to_b (f : lfactor) = if is_data_at a f then la ib f.lkind else f in
  let rec map_factors p =
    match p with
    | Skip | Call _ -> p
    | Seq (x, y) -> Seq (map_factors x, map_factors y)
    | ForRange (v, lo, hi, b) -> ForRange (v, lo, hi, map_factors b)
    | Guard (s, b) -> Guard (s, map_factors b)
    | Stmt s ->
        Stmt
          (match s with
          | MergeOp (t, m) ->
              MergeOp
                ( List.map to_b t,
                  Option.map
                    (fun (m : merged_blk) ->
                      { m with mfan = Option.map (fun fn -> { fn with ffactor = to_b fn.ffactor }) m.mfan })
                    m )
          | Extract (r, Some si) ->
              let on_a = si.eblk.fam = data_fam && fold si.eblk.blk = fold a in
              Extract
                ( r,
                  Some
                    {
                      si with
                      eparents = Option.map (List.map to_b) si.eparents;
                      eblk = (if on_a then { si.eblk with fam = lanc; blk = Lit ib } else si.eblk);
                    } )
          | Split (Some s) -> Split (Some { s with yields = List.map to_b s.yields })
          | Frame t -> Frame (List.map to_b t)
          | CondFrame (l, t) -> CondFrame (l, List.map to_b t)
          | MeasLogical (f, b) -> MeasLogical (to_b f, b)
          | PrepState (s, PLogical f) -> PrepState (s, PLogical (to_b f))
          | Transversal t -> Transversal { t with tblocks = List.map to_b t.tblocks }
          | x -> x)
  in
  let box' = map_factors box' in
  (* Cursors after the box. *)
  let bits = ref (box_bits + ext.bits) and anc = ref ext.anc and syn = ref ext.syn in
  let m2_ext = extents (seq_of m2) and rd_ext = extents (seq_of rd) in
  (* the box's first extraction of a data block and its decode: the rounds after a transversal gate *)
  let round_template =
    if not transversal then []
    else
      let rec find = function
        | (Stmt (Extract (_, Some si)) as x) :: rest when si.eblk.fam = data_fam -> (
            match
              List.find_opt
                (function Stmt (Decode (_, Some (CSyn, b))) -> fold b.lo = fold si.edst.lo | _ -> false)
                rest
            with
            | Some dcd -> [ x; dcd ]
            | None -> unsupported "the box's extraction has no decode")
        | _ :: rest -> find rest
        | [] -> unsupported "the box has no extraction of a data block to clone"
      in
      find (flatten box)
  in
  let r_ext = extents (seq_of round_template) in
  let merge f1 f2 =
    let g = merge2 m2 ~bits:!bits ~anc:!anc ~syn:!syn f1 f2 in
    bits := !bits + m2_ext.bits;
    anc := !anc + m2_ext.anc;
    syn := !syn + m2_ext.syn;
    g
  in
  let read_ f =
    let lo = List.find_map (function Stmt (MeasLogical (_, b)) -> Some (lit b.lo) | _ -> None) rd in
    let lo = Option.value ~default:0 lo in
    let g = read rd ~bits:(!bits - lo) f in
    bits := !bits + (rd_ext.bits - lo);
    g
  in
  let sel (b : band) = SelBits (CRec, b, depth) in
  let frame (b : band) t = Stmt (CondFrame ([ sel b ], t)) in
  let alloc_plus i =
    [
      Stmt (Alloc (ALogical, { lo = Lit i; hi = Lit (i + 1) }));
      Stmt (PrepState (PSPlus, PFresh { lo = Lit i; hi = Lit (i + 1) }));
    ]
  in
  let c k = data a k in
  (* imports *)
  let imports_stmts =
    List.map
      (fun (offs, t) ->
        let conds = List.map (fun o -> sel { lo = Lit (import_at + o); hi = Lit (import_at + o + 1) }) offs in
        let t = List.map (fun (f : lfactor) -> c f.lkind) t in
        if conds = [] then Stmt (Frame t) else Stmt (CondFrame (conds, t)))
      imports
  in
  let bell, out, back =
    if transversal then begin
      (* rounds on C after a gate: the template's bands moved past this trip's cursors *)
      let rounds_on_c () =
        let lo = function
          | Stmt (Extract (_, Some si)) ->
              Some (lit si.edst.lo, match si.eanc with Some b -> lit b.lo | None -> 0)
          | _ -> None
        in
        let s0, a0 = Option.value ~default:(0, 0) (List.find_map lo round_template) in
        let g = shift_all ~bits:0 ~la:0 ~anc:(!anc - a0) ~syn:(!syn - s0) (seq_of round_template) in
        anc := !anc + (r_ext.anc - a0);
        syn := !syn + (r_ext.syn - s0);
        List.map
          (function
            | Stmt (Extract (r, Some si)) ->
                Stmt (Extract (r, Some { si with eblk = { si.eblk with blk = a } }))
            | x -> x)
          (flatten g)
      in
      let cx x y = Stmt (Transversal { tgate = "CX"; tblocks = [ x; y ] }) in
      let blk i = block_factor ~depth lanc (Lit i) and cb = block_factor data_fam a in
      let alloc_zero i =
        [
          Stmt (Alloc (ALogical, { lo = Lit i; hi = Lit (i + 1) }));
          Stmt (PrepState (PSZero, PFresh { lo = Lit i; hi = Lit (i + 1) }));
        ]
      in
      let bell = alloc_plus ia @ alloc_zero ib @ [ cx (blk ia) (blk ib) ] in
      let out_cx = cx cb (blk ia) :: rounds_on_c () in
      let out_za = read_ (la ia Qppm_ast.Z) in
      let out_xc = read_ (c Qppm_ast.X) in
      let out_xc_read, out_xc_decode =
        match out_xc with [ r; d ] -> (r, d) | _ -> unsupported "a read without its decode"
      in
      let out =
        out_cx @ out_za
        @ [ out_xc_read; Stmt (PrepState (PSZero, prep_factor PSZero (c Qppm_ast.Z))); out_xc_decode ]
        @ [ frame (read_out out_za) [ la ib Qppm_ast.X ]; frame (read_out out_xc) [ la ib Qppm_ast.Z ] ]
      in
      let back_cx = cx (blk ia') cb :: rounds_on_c () in
      let back_m = [ cx (blk ib) (blk ia') ] in
      let back_za = read_ (la ia' Qppm_ast.Z) in
      let back_xb = read_ (la ib Qppm_ast.X) in
      let back =
        alloc_plus ia' @ back_cx @ back_m @ back_za @ back_xb
        @ [ frame (read_out back_za) [ c Qppm_ast.X ]; frame (read_out back_xb) [ c Qppm_ast.Z ] ]
      in
      (bell, out, back)
    end
    else begin
      (* bell *)
      let bell_m = merge (la ia Qppm_ast.Z) (la ib Qppm_ast.Z) in
      let bell = alloc_plus ia @ alloc_plus ib @ bell_m @ [ frame (merge_out bell_m) [ la ib Qppm_ast.X ] ] in
      (* out *)
      let out_m = merge (c Qppm_ast.X) (la ia Qppm_ast.X) in
      let out_za = read_ (la ia Qppm_ast.Z) in
      let out_zc = read_ (c Qppm_ast.Z) in
      (* The read of C is followed at once by its reset (in [back]): read, reset,
     decode, the shape that keeps C live. *)
      let out_zc_read, out_zc_decode =
        match out_zc with [ r; d ] -> (r, d) | _ -> unsupported "a read without its decode"
      in
      (* Teleport C into B, C then reset to |+> at once (read, reset, decode). *)
      let out =
        out_m @ out_za
        @ [ out_zc_read; Stmt (PrepState (PSPlus, prep_factor PSPlus (c Qppm_ast.X))); out_zc_decode ]
        @ [
            frame (read_out out_zc) [ la ib Qppm_ast.X ];
            frame (read_out out_za) [ la ib Qppm_ast.X ];
            frame (merge_out out_m) [ la ib Qppm_ast.Z ];
          ]
      in
      (* back *)
      let back_bell = merge (la ia' Qppm_ast.Z) (c Qppm_ast.Z) in
      let back_m = merge (la ib Qppm_ast.X) (la ia' Qppm_ast.X) in
      let back_zb = read_ (la ib Qppm_ast.Z) in
      let back_za = read_ (la ia' Qppm_ast.Z) in
      let back =
        alloc_plus ia' @ back_bell
        @ [ frame (merge_out back_bell) [ c Qppm_ast.X ] ]
        @ back_m @ back_zb @ back_za
        @ [
            frame (read_out back_zb) [ c Qppm_ast.X ];
            frame (read_out back_za) [ c Qppm_ast.X ];
            frame (merge_out back_m) [ c Qppm_ast.Z ];
          ]
      in
      (bell, out, back)
    end
  in
  (* The specification: teleport C into B, the box on B, teleport B back into C. *)
  let program = seq_of (imports_stmts @ bell @ out @ flatten box' @ back) in
  let box_items = flatten box' and out_items = out in
  let hoisted p = List.memq p box_items in
  let barrier p = match bell with first :: _ -> p == first | [] -> false in
  let is_cin (f : lfactor) = f.lfam = data_fam && fold f.patch = fold cin in
  (* SPACELIKE_NOREWRITE=1 (debugging): the program as written, no exports. *)
  (* Exports land at [export_at + index]; without a slot (the sizing pass) far
     away, so they do not count in the width. *)
  let base = match export_at with Some x -> x | None -> 1_000_000 in
  let export_dst i = { lo = Lit (base + i); hi = Lit (base + i + 1) } in
  let rewritten, exported, used =
    if Sys.getenv_opt "SPACELIKE_NOREWRITE" = Some "1" then (program, [], (extents program).bits)
    else
      Spacelike.rewrite_exporting ~hoisted ~barrier ~defer_frames:true ~export:is_cin ~export_dst
        ~fresh_bits:!bits program
  in
  ignore out_items;
  let width = used - own_at in
  if base < used then unsupported "the export area (%d) overlaps the trip's records (%d)" base used;
  let at = ref 0 in
  let exports =
    List.map
      (fun (conds, tg) ->
        let offs =
          List.map
            (fun _ ->
              let o = !at in
              incr at;
              o)
            conds
        in
        (offs, tg))
      exported
  in
  { body = rewritten; width; exports }
