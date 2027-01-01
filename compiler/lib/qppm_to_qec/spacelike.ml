(* The spacelike carry of AutoCCZ s.5, as a
   program rewrite of a straight-line `.qec` segment.  No IR semantics change:
   the rewritten program equals the original under program-order semantics, by
   two identities.

   (I1) Operations on disjoint blocks and records commute.
   (I2) Frame deferral: [CondFrame(s, P); S] = [S'; CondFrame(s, P')], where S
        holds only measurements, preparations, magic requests, record parities,
        frames and transversal Clifford gates, P acts on no block S reads by a
        delayed choice, P' is P conjugated by the transversal gates of S it
        passes ([P; U] = [U; U P U†], Zhou2025 F14), and S' reads the outcome
        of every measurement M that anticommutes with the frame as it is where
        M is (P before a gate, its conjugate after) as outcome XOR s.

   A frame's condition may be a conjunction (the AutoCCZ fixups fire on choice
   AND outcome); its correction is then a record AND, computed with the
   conjunctive record parity.

   [rewrite]:
   1. moves each hoisted quantum unit to just after the last unit it shares a
      block or record with, and after the barrier unit (I1);
   2. places every frame and consumer (delayed-choice read, record parity), in
      original order, at the earliest point after the writers of its condition
      and every originally earlier unit touching its blocks; a frame that thereby
      follows an originally later measurement it anticommutes with flips that
      outcome, and every later reader of the outcome reads the corrected value
      (I2).
   Refused (by exception): an unconditional frame deferred past an
   anticommuting measurement (no constant record), a frame on a delayed-choice
   block, a seam selector, a binder-indexed record parity reading a corrected
   outcome, or a quantum unit that follows a consumer it depends on. *)

open Gexpr
open Qec_ast

exception Unsupported of string

let unsupported fmt = Printf.ksprintf (fun s -> raise (Unsupported s)) fmt

(* Keys: what a statement touches. *)

let lit e = match fold e with Lit n -> Some n | _ -> None
let key_idx e = pp (fold e)

(* A key is a name (a block, a merged region) or an interval of one register
   at one symbolic offset.  Two footprints meet when they share a name or two
   intervals of the same register and offset overlap. *)
type key = Name of string | Iv of string * int * int

let same_block (f : lfactor) (g : lfactor) =
  f.lfam = g.lfam && fold f.patch = fold g.patch && fold f.logical = fold g.logical

let key_meet a b =
  match (a, b) with
  | Name x, Name y -> x = y
  | Iv (r, l1, h1), Iv (s, l2, h2) -> r = s && l1 < h2 && l2 < h1
  | _ -> false

let meets (a : key list) (b : key list) = List.exists (fun x -> List.exists (key_meet x) b) a

(* An index as (symbolic part, constant); a nonlinear subterm is an atom. *)
let split_affine (e : idx) : string * int =
  let merge a b =
    let tbl = Hashtbl.create 4 in
    List.iter
      (fun (v, k) -> Hashtbl.replace tbl v (k + Option.value ~default:0 (Hashtbl.find_opt tbl v)))
      (a @ b);
    Hashtbl.fold (fun v k acc -> if k = 0 then acc else (v, k) :: acc) tbl [] |> List.sort compare
  in
  let rec go e =
    match e with
    | Lit n -> ([], n)
    | Var v -> ([ (v, 1) ], 0)
    | Add (a, b) ->
        let t, c = go a and u, d = go b in
        (merge t u, c + d)
    | Sub (a, b) ->
        let t, c = go a and u, d = go b in
        (merge t (List.map (fun (v, k) -> (v, -k)) u), c - d)
    | Mul (Lit k, a) | Mul (a, Lit k) ->
        let t, c = go a in
        (List.map (fun (v, j) -> (v, j * k)) t, c * k)
    | e -> ([ (pp e, 1) ], 0)
  in
  let t, c = go (fold e) in
  (String.concat "+" (List.map (fun (v, k) -> Printf.sprintf "%d*%s" k v) t), c)

let band_keys prefix (b : band) =
  let tl, cl = split_affine b.lo and th, ch = split_affine b.hi in
  if tl = th then [ Iv (prefix ^ tl, cl, ch) ] else [ Name (prefix ^ key_idx b.lo ^ "-" ^ key_idx b.hi) ]

(* A block is one index of its family: the same interval form as the family's
   allocation bands, so a use meets its allocation. *)
let block_key (f : lfactor) =
  let t, c = split_affine f.patch in
  Iv (f.lfam ^ ":" ^ t, c, c + 1)

let lanc = areg_pretty ALogical
let rec_keys = band_keys "c:"
let syn_keys = band_keys "syndrome:"

let rec sel_keys = function
  | SelBits (CRec, b, _) -> rec_keys b
  | SelBits (CSyn, b, _) -> syn_keys b
  | SelSeam -> unsupported "a seam selector cannot be corrected"
  | SelSrc _ -> unsupported "a source-register selector cannot be corrected"
  | SelNot s -> sel_keys s

(* A selector indexed by a parity's binder: one key set per value. *)
let binder_sel_keys v n sel =
  match (lit n, sel) with
  | Some n, SelBits (r, band, d) ->
      List.concat
        (List.init n (fun i ->
             let at e = fold (subst_idx [ (v, Lit i) ] e) in
             sel_keys (SelBits (r, { lo = at band.lo; hi = at band.hi }, d))))
  | _ -> sel_keys sel

let stmt_keys (s : stmt) : key list =
  match s with
  | Alloc (ALogical, b) -> band_keys (lanc ^ ":") b
  | Alloc (APhys, b) | PrepPlus b -> band_keys "ancilla:" b
  | PrepState (_, PFresh b) -> band_keys (lanc ^ ":") b
  | Magic (_, _, Some b) -> band_keys (lanc ^ ":") b
  | Magic (_, _, None) -> []
  | MergeOp (_, Some { mfan = Some _; _ }) -> unsupported "a merge over a parametric family"
  | MergeOp (t, m) -> (
      List.map block_key t
      @
      match m with
      | Some m ->
          (Name ("M:" ^ m.mname) :: rec_keys m.mout)
          @ band_keys "ancilla:" m.manc @ band_keys "ancilla:" m.mcheck_anc
      | None -> [])
  | Extract (_, Some e) -> (
      (Name ("M:" ^ e.eblk.fam) :: syn_keys e.edst)
      @ match e.eanc with Some a -> band_keys "ancilla:" a | None -> [])
  | Extract (_, None) -> []
  | Split (Some s) -> Name ("M:" ^ s.sblk) :: List.map block_key s.yields
  | Split None -> []
  | Decode (_, Some (CRec, b)) -> rec_keys b
  | Decode (_, Some (CSyn, b)) -> syn_keys b
  | Decode (_, None) -> []
  | MeasLogical (f, b) -> block_key f :: rec_keys b
  | ParityRec (v, n, _, sels, b) -> List.concat_map (binder_sel_keys v n) sels @ rec_keys b
  | PrepState (_, PLogical f) -> [ block_key f ]
  | Frame t -> List.map block_key t
  | CondFrame (sels, t) -> List.concat_map sel_keys sels @ List.map block_key t
  | Transversal { tblocks; _ } -> List.map block_key tblocks
  | _ -> unsupported "statement outside the spacelike rewrite's fragment"

let rec prog_keys = function
  | Skip -> []
  | Stmt s -> stmt_keys s
  | Seq (a, b) -> prog_keys a @ prog_keys b
  | Guard (sels, b) -> List.concat_map sel_keys sels @ prog_keys b
  | ForRange _ | Call _ -> unsupported "loop or call inside a spacelike segment"

(* Units. *)

type kind =
  | Quantum of (ltarget * band * bool) option (* measured operator, outcome band, destructive *)
  | Consumer (* readout pair / ParityRec: reads selectors *)
  | FrameU of csel list * ltarget (* conjunction of selectors; [] = unconditional *)

type unit_ = {
  stmts : prog list;
  keys : key list;
  kind : kind;
  resets : lfactor list;
  hoist : bool;
  index : int;
}

let rec flatten = function Skip -> [] | Seq (a, b) -> flatten a @ flatten b | p -> [ p ]

(* Right-nested, as R1 emits: a read then a reset is Seq (read, Seq (reset, _)). *)
let rec seq_of = function [] -> Skip | [ p ] -> p | p :: ps -> Seq (p, seq_of ps)

(* A destructive readout, optionally followed by the decode of its band. *)
let readout = function
  | Stmt (MeasLogical (f, b)) -> Some (f, b)
  | Seq (Stmt (MeasLogical (f, b)), Stmt (Decode (_, Some (CRec, b')))) when b = b' -> Some (f, b)
  | _ -> None

(* A runtime if/else of two destructive readouts of one block, `when s: read`
   then `when ¬s: read`, is one consumer unit: it reads `s` and nothing else
   observes which branch ran. *)
let complementary_pair = function
  | Guard ([ s ], a), Guard ([ SelNot s' ], b) when s = s' -> (
      match (readout a, readout b) with
      | Some (f, _), Some (g, _) when same_block f g -> Some (s, f)
      | _ -> None)
  | _ -> None

let rec pair_up = function
  | g1 :: g2 :: rest when complementary_pair (g1, g2) <> None -> Seq (g1, g2) :: pair_up rest
  | x :: rest -> x :: pair_up rest
  | [] -> []

(* A guard whose body is only frames is a frame; any other guard is opaque. *)
let frames_of_guard sels body =
  List.map
    (function
      | Stmt (CondFrame (inner, t)) -> Some (sels @ inner, t) | Stmt (Frame t) -> Some (sels, t) | _ -> None)
    (flatten body)

let units_of ~(hoisted : prog -> bool) (p : prog) : unit_ list =
  let items = pair_up (flatten p) in
  let out = ref [] and cur = ref None and n = ref 0 and cur_resets = ref [] in
  let push ?(kind = Quantum None) ?(resets = []) stmts =
    incr n;
    out :=
      {
        stmts;
        keys = List.concat_map prog_keys stmts;
        kind;
        resets;
        hoist = List.exists hoisted stmts;
        index = !n;
      }
      :: !out
  in
  let flush () =
    match !cur with
    | Some (stmts, kind) ->
        push ~kind ~resets:!cur_resets (List.rev stmts);
        cur := None;
        cur_resets := []
    | None -> ()
  in
  let extend s =
    match !cur with
    | Some (stmts, kind) -> cur := Some (s :: stmts, kind)
    | None -> cur := Some ([ s ], Quantum None)
  in
  List.iter
    (fun item ->
      match item with
      (* A merge unit: corridor allocation and preparation, the merge, its rounds,
       decodes and split. *)
      | Stmt (Alloc (APhys, _)) | Stmt (PrepPlus _) ->
          (match !cur with Some (_, Quantum None) -> () | _ -> flush ());
          extend item
      | Stmt (MergeOp (t, Some m)) -> (
          match !cur with
          | Some (stmts, Quantum None) -> cur := Some (item :: stmts, Quantum (Some (t, m.mout, false)))
          | _ ->
              flush ();
              cur := Some ([ item ], Quantum (Some (t, m.mout, false))))
      | Stmt (Extract _) | Stmt (Split _) -> (
          extend item;
          match item with Stmt (Split _) -> flush () | _ -> ())
      | Stmt (Decode _) -> extend item
      | Stmt (MeasLogical (f, b)) ->
          flush ();
          cur := Some ([ item ], Quantum (Some ([ f ], b, true)))
      | Seq (g1, g2) when complementary_pair (g1, g2) <> None ->
          flush ();
          cur := Some ([ item ], Consumer)
      | Stmt (ParityRec _) ->
          flush ();
          push ~kind:Consumer [ item ]
      (* A read immediately followed by the preparation of its block (a reset) is
       one unit (the block stays live only for that shape). *)
      | Stmt (PrepState (_, PLogical f)) -> (
          match !cur with
          | Some (([ Stmt (MeasLogical (g, _)) ] as stmts), kind) when same_block f g ->
              cur := Some (item :: stmts, kind);
              cur_resets := [ f ]
          | _ ->
              flush ();
              push ~resets:[ f ] [ item ])
      | Stmt (CondFrame (sels, t)) ->
          flush ();
          push ~kind:(FrameU (sels, t)) [ item ]
      | Stmt (Frame t) ->
          flush ();
          push ~kind:(FrameU ([], t)) [ item ]
      | Guard (sels, body) ->
          flush ();
          let fs = frames_of_guard sels body in
          if List.for_all Option.is_some fs then
            List.iter
              (fun f ->
                let sels, t = Option.get f in
                push ~kind:(FrameU (sels, t)) [ Stmt (CondFrame (sels, t)) ])
              fs
          else push [ item ]
      | Stmt _ ->
          flush ();
          push [ item ]
      | _ -> unsupported "loop or call inside a spacelike segment")
    items;
  flush ();
  List.rev !out

(* Pauli algebra and record values. *)

(* A Pauli frame conjugated by a transversal Clifford gate (U P U†, up to sign): the gate acts on every
   logical of its blocks at once (docs/design/TRANSVERSAL_GATES.md), so logical i of one block maps with
   logical i of the other.  CX (control, target): X_c -> X_c X_t, Z_t -> Z_c Z_t; XCX: Z_c -> Z_c X_t,
   Z_t -> X_c Z_t; CZ: X_a -> X_a Z_b, X_b -> Z_a X_b; H: X <-> Z; S, Sdg: X <-> Y.  Factors combine
   letter by letter on one logical (X Z = Y up to phase); a record-selected factor or an unknown gate
   is refused. *)
let conjugate_frame (gate : string) (blocks : ltarget) (tg : ltarget) : ltarget =
  let on b (f : lfactor) = f.lfam = b.lfam && fold f.patch = fold b.patch in
  if List.exists (fun (f : lfactor) -> f.lsel <> None) tg then
    unsupported "a record-selected frame factor past a transversal gate";
  if not (List.exists (fun f -> List.exists (fun b -> on b f) blocks) tg) then tg
  else begin
    (* the frame as (x, z) bits per (family, patch, logical), in first-seen order *)
    let cells : ((string * idx * idx) * (lfactor * bool * bool)) list ref = ref [] in
    let key (f : lfactor) = (f.lfam, fold f.patch, fold f.logical) in
    let add (f : lfactor) x z =
      match List.assoc_opt (key f) !cells with
      | Some (g, x0, z0) ->
          cells := List.map (fun (k, v) -> if k = key f then (k, (g, x0 <> x, z0 <> z)) else (k, v)) !cells
      | None -> cells := !cells @ [ (key f, (f, x, z)) ]
    in
    let bits (f : lfactor) =
      match f.lkind with
      | Qppm_ast.X -> (true, false)
      | Qppm_ast.Z -> (false, true)
      | Qppm_ast.Y -> (true, true)
    in
    let at (b : lfactor) (f : lfactor) =
      { f with lfam = b.lfam; patch = b.patch; bound_depth = b.bound_depth }
    in
    List.iter
      (fun (f : lfactor) ->
        let x, z = bits f in
        match (gate, blocks) with
        | ("CX" | "XCX" | "CZ"), [ a; b ] when on a f || on b f -> (
            let first = on a f in
            let other = if first then b else a in
            match (gate, first) with
            | "CX", true ->
                add f x z;
                if x then add (at other f) true false
            | "CX", false ->
                add f x z;
                if z then add (at other f) false true
            | "XCX", true ->
                add f x z;
                if z then add (at other f) true false
            | "XCX", false ->
                add f x z;
                if z then add (at other f) true false
            | _ ->
                add f x z;
                if x then add (at other f) false true)
        | ("H" | "S" | "Sdg"), [ a ] when on a f -> if gate = "H" then add f z x else add f x (z <> x)
        | ("CX" | "XCX" | "CZ"), [ _; _ ] | ("H" | "S" | "Sdg"), [ _ ] -> add f x z
        | _ -> unsupported "a transversal %s on %d blocks has no frame conjugation" gate (List.length blocks))
      tg;
    List.filter_map
      (fun (_, ((f : lfactor), x, z)) ->
        match (x, z) with
        | false, false -> None
        | true, false -> Some { f with lkind = Qppm_ast.X }
        | false, true -> Some { f with lkind = Qppm_ast.Z }
        | true, true -> Some { f with lkind = Qppm_ast.Y })
      !cells
  end

let anticommute (a : ltarget) (b : ltarget) =
  let n =
    List.fold_left
      (fun n f -> List.fold_left (fun n g -> if same_block f g && f.lkind <> g.lkind then n + 1 else n) n b)
      0 a
  in
  n land 1 = 1

(* A condition's true value in terms of raw records. *)
type value = VBit of csel | VXor of value list | VAnd of value list

let band_within (inner : band) (outer : band) =
  match (lit inner.lo, lit inner.hi, lit outer.lo, lit outer.hi) with
  | Some a, Some b, Some c, Some d -> c <= a && b <= d && a < b
  | _ -> fold inner.lo = fold outer.lo && fold inner.hi = fold outer.hi

let rec value_sels = function VBit s -> [ s ] | VXor vs | VAnd vs -> List.concat_map value_sels vs
let rec flat_xor = function VXor vs -> List.concat_map flat_xor vs | v -> [ v ]

(* The rewrite. *)

(* [export]: frames on these blocks are not emitted; their corrected condition
   bits are computed at the end and returned with the exported targets. *)
let rewrite_exporting ~(hoisted : prog -> bool) ~(fresh_bits : int) ?(binder = "rv_spacelike")
    ?(barrier : prog -> bool = fun _ -> false) ?(defer_frames = false)
    ?(export : lfactor -> bool = fun _ -> false) ?(export_dst : (int -> band) option) (p : prog) :
    prog * (csel list * ltarget) list * int =
  let units = units_of ~hoisted p in
  let quantum = List.filter (fun u -> match u.kind with Quantum _ -> true | _ -> false) units in
  let classical = List.filter (fun u -> match u.kind with Quantum _ -> false | _ -> true) units in
  List.iter
    (fun u ->
      List.iter
        (fun c ->
          if c.kind = Consumer && c.index < u.index && meets c.keys u.keys then
            unsupported "a quantum unit follows a consumer it depends on")
        classical)
    quantum;
  (* 1. Quantum units (I1). *)
  let is_barrier v = List.exists barrier v.stmts in
  let placed =
    List.fold_left
      (fun acc u ->
        if not u.hoist then acc @ [ u ]
        else begin
          let rec last i best = function
            | [] -> best
            | v :: rest -> last (i + 1) (if is_barrier v || meets v.keys u.keys then i + 1 else best) rest
          in
          let at = last 0 0 acc in
          List.filteri (fun i _ -> i < at) acc @ [ u ] @ List.filteri (fun i _ -> i >= at) acc
        end)
      [] quantum
  in
  (* 2. Frames and consumers (I2). *)
  let corrections : (band * value) list ref = ref [] in
  let true_value (sel : csel) : value =
    match sel with
    | SelSeam -> unsupported "a seam selector cannot be corrected"
    | SelSrc _ -> unsupported "a source-register selector cannot be corrected"
    | SelNot _ -> unsupported "a negated selector outside a readout pair (frames are expanded first)"
    | SelBits (_, b, _) -> (
        match List.filter_map (fun (w, e) -> if band_within b w then Some e else None) !corrections with
        | [] -> VBit sel
        | es -> VXor (VBit sel :: es))
  in
  let next = ref fresh_bits and emitted = ref [] in
  let fresh () =
    let b = { lo = Lit !next; hi = Lit (!next + 1) } in
    incr next;
    b
  in
  let depth_of = function SelBits (_, _, d) -> d | SelSeam | SelSrc _ | SelNot _ -> 0 in
  let xor2 (a : csel) (b : csel) : csel =
    match (a, b) with
    | SelBits (r1, x, d), SelBits (r2, y, _) when r1 = r2 ->
        let v = Var binder in
        let pick a b = fold (Sub (Add (a, Mul (v, b)), Mul (v, a))) in
        let dst = fresh () in
        emitted :=
          !emitted
          @ [
              Stmt
                (ParityRec
                   ( binder,
                     Lit 2,
                     Lit 1,
                     [ SelBits (r1, { lo = pick x.lo y.lo; hi = pick x.hi y.hi }, d) ],
                     dst ));
            ];
        SelBits (CRec, dst, d)
    | _ -> unsupported "corrected selectors must be record bands of one register"
  in
  let rec emit (v : value) : csel =
    match v with
    | VBit s -> s
    | VXor _ -> (
        match List.map emit (flat_xor v) with
        | [] -> unsupported "an empty XOR has no record"
        | first :: rest -> List.fold_left xor2 first rest)
    | VAnd [ x ] -> emit x
    | VAnd [] -> unsupported "an unconditional frame deferred past an anticommuting measurement"
    | VAnd xs ->
        let sels = List.map emit xs in
        let dst = fresh () in
        let d = List.fold_left (fun d s -> max d (depth_of s)) 0 sels in
        emitted := !emitted @ [ Stmt (ParityRec (binder, Lit 1, Lit 1, sels, dst)) ];
        SelBits (CRec, dst, d)
  in
  let with_parities make =
    emitted := [];
    let s = make () in
    let parities = !emitted in
    emitted := [];
    parities @ [ s ]
  in
  let seq =
    ref
      (List.map
         (fun u ->
           let meas = match u.kind with Quantum m -> m | _ -> None in
           (u.keys, u.index, meas, u.resets, u.stmts))
         placed)
  in
  let position deps =
    let rec last i best = function
      | [] -> best
      | (k, _, _, _, _) :: r -> last (i + 1) (if meets deps k then i + 1 else best) r
    in
    last 0 0 !seq
  in
  let insert at entry =
    seq := List.filteri (fun i _ -> i < at) !seq @ [ entry ] @ List.filteri (fun i _ -> i >= at) !seq
  in
  let value_keys v = List.concat_map sel_keys (value_sels v) in
  let exported = ref [] in
  List.iter
    (fun u ->
      match u.kind with
      | Quantum _ -> ()
      | Consumer ->
          List.iter
            (fun s ->
              let deps, stmts =
                match s with
                | Seq ((Guard (_, a) as g1), (Guard (_, b) as g2)) when complementary_pair (g1, g2) <> None ->
                    let sel, f = Option.get (complementary_pair (g1, g2)) in
                    let v = true_value sel in
                    ( block_key f :: value_keys v,
                      with_parities (fun () ->
                          let e = emit v in
                          Seq (Guard ([ e ], a), Guard ([ negate e ], b))) )
                | Stmt (ParityRec (_, _, _, sels, _)) ->
                    if List.exists (fun sel -> true_value sel <> VBit sel) sels then
                      unsupported "a binder-indexed record parity reads a corrected outcome";
                    (prog_keys s, [ s ])
                | Stmt (Decode (_, Some (CRec, b))) -> (rec_keys b, [ s ])
                | s -> (prog_keys s, [ s ])
              in
              insert (position deps) (deps @ List.concat_map prog_keys stmts, u.index, None, [], stmts))
            u.stmts
      | FrameU (sels, tg) ->
          (* An unconditional frame's factors on different blocks commute, so each is
           placed after the earlier units on its own block (placing them together
           could put one past a hoisted later measurement of another block). *)
          let place tg =
            let conds = List.map true_value sels in
            let block_deps = List.map block_key tg in
            let at = ref (position (List.concat_map value_keys conds)) in
            (* With [defer_frames], after every unit touching its blocks: a frame then
             never holds back a quantum operation (the control system's frame is
             virtual); its effect reaches later measurements as corrections.  An
             unconditional frame waits for no bit, so it is never deferred (its
             correction would be a constant). *)
            (* Frames commute with frames (up to a global phase), so an unconditional
             frame never waits for another frame (a deferred one may sit after a
             later measurement it would then have to pass). *)
            let frame_only =
              List.for_all (function Stmt (Frame _ | CondFrame _ | ParityRec _) -> true | _ -> false)
            in
            List.iteri
              (fun i (k, idx, _, _, stmts) ->
                if
                  ((defer_frames && conds <> []) || idx < u.index)
                  && meets block_deps k
                  && not (conds = [] && frame_only stmts)
                then at := max !at (i + 1))
              !seq;
            (* Originally later units it now follows. *)
            let tg = ref tg in
            let flip = match conds with [ x ] -> x | xs -> VAnd xs in
            List.iteri
              (fun i (_, idx, meas, resets, stmts) ->
                if i < !at && idx > u.index then begin
                  List.iter
                    (function
                      | Stmt (Transversal { tgate; tblocks }) -> tg := conjugate_frame tgate tblocks !tg
                      | _ -> ())
                    stmts;
                  (match meas with
                  | Some (m, out, destructive) when anticommute !tg m ->
                      corrections := (out, flip) :: !corrections;
                      if destructive then tg := List.filter (fun g -> not (List.exists (same_block g) m)) !tg
                  | Some (m, _, true) -> tg := List.filter (fun g -> not (List.exists (same_block g) m)) !tg
                  | _ -> ());
                  List.iter (fun r -> tg := List.filter (fun g -> not (same_block r g)) !tg) resets
                end)
              !seq;
            (* Exporting moves a frame past the rest of the trip, which only a deferred
             (conditional) frame already is; an unconditional one stays in place. *)
            let out, kept = if conds = [] then ([], !tg) else List.partition export !tg in
            if out <> [] then begin
              exported := !exported @ [ (conds, out) ]
            end;
            if kept <> [] then begin
              let stmts =
                match conds with
                | [] -> [ Stmt (Frame kept) ]
                | c -> with_parities (fun () -> Stmt (CondFrame (List.map emit c, kept)))
              in
              insert !at
                ( List.concat_map value_keys conds @ List.map block_key kept @ List.concat_map prog_keys stmts,
                  u.index,
                  None,
                  [],
                  stmts )
            end
          in
          if sels <> [] then place tg
          else begin
            let groups =
              List.fold_left
                (fun acc f ->
                  let k = block_key f in
                  match List.assoc_opt k acc with
                  | Some fs -> (k, fs @ [ f ]) :: List.remove_assoc k acc
                  | None -> acc @ [ (k, [ f ]) ])
                [] tg
            in
            List.iter (fun (_, fs) -> place fs) groups
          end)
    classical;
  (* Exported conditions right after their writers (the next trip waits only for
     them), each bit copied at once to [export_dst i] when given. *)
  let copied = ref 0 in
  let exports =
    List.map
      (fun (conds, out) ->
        emitted := [];
        let sels = List.map emit conds in
        let parities = !emitted in
        emitted := [];
        let copies =
          match export_dst with
          | None -> []
          | Some dst ->
              List.map
                (fun s ->
                  let b = dst !copied in
                  incr copied;
                  Stmt (ParityRec (binder ^ "_copy", Lit 1, Lit 1, [ s ], b)))
                sels
        in
        let stmts = parities @ copies in
        let deps = List.concat_map value_keys conds in
        if stmts <> [] then
          insert (position deps) (deps @ List.concat_map prog_keys stmts, max_int, None, [], stmts);
        (sels, out))
      !exported
  in
  (* Record bits used, the export copies excluded. *)
  let used =
    List.fold_left
      (fun m (_, _, _, _, stmts) ->
        List.fold_left
          (fun m s ->
            let rec hi = function
              | Stmt (MergeOp (_, Some mb)) -> ( match lit mb.mout.hi with Some h -> h | None -> 0)
              | Stmt (MeasLogical (_, b) | ParityRec (_, _, _, _, b) | Decode (_, Some (CRec, b))) -> (
                  match lit b.hi with Some h -> h | None -> 0)
              | Seq (a, c) -> max (hi a) (hi c)
              | Guard (_, c) -> hi c
              | _ -> 0
            in
            match s with Stmt (ParityRec (v, _, _, _, _)) when v = binder ^ "_copy" -> m | s -> max m (hi s))
          m stmts)
      0 !seq
  in
  (seq_of (List.concat_map (fun (_, _, _, _, s) -> s) !seq), exports, max used !next)

let rewrite ~hoisted ~fresh_bits ?binder ?barrier ?defer_frames p =
  let q, _, _ = rewrite_exporting ~hoisted ~fresh_bits ?binder ?barrier ?defer_frames p in
  q
