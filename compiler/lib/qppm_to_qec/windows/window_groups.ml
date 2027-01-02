(* Surgery windows, the groups of a loop body, and which of them are independent. *)

open Gexpr
open Qec_ast
open Window_affine
open Window_operands
open Window_loops

(* Groups and independence *)

(* a group: its statements and, for a product group, the merge's target, block and extraction rounds *)
type group = { items : prog list; merge : (ltarget * merged_blk * idx) option }

let groups (body : prog list) : group list =
  let single p = { items = [ p ]; merge = None } in
  let rec go acc pending = function
    | [] -> List.rev (List.rev_map single (List.rev pending) @ acc)
    | (Stmt (Alloc (APhys, _) | PrepPlus _) as p) :: rest -> go acc (p :: pending) rest
    | (Stmt (MergeOp (t, Some m)) as p) :: rest ->
        let rec tail got = function
          | (Stmt (Extract (_, Some _) | Decode _) as q) :: r -> tail (q :: got) r
          | (Stmt (Split (Some _)) as q) :: r -> (List.rev (q :: got), r)
          | r -> (List.rev got, r)
        in
        let after, rest = tail [] rest in
        let rounds = List.find_map (function Stmt (Extract (r, Some _)) -> Some r | _ -> None) after in
        go
          ({ items = List.rev pending @ (p :: after); merge = Option.map (fun r -> (t, m, r)) rounds } :: acc)
          [] rest
    | p :: rest -> go ((single p :: List.rev_map single (List.rev pending)) @ acc) [] rest
  in
  go [] [] body

(* a statement that names no data wire: it acts on LogicalAncilla blocks and on bands alone *)
let rec off_data (p : prog) : bool =
  match p with
  | Stmt (Alloc _ | PrepPlus _ | Decode _ | Magic _ | PrepState (_, PFresh _)) -> true
  | Stmt
      (( MergeOp _ | Extract _ | Split _ | Frame _ | CondFrame _ | CondMerge _
       | PrepState (_, PLogical _)
       | MeasLogical _ ) as s) ->
      List.for_all (fun (f : lfactor) -> f.lfam = "LogicalAncilla") (stmt_factors s)
  | Stmt _ | Call _ -> false
  | Seq (a, b) -> off_data a && off_data b
  | Guard (_, b) | ForRange (_, _, _, b) -> off_data b
  | Skip -> true

(* the loop's trips are independent: every band pitched in v, every operand form disjoint across trips; the
   first reason they are not, otherwise *)
(* the bands of a loop's trips, per register: its pitch P and the offsets [l, h) of its bands, which must all fit
   in one cell of width P, so that the bands of two trips never meet; and the first reason they do not *)
type cells = { pitch : (reg, int * int * int) Hashtbl.t; mutable why : string option }

let cells () = { pitch = Hashtbl.create 4; why = None }
let cell_fail (c : cells) m = if c.why = None then c.why <- Some m

let cell_band (c : cells) v lo hi r (b : band) =
  match (affine ~range:(lo, hi) v b.lo, affine ~range:(lo, hi) v b.hi) with
  | Some (p, l), Some (p', h) when p = p' && p > 0 && l <= h -> (
      match Hashtbl.find_opt c.pitch r with
      | Some (q, _, _) when q <> p -> cell_fail c (Printf.sprintf "two pitches %d and %d in one register" q p)
      | Some (_, l0, h0) -> Hashtbl.replace c.pitch r (p, min l l0, max h h0)
      | None -> Hashtbl.replace c.pitch r (p, l, h))
  | _ -> cell_fail c (Printf.sprintf "band [%s,%s) is not pitched in %s" (Gexpr.pp b.lo) (Gexpr.pp b.hi) v)

let cells_fit (c : cells) =
  Hashtbl.iter
    (fun _ (p, l, h) ->
      if h - l > p then
        cell_fail c (Printf.sprintf "bands of one register span %d, more than the pitch %d" (h - l) p))
    c.pitch

let independence ~wire v lo hi (items : prog list) : string option =
  let c = cells () and forms = Hashtbl.create 8 and sources = Hashtbl.create 2 in
  let fail = cell_fail c and band = cell_band c v lo hi in
  let rec walk = function
    | Stmt s -> (
        match stmt_info ~wire s with
        | None -> fail "a statement this pass does not know"
        | Some (bands, ops) ->
            List.iter (fun (r, b) -> band r b) bands;
            List.iter
              (fun (fam, e) ->
                if String.length fam > 7 && String.sub fam 0 7 = "source:" then begin
                  (* a source cell: base + a v with a symbolic base the loop does not change (a record base formal);
                     one such store per register, with a literal a <> 0, writes a cell of its own each trip *)
                  let others = List.filter (fun x -> x <> v) (free_vars e) in
                  match
                    affine ~range:(lo, hi) v (folded (subst_idx (List.map (fun x -> (x, Lit 0)) others) e))
                  with
                  | Some (a, _) when a <> 0 -> (
                      match Hashtbl.find_opt sources fam with
                      | Some e' when e' <> folded e ->
                          fail (Printf.sprintf "two stores into the source register %s" fam)
                      | _ -> Hashtbl.replace sources fam (folded e))
                  | _ ->
                      fail
                        (Printf.sprintf "source cell %s[%s] is not a distinct cell per trip of %s" fam
                           (Gexpr.pp e) v)
                end
                else
                  match affine ~range:(lo, hi) v e with
                  | Some f -> Hashtbl.replace forms (fam, f) ()
                  | None -> fail (Printf.sprintf "operand %s[%s] is not affine in %s" fam (Gexpr.pp e) v))
              ops)
    | Seq (a, b) ->
        walk a;
        walk b
    | Guard (ss, b) ->
        if List.for_all sel_known ss then (
          List.iter (fun (r, x) -> band r x) (List.concat_map sel_reads ss);
          walk b)
        else fail "a guard on a seam"
    | ForRange _ -> fail "a nested loop"
    | Call _ -> fail "a call"
    | Skip -> ()
  in
  List.iter walk items;
  cells_fit c;
  match c.why with
  | Some _ as w -> w
  | None ->
      let fs = Hashtbl.fold (fun k () acc -> k :: acc) forms [] in
      List.find_map
        (fun (fam, f) ->
          List.find_map
            (fun (fam', f') ->
              if fam = fam' && conflict f f' lo hi then
                Some
                  (Printf.sprintf "two trips act on one %s operand (%d %s + %d and %d %s + %d)" fam (fst f) v
                     (snd f) (fst f') v (snd f'))
              else None)
            fs)
        fs

let independent ~wire v lo hi items = independence ~wire v lo hi items = None

(* `commuting-groups`: a loop whose trips share an operand *)

(* What a group does to a data wire, as far as two trips of the loop are concerned: a Pauli letter (of a measured
   product or of a frame; None for anything else) on the one wire `a v + b` of its trip, or on wires of an interval
   at any trip (the members of a family, a frame in a loop of its own). *)
type reach = One of (int * int) | Within of (int * int)
type touch = { tletter : Qppm_ast.pkind option; treach : reach }

(* two touches at two different trips may meet on a wire, and their letters are not one Pauli letter *)
let touches_clash lo hi (a : touch) (b : touch) =
  let span = function
    | One (p, q) ->
        let x = (p * lo) + q and y = (p * (hi - 1)) + q in
        (min x y, max x y)
    | Within (x, y) -> (x, y)
  in
  let meet =
    match (a.treach, b.treach) with
    | One f, One g -> conflict f g lo hi
    | r, r' ->
        let x, y = span r and x', y' = span r' in
        x <= y' && x' <= y
  in
  meet && not (match (a.tletter, b.tletter) with Some p, Some q -> p = q | _ -> false)

(* The data touches of each group of a loop body, or why the loop cannot be cut.  As for independent trips, every
   band is its trip's own (one pitch a register) and every LogicalAncilla block is its trip's; a family merge
   (members over a literal range) and a loop inside (literal bounds, or a presence `for g < e % 2`) are read here,
   their wires as an interval; nothing stores into a source register, whose cells a family's mask may read.
   With `source-stores` a store is taken when its cell is its trip's own, one affine form a register (as for
   independent trips), every read of that register in the loop is of that same cell, and no family reads source
   cells: a trip then writes and reads a cell no other trip names, so its store commutes with every other trip. *)
let group_touches ~wire v lo hi (gs : group list) : (touch list list, string) result =
  let c = cells () and ports = Hashtbl.create 8 in
  let fail = cell_fail c and band = cell_band c v lo hi in
  let cur = ref [] in
  let stores = Hashtbl.create 2 and source_reads = ref [] and family_sources = ref false in
  let rec sel_sources = function SelSrc (r, i) -> [ (r, i) ] | SelNot s -> sel_sources s | _ -> [] in
  let reads_of ss = source_reads := List.concat_map sel_sources ss @ !source_reads in
  let data ~pauli inner (f : lfactor) =
    match wire f with
    | None ->
        fail
          (Printf.sprintf "operand %s[%s][%s] is not a data wire" f.lfam (Gexpr.pp f.patch)
             (Gexpr.pp f.logical))
    | Some w -> (
        let letter = if pauli then Some f.lkind else None in
        match affine ~range:(lo, hi) v w with
        | Some (a, b) -> cur := { tletter = letter; treach = One (a, b) } :: !cur
        | None -> (
            match try Code_layout.interval ((v, (Lit lo, Lit hi)) :: inner) w with Refused _ -> None with
            | Some (x, y) -> cur := { tletter = letter; treach = Within (x, y) } :: !cur
            | None ->
                fail
                  (Printf.sprintf "operand %s[%s] has no interval over the trips of %s" f.lfam (Gexpr.pp w) v)
            ))
  in
  (* a factor under a known selector (`masked-fixups`) touches its wire by its letter, measured or not, and its
     selector's band is read *)
  let rec factor ~pauli inner (f : lfactor) =
    match f.lsel with
    | Some sel when sel_known sel ->
        List.iter (fun (r, b) -> band r b) (sel_reads sel);
        reads_of [ sel ];
        factor ~pauli inner { f with lsel = None }
    | Some _ -> fail "a factor selected by a record"
    | None ->
        if f.lfam = "LogicalAncilla" then begin
          band RLanc { lo = f.patch; hi = folded (Add (f.patch, Lit 1)) };
          match affine ~range:(lo, hi) v f.patch with
          | Some form -> Hashtbl.replace ports form ()
          | None ->
              fail (Printf.sprintf "operand LogicalAncilla[%s] is not affine in %s" (Gexpr.pp f.patch) v)
        end
        else data ~pauli inner f
  in
  let stmt inner (s : stmt) =
    match s with
    | StoreSrc (r, i, sel) when !(Optional_passes.source_stores.cell) && sel_known sel && inner = [] -> (
        List.iter (fun (rg, b) -> band rg b) (sel_reads sel);
        reads_of [ sel ];
        let others = List.filter (fun x -> x <> v) (free_vars i) in
        match affine ~range:(lo, hi) v (folded (subst_idx (List.map (fun x -> (x, Lit 0)) others) i)) with
        | Some (a, _) when a <> 0 -> (
            match Hashtbl.find_opt stores r with
            | Some i' when not (same i' i) -> fail "two stores into one source register"
            | _ -> Hashtbl.replace stores r (folded i))
        | _ -> fail "a store into a source cell that is not its trip's own")
    | StoreSrc _ -> fail "a store into a source register"
    | MergeOp (t, Some m) -> (
        List.iter (band RAnc) [ m.manc; m.mcheck_anc ];
        band RC m.mout;
        List.iter (factor ~pauli:true inner) t;
        match m.mfan with
        | None -> ()
        | Some fn when fn.frec <> None -> fail "a family selected by records"
        | Some fn -> (
            if fn.finput || fn.fsrc <> None then family_sources := true;
            match (number fn.flo, number fn.fhi) with
            | Some _, Some _ -> factor ~pauli:true ((fn.fbinder, (fn.flo, fn.fhi)) :: inner) fn.ffactor
            | _ -> fail "a family over a range that is not a literal"))
    | Extract (_, Some e) -> (
        (* the blocks of a family's range are extracted with it: the rounds of the product its merge measures *)
        (match e.eanc with
        | Some b -> band RAnc b
        | None -> ());
        band RSyn e.edst;
        match e.eparents with Some t -> List.iter (factor ~pauli:true inner) t | None -> ())
    | _ -> (
        match stmt_info ~wire s with
        | None -> fail "a statement this pass does not know"
        | Some (bands, _) ->
            List.iter (fun (r, b) -> band r b) bands;
            (match s with
            | CondFrame (ss, _) | CondMerge (ss, _, _) | ParityRec (_, _, _, ss, _) -> reads_of ss
            | _ -> ());
            let pauli = match s with Frame _ | CondFrame _ | CondMerge _ | Split _ -> true | _ -> false in
            List.iter (factor ~pauli inner) (stmt_factors s))
  in
  let rec walk inner (p : prog) =
    match p with
    | Skip -> ()
    | Stmt s -> stmt inner s
    | Seq (a, b) ->
        walk inner a;
        walk inner b
    | Guard (ss, b) ->
        if List.for_all sel_known ss then (
          List.iter (fun (r, x) -> band r x) (List.concat_map sel_reads ss);
          reads_of ss;
          walk inner b)
        else fail "a guard on a seam"
    | ForRange (w, l, h, b) -> (
        match (number l, number h, folded h) with
        | Some _, Some _, _ -> walk ((w, (l, h)) :: inner) b
        | Some 0, None, Mod (_, Lit 2) -> walk ((w, (Lit 0, Lit 1)) :: inner) b
        | _ -> fail "a loop inside whose bounds are not literals")
    | Call _ -> fail "a call"
  in
  let per =
    List.map
      (fun (g : group) ->
        cur := [];
        List.iter (walk []) g.items;
        !cur)
      gs
  in
  cells_fit c;
  let fs = Hashtbl.fold (fun k () acc -> k :: acc) ports [] in
  if List.exists (fun f -> List.exists (fun f' -> conflict f f' lo hi) fs) fs then
    fail "two trips act on one LogicalAncilla block";
  if Hashtbl.length stores > 0 then begin
    if !family_sources then fail "a family that reads source cells beside a store into a source register";
    List.iter
      (fun (r, i) ->
        match Hashtbl.find_opt stores r with
        | Some cell when not (same cell i) -> fail "a source cell that another trip stores is read"
        | _ -> ())
      !source_reads
  end;
  match c.why with Some m -> Error m | None -> Ok per

(* The loop `for v: g_0; ..; g_n` as the loops of its segments, one after another, a segment a run of groups.
   The only pairs of statements that change order are a statement of an earlier segment at a later trip and one of
   a later segment at an earlier trip, so a cut between two groups keeps the program when every group before it
   commutes with every group after it at any other trip: bands and fresh blocks are a trip's own ([group_touches]),
   and two touches of one wire with one Pauli letter commute.  None when no cut holds. *)
let commuting_segments ~wire v lo hi (gs : group list) : (group list, string) result =
  match group_touches ~wire v lo hi gs with
  | Error m -> Error m
  | Ok per -> (
      let ts = Array.of_list per and n = List.length gs in
      let clash i k = List.exists (fun a -> List.exists (touches_clash lo hi a) ts.(k)) ts.(i) in
      let cut =
        Array.init (n + 1) (fun c ->
            c > 0 && c < n
            && not
                 (List.exists
                    (fun i -> List.exists (fun k -> k >= c && clash i k) (List.init n Fun.id))
                    (List.init c Fun.id)))
      in
      let rec split i acc = function
        | [] -> if acc = [] then [] else [ List.rev acc ]
        | g :: rest ->
            if cut.(i) && acc <> [] then List.rev acc :: split (i + 1) [ g ] rest
            else split (i + 1) (g :: acc) rest
      in
      match split 0 [] gs with
      | [] | [ _ ] -> Error "no two groups commute at different trips"
      | segs ->
          Ok
            (List.map
               (function
                 | [ g ] -> g | l -> { items = List.concat_map (fun (g : group) -> g.items) l; merge = None })
               segs))

(* `data-first`: the order of the groups of one trip *)

(* What a group does in its own trip: the bands it writes and the ones it only reads, each `P v + [l, h)` as its
   pitch and offsets, and its acts.  An act is on the wires or blocks `a v + b .. + width` of a family, on one
   label of a block or on all of it (a data wire is its own label), with the Pauli letter of a measured product or
   of a frame update, or with none (a preparation, a delivery, an allocation, a logical readout). *)
type act = {
  afam : string;
  aform : int * int;
  awidth : int;
  alabel : int option;
  aletter : Qppm_ast.pkind option;
}

type effects = {
  mutable ewrites : (reg * int * int * int) list;
  mutable ereads : (reg * int * int * int) list;
  mutable eacts : act list;
}

(* None: a statement whose effects this pass does not read (a store into a source register, a record parity, a
   family merge, a loop, a call), or a band or operand that is not its trip's own.  A factor under a known
   selector (`masked-fixups`) acts by its letter whether or not it is measured, and reads its selector's band. *)
let group_effects ~wire v lo hi (g : group) : effects option =
  let e = { ewrites = []; ereads = []; eacts = [] } and ok = ref true in
  let band write r (b : band) =
    match (affine ~range:(lo, hi) v b.lo, affine ~range:(lo, hi) v b.hi) with
    | Some (p, l), Some (p', h) when p = p' && p > 0 && l <= h ->
        if write then e.ewrites <- (r, p, l, h) :: e.ewrites else e.ereads <- (r, p, l, h) :: e.ereads
    | _ -> ok := false
  in
  let blocks (b : band) =
    match (affine ~range:(lo, hi) v b.lo, affine ~range:(lo, hi) v b.hi) with
    | Some (p, l), Some (p', h) when p = p' && l < h ->
        e.eacts <-
          { afam = "LogicalAncilla"; aform = (p, l); awidth = h - l; alabel = None; aletter = None }
          :: e.eacts
    | _ -> ok := false
  in
  let rec factor ~pauli (f : lfactor) =
    let letter = if pauli then Some f.lkind else None in
    match f.lsel with
    | Some sel when sel_known sel ->
        List.iter (fun (r, b) -> band false r b) (sel_reads sel);
        factor ~pauli { f with lsel = None }
    | Some _ -> ok := false
    | None -> (
        if f.lfam = "LogicalAncilla" then
          match affine ~range:(lo, hi) v f.patch with
          | Some form ->
              e.eacts <-
                { afam = f.lfam; aform = form; awidth = 1; alabel = number f.logical; aletter = letter }
                :: e.eacts
          | None -> ok := false
        else
          match Option.bind (wire f) (affine ~range:(lo, hi) v) with
          | Some form ->
              e.eacts <-
                { afam = f.lfam; aform = form; awidth = 1; alabel = None; aletter = letter } :: e.eacts
          | None -> ok := false)
  in
  let reads ss =
    if List.for_all sel_known ss then List.iter (fun (r, b) -> band false r b) (List.concat_map sel_reads ss)
    else ok := false
  in
  let stmt (s : stmt) =
    match s with
    | Alloc (APhys, b) | PrepPlus b -> band true RAnc b
    | Alloc (ALogical, b) | Magic (_, _, Some b) | PrepState (_, PFresh b) -> blocks b
    | MergeOp (t, Some m) when m.mfan = None ->
        List.iter (band true RAnc) [ m.manc; m.mcheck_anc ];
        band true RC m.mout;
        List.iter (factor ~pauli:true) t
    | Extract (_, Some x) when x.erange = None -> (
        (match x.eanc with Some b -> band true RAnc b | None -> ());
        band true RSyn x.edst;
        match x.eparents with Some t -> List.iter (factor ~pauli:true) t | None -> ())
    | Decode (_, Some (CSyn, b)) -> band true RSyn b
    | Decode (_, Some (CRec, b)) -> band true RC b
    | Split (Some sp) -> List.iter (factor ~pauli:true) sp.yields
    | Frame t -> List.iter (factor ~pauli:true) t
    | CondFrame (ss, t) ->
        reads ss;
        List.iter (factor ~pauli:true) t
    | CondMerge (ss, a, b) ->
        reads ss;
        List.iter (factor ~pauli:true) (a @ b)
    | PrepState (_, PLogical f) -> factor ~pauli:false f
    | MeasLogical (f, b) ->
        band true RC b;
        factor ~pauli:false f
    | _ -> ok := false
  in
  let rec walk (p : prog) =
    match p with
    | Skip -> ()
    | Stmt s -> stmt s
    | Seq (a, b) ->
        walk a;
        walk b
    | Guard (ss, b) ->
        reads ss;
        walk b
    | ForRange _ | Call _ -> ok := false
  in
  List.iter walk g.items;
  if !ok then Some e else None

(* two groups of one trip keep their order: one writes a band the other writes or reads, or they act on one wire, or
   on one label of one block, other than with one Pauli letter each (two products or frame updates of one letter on a
   wire commute; so do acts on different wires, blocks and bands) *)
let ordered_in_trip lo hi (x : effects option) (y : effects option) : bool =
  match (x, y) with
  | None, _ | _, None -> true
  | Some x, Some y ->
      (* two bands of one pitch meet in a trip where their offsets do; of two pitches, they are taken to meet *)
      let meet (r, p, l, h) (r', p', l', h') = r = r' && (p <> p' || (l < h' && l' < h)) in
      let bands a b = List.exists (fun p -> List.exists (meet p) b) a in
      let acts (a : act) (b : act) =
        a.afam = b.afam
        && (match (a.alabel, b.alabel) with Some i, Some j -> i = j | _ -> true)
        && (let p, q = a.aform and p', q' = b.aform in
            (* in one trip: the same stride, so the two ranges at their offsets; otherwise at any trip *)
            if p = p' then q < q' + b.awidth && q' < q + a.awidth
            else
              List.exists
                (fun t ->
                  let s = (p * t) + q and s' = (p' * t) + q' in
                  s < s' + b.awidth && s' < s + a.awidth)
                (List.init (hi - lo) (fun i -> lo + i)))
        && not (match (a.aletter, b.aletter) with Some k, Some k' -> k = k' | _ -> false)
      in
      bands x.ewrites y.ewrites || bands x.ewrites y.ereads || bands x.ereads y.ewrites
      || List.exists (fun a -> List.exists (acts a) y.eacts) x.eacts

(* The groups of a trip by what they are: 1 a group that acts on a data wire and is not a frame update; 2 a group on
   fresh blocks and bands alone (their allocation, delivery and preparation, the measurements between them); 3
   frame updates. *)
let rec frames_only (p : prog) : bool =
  match p with
  | Stmt (Frame _ | CondFrame _) | Skip -> true
  | Seq (a, b) -> frames_only a && frames_only b
  | Guard (_, b) -> frames_only b
  | _ -> false

let rec fresh_only (p : prog) : bool =
  match p with
  | Stmt (Alloc (ALogical, _) | Magic _ | PrepState (_, PFresh _)) | Skip -> true
  | Seq (a, b) -> fresh_only a && fresh_only b
  | _ -> false

let group_class (g : group) : int =
  if List.for_all frames_only g.items then 3 else if List.for_all off_data g.items then 2 else 1

(* The groups of a trip with those on the data first, then those off the data, then the frame updates.  A group is
   put after the earlier groups it keeps its order with ([ordered_in_trip]), which are placed just before it when
   they are not placed yet, in the body's order.  Of the groups on the data, the next is the first that waits for
   nothing but the allocation, delivery or preparation of fresh blocks, so a fresh block is prepared right before
   the first group on the data that names it, and a group that waits for a readout does not hold back the groups
   after it; when every one waits, what the first waits for is placed.  Every pair that keeps its order has it in
   the result, so the result is the body with neighbours that commute exchanged: each trip does the same, and the
   trips follow one another as before (whether they are then run as loops of their groups is decided on the
   result, as without the option). *)
let data_first ~wire v lo hi (gs : group list) : group list =
  let a = Array.of_list gs in
  let n = Array.length a in
  let fx = Array.map (group_effects ~wire v lo hi) a and cls = Array.map group_class a in
  let fresh = Array.map (fun (g : group) -> List.for_all fresh_only g.items) a in
  let before =
    Array.init n (fun j -> List.filter (fun i -> ordered_in_trip lo hi fx.(i) fx.(j)) (List.init j Fun.id))
  in
  let placed = Array.make n false and order = ref [] in
  let rec place j =
    if not placed.(j) then begin
      List.iter place before.(j);
      placed.(j) <- true;
      order := j :: !order
    end
  in
  let rec ready j = List.for_all (fun i -> placed.(i) || (fresh.(i) && ready i)) before.(j) in
  let rec data () =
    match List.filter (fun j -> cls.(j) = 1 && not placed.(j)) (List.init n Fun.id) with
    | [] -> ()
    | first :: _ as left ->
        (match List.find_opt ready left with
        | Some j -> place j
        | None -> place (List.find (fun i -> not placed.(i)) before.(first)));
        data ()
  in
  data ();
  List.iter (fun c -> Array.iteri (fun j k -> if k = c then place j) cls) [ 2; 3 ];
  List.rev_map (fun i -> a.(i)) !order

(* FORMALRV_WINDOW_LOG=1: why a loop with a Z product on the data gets no window *)
let diag = Sys.getenv_opt "FORMALRV_WINDOW_LOG" <> None
