(* `merge-batches` (.qec -> .qec, optional): a run of complete surgeries, one right after the other, becomes one
   `mergebatch` (docs/design/SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md, addition B): the products in one set of
   rounds, each with its helper, check slice and outcome slice, the parents extracted once.

   A run is taken only when every product commutes with every other, factor by factor: two factors of different
   products have the same kind, or name different literal logicals, or are proved to be different blocks.  Measuring
   the batch is measuring the products one after another (the design's §3.3), so nothing else changes: each product's
   outcome stays at the band it had, since a run's outcomes must be contiguous, and a run's new helpers, checks and
   workspace lie inside the ones it replaces.  A product with a selector or a family, or a run with another
   statement between its surgeries, is left as it is.  So is a run whose products share no block: the scheduler already
   overlaps those, and a shared loop of rounds is slightly slower (+2.8% on the 8-bit adder of test/fixtures).

   A later statement reads only outcome bands: helpers, checks, syndrome and workspace bands of a surgery are its own.
   Not proved in Lean.  Sharing a block between two products in one round means two contacts with its logical row in
   that round: the staged lowering orders them, and no geometry is modelled. *)
open Qec_ast
open Gexpr

let enabled () = !(Optional_passes.merge_batches.cell)

type surgery = { target : ltarget; merged : merged_blk; rounds : idx; site : extract_site }

let rec flatten = function Seq (a, b) -> flatten a @ flatten b | Skip -> [] | p -> [ p ]
let rebuild = function [] -> Skip | x :: r -> List.fold_left (fun a b -> Seq (a, b)) x r

(* one complete surgery at the head of a statement list, in the canonical order *)
let take_surgery : prog list -> (surgery * prog list) option = function
  | Stmt (Alloc (APhys, h))
    :: Stmt (PrepPlus h')
    :: Stmt (Alloc (APhys, c))
    :: Stmt (MergeOp (target, Some m))
    :: Stmt (Extract (r, Some site))
    :: Stmt (Decode (r1, Some (CSyn, syn)))
    :: Stmt (Decode (r2, Some (CRec, out)))
    :: Stmt (Split (Some sp))
    :: rest
    when h = h' && h = m.manc && c = m.mcheck_anc && syn = site.edst && out = m.mout
         && fold r = fold r1
         && fold r = fold r2
         && sp.sblk = m.mname && sp.yields = target && site.eblk.fam = m.mname
         && (site.eparents = None || site.eparents = Some target)
         && m.mfan = None
         && List.for_all (fun (f : lfactor) -> f.lsel = None) target ->
      Some ({ target; merged = m; rounds = r; site }, rest)
  | _ -> None

(* [differ]: `Reset_read_check.in_context`, under the gadget's carried preconditions and its enclosing loops *)
let apart ~differ (a : lfactor) (b : lfactor) =
  a.lfam <> b.lfam
  || (fold a.patch <> fold b.patch && differ a.patch b.patch)
  || match (fold a.logical, fold b.logical) with Lit p, Lit q -> p <> q | _ -> false

let commute ~differ (x : ltarget) (y : ltarget) =
  List.for_all (fun a -> List.for_all (fun b -> a.lkind = b.lkind || apart ~differ a b) y) x

(* `boundary-contacts` (feature closure, C-share): the products commute overall, though two of their
   factors on one block differ in kind.  Every pair of factors is either apart, of one kind, or the same logical of the
   same block (literally equal family, patch and logical: two Paulis of different kinds there anticommute), and the
   anticommuting pairs are even.  A pair whose relation is not decided refuses.  Their contacts with that block are its
   two boundaries' qubits; the staged scheduler orders operations by the qubits they touch, so the two products run
   together and wait only where the boundaries meet.  The layout that keeps the supports apart (double-access hallways,
   GidneyEkera2021 F20/F23) is not modelled. *)
let commute_overall ~differ (x : ltarget) (y : ltarget) =
  let same (a : lfactor) (b : lfactor) =
    a.lfam = b.lfam && fold a.patch = fold b.patch && fold a.logical = fold b.logical
  in
  let odd = ref false and ok = ref true in
  List.iter
    (fun a ->
      List.iter
        (fun b ->
          if a.lkind = b.lkind || apart ~differ a b then ()
          else if same a b then odd := not !odd
          else ok := false)
        y)
    x;
  !ok && not !odd

(* the batch of a run: bands from the first surgery's helper and syndrome on *)
let batch_of ~(protocol : ltarget -> Local_plan.measurement_protocol) (run : surgery list) : prog =
  let first = List.hd run in
  let t = List.length run in
  let products = List.map (fun s -> s.target) run in
  let all = List.concat products in
  let p = protocol all in
  let per = fold (Mul (Lit 2, first.rounds)) in
  let at lo w = { lo = fold lo; hi = fold (Add (lo, w)) } in
  let helpers = at first.merged.manc.lo (Lit t) in
  let checks = at helpers.hi (fold (Mul (Lit t, per))) in
  let work = at checks.hi p.Local_plan.parent_width in
  let syndrome = at first.site.edst.lo p.Local_plan.parent_width in
  let out = { lo = first.merged.mout.lo; hi = (List.nth run (t - 1)).merged.mout.hi } in
  let name = first.merged.mname in
  let m =
    { first.merged with mty = Printf.sprintf "batch%d" t; manc = helpers; mcheck_anc = checks; mout = out }
  in
  let site =
    {
      eblk = { fam = name; blk = Lit 0; log = Lit 0 };
      edst = syndrome;
      eblocks = List.length all;
      eanc = Some work;
      eparents = Some all;
      ephase = p.Local_plan.phase;
      erange = None;
    }
  in
  rebuild
    [
      Stmt (Alloc (APhys, helpers));
      Stmt (PrepPlus helpers);
      Stmt (Alloc (APhys, checks));
      Stmt (MergeBatch (products, Some m));
      Stmt (Extract (first.rounds, Some site));
      Stmt (Decode (first.rounds, Some (CSyn, syndrome)));
      Stmt (Decode (first.rounds, Some (CRec, out)));
      Stmt (Split (Some { sblk = name; yields = all }));
    ]

let joins ~differ (run : surgery list) (s : surgery) =
  let last = List.hd run in
  fold s.rounds = fold last.rounds
  && fold (Sub (s.merged.mout.lo, last.merged.mout.hi)) = Lit 0
  && fold (Sub (last.merged.mout.hi, s.merged.mout.lo)) = Lit 0
  && s.site.ephase = last.site.ephase
  && List.for_all
       (fun r ->
         commute ~differ r.target s.target
         || (!(Optional_passes.boundary_contacts.cell) && commute_overall ~differ r.target s.target))
       run

(* two products of a run name one block *)
let shares (run : surgery list) =
  let blocks s = List.map (fun (f : lfactor) -> (f.lfam, fold f.patch)) s.target in
  let rec go = function
    | [] -> false
    | s :: rest ->
        List.exists (fun r -> List.exists (fun b -> List.mem b (blocks r)) (blocks s)) rest || go rest
  in
  go run

let rec rewrite ~protocol ~requires ~(count : int ref) ~loops (p : prog) : prog =
  let differ a b = Reset_read_check.in_context ~requires ~fixed:[] ~loops (fun d -> d a b) in
  let rec go acc = function
    | [] -> List.rev acc
    | items -> (
        match take_surgery items with
        | Some (s, rest) ->
            let rec extend run rest =
              match take_surgery rest with
              | Some (n, more) when joins ~differ run n -> extend (n :: run) more
              | _ -> (List.rev run, rest)
            in
            let run, rest = extend [ s ] rest in
            if List.length run < 2 || not (shares run) then
              go (List.rev_append (List.filteri (fun k _ -> k < 8) items) acc) rest
            else (
              incr count;
              go (batch_of ~protocol run :: acc) rest)
        | None -> (
            match items with
            | ForRange (v, lo, hi, b) :: rest ->
                go
                  (ForRange (v, lo, hi, rewrite ~protocol ~requires ~count ~loops:((v, lo, hi) :: loops) b)
                  :: acc)
                  rest
            | Guard (g, b) :: rest -> go (Guard (g, rewrite ~protocol ~requires ~count ~loops b) :: acc) rest
            | x :: rest -> go (x :: acc) rest
            | [] -> List.rev acc))
  in
  rebuild (go [] (flatten p))

(* the batch templates the file now uses, and only the product templates it still uses *)
let declarations ~base (f : qec_file) : (string * string * int) list =
  let batches = Hashtbl.create 4 and merges = Hashtbl.create 8 in
  let rec scan = function
    | Skip | Call _ -> ()
    | Stmt (MergeBatch (ts, Some _)) -> Hashtbl.replace batches (List.length ts) ()
    | Stmt (MergeOp (_, Some m)) -> Hashtbl.replace merges m.mty ()
    | Stmt _ -> ()
    | Seq (a, b) ->
        scan a;
        scan b
    | ForRange (_, _, _, b) | Guard (_, b) -> scan b
  in
  scan f.body;
  List.iter (fun g -> scan g.gbody) f.gadgets;
  let kept = List.filter (fun (n, _, _) -> Hashtbl.mem merges n) f.merged_decls in
  List.sort compare
    (kept @ Hashtbl.fold (fun t () acc -> (Printf.sprintf "batch%d" t, base, t) :: acc) batches [])

let apply ~(code : Code.block) ?layout (f : qec_file) : qec_file * int =
  let protocol, base =
    match layout with
    | None -> ((fun t -> Local_plan.measurement_protocol ~code ~commuting:true t), code.Code.name)
    | Some fs ->
        ( (fun t ->
            Local_plan.measurement_protocol_for_families
              ~code_of:(Code_layout.code_for fs ~ancilla:code)
              ~commuting:true t),
          Qec_families.operand_base )
  in
  let count = ref 0 in
  let body = rewrite ~protocol ~requires:[] ~count ~loops:[] f.body in
  let gadgets =
    List.map
      (fun g -> { g with gbody = rewrite ~protocol ~requires:g.grequires ~count ~loops:[] g.gbody })
      f.gadgets
  in
  if !count = 0 then (f, 0)
  else
    let f' = { f with body; gadgets } in
    ({ f' with merged_decls = declarations ~base f' }, !count)
