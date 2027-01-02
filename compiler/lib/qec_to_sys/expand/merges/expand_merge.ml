(* P2 expand, merges: the statements of one merge (of a product or of a family) and of a batch. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands

(* the most rounds any code of the product needs (Qec_families.rounds, as R1 sizes the merge's bands) *)
let rounds_of_product (e : env) target =
  if e.families = None then rounds_of e else Qec_families.rounds (code_of_family e) target

let context (e : env) (target : Qec_ast.ltarget) (m : Qec_ast.merged_blk) : Merge_round.t =
  let bands = Merge_bands.read e m ~rounds:(rounds_of_product e target) in
  let members = Merge_round.members_of e target in
  { e; merge = m; bands; members; fan_calls = ref None; literal_fans = ref None }

let canonical_merge (e : env) (target : Qec_ast.ltarget) (m : Qec_ast.merged_blk) : prog =
  let c = context e target m in
  let ladders = Merge_round.ladders c in
  Merge_bands.open_seam e target m ~helper:c.bands.helper ~rounds:c.bands.rounds;
  let check = First_check.choose c in
  let fixed = Spread_cats.fixed_of c in
  let loop, tail = First_check.rounds c fixed ladders check in
  (* the certificate expands a cat of its own *)
  let emitted_cat = !Expand_checks.seam_cat in
  merge_certs := Merge_certificate.make c fixed check ~loop ~tail :: !merge_certs;
  Expand_checks.seam_cat := emitted_cat;
  (* the cat tail (its decode and parities) waits for the next statement that is not the merge's extraction: they
     touch only the invented band and the outcome records *)
  if tail <> Skip then e.pending <- e.pending @ [ tail ];
  loop

let expand_merge (e : env) (target : Qec_ast.ltarget) (m : Qec_ast.merged_blk) : prog =
  if target = [] then refuse "canonical surgery requires a nonempty Pauli product";
  match Extractor_opening.expand e target m with Some p -> p | None -> canonical_merge e target m

(* A `mergebatch` (`Merge_batches`): each product is a merge on its own slice of the descriptor (helper i, checks
   and outcomes [i*w, (i+1)*w), w = 2r), each with its own certificate.  Returns the products' loops, for
   `Sysc_seam_rounds.fuse_batch`.  The seam is the union of the products, and the split reads every helper. *)
let expand_batch (e : env) (products : Qec_ast.ltarget list) (m : Qec_ast.merged_blk) : prog list =
  let t = List.length products in
  if t = 0 then refuse "a joint measurement batch needs at least one product";
  let all = List.concat products in
  let w = 2 * rounds_of_product e all in
  require_width "joint surgery helpers" m.manc (Lit t);
  require_width "joint surgery check workspace" m.mcheck_anc (Lit (t * w));
  require_width "joint surgery outcomes" m.mout (Lit (t * w));
  let gh, oh = anc_group e m.manc and gc, oc = anc_group e m.mcheck_anc in
  let slice (b : Qec_ast.band) n i =
    { Qec_ast.lo = fold (Add (b.Qec_ast.lo, Lit (i * n))); hi = fold (Add (b.Qec_ast.lo, Lit ((i + 1) * n))) }
  in
  let helpers = ref [] in
  let loops =
    List.mapi
      (fun i tgt ->
        let h = slice m.manc 1 i and c = slice m.mcheck_anc w i in
        if i > 0 then e.anc <- (key "ancilla" h.Qec_ast.lo, (gh, fold (Add (oh, Lit i)), Lit 1)) :: e.anc;
        e.anc <- (key "ancilla" c.Qec_ast.lo, (gc, fold (Add (oc, Lit (i * w))), Lit w)) :: e.anc;
        let loop =
          expand_merge e tgt { m with Qec_ast.manc = h; mcheck_anc = c; mout = slice m.mout w i; mfan = None }
        in
        (match e.seam with Some s -> helpers := s.helper :: !helpers | None -> ());
        loop)
      products
  in
  (match (List.rev !helpers, e.seam) with
  | first :: more, Some s ->
      e.seam <-
        Some { s with helper = first; target = all; mname = Some m.mname; fan = None; more_helpers = more }
  | _ -> ());
  loops
