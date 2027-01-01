(* Linear forms, addresses: which two spans can never meet. *)

open Gexpr
open Linear_terms
open Linear_facts
open Linear_bounds

(* Is `sb + cb` at least `sa + ca` at every valuation satisfying the facts? *)
let geq_by ?(extra = []) (sa : string) (ca : int) (sb : string) (cb : int) : bool =
  try provable_ge ~extra (merge (sig_terms sb) (List.map (fun (v, k) -> (v, -k)) (sig_terms sa)), cb - ca)
  with _ -> false

(* Are [sa + alo, sa + ahi) and [sb + blo, sb + bhi) disjoint at every valuation satisfying the
   facts?  One lies above the other's end, or, for a known-nonzero form, it does in each of
   the two strict cases. *)
let separated_memo : (int * string * int * int * string * int * int, bool) Hashtbl.t = Hashtbl.create 4096

(* `geq_by` asks about the form sb - sa + (cb - ca) alone: two span pairs of the same two
   signatures whose ends differ by the same constant ask the same question (a fan of spans at
   one stride asks it once per distance, not once per pair).  Kept per fact context, as
   `separated_memo` is. *)
let geq_memo : (int * form list * string * string * int, bool) Hashtbl.t = Hashtbl.create 4096

let geq_by_memo ~(extra : form list) (sa : string) (ca : int) (sb : string) (cb : int) : bool =
  let key = (!facts_gen, extra, sa, sb, cb - ca) in
  match Hashtbl.find_opt geq_memo key with
  | Some x -> x
  | None ->
      let x = geq_by ~extra sa ca sb cb in
      if Hashtbl.length geq_memo > prover_memo_cap then Hashtbl.reset geq_memo;
      Hashtbl.replace geq_memo key x;
      x

(* `frame-order` (staged option; the check is C4c, Sysc_check.record_frames and frame_cursors).
   A unit's records are in two frames: the `.qec` frame (a record the `.qec` names, at the frame's
   formal plus the `.qec`'s own offset) and the invented frame (a record the compiler added, at the
   invented frame's formal plus a cursor).  P5 puts the program's invented frames at the extents of
   its `.qec` records and hands every callee a cursor of its caller's invented frame; C4c proves
   every `.qec` band of every unit, and every `.qec` frame a call hands on, inside the unit's own
   extent.  Then no `.qec` record and no invented record share a cell, whatever their offsets.  The
   linear forms cannot show that where an extent is a product of a formal and a loop index
   (Gidney2025's power product: `(125 + 525*(2^(k - 1) - 1))*(i - 1)`), and without it every
   invented record written in a loop waited for the `.qec` records of the trips before.
   [frame_atoms]: per register, the `.qec` frame's atom and the invented frame's; empty until the
   check has passed for every unit. *)
let frame_atoms : (string * string) list ref = ref []

(* the same of two linear forms' terms (the trip check of C6 holds an access so) *)
let frame_apart_terms (ta : (string * int) list) (tb : (string * int) list) : bool =
  !frame_atoms <> []
  &&
  let has t v = List.mem_assoc v t in
  let below a b (q, inv) = has a q && (not (has a inv)) && has b inv && not (has b q) in
  List.exists (fun fr -> below ta tb fr || below tb ta fr) !frame_atoms

let frame_apart_memo : (string * string, bool) Hashtbl.t = Hashtbl.create 256

let frame_apart (sa : string) (sb : string) : bool =
  !frame_atoms <> [] && sa <> sb
  &&
  match Hashtbl.find_opt frame_apart_memo (sa, sb) with
  | Some r -> r
  | None ->
      let r = frame_apart_terms (try sig_terms sa with _ -> []) (try sig_terms sb with _ -> []) in
      if Hashtbl.length frame_apart_memo > 1_000_000 then Hashtbl.reset frame_apart_memo;
      Hashtbl.replace frame_apart_memo (sa, sb) r;
      r

(* [a] at or above the end of a band at [b], by the rule: [a] in a register's invented frame and [b] in
   its `.qec` frame (C4c: an invented record is at or above the unit's whole `.qec` extent, which holds
   every `.qec` band, also one a compiler-added unit writes through its formals) *)
let frame_above (a : idx) (b : idx) : bool =
  !frame_atoms <> []
  &&
  let ta, _ = terms (fold a) and tb, _ = terms (fold b) in
  let has t v = List.mem_assoc v t in
  List.exists (fun (q, inv) -> has ta inv && (not (has ta q)) && has tb q && not (has tb inv)) !frame_atoms

let separated (sa : string) (alo : int) (ahi : int) (sb : string) (blo : int) (bhi : int) : bool =
  frame_apart sa sb
  ||
  let apart extra = geq_by_memo ~extra sa ahi sb blo || geq_by_memo ~extra sb bhi sa alo in
  if not (has_facts ()) then apart []
  else
    let key = (!facts_gen, sa, alo, ahi, sb, blo, bhi) in
    match Hashtbl.find_opt separated_memo key with
    | Some x -> x
    | None ->
        let x =
          apart []
          || List.exists (fun e -> apart [ fadd e ([], -1) ] && apart [ fadd (fneg e) ([], -1) ]) !facts_ne
        in
        if Hashtbl.length separated_memo > prover_memo_cap then Hashtbl.reset separated_memo;
        Hashtbl.replace separated_memo key x;
        x

(* `rising sa sb`: does `provable_ge (sb - sa + c)` only stay true as the constant c grows, so that
   one answer at c settles every larger c?  It does when the form's atoms all have positive
   coefficients, it reads no quotient (no lemmas, no simplex) and the product rules are off:
   then `provable_ge` is `nonneg f || two_facts fs f`, and
   * a fact g can help f (`two_facts`) only through the constant (f has no negative atom): if
     f - l*g is nonnegative, f + d - l*g is too, and once the constant c + d is nonnegative f + d
     itself is;
   * on a second step from f' = f - l*g: a fact that helps f' through an atom helps f' + d with
     the same scales (they depend on the atoms only); one that helps only through the constant
     leaves f' with no negative atom, so f' + d is nonnegative once its constant is, and f' + d
     is among the first step's forms.
   So `geq_by sa ca sb cb` at one (ca, cb) is also true at every pair with a larger cb - ca. *)
let rising (sa : string) (sb : string) : bool =
  let d = merge (sig_terms sb) (List.map (fun (v, k) -> (v, -k)) (sig_terms sa)) in
  d <> [] && List.for_all (fun (_, k) -> k > 0) d && (not !fact_atoms) && not (reads_quotient (d, 0))

(* Two blocks of one gate, declared apart by the lowering that knows it (`declare_apart`, the option
   `transversal-layers`): their `n` qubits from the two bases share no address, when the prover cannot
   show that for symbolic bases.  The signatures are taken at the first question, under the scheduler's
   `split`; a span counts only inside its block.  A scheduling hint: the VM decides overlaps itself. *)
let apart_pending : (idx * idx * int) list ref = ref []
let apart_blocks : (string * string, int * int * int) Hashtbl.t = Hashtbl.create 16
let declare_apart (a : idx) (b : idx) (n : int) = apart_pending := (a, b, n) :: !apart_pending

let reset_apart () =
  apart_pending := [];
  Hashtbl.reset apart_blocks

(* `magic-in-apart`: a delivered state's blocks (`rv_magicin<i>`, in the caller's group, Expand_stmt.magic_in_args)
   against the unit's own ancillas.  The caller's group stays live across the call, so the callee's frame cannot hold
   it.  Not proved here; the VM decides every overlap, so a wrong hint is a refused listing, not a wrong figure. *)
let magic_in_apart = ref false

let names_magic_in (s : string) =
  let w = "rv_magicin" in
  let k = String.length w and n = String.length s in
  let rec go i = i + k <= n && (String.sub s i k = w || go (i + 1)) in
  go 0

(* `contact-rounds`: in a contact round, the cat qubits the caller passes (`kbase`) against the block and the
   round's own check ancillas.  The cat is a group of the caller's, live across the call.  Not proved here; the
   VM decides every overlap. *)
let kbase_apart = ref false

let names_kbase (s : string) =
  let w = "kbase" in
  let k = String.length w and n = String.length s in
  let rec go i = i + k <= n && (String.sub s i k = w || go (i + 1)) in
  go 0

let has_apart () = !magic_in_apart || !kbase_apart || !apart_pending <> [] || Hashtbl.length apart_blocks > 0

let declared_apart (sa : string) (alo : int) (ahi : int) (sb : string) (blo : int) (bhi : int) : bool =
  if !magic_in_apart && sa <> sb && (names_magic_in sa || names_magic_in sb) then true
  else if !kbase_apart && sa <> sb && names_kbase sa <> names_kbase sb then true
  else begin
    List.iter
      (fun (ea, eb, n) ->
        let s1, c1 = split ea and s2, c2 = split eb in
        if s1 <> s2 then Hashtbl.replace apart_blocks (s1, s2) (c1, c2, n))
      !apart_pending;
    apart_pending := [];
    let within lo hi c n = lo >= c && hi <= c + n in
    (match Hashtbl.find_opt apart_blocks (sa, sb) with
    | Some (ca, cb, n) -> within alo ahi ca n && within blo bhi cb n
    | None -> false)
    ||
    match Hashtbl.find_opt apart_blocks (sb, sa) with
    | Some (cb, ca, n) -> within alo ahi ca n && within blo bhi cb n
    | None -> false
  end

(* May the two spans share an address?  Same-signature spans with literal lengths are
   compared by their constants; spans of different signatures are separated when one lies
   provably above the other's end. *)
let may_overlap (a : span) (b : span) : bool =
  (not (frame_apart a.sig_ b.sig_))
  &&
  match (a.len, b.len) with
  | Some la, Some lb when a.sig_ = b.sig_ -> a.lo < b.lo + lb && b.lo < a.lo + la && la > 0 && lb > 0
  | Some la, Some lb when la > 0 && lb > 0 ->
      not
        (declared_apart a.sig_ a.lo (a.lo + la) b.sig_ b.lo (b.lo + lb)
        || separated a.sig_ a.lo (a.lo + la) b.sig_ b.lo (b.lo + lb))
  | Some 0, _ | _, Some 0 -> false
  | _ -> true

let reset () =
  apart_pending := [];
  magic_in_apart := false;
  kbase_apart := false;
  Hashtbl.reset apart_blocks;
  frame_atoms := [];
  Hashtbl.reset frame_apart_memo;
  Hashtbl.reset separated_memo;
  Hashtbl.reset geq_memo
