(* The .qec tree, declaration totals: the width of every register of a gadget, computed from its body. *)

open Gexpr
open Qec_ast
open Qec_shift

(* The `.qec` declaration totals, computed from the body.

    `bits`   the highest classical bit written, +1 (extracts and logical reads)
    `anc`    ancilla tiles allocated
    `qubits` distinct patches the body names

    A loop multiplies its body by its trip count, symbolically when the bounds
      are symbolic — `3*n` is the honest answer, and inventing a numeral for it
      would be the fabricated-figure defect these declarations exist to expose. *)
(* A call contributes its callee's totals.  Without this a program made of
    calls declares `anc: 0, q: 1` — a number that is arithmetically the walk's
    own answer and useless as a review aid, which is the whole point of these
    declarations.

    Bits are assigned, not maxed, and that is sound because the band cursor is
      monotone: bands are handed out in increasing order, so the last write in
      program order is the highest.  A symbolic `max` is not available and
      guessing one would be worse than relying on the discipline that is
      actually enforced (the SSA checker). *)
(* A conservative upper bound on two non-negative indices.

    With `t_bits` as `bits := fold b.hi` — an assignment — the declared total is
    whichever band happens to come last in the body.  `probe` then declares
    `uses c: 3` while its body writes `syndrome[0,72)`: the header understates the
    gadget's classical footprint by a factor of 24, and a declaration that exists
    to bound indices bounds nothing.

    It is also a bound over both registers at once.  `syndrome[]` and `c[]` are
      separate index spaces, so their union is an over-count — the safe
      direction for a bound, and the direction the system layer needs: it seeds its own bit
      cursor above this number, and an under-count there puts an invented band
      on top of a declared one. *)
let max_idx (a : idx) (b : idx) : idx =
  match (fold a, fold b) with
  | Lit x, Lit y -> Lit (max x y)
  | a', b' when a' = b' -> a'
  (* Symbolic: no order to appeal to, and both are non-negative, so their sum is
     an upper bound on their max.  Loose, never wrong, and never silently 0. *)
  | a', b' -> fold (Add (a', b'))

(** Recognize the names generated for R1.6 guards. An independently supplied QEC file can use these names too,
    so this is only a hint. [Loop_reservation] checks the actual trip bound before admitting the one-slot
    optimization. *)
let is_guard_binder (v : string) : bool =
  let pl = String.length reserved_prefix in
  String.length v > pl && String.sub v 0 pl = reserved_prefix && (v.[pl] = 'g' || v.[pl] = 'e')

(* The totals must not leak a loop binder or a callee formal.

   A walk that carries two accumulators through the whole body and folds each
   band's `hi` into them verbatim leaks both.  Inside `for 0 <= i < n` a band is
   `syndrome[i*144, i*144+48)`, so the gadget header says `c: i*144 + 48 + …`
   — `i` is bound by nothing at the header.  A call `qubitSwap(…, r*27, …)`
   inside `for 0 <= r < n` puts `c: r*27 + 504` on `revRegSwap`.  And a call
   contributes its callee's totals in the callee's formal names: `nparH`'s
   `ancilla: n*5 + …` is added to the caller's total as `n*…` when the call
   passes `m`.  The grounded checkers evaluate what the header says, and
   stop at the first unbound name — "parameter `i`
   has no witness value" — collecting nothing and reporting `0 bits written`.
   Adding `i`/`n`/`rv_d0` to a witness would ground the leak at an
   arbitrary number, which is a header that is wrong instead of one that is
   unreadable.

   The total is well-scoped.  Each loop body is totalled on its own and the
     binder is closed on exit — bits at the last trip `hi - 1` (every index R1
     emits inside a loop is `base + (v - lo)*W`, monotone in `v`, so the last trip
     is the bound), ancilla as `trips * width(hi - 1)` (the per-trip width can
     grow with the binder only through a triangular inner loop, and it is monotone
     there too).  A callee's totals are instantiated at the call's arguments —
     the same positional binding `Sys_census.totals_env` uses.
   A guard loop is one trip at most.  R1.6 lowers `if p then x else y` as two
     loops bounded by the Iverson bracket of `p`, and multiplying by `hi - lo`
     there multiplies by the bracket — an expression over the enclosing scope
     (`2^w`, `j`, the caller's `bits`), which is how `ancilla:` on
     `!ctl!condAdd` would come to name `rv_d0`.  The branch bodies are lowered in the
     caller's own context (no shift, no binder in their bands), so `1` is the
     trip bound and `hi - 1` closes nothing. *)
let rec totals_env (gs : gadget list) (p : prog) : totals =
  let pat : (string, unit) Hashtbl.t = Hashtbl.create 32 in
  let seepatch (t : ltarget) = List.iter (fun f -> Hashtbl.replace pat (f.lfam ^ pp (fold f.patch)) ()) t in
  (* `go q` is the pair (bits bound, ancilla total) of `q`, both closed over
     every binder `q` introduces. *)
  let rec go (q : prog) : idx * idx =
    match q with
    | Skip -> (Lit 0, Lit 0)
    | Call (nm, args) -> (
        match List.find_opt (fun (g : gadget) -> String.equal g.gname nm) gs with
        | None -> (Lit 0, Lit 0)
        | Some g ->
            let t = g.gtotals in
            (* The callee's formals, bound to this call's arguments.  `gformals`
               and `args` are positionally aligned; only scalar formals can occur
               in an arithmetic total, regardless of the number of typed families. *)
            let rec zip fs xs =
              match (fs, xs) with
              | FIdx f :: fs', x :: xs' -> (f, x) :: zip fs' xs'
              | _ :: fs', _ :: xs' -> zip fs' xs'
              | _ -> []
            in
            let cenv = zip g.gformals args in
            (* Resolve the scalar by formal name before erasing typed families.
               Their count can vary; a family identifier is never a record base. *)
            let bits =
              match List.assoc_opt rec_base_formal cenv with
              | Some cr -> fold (Add (cr, subst_idx cenv t.t_bits))
              | None -> fold (subst_idx cenv t.t_bits)
            in
            let anc = fold (subst_idx cenv t.t_anc) in
            for i = 0 to (match fold t.t_qubits with Lit k -> k | _ -> 0) - 1 do
              Hashtbl.replace pat (nm ^ "/" ^ string_of_int i) ()
            done;
            (bits, anc))
    | Seq (a, b) ->
        let b1, a1 = go a in
        let b2, a2 = go b in
        (max_idx b1 b2, fold (Add (a1, a2)))
    (* A guarded block is declared as if it runs.  A declaration is a ceiling —
       the same ruling `Ite` gets one layer up — and a resource the machine may
       have to supply must be declared whether or not the outcome asks for it. *)
    | Guard (_, b) -> go b
    | ForRange (v, lo, hi, b) ->
        let bb, ab = go b in
        (* Close at the dominating trip, not blindly at the last.  A per-trip
           total that shrinks with the binder (80_CainXu `qclaCarry`: `for s < lg`
           allocates `(n/2^s - 1)*5904` per trip) closed at `hi-1` declares the
           narrowest trip times the trip count — an `ancilla:` header smaller
           than the register the body writes.  `Gexpr.bound_over` closes at
           whichever endpoint dominates; `hi-1` stays the fallback for a total
           with no known direction, and a loop whose width has none is already
           refused by the loop rule (R1.3–R1.5, `slot_width`), so nothing reaches
           the fallback with a shrinking total. *)
        let last = fold (Sub (hi, Lit 1)) in
        let close (x : idx) : idx =
          match Gexpr.bound_over ~v ~lo ~hi x with Some b -> b | None -> fold (subst_idx [ (v, last) ] x)
        in
        let trips =
          Loop_reservation.reserved (Loop_reservation.admit ~guard_candidate:(is_guard_binder v) ~lo ~hi)
        in
        (close bb, fold (Mul (trips, close ab)))
    | Stmt s -> (
        match s with
        | Extract (_, Some si) ->
            (si.edst.hi, match si.eanc with None -> Lit 0 | Some b -> fold (Sub (b.hi, b.lo)))
        | Surgery s ->
            List.iter seepatch (surgery_products ~products:s.products ~pfam:s.pfam);
            (s.sout.hi, Lit 0)
        | CatMeasure c ->
            List.iter seepatch c.cmproducts;
            (c.cmout.hi, Lit 0)
        | ExtractSurgery (_, _, _, syn) -> (syn.hi, Lit 0)
        | SplitSurgery (ps, pfam, _, rd) ->
            List.iter seepatch (surgery_products ~products:ps ~pfam);
            (rd.hi, Lit 0)
        | MeasLogical (f, b) ->
            Hashtbl.replace pat (f.lfam ^ pp (fold f.patch)) ();
            (b.hi, Lit 0)
        | PrepState (_, PLogical f) ->
            Hashtbl.replace pat (f.lfam ^ pp (fold f.patch)) ();
            (Lit 0, Lit 0)
        | ParityRec (_, _, _, _, b) -> (b.hi, Lit 0)
        (* Only the physical register is counted here.  The declaration field
           `ancilla:` bounds physical space; an encoded ancilla is a block and is
           declared by its typed register in the header, like `LogicData`. *)
        | Alloc (APhys, b) -> (Lit 0, fold (Sub (b.hi, b.lo)))
        | Alloc ((ALogical | ALogicalOf _), _) -> (Lit 0, Lit 0)
        | MergeOp (t, m) ->
            seepatch t;
            ((match m with Some m -> m.mout.hi | None -> Lit 0), Lit 0)
        | CondMerge (_, a, b) ->
            seepatch a;
            seepatch b;
            (Lit 0, Lit 0)
        | Split (Some st) ->
            seepatch st.yields;
            (Lit 0, Lit 0)
        | Frame t | CondFrame (_, t) | CliffordFrame { cfaxis = t; _ } ->
            seepatch t;
            (Lit 0, Lit 0)
        | PpmRot r ->
            seepatch r.raxis;
            (r.rbits.hi, fold (Sub (r.ranc.hi, r.ranc.lo)))
        | _ -> (Lit 0, Lit 0))
  in
  let bits, anc = go p in
  { t_bits = fold bits; t_anc = anc; t_qubits = Lit (Hashtbl.length pat) }

(** A negated selector on Pauli frames is expanded, not lowered. Pauli frame updates compose by XOR, and (1
    xor n) multiplied out over the negated conjuncts is the XOR of the positive conjunctions over every subset
    of them: a frame conditioned on `[p; ¬n]` is the frame on `[p]` together with the frame on `[p; n]`. A
    conditional frame, or a guard whose body is only frames, is rewritten that way, so no negated selector
    reaches a frame. Nothing else is rewritten: a negated guard around a measurement or a merge stays for its
    consumer to lower or refuse. *)
let is_negated = function SelNot _ -> true | _ -> false

let expand_negated_frames (p : prog) : prog =
  let rec frames_only = function
    | Skip | Stmt (Frame _ | CondFrame _) -> true
    | Seq (a, b) -> frames_only a && frames_only b
    | Guard (_, b) -> frames_only b
    | _ -> false
  in
  let subsets l = List.fold_right (fun x acc -> acc @ List.map (fun s -> x :: s) acc) l [ [] ] in
  let expand sels make =
    let pos, negs = List.partition (fun s -> not (is_negated s)) sels in
    let negs = List.map (function SelNot s -> s | s -> s) negs in
    seq_all (List.map (fun s -> make (pos @ s)) (subsets negs))
  in
  (* Unchanged subtrees are returned as they are (physically), so a program with
     no negated frame comes back as the same value. *)
  let rec go p =
    match p with
    | Stmt (CondFrame (sels, t)) when List.exists is_negated sels ->
        expand sels (fun l -> if l = [] then Stmt (Frame t) else Stmt (CondFrame (l, t)))
    | Guard (sels, body) when List.exists is_negated sels && frames_only body ->
        let body = go body in
        expand sels (fun l -> if l = [] then body else Guard (l, body))
    | Guard (sels, body) ->
        let b = go body in
        if b == body then p else Guard (sels, b)
    | Seq (a, b) ->
        let a' = go a and b' = go b in
        if a' == a && b' == b then p else Seq (a', b')
    | ForRange (v, lo, hi, b) ->
        let b' = go b in
        if b' == b then p else ForRange (v, lo, hi, b')
    | Skip | Stmt _ | Call _ -> p
  in
  go p

let expand_negated_frames_file (f : qec_file) : qec_file =
  {
    f with
    body = expand_negated_frames f.body;
    gadgets = List.map (fun g -> { g with gbody = expand_negated_frames g.gbody }) f.gadgets;
  }
