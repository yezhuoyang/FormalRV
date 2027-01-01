(* K4 and K5: system calls are only inserted, and addresses are only chosen. *)

open Gexpr
open Sysc_ir
open Canonical_keys

(* K4 *)

let syscall = function Op (Req _ | Rel _ | Route _) -> true | _ -> false

let rec k4 (where : string) (vpc : prog) (vsc : prog) : unit =
  let a = items vpc and b = List.filter (fun it -> not (syscall it)) (items vsc) in
  if List.length a <> List.length b then
    changed "%s: the system-call pass (P4) changed the number of statements of a block (%d, was %d)" where
      (List.length b) (List.length a);
  List.iter2
    (fun x y ->
      if x == y then ()
      else
        match (x, y) with
        | For (v, lo, hi, p), For (v', lo', hi', q) when v = v' && same lo lo' && same hi hi' -> k4 where p q
        | Guard (bs, p), Guard (bs', q) when bs == bs' || bs = bs' -> k4 where p q
        | GuardNot (bs, p), GuardNot (bs', q) when bs == bs' || bs = bs' -> k4 where p q
        | Cases (s, alts), Cases (s', alts') when same s s' && List.map fst alts = List.map fst alts' ->
            List.iter2 (fun (_, p) (_, q) -> k4 where p q) alts alts'
        | Seq _, Seq _ -> k4 where x y
        | _ ->
            changed "%s: the system-call pass (P4) changed a statement: `%s` became `%s`" where
              (String.concat " " (prog_lines "" x))
              (String.concat " " (prog_lines "" y)))
    a b

(* K5 *)

(* One base per group: the first pair (address, element) seen; every later pair must
   differ from it by the same amount on both sides. *)
type bases = (string, idx * idx) Hashtbl.t

(* An address P5 built as `base + d` on the same base node as the group's first one is compared by
   its offset: x + d1 + e0 = x + d0 + elem wherever d1 + e0 = d0 + elem (sums cancel).  A base near
   the normal form's 256 terms otherwise tips the sum into an opaque atom, a fresh one at every
   operand, and each pair goes to the prover (IonQ's K5: 6 GB in three minutes).  The whole
   expressions are compared when the shapes differ. *)
let offsets (addr : idx) (a0 : idx) : (idx * idx) option =
  let parts e = match e with Add (x, d) -> Some (x, d) | _ -> None in
  match (parts addr, parts a0) with
  | Some (x1, d1), Some (x0, d0) when x1 == x0 -> Some (d1, d0)
  | Some (x1, d1), _ when x1 == a0 -> Some (d1, Lit 0)
  | _, Some (x0, d0) when x0 == addr -> Some (Lit 0, d0)
  | _ -> None

let at_base (t : bases) (where : string) (g : string) (addr : idx) (elem : idx) : unit =
  match Hashtbl.find_opt t g with
  | None -> Hashtbl.replace t g (addr, elem)
  | Some (a0, e0) ->
      let by_offset =
        match offsets addr a0 with Some (d1, d0) -> same (Add (d1, e0)) (Add (d0, elem)) | None -> false
      in
      if not (by_offset || same (Add (addr, e0)) (Add (a0, elem))) then
        changed "%s: group `%s` is not laid out at one base: element %s at %s, element %s at %s" where g
          (pp (fold e0))
          (pp (fold a0))
          (pp (fold elem))
          (pp (fold addr))

let k5 (vsc : unit_) (asc : unit_) : unit =
  let where = vsc.uname in
  let groups : bases = Hashtbl.create 64 and records : bases = Hashtbl.create 64 in
  let kinds : (string, ckind) Hashtbl.t = Hashtbl.create 16 in
  let widths : (string, idx) Hashtbl.t = Hashtbl.create 64 in
  let frame k =
    let f = match k with Syn -> Expand_env.qec_syn_frame | Rec -> Expand_env.qec_rec_frame in
    if List.mem f vsc.uformals then Var f else Lit 0
  in
  let qubit (x : qubit) (y : qubit) =
    match (x, y) with
    | QD e, QD e' | QP e, QP e' | QA e, QA e' ->
        if not (same e e') then
          changed "%s: the allocator (P5) moved a qubit: %s became %s" where (qubit_pretty x) (qubit_pretty y)
    | QG (g, e), QA a -> at_base groups where g a e
    | _ ->
        changed "%s: the allocator (P5) changed a qubit's register: %s became %s" where (qubit_pretty x)
          (qubit_pretty y)
  in
  let band (x : band) (y : band) =
    match (x, y) with
    | BQ (k, lo, len), BA (k', a, len') when k = k' ->
        if not (same len len' && same a (Add (frame k, lo))) then
          changed "%s: the allocator (P5) moved a .qec record: %s became %s" where (band_pretty x)
            (band_pretty y)
    | BI (g, lo, len), BA (k', a, len') ->
        if Hashtbl.find_opt kinds g <> Some k' || not (same len len') then
          changed "%s: the allocator (P5) changed an invented record: %s became %s" where (band_pretty x)
            (band_pretty y);
        at_base records where g a lo
    | BS (r, i), BS (r', i') when r = r' && same i i' -> ()
    | BA _, BA _ when x = y -> ()
    | _ ->
        changed "%s: the allocator (P5) changed a record: %s became %s" where (band_pretty x) (band_pretty y)
  in
  let list2 what f xs ys =
    if List.length xs <> List.length ys then
      changed "%s: the allocator (P5) changed the number of %s of an operation" where what;
    List.iter2 f xs ys
  in
  let op (x : op) (y : op) =
    match (x, y) with
    | G1 (g, q), G1 (g', q') when g = g' -> qubit q q'
    | G2 (g, a, b), G2 (g', a', b') when g = g' ->
        qubit a a';
        qubit b b'
    | Meas (k, q, r), Meas (k', q', r') when k = k' ->
        qubit q q';
        band r r'
    | Decode (n, bs, h), Decode (n', bs', h') when same n n' && h = h' -> list2 "bands" band bs bs'
    | Frame (bs, ss), Frame (bs', ss') ->
        list2 "bands" band bs bs';
        list2 "sites"
          (fun (q, a) (q', a') ->
            if a <> a' then changed "%s: the allocator (P5) changed a frame axis" where;
            qubit q q')
          ss ss'
    | Parity (v, n, m, bs, d, bits), Parity (v', n', m', bs', d', bits')
      when v = v' && same n n' && same m m' && same bits bits' ->
        list2 "bands" band bs bs';
        band d d'
    | Magic (k, out, work), Magic (k', out', work') when k = k' ->
        list2 "output qubits" qubit out out';
        list2 "workspace qubits" qubit work work'
    | Rotate (ng, e, m, r, b, ss), Rotate (ng', e', m', r', b', ss')
      when ng = ng' && same e e' && same m m' && same r r' && same b b' ->
        list2 "sites"
          (fun (q, a) (q', a') ->
            if a <> a' then changed "%s: the allocator (P5) changed a rotation axis" where;
            qubit q q')
          ss ss'
    | Route qs, Route qs' -> list2 "route qubits" qubit qs qs'
    | Premise (n, qs, bs), Premise (n', qs', bs') when n = n' ->
        list2 "premise qubits" qubit qs qs';
        list2 "bands" band bs bs'
    | Req g, ReqA (base, w, _) | Rel g, RelA (base, w, _) -> (
        at_base groups where g base (Lit 0);
        match Hashtbl.find_opt widths g with
        | Some w0 when same w w0 -> ()
        | _ ->
            changed "%s: group `%s` is requested or released with width %s, not its defined width" where g
              (pp (fold w)))
    | _ ->
        changed "%s: the allocator (P5) changed an operation: `%s` became `%s`" where (op_pretty x)
          (op_pretty y)
  in
  (* a call argument `rv_base_g + rest` names the group's base *)
  let argument (x : idx) (y : idx) =
    match List.filter Expand_env.is_base_var (expr_vars x) with
    | [] ->
        if not (same x y) then
          changed "%s: the allocator (P5) changed a call argument: %s became %s" where
            (pp (fold x))
            (pp (fold y))
    | [ bv ] ->
        let rest = fold (subst_idx [ (bv, Lit 0) ] x) in
        if not (same x (Add (Var bv, rest))) then
          changed "%s: a call argument is not a group base plus an offset: %s" where (pp (fold x));
        let g = Expand_env.group_of_base_var bv in
        at_base (if Hashtbl.mem kinds g then records else groups) where g y rest
    | _ -> changed "%s: a call argument names two group bases: %s" where (pp (fold x))
  in
  let rec go (p : prog) (q : prog) =
    let a =
      List.filter
        (function
          | Def (g, w, _) ->
              Hashtbl.replace widths g w;
              false
          | IDef (g, _, k) ->
              Hashtbl.replace kinds g k;
              false
          | Skip -> false
          | _ -> true)
        (items p)
    and b = items q in
    if List.length a <> List.length b then
      changed "%s: the allocator (P5) changed the number of statements of a block (%d, was %d)" where
        (List.length b) (List.length a);
    List.iter2
      (fun x y ->
        match (x, y) with
        | Op o, Op o' -> op o o'
        | For (v, lo, hi, p), For (v', lo', hi', q) when v = v' && same lo lo' && same hi hi' -> go p q
        | Guard (bs, p), Guard (bs', q) | GuardNot (bs, p), GuardNot (bs', q) ->
            list2 "guard bands" band bs bs';
            go p q
        | Cases (s, alts), Cases (s', alts') when List.map fst alts = List.map fst alts' ->
            argument s s';
            List.iter2 (fun (_, p) (_, q) -> go p q) alts alts'
        | Call (n, args), Call (n', args') when n = n' ->
            let k = List.length args in
            if List.length args' < k then
              changed "%s: the allocator (P5) dropped arguments of a call of `%s`" where n;
            List.iteri (fun i x -> argument x (List.nth args' i)) args
        | _ ->
            changed "%s: the allocator (P5) changed a statement: `%s` became `%s`" where
              (String.concat " " (prog_lines "" x))
              (String.concat " " (prog_lines "" y)))
      a b
  in
  go vsc.ubody asc.ubody
