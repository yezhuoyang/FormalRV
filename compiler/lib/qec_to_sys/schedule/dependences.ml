(* P6 schedule, dependences: which operations may touch a common qubit or record. *)

open Gexpr
open Sysc_ir
module S = Sys_ast
open Service_demand

(* Dependences *)

type access = { space : string; sp : Linear_terms.span; write : bool }

let qspace ctx = function
  | QD _ -> "data"
  | QA _ -> if ctx.helper then "ancilla-local" else "ancilla"
  | QP _ -> "ancilla"
  | QG _ -> "group"

let qaccess ctx q =
  match q with
  | QD e | QA e | QP e -> { space = qspace ctx q; sp = Linear_terms.point e; write = true }
  | QG _ -> refuse "unallocated qubit"

let baccess write = function
  | BA (k, b, n) -> { space = ckind_pretty k; sp = Linear_terms.span_of b n; write }
  | BS (r, i) -> { space = "source " ^ Qppm_ast.creg_pretty r; sp = Linear_terms.point i; write }
  | b -> refuse "unallocated band %s" (band_pretty b)

(* The members of a record-parity family `⊕ v < n`, when n is a small literal. *)
let family_members (n : idx) : int list option =
  match fold n with Lit k when k >= 1 && k <= 16 -> Some (List.init k Fun.id) | _ -> None

(* `layered-windows`: the band a record-parity family `⊕ v < n` reads, when its base reads v only as
   one entry of a listing table, `c + t[v]` (a window's outcome over the rows of distant slots,
   Expand_windows.parity_of_bits): every member lies in [c + min t[0, n), c + max t[0, n) + len).  A
   superset of the bits read, of literal length, so the family is not read as its whole signature. *)
let table_hull (v : string) (n : idx) (b : band) : band option =
  let free e = not (List.mem v (expr_vars e)) in
  let rec terms = function Add (x, y) -> terms x @ terms y | e -> [ e ] in
  match (fold n, b) with
  | Lit k, BA (kd, base, len) when k >= 1 && free len -> (
      match List.partition (function Arr (_, Var x) -> x = v | _ -> false) (terms (fold base)) with
      | [ Arr (t, _) ], rest when List.for_all free rest -> (
          match Hashtbl.find_opt S.listing_tables t with
          | Some vals when Array.length vals >= k ->
              let sub = Array.sub vals 0 k in
              let lo = Array.fold_left min max_int sub and hi = Array.fold_left max min_int sub in
              let c = List.fold_left (fun a x -> Add (a, x)) (Lit 0) rest in
              Some (BA (kd, fold (Add (c, Lit lo)), fold (Add (Lit (hi - lo), len))))
          | _ -> None)
      | _ -> None)
  | _ -> None

(* `parity-hulls` (off unless named): the band a record-parity family `⊕ v < n` reads when its base reads v only
   as one term `v` or `a v` with a literal a >= 0 (a window's outcome over the rows of one slot, a run of syndrome
   bits under a mask): every member lies in [c, c + a (n - 1) + len).  A superset of the bits read, of literal
   length, so that the family is not read as its whole signature and a later write of that signature (the next
   window's syndrome band) does not wait for it. *)
let parity_hulls = ref false

let affine_hull (v : string) (n : idx) (b : band) : band option =
  let free e = not (List.mem v (expr_vars e)) in
  let rec terms = function Add (x, y) -> terms x @ terms y | e -> [ e ] in
  match (fold n, b) with
  | Lit k, BA (kd, base, len) when k >= 1 && free len -> (
      match List.partition free (terms (fold base)) with
      | rest, [ t ] ->
          let a =
            match t with
            | Var x when x = v -> Some 1
            | (Mul (Lit a, Var x) | Mul (Var x, Lit a)) when x = v && a >= 0 -> Some a
            | _ -> None
          in
          Option.map
            (fun a ->
              BA
                ( kd,
                  fold (List.fold_left (fun acc x -> Add (acc, x)) (Lit 0) rest),
                  fold (Add (Lit (a * (k - 1)), len)) ))
            a
      | _ -> None)
  | _ -> None

let band_at (v : string) (k : int) (b : band) : band =
  let s e = Polynomial_forms.simplify_exact (fold (subst_idx [ (v, Lit k) ] e)) in
  match b with BA (kd, base, n) -> BA (kd, s base, s n) | BS (r, i) -> BS (r, s i) | b -> b

let accesses ctx (o : op) : access list =
  let qs = List.map (qaccess ctx) in
  match o with
  | ReqA (b, n, _) | RelA (b, n, _) ->
      { space = qspace ctx (QA b); sp = Linear_terms.span_of b n; write = true }
      ::
      (if !software_frames then
         [ { space = target_space (qspace ctx (QA b)); sp = Linear_terms.span_of b n; write = true } ]
       else [])
  | Magic (_, out, work) -> qs out @ qs work
  | Decode (_, bs, _) -> List.map (baccess true) bs
  | Frame (bs, sites) when !software_frames ->
      List.map (baccess false) bs
      @ [ { space = ledger_space; sp = Linear_terms.point (Lit 0); write = sites = [] } ]
      @ List.filter_map
          (fun (x, _) ->
            match x with
            | QD e | QA e | QP e ->
                Some { space = target_space (qspace ctx x); sp = Linear_terms.point e; write = false }
            | QG _ -> None)
          sites
  | Frame (bs, sites) -> List.map (baccess false) bs @ qs (List.map fst sites)
  | Parity (v, n, _, bs, d, _) ->
      (* A family band mentions its binder: over a small literal family each member band is
         read exactly (`c[s*1517 + 1706 - s*1706, ...)` for s < 2 is two bands, which a hull
         would widen to [0, 3223)); otherwise its whole signature is read. *)
      let mentions b =
        List.exists (fun x -> x = v) (match b with BA (_, e, n) -> expr_vars e @ expr_vars n | _ -> [])
      in
      List.concat_map
        (fun b ->
          if not (mentions b) then [ baccess false b ]
          else
            match family_members n with
            | Some ks -> List.map (fun k -> baccess false (band_at v k b)) ks
            | None -> (
                match if !Expand_windows.layered_windows then table_hull v n b else None with
                | Some h -> [ baccess false h ]
                | None -> (
                    match if !parity_hulls then affine_hull v n b else None with
                    | Some h -> [ baccess false h ]
                    | None ->
                        let a = baccess false b in
                        [ { a with sp = { a.sp with Linear_terms.len = None } } ])))
        bs
      @ [ baccess true d ]
  | Meas (_, q, r) -> [ qaccess ctx q; baccess true r ]
  | Premise (_, q, bs) -> qs q @ List.map (baccess true) bs
  | o -> qs (op_qubits o)

(* Per (space, signature): the latest end of writes and reads, per literal
   offset and over the whole signature.  Per space, the two signatures with the
   latest write (read) ends, so "every other signature" is answered in O(1). *)
type sigstate = {
  cells : (int, int * int) Hashtbl.t;
  mutable all_w : int;
  mutable all_r : int;
  mutable whole_w : int;
  mutable whole_r : int;
  mutable min_lo : int;
  mutable max_hi : int; (* extent of its literal accesses *)
  mutable unbounded : bool; (* an access of symbolic length *)
  mutable long :
    (int * int * int * int) list (* literal accesses above 4096 cells: lo, hi, write end, read end *);
}

type spacestate = {
  sigs : (string, sigstate) Hashtbl.t;
  mutable top_w : (string * int) list (* at most two, distinct signatures *);
  mutable top_r : (string * int) list;
}

let deps : (string, spacestate) Hashtbl.t = Hashtbl.create 16

let space_of name =
  match Hashtbl.find_opt deps name with
  | Some t -> t
  | None ->
      let t = { sigs = Hashtbl.create 8; top_w = []; top_r = [] } in
      Hashtbl.replace deps name t;
      t

let bump top sg v =
  match top with
  | (s, x) :: _ when s = sg && x >= v -> top (* already first, at least v: unchanged *)
  | _ -> (
      let others = List.filter (fun (s', _) -> s' <> sg) top in
      let cur = match List.assoc_opt sg top with Some x -> max x v | None -> v in
      let l = List.sort (fun (_, a) (_, b) -> compare b a) ((sg, cur) :: others) in
      match l with a :: b :: _ -> [ a; b ] | l -> l)

let other_max top sg = List.fold_left (fun m (s', v) -> if s' <> sg then max m v else m) 0 top

(* Does signature `sb` dominate `sa` (every atom's coefficient in sb at least its coefficient
   in sa)?  Atoms denote naturals, so then sb + c >= sa + c at every valuation. *)
let dominates_memo : (string * string, bool) Hashtbl.t = Hashtbl.create 1024

let dominates (sa : string) (sb : string) : bool =
  match Hashtbl.find_opt dominates_memo (sa, sb) with
  | Some x -> x
  | None ->
      let x =
        try
          let ta = Linear_terms.sig_terms sa and tb = Linear_terms.sig_terms sb in
          List.for_all (fun (v, k) -> Option.value ~default:0 (List.assoc_opt v tb) >= k) ta
          && List.for_all (fun (_, k) -> k >= 0) tb
        with _ -> false
      in
      if Hashtbl.length dominates_memo > 1_000_000 then Hashtbl.reset dominates_memo;
      Hashtbl.replace dominates_memo (sa, sb) x;
      x

(* Are [sa + alo, sa + ahi) and every literal access of the other signature provably apart? *)
let apart (sa : string) (alo : int) (ahi : int) (sb : string) (st : sigstate) : bool =
  Address_separation.frame_apart sa sb
  || (not st.unbounded) && st.min_lo < st.max_hi
     && (Address_separation.declared_apart sa alo ahi sb st.min_lo st.max_hi
        ||
        if Linear_bounds.has_facts () then Address_separation.separated sa alo ahi sb st.min_lo st.max_hi
        else (dominates sa sb && st.min_lo >= ahi) || (dominates sb sa && alo >= st.max_hi))

let ready (a : access) : int =
  let sp = space_of a.space in
  let sg = a.sp.Linear_terms.sig_ in
  let fast = max (other_max sp.top_w sg) (if a.write then other_max sp.top_r sg else 0) in
  (* other signatures: each one's latest conflicting end, unless provably apart *)
  let r =
    ref
      (match a.sp.Linear_terms.len with
      | Some n when fast > 0 && n > 0 ->
          let lo = a.sp.Linear_terms.lo in
          Hashtbl.fold
            (fun s' st m ->
              if s' = sg then m
              else
                let e = max st.all_w (if a.write then st.all_r else 0) in
                if e <= m || apart sg lo (lo + n) s' st then m else e)
            sp.sigs 0
      | _ -> fast)
  in
  (* `software-frames`: a guard reads the frame table up to its last read inclusive, and the VM takes an update
     issued at that instant as issued by the read (a producer issued by a read port's last time must be complete
     by its first), so what follows a guard's write of the ledger starts one ns after it.  A packed call's ledger
     entry is a write when its body holds a guard, though its first use of the ledger may be an update. *)
  let after_guard = if a.space = ledger_space then 1 else 0 in
  let take w rd = r := max !r (max (if w > 0 then w + after_guard else w) (if a.write then rd else 0)) in
  (match Hashtbl.find_opt sp.sigs sg with
  | None -> ()
  | Some st -> (
      match a.sp.Linear_terms.len with
      | None -> take st.all_w st.all_r
      | Some n ->
          take st.whole_w st.whole_r;
          let lo = a.sp.Linear_terms.lo in
          (* long accesses recorded as intervals, compared by overlap *)
          List.iter (fun (l, h, w, rd) -> if l < lo + n && lo < h then take w rd) st.long;
          if n > 4096 then Hashtbl.iter (fun o (w, rd) -> if lo <= o && o < lo + n then take w rd) st.cells
          else
            for o = lo to lo + n - 1 do
              match Hashtbl.find_opt st.cells o with Some (w, rd) -> take w rd | None -> ()
            done));
  !r

let record (a : access) (finish : int) =
  let sp = space_of a.space in
  let sg = a.sp.Linear_terms.sig_ in
  let st =
    match Hashtbl.find_opt sp.sigs sg with
    | Some st -> st
    | None ->
        let st =
          {
            cells = Hashtbl.create 64;
            all_w = 0;
            all_r = 0;
            whole_w = 0;
            whole_r = 0;
            min_lo = max_int;
            max_hi = min_int;
            unbounded = false;
            long = [];
          }
        in
        Hashtbl.replace sp.sigs sg st;
        st
  in
  (match a.sp.Linear_terms.len with
  | Some n ->
      st.min_lo <- min st.min_lo a.sp.Linear_terms.lo;
      st.max_hi <- max st.max_hi (a.sp.Linear_terms.lo + n)
  | None -> st.unbounded <- true);
  if a.write then (
    st.all_w <- max st.all_w finish;
    sp.top_w <- bump sp.top_w sg finish)
  else (
    st.all_r <- max st.all_r finish;
    sp.top_r <- bump sp.top_r sg finish);
  match a.sp.Linear_terms.len with
  | Some n when n <= 4096 ->
      for o = a.sp.Linear_terms.lo to a.sp.Linear_terms.lo + n - 1 do
        let w, rd = Option.value ~default:(0, 0) (Hashtbl.find_opt st.cells o) in
        Hashtbl.replace st.cells o (if a.write then (max w finish, rd) else (w, max rd finish))
      done
  | Some n ->
      let lo = a.sp.Linear_terms.lo in
      st.long <- (lo, lo + n, (if a.write then finish else 0), if a.write then 0 else finish) :: st.long
  | None -> if a.write then st.whole_w <- max st.whole_w finish else st.whole_r <- max st.whole_r finish

(* Services *)

let reset () =
  Hashtbl.reset deps;
  Hashtbl.reset dominates_memo;
  parity_hulls := false
