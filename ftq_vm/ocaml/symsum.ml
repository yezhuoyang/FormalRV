(* Symbolic resource quantities with exact closed-form sums over loop symbols
   (docs/design/DECLARED_TRIP_CLOCKS.md, engine stages 2-4).

   A quantity is a polynomial with rational coefficients over atoms:
   - [Sym v]: a loop symbol;
   - [Tab (t, i)]: the read t[i] of a table at an index polynomial;
   - [Floor (p, q)]: floor(p / q) for a polynomial p and a natural q > 0.
   Sums over a symbol are closed forms, never enumerations of trips:
   - v-free factors times v^k: Faulhaber polynomials in the bounds;
   - t[a*v + b] (a <> 0 an integer, b free of v): differences of the strided prefix sum
     table of t, a derived table built once from t's entries;
   - floors whose argument moves with v: the range is cut exactly where some floor
     changes value, so the number of pieces is the number of jumps, not of trips; each
     piece replaces the floor by its constant and sums the rest in closed form;
   - with the caller's bounds of lo and hi ([?range]), a term that has none of these forms but
     depends on v alone (a table read at a table-valued index, a product of table reads):
     differences of its prefix sum table, a derived table of at most [prefix_limit] entries
     built once from the term's exact values (Proto F7).
   Anything else refuses by name. *)

exception Unsupported of string
let unsupported fmt = Printf.ksprintf (fun s -> raise (Unsupported s)) fmt

type atom =
  | Sym of string
  | Tab of string * poly
  | Floor of poly * Z.t
and mono = (atom * int) list          (* sorted by atom, exponents > 0 *)
and poly = (mono * Q.t) list          (* sorted by monomial, coefficients <> 0 *)

(* ── Canonical polynomials ─────────────────────────────────────────────── *)

let zero : poly = []
let const q : poly = if Q.equal q Q.zero then [] else [ ([], q) ]
let of_z z = const (Q.of_bigint z)
let of_int n = const (Q.of_int n)
let atom a : poly = [ ([ (a, 1) ], Q.one) ]
let sym v = atom (Sym v)

let add (p : poly) (q : poly) : poly =
  let rec go p q = match p, q with
    | [], r | r, [] -> r
    | (m1, c1) :: p', (m2, c2) :: q' ->
        let c = compare m1 m2 in
        if c < 0 then (m1, c1) :: go p' q
        else if c > 0 then (m2, c2) :: go p q'
        else let s = Q.add c1 c2 in if Q.equal s Q.zero then go p' q' else (m1, s) :: go p' q' in
  go p q

let scale k (p : poly) : poly =
  if Q.equal k Q.zero then [] else List.map (fun (m, c) -> (m, Q.mul k c)) p
let neg = scale Q.minus_one
let sub p q = add p (neg q)

let mono_mul (a : mono) (b : mono) : mono =
  let rec go a b = match a, b with
    | [], r | r, [] -> r
    | (x, i) :: a', (y, j) :: b' ->
        let c = compare x y in
        if c < 0 then (x, i) :: go a' b else if c > 0 then (y, j) :: go a b'
        else (x, i + j) :: go a' b' in
  go a b

let mul (p : poly) (q : poly) : poly =
  List.fold_left (fun acc (m1, c1) ->
      List.fold_left (fun acc (m2, c2) -> add acc [ (mono_mul m1 m2, Q.mul c1 c2) ]) acc q)
    zero p

let rec pow p k = if k = 0 then const Q.one else mul p (pow p (k - 1))

let is_const (p : poly) = match p with [] -> true | [ ([], _) ] -> true | _ -> false
let const_value (p : poly) = match p with [] -> Q.zero | [ ([], c) ] -> c | _ -> unsupported "not constant"

(* Canonical constructors that fold constant arguments. *)
let rec floor_ (p : poly) (q : Z.t) : poly =
  if Z.sign q <= 0 then unsupported "floor by a non-positive divisor";
  if is_const p then (let c = const_value p in
    if not (Z.equal (Q.den c) Z.one) then unsupported "floor of a non-integer";
    of_z (Z.fdiv (Q.num c) q))
  else begin
    (* floor((q*y + r)/q) = y + floor(r/q) for integer-valued y: terms whose coefficient is a
       multiple of q leave the floor exactly (symbols, tables and floors are integers). *)
    let qq = Q.of_bigint q in
    let whole, part = List.partition (fun (m, c) ->
        m <> [] && Z.equal (Q.den c) Z.one && Z.equal (Z.erem (Q.num c) q) Z.zero) p in
    let y = List.map (fun (m, c) -> (m, Q.div c qq)) whole in
    if whole = [] then atom (Floor (p, q))
    else add y (floor_ part q)
  end

(* ── Tables ─────────────────────────────────────────────────────────────── *)

let tables : (string, Z.t array) Hashtbl.t = Hashtbl.create 16

(** Install a base table.  Derived tables (strided prefix sums) are computed from the entries
    they were built from, so every one of them is dropped when any base table changes. *)
let set_table name (entries : Z.t array) =
  let derived = Hashtbl.fold (fun k _ acc -> if String.length k > 3 && String.sub k 0 3 = "sp(" then k :: acc else acc)
      tables [] in
  List.iter (Hashtbl.remove tables) derived;
  Hashtbl.replace tables name entries

let table name = match Hashtbl.find_opt tables name with
  | Some t -> t
  | None -> unsupported "unknown table %s" name

let read name (i : Z.t) =
  let t = table name in
  if Z.sign i < 0 || Z.geq i (Z.of_int (Array.length t)) then
    unsupported "table %s read at %s outside its %d entries" name (Z.to_string i) (Array.length t);
  t.(Z.to_int i)

let tab name (i : poly) : poly =
  if is_const i then (let c = const_value i in
    if not (Z.equal (Q.den c) Z.one) then unsupported "table index is not an integer";
    of_z (read name (Q.num c)))
  else atom (Tab (name, i))

(** The strided prefix sum of [t] with stride [a > 0]:
    sp[x] = t[x-a] + t[x-2a] + ... (indices >= 0), for 0 <= x < |t| + a, so
    sp[x + a] - sp[x] = t[x]. *)
(* Every derived table's base and stride, for the window rule of [interval]. *)
let derived : (string, string * int) Hashtbl.t = Hashtbl.create 16

let strided name a =
  let key = Printf.sprintf "sp(%s,%d)" name a in
  Hashtbl.replace derived key (name, a);
  if not (Hashtbl.mem tables key) then begin
    let t = table name in
    let n = Array.length t + a in
    let sp = Array.make n Z.zero in
    for x = a to n - 1 do sp.(x) <- Z.add sp.(x - a) t.(x - a) done;
    Hashtbl.replace tables key sp
  end;
  key

(* ── Substitution and evaluation ────────────────────────────────────────── *)

let rec subst (v : string) (e : poly) (p : poly) : poly =
  List.fold_left (fun acc (m, c) ->
      add acc (scale c (List.fold_left (fun acc (a, k) -> mul acc (pow (subst_atom v e a) k))
                          (const Q.one) m)))
    zero p
and subst_atom v e = function
  | Sym x when x = v -> e
  | Sym x -> sym x
  | Tab (t, i) -> tab t (subst v e i)
  | Floor (p, q) -> floor_ (subst v e p) q

let rec mentions v (p : poly) = List.exists (fun (m, _) -> List.exists (fun (a, _) -> atom_mentions v a) m) p
and atom_mentions v = function
  | Sym x -> x = v
  | Tab (_, i) -> mentions v i
  | Floor (p, _) -> mentions v p

(* Every atom is an integer, so a monomial's value is an integer product; the terms with integer
   coefficients are summed as integers and the others as rationals (exact arithmetic: the same
   rational as summing every term as a rational). Atoms are evaluated in the same order. *)
let rec eval (env : string -> Z.t) (p : poly) : Q.t =
  let zsum = ref Z.zero and qsum = ref Q.zero in
  List.iter (fun (m, c) ->
      let prod = List.fold_left (fun acc (a, k) -> let x = eval_atom env a in Z.mul acc (if k <= 0 then Z.one else Z.pow x k)) Z.one m in
      if Z.equal (Q.den c) Z.one then zsum := Z.add !zsum (Z.mul (Q.num c) prod)
      else qsum := Q.add !qsum (Q.mul c (Q.of_bigint prod))) p;
  Q.add !qsum (Q.of_bigint !zsum)
and eval_atom env = function
  | Sym v -> env v
  | Tab (t, i) -> let x = eval env i in
      if not (Z.equal (Q.den x) Z.one) then unsupported "table index is not an integer";
      read t (Q.num x)
  | Floor (p, q) -> let x = eval env p in Z.fdiv (Q.num x) (Z.mul (Q.den x) q)

let eval_z env p =
  let x = eval env p in
  if not (Z.equal (Q.den x) Z.one) then unsupported "quantity evaluates to a non-integer";
  Q.num x

(* ── Printing ───────────────────────────────────────────────────────────── *)

let rec to_string (p : poly) : string =
  if p = [] then "0" else
  String.concat " + " (List.map (fun (m, c) ->
      let ms = List.map (fun (a, k) -> atom_string a ^ (if k = 1 then "" else "^" ^ string_of_int k)) m in
      String.concat "*" ((if Q.equal c Q.one && ms <> [] then [] else [ Q.to_string c ]) @ ms)) p)
and atom_string = function
  | Sym v -> v
  | Tab (t, i) -> t ^ "[" ^ to_string i ^ "]"
  | Floor (p, q) -> "floor((" ^ to_string p ^ ")/" ^ Z.to_string q ^ ")"

(* ── Affine decomposition in one symbol ─────────────────────────────────── *)

(** [p = a*v + b] with a a rational constant and b free of v, if p has that shape. *)
let affine_in v (p : poly) : (Q.t * poly) option =
  let a = ref Q.zero and b = ref zero and ok = ref true in
  List.iter (fun (m, c) ->
      match List.partition (fun (x, _) -> atom_mentions v x) m with
      | [], _ -> b := add !b [ (m, c) ]
      | [ (Sym x, 1) ], [] when x = v -> a := Q.add !a c
      | _ -> ok := false) p;
  if !ok then Some (!a, !b) else None

(* ── Faulhaber: S_k(n) = sum_{x=0}^{n-1} x^k as a polynomial in n ───────── *)

let binomial n k =
  let r = ref Q.one in
  for i = 1 to k do r := Q.div (Q.mul !r (Q.of_int (n - k + i))) (Q.of_int i) done; !r

(* Bernoulli numbers B_0..B_m with B_1 = -1/2. *)
let bernoulli m =
  let b = Array.make (m + 1) Q.zero in
  b.(0) <- Q.one;
  for n = 1 to m do
    let s = ref Q.zero in
    for k = 0 to n - 1 do s := Q.add !s (Q.mul (binomial (n + 1) k) b.(k)) done;
    b.(n) <- Q.neg (Q.div !s (Q.of_int (n + 1)))
  done; b

let faulhaber k (n : poly) : poly =
  (* sum_{x=0}^{n-1} x^k = 1/(k+1) * sum_{j=0}^{k} C(k+1, j) B_j n^(k+1-j), with B_1 = -1/2 *)
  let b = bernoulli k in
  let acc = ref zero in
  for j = 0 to k do
    acc := add !acc (scale (Q.div (Q.mul (binomial (k + 1) j) b.(j)) (Q.of_int (k + 1))) (pow n (k + 1 - j)))
  done; !acc

(* ── Closed-form sums ───────────────────────────────────────────────────── *)

(** Floor atoms whose argument mentions [v], with their argument and divisor. *)
let rec floors_of v (p : poly) acc =
  List.fold_left (fun acc (m, _) -> List.fold_left (fun acc (a, _) -> floors_atom v a acc) acc m) acc p
and floors_atom v a acc = match a with
  | Sym _ -> acc
  | Tab (_, i) -> floors_of v i acc
  | Floor (p, q) ->
      let acc = floors_of v p acc in
      if mentions v p && not (List.mem (p, q) acc) then (p, q) :: acc else acc

(** Replace one floor atom by a polynomial everywhere in [p]. *)
let rec replace_floor (f : poly * Z.t) (by : poly) (p : poly) : poly =
  List.fold_left (fun acc (m, c) ->
      add acc (scale c (List.fold_left (fun acc (a, k) -> mul acc (pow (replace_atom f by a) k))
                          (const Q.one) m)))
    zero p
and replace_atom f by a = match a with
  | Sym x -> sym x
  | Tab (t, i) -> tab t (replace_floor f by i)
  | Floor (p, q) -> if (p, q) = f then by else floor_ (replace_floor f by p) q

let piece_limit = ref 4096

(* ── Prefix sum tables of terms in one symbol (Proto F7) ───────────────── *)

let rec symbols acc (p : poly) =
  List.fold_left (fun acc (m, _) -> List.fold_left (fun acc (a, _) -> atom_symbols acc a) acc m) acc p
and atom_symbols acc = function
  | Sym x -> if List.mem x acc then acc else x :: acc
  | Tab (_, i) -> symbols acc i
  | Floor (p, _) -> symbols acc p

let prefix_limit = 1_000_000
(* the bound variable of a canonical term *)
let canonical_var = "#u"

(** The least c over the table indices of [q] written v + c (coefficient 1, c an integer): the
    term is read as g(v + c), g(u) = q(u - c), so that one sum written with its index shifted
    (a loop `1 <= d < n + 1` over q(d + 1), a sum `t < n` over q(t + 2)) is the same table. *)
let canonical_shift v (q : poly) : Z.t =
  let best = ref None in
  let rec walk p = List.iter (fun (m, _) -> List.iter (fun (a, _) -> atom a) m) p
  and atom = function
    | Sym _ -> ()
    | Tab (_, i) ->
        (match affine_in v i with
         | Some (a, b) when Q.equal a Q.one && is_const b && Z.equal (Q.den (const_value b)) Z.one ->
             let c = Q.num (const_value b) in
             best := Some (match !best with Some x -> Z.min x c | None -> c)
         | _ -> ());
        walk i
    | Floor (p, _) -> walk p in
  walk q;
  Option.value ~default:Z.zero !best

(** [sum_{v=lo}^{hi-1} q] for a term [q] in v alone, as W[hi + c] - W[lo + c] with W the prefix
    sum table of g(u) = q(u - c): W[x] = g(b) + ... + g(x - 1).  [range] gives integer bounds of
    lo and hi.  The table starts at b = 0, so that every sum of the same term reads the same
    table, or, where g has no value below the least lo + c, at that point (a table of its own);
    it covers up to the greatest hi + c and is rebuilt longer when a later sum needs more.  None
    when the term mentions another symbol, when the bounds are unknown or the table would pass
    [prefix_limit] entries, or when a value of g on the range is not an integer. *)
let prefix_sum ~(range : poly -> (Z.t * Z.t) option) v lo hi (q : poly) : poly option =
  if symbols [] q <> [ v ] then None else
  match range lo, range hi with
  | Some (lo_min, _), Some (_, hi_max) ->
      let c = canonical_shift v q in
      let g = subst v (sub (sym canonical_var) (of_z c)) q in
      let first = Z.add lo_min c and n = Z.add hi_max c in
      if Z.sign first < 0 || Z.gt n (Z.of_int prefix_limit) then None else
      let first = Z.to_int first and n = Z.to_int n in
      let value u =
        let x = eval (fun y -> if y = canonical_var then Z.of_int u else raise Not_found) g in
        if not (Z.equal (Q.den x) Z.one) then raise Exit;
        Q.num x in
      (* the table [key] from [b]: entries below b are 0 and never read, every sum of it starting
         at b or later *)
      let build key b =
        let have = match Hashtbl.find_opt tables key with Some t -> Array.length t - 1 | None -> -1 in
        if have < n then begin
          let w = Array.make (n + 1) Z.zero in
          for x = b + 1 to n do w.(x) <- Z.add w.(x - 1) (value (x - 1)) done;
          Hashtbl.replace tables key w
        end;
        key in
      let base = "sp(" ^ to_string g ^ ")" in
      (match (try Some (build base 0) with Unsupported _ | Not_found | Exit ->
                (try Some (build (Printf.sprintf "%s@%d" base first) first) with Unsupported _ | Not_found | Exit -> None)) with
       | Some key -> let at x = tab key (add x (of_z c)) in Some (sub (at hi) (at lo))
       | None -> None)
  | _ -> None

(** [sum_{v=lo}^{hi-1} p], exactly, as a polynomial in the remaining symbols. *)
let rec sum ?range (v : string) (lo : poly) (hi : poly) (p : poly) : poly =
  match floors_of v p [] with
  | [] -> List.fold_left (fun acc (m, c) -> add acc (sum_mono ?range v lo hi m c)) zero p
  | fl ->
      (* Every floor argument must be affine in v with a v-free remainder that is constant,
         and the bounds must be constant, so the cut points are exact numbers. *)
      if not (is_const lo && is_const hi) then
        unsupported "a floor moves with %s inside a range whose bounds are symbolic" v;
      let lo = Q.num (const_value lo) and hi = Q.num (const_value hi) in
      if Z.geq lo hi then zero else
      let pieces = ref [ lo; hi ] in
      List.iter (fun (arg, q) -> match affine_in v arg with
          | Some (a, b) when is_const b && Z.equal (Q.den a) Z.one && Z.equal (Q.den (const_value b)) Z.one ->
              let a = Q.num a and b = Q.num (const_value b) in
              if Z.sign a = 0 then () else begin
                (* floor((a x + b)/q) changes where a x + b crosses a multiple of q *)
                let f x = Z.fdiv (Z.add (Z.mul a x) b) q in
                let f_lo = f lo and f_hi = f (Z.pred hi) in
                let jumps = Z.abs (Z.sub f_hi f_lo) in
                if Z.gt (Z.add jumps (Z.of_int (List.length !pieces))) (Z.of_int !piece_limit) then
                  unsupported "floor((%s) / %s) jumps %s times over the range; more than %d pieces"
                    (to_string arg) (Z.to_string q) (Z.to_string jumps) !piece_limit;
                let lo_k = Z.min f_lo f_hi and hi_k = Z.max f_lo f_hi in
                let k = ref (Z.succ lo_k) in
                while Z.leq !k hi_k do
                  (* first x with f x >= k (a > 0) or f x < k (a < 0) *)
                  let x = if Z.sign a > 0 then Z.cdiv (Z.sub (Z.mul !k q) b) a
                          else Z.succ (Z.fdiv (Z.sub (Z.mul !k q) b) a) in
                  if Z.lt lo x && Z.lt x hi then pieces := x :: !pieces;
                  k := Z.succ !k
                done
              end
          | _ -> unsupported "floor argument is not affine in %s with a constant remainder" v) fl;
      let cuts = List.sort_uniq Z.compare !pieces in
      let rec go acc = function
        | a :: (b :: _ as rest) ->
            (* on [a, b) every floor is constant: its value at a *)
            let p' = List.fold_left (fun p (arg, q) ->
                let value = match affine_in v arg with
                  | Some (sa, sb) -> Z.fdiv (Z.add (Z.mul (Q.num sa) a) (Q.num (const_value sb))) q
                  | None -> unsupported "internal" in
                replace_floor (arg, q) (of_z value) p) p fl in
            go (add acc (sum ?range v (of_z a) (of_z b) p')) rest
        | _ -> acc in
      go zero cuts

and sum_mono ?range v lo hi (m : mono) (c : Q.t) : poly =
  let dep, rest = List.partition (fun (a, _) -> atom_mentions v a) m in
  let rest_p = scale c [ (rest, Q.one) ] in
  (* Proto F7: where no closed form below applies, the prefix sum table of the factors that move
     with v, when they depend on v alone *)
  let by_table reason =
    match Option.bind range (fun range -> prefix_sum ~range v lo hi [ (dep, Q.one) ]) with
    | Some s -> mul rest_p s
    | None -> raise (Unsupported reason) in
  match dep with
  | [] -> mul rest_p (sub hi lo)
  | [ (Sym x, k) ] when x = v -> mul rest_p (sub (faulhaber k hi) (faulhaber k lo))
  | [ (Tab (t, i), 1) ] -> (
      match affine_in v i with
      | Some (a, b) when Z.equal (Q.den a) Z.one && Z.sign (Q.num a) <> 0 ->
          let a = Q.num a in
          if Z.gt (Z.abs a) (Z.of_int 1_000_000) then unsupported "stride %s too large" (Z.to_string a);
          let s = Z.to_int (Z.abs a) in
          let sp = strided t s in
          (* a > 0: sp[a hi + b] - sp[a lo + b];  a < 0 (a = -s): sp[b - s lo + s] - sp[b - s hi + s] *)
          let at x = tab sp x in
          let aq = Q.of_bigint a in
          if Z.sign a > 0 then mul rest_p (sub (at (add (scale aq hi) b)) (at (add (scale aq lo) b)))
          else
            let sq = Q.of_int s in
            mul rest_p (sub (at (add (sub b (scale sq lo)) (of_int s)))
                             (at (add (sub b (scale sq hi)) (of_int s))))
      | _ -> by_table (Printf.sprintf "table %s is read at an index that is not integer-affine in %s" t v))
  | _ -> by_table (Printf.sprintf "a product of %d factors moving with %s has no closed-form sum here" (List.length dep) v)

(* ── Intervals ──────────────────────────────────────────────────────────── *)

(** Bounds of [p] when each symbol lies in [bounds v]. Tables use their exact minimum and
    maximum over the index interval.  A remainder k*(x - q*floor(x/q)) written as a floor term
    plus the matching multiple of x is bounded as k*[0, q-1] (x integer), not term by term. *)
let rec interval ?idx (bounds : string -> Z.t * Z.t) (p : poly) : Q.t * Q.t =
  (* Pull out every remainder group, then bound the rest term by term. *)
  let rec groups p acc =
    let candidate = List.find_map (fun (m, k) -> match m with
        | [ (Floor (x, q), 1) ] ->
            let target = scale (Q.div (Q.neg k) (Q.of_bigint q)) x in
            if target <> [] && List.for_all (fun (tm, tc) ->
                List.exists (fun (pm, pc) -> pm = tm && Q.equal pc tc) p) target
            then Some (m, k, q, target) else None
        | _ -> None) p in
    match candidate with
    | None -> (p, acc)
    | Some (m, k, q, target) ->
        let rest = sub (List.filter (fun (pm, _) -> pm <> m) p) target in
        (* k*floor(x/q) - (k/q)*x = -(k/q)*(x mod q), with x mod q in [0, q-1]; when x stays
           inside one block of q the remainder is exactly x - q*floor(x/q) over x's range. *)
        let c = Q.div (Q.neg k) (Q.of_bigint q) in
        let x = (match m with [ (Floor (x, _), _) ] -> x | _ -> zero) in
        let xl, xh = (match idx with Some f -> f x | None -> interval bounds x) in
        let fl = Z.fdiv (Q.num xl) (Z.mul (Q.den xl) q) and fh = Z.fdiv (Q.num xh) (Z.mul (Q.den xh) q) in
        let rl, rh = if Z.equal fl fh then (Q.sub xl (Q.of_bigint (Z.mul fl q)), Q.sub xh (Q.of_bigint (Z.mul fl q)))
                     else (Q.zero, Q.of_bigint (Z.pred q)) in
        let a = Q.mul c rl and b = Q.mul c rh in
        groups rest ((Q.min a b, Q.max a b) :: acc) in
  (* A difference c*(sp[y + k*a] - sp[y]) of one strided prefix-sum table is the window sum
     c*(t[y] + t[y+a] + ... + t[y+(k-1)a]); it is bounded by the least and greatest window
     over y's range, not by the two reads separately. *)
  let rec windows p acc =
    let pairs = List.concat_map (fun (m1, c1) -> match m1 with
        | [ (Tab (s, x), 1) ] when Hashtbl.mem derived s ->
            List.filter_map (fun (m2, c2) -> match m2 with
                | [ (Tab (s', y), 1) ] when s' = s && Q.equal c2 (Q.neg c1) && m2 <> m1 ->
                    let d = sub x y in
                    if is_const d then Some (m1, m2, c1, s, x, y, Some (const_value d)) else Some (m1, m2, c1, s, x, y, None)
                | _ -> None) p
        | _ -> []) p in
    let bound_of q = match idx with Some f -> f q | None -> interval bounds q in
    (* Prefix sums of a natural table never decrease: sp[x] - sp[y] >= 0 whenever x >= y. *)
    let variable = List.find_map (fun (m1, m2, c, s, x, y, d) -> match d with
        | Some _ -> None
        | None ->
            let dl, _ = bound_of (sub x y) in
            if Q.sign dl < 0 then None else begin
              let _, xh = bound_of x and yl, _ = bound_of y in
              let sp = table s in
              let xh = Z.fdiv (Q.num xh) (Q.den xh) and yl = Z.cdiv (Q.num yl) (Q.den yl) in
              if Z.sign yl < 0 || Z.geq xh (Z.of_int (Array.length sp)) then None
              else
                let top = Q.of_bigint (Z.sub sp.(Z.to_int xh) sp.(Z.to_int yl)) in
                let lo, hi = if Q.sign c >= 0 then (Q.zero, Q.mul c top) else (Q.mul c top, Q.zero) in
                Some (m1, m2, (lo, hi))
            end) pairs in
    match variable with
    | Some (m1, m2, iv) -> windows (List.filter (fun (m, _) -> m <> m1 && m <> m2) p) (iv :: acc)
    | None ->
    let pairs = List.filter_map (fun (m1, m2, c, s, _, y, d) -> match d with
        | Some d when Z.equal (Q.den d) Z.one && Z.sign (Q.num d) >= 0
                      && Z.equal (Z.erem (Q.num d) (Z.of_int (snd (Hashtbl.find derived s)))) Z.zero ->
            Some (m1, m2, c, s, y, d)
        | _ -> None) pairs in
    match pairs with
    | [] -> (p, acc)
    | (m1, m2, c, s, y, d) :: _ ->
        let base, a = Hashtbl.find derived s in
        if not (Z.equal (Q.den d) Z.one) || Z.sign (Q.num d) < 0 || not (Z.equal (Z.erem (Q.num d) (Z.of_int a)) Z.zero)
        then (p, acc) else begin
          let k = Z.to_int (Z.div (Q.num d) (Z.of_int a)) in
          let yl, yh = (match idx with Some f -> f y | None -> interval bounds y) in
          let yl = Z.cdiv (Q.num yl) (Q.den yl) and yh = Z.fdiv (Q.num yh) (Q.den yh) in
          let sp = table s in
          if Z.sign yl < 0 || Z.geq (Z.add yh (Z.of_int (k * a))) (Z.of_int (Array.length sp)) then (p, acc) else begin
            ignore base;
            let mn = ref None and mx = ref None in
            for yv = Z.to_int yl to Z.to_int yh do
              let w = Z.sub sp.(yv + k * a) sp.(yv) in
              mn := Some (match !mn with None -> w | Some m -> Z.min m w);
              mx := Some (match !mx with None -> w | Some m -> Z.max m w)
            done;
            let wl = Q.of_bigint (Option.get !mn) and wh = Q.of_bigint (Option.get !mx) in
            let lo, hi = if Q.sign c >= 0 then (Q.mul c wl, Q.mul c wh) else (Q.mul c wh, Q.mul c wl) in
            windows (List.filter (fun (m, _) -> m <> m1 && m <> m2) p) ((lo, hi) :: acc)
          end
        end in
  let p, wins = windows p [] in
  let rest, gs = groups p wins in
  let lo, hi = interval_terms ?idx bounds rest in
  List.fold_left (fun (lo, hi) (a, b) -> (Q.add lo a, Q.add hi b)) (lo, hi) gs
and interval_terms ?idx (bounds : string -> Z.t * Z.t) (p : poly) : Q.t * Q.t =
  List.fold_left (fun (lo, hi) (m, c) ->
      let ml, mh = List.fold_left (fun (l, h) (a, k) ->
          let al, ah = atom_interval ?idx bounds a in
          let pl, ph = ipow (al, ah) k in
          imul (l, h) (pl, ph)) (Q.one, Q.one) m in
      let tl, th = if Q.sign c >= 0 then (Q.mul c ml, Q.mul c mh) else (Q.mul c mh, Q.mul c ml) in
      (Q.add lo tl, Q.add hi th)) (Q.zero, Q.zero) p
and imul (a, b) (c, d) =
  let xs = [ Q.mul a c; Q.mul a d; Q.mul b c; Q.mul b d ] in
  (List.fold_left Q.min (List.hd xs) xs, List.fold_left Q.max (List.hd xs) xs)
and ipow i k = let r = ref (Q.one, Q.one) in for _ = 1 to k do r := imul !r i done; !r
and atom_interval ?idx bounds = function
  | Sym v -> let l, h = bounds v in (Q.of_bigint l, Q.of_bigint h)
  | Floor (p, q) -> let l, h = (match idx with Some f -> f p | None -> interval bounds p) in
      (Q.of_bigint (Z.fdiv (Q.num l) (Z.mul (Q.den l) q)), Q.of_bigint (Z.fdiv (Q.num h) (Z.mul (Q.den h) q)))
  | Tab (t, i) ->
      let l, h = (match idx with Some f -> f i | None -> interval bounds i) in
      let l = Z.cdiv (Q.num l) (Q.den l) and h = Z.fdiv (Q.num h) (Q.den h) in
      let tb = table t in
      if Z.sign l < 0 || Z.geq h (Z.of_int (Array.length tb)) then
        unsupported "table %s read over %s..%s outside its %d entries" t (Z.to_string l) (Z.to_string h) (Array.length tb);
      let mn = ref tb.(Z.to_int l) and mx = ref tb.(Z.to_int l) in
      for x = Z.to_int l to Z.to_int h do
        mn := Z.min !mn tb.(x); mx := Z.max !mx tb.(x) done;
      (Q.of_bigint !mn, Q.of_bigint !mx)

