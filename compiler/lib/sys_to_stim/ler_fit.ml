(* Logical error rates from sampled counts, their extrapolation to the target, and their composition
   into the location bound (docs/design/STIM_LER_EXPORT.md, "What to simulate").

   A point is a memory experiment of r rounds: n shots, k logical failures. Its per-round rate is
   eps = (1 - (1 - 2P)^(1/r)) / 2 with P = k/n (independent flips per round), and its upper bound uses
   the one-sided Clopper-Pearson bound on P at the stated confidence, through the same increasing map.

   Two extrapolations to rates too small to sample:
   - distances: log eps against (d + 1)/2 by least squares at one noise strength, eps(d) = A / Lambda^((d+1)/2);
     an estimate, as in the papers (the conservative variant fits the points' upper bounds);
   - noise strength at the target distance: every rate of the profile scaled by lambda >= 1. With the
     exponent pinned to t = ceil(d_c / 2) (d_c the measured circuit distance),
     eps(1) <= eps(lambda) * lambda^-t whenever g(lambda) = eps(lambda) / lambda^t does not decrease on
     [1, lambda]; leading-order fault counting gives that shape (eps = sum over w >= t of c_w lambda^w)
     but it is a premise, checked on the sampled points and reported when they contradict it.
   Composition: the location bound charges every block-round the worst rate, L_QEC = V * eps; or, by
   context, each volume of a run the rate of its own context (L = sum_k V_k * eps_k, [charge]).

   Input: sinter's CSV (`sinter collect ... --metadata_func auto` on files named `k=v,k=v.stim`), whose
   json_metadata must give `d` and `r` and may give `lam` (noise scale) and `b` (basis). Rows with the
   same metadata and decoder are one point, their shots and failures added (a resume file holds a row
   per batch).

   Entry points: [read_sinter_csv], [clopper_pearson_upper], [per_round], [fit_distance],
   [pinned_bound], [fits], [charge]. *)

exception Fit_error of string

let fail fmt = Printf.ksprintf (fun s -> raise (Fit_error s)) fmt

type point = {
  meta : (string * string) list; (* json_metadata, flat *)
  shots : int;
  errors : int;
  d : int;
  rounds : int;
  lam : float; (* noise scale, 1 when absent *)
}

(* CSV and flat JSON *)

(* the fields of one CSV line: commas outside quotes separate, "" inside quotes is a quote *)
let csv_fields (line : string) : string list =
  let b = Buffer.create 64 and out = ref [] and quoted = ref false in
  let n = String.length line in
  let i = ref 0 in
  while !i < n do
    let c = line.[!i] in
    if !quoted then begin
      if c = '"' && !i + 1 < n && line.[!i + 1] = '"' then (
        Buffer.add_char b '"';
        incr i)
      else if c = '"' then quoted := false
      else Buffer.add_char b c
    end
    else if c = '"' then quoted := true
    else if c = ',' then (
      out := Buffer.contents b :: !out;
      Buffer.clear b)
    else Buffer.add_char b c;
    incr i
  done;
  List.rev (Buffer.contents b :: !out)

(* a flat JSON object of string, number or boolean values *)
let flat_json (s : string) : (string * string) list =
  let s = String.trim s in
  let n = String.length s in
  if n < 2 || s.[0] <> '{' || s.[n - 1] <> '}' then fail "json_metadata is not an object: %s" s;
  let pos = ref 1 in
  let skip () =
    while !pos < n && (s.[!pos] = ' ' || s.[!pos] = '\t') do
      incr pos
    done
  in
  let str () =
    if s.[!pos] <> '"' then fail "expected a string in %s" s;
    incr pos;
    let b = Buffer.create 16 in
    while !pos < n && s.[!pos] <> '"' do
      if s.[!pos] = '\\' && !pos + 1 < n then (
        Buffer.add_char b s.[!pos + 1];
        pos := !pos + 2)
      else (
        Buffer.add_char b s.[!pos];
        incr pos)
    done;
    incr pos;
    Buffer.contents b
  in
  let out = ref [] in
  skip ();
  while !pos < n - 1 do
    skip ();
    let k = str () in
    skip ();
    if s.[!pos] <> ':' then fail "expected ':' in %s" s;
    incr pos;
    skip ();
    let v =
      if s.[!pos] = '"' then str ()
      else begin
        let st = !pos in
        while !pos < n - 1 && s.[!pos] <> ',' && s.[!pos] <> ' ' do
          incr pos
        done;
        String.sub s st (!pos - st)
      end
    in
    out := (k, v) :: !out;
    skip ();
    if !pos < n - 1 && s.[!pos] = ',' then incr pos
  done;
  List.rev !out

let read_sinter_csv (text : string) : point list =
  match List.filter (fun l -> String.trim l <> "") (String.split_on_char '\n' text) with
  | [] -> []
  | header :: rows ->
      let cols = List.map String.trim (csv_fields header) in
      let idx name =
        match List.find_index (( = ) name) cols with
        | Some i -> i
        | None -> fail "the CSV has no column %s" name
      in
      let ishots = idx "shots" and ierr = idx "errors" and imeta = idx "json_metadata" in
      let idec = List.find_index (( = ) "decoder") cols in
      let sums = Hashtbl.create 16 and order = ref [] in
      List.iter
        (fun row ->
          let f = Array.of_list (List.map String.trim (csv_fields row)) in
          let key = (f.(imeta), match idec with Some i -> f.(i) | None -> "") in
          let n = int_of_string f.(ishots) and k = int_of_string f.(ierr) in
          match Hashtbl.find_opt sums key with
          | Some (n0, k0) -> Hashtbl.replace sums key (n0 + n, k0 + k)
          | None ->
              Hashtbl.replace sums key (n, k);
              order := key :: !order)
        rows;
      List.map
        (fun ((m, _) as key) ->
          let shots, errors = Hashtbl.find sums key in
          let meta = flat_json m in
          let num k =
            match List.assoc_opt k meta with
            | Some v -> (
                match int_of_string_opt v with
                | Some x -> x
                | None -> fail "metadata %s = %s is not an integer" k v)
            | None -> fail "metadata has no %s (name the circuit files d=..,r=..)" k
          in
          {
            meta;
            shots;
            errors;
            d = num "d";
            rounds = num "r";
            lam = (match List.assoc_opt "lam" meta with Some v -> float_of_string v | None -> 1.);
          })
        (List.rev !order)

(* Statistics *)

(* P(X <= k) for X ~ Binomial(n, u), summed in log space term by term *)
let binomial_cdf ~n ~k (u : float) : float =
  if u <= 0. then 1.
  else if u >= 1. then if k >= n then 1. else 0.
  else begin
    let lt0 = float n *. log1p (-.u) in
    let ratio = log u -. log1p (-.u) in
    let acc = ref (exp lt0) and lt = ref lt0 in
    for i = 0 to k - 1 do
      lt := !lt +. log (float (n - i)) -. log (float (i + 1)) +. ratio;
      acc := !acc +. exp !lt
    done;
    Float.min 1. !acc
  end

(* the one-sided Clopper-Pearson upper bound on P at confidence [conf]: the u with P(X <= k; n, u) = 1 - conf *)
let clopper_pearson_upper ~n ~k ~(conf : float) : float =
  if n <= 0 then 1.
  else if k >= n then 1.
  else begin
    let alpha = 1. -. conf in
    if k = 0 then 1. -. (alpha ** (1. /. float n))
    else begin
      let lo = ref (float k /. float n) and hi = ref 1. in
      for _ = 1 to 200 do
        let mid = (!lo +. !hi) /. 2. in
        if binomial_cdf ~n ~k mid > alpha then lo := mid else hi := mid
      done;
      !hi
    end
  end

(* per-round rate of a shot failure probability over r rounds *)
let per_round ~rounds (p : float) : float =
  let p = Float.min p 0.5 in
  (1. -. ((1. -. (2. *. p)) ** (1. /. float rounds))) /. 2.

type rated = { pt : point; eps : float; eps_upper : float }

let rate ~conf (p : point) : rated =
  {
    pt = p;
    eps = per_round ~rounds:p.rounds (float p.errors /. float p.shots);
    eps_upper = per_round ~rounds:p.rounds (clopper_pearson_upper ~n:p.shots ~k:p.errors ~conf);
  }

(* Extrapolations *)

type distance_fit = { lambda : float; prefactor : float; used : int; predict : int -> float }

(* least squares of ln y against x = (d + 1)/2 over points with y > 0 *)
let fit_distance (pts : (int * float) list) : distance_fit =
  let pts = List.filter (fun (_, y) -> y > 0.) pts in
  let m = List.length pts in
  if m < 2 then fail "a distance fit needs two points with failures (have %d)" m;
  let xs = List.map (fun (d, _) -> float (d + 1) /. 2.) pts and ys = List.map (fun (_, y) -> log y) pts in
  let mean l = List.fold_left ( +. ) 0. l /. float m in
  let mx = mean xs and my = mean ys in
  let sxy = List.fold_left2 (fun a x y -> a +. ((x -. mx) *. (y -. my))) 0. xs ys in
  let sxx = List.fold_left (fun a x -> a +. ((x -. mx) ** 2.)) 0. xs in
  if sxx = 0. then fail "a distance fit needs two distances";
  let slope = sxy /. sxx in
  let icpt = my -. (slope *. mx) in
  {
    lambda = exp (-.slope);
    prefactor = exp icpt;
    used = m;
    predict = (fun d -> exp (icpt +. (slope *. (float (d + 1) /. 2.))));
  }

type pinned = {
  t : int; (* ceil(d_c / 2) *)
  bound : float; (* min over sampled lambda >= 1 of eps_upper * lambda^-t *)
  from_lambda : float;
  monotone : bool; (* g = eps / lambda^t does not decrease over the sampled lambdas up to from_lambda *)
}

(* [pts]: (lambda, eps, eps_upper) at one distance *)
let pinned_bound ~(circuit_distance : int) (pts : (float * float * float) list) : pinned =
  let t = (circuit_distance + 1) / 2 in
  let pts = List.sort compare (List.filter (fun (l, _, _) -> l >= 1.) pts) in
  if pts = [] then fail "a pinned bound needs a point with lambda >= 1";
  let bound, from_lambda =
    List.fold_left
      (fun (b, bl) (l, _, u) ->
        let v = u *. (l ** -.float t) in
        if v < b then (v, l) else (b, bl))
      (infinity, nan) pts
  in
  (* the premise is needed on [1, lambda] only: points above it (past threshold, saturated) are not checked *)
  let g =
    List.filter_map
      (fun (l, e, _) -> if e > 0. && l <= from_lambda then Some (e /. (l ** float t)) else None)
      pts
  in
  let rec nondecreasing = function
    | a :: (b :: _ as tl) -> a <= b *. (1. +. 1e-9) && nondecreasing tl
    | _ -> true
  in
  { t; bound; from_lambda; monotone = nondecreasing g }

(* Composition by context *)

(* a point's context: its metadata apart from d, r and lam (basis, interval, profile, ...) *)
let context (p : point) : (string * string) list =
  List.sort compare (List.filter (fun (k, _) -> not (List.mem k [ "d"; "r"; "lam" ])) p.meta)

type fitted = { ctx : (string * string) list; at_lam : float; fit : distance_fit; fit_upper : distance_fit }

(* one distance fit per context and noise scale, of the rates and of their upper bounds; a group
   without two distances with failures is left out *)
let fits (rs : rated list) : fitted list =
  let keys = List.sort_uniq compare (List.map (fun r -> (context r.pt, r.pt.lam)) rs) in
  List.filter_map
    (fun (c, lam) ->
      let mine = List.filter (fun r -> context r.pt = c && r.pt.lam = lam) rs in
      match
        ( fit_distance (List.map (fun r -> (r.pt.d, r.eps)) mine),
          fit_distance (List.map (fun r -> (r.pt.d, r.eps_upper)) mine) )
      with
      | f, fu -> Some { ctx = c; at_lam = lam; fit = f; fit_upper = fu }
      | exception Fit_error _ -> None)
    keys

(* A term of the location bound by context: a volume of a run (block-rounds, merged rounds, ...,
   counted in the rounds of the experiment that simulated it) charged the rate of the contexts its
   selector names at the target distance. Several contexts match a selector that leaves a key out (the
   basis, say); the term takes the largest. The rate is the fit of the points' upper bounds; the fit of
   the estimates is reported beside it. *)
type term = { tname : string; volume : float; select : (string * string) list }
type charged = { term : term; from : (string * string) list; rate : float; rate_estimate : float; l : float }

let charge ~target ?(lam = 1.) (fs : fitted list) (t : term) : charged =
  match List.filter (fun f -> f.at_lam = lam && List.for_all (fun kv -> List.mem kv f.ctx) t.select) fs with
  | [] ->
      fail "no fitted context matches %s" (String.concat "," (List.map (fun (k, v) -> k ^ "=" ^ v) t.select))
  | f0 :: rest ->
      let worst =
        List.fold_left
          (fun b f -> if f.fit_upper.predict target > b.fit_upper.predict target then f else b)
          f0 rest
      in
      let rate = worst.fit_upper.predict target in
      { term = t; from = worst.ctx; rate; rate_estimate = worst.fit.predict target; l = t.volume *. rate }
