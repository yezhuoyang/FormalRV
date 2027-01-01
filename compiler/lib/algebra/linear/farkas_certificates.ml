(* Linear forms, certificates: a simplex answer whose multipliers are checked, and the points that refute. *)

open Linear_facts

(* Certificates.
   A simplex answer is not trusted: its multipliers are read off the final basis, scaled to
   integers (c > 0, l_j >= 0), and `c*f - sum l_j*g_j` is recomputed here with integers; the
   answer is yes only if every coefficient and the constant are nonnegative.  So a yes of
   `farkas` rests on `leaf_holds` (and on the facts), not on the pivoting above it.
   SYSC_CERT_OUT=path: each distinct certificate is also written as a Lean term for
   `FormalRV.Compile.SysPasses.Certificate.checkLeaf` (at most SYSC_CERT_MAX, default 2000). *)
let leaves_checked = ref 0
let leaves_rejected = ref 0

let leaf_holds (gs : form array) (f : form) (c : Z.t) (lams : Z.t array) : bool =
  Z.sign c > 0
  && Array.for_all (fun l -> Z.sign l >= 0) lams
  && begin
       let acc : (string option, Z.t) Hashtbl.t = Hashtbl.create 16 in
       let add k v =
         Hashtbl.replace acc k (Z.add v (Option.value ~default:Z.zero (Hashtbl.find_opt acc k)))
       in
       let add_form scale ((t, k) : form) =
         add None (Z.mul scale (Z.of_int k));
         List.iter (fun (a, x) -> add (Some a) (Z.mul scale (Z.of_int x))) t
       in
       add_form c f;
       Array.iteri (fun j g -> if Z.sign lams.(j) <> 0 then add_form (Z.neg lams.(j)) g) gs;
       Hashtbl.fold (fun _ v ok -> ok && Z.sign v >= 0) acc true
     end

let cert_out : out_channel option Lazy.t = lazy (Option.map open_out_bin (Sys.getenv_opt "SYSC_CERT_OUT"))
let cert_max = lazy (match Sys.getenv_opt "SYSC_CERT_MAX" with Some n -> int_of_string n | None -> 2000)
let cert_seen : (string, unit) Hashtbl.t = Hashtbl.create 1024

let export_leaf (gs : form array) (f : form) (c : Z.t) (lams : Z.t array) : unit =
  match Lazy.force cert_out with
  | None -> ()
  | Some oc when Hashtbl.length cert_seen < Lazy.force cert_max ->
      (* only the facts with a nonzero multiplier; atoms numbered in order of appearance *)
      let used = List.filter (fun j -> Z.sign lams.(j) <> 0) (List.init (Array.length gs) Fun.id) in
      let ids = Hashtbl.create 16 in
      let id a =
        match Hashtbl.find_opt ids a with
        | Some i -> i
        | None ->
            let i = Hashtbl.length ids in
            Hashtbl.replace ids a i;
            i
      in
      let poly ((t, k) : form) =
        "["
        ^ String.concat ", "
            ((if k = 0 then [] else [ Printf.sprintf "([], %d)" k ])
            @ List.filter_map
                (fun (a, x) -> if x = 0 then None else Some (Printf.sprintf "([%d], %d)" (id a) x))
                t)
        ^ "]"
      in
      let goal = poly f in
      let facts = String.concat ", " (List.map (fun j -> poly gs.(j)) used) in
      let lam = String.concat ", " (List.map (fun j -> Z.to_string lams.(j)) used) in
      let text =
        Printf.sprintf "example : checkLeaf [%s] %s ⟨%s, [%s]⟩ = true := by decide" facts goal (Z.to_string c)
          lam
      in
      if not (Hashtbl.mem cert_seen text) then begin
        Hashtbl.replace cert_seen text ();
        output_string oc text;
        output_char oc (Char.chr 10);
        flush oc
      end
  | Some _ -> ()

(* Refuting points.
   A simplex run that ends with no certificate ends with a point: a value y0 >= 0 for the
   constant and a value >= 0 for every atom, at which every fact is >= 0 and the form is < 0
   (the dual of the linear problem, read off the final tableau).  A form is evaluated at a point
   homogeneously: its constant counts y0 times, an atom its value, and an atom the point does not
   name 0 (a value an atom may take: the point with it is still a point, and the question's own
   form and facts are evaluated each time, whatever atoms they name).  Where a point refutes
   there is no certificate: c*f = sum l_j*g_j + r with c > 0, l_j >= 0 and r of nonnegative
   coefficients and constant would make c*f, and so f, >= 0 at it.  That holds at y0 = 0 too
   (the point is then a direction; r's constant counts 0 and its atoms are >= 0).  So a point
   kept from one run answers "no" for any later form and facts it refutes, and that is the
   simplex's answer, at its end or at its pivot limit.

   What is evaluated.  `farkas gs f` asks the kept points about the list [gs] and the form [f]
   it would hand to the simplex, the same two values: the facts, with whatever lemmas the caller
   added for the form's quotients (`provable_ge`, `product_rule`, Sysc_prove's `ge0` and
   Sysc_keep build that list before they call; nothing is added below `farkas`).  The simplex's
   other rows, an atom and the constant each >= 0, are the points' own: `admit_point` keeps no
   point with a negative value.  So a point is tested on every row a run would have.  The
   arithmetic is exact: rationals over arbitrary-precision integers (zarith's Q), the machine
   integers of a form converted one by one; nothing rounds and nothing overflows.

   What rests on what.  `admit_point` is the only way into `points`, and it keeps a point only
   if no value is negative and the point refutes the problem it came from; `refutes` evaluates
   the question again at every use.  So an answer rests on those two evaluations and not on the
   reading of the tableau.  A point can only answer "no"; a "yes" is a certificate `leaf_holds`
   re-checks.  A mistake in this section could refuse a listing or change one; it
   could not prove anything.

   State.  The points kept are the last `point_limit` found or used, in one pass (`reset`).
   Which ones they are changes how many runs are saved and no answer, and nothing reads them
   but `farkas`.  A point is immutable, built whole before the list holds it; the prover is not
   run in a worker domain in any case (Work_pool: a job computes no normal form).  One side
   effect differs: a point's "no" does not set `farkas_cut`, so
   `by_constant` may record "no certificate at c" where a run cut at its limit would have
   recorded nothing.  The record is true (a refuted question has no certificate, cut or not),
   and what it answers, "no" at a constant below c, is what the simplex answers there, at its
   end or at its limit.

   Why.  The prover's normal forms decide every truncated subtraction by two such questions, of
   which at least one is a "no", and ask them again in every case of a split (GidneyEkera2021,
   L2b's early judgement: 1,617,728 questions, 1,083,560 of them a "no", 1,044,677 answered by
   a kept point; 66 -> 27 s).
   SYSC_POINTS_CHECK=1: every answer of a kept point is asked of the simplex too; a certificate
   there is a bug of this section and stops the run. *)
module Atoms = Map.Make (String)

type point = { at0 : Q.t; at : Q.t Atoms.t }

let value_at (y : point) ((t, c) : form) : Q.t =
  List.fold_left
    (fun acc (a, k) ->
      match Atoms.find_opt a y.at with Some v -> Q.add acc (Q.mul (Q.of_int k) v) | None -> acc)
    (if c = 0 then Q.zero else Q.mul (Q.of_int c) y.at0)
    t

let refutes (y : point) (gs : form list) (f : form) : bool =
  Q.sign (value_at y f) < 0 && List.for_all (fun g -> Q.sign (value_at y g) >= 0) gs

let point_limit = 16
let points : point list ref = ref []

(* simplex runs, and those stopped at the pivot limit; answers a kept point gave; points kept;
   points not admitted (0 unless the reading of a tableau is wrong); answers asked of the
   simplex too (SYSC_POINTS_CHECK) *)
let simplex_runs = ref 0
and simplex_cuts = ref 0

let point_answers = ref 0
and points_kept = ref 0
and points_rejected = ref 0

let point_checks = ref 0
let points_check = lazy (Sys.getenv_opt "SYSC_POINTS_CHECK" = Some "1")

let keep_point (y : point) : unit =
  let rec take n = function x :: rest when n > 0 -> x :: take (n - 1) rest | _ -> [] in
  points := y :: take (point_limit - 1) (List.filter (fun x -> x != y) !points)

(* the only way into `points`: no value negative, and the problem it came from refuted *)
let admit_point (y : point) (gs : form list) (f : form) : bool =
  let ok = Q.sign y.at0 >= 0 && Atoms.for_all (fun _ v -> Q.sign v >= 0) y.at && refutes y gs f in
  if ok then (
    incr points_kept;
    keep_point y)
  else incr points_rejected;
  ok

let refuted (gs : form list) (f : form) : bool =
  match List.find_opt (fun y -> refutes y gs f) !points with
  | Some y ->
      incr point_answers;
      (match !points with x :: _ when x == y -> () | _ -> keep_point y);
      true
  | None -> false

let simplex_stats () : string =
  Printf.sprintf
    "simplex: %d runs (%d cut at the pivot limit), %d answers by a kept point, %d points kept, %d not \
     admitted%s"
    !simplex_runs !simplex_cuts !point_answers !points_kept !points_rejected
    (if !point_checks > 0 then Printf.sprintf ", %d answers asked of the simplex too" !point_checks else "")

(* set when a simplex run stops at its pivot limit (an answer that proves nothing either way) *)
let farkas_cut = ref false

(* the certificate the last successful `farkas` accepted *)
let last_cert : (form array * Z.t * Z.t array) option ref = ref None

let rec farkas (gs : form list) (f : form) : bool =
  if refuted gs f then begin
    if Lazy.force points_check then begin
      incr point_checks;
      if simplex_alone gs f then begin
        prerr_endline
          "[simplex] a kept point refutes a form the simplex certifies (SYSC_POINTS_CHECK): a bug of \
           Sysc_lin's points";
        exit 3
      end
    end;
    false
  end
  else
    match farkas_cert gs f with
    | None -> false
    | Some (gs, c, lams) ->
        if leaf_holds gs f c lams then (
          incr leaves_checked;
          export_leaf gs f c lams;
          last_cert := Some (gs, c, lams);
          true)
        else begin
          incr leaves_rejected;
          Printf.eprintf "[prove] a simplex certificate did not re-check: answer withdrawn\n%!";
          false
        end

(* the simplex alone: no point asked, none kept, `farkas_cut` as it was *)
and simplex_alone (gs : form list) (f : form) : bool =
  let cut = !farkas_cut in
  let r =
    match farkas_cert ~keep:false gs f with Some (gs, c, lams) -> leaf_holds gs f c lams | None -> false
  in
  farkas_cut := cut;
  r

and farkas_cert ?(keep = true) (gs : form list) (f : form) : (form array * Z.t * Z.t array) option =
  if keep then incr simplex_runs;
  let facts = gs in
  let gs = Array.of_list gs in
  let n = Array.length gs in
  let atoms =
    List.sort_uniq compare
      (List.map fst (fst f) @ List.concat_map (fun (t, _) -> List.map fst t) (Array.to_list gs))
  in
  let rows = Array.of_list (None :: List.map (fun a -> Some a) atoms) in
  let m = Array.length rows in
  let coef ((t, c) : form) = function None -> c | Some a -> Option.value ~default:0 (List.assoc_opt a t) in
  (* columns: the multipliers (n), a slack per row (m), an artificial per row (m); the last
     column is the right-hand side *)
  let cols = n + (2 * m) in
  let t = Array.init m (fun _ -> Array.make (cols + 1) Q.zero) in
  let basis = Array.make m 0 in
  Array.iteri
    (fun i r ->
      let b = coef f r in
      let sg = if b < 0 then -1 else 1 in
      Array.iteri (fun j g -> t.(i).(j) <- Q.of_int (sg * coef g r)) gs;
      t.(i).(n + i) <- Q.of_int sg;
      if sg < 0 then (
        t.(i).(n + m + i) <- Q.one;
        basis.(i) <- n + m + i)
      else basis.(i) <- n + i;
      t.(i).(cols) <- Q.of_int (abs b))
    rows;
  (* Bland's rule terminates; the bound only stops a pathological run, and grows with the
     problem (a bound fixed at 400 cuts off certificates of problems with many facts) *)
  let limit = max 400 (4 * (n + m)) in
  let rec iterate k =
    if k > limit then (
      farkas_cut := true;
      if keep then incr simplex_cuts;
      None)
    else
      let arows = List.filter (fun i -> basis.(i) >= n + m) (List.init m Fun.id) in
      if List.for_all (fun i -> Q.sign t.(i).(cols) = 0) arows then begin
        let lam = Array.make n Q.zero in
        Array.iteri (fun i j -> if j < n then lam.(j) <- t.(i).(cols)) basis;
        let c = Array.fold_left (fun a q -> Z.lcm a (Q.den q)) Z.one lam in
        Some (gs, c, Array.map (fun q -> Z.div (Z.mul (Q.num q) c) (Q.den q)) lam)
      end
      else begin
        let reduced j = List.fold_left (fun a i -> Q.add a t.(i).(j)) Q.zero arows in
        (* Bland's rule: the least entering column, then the least leaving basic column *)
        match
          List.find_opt
            (fun j -> (not (Array.mem j basis)) && Q.sign (reduced j) > 0)
            (List.init (n + m) Fun.id)
        with
        | None ->
            (* no certificate.  The dual's value for row i (the constant's row first, then the
             atoms') is minus the sum of row i's slack column over the rows whose artificial is
             still basic: the point *)
            if keep then begin
              let at = ref Atoms.empty in
              Array.iteri
                (fun i r ->
                  match r with
                  | Some a ->
                      let v = Q.neg (reduced (n + i)) in
                      if Q.sign v <> 0 then at := Atoms.add a v !at
                  | None -> ())
                rows;
              ignore (admit_point { at0 = Q.neg (reduced n); at = !at } facts f)
            end;
            None
        | Some j -> (
            let best = ref None in
            for i = 0 to m - 1 do
              if Q.sign t.(i).(j) > 0 then begin
                let r = Q.div t.(i).(cols) t.(i).(j) in
                match !best with
                | Some (i', r')
                  when let c = Q.compare r r' in
                       c > 0 || (c = 0 && basis.(i) > basis.(i')) ->
                    ()
                | _ -> best := Some (i, r)
              end
            done;
            match !best with
            | None -> None
            | Some (r, _) ->
                let pv = t.(r).(j) in
                for c = 0 to cols do
                  t.(r).(c) <- Q.div t.(r).(c) pv
                done;
                for i = 0 to m - 1 do
                  if i <> r && Q.sign t.(i).(j) <> 0 then begin
                    let x = t.(i).(j) in
                    for c = 0 to cols do
                      t.(i).(c) <- Q.sub t.(i).(c) (Q.mul x t.(r).(c))
                    done
                  end
                done;
                basis.(r) <- j;
                iterate (k + 1))
      end
  in
  iterate 0

(* the facts (and lemmas) that share an atom with the form, or with one that does *)
let relevant (fs : form list) (f : form) : form list =
  let mem = Hashtbl.create 16 in
  List.iter (fun (a, _) -> Hashtbl.replace mem a ()) (fst f);
  let touches (t, _) = List.exists (fun (a, _) -> Hashtbl.mem mem a) t in
  List.iter (fun (t, _) -> List.iter (fun (a, _) -> Hashtbl.replace mem a ()) t) (List.filter touches fs);
  List.filter touches fs

(* Necessary for two facts: a certificate f - l1 g1 - l2 g2 >= 0 (l1, l2 > 0) cancels an atom f
   holds negatively only with a fact that holds it negatively.  So an atom of f below zero that no
   fact holds below zero ends the search before it starts; it would try every candidate and fail.
   P6 asks `exact`'s question for each truncated subtraction under facts, mostly a presence
   `1 - x` with x an atom no fact names: Pinnacle's pnReverseStep asks 22.3 million of them in
   two hours, at 43 facts each. *)
let can_cancel (fs : form list) ((t, _) : form) : bool =
  List.for_all
    (fun (v, k) ->
      k >= 0 || List.exists (fun ((gt, _) : form) -> List.exists (fun (u, gk) -> gk < 0 && u = v) gt) fs)
    t

(* a fact helps only where it can raise what is negative: an atom with a negative
   coefficient in both, or a negative constant in both *)
let tf_helps ((t, c) : form) ((gt, gc) : form) =
  (c < 0 && gc < 0)
  || List.exists (fun (v, k) -> k < 0 && match List.assoc_opt v gt with Some gk -> gk < 0 | None -> false) t

(* scales that cancel an atom exactly, or 1 *)
let tf_scales ((t, _) : form) (g : form) =
  List.sort_uniq compare
    (1
    :: List.filter_map
         (fun (v, k) ->
           match List.assoc_opt v (fst g) with
           | Some gk when gk <> 0 && k <> 0 && k > 0 = (gk > 0) && k mod gk = 0 -> Some (k / gk)
           | _ -> None)
         t)

(* the candidates of one step from f over the facts gs, in order, each built when it is reached *)
let tf_step (gs : form list) (f : form) : form Seq.t =
  Seq.concat_map
    (fun g ->
      if tf_helps f g then Seq.map (fun l -> fsub f (fscale l g)) (List.to_seq (tf_scales f g)) else Seq.empty)
    (List.to_seq gs)

let two_facts (fs : form list) (f : form) : bool =
  fs <> []
  && ((not !fact_contexts) || can_cancel fs f)
  &&
  let once = Seq.memoize (tf_step fs f) in
  Seq.exists nonneg once || Seq.exists (fun f' -> Seq.exists nonneg (tf_step fs f')) once

(* The two-facts certificates over `added @ old` (= all) that use a fact of `added`: the first fact
   added (one step, or a second over all), or the first old and the second added.  With those over
   `old` alone they are every certificate over all. *)
let two_facts_new (added : form list) (old : form list) (all : form list) (f : form) : bool =
  added <> []
  && ((let first = Seq.memoize (tf_step added f) in
       Seq.exists nonneg first || Seq.exists (fun f' -> Seq.exists nonneg (tf_step all f')) first)
     || Seq.exists (fun f' -> Seq.exists nonneg (tf_step added f')) (tf_step old f))

let reset () =
  leaves_checked := 0;
  leaves_rejected := 0;
  farkas_cut := false;
  last_cert := None;
  points := [];
  simplex_runs := 0;
  simplex_cuts := 0;
  point_answers := 0;
  points_kept := 0;
  points_rejected := 0;
  point_checks := 0
