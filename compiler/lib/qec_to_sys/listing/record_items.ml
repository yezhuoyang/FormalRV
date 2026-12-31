(* The measurement records of a listing: bands, families and loops of them, and rewriting each item. *)

open Gexpr
module S = Sys_ast
open Helper_check

type rband = { reg : string; lo : idx; len : idx; time : idx option; origin : string }

type ritem = RB of rband | RF of rfam
and rfam = { fv : string; flo : idx; fhi : idx; fper : idx option; fbody : ritem list }

let band_text (b : rband) = Printf.sprintf "%s[%s +%s]" b.reg (pp (fold b.lo)) (pp (fold b.len))

let rec item_text = function
  | RB b -> band_text b
  | RF f ->
      Printf.sprintf "for %s in [%s, %s): %s" f.fv (pp f.flo) (pp f.fhi)
        (String.concat ", " (List.map item_text f.fbody))

type records = {
  mutable tiled : int; (* decode bands tiled exactly by writes *)
  mutable order_proved : int;
  mutable order_open : string list (* a decode not proved to start after its writes *);
  mutable untiled : string list (* a decode band no chain of writes covers *);
  mutable undecoded : string list (* syndrome bits written and read by no decode *);
  mutable open_units : string list (* units whose leftover goes to their callers *);
  mutable masked_units : string list (* units matched with 0/1-trip writes taken as present *);
  mutable unmatched_units : string list (* units whose own decodes and writes stay unmatched *);
}

(* When set, a write under a loop of at most one trip counts as written.  A family extraction
   skips the members its mask excludes, and its decode still reads the whole declared band:
   the slots of excluded members are decoded and never written.  A unit that does not match
   exactly is matched again this way, and reported. *)
let masked_slots = ref false

let rec map_item ?time (f : idx -> idx) (i : ritem) : ritem =
  let ft = match time with Some g -> g | None -> f in
  match i with
  | RB b -> RB { b with lo = f b.lo; len = f b.len; time = Option.map ft b.time }
  | RF fm ->
      RF
        {
          fm with
          flo = f fm.flo;
          fhi = f fm.fhi;
          fper = Option.map f fm.fper;
          fbody = List.map (map_item ?time f) fm.fbody;
        }

let rec has_syndrome = function RB b -> b.reg = "syndrome" | RF f -> List.exists has_syndrome f.fbody
let binder_counter = ref 0

let fresh_binder () =
  incr binder_counter;
  Printf.sprintf "rv_l3_%d" !binder_counter

(* `len * |lo - at|` is zero: the band starts at `at` or is empty. *)
(* A valuation that separates two indices refutes their identity, so the prover need not be
   asked (it proves only identities true at every valuation; L3 asks it with no facts).  Two
   fixed valuations, each variable a value in 1..997 drawn from its name; an index that reads
   a table, divides by zero there or overflows is not evaluated. *)
let refuted (test : (idx -> int) -> bool) (es : idx list) : bool =
  let rec tables (e : idx) =
    match e with
    | Arr _ | TableMax _ | IfLt _ | RecBand _ -> true
    | Lit _ | Var _ -> false
    | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> tables a || tables b
    | Sum (_, n, b) -> tables n || tables b
  in
  (not (List.exists tables es))
  && List.exists
       (fun seed ->
         let env x = 1 + (Hashtbl.hash (x, seed) mod 997) in
         try test (Sysc_prove.eval_bounded env) with _ -> false)
       [ 1; 2 ]

(* A comparison of two indices that read 0/1 indicators `1 - y` (a presence, a block-boundary
   crossing `(x + 1)/B - x/B`, a level `1 - (s - 1)`): at every valuation each indicator is 0 or
   1, so the comparison holds when it holds with each indicator replaced by 0 and by 1, the same
   value on both sides (at most 3 indicators, 8 cases).  A case a valuation refutes ends the
   attempt without the prover. *)
let indicators (es : idx list) : idx list =
  let acc = ref [] in
  let rec go (e : idx) =
    match e with
    | Sub (Lit 1, y) when match y with Lit _ -> false | _ -> true ->
        if not (List.mem e !acc) then acc := e :: !acc
    | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) ->
        go a;
        go b
    | _ -> ()
  in
  List.iter (fun e -> go (fold e)) es;
  List.rev !acc

let rec put_indicators (assign : (idx * int) list) (e : idx) : idx =
  match List.assoc_opt e assign with
  | Some c -> Lit c
  | None -> (
      match e with
      | Add (a, b) -> Add (put_indicators assign a, put_indicators assign b)
      | Sub (a, b) -> Sub (put_indicators assign a, put_indicators assign b)
      | Mul (a, b) -> Mul (put_indicators assign a, put_indicators assign b)
      | Div (a, b) -> Div (put_indicators assign a, put_indicators assign b)
      | Mod (a, b) -> Mod (put_indicators assign a, put_indicators assign b)
      | Pow (a, b) -> Pow (put_indicators assign a, put_indicators assign b)
      | e -> e)

(* a = b (`Eq) or a >= b (`Ge), proved directly or by cases on the indicators *)
let by_cases (rel : [ `Eq | `Ge ]) (a : idx) (b : idx) : bool =
  let prove a b = match rel with `Eq -> Sysc_prove.equal a b | `Ge -> Sysc_prove.geq a b in
  let fails ev x y = match rel with `Eq -> ev x <> ev y | `Ge -> ev x < ev y in
  prove a b
  ||
  let fa = fold a and fb = fold b in
  let inds = indicators [ fa; fb ] in
  let k = List.length inds in
  k > 0 && k <= 3
  &&
  let cases =
    List.init (1 lsl k) (fun mask ->
        let assign = List.mapi (fun i ind -> (ind, (mask lsr i) land 1)) inds in
        (fold (put_indicators assign fa), fold (put_indicators assign fb)))
  in
  (not (List.exists (fun (x, y) -> refuted (fun ev -> fails ev x y) [ x; y ]) cases))
  && List.for_all (fun (x, y) -> prove x y) cases

(* A body's times shifted by k (its operations' and calls' starts; a loop's trips are placed
   from the loop's start, so its body's times shift with it). *)
let rec shift_times (k : idx) (p : S.prog) : S.prog =
  match p with
  | S.Skip -> S.Skip
  | S.Seq (a, b) -> S.Seq (shift_times k a, shift_times k b)
  | S.Op o -> S.Op { o with S.at = fold (Add (o.S.at, k)) }
  | S.ForRange (v, lo, hi, per, b) -> S.ForRange (v, lo, hi, per, shift_times k b)
  | S.Guard (bs, b) -> S.Guard (bs, shift_times k b)
  | S.GuardNot (bs, b) -> S.GuardNot (bs, shift_times k b)
  | S.Case (sel, arms) -> S.Case (sel, List.map (fun (j, b) -> (j, shift_times k b)) arms)
  | S.Call (n, args, at) -> S.Call (n, args, fold (Add (at, k)))

(* Loops of at most 4 literal trips written out: trip i is the body at v := i, its times
   shifted by (i - lo) periods (`flatten`'s reading of a loop). *)
let rec unroll_small (p : S.prog) : S.prog =
  match p with
  | S.Seq (a, b) -> S.Seq (unroll_small a, unroll_small b)
  | S.ForRange (v, lo, hi, per, b) when not (S.declared_step v per) -> (
      let b = unroll_small b in
      match (fold lo, fold hi) with
      | Lit l, Lit h when h - l <= 4 ->
          if h <= l then S.Skip
          else
            List.fold_left
              (fun acc i ->
                let trip =
                  shift_times
                    (fold (Mul (Lit (i - l), per)))
                    (S.map_indices (fun e -> fold (subst_idx [ (v, Lit i) ] e)) b)
                in
                match acc with S.Skip -> trip | _ -> S.Seq (acc, trip))
              S.Skip
              (List.init (h - l) (fun j -> l + j))
      | _ -> S.ForRange (v, lo, hi, per, b))
  | S.ForRange (v, lo, hi, per, b) -> S.ForRange (v, lo, hi, per, unroll_small b)
  | S.Guard (bs, b) -> S.Guard (bs, unroll_small b)
  | S.GuardNot (bs, b) -> S.GuardNot (bs, unroll_small b)
  | S.Case (sel, arms) -> S.Case (sel, List.map (fun (j, b) -> (j, unroll_small b)) arms)
  | p -> p

let starts_at (b : rband) (at : idx) : bool =
  (* refuted at a valuation where b starts elsewhere and is not empty *)
  (not
     (refuted
        (fun ev -> ev b.lo <> ev at && match fold b.len with Lit _ -> true | l -> ev l <> 0)
        [ b.lo; at; b.len ]))
  && (by_cases `Eq b.lo at
     ||
     match fold b.len with
     | Lit _ -> false
     | _ -> Sysc_prove.equal (Mul (b.len, Add (Sub (b.lo, at), Sub (at, b.lo)))) (Lit 0))

let canon (e : idx) : string = Polynomial_forms.canon_key (fold e)

(* Match the decode items of a scope against its write items; what is left of each. *)
(* SYSC_PROFILE=1: time inside L3's matching, by step (printed after the check) *)
let l3_clock : (string, float) Hashtbl.t = Hashtbl.create 8

let l3t (what : string) (f : unit -> 'a) : 'a =
  if Sys.getenv_opt "SYSC_PROFILE" <> Some "1" then f ()
  else begin
    let t0 = Unix.gettimeofday () in
    let r = f () in
    Hashtbl.replace l3_clock what
      (Unix.gettimeofday () -. t0 +. Option.value ~default:0.0 (Hashtbl.find_opt l3_clock what));
    r
  end

let reset () =
  masked_slots := false;
  binder_counter := 0;
  Hashtbl.reset l3_clock
