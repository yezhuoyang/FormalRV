(* Exact accounting of pinned observations. This module does not evaluate a
   program or certify that a counterfactual preserves semantics. A charged-span
   partition and a rescheduled service experiment are distinct evidence kinds. *)

type item = { id : string; label : string; ns : Q.t; note : string }
type step = { item : item; before : Q.t; after : Q.t; gap_percent : float }

let integer s = Q.of_bigint (Z.of_string s)
let of_int n = Q.of_int n
let add = Q.add
let sub = Q.sub
let mul = Q.mul
let sum xs = List.fold_left add Q.zero xs

let decimal s =
  match String.split_on_char '.' s with
  | [ whole ] -> integer whole
  | [ whole; fraction ] when not (String.contains fraction 'e') ->
      let negative = String.length whole > 0 && whole.[0] = '-' in
      let numerator = Z.of_string (whole ^ fraction) in
      let numerator =
        if whole = "-0" && (not (Z.lt numerator Z.zero)) && negative then Z.neg numerator else numerator
      in
      Q.make numerator (Z.pow (Z.of_int 10) (String.length fraction))
  | _ -> invalid_arg "decimal: use a finite ordinary decimal or an integer"

let item ?(note = "") id label ns = { id; label; ns; note }
let scale n x = mul (of_int n) x
let hours ns = Q.to_float (Q.div ns (integer "3600000000000"))
let days ns = hours ns /. 24.

let percent ~denominator value =
  if Q.leq denominator Q.zero then invalid_arg "positive gap denominator required";
  Q.to_float (Q.div (scale 100 value) denominator)

let ordered_spans ~expected_end boundaries =
  (match boundaries with
  | first :: _ when Q.equal first Q.zero -> ()
  | _ -> invalid_arg "interval accounting must start at zero");
  let rec pairs = function
    | a :: (b :: _ as tail) ->
        if Q.lt b a then invalid_arg "interval clocks run backwards";
        sub b a :: pairs tail
    | [ last ] when Q.equal last expected_end -> []
    | _ -> invalid_arg "interval endpoint does not match the observed bound"
  in
  pairs boundaries

let reconcile ~expected items =
  let seen = Hashtbl.create 16 in
  List.iter
    (fun x ->
      if Hashtbl.mem seen x.id then invalid_arg ("duplicate attribution id: " ^ x.id);
      Hashtbl.add seen x.id ())
    items;
  let actual = sum (List.map (fun x -> x.ns) items) in
  if not (Q.equal actual expected) then
    invalid_arg ("unreconciled attribution: " ^ Q.to_string actual ^ " instead of " ^ Q.to_string expected)

let staircase ~baseline ~full items =
  let gap = sub full baseline in
  if Q.leq gap Q.zero then invalid_arg "full runtime must exceed comparison baseline";
  reconcile ~expected:gap items;
  let _, steps =
    List.fold_left
      (fun (before, acc) item ->
        let after = add before item.ns in
        if Q.lt after Q.zero then invalid_arg "negative cumulative runtime";
        (after, { item; before; after; gap_percent = percent ~denominator:gap item.ns } :: acc))
      (baseline, []) items
  in
  List.rev steps

let number x = `Float x

let quantity q =
  `Assoc
    [
      ("exact_ns", `String (Q.to_string q));
      ("seconds", number (Q.to_float (Q.div q (integer "1000000000"))));
      ("hours", number (hours q));
      ("days", number (days q));
    ]

let item_json ~gap x =
  `Assoc
    [
      ("id", `String x.id);
      ("label", `String x.label);
      ("amount", quantity x.ns);
      ("percent_of_gap", number (percent ~denominator:gap x.ns));
      ("note", `String x.note);
    ]

let staircase_json ~id ~title ~kind ~baseline ~full ~notes ~sources items =
  let gap = sub full baseline in
  let steps = staircase ~baseline ~full items in
  `Assoc
    [
      ("id", `String id);
      ("title", `String title);
      ("evidence_kind", `String kind);
      ("baseline", quantity baseline);
      ("full", quantity full);
      ("gap", quantity gap);
      ("denominator", `String "full runtime minus the explicitly identified comparison baseline");
      ("notes", `List (List.map (fun s -> `String s) notes));
      ("sources", `List (List.map (fun s -> `String s) sources));
      ( "steps",
        `List
          (List.map
             (fun s ->
               `Assoc
                 [
                   ("component", item_json ~gap s.item);
                   ("before", quantity s.before);
                   ("after", quantity s.after);
                 ])
             steps) );
    ]

let partition_json ~id ~label ~gap ~expected items =
  reconcile ~expected items;
  `Assoc
    [
      ("id", `String id);
      ("label", `String label);
      ("total", quantity expected);
      ("percent_of_gap", number (percent ~denominator:gap expected));
      ("components", `List (List.map (item_json ~gap) items));
    ]

(* Ordered removals must use successive compiled schedules. Their differences
   telescope, so interactions belong to the selected order rather than being
   counted once for each independent one-at-a-time experiment. *)
let removal_chain ~baseline ~full points =
  if Q.leq (sub full baseline) Q.zero then invalid_arg "positive comparison gap required";
  let _, reversed =
    List.fold_left
      (fun (before, acc) (id, label, after) ->
        if Q.lt after Q.zero then invalid_arg "negative observed runtime";
        (after, item id label (sub before after) :: acc))
      (full, []) points
  in
  let removed = List.rev reversed in
  let remaining = sub (sub full baseline) (sum (List.map (fun x -> x.ns) removed)) in
  let rows =
    removed
    @ [
        item ~note:"Costs left after the selected removals; no further mechanism is inferred." "remaining"
          "Remaining excess over the comparison baseline" remaining;
      ]
  in
  reconcile ~expected:(sub full baseline) rows;
  rows
