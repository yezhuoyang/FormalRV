(* The success hierarchy of a paper, one change per row: the paper's estimate; its own locations, rates and
   factors in this bound's form; the proved source success in place of its factors; less the synthesis error; the
   .qppm's logical measurements and states in place of its counted locations; then idle locations over each row's
   runtime (the rows of Expected_attempts). *)

open Walk_costs
open Report_files

(* A row that rests on the source success is established when that success
   is proved, and conditional on the paper's own value when it is not. *)
let proved_or_conditional (rates : Shot_count.rates) fields =
  match rates.assumed_source with
  | None -> ("status", text "ESTABLISHED") :: fields
  | Some why -> ("status", text "CONDITIONAL") :: ("conditional_on", text why) :: fields

(* The paper's own account, from its `.success` file: the Λ of its idle and of its other locations, the product
   of its factors, and the time it gives an attempt. *)
type account = { idle : Q.t; other : Q.t; factor : Q.t option; attempt_ns : Q.t option }

let account (model : Runtime_spec.success_model option) =
  match model with
  | None -> { idle = Q.zero; other = Q.zero; factor = None; attempt_ns = None }
  | Some m ->
      let lambda (l : Runtime_spec.located) = Q.mul l.count (Q.div l.rate (Q.sub Q.one l.rate)) in
      let nothing_stated = m.idle = None && m.locations = [] && m.factors = [] in
      let value (c : Runtime_spec.cited) = c.value in
      {
        idle = Option.fold ~none:Q.zero ~some:lambda m.idle;
        other = List.fold_left (fun total l -> Q.add total (lambda l)) Q.zero m.locations;
        factor =
          (if nothing_stated then None
           else Some (List.fold_left (fun product f -> Q.mul product (value f)) Q.one m.factors));
        attempt_ns = Option.map value m.attempt_ns;
      }

(* ---- each row's Λ by source, so every gap can be traced to the locations that open it ---- *)

let term kind lambda = `Assoc [ ("kind", text kind); ("lambda", `Float (Q.to_float lambda)) ]
let positive kind lambda = if Q.sign lambda > 0 then [ term kind lambda ] else []

let counted_terms rates exposure =
  List.map
    (fun (label, n, rate) -> term (".qppm " ^ label) (Q.mul (Q.of_bigint n) (Q.div rate (Q.sub Q.one rate))))
    (Shot_count.terms rates exposure)

(* ---- the rows ---- *)

(* the paper's own formula, recomputed from its stated inputs; refused when it does not give the reported value *)
let recomputed ~stem ~attempts (model : Runtime_spec.success_model) (reported : Runtime_spec.cited) =
  let raw, printed = Runtime_spec.paper_success model in
  if not (Q.equal printed reported.value) then
    refuse
      (Printf.sprintf "%s: the paper's formula gives %s (%.9g before its rounding), not its reported %s" stem
         (Q.to_string printed) raw (Q.to_string reported.value));
  [ ("reproduced_exactly", `Bool true); ("before_the_paper_rounding", `Float raw) ]
  @ (("status", text "ESTABLISHED") :: attempts ~lambda:Q.zero ~bound:printed)

let synthesis_rule (rates : Shot_count.rates) ~requests =
  match rates.per_request_error with
  | None -> []
  | Some error ->
      let rule =
        Printf.sprintf
          "%s per synthesized rotation request (CliffordTSpec.ctEps_le) times the .qppm's %s requests at the \
           point"
          (Q.to_string error) (Z.to_string requests)
      in
      [ ("synthesis_error_rule", text rule) ]

(** The rows. [rates] are the paper's at this point; [exposure] the .qppm's counts, without block rounds. *)
let rows ~stem ~(rates : Shot_count.rates) ~requests ~exposure (model : Runtime_spec.success_model option) =
  let paper = account model in
  let attempts ~lambda ~bound = Shot_count.attempts_fields ?attempt_ns:paper.attempt_ns ~lambda ~bound () in
  let row id change fields = `Assoc (("row", text id) :: ("change", text change) :: fields) in
  let stated fields = ("status", text "ESTABLISHED") :: fields in
  let not_stated = [ ("status", text "NOT_STATED") ] in
  let ours = proved_or_conditional rates in
  let with_terms terms fields = ("lambda_terms", `List terms) :: fields in
  let idle_terms = positive "paper's idle exposure" paper.idle in
  let paper_terms = idle_terms @ positive "paper's other locations" paper.other in
  let paper_lambda = Q.add paper.idle paper.other in
  [
    row "paper" "the paper's estimate"
      (match model with
      | Some { reported = Some reported; _ } -> stated (attempts ~lambda:Q.zero ~bound:reported.value)
      | _ -> not_stated);
    row "paper_formula" "the paper's own formula, recomputed from its stated inputs"
      (match model with
      | Some ({ reported = Some reported; _ } as model) -> recomputed ~stem ~attempts model reported
      | _ -> not_stated);
    row "authors" "the paper's locations, rates and factors, in this bound's form"
      (match paper.factor with
      | Some factor -> with_terms paper_terms (stated (attempts ~lambda:paper_lambda ~bound:factor))
      | None -> not_stated);
    row "source"
      (match rates.assumed_source with
      | None -> "the proved source success, for the paper's factors"
      | Some _ -> "the paper's own source success (not proved), for the paper's factors")
      (with_terms paper_terms (ours (attempts ~lambda:paper_lambda ~bound:rates.source_success)));
    row "synthesis" "less the synthesis (approximation) error"
      (with_terms paper_terms
         (ours
            ((("synthesis_error", text (Q.to_string rates.synthesis_error)) :: synthesis_rule rates ~requests)
            @ attempts ~lambda:paper_lambda ~bound:rates.bound)));
    row "qppm_counts" "the .qppm's logical measurements and states, for the paper's counted locations"
      (with_terms
         (idle_terms @ counted_terms rates exposure)
         (ours (attempts ~lambda:(Q.add paper.idle (Shot_count.budget rates exposure)) ~bound:rates.bound)));
  ]
