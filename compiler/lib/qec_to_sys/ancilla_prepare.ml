(* Fixed-latency preparation batches. Reuse the complete-item bandwidth rule
   already used for decoder batches, with one physical qubit per item. *)
open Gexpr
open Sys_ast

let capacity ~qubits_per_us ~latency_ns =
  match Decode_batch.rounds_per_job ~bits_per_us:qubits_per_us ~latency_ns ~checks:1 with
  | Ok n -> Ok n
  | Error _ ->
      Error
        (Printf.sprintf
           "ancilla preparation: %d qubits/us over %d ns cannot prepare one qubit, or the bandwidth-time \
            product overflows"
           qubits_per_us latency_ns)

let present count = Sub (Lit 1, Sub (Lit 1, count))
let jobs count limit = fold (Add (present count, Div (Sub (count, Lit 1), Lit limit)))
let size count limit binder = Sub (Lit limit, Sub (Lit limit, Sub (count, Mul (Var binder, Lit limit))))
let whole base count = site_block RAncPatch base count

let make ~count ~base ~at ~limit ~latency_ns ~binder =
  if limit <= 0 || latency_ns <= 0 then invalid_arg "nonpositive preparation batch capacity/latency";
  if List.exists (mention_test binder) [ count; base; at ] then
    invalid_arg "preparation batch binder captures an input";
  let amount = size count limit binder in
  let first = Add (base, Mul (Var binder, Lit limit)) in
  let site =
    { sreg = RAncPatch; sidx = first; shi = Some (Sub (Add (first, amount), Lit 1)); spauli = None }
  in
  ForRange
    (binder, Lit 0, jobs count limit, Lit latency_ns, Op (mk (RequestAncilla amount) ~at ~sites:[ site ]))

(* Recognize by complete structure, not a generated name. This loop partitions
   one contiguous allocation; its lexical end is not the end of that allocation's
   lifetime. Group it before the release pass recurses into ordinary loops. *)
let allocation = function
  | ForRange
      ( binder,
        Lit 0,
        batches,
        Lit latency_ns,
        Op
          ({
             kind = RequestAncilla (Sub (Lit limit, Sub (Lit same, Sub (count, _))));
             at;
             sites = [ site ];
             _;
           } as op) )
    when limit > 0 && same = limit && latency_ns > 0 -> (
      (* The existing caller/loop relocation wraps both endpoints in the same
         addition. Peel only matching, binder-independent translations. *)
      let rec translations shift site =
        match (site.sidx, site.shi) with
        | Add (a, first), Some (Add (b, last)) when a = b && not (mention_test binder a) ->
            translations (Add (shift, a)) { site with sidx = first; shi = Some last }
        | _ -> (shift, site)
      in
      let shift, site = translations (Lit 0) site in
      match site.sidx with
      | Add (base, _) when not (List.exists (mention_test binder) [ count; base; at ]) ->
          let expected = make ~count ~base ~at ~limit ~latency_ns ~binder in
          let local = ForRange (binder, Lit 0, batches, Lit latency_ns, Op { op with sites = [ site ] }) in
          if expected = local then Some (fold (present count), count, whole (fold (Add (shift, base))) count)
          else None
      | _ -> None)
  | _ -> None
