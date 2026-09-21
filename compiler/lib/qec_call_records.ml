open Gexpr
open Qec_ast

type t = { endpoint : idx }
let endpoint x = x.endpoint

let instantiate (g : gadget) actuals =
  Result.map (fun bindings ->
    let base = Option.value (List.assoc_opt rec_base_formal bindings) ~default:(Lit 0) in
    let width = fold (subst_idx bindings g.gtotals.t_bits) in
    {endpoint=fold(Add(base,width))})
    (Qec_call_arguments.project_identity g.gformals actuals)
