(* The verdict of the round-block check (L2b) on one call of a round helper: the window [b, b + n) it names is one block of
   the helper's code. *)

open Gexpr
open Listing_walk
open Call_scopes
open Held_apart
module S = Sys_ast
module M = Sysc_machine

type t =
  | In_family (* a data block inside a data family's extent *)
  | Aligned_only (* a data block's boundary, in a data register of the helper's code alone *)
  | Held (* one encoded logical-ancilla block the unit holds *)
  | Unproved of string

let unproved (w : window) fmt = Printf.ksprintf (fun m -> Unproved (w.text ^ m)) fmt

(* [lo, lo + c) holds the window, block-aligned *)
let aligned (w : window) ctx (lo : idx) (c : idx) =
  let goals = w.u.env.Block_env.goals in
  Block_goals.congruent goals ctx w.n w.b lo
  && Block_goals.geq goals ctx w.b lo
  && Block_goals.geq goals ctx (Add (lo, c)) (Add (w.b, Lit w.n))

(* a call of a data-register helper of the code named [code]; [data_frame]: the data frame the unit's header prints *)
let data_call ~(code : string) ~(data_frame : idx) (w : window) : t =
  let { u = { env; name; requires; _ } as u; call = { cframes; _ }; n; b; ctx; _ } = w in
  let goals = env.goals in
  let geq = Block_goals.geq goals ctx in
  let families : Data_register.family list =
    if env.families = [] then [ { ty = code; size = n; base = Lit 0; count = Lit 0 } ] else env.families
  in
  let uniform = List.for_all (fun (d : Data_register.family) -> d.ty = code) families in
  let mine = List.filter (fun (d : Data_register.family) -> d.ty = code) families in
  let holds ctx (d : Data_register.family) = aligned w ctx d.base (Mul (d.count, Lit n)) in
  let inside ctx = List.exists (holds ctx) mine in
  (* the data register's end in a layout of this code alone: n times the families' counts *)
  let total =
    List.fold_left (fun acc (d : Data_register.family) -> Add (acc, Mul (d.count, Lit n))) (Lit 0) families
  in
  if List.exists (fun d -> holds ctx d || Data_register.divided_block ~geq ~n b d.base d.count) mine then
    In_family
    (* In a layout of several codes only (there is no aligned-only verdict there, so these attempts can only turn a refusal
     into a proof): the unit's quantified conjuncts at the loops around the call, then the cases of those loops' bounds.  A
     layout of the helper's code alone goes on to the aligned-only verdict unchanged. *)
  else if
    (not uniform)
    &&
    let more = Loop_instances.at_loops u cframes in
    (more <> [] && inside (Block_goals.context goals (w.facts @ more)))
    || Loop_instances.cases_prove cframes (fun case ->
           inside
             (Block_goals.context ~again:true goals
                (w.facts @ case @ Loop_instances.at_loops ~case u cframes)))
  then In_family
  else if uniform && env.families <> [] && geq (Add (b, Lit n)) (Add (total, Lit 1)) then
    unproved w
      " does not name one block: its window [b, b + %d) is proved to end past the data register [0, %s) of \
       the code `%s`"
      n
      (pp (fold total))
      code
  else if
    uniform
    && List.exists
         (fun (d : Data_register.family) ->
           Block_goals.congruent goals ctx n b d.base && (fold d.base = Lit 0 || geq b d.base))
         mine
  then begin
    (* B3: "inside the register" is left to the VM's register bound, which is the width the listing prints.  So the
       aligned-only verdict needs that width tied to the `.qec`: the program header's data width equal to the families'
       total, and the calling unit's own data frame (a gadget's header) proved not to exceed it. *)
    let register = Lazy.force env.register_width in
    if not (Lazy.force env.header_prints_width) then
      unproved w
        " is aligned only, and the listing's program header prints the data width %s, not proved equal to \
         the data register %s of the `.qec` families"
        (pp (fold env.f.S.ftotals.S.t_data))
        (pp register)
    else if
      name <> "program"
      && not (Block_goals.geq goals (Block_goals.context goals requires) register data_frame)
    then
      unproved w
        " is aligned only, and the unit's header prints the data frame %s, not proved within the data \
         register %s of the `.qec` families"
        (pp (fold data_frame))
        (pp register)
    else Aligned_only
  end
  else if uniform then
    unproved w
      " does not name one block: its block argument is not a data block base of the code `%s` (size %d)" code
      n
  else
    unproved w
      " does not name one block: its window [b, b + %d) is not proved to be a block inside a data family of \
       the code `%s` (b = base + k*%d, 0 <= k < count)"
      n code n

(* (a) the declared block requests around the call that hold the window and are complete (reset) by its start *)
let requests_holding (w : window) : request list =
  let { u = { env; requests; batches; _ }; call = { cframes; at; _ }; n; ctx; _ } = w in
  let goals = env.goals in
  let enclosing oframes =
    let shared, _, oown = split cframes oframes in
    oown = [] && List.length shared = List.length oframes
  in
  let holds first count = Block_goals.congruent goals ctx n count (Lit 0) && aligned w ctx first count in
  let complete last = Block_goals.geq goals ctx at (Add (last, Lit env.machine.M.reset_ns)) in
  let whole { bframes; first; count; bat } =
    if enclosing bframes && holds first count && complete bat then Some { rframes = bframes; rat = bat }
    else None
  in
  let batched { around; loop; trips; amount; from; from_at } =
    match loop with
    | Loop (_, v, _, _, per) when enclosing around -> (
        let at_trip k = fold (subst_idx [ (v, Lit k) ] from) in
        match lit_diff (at_trip 1) (at_trip 0) with
        | Some l when l >= 1 -> (
            (* the batches of [r, r + count): trip v requests min(l, count - v*l) at r + v*l *)
            let first = at_trip 0
            and step = Mul (Var v, Lit l) in
            let trips_of count = Add (Sub (Lit 1, Sub (Lit 1, count)), Div (Sub (count, Lit 1), Lit l)) in
            (* count from the trips of a literal loop, else the count the amount names *)
            let named = function
              | Sub (Lit l1, Sub (Lit l2, Sub (c, st))) when l1 = l && l2 = l && Block_goals.same st step ->
                  Some c
              | _ -> None
            in
            let count = match named amount with Some c -> Some c | None -> named (fold amount) in
            match count with
            | Some count
              when Block_goals.same from (Add (first, step))
                   && Block_goals.same trips (trips_of count)
                   && holds first count
                   (* the last batch is reset by the call's start *)
                   && complete (Add (from_at, Mul (Sub (trips, Lit 1), per)))
                   && not (S.declared_step v per) ->
                Some { rframes = around; rat = from_at }
            | _ -> None)
        | _ -> None)
    | _ -> None
  in
  List.filter_map whole requests @ List.filter_map batched batches

(* a call of a logical-ancilla helper of the code named [code] *)
let ancilla_call ~(code : string) (w : window) : t =
  let { u = { env; _ }; call = { callee; args; _ }; n; _ } = w in
  (* a requested patch is a block of the file's code: the language gives every logical-ancilla block that code
     (Expand_env.code_of_family), and the listing prints no other for a `patch` request *)
  if code <> env.code.Code.name then
    unproved w
      " does not name one encoded block the unit holds: the helper's code `%s` is not the code `%s` of the \
       listing's patch requests"
      code env.code.Code.name
  else
    match requests_holding w with
    | [] ->
        unproved w
          " does not name one encoded block the unit holds: no `request_ancilla ... patch` of a range of \
           %d*Q ancillas around the call holds its window [b, b + %d) at a block boundary and is complete by \
           the call's start"
          n n
    | requests ->
        let span = Block_env.span_at env callee args in
        let reasons = List.map (disturbed_by w span) requests in
        if List.mem None reasons then Held
        else
          unproved w
            " does not name one encoded block the unit holds: %s is not proved apart from its window [b, b + \
             %d) in space, nor after the call's end, nor before the block's request"
            (match reasons with Some m :: _ -> m | _ -> "an operation")
            n
