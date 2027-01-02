(* One clause of a `requires` at a concrete point, by enumeration of its quantifiers. *)

open Point_values

(* each with its note: where the clause holds, the point where it fails, why it is not decided *)
type verdict = Holds of string | Fails of string | Unknown of string

let atom_vars (a : Requires.atom) : string list = Sysc_ir.expr_vars a.lhs @ Sysc_ir.expr_vars a.rhs

let rel_holds (r : Requires.rel) a b =
  match r with Lt -> Z.lt a b | Le -> Z.leq a b | Ne -> not (Z.equal a b) | Eq -> Z.equal a b

exception Counter of string

(* The clause at one point of its quantifiers: [Counter] when it is false there.  An alternative that is not decided
   does not matter when another one is true. *)
let at_one_point (point : Point_values.t) (c : Requires.clause) (locals : locals) : unit =
  let value = eval point locals in
  let atom (a : Requires.atom) = rel_holds a.rel (value a.lhs) (value a.rhs) in
  if List.for_all atom c.premise then begin
    let undecided = ref None in
    let true_ a =
      try atom a
      with Undecidable m ->
        if !undecided = None then undecided := Some m;
        false
    in
    if not (List.exists true_ c.disj) then
      match !undecided with
      | Some m -> raise (Undecidable m)
      | None ->
          let false_ (a : Requires.atom) =
            Printf.sprintf "%s %s %s is false"
              (Z.to_string (value a.lhs))
              (Requires.rel_text a.rel)
              (Z.to_string (value a.rhs))
          in
          let where =
            match List.filter (fun (v, _) -> List.mem_assoc v c.qvars) locals with
            | [] -> ""
            | quantified -> "at " ^ show quantified ^ ": "
          in
          raise (Counter (where ^ String.concat " and " (List.map false_ c.disj)))
  end

(* The clause under [locals], at every point of its quantifiers.  [points] counts the points that one way of deciding a
   clause has taken, over all its calls of this function; past the limit of the point the clause is not decided. *)
let verdict (point : Point_values.t) ~(points : int ref) (locals : locals) (c : Requires.clause) : verdict =
  let unknown = ref None and stop = ref false in
  let not_decided m = if !unknown = None then unknown := Some m in
  let rec quantify locals = function
    | [] -> (
        incr points;
        if !points > point.limit then begin
          stop := true;
          not_decided (Printf.sprintf "more than %d points to enumerate" point.limit)
        end
        else try at_one_point point c locals with Undecidable m -> not_decided m)
    | (v, bound) :: rest -> (
        match eval point locals bound with
        | exception Undecidable m -> not_decided m
        | upper ->
            if Z.gt upper (Z.of_int point.limit) then
              not_decided
                (Printf.sprintf
                   "the quantifier over %s < %s has more than %d values: not decided by enumeration" v
                   (Z.to_string upper) point.limit)
            else
              let i = ref 0 in
              while !i < Z.to_int upper && not !stop do
                quantify ((v, Z.of_int !i) :: locals) rest;
                incr i
              done)
  in
  match quantify locals c.qvars with
  | () -> ( match !unknown with Some m -> Unknown m | None -> Holds "")
  | exception Counter m -> Fails m
