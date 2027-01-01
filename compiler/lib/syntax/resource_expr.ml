(* The system resource grammar uses the existing natural index AST. In particular powers
   associate to the right, as in QParamQEC.IdxRead and the independent VM. *)
open Gexpr

let bad () = Machine_decl.bad "invalid scalar resource expression"

let parse ?(tables = false) text =
  let normalized = Buffer.create (String.length text) in
  let rec normalize i =
    if i < String.length text then
      if i + 1 < String.length text && String.sub text i 2 = "\xc2\xb7" then (
        Buffer.add_char normalized '*';
        normalize (i + 2))
      else (
        Buffer.add_char normalized text.[i];
        normalize (i + 1))
  in
  normalize 0;
  let text = Buffer.contents normalized in
  let length = String.length text and pos = ref 0 in
  let spaces () =
    while !pos < length && List.mem text.[!pos] [ ' '; '\t'; '\r'; '\n' ] do
      incr pos
    done
  in
  let rec read minimum =
    spaces ();
    if !pos = length then bad ();
    let first = text.[!pos] in
    let left =
      if first = '(' then begin
        incr pos;
        let value = read 0 in
        spaces ();
        if !pos = length || text.[!pos] <> ')' then bad ();
        incr pos;
        value
      end
      else if first >= '0' && first <= '9' then begin
        let start = !pos in
        while !pos < length && text.[!pos] >= '0' && text.[!pos] <= '9' do
          incr pos
        done;
        match int_of_string_opt (String.sub text start (!pos - start)) with
        | Some n when n >= 0 -> Lit n
        | _ -> bad ()
      end
      else if (first >= 'a' && first <= 'z') || (first >= 'A' && first <= 'Z') || first = '_' then begin
        let start = !pos in
        incr pos;
        while
          !pos < length
          &&
          let c = text.[!pos] in
          (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c = '_' || c = '\''
        do
          incr pos
        done;
        let name = String.sub text start (!pos - start) in
        spaces ();
        if tables && !pos < length && text.[!pos] = '[' then begin
          incr pos;
          let index = read 0 in
          spaces ();
          if !pos = length || text.[!pos] <> ']' then bad ();
          incr pos;
          Arr (name, index)
        end
        else if tables && name = "tablemax" && !pos < length && text.[!pos] = '(' then begin
          incr pos;
          spaces ();
          let start = !pos in
          while
            !pos < length
            &&
            let c = text.[!pos] in
            (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c = '_' || c = '\''
          do
            incr pos
          done;
          let array = String.sub text start (!pos - start) in
          if array = "" || (array.[0] >= '0' && array.[0] <= '9') then bad ();
          spaces ();
          if !pos = length || text.[!pos] <> ',' then bad ();
          incr pos;
          let bound = read 0 in
          spaces ();
          if !pos = length || text.[!pos] <> ')' then bad ();
          incr pos;
          TableMax (array, bound)
        end
        else Var name
      end
      else bad ()
    in
    more minimum left
  and more minimum left =
    spaces ();
    if !pos = length then left
    else
      let token = text.[!pos] in
      let priority = match token with '+' | '-' -> 1 | '*' | '/' | '%' -> 2 | '^' -> 3 | _ -> -1 in
      if priority < minimum then left
      else begin
        incr pos;
        let right = read (if token = '^' then priority else priority + 1) in
        let value =
          match token with
          | '+' -> Add (left, right)
          | '-' -> Sub (left, right)
          | '*' -> Mul (left, right)
          | '/' -> Div (left, right)
          | '%' -> Mod (left, right)
          | '^' -> Pow (left, right)
          | _ -> bad ()
        in
        more minimum value
      end
  in
  let result = read 0 in
  spaces ();
  if !pos <> length then bad ();
  result

let rec eval env = function
  | Lit n -> if n < 0 then bad () else n
  | Var name ->
      let n = env name in
      if n < 0 then bad () else n
  | Add (a, b) -> checked_add (eval env a) (eval env b)
  | Sub (a, b) -> max 0 (eval env a - eval env b)
  | Mul (a, b) -> checked_mul (eval env a) (eval env b)
  | Pow (a, b) -> checked_pow (eval env a) (eval env b)
  | Div (a, b) ->
      let x = eval env a and y = eval env b in
      if y = 0 then 0 else x / y
  | Mod (a, b) ->
      let x = eval env a and y = eval env b in
      if y = 0 then x else x mod y
  | Arr _ | TableMax _ | IfLt _ | RecBand _ | Sum _ -> bad ()
