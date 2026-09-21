open Gexpr
open Sys_ast

type bits = Bits
type qubits = Qubits
type _ t =
  | Records : rec_band list * idx -> bits t
  | QubitBlock : site list * idx -> qubits t

let width : type unit. unit t -> idx = function
  | Records(_,n) -> n | QubitBlock(_,n) -> n
let records items =
  Records(items,fold(List.fold_left (fun n b -> Add(n,b.rlen)) (Lit 0) items))
let record_items (Records(items,_)) = items
let qubit_block reg ~base ~count = QubitBlock([site_block reg base count],count)
let qubit_items (QubitBlock(items,_)) = items
let append : type unit. unit t -> unit t -> unit t = fun left right ->
  let n=fold(Add(width left,width right)) in
  match left,right with
  | Records(a,_),Records(b,_) -> Records(a@b,n)
  | QubitBlock(a,_),QubitBlock(b,_) -> QubitBlock(a@b,n)
let exact ~expected ports =
  let normalize e=norm(Add(fold e,Lit 0)) in
  if equal_shared (normalize expected) (normalize(width ports)) then Ok ()
  else Error(Printf.sprintf "expected %s entries, payload has %s"
    (pp expected) (pp(width ports)))

let half_open_width ~lo ~hi =
  match fold(Sub(norm(fold lo),norm(fold hi))) with
  | Lit n when n>0 -> Error "reversed endpoints in half-open port range"
  | _ -> Ok(Sub(hi,lo))
let record_range reg ~lo ~hi =
  match half_open_width ~lo ~hi with
  | Error _ as error -> error
  | Ok count -> Ok(records [{rreg=reg;rbase=lo;rlen=count}])
