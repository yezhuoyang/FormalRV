(* Route validity (F5).  The VM drops a route when an operation that opens, routes or releases one of its qubits
   starts, and a gate needs a route that covers it, completed and not dropped, when it starts.  Operations are placed
   in program order but may start earlier in time than earlier-placed ones, so the shadow of every route of the segment
   is kept, dead or alive: each route records its qubits once (per space and signature), a gate licensed by route r
   raises r's last gate end, and an invalidating operation (route, request, release, magic) starts no earlier than the
   last gate end of every route it may touch - by offset within its signature, and conservatively across signatures, as
   the qubit dependences are.  A gate costs O(1) whatever its route's size. *)

module S = Sys_ast
module M = Sysc_machine
open Dependences

type cells = string * string (* a space and a signature *)

type t = {
  licensing : (string, int) Hashtbl.t (* a qubit's live route *);
  cells : (cells, (int, int list) Hashtbl.t) Hashtbl.t;
  signatures : (int, cells list) Hashtbl.t;
  last_gate : (int, int) Hashtbl.t (* the end of the last gate a route licenses *);
  signature_last : (cells, int) Hashtbl.t;
  space_top : (string, (string * int) list) Hashtbl.t;
  extent : (cells, int * int * bool) Hashtbl.t (* the extent of its routed cells (unbounded when symbolic) *);
  mutable next : int;
}

let create () : t =
  {
    licensing = Hashtbl.create 64;
    cells = Hashtbl.create 8;
    signatures = Hashtbl.create 16;
    last_gate = Hashtbl.create 16;
    signature_last = Hashtbl.create 8;
    space_top = Hashtbl.create 4;
    extent = Hashtbl.create 8;
    next = 0;
  }

let last_gate t r = Option.value ~default:0 (Hashtbl.find_opt t.last_gate r)

let register t r (acc : access list) =
  List.iter
    (fun (x : access) ->
      let key = (x.space, x.sp.Linear_terms.sig_) in
      let lo, hi, unb = Option.value ~default:(max_int, min_int, false) (Hashtbl.find_opt t.extent key) in
      Hashtbl.replace t.extent key
        (match x.sp.Linear_terms.len with
        | Some n -> (min lo x.sp.Linear_terms.lo, max hi (x.sp.Linear_terms.lo + n), unb)
        | None -> (lo, hi, true));
      let cells =
        match Hashtbl.find_opt t.cells key with
        | Some c -> c
        | None ->
            let c = Hashtbl.create 16 in
            Hashtbl.replace t.cells key c;
            c
      in
      (match x.sp.Linear_terms.len with
      | Some n when n <= 4096 ->
          for o = x.sp.Linear_terms.lo to x.sp.Linear_terms.lo + n - 1 do
            Hashtbl.replace cells o (r :: Option.value ~default:[] (Hashtbl.find_opt cells o))
          done
      | _ -> Hashtbl.replace cells min_int (r :: Option.value ~default:[] (Hashtbl.find_opt cells min_int)));
      let sigs = Option.value ~default:[] (Hashtbl.find_opt t.signatures r) in
      if not (List.mem key sigs) then Hashtbl.replace t.signatures r (key :: sigs))
    acc

(* a new route over the qubits [qs], which its accesses [acc] cover *)
let add t qs acc =
  let r = t.next in
  t.next <- r + 1;
  register t r acc;
  List.iter (fun q -> Hashtbl.replace t.licensing (Sysc_syscall.qubit_key q) r) qs

(* the route that licenses a gate on [a] and [b] *)
let license t a b =
  match
    ( Hashtbl.find_opt t.licensing (Sysc_syscall.qubit_key a),
      Hashtbl.find_opt t.licensing (Sysc_syscall.qubit_key b) )
  with
  | Some r, Some r' when r = r' -> Some r
  | _ -> None

(* a gate licensed by route [r] ends at [fin] *)
let credit t r fin =
  if fin > last_gate t r then begin
    Hashtbl.replace t.last_gate r fin;
    List.iter
      (fun ((space, sg) as key) ->
        if fin > Option.value ~default:0 (Hashtbl.find_opt t.signature_last key) then begin
          Hashtbl.replace t.signature_last key fin;
          Hashtbl.replace t.space_top space
            (bump (Option.value ~default:[] (Hashtbl.find_opt t.space_top space)) sg fin)
        end)
      (Option.value ~default:[] (Hashtbl.find_opt t.signatures r))
  end

(* the latest end of a gate licensed by a route this access may touch *)
let bound t (x : access) =
  let space = x.space and sg = x.sp.Linear_terms.sig_ in
  (* with facts, a signature whose routed cells are provably apart from the access is
     skipped; otherwise every other signature of the space counts *)
  let other =
    match x.sp.Linear_terms.len with
    | Some n when n > 0 && (Linear_bounds.has_facts () || Address_separation.has_apart ()) ->
        let alo = x.sp.Linear_terms.lo in
        Hashtbl.fold
          (fun (sp', sg') (lo', hi', unb) m ->
            if sp' <> space || sg' = sg then m
            else
              let e = Option.value ~default:0 (Hashtbl.find_opt t.signature_last (sp', sg')) in
              if e <= m then m
              else if
                (not unb) && lo' < hi'
                && (Address_separation.declared_apart sg alo (alo + n) sg' lo' hi'
                   || Address_separation.separated sg alo (alo + n) sg' lo' hi')
              then m
              else e)
          t.extent 0
    | _ -> other_max (Option.value ~default:[] (Hashtbl.find_opt t.space_top space)) sg
  in
  let whole = Option.value ~default:0 (Hashtbl.find_opt t.signature_last (space, sg)) in
  let same =
    match Hashtbl.find_opt t.cells (space, sg) with
    | None -> 0
    | Some cells -> (
        match x.sp.Linear_terms.len with
        | Some n when n <= 4096 ->
            let m = ref 0 in
            let look o =
              List.iter
                (fun r -> m := max !m (last_gate t r))
                (Option.value ~default:[] (Hashtbl.find_opt cells o))
            in
            for o = x.sp.Linear_terms.lo to x.sp.Linear_terms.lo + n - 1 do
              look o
            done;
            look min_int;
            !m
        | _ -> whole)
  in
  max other same
