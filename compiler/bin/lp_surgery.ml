(* lp_surgery: a thickened hypergraph-surgery window on one block of a canonical lifted-product code (Lp_surgery;
   arXiv:2607.28605v2), its admission certificate and its fault-distance obligations; and the code's canonical
   extractor (Lp_extractor).

   usage: lp_surgery window SEED --name CODE --d D [--pivots a,b,..] --layers M --copies T
                     (--products "Z0 Z1 & X2 & .." | --preset all-z|all-x|pairs-z|pairs-xz|column-z [--column J] [--count N])
                     [--rounds R] [-o OUT.qec]
            builds the window, checks it with the admission certificate (Qec_surgery_certificate) and prints
            the obligations (Lp_surgery.certify) as JSON; with -o writes a `.qec` program whose one gadget
            opens the window on one block, extracts R rounds (default D), decodes and splits
          lp_surgery star SEED --name CODE --d D [--pivots a,b,..] --layers M --copies T --products "Z3*Z0 & X7*Z0 & .." [-o OUT.qec]
            a window over several blocks: each product is a factor on block 0 times a factor on its own further
            block; the same checks, with the system certificate, and the obligations of the whole window
          lp_surgery extractor SEED --name CODE --d D [--pivots a,b,..] [--letter X|Z]
            the canonical extractor of a block (Lp_extractor), for the products of each letter: its figures and
            its certificate, as JSON
          lp_surgery certify SEED --name CODE --d D [--pivots a,b,..] FILE.qec (--part NAME | --systems [--certificate-only])
            the same checks on a part read from FILE, or on every system FILE declares (each with the system
            certificate and the obligations of its whole window) and on FILE's surgery statements (the
            certificate's statement checks); --certificate-only leaves the obligations out (they need the
            symplectic rank of the whole merged code); the code is rebuilt from the seed, not read

   A product is written as letters with canonical labels; `&` separates products. Exit 1 when the certificate
   refuses or an obligation fails. *)
open Formalrv_compile
open Lp_surgery_commands

let () = Refusal.report_uncaught "lp_surgery"

let usage () =
  prerr_endline
    "usage: lp_surgery window|star|extractor|certify SEED --name CODE --d D [--pivots a,b,..] ... (see the \
     header of bin/lp_surgery.ml)";
  exit 2

(* each command answers whether the certificate admits what it looked at and every obligation holds *)
let command = function
  | "window" -> Window_command.run
  | "star" -> Star_command.run
  | "extractor" -> Extractor_command.run
  | "certify" -> Certify_command.run
  | _ -> fun _ -> usage ()

let () =
  match Array.to_list Sys.argv with
  | _ :: name :: seed :: _ as arguments -> (
      match command name (Surgery_request.read ~seed arguments) with
      | true -> ()
      | false -> exit 1
      | exception (Lp_canonical.Refused m | Measured_products.Refused m | Failure m) ->
          prerr_endline ("lp_surgery: " ^ m);
          exit 1)
  | _ -> usage ()
