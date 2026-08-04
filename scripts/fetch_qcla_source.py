#!/usr/bin/env python3
"""Download and safely extract the LaTeX source of the QCLA paper.

The default arXiv identifier is quant-ph/0406142:
"A Logarithmic-Depth Quantum Carry-Lookahead Adder".
"""

from __future__ import annotations

import argparse
import gzip
import io
import sys
import tarfile
from pathlib import Path, PurePosixPath
from urllib.error import HTTPError, URLError
from urllib.parse import quote
from urllib.request import Request, urlopen


DEFAULT_ARXIV_ID = "quant-ph/0406142"
USER_AGENT = "qcla-source-downloader/1.0 (academic source retrieval)"


def download_source(arxiv_id: str, timeout: float) -> bytes:
    """Download the source payload from arXiv's e-print endpoint."""
    encoded_id = quote(arxiv_id.strip(), safe="/")
    url = f"https://arxiv.org/e-print/{encoded_id}"
    request = Request(url, headers={"User-Agent": USER_AGENT})

    try:
        with urlopen(request, timeout=timeout) as response:
            payload = response.read()
    except HTTPError as exc:
        raise RuntimeError(f"arXiv returned HTTP {exc.code}: {exc.reason}") from exc
    except URLError as exc:
        raise RuntimeError(f"Could not reach arXiv: {exc.reason}") from exc

    if not payload:
        raise RuntimeError("arXiv returned an empty source payload")

    prefix = payload[:512].lstrip().lower()
    if prefix.startswith(b"<!doctype html") or prefix.startswith(b"<html"):
        raise RuntimeError("arXiv returned an HTML page instead of source files")
    if prefix.startswith(b"%pdf"):
        raise RuntimeError("arXiv returned a PDF instead of the LaTeX source")

    return payload


def safe_member_path(output_dir: Path, member_name: str) -> Path:
    """Resolve an archive member while rejecting absolute and traversal paths."""
    member = PurePosixPath(member_name)
    if member.is_absolute() or ".." in member.parts:
        raise RuntimeError(f"Unsafe archive path: {member_name!r}")

    destination = output_dir.joinpath(*member.parts)
    output_root = output_dir.resolve()
    resolved_destination = destination.resolve()
    if resolved_destination != output_root and output_root not in resolved_destination.parents:
        raise RuntimeError(f"Archive path escapes output directory: {member_name!r}")
    return destination


def extract_tar(payload: bytes, output_dir: Path) -> int | None:
    """Extract a tar payload safely; return None if it is not a tar archive."""
    try:
        archive = tarfile.open(fileobj=io.BytesIO(payload), mode="r:*")
    except tarfile.ReadError:
        return None

    extracted_files = 0
    with archive:
        for member in archive.getmembers():
            destination = safe_member_path(output_dir, member.name)

            if member.isdir():
                destination.mkdir(parents=True, exist_ok=True)
                continue

            # Source archives should contain ordinary files only. Refusing links
            # and device entries prevents an archive from writing elsewhere.
            if not member.isfile():
                raise RuntimeError(
                    f"Refusing non-regular archive entry: {member.name!r}"
                )

            source = archive.extractfile(member)
            if source is None:
                raise RuntimeError(f"Could not read archive entry: {member.name!r}")

            destination.parent.mkdir(parents=True, exist_ok=True)
            with source, destination.open("wb") as target:
                target.write(source.read())
            extracted_files += 1

    return extracted_files


def extract_source(payload: bytes, output_dir: Path) -> tuple[int, str]:
    """Extract tar/tar.gz source, or save a single compressed/plain TeX file."""
    tar_count = extract_tar(payload, output_dir)
    if tar_count is not None:
        return tar_count, "tar archive"

    if payload.startswith(b"\x1f\x8b"):
        try:
            payload = gzip.decompress(payload)
        except OSError as exc:
            raise RuntimeError("The downloaded gzip payload is invalid") from exc

        # A gzip stream can contain an uncompressed tar archive.
        tar_count = extract_tar(payload, output_dir)
        if tar_count is not None:
            return tar_count, "gzip-compressed tar archive"

        output_file = output_dir / "source.tex"
        output_file.write_bytes(payload)
        return 1, "gzip-compressed single source file"

    output_file = output_dir / "source.tex"
    output_file.write_bytes(payload)
    return 1, "single source file"


def prepare_output_directory(output_dir: Path, overwrite: bool) -> None:
    if output_dir.exists() and not output_dir.is_dir():
        raise RuntimeError(f"Output path exists and is not a directory: {output_dir}")

    if output_dir.exists() and any(output_dir.iterdir()) and not overwrite:
        raise RuntimeError(
            f"Output directory is not empty: {output_dir}. "
            "Use --overwrite to allow replacing files with matching names."
        )

    output_dir.mkdir(parents=True, exist_ok=True)


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Download and extract the QCLA paper's LaTeX source from arXiv."
    )
    parser.add_argument(
        "--arxiv-id",
        default=DEFAULT_ARXIV_ID,
        help=f"arXiv identifier (default: {DEFAULT_ARXIV_ID})",
    )
    parser.add_argument(
        "-o",
        "--output",
        type=Path,
        default=Path("qcla_latex_source"),
        help="output directory (default: qcla_latex_source)",
    )
    parser.add_argument(
        "--timeout",
        type=float,
        default=60.0,
        help="network timeout in seconds (default: 60)",
    )
    parser.add_argument(
        "--overwrite",
        action="store_true",
        help="allow files with matching names to be overwritten",
    )
    return parser.parse_args()


def main() -> int:
    args = parse_args()
    try:
        prepare_output_directory(args.output, args.overwrite)
        payload = download_source(args.arxiv_id, args.timeout)
        file_count, payload_type = extract_source(payload, args.output)
    except RuntimeError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1

    print(
        f"Downloaded {args.arxiv_id} as a {payload_type}; "
        f"wrote {file_count} file(s) to {args.output.resolve()}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
