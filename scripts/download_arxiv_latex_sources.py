# download_arxiv_latex_sources.py
#
# Downloads arXiv LaTeX/source bundles for the 7-paper FormalRV corpus into Library/.
#
# Usage:
#   python scripts/download_arxiv_latex_sources.py

from pathlib import Path
import gzip
import io
import os
import shutil
import tarfile
import time
import urllib.error
import urllib.request

USE_VERSIONED_IDS = True
DOWNLOAD_ROOT = Path("Library")

PAPERS = [
    {"folder": "CainXu2026",          "arxiv_id": "2603.28627", "versioned_id": "2603.28627v1"},
    {"folder": "GidneyEkera2021",     "arxiv_id": "1905.09749", "versioned_id": "1905.09749v3"},
    {"folder": "Gidney2025",          "arxiv_id": "2505.15917", "versioned_id": "2505.15917v1"},
    {"folder": "Pinnacle_webster-2026","arxiv_id": "2602.11457", "versioned_id": "2602.11457v2"},
    {"folder": "Babbush2026",         "arxiv_id": "2603.28846", "versioned_id": "2603.28846v2"},
    {"folder": "Xu2024",              "arxiv_id": "2308.08648", "versioned_id": "2308.08648v1"},
    {"folder": "Peng2022",            "arxiv_id": "2204.07112", "versioned_id": "2204.07112v1"},
]


def paper_key(paper):
    return paper["versioned_id"] if USE_VERSIONED_IDS else paper["arxiv_id"]


def download_bytes(url, retries=3, timeout=90):
    headers = {"User-Agent": "arxiv-latex-source-downloader/1.0 (research use)"}
    last_error = None
    for attempt in range(1, retries + 1):
        try:
            request = urllib.request.Request(url, headers=headers)
            with urllib.request.urlopen(request, timeout=timeout) as response:
                return response.read()
        except urllib.error.HTTPError as exc:
            last_error = exc
            if exc.code not in {429, 500, 502, 503, 504}:
                raise
        except urllib.error.URLError as exc:
            last_error = exc
        if attempt < retries:
            time.sleep(5 * attempt)
    raise RuntimeError(f"Failed after {retries} attempts: {url}") from last_error


def safe_extract_tar(tar, destination):
    destination = destination.resolve()
    destination.mkdir(parents=True, exist_ok=True)
    for member in tar.getmembers():
        if member.issym() or member.islnk():
            print(f"    skipping link inside archive: {member.name}")
            continue
        target = (destination / member.name).resolve()
        if target != destination and not str(target).startswith(str(destination) + os.sep):
            raise RuntimeError(f"Unsafe path in tar archive: {member.name}")
        tar.extract(member, destination)


def try_extract_tar(blob, destination):
    try:
        with tarfile.open(fileobj=io.BytesIO(blob), mode="r:*") as tar:
            safe_extract_tar(tar, destination)
        return True
    except tarfile.TarError:
        return False


def unpack_arxiv_source(blob, paper_dir):
    source_dir = paper_dir / "source"
    if source_dir.exists():
        shutil.rmtree(source_dir)
    source_dir.mkdir(parents=True)
    (paper_dir / "raw_source.eprint").write_bytes(blob)
    if try_extract_tar(blob, source_dir):
        return "tar/tar.gz source bundle"
    try:
        unzipped = gzip.decompress(blob)
    except OSError:
        fallback_name = "source.tex" if b"\\documentclass" in blob[:4096] else "source.dat"
        (source_dir / fallback_name).write_bytes(blob)
        return f"plain fallback written as {fallback_name}"
    if try_extract_tar(unzipped, source_dir):
        return "gzip-compressed tar source bundle"
    single_name = "source.tex" if b"\\documentclass" in unzipped[:4096] else "source.dat"
    (source_dir / single_name).write_bytes(unzipped)
    return f"single gzipped file written as {single_name}"


def main():
    DOWNLOAD_ROOT.mkdir(parents=True, exist_ok=True)
    for index, paper in enumerate(PAPERS, start=1):
        key = paper_key(paper)
        folder = paper["folder"]
        url = f"https://arxiv.org/e-print/{key}"
        paper_dir = DOWNLOAD_ROOT / folder
        paper_dir.mkdir(parents=True, exist_ok=True)
        print(f"[{index}/{len(PAPERS)}] Downloading {key} -> {paper_dir}")
        try:
            blob = download_bytes(url)
            kind = unpack_arxiv_source(blob, paper_dir)
            print(f"    extracted: {kind}")
        except Exception as exc:
            print(f"    ERROR: {exc}")
        time.sleep(3)
    print(f"\nDone. Sources are under: {DOWNLOAD_ROOT.resolve()}")


if __name__ == "__main__":
    main()
