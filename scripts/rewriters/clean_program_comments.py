"""Keep authored program artifacts comment-free; reports belong in Markdown.

All four readers treat # through end of line as a comment. Removing that text
preserves code and indentation. Build caches, scratch runs and third-party
libraries are excluded; --write is required to change files.
"""
import argparse
from pathlib import Path
import subprocess
import os
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
EXTENSIONS = ('.prog', '.qppm', '.qec', '.sysprog')


def without_comments(text):
    lines = []
    for line in text.splitlines(keepends=True):
        if '#' not in line:
            lines.append(line)
            continue
        code = line.split('#', 1)[0].rstrip(' \t\r\n')
        if code.strip():
            ending = '\r\n' if line.endswith('\r\n') else '\n' if line.endswith('\n') else ''
            lines.append(code + ending)
    return ''.join(lines)


def paths():
    command = ['rg', '--files']
    for extension in EXTENSIONS:
        command += ['-g', '*' + extension]
    for excluded in ['tmp/**', 'Library/**', '**/_scratch/**', '**/_build*/**', '**/.lake/**']:
        command += ['-g', '!' + excluded]
    return [ROOT / name for name in subprocess.check_output(command, cwd=ROOT, text=True,
                                                           encoding='utf-8').splitlines()]


def replace_unchanged(path, before, after):
    descriptor, temporary = tempfile.mkstemp(prefix='.comment-cleanup-', dir=path.parent)
    try:
        with os.fdopen(descriptor, 'wb') as stream:
            stream.write(after)
        for attempt in range(6):
            if path.read_bytes() != before:
                raise RuntimeError(f'Concurrent edit: {path}')
            try:
                os.replace(temporary, path)
                return
            except OSError as error:
                if attempt == 5 or error.errno not in (13, 16, 22):
                    raise
                time.sleep(0.05 * 2**attempt)
    finally:
        if os.path.exists(temporary):
            os.unlink(temporary)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    changed = []
    for path in paths():
        before = path.read_bytes()
        text = before.decode('utf-8-sig')
        if '#' not in text:
            continue
        changed.append(path)
        if args.write:
            after = without_comments(text).encode('utf-8')
            if before.startswith(b'\xef\xbb\xbf'):
                after = b'\xef\xbb\xbf' + after
            replace_unchanged(path, before, after)
    print(f'{len(changed)} files ' + ('cleaned' if args.write else 'contain comments'))
    if not args.write:
        for path in changed[:20]:
            print(path.relative_to(ROOT))
    return int(bool(changed) and not args.write)


if __name__ == '__main__':
    raise SystemExit(main())
