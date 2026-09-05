"""Preserve and inventory the versions reviewed while other tasks edit the tree."""
import hashlib
import json
from datetime import datetime
from pathlib import Path
import zipfile

OUT = Path(__file__).resolve().parent
REPO = OUT.parents[2]
SNAPSHOT = Path('C:/Users/yezhu/AppData/Local/Temp/FormalRV-CompilationReview2-331e64fce4de44d29015d2941309ef01')
manifest = json.loads((SNAPSHOT/'manifest.json').read_text(encoding='utf-8-sig'))
digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
changes = []
for entry in manifest:
    relative = Path(entry['path'])
    assert digest(SNAPSHOT/relative).lower() == entry['sha256'].lower(), relative
    live = REPO/relative
    sha = digest(live) if live.exists() else None
    if sha is None or sha.lower() != entry['sha256'].lower():
        changes.append({'path': str(relative), 'current_sha256': sha,
                        'snapshot_sha256': entry['sha256']})

(OUT/'reviewed_manifest.json').write_text(json.dumps(manifest, indent=2), encoding='utf-8')
with zipfile.ZipFile(OUT/'reviewed_snapshot.zip', 'w', compression=zipfile.ZIP_DEFLATED) as archive:
    archive.write(SNAPSHOT/'manifest.json', 'manifest.json')
    for entry in manifest:
        relative = Path(entry['path'])
        archive.write(SNAPSHOT/relative, relative.as_posix())

result = {
    'rechecked_at': datetime.now().astimezone().isoformat(),
    'original_snapshot': str(SNAPSHOT),
    'snapshot_file_count': len(manifest),
    'snapshot_archive': 'reviewed_snapshot.zip',
    'snapshot_archive_sha256': digest(OUT/'reviewed_snapshot.zip'),
    'files_changed_since_snapshot': changes,
    'current_checks': {
        'source_to_ppm': '22 byte-identical, 0 differ, 0 refused; see current_progc_check.log',
        'canonical_system_artifacts': 'agent_sys_probe.py and reproduce_channels.py both passed again',
        'cross_gadget_result_probe': 'R1 emits QEC; current R2 refuses Y-state preparation; see current_crosscall.log',
        'recursive_lookup_probe': 'current compiler raises Match_failure in bin/main.ml; see current_lookup.log',
    },
}
(OUT/'recheck_status.json').write_text(json.dumps(result, indent=2), encoding='utf-8')
print(json.dumps({'snapshot_file_count': len(manifest), 'changed_files': len(changes),
                  'archive_bytes': (OUT/'reviewed_snapshot.zip').stat().st_size,
                  'changed_artifacts': [x['path'] for x in changes if x['path'].endswith(('.prog','.qppm','.qec','.sysprog'))]}, indent=2))
