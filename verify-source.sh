#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
while IFS=$'\t' read -r sha path; do
  [[ "$sha" =~ ^[0-9a-f]{40}$ ]] || exit 2
  test -f "$path"
  test "$(git hash-object "$path")" = "$sha" || { echo "Source mismatch: $path" >&2; exit 1; }
done < SOURCE_BLOBS.tsv
echo 'a6b09f81b4321fa781f7ce0bced078755bb6b5be783e723b374f1a99851f7abb  certificate/frozen-candidate.json' | sha256sum -c -
echo '7cb14aabc200798300fb1f1dc3f2086cf700e138ef6f489d7c66f238d586a0d5  certificate/class-state.json.zlib' | sha256sum -c -
echo "Exact source blobs and frozen witness hashes verified."
