#!/usr/bin/env bash
# C13 public mathematical supplement: clean Lean replay driver.
# This staging script is inert until the reviewed certificate package is present.
set -euo pipefail
cd "$(dirname "$0")"
for f in certificate/frozen-candidate.json certificate/class-state.json.zlib C13/Main.lean C13/ExactArithmetic.lean C13/ExactEndpoint.lean lake-manifest.json lean-toolchain SOURCE_SHA256SUMS; do
  test -f "$f" || { echo "Reviewed release package incomplete: $f" >&2; exit 2; }
done
sha256sum -c SOURCE_SHA256SUMS
test "$(cat lean-toolchain)" = leanprover/lean4:v4.36.0
echo 'a6b09f81b4321fa781f7ce0bced078755bb6b5be783e723b374f1a99851f7abb  certificate/frozen-candidate.json' | sha256sum -c -
echo '7cb14aabc200798300fb1f1dc3f2086cf700e138ef6f489d7c66f238d586a0d5  certificate/class-state.json.zlib' | sha256sum -c -
if grep -rn --include='*.lean' 'native_decide\|implemented_by\|@\[extern' C13 ShannonBounds CheckedTable.lean Composition.lean Spec.lean; then
  echo 'Forbidden native-computation source construct' >&2
  exit 1
fi
# The ordinary public mathlib dependency cache is permitted. Project proofs
# are compiled from source; no earlier C13 .olean files are restored.
lake exe cache get
lake build C13.ExactEndpoint 2>&1 | tee build.log
lake env lean C13/Main.lean 2>&1 | tee axioms-main.log
lake env lean C13/ExactEndpoint.lean 2>&1 | tee axioms-endpoint.log
python3 - <<'PY'
import json,pathlib,re
expected={"propext","Classical.choice","Quot.sound"}
checks={"axioms-main.log":["C13Cert.independence","C13Cert.c13LowerBound"],
        "axioms-endpoint.log":["C13Cert.strictLowerBound30"]}
out={}
for file,names in checks.items():
    s=pathlib.Path(file).read_text()
    for name in names:
        matches=re.findall(r"'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",s)
        assert matches,name
        for m in matches:
            assert {x.strip() for x in m.split(",")}==expected,(name,m)
        out[name]=sorted(expected)
pathlib.Path("verification-result.json").write_text(json.dumps({
    "scope":"fresh public source build; not independent human or registry certification",
    "candidate_sha256":"a6b09f81b4321fa781f7ce0bced078755bb6b5be783e723b374f1a99851f7abb",
    "strict_lower_bound":"6.302931380183241298659005906785",
    "theorems":out},indent=2)+"\n")
print("C13 exact unconditional kernel theorem passed with standard axioms only.")
PY
