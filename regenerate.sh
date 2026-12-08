#!/usr/bin/env bash
# Regenerate and byte-compare the exact accepted physical proof from public pins.
set -euo pipefail
cd "$(dirname "$0")"
ROOT="$PWD"
bash verify-source.sh
G="$(mktemp -d -t c13-k021-regenerate.XXXXXXXX)"
I=/tmp/k012/c13-inputs
test ! -e "$I" || { echo "Existing $I; refusing to overwrite" >&2; exit 2; }
mkdir -p "$I/c13/data" "$G/out"
trap 'rm -rf -- "$I"; echo "Regeneration workspace retained: $G"' EXIT
fetch_pin() {
  git init -q "$1"
  git -C "$1" remote add origin "$2"
  git -C "$1" fetch -q --depth=1 origin "$3"
  git -C "$1" checkout -q --detach FETCH_HEAD
  test "$(git -C "$1" rev-parse HEAD)" = "$3"
}
fetch_pin "$G/ina" https://github.com/emirhaninan/shannon-capacity-c7.git a710d89afaf32cf1dd85c3b0c7cff556f1f49afb
fetch_pin "$G/bpz" https://github.com/spectra-research/shannon-capacity-lean.git aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65
test "$(git -C "$G/ina" hash-object c13/data/long/CertC13b.lean)" = cdfc1628d92548c3fd696b4b5c705979dc340be0
test "$(git -C "$G/ina" hash-object c13/data/bpz/BaseC13Data.lean)" = 87e9a19ed5426b2400f6abd5ed35286cd871fe15
cp -r "$G/ina/c13/data/bpz" "$G/ina/c13/data/long" "$I/c13/data/"
cp "$G/bpz/ShannonBounds/PortRealisation.lean" "$I/"
for f in BaseC13Data BaseC13Sets CycleC13 CapC13; do
  diff <(grep -v '^import' "$G/bpz/ShannonBounds/$f.lean" | sed -e 's/by native_decide$/by decide +kernel/' -e 's/^  native_decide$/  decide +kernel/' -e 's/^  native_decide +revert$/  decide +kernel +revert/') <(grep -v '^import' "C13/$f.lean")
done
cp generator/*.py generator/Main.lean.in certificate/frozen-candidate.json certificate/class-state.json.zlib "$G/"
(
  cd "$G"
  python3 -I -B recon_prov.py
  CERT=K021 python3 -I -B certstate.py
  python3 -I -B build_tagdag.py
  CERT=K021 python3 -I -B gen_lean_kernel.py out
  python3 -I -B split_base.py out "$ROOT/C13/BaseC13Data.lean"
)
for f in BaseNb NbChk0 NbChk1 NbChk2 NbChk3 NbChk4 NbChk5 NbChk6 NbChk7 Tags Sched FinalData FinalChk0 FinalChk1 FinalChk2 FinalChk3 Final Main; do
  cmp "$G/out/$f.lean" "C13/$f.lean"
  echo "$f.lean regenerated identically"
done
echo "All accepted generated physical proof sources reproduced byte-for-byte."
