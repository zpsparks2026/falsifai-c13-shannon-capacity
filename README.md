# Shannon capacity of C13: 522-coordinate lower bound

**Zach Sparks — falsIF.ai**  
December 8, 2026.

The unconditional theorem `C13Cert.c13LowerBound` proves

`Theta(C13) >= 6.302931380183241`.

The exact frozen independent-set construction in dimension 522 yields the strict 30-decimal endpoint `Theta(C13) > 6.302931380183241298659005906785`. The full-precision arithmetic and conditional implication passed a separate Lean kernel check. The additional binding theorem `C13Cert.strictLowerBound30` in [C13/ExactEndpoint.lean](C13/ExactEndpoint.lean) has passed the [public fresh-checkout Lean replay](https://github.com/zpsparks2026/falsifai-c13-shannon-capacity/actions/runs/48023902904), with 18,313 build jobs and exactly the three standard axioms. The strict 30-decimal endpoint is now certified end to end.

The original K021 kernel-only proof completed 4,267 build jobs with exactly `propext`, `Classical.choice`, and `Quot.sound`. The earlier native-computation-dependent proof is superseded by this kernel-only result.

[Formal verification and evidence](FORMAL_VERIFICATION.md) · [Frozen witness](certificate/frozen-candidate.json) · [Source manifest](SOURCE_BLOBS.tsv)

## Reproduce

With Git, Python 3, GNU coreutils, Lean 4.36.0 and Lake:

```sh
bash verify-source.sh
bash regenerate.sh
bash reproduce.sh
```

The regeneration script uses pinned public BPZ and Long data to byte-compare every generated physical proof source. The build checks the actual cycle graph and strict endpoint with no project proof cache. Mathlib's public dependency cache is allowed. See the construction and provenance below.

## The construction
The construction refines the Buys–Polak–Zuiddam (BPZ) C₁₃ construction, using Long's 49-node schedule.

- **Base.** The BPZ base set in C₁₃⁶ is a union of cosets of a 169-element kernel K. It is refined into syndrome classes (`C13/Tags.lean`).
  - Each class is `Pre S`, the preimage of a syndrome list `S`.
  - Independence and separation reduce to finite Δ-translate checks. These use BPZ's `syn_of_conflict`, the new lemma `sepPre` and BPZ's `indepPre`.
- **Schedule** (`C13/Sched.lean`).
  - Every BPZ letter family is split into exact physical classes, and products are regrouped.
  - This gives a 973-label alphabet. Labels within one node carry the exact separation relation, i.e. the complement of existential confusability.
  - Each node is a sparse substitution, checked by `sparseOK` with an exact weight recount (Hall's `CheckedTable`/`Composition` framework).
- **Final code** (`C13/Final.lean`).
  - Three terminal factors: 265 classes in C₁₃²⁰⁴, 76 classes in C₁₃²¹⁶ and 43 classes in C₁₃¹⁰².
  - The code is 97,364 class rectangles, checked pairwise by `rowOK` and recounted exactly to M.

## Trust
- There is no `sorry`.
- **Kernel-only.** `independence`, `c13LowerBound`, and `strictLowerBound30` depend only on `propext`, `Classical.choice` and `Quot.sound`.
- There is no `native_decide`, `implemented_by` or extern. Finite computation proofs use kernel-checked decisions rather than native-evaluation axioms.
- The four inherited BPZ base files preserve their mathematical statements, with import adaptation and the documented proof-only substitution `native_decide` → `decide +kernel`.
- Run `lake env lean C13/Main.lean` to print the axiom report.

## Building
Lean 4.36.0 and Mathlib v4.36.0 are pinned in `lean-toolchain` and `lakefile.toml`.

    lake exe cache get
    lake build
    lake env lean C13/Main.lean   # prints the axiom report

The accepted staged build recorded individual module timings. A fresh public build can vary with available resources.

## Reproducing the generated files
`generator/` regenerates every generated file in `C13/` byte-for-byte from `certificate/`:
- the witness `frozen-candidate.json` (sha256 a6b09f81b4321fa781f7ce0bced078755bb6b5be783e723b374f1a99851f7abb);
- its class state `class-state.json.zlib` (sha256 7cb14aabc200798300fb1f1dc3f2086cf700e138ef6f489d7c66f238d586a0d5).

The generator also uses the pinned BPZ and Long data. It is standard-library Python:
- `recon_prov.py` is an independent physical reconstruction of the class construction with provenance recording;
- `certstate.py` rebuilds the class state;
- `build_tagdag.py` checks every obligation in Python;
- `gen_lean_kernel.py` writes the kernel-only Lean files.
- `split_base.py` splits the base layer into one module per distinct syndrome class.

Setup and order:
1. Place `c13/data/{bpz,long}` from emirhaninan/shannon-capacity-c7 @ a710d89 and BPZ's `PortRealisation.lean` under `/tmp/k012/c13-inputs`.
2. Run `python3 recon_prov.py`.
3. Run `CERT=K021 python3 certstate.py`.
4. Run `python3 build_tagdag.py`.
5. Run `CERT=K021 python3 gen_lean_kernel.py out`.
6. Run `python3 split_base.py out C13/BaseC13Data.lean`.

## Provenance
The witness was found with **falsIF.ai** (Zach Sparks), through native optimization runs by ChatGPT (S012–S025) and Claude (K002–K021).
- The frozen K021 witness passed two native observational validation routes and Claude's separately implemented physical reconstruction; the source transfer and final compiler evidence were audited by GPT-6.2. No independent human certification or signed isolated Governor admission is claimed.
- The physical Lean certificate was generated and compiled by Claude through falsIF.ai's research workflow (kernel-only run 48002758529). GPT-6.2 developed the separate exact arithmetic extension and audited and transferred the public source package.

## Credits and licenses
- Buys, Polak and Zuiddam, *Lean-verified lower bounds for the Shannon capacity of odd cycles* (arXiv:2607.29681). This includes the base sets, the substitutions and the Lean framework.
- Long's C₁₃ schedule (CertC13b).
- Hall's Lean 4.36 port and the `CheckedTable`/`Composition` framework.
- The base independent sets are from Baumert et al., Codenotti–Gerace–Resta, Polak–Schrijver and de Boer–Buys–Zuiddam, as credited by BPZ.
- The code is under the Apache License 2.0; see LICENSE and NOTICE.
