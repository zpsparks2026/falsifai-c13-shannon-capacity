# Formal verification — C13 K021

The frozen witness has SHA-256 `a6b09f81b4321fa781f7ce0bced078755bb6b5be783e723b374f1a99851f7abb`, class-state SHA-256 `7cb14aabc200798300fb1f1dc3f2086cf700e138ef6f489d7c66f238d586a0d5`. The 522-coordinate exact independent-set cardinality is stored in [C13/Final.lean](C13/Final.lean).

The successful author-side kernel run 48002758529, source `3dd0ff94acd20334d57e8559f01b67754af22fbb`, completed all three stages. Stage 3 job 147269676844 compiled 4,267 build jobs. Both `C13Cert.independence` and `C13Cert.c13LowerBound` have exactly the three standard axioms. [Actual compiler excerpt](verification/kernel-compiler-excerpt.log). The original final artifact ID is 16142164403, 624,108 bytes, SHA-256 `33623bf02ab8660a45537946b0962e037499674fbc5766d83f5406e930ca003c`. The artifact metadata and actual logs were inspected; this repository does not claim a permanent copy of the original private ZIP.

The independent full-precision arithmetic job 147180813442 (run 47978211953, source `a8de5f4eb1743a4f1026ef31ab5f6fdb7f1f7500`) verified the exact 30-place integer enclosure and strict root implication with standard axioms only. [Actual arithmetic excerpt](verification/arithmetic-compiler-excerpt.log). Its artifact 16131930689 has SHA-256 `93fec9660dda26a56c3cf6b12a9cea0df679451f87546fe587cfe1138839db14`.

The transferred physical source files are exact Git blobs from the accepted source; all eight Hall framework/manifest blobs were directly compared against upstream commit `3326aab9a574d33f59ddbee9aefc8f88f1f538ff`. Both witness files match the accepted input blobs. `C13/ExactArithmetic.lean` and `C13/ExactEndpoint.lean` are separate added modules; the public replay must verify the strict unconditional full-precision theorem. No public replay is claimed before that job finishes.

Research directed by Zach Sparks, falsIF.ai, with Claude Opus 5.5 and GPT-6.2. See LICENSE, LICENSE-BPZ and NOTICE for upstream attribution and terms. This is author-supplied machine verification, not independent human review, registry acceptance, optimality, or an exact capacity determination.
