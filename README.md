# Gaussian k-Means and the Change at Five Centers

Proof companion to Joshua Nunley's paper. For a standard Gaussian sample, how many adaptive multiplications by the data matrix or its transpose are needed to attain the leading improvement in training distortion? As dimension and sample size per dimension both diverge, any growing budget suffices for two through four centers. For every fixed number of centers from five up, a sufficiently small positive fraction of the dimension still falls short.

## What is proved in Lean

| Paper | Lean | Status |
|---|---|---|
| Theorem 1, the limit $M_k$ of the best score with its formula, attainment for $k=2,3,4$ exactly when the number of products tends to infinity, and the gap below $\delta_kd$ products for every $k\ge5$ | `product_threshold` | Proved |
| Lemma 2, localization | `localize`, `exists_nearest` | Proved |
| Lemma 3, replacement by a Gaussian field | `replacement_plain`, `replacement_marked`, `replacement_near` | Proved, for every Gaussian field with the covariance of the paper |
| Existence of these fields | `field_exists`, `mark_exists` | Proved |
| Proposition 4, frame comparison | `frame_benchmark`, `frame_marked` | Proved |
| Proposition 5, products and lists | `products_few`, `products_many`, `products_attain` | Proved |
| Lemma 6, the gap when $P(0)<1/\sqrt{h_0}$ | `low_costly` | Proved |

There are no hypotheses beyond those in the paper, no `sorry` and no project axioms. The [statement guide](SCOPE.md) explains the definitions, the order of the proof and the places where Lean takes another route than the paper.

The library has 159 modules. The first 15 are the separate reductions of the first version, which check single steps of the written proof together with the [numerical certificates](CERTIFICATES.md). The other 144 contain the complete proof. They use neither the reductions nor the certificates.

## Reproduce

With Git, Python 3.10 or newer, a C++17 compiler and elan's Lean and Lake shims, run from the top directory

```sh
python3 verify.py
```

* [Reproduction](REPRODUCE.md) explains the pinned versions, online and offline modes, checks and expected results.
* [Statement listing](logs/statements.log), [axiom reports](logs/lean.log) and [module audit](logs/inspection.log) give the reference output.
* [Certificate guide](CERTIFICATES.md) explains the integer intervals and polynomial witnesses of the written proof.

The theorem concerns a score on the training data and counts products. It makes no claim on running time and does not predict where sample Lloyd iteration stops.

Joshua Nunley directed the research. OpenAI Codex (GPT-6) contributed to mathematical development, drafting, formalization, proof review and verification. OpenAI Codex (GPT-6) developed the first version of the companion. Claude (Anthropic) formalized Theorem 1, Lemmas 2, 3 and 6 and Propositions 4 and 5 in Lean, working from the written proofs by OpenAI Codex (GPT-6).
