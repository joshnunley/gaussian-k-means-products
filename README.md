# Gaussian k-Means and the Change at Five Centers

Verification companion for Joshua Nunley’s paper. For a standard Gaussian sample, how many adaptive multiplications by the data matrix or its transpose are needed to attain the leading improvement in training distortion? As dimension and sample size per dimension both diverge, any growing budget suffices for two through four centers. For every fixed number of centers from five up, a sufficiently small positive fraction of the dimension still falls short.

Run from a clean checkout with Python 3.10+, a strict binary64 C++17 compiler, Git and elan.

```sh
python3 verify.py
```

* [Reproduction and expected output](REPRODUCE.md) covers installation, cache choices, tests and recorded logs.
* [Statement guide](SCOPE.md) maps the paper to 15 Lean modules and names the hypotheses that remain in the text.
* [Certificate guide](CERTIFICATES.md) explains how the integer intervals and polynomial witnesses supply numerical bounds. The rational tests are external to Lean.
* [Files and hashes](SHA256SUMS) fix the sources and evidence. Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` are pinned.

The formal proofs include finite prediction inequalities and the implication from coefficient bounds to a contradiction at the first contact point. The probabilistic and variational results rely on the paper. This repository neither certifies the entire theorem in Lean nor predicts the terminal score of sample Lloyd iteration.

OpenAI models contributed to these proofs, programs, checks and documentation.
