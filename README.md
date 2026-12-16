# Coherent sums of pairwise resources for half-rate linear MDS tensors

**Zhonghan Wang · Preprint v1.0.0 · 17 December 2026**

[Paper (PDF)](Wang_MDS_v1.0.0.pdf) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25302557) · [Source](src/main.tex)

How much can one save by changing the pairwise resource dimensions between terms of a coherent sum? We consider linear [m, m/2] maximum distance separable codes, subexponentially many terms in the number of copies, and a fixed positive squared fidelity threshold. Cost is the largest sum of base-two logarithms of edge dimensions in any one term.

A balanced cut gives the fixed-capacity cost m−1 in units of log local dimension. With variable capacities the bounds are Wₘ and √(m(m−1)/2), where Wₘ is √π times the expected sum of the upper half of m independent standard normal variables. Their ratios to m−1 both approach 1/√2, taking the copy limit before increasing m. For m = 4 the bounds are approximately 2.351 and 2.449. We do not determine the four-party optimum.

The variable-capacity results rely on the [arithmetic tensor geometry inputs](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex) listed in Section 2. The model imposes no conditioning bound on the local linear maps. No efficient construction is claimed.

## Reproduce the checks

From an unpacked release on a Unix-like system, run

```sh
shasum -a 256 -c SHA256SUMS
python3 -I -S verify.py
sh lean/verify.sh
```

The Python script uses the standard library. Compare with [results.txt](results.txt). It checks a ternary example for 24 orders with 17 choices each, a duplicate-input control and a two-edge signed moment by enumeration. The Gaussian integral uses floating-point quadrature. The examples do not prove the general results.

The [Lean supplement](lean/README.md) uses Lean 4.37.0-rc2 and no mathlib. For the manuscript, run `tectonic src/main.tex` and look for `src/main.pdf`. PDF build metadata may differ.

## Contribution and reuse

The author directed the investigation and requested formal verification. OpenAI language models generated the candidate construction and much of the mathematical argument, implementation and manuscript. AI-assisted checks are not peer review.

The paper and original documentation are licensed under CC BY 4.0. The original code is licensed under Apache-2.0. See [LICENSE](LICENSE).
