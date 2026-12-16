# Selected Lean proofs

Use the toolchain pinned in lean-toolchain and run `sh verify.sh` here. Lake builds the library, checks individual files with warnings as errors, inspects dependencies of 60 declarations in Audit.lean and replays the MDS modules with leanchecker. Tests.lean contains examples.

The sweep proves unique completion from the local half-completion and separation hypotheses. Further modules treat finite averaging, discrete flux accounting and estimates for the discarded terms. See [Trials.lean](MDS/Trials.lean) for networkFromTrials. Its target has the form w ≤ B + width · lg (L · F⁻¹), with the notation of Theorem 2 after substitution.

The result assumes suitable trial data and transfer, orbit and spectral hypotheses in an ordered algebraic setting. Instantiating these data for the full code and probe network and proving the analytic comparison from the external preprint remain outside this formalization. Neither paper theorem has been machine-checked end to end.
