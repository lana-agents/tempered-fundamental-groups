## Goal (wave 1, task T10, MR13 shell removal)

The status report's goal for T10:

(a) make `TateS6.CovRational` a theorem for finite `k` (finish debt R1, continuing d2a009c), and discharge the vertical case of `CovData.hunr₀/hunr₁`. The iut allowlist would then lose its four `TateS6` shells after a pin bump.

(b) Stretch goal: B3 (`Estranged`) for the 1-gon.

This PR is a **partial step on (a), debt R1**. It does not reach (a): `CovRational` is still not a theorem, and no allowlist shell disappears. It is sorry-free and adds no axioms.

## What is proved

New file `SemistableReduction/TateCovRationalCover.lean`:

- **`TateS6.Cov.isKummerNormAt_Bn`**, **`TateS6.Cov.isCuspNormAt_Bc`**, **`TateS6.Cov.finite_Bc`**:
  - The node chart `C.Bn` of a tame Tate cover is tamely Kummer at both nodes.
  - Its cusp chart `C.Bc` is tamely Kummer at the cusp points and finite over `Rc`.
  - These follow from the cover's own fields `hL`, `hd`, `hunr₁`, `hunr₀`, via `isKummerNormAt_NR`, `isCuspNormAt_cusp`, `hunr_B` and `hunr_Bc`.
- **`TateS6.Cov.exists_unramifiedLift_residueFacts`**: for a cover `C` over a DVR with perfect residue field (e.g. finite `k`), there is a finite unramified `O' = O[X]/(f)` and a surjection `θ' : O' ↠ k'` such that:
  - `O' ⊗_O C.Bn` satisfies `NodeNbhdRes θ'`;
  - `O' ⊗_O C.Bc` satisfies `CuspNbhdRes θ'`;
  - both over the charts of `O'`.

  Before this PR, `TateS6.exists_unramifiedLift_residueFacts` took the Kummer inputs as hypotheses. Now they are derived from the cover. (The statement only gives surjectivity of `θ'`; compatibility of `θ'` with `θ` is not part of it.)
- **`TateS6.covRational_of_isLocalization_away`** (factor step): a cover whose node and cusp charts are direct factors `X[1/e]` (`e` idempotent) of algebras `X` with the residue facts satisfies `CovRational`.

Base change of `B₁[1/d]` is handled by the existing `FactorShrink.isLocalization_away_baseChange`; this PR adds no duplicate of it.

`-- TODO(MR13)` comments mark the remaining debts:
- at `CovRational` in `TateS6Datum.lean` (debt R1);
- at the `hunr₁`/`hunr₀` fields in `TateS6Cov.lean` (debt A1);
- in the new file, at the open last step of R1.

## What remains (debts) and why

1. **R1, last step: build the factor cover `C'` over `O'`, and identify its charts.** The parts are:
   - a field factor `F` of `O' ⊗_O C.L` over `K' = O' ⊗_O K`;
   - `B₀'`, `B₁'` (the normalisations, `factorNorm`), `Bn'`, `Bc'`;
   - the `CovData` fields `hρ`, `h1L`, `hL`, `hd`, `hBn`, `hBc`, plus `hunr₀`/`hunr₁` for `C'` (via unramified base change and passage to a direct factor);
   - the identification of the normalisation in a field factor with a direct factor: `C'.Bn ≅ (O' ⊗_O C.Bn)[1/ε]` and `C'.Bc ≅ (O' ⊗_O C.Bc)[1/ε']` for idempotents `ε`, `ε'`. This is **not** proved yet; there is no `exists_isLocalization_away_factor` declaration.

   With `C'` built and its charts identified, `CovRational θ' M' C'` follows from `covRational_of_isLocalization_away` and `Cov.exists_unramifiedLift_residueFacts`. The generic tools available are:
   - `BaseChangeFactors.isIntegralClosure_factorT0/T1`, `isGalois_finrank_dvd_factor`, `isFractionRing_baseChangeT0/T1`;
   - `BaseChangeFactors.exists_idempotent_factorSurj` (in `FactorNorm.lean`);
   - `FactorLocalization.isLocalization_away_lift`, `FactorShrink.isLocalization_away_baseChange`;
   - the file `TateCovBaseChangeCharts.lean`.

   This is a large packaging step and did not fit in this session.
2. **`CovRational` remains a class hypothesis of the consumers** (`datum`, `datumHom`, `galEquiv`, …). For finite `k` it is true only *after* base change. So removing the shell from the lint also means moving the consumers to the base-changed cover. It cannot be a plain theorem about `C` itself.
3. **The vertical case of `hunr₀/hunr₁` (debt A1) cannot be proved from the other `CovData` fields.**
   - Counterexample: take `L = K(ϖ^{1/2})` with `μ₂ ⊆ K`, `2 ∣ e` and `q` odd. It satisfies `hL` and `hd`, but it ramifies along the special-fibre components, where `ϖ` is a uniformizer of `T1` at the generic point of a line.
   - So the vertical case holds only after the tame base change `O → O[ϖ^{1/e}]`. That is Abhyankar's lemma; the DVR version is in `Abhyankar.lean`. Applying it changes the Tate data (`m ↦ m e`).
   - The `⊥` and horizontal cases are already discharged (`UnramifiedBot`, `UnramifiedHorizontal`).
   - Consequence: `hunr` is a genuine condition, "the cover has good reduction over `O`". It either has to be kept as a defining condition or replaced by an "after base change" theorem. **This needs a lead decision.**
4. **The iut pin bump was not attempted.** The task token cannot clone or push lana-agents/iut (HTTP 403). In any case, none of the four allowlist entries disappear yet: the fields still exist.
5. **Stretch goal (b) (`Estranged` for `oneGon`) was not attempted.**

## Validation

- CI "Lean Action CI / build" (`lake build --wfail`) on head `2a143f4`: **success** (push and pull_request runs [48996449492](https://github.com/lana-agents/tempered-fundamental-groups/actions/runs/48996449492) and [48996454069](https://github.com/lana-agents/tempered-fundamental-groups/actions/runs/48996454069)).
- `bash scripts/mk_all.sh TemperedFundamentalGroups --check`: passes ("No update necessary").
- The new file contains no `sorry`, `admit`, `axiom` or `native_decide`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
