Independent review of lana-agents/tempered-fundamental-groups PR #1 at 2a143f45459ab5cbeb80ccaf7124b5136374db0a

Second-round review. Diff reviewed: `git diff origin/main...2a143f4` (4 files, +227). The fix commit
`2a143f4` on top of `8722422` was also checked on its own.

## Round-1 required changes
1. **PR description** (new body: branch `reviews/tempered-fundamental-groups-pr1-body`, `PR_BODY.md`):
   addressed.
   - It no longer claims `exists_isLocalization_away_factor`. It states explicitly that no such
     declaration exists, and lists the chart identification under "What remains" (R1 last step).
   - The `TODO(MR13)` claims are now true. There are three comments: `TateS6Datum.lean:162` (at
     `CovRational`), `TateS6Cov.lean:113` (at `hunr₁`/`hunr₀`), and the new file.
   - `BaseChangeFactors.exists_idempotent_factorSurj` is now named correctly (`FactorNorm.lean:57`).
   - It records the build result: CI succeeded on `2a143f4`, and both run ids are correct.
   - It states that T10 (a) is not reached and no allowlist shell disappears. It adds the caveat that
     the statement gives only surjectivity of `θ'`.
2. **Duplicate lemma**: addressed. `FactorLocalization.isLocalization_away_baseChange` is gone.
   The only declaration of that name is `FactorShrink.isLocalization_away_baseChange`
   (`FactorShrink.lean:259`).
3. **Module docstring / TODO**: addressed. The docstring now says the factor cover "is expected to be
   such a cover; this identification and the construction of that cover are not proved here (see
   `TODO(MR13)` below)". The `TODO(MR13)` comment describes the open step accurately.

## 1. Shells / trust escapes: OK
- There is no `sorry`, `admit`, `axiom` or `native_decide` in the diff.
- There are no new structure fields or classes; the changes to `TateS6Cov`/`TateS6Datum` are
  comments only.
- In `Cov.exists_unramifiedLift_residueFacts`, the Kummer inputs of the main-branch lemma are
  derived from the cover's fields. The remaining hypotheses are standing data assumptions: DVR,
  perfect `k`, `Fact (IsSquare (θ b₆))` and the Tate-data side conditions, as in the existing
  S5/S6 files.
- `algO` is a plain `abbrev` for the composite algebra structure, used only via `letI`.

## 2. Statements: OK
- `covRational_of_isLocalization_away` really assembles `CovRational` from
  `NodeNbhdRes`/`CuspNbhdRes` on `X[1/e]` with `e` idempotent.
- `Cov.isKummerNormAt_Bn`, `Cov.isCuspNormAt_Bc` and `Cov.finite_Bc` have the expected
  conclusions.
- `Cov.exists_unramifiedLift_residueFacts` is the main-branch lemma specialised to `C.Bn`, `C.Bc`.
- None of these is vacuous. Nothing here is true merely by definition.

## 3. Build
- CI "Lean Action CI" (`lake build --wfail`) succeeded on exactly this head: push run 48996449492
  and pull_request run 48996454069, both with `head_sha = 2a143f4`.
- I also started a local `LEAN_NUM_THREADS=2 lake build --wfail` of `TateCovRationalCover`,
  `TateS6Datum` and `TateS6Cov`. It is still rebuilding uncached project dependencies; no errors
  or warnings so far. I will update this file if it finishes.

## 4. Non-blocking notes (no change required)
- In the PR body's "generic tools" list, `isIntegralClosure_factorT0/T1` and
  `isFractionRing_baseChangeT0/T1` live in the `TateTwoChart` namespace (`BaseChangeFactors.lean:260-320`),
  not in `BaseChangeFactors`. The manager could fix the prefix while applying the body.
- The docstrings of `Cov.exists_unramifiedLift_residueFacts` (and the module doc) say "`θ'` over
  `θ`". The statement only gives surjectivity, and the phrase is inherited from the main-branch
  lemma. The PR body already discloses this.
- The A1 counterexample (`K(ϖ^{1/2})`) is presented as a matter for a lead decision. I did not
  formally verify it, and the PR does not rely on it.

VERDICT: APPROVE 2a143f45459ab5cbeb80ccaf7124b5136374db0a
