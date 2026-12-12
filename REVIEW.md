Independent review of lana-agents/tempered-fundamental-groups PR #1 at 8722422451653b94e4692af4de36c73f11a8afe9

(Interim: written after reading the diff, before the local build. Will be updated.)

## Scope
Diff = 1 new file `SemistableReduction/TateCovRationalCover.lean` (237 lines) + 1 import line.

## Trust escapes
No `sorry`/`admit`/`axiom`/`native_decide` in the diff. No new structure fields; no theorem
hypothesis that assumes a result (Kummer inputs to `exists_unramifiedLift_residueFacts` are now
derived from the cover's fields).

## PR description: inaccuracies found so far
- Claims `BaseChangeFactors.exists_isLocalization_away_factor` is proved; no such declaration exists
  in the PR head (or main).
- Claims `-- TODO(MR13)` comments at `TateS6Datum.lean` and `TateS6Cov.lean`; the only TODO(MR13)
  in the head is the one in the new file.
- Calls `exists_idempotent_factorSurj` `FactorNorm.…`; it is `BaseChangeFactors.…` (in FactorNorm.lean).
- Validation says full `lake build --wfail` was still running; CI "build" did finish SUCCESS.

Build: not yet done.
