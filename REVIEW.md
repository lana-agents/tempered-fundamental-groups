Independent review of lana-agents/tempered-fundamental-groups PR #2 at 7ea3b1d88e2d32ed5479058b9e40789e113ca0c8

Scope: 6 files (workflow, 4 scripts, README). No `.lean` file changed, so there are no sorry/axiom/statement issues. The manager's merge base is current: the PR's merge-base is main's tip 8087231.

## Findings
1. **Scripts vs iut (82f5ee4).** I diffed the four scripts against iut with the repo name normalised.
   - `lake-cache-key.sh` and `lake-cache-publish.sh` are identical. The key formula is the same: the first 12 hex of sha256(lake-manifest.json ++ lean-toolchain).
   - `lake-cache-pack.sh` and `fetch-lake-cache.sh` differ only in comment wording and one deliberate change. The iut-only `Comparator/` fallback in the own-module test is dropped, which is correct because this repo has no Comparator. The default repo is `lana-agents/tempered-fundamental-groups`.
2. **Packing against this repo's manifest.** The packages are formal-schemes, oka, pi1, elliptic-curves, continuous-kummer-theory and heights. Heights is an inherited package. The Mathlib closure (mathlib, plausible, LeanSearchClient, importGraph, proofwidgets, aesop, Qq, batteries, Cli) is excluded through `.lake/packages/mathlib/lake-manifest.json`. `.lake/build` is archived whole, so the `.trace` and `.hash` files are included. `split -b 1900M` keeps every part under 2 GiB. The pack script fails loudly if a package's build dir is missing. Chosen: the `«»` guillemets in package names are stripped consistently.
3. **Default branch.** It is `main` (`gh repo view`), and the workflow uses `refs/heads/main` throughout. This is correct.
4. **Security.**
   - Only `lake-cache-publish` has `contents: write`. It runs only on main, for push or workflow_dispatch. The top-level permission stays `contents: read`.
   - Every action is pinned by sha. checkout is v7.0.1 and cache is v6.1.0, the same shas as iut. lean-action is v1.7.1, also the same sha as iut.
   - The only `${{ }}` expansions inside `run:` are trusted values (`runner.temp`, a cache key output). There is no PR-controlled text in shell.
   - The `changes` job uses a fixed regex over `git diff --name-only`.
5. **Existing behaviour.** The repo's old CI was `checkout@v5` plus `lean-action@v1`, with its default cache. The PR replaces lean-action's cache with an explicit restore, with save on main only (`use-github-cache: false`), and keeps `--wfail`. This is an intentional behaviour change and the same design as iut. Branch and PR runs still build, restore main's cache via restore-keys, and never save. The `import-order` job (`scripts/mk_all.sh --check`) is a new addition that the task did not mention. It passes in CI. I consider it harmless but unmentioned scope.
6. **Cleanup.** Old releases are pruned, keeping the 2 newest others (`LAKE_CACHE_KEEP_OTHER`), with `--cleanup-tag`. Assets that are no longer listed are deleted. Upload order is parts first, manifest last, so a reader never sees a manifest without its parts.
7. **CI on the head is green.** The pull_request run 50953522423 and the push run 50953513345 are both success. All jobs pass: build, import-order, changes, lake-cache-dry-run, lake-cache-verify. Publish is skipped, as it should be on a PR.
   - Caveat: the dry-run logged "main has no build cache for this lake-manifest.json/lean-toolchain; skipping the dry run", because main's old cache was saved under a different key. The verify job logged "no lake-cache release yet; nothing to verify". So **pack, publish and fetch were not exercised end-to-end in CI**.

## Can only be verified after merge
- The first main run builds cold, because the key format changed, and then saves the cache. The build job has no `timeout-minutes`, so the default of 360 minutes applies. It succeeded on the PR with a warm Mathlib cache, so a cold build should fit, but I did not measure it.
- The publish job: `lake build --no-build` on the restored cache, packing, part sizes, `gh release create`, and the old-release pruning.
- The `lake-cache-verify` job with `--strict` on a fresh runner.
- Cache size against the 10 GiB Actions quota. This repo also has a larger dependency set (heights, formal-schemes, and others), so check that the `.lake` entry does not evict itself.
- There is no scheduled warm build (iut has one). Main's Actions cache can be evicted after 7 days idle; this does not break publish, which restores the cache it saved in the same push run.

## Required changes
None.

## Summary for the manager (PR description text)
Ports the reviewed lake-cache CI from lana-agents/iut (PR #41, 82f5ee4). No Lean code changed.
- CI: `build` now manages `.lake` through an explicit actions/cache restore. Only main saves it, and PRs restore main's cache. It adds an `import-order` check (`mk_all.sh --check`), a `changes` filter, a `lake-cache-dry-run` on PRs that touch the cache machinery, a `lake-cache-publish` job (main only, the sole job with `contents: write`) and a `lake-cache-verify` job. All actions are pinned by sha.
- After each successful main build, publish packs `.lake/build` of this repo and of its non-Mathlib dependencies (traces included, xz, parts under 2 GiB) into the release `lake-cache-<key>`. The key is the first 12 hex of sha256(lake-manifest.json + lean-toolchain). It keeps the 2 newest other releases.
- Agents run `scripts/fetch-lake-cache.sh`, which fetches the Mathlib cache and the release, then reports the stale modules.
- Not exercised here: pack, publish and fetch need a main build cache, which does not exist under the new key yet. They will first run on the first main push after merge. The first main build is cold.

VERDICT: APPROVE 7ea3b1d88e2d32ed5479058b9e40789e113ca0c8
