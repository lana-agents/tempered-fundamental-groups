# Blueprint: the tempered fundamental group via integral models

Status legend: **[L]** formalized in Lean in this repository (no `sorry`/`axiom`), **[P]** planned
in Lean, **[C]** cited from the literature and *not* formalized (the precise statement is
recorded here so that the gap is visible), **[✗]** out of reach with the present libraries.

## 0. Target

The consumer is `Iut.Anabelian.TemperedPi1Theory Pi1` (lana-agents/iut,
`Iut/Anabelian/Geometry.lean`): for every model orbicurve `X = (E, ℓ, M, ±)` over a field `k`
a topological group `tempPi1 X : Type u` and a continuous homomorphism
`tempPi1 X →* Pi1.pi1 X` to the étale fundamental group supplied by the sibling construction.
The interface is weak (a trivial instance type-checks), so the requirement is that
`tempPi1 X` *is* André's tempered fundamental group of `X` for the curves IUT uses: Tate
curves minus torsion `(E_q/M) ∖ (E_q[ℓ]/M)` over complete discretely valued fields `K` of
characteristic 0 (residue characteristic 2 allowed), and their `{±1}`-quotients.

## 1. André's definition and Lepage's formula

Let `K` be a complete non-archimedean field and `X` a smooth `K`-variety.

* A morphism of `K`-analytic spaces `S → X^an` is an *étale covering* (de Jong) if `X^an` is
  covered by opens over which it is a disjoint union of finite étale maps.
* It is *tempered* (André, *Period mappings*, III.2.1.1) if it becomes a topological covering
  after pullback along some finite étale `T → X`.
* `π₁^temp(X, x̄) := Aut(F_x̄)` for the fibre functor on tempered coverings, with the topology
  for which the stabilizers of points of fibres form a basis of open subgroups.
* (Lepage, §1.1, citing André III.2.1.5) If `(S_i)` is a cofinal system of pointed Galois
  finite étale covers and `S_i^∞` the universal topological covering of `S_i^an`, then
  `π₁^temp(X, x̄) ≅ lim_i Gal(S_i^∞ / X)`.

Two facts make a model-theoretic description possible:

* (André III.1.1.4) Topological coverings of `S^an` extend uniquely across a nowhere dense
  Zariski closed subset. Hence for a curve `S = S̄ ∖ D` one may compute topological
  coverings on the *proper* curve `S̄`.
* (Raynaud, Berkovich) For a proper curve `C/K`, `C^an` is (up to maximal Hausdorff quotient)
  the inverse limit of the special fibres `|𝒞_s|` of its proper models `𝒞/O_K`, and
  topological coverings of `C^an` are exactly the pullbacks along the specialization map of
  the Zariski covering spaces of `|𝒞_s|` for sufficiently fine models (semistable models with
  loop-free dual graph suffice, e.g. by Berkovich's retraction onto the skeleton).

## 2. Why integral models and not Berkovich/rigid spaces or formal generic fibres

`formal-schemes` provides affine formal schemes, gluing, completions along closed subsets (affine
case), separatedness, fibre products over an affine base and a formal Tate model (period `q²`).
It does not provide Raynaud generic fibres, étale morphisms of formal schemes, normalization of
formal schemes, Grothendieck existence, or admissible blow-ups. A literal "formal model +
generic fibre" definition is therefore not available.

It is also not needed: for a proper `O_K`-scheme `𝒞`, the formal completion `𝒞^` along the
special fibre has underlying space `|𝒞_s|`, and a Zariski-locally trivial covering of the
formal scheme `𝒞^` is the same thing as a covering space of the topological space `|𝒞_s|`
(the structure sheaf is pulled back along the local homeomorphism). By formal GAGA every
formal model of a proper curve is algebraizable. So "topological coverings of `C^an` read off
from formal models" is literally "covering spaces of `|𝒞_s|` for proper `O_K`-models `𝒞`",
which is expressible with Mathlib's schemes. This is the definition used below. The
formal-scheme vocabulary enters through `|𝒞^| = |𝒞_s|`; nothing of `formal-schemes` is
imported by the core, and it is not a Lake dependency yet.

## 3. The definition formalized here

### 3.1 Base data (`Setup/Valuation.lean`, `Setup/Orbifold.lean`)

* a field `K` with a valuation subring `O ⊆ K` (the ring of integers);
* a field `Ω` with a valuation subring `V ⊆ Ω` and `K → Ω` with `V ∩ K = O` (a geometric
  point with a chosen extension of the valuation — it fixes the specialization of geometric
  points; the definitions only need a field, the étale and tempered groups are the usual ones
  when `Ω` is algebraically closed, e.g. the algebraic closure of the function field of `Y`);
* the curve as an orbifold `[Y/A]`: an affine `K`-scheme `Y = Spec R` with a group `A`
  acting on `R` by `K`-algebra automorphisms (for IUT: `Y = E ∖ S` with `S = E[ℓ] + M` the
  full closed subset of geometric points, `A = M` or `M ⋊ {±1}`; `A` trivial gives the scheme
  `Y`);
* a geometric point `ȳ : R → Ω` (an `R`-algebra structure on `Ω` compatible with `K`).

`AffineOrbifold k` bundles `R, A, Ω, ȳ`; the valuation `V` is chosen by Chevalley's extension
theorem (`ValuationSubring.exists_comap_eq`) and `O` defaults to `canonicalValuationSubring k`.

No completeness is required by the definition; it is the tempered group of `Y_{K^}` when `O`
is henselian.

### 3.2 Levels (finite étale covers of `[Y/A]` with a model)

A *level* (`FiniteLevel`) is

* a finite étale `R`-algebra `B` (so `T = Spec B → Y` is finite étale), presented as
  `MvPolynomial (Fin n) R ⧸ I` so that levels form a `Type u`;
* a subgroup `H` of `G_B = {(a, σ) : a ∈ A, σ ∈ Aut_ring(B), σ ∘ (R → B) = (R → B) ∘ a}`
  surjecting onto `A` (the lift of the `A`-action to `T` that is used); `H⁰ = ker(H → A)`.

No Galois condition and no base point are needed: `(P ×_{sp} T^an)/H⁰` (below) is an
`A`-equivariant tempered covering of `Y^an` for every level, and Galois levels are cofinal.

A *level with a model* (`Level`) adds:

* a proper `O`-scheme `𝒯` given as a closed subscheme of `ℙ^m_O = Proj O[x₀..x_m]`
  (projective models are cofinal among normal proper models of curves: Lichtenbaum; codes
  keep everything in `Type u`);
* a morphism `j : Spec B → 𝒯` over `Spec O`;
* an action `ρ : H →* Aut 𝒯` over `Spec O` with `j` equivariant (`g` acts on `Spec B` by
  `Spec(σ_g⁻¹)`).

No flatness, normality or open-immersion hypothesis is imposed: any such datum produces a
genuine topological covering of `T^an` (pull back along `j^an` and specialization), and the
refinement argument of §4 shows that the extra models do not change the automorphism group.

### 3.3 Specialization (`Models/Specialization.lean`)

For a proper (universally closed and separated suffices) `𝒯 → Spec O` and a geometric point
`t : Spec Ω → 𝒯` over `Spec K → Spec O`, the valuative criterion gives a unique lift
`Spec V → 𝒯`; `sp(t)` is the image of the closed point. It lies in the special fibre
`|𝒯_s| = 𝒯 ×_O k` (as a subspace of `|𝒯|`) and is natural for morphisms of models.

### 3.4 Objects, morphisms, fibre functor (`Tempered/Category.lean`)

An object over a level with a model `L` is an `H`-equivariant covering space `P → |𝒯_s|`,
coded with carrier a subset of `|𝒯_s| × ℕ` (connected covering spaces of a noetherian space have
countable fibres, so this loses nothing up to isomorphism; §4).

A morphism `(L', P') → (L, P)` is: an `R`-algebra map `f : B → B'` with a compatible group
homomorphism `r : H' → H` over `A`, a morphism of models `ψ : 𝒯' → 𝒯` over `O` with
`j ∘ Spec f = ψ ∘ j'`, and a continuous `r`-equivariant map `h : P' → P` over `ψ_s`.

The fibre functor is
`Φ(L, P) = {(t, p) : t ∈ Hom_R(B, Ω), p ∈ P, p ↦ sp(j ∘ t)} / H⁰`, the fibre over `ȳ` of the
realization `(P ×_{sp} T^an)/H⁰`, an `A`-equivariant tempered covering of `Y^an`.
`Φ(f, ψ, h)[(t, p)] = [(t ∘ f, h p)]` (well defined by uniqueness of specialization and
equivariance).

### 3.5 The groups

* `temperedPi1 := Aut Φ`, with the group topology whose basic open subgroups are the
  stabilizers of finitely many fibre elements (pointwise convergence on discrete fibres). It
  is a Hausdorff, totally separated, non-archimedean (prodiscrete) topological group.
* `etalePi1 := Aut` of the fibre functor `B ↦ Hom_R(B, Ω)` on `A`-equivariant finite étale
  `R`-algebras (`Pi1/Orbifold/Etale.lean` of the `pi1` dependency). This is the étale fundamental group of `[Y/A]` by
  definition (SGA 1 V for `A = 1`; equivariant covers for the quotient stack). It is compact
  (profinite) since the fibres are finite.
* `temperedToEtale : temperedPi1 →* etalePi1` (`Tempered/Comparison.lean`) is restriction along
  the strict functor "level `(B, image of A)`, trivial model `Spec O`, one-sheeted covering",
  which commutes with the fibre functors. It is continuous.

## 4. Why this is André's group (the identification chain)

Let `R : 𝒞 → Temp_A(Y)` be the realization functor, `Φ ≅ F_ȳ ∘ R`.

1. **[C]** (Raynaud–Berkovich comparison) Pulling back a covering space of `|𝒯_s|` along
   `sp ∘ j^an` is a topological covering of `T^an`; every topological covering of `T^an`
   arises this way for a sufficiently fine `G_T`-equivariant projective model (semistable
   reduction of `T̄` after a finite extension, descended to `O_K` by taking quotients; blow-ups to
   remove loops; Lichtenbaum for projectivity; André III.1.1.4 to pass from `T` to `T̄`).
2. **[C]** (André III.2.1.5 / Lepage §1.1) every `A`-equivariant tempered covering is split by
   some Galois cover of `[Y/A]`, and `π₁^temp = lim Gal(T^∞/[Y/A])`.
3. **[P]** (formal) If a functor `R` with `Φ ≅ F ∘ R` is essentially surjective and every
   morphism between realizations is realized after refinement, then whiskering
   `Aut F → Aut Φ` is an isomorphism of topological groups. Refinements exist because levels
   are directed (common Galois covers; closure of the diagonal image in a product of
   projective models, which is again projective by the Segre embedding).
4. **[P]** (countable fibres) Every connected covering space of a noetherian topological space
   has countable fibres; hence the carrier restriction `⊆ |𝒯_s| × ℕ` gives an equivalent
   category after adding coproducts, and does not change `Aut Φ`.

Steps 1–2 are where Berkovich geometry would enter; they are the precise content of
"owner-accepted formal-model definition à la Lepage". The definition itself uses no
semistable reduction.

### Semistable reduction and the Schottky route

* The *definition* does not need semistable reduction; only the identification step 1
  (essential surjectivity of `R`) does.
* For `Y` itself (a Tate curve minus torsion) the Schottky/Tate uniformization makes
  topological coverings explicit: the special fibre of a model with an `n`-gon (`n ≥ 2`)
  reduction carries the `ℤ`-covering of the uniformization `𝔾_m → E_q`.
* It does **not** avoid semistable reduction for the tempered group: tempered coverings are
  topological coverings of *arbitrary* finite étale covers `T → Y`, and these are curves of
  arbitrary genus which are in general not Mumford curves (their special fibres have
  components of positive genus). No explicit cofinal family of covers with explicit stable
  models is known. The Schottky route suffices only for specific quotients (e.g. the
  `ℤ`-quotient `π₁^temp(E_q ∖ 0) ↠ ℤ` used for the étale theta function), not for the group.

## 5. Lemma chain (Lean), with status

| # | Statement | File | Status |
|---|-----------|------|--------|
| A1 | Pointwise-convergence group topology on `Aut F`, `F : C ⥤ Type`; stabilizers are an open basis; `T2`, totally separated | `pi1`: `Pi1/Orbifold/FibreAut.lean` | [L] |
| A2 | Restriction along `G : C' ⥤ C` with `G ⋙ F ≅ F'` gives a continuous hom `Aut F → Aut F'` | same | [L] |
| A3 | If every `F c` is finite, `Aut F` is compact (profinite) | same | [L] |
| B1 | `ℙ^m_O := Proj O[x₀..x_m]`, proper over `Spec O`; model codes are proper; `ℙ⁰_O ≅ Spec O` | `Models/Projective.lean` | [L] |
| B2 | Special fibre as a subspace; functoriality | `Models/Specialization.lean` | [L] |
| B3 | Specialization of `Ω`-points via the valuative criterion; uniqueness; naturality | same | [L] |
| C1 | Covering codes over a space, `G`-equivariance, fibres, trivial coverings | `Topology/CoveringCode.lean` | [L] |
| D1 | Levels `(B, H)`, `G_B`, `H⁰`, action on geometric fibres | `Tempered/Level.lean` | [L] |
| D2 | The category `TempObj`, fibre functor `tempFibre`, `temperedPi1 := Aut` | `Tempered/Category.lean` | [L] |
| D3 | `etalePi1` on `A`-equivariant finite étale algebras; functor `etaleToTemp`; continuous `temperedToEtale` | `pi1`: `Pi1/Orbifold/Etale.lean`; `Tempered/Comparison.lean` | [L] |
| E1 | `etalePi1` is profinite; for `A = 1` it is `≃ₜ*` to Mathlib's `Aut (CommAlgCat.FiniteEtale.fiber R Ω)` | `pi1`: `Pi1/Orbifold/EtaleProfinite.lean`, `EtaleMathlib.lean` | [L] |
| E2 | (untargeted extension) imperfect residue fields: smoothness of the E-charts at non-separable closed points (geometrically regular ⇒ smooth, descent of smoothness) | — | not planned |
| E2 | Step 3 of §4: restriction along a realization (essentially surjective, morphisms realized after refinement) is `≃ₜ*` | `FibreFunctor/Realization.lean` | [L] (abstract lemma; its hypotheses for André's category are steps 1–2, [C]) |
| E3 | Countable fibres of connected coverings of noetherian spaces (step 4) | `Topology/CountableFibres.lean` | [L] (topological lemma; the resulting equivalence of categories after adding coproducts is argued, not formalized) |
| E4 | Galois elements: the decomposition group `{σ ∈ Aut_R(Ω) : σV = V}` acts on `temperedPi1` (`[(t,p)] ↦ [(σ∘t, p)]`, specialization is Galois invariant), compatibly with its action on `etalePi1` | `Tempered/Galois.lean`, `Models/Specialization.lean` (`sp_galois`) | [L] |
| F1 | Orbicurve presentation: `Y = E ∖ S` with `S = E[ℓ] + M ⊆ E(k̄)` (all geometric points, for every field `k`): `R = ringAway W S` = `k[E]` with the inverses of the functions vanishing only on `S` adjoined; `A = M` or `M ⋊ {±1}` acting by translations and negation (stability without Nullstellensatz); exactness: `R = k[E][Ψ(x)⁻¹]` with `Z(Ψ(x)) = S ∖ {0}` whenever `S` is finite (Nullstellensatz in `k[E]`), proved finite for `ℓ ≥ 1`, `M` finite, in char `0` and in char `p ∤ 2ℓ`; `orbicurveOrbifold` | `Orbicurve/` (`ZeroSet`, `GeomStable`, `Exact`, `GeomModel`, `Orbifold`) | [L] |
| F2 | Canonical valuation on `k` (the henselian DVR if one exists, else trivial); Chevalley extension to `Ω`; pointed affine orbifolds | `Setup/Valuation.lean`, `Setup/Orbifold.lean`, `Setup/Schmidt.lean` | [L], including canonicity (F. K. Schmidt for henselian DVRs: `canonicalValuationSubring_eq_of_isHenselianDVR`) |
| F3 | `TemperedPi1Theory` instance from the above and a continuous comparison `etalePi1 → Pi1.pi1` (the identity if the étale theory uses `AffineOrbifold.etalePi1Profinite`) | iut branch `wp-tempered-iut`, `Iut/Anabelian/Tempered.lean` (`temperedTheory Pi1 C`) | [L] modulo the comparison `C`, which needs the sibling's étale construction |
| G1 | Non-degeneracy witness: `π₁^temp(E_q ∖ E[ℓ]) ↠ ℤ` (discrete, not profinite) | `FibreFunctor/Character.lean` (the continuous character `Aut Φ → D` of any deck torsor; surjectivity criterion) | character [L]; surjectivity [✗], see §5.1 |
| G2 | Steps 1–2 of §4 | — | [✗] (needs Berkovich spaces / semistable reduction) |

### 5.1 The non-degeneracy witness (G1): what is proved and the precise obstruction

*Proved.* If an object `X₀` of `TempObj` carries deck transformations `δ : ℤ →* Aut X₀` acting
simply transitively on `Φ(X₀)` (e.g. the universal covering of a cycle of `P¹`'s in the special
fibre of a model), then `α ↦ (the translation by which α acts on Φ(X₀))` is a continuous
homomorphism `temperedPi1 → ℤ` (`FibreAut.deckCharacter`), and it is surjective iff some `α`
moves the base point by the generator (`deckCharacter_surjective_iff`). The Galois elements
(`galoisToTempered`) cannot provide this: they form a compact image, whose image in the discrete
group `ℤ` is finite, hence `0`.

*Obstruction.* An element of `Aut Φ` must be given on **every** object — every finite étale
cover `T` of `[Y/A]`, every projective model of `T`, every equivariant covering of its special
fibre — compatibly. Constructing the element realizing the generator of `ℤ` therefore requires the
Galois theory of `TempObj`:
1. directedness of levels (common Galois covers; common refinements of models: closure of the
   diagonal image in a product of projective models, re-embedded by Segre — algebraic, feasible);
2. for a fixed level, `Aut Φ|_level = π₁^orb(H ↷ |𝒯_s|)` (covering-space theory of noetherian
   spaces with a finite group action — topological, feasible);
3. surjectivity of the transition maps `π₁(|𝒯'_s|) → π₁(|𝒯_s|)` under refinement — needs connected
   fibres of `𝒯' → 𝒯` on special fibres (Zariski's connectedness for *normal* models), so the
   index system must be restricted to normal models (normalization of projective models inside
   the codes — feasible but substantial);
4. existence of an element of the inverse limit of these (discrete, infinite) groups lifting the
   generator: the index system is uncountable (all models over an uncountable `K_v`), so
   Mittag-Leffler does not apply; the argument of André/Lepage uses that for each `T` the
   groups `π₁(|𝒯_s|)` **stabilize** once `𝒯` is semistable with loop-free dual graph, i.e. the
   **semistable reduction theorem** for all finite étale covers `T` (steps 1–2 of §4). This is
   the genuine blocker.
5. independently, an explicit object `X₀`: a projective `O`-model of the Tate curve (or of a
   finite étale cover of `E_q ∖ E[ℓ]`) whose special fibre contains a cycle, e.g. the blow-up of
   the Weierstrass model at the node, written as a closed subscheme of `ℙ^m_O` with the map from
   `Y` — explicit but heavy commutative algebra.

## 6. Interface findings (iut)

* `TemperedPi1Theory` receives only `[Field k]`. The tempered group depends on the valuation.
  A field has at most one henselian discrete valuation ring (F. K. Schmidt, formalized in
  `Setup/Schmidt.lean`), so a canonical choice exists (F2), but the interface would be more honest if
  it carried the valued-field structure of `K_v`.
* `tempPi1 X : Type u` forces a smallness argument: `Aut` of a fibre functor on a large category
  lives in `Type (u+1)`. The codes of §3.2/§3.4 make `𝒞` a `Type u` category, so `Aut Φ : Type u`
  without a `Small` argument. The sibling étale construction (`ProfiniteGrp.{u}`) needs the same
  kind of argument.
* `tempToEtale` goes to an arbitrary `Pi1.pi1`; a genuine map exists only for the genuine
  étale construction. The instance is therefore built against the sibling's `EtalePi1Theory`
  plus an identification `π₁^fin ≅ Pi1.pi1` (E1).

## 7. What `formal-schemes` would have to provide for a literally formal-scheme version

Generic fibres of admissible formal schemes (or at least the specialization map from
`Ω`-points), Grothendieck existence for proper formal curves, and normalization of formal
schemes. With those, `𝒯` in §3.2 could be replaced by an admissible formal model and `|𝒯_s|`
by `|𝒯|`; the rest is unchanged. The existing formal Tate model (a Néron 2-gon, period `q²`)
together with the covering `𝔾 → 𝔾/q^{2ℤ}` is precisely a level-`Y` object of §3.4 for
`E_{q²}` once algebraized; it is the natural input for G1.

## 8. Estimate

* A1–A3, B1–B3, C1, D1–D3: the definition, topology, comparison map — 2–4k lines. In progress.
* E1–E3: Galois-theoretic identifications — 4–8k lines.
* F1–F3: orbicurve presentation (translations on the coordinate ring are the main cost) —
  3–6k lines, shared with the étale π₁ work.
* G1: the `ℤ`-quotient for Tate curves — 10k+ lines (Galois theory of `𝒞`, explicit model).
* G2: not feasible without Berkovich geometry or the semistable reduction theorem for curves;
  it is a literature citation in this design.

## 9. Semistable reduction of finite étale covers of `E_q ∖ S` (the common blocker)

**What is needed.** Let `K` be a complete discretely valued field of characteristic `0` with
residue characteristic `p ≥ 0` (IUT: finite extensions of `ℚ_p`, `p = 2` allowed), `E_q` a Tate
curve, `S ⊆ E_q(K̄)` finite and Galois stable, `Y = E_q ∖ S`. Both the non-degeneracy witness
(§5.1, step 4) and André's identification (§4, steps 1–2) need:

> **(SSR)** for every finite étale `T → Y` there is a finite extension `K'/K` such that the smooth
> compactification `T̄_{K'}` has a semistable model over `O_{K'}` (in which the closure of the
> boundary `T̄ ∖ T` consists of disjoint sections in the smooth locus), and these models can be
> chosen compatibly with a given model of `Ȳ` (dominating the normalization of a model of `Ȳ` in
> `T̄`).

`T` is an arbitrary curve (arbitrary genus, arbitrary — in particular wild — ramification of
`T̄ → Ē_q` over `S`); no special structure of `Y` survives in `T` except that `Y` itself is a
Mumford curve. So (SSR) is the full semistable reduction theorem for curves, in the form
"(potential) semistable reduction of an arbitrary smooth projective curve over `K`", plus the
compatibility (which follows from the existence of the *stable* model and its functoriality,
Liu–Lorenzini).

### 9.1 Routes

| Route | Idea | Needs (not in Mathlib / our libraries) | Coverage |
|---|---|---|---|
| **Deligne–Mumford via Jacobians** (DM 1969, Grothendieck SGA 7 IX) | `C` has semistable reduction iff `Jac(C)` has semiabelian reduction; for abelian varieties inertia acts quasi-unipotently on `T_ℓ` (Grothendieck's monodromy theorem), unipotently after a finite extension | Jacobians (Picard scheme), Néron models (and Raynaud's `Pic⁰` of a regular model = identity component of the Néron model), `ℓ`-adic cohomology/Tate modules of Jacobians, Grothendieck's orthogonality/criterion | complete; the heaviest by far |
| **Artin–Winters** (Liu, *Algebraic Geometry and Arithmetic Curves*, Ch. 10) | take a regular model (Lipman desingularization of excellent surfaces), base change by a tame extension of degree `N` (`N` divisible enough), resolve again; the combinatorics of intersection matrices of fibres forces semistability after finitely many steps (uses a bound on the multiplicities via `g`) | Lipman's resolution of 2-dimensional excellent schemes, intersection theory on regular arithmetic surfaces, Castelnuovo contraction, adjunction; in residue char `p` the wild part uses the `p`-rank bound | complete (char-0 generic fibre); very heavy |
| **Temkin / valuation-theoretic** (Temkin, *Stable modification of relative curves*, 2010; also Ducros, Baldassarri–Poineau) | work over `C = K̄^`: the curve's Berkovich/Zariski–Riemann space; the genus formula `g = Σ_x g(x) + b₁(Γ) + …` over type-2 points; finiteness of points with positive residue genus; the `stability` of `C` (Grauert–Remmert: complete algebraically closed fields are *defectless*) gives that finitely many type-2 points carry all genus; a semistable vertex set exists; descend to a finite `K'` | defectlessness (stability) of complete algebraically closed fields, reduction of type-2 points (residue curves of divisorial valuations of `K̄(C)`), Riemann–Hurwitz for residue curves / genus inequality, Berkovich skeleta or Zariski–Riemann spaces | complete; mostly valuation theory + curves over fields — no arithmetic surfaces |
| **Coleman; Liu's "via stable models of covers"** | reduce to covers of `ℙ¹`, analyse by wide opens / residue-disc covers | rigid analytic geometry (wide opens), Coleman's `p`-adic integration-level analysis | complete; needs rigid geometry |
| **Lehr–Matignon, Obus–Wewers, Rüth (Mac Lane valuations)** | explicit semistable reduction of cyclic `p`-covers / superelliptic curves via inductive valuations | Mac Lane's inductive valuations, explicit Newton-polygon computations | only special covers (cyclic, superelliptic) — not all `T` |
| **Tame route** (Raynaud; Grothendieck–Murre; Liu Prop. 10.4.xx; Saïdi) | if `T → Y` has degree prime to `p`, the normalization of a semistable model of `Ȳ` (marked at `S`) in `T̄`, after the tame base change `π ↦ π^{1/m}`, is semistable: locally it is the normalization of a node `uv = π^n` or of a smooth point in a Kummer extension `u^{1/m}` — toric computations (Abhyankar's lemma) | normalization of explicit toric rings, Abhyankar's lemma, Zariski–Nagata purity for the smooth locus, the tame specialization theorem (SGA 1 XIII) to know `T` is Kummer-like at the nodes | only covers of degree prime to `p` (enough for the pro-`p'` tempered group of Mochizuki, **not** for André's full group) |
| **Mumford-curve specific (Schottky)** | `Y^an = (𝔾_m ∖ …)/q^ℤ`; covers `T` that are topological or have good reduction are explicit | Schottky uniformization of `Y` | only topological covers and "good" finite covers; a general `T` is not a Mumford curve, so this does not give (SSR) |

### 9.2 Assessment and plan

* No route avoids a large development. The **tame route** is the only one whose inputs are
  concrete commutative algebra; it gives (SSR) for `p ∤ deg(T/Y)` (and suffices for the
  pro-`p'` tempered group and for Mochizuki's combinatorial description), and is a sub-step of
  every other route (all of them finish by a tame base change). The **Temkin route** is the most
  plausible complete route in the long run: it needs valuation theory of function fields of curves
  (residue curves of divisorial valuations, defectlessness of `C_p`), which fits Mathlib's
  existing valuation library and the `ValuationSubring` machinery already used here, and no
  arithmetic surfaces, Néron models or rigid geometry.
* Implementation starts with the **local tame lemma** (common to the tame and Temkin routes):
  over a normal domain `O'` with `ϖ ∈ O'`, the integral closure of the node
  `O'[u, v]/(uv − ϖ^{mn})` in the Kummer extension obtained by adjoining `w` with `w^m = u` is
  the node `O'[w, z]/(wz − ϖ^n)` (`z = v^{1/m} = ϖ^n / w`), and the analogous statement at a
  smooth point `O'[u]` with the branch divisor `u = 0`. Status: **proved** for `O'` an
  integrally closed domain and `ϖ^n` replaced by any `c ≠ 0` (`SemistableReduction/Node`,
  `NodeNormal`, `TameLocal`: `Node.kummer_isIntegralClosure`, `smoothKummer_isIntegralClosure`).
* Order after that: (i) Abhyankar's lemma for DVRs (tame extensions become unramified after
  adjoining roots of the uniformizer) — **proved** (`SemistableReduction/RootOfUniformizer`,
  `RootOfUnit`, `AbhyankarLocal`, `Abhyankar`): for `O` a DVR, `L/K` finite separable, `B` the
  integral closure, tame at every maximal ideal with `e(𝔓) ∣ e`, `e ∈ O^×`, and `F = L[y]`,
  `y^e = ϖ`, the integral closure `B'` of `O` in `F` is étale over the DVR
  `O' = O[Y]/(Y^e − ϖ)` (`Abhyankar.etale`; also `isUnramifiedAt`, `ramificationIdx_eq_one`,
  `maximalIdeal_atPrime_eq_span`). No henselization: at `𝔔 | 𝔓`, `ϖ = uπ^n` in `B_𝔓`,
  `z = y^m/π` has `z^n = u`, and `B_𝔓[y, z] mod y` is a quotient of `κ(𝔓)[X]/(X^n − ū)`
  (`Abhyankar.maximalIdeal_eq_span_and_isSeparable_of_pow_eq`). Also for the whole base change:
  the integral closure of `O'` in `L ⊗_K K' = L[Y] ⧸ (Y ^ e − ϖ)` (and in any reduced finite
  `L`-algebra generated by a root of `ϖ`) is étale over `O'`
  (`SemistableReduction/AbhyankarProduct`: `Abhyankar.etale_integralClosure`,
  `etale_integralClosure_adjoinRoot`; via `IsArtinianRing.equivPi` and `integralClosurePiEquiv`);
  (ii) normalization of a semistable model in a tame cover is
  semistable after tame base change (local-to-global via the `ModelCode` framework and Mathlib's
  relative normalization). Status of the ring-level layers: (a) **done**
  (`SemistableReduction/LocalModel`): `IsEtaleLocallyAt O M 𝔭` (common étale neighbourhood),
  `IsSemistableAt ϖ 𝔭` (étale-locally `Node O (ϖ ^ n)` or `O[u]`), `IsSemistable`; the models are
  semistable, semistability ascends along étale maps (`of_etale`, via
  `exists_isPrime_tensorProduct`) and descends from étale neighbourhoods; (b) **done**
  (`SemistableReduction/EtaleBaseChange`): for `A → A'` étale and `B` the integral closure of `A`
  in `L`, `A' ⊗_A B` is the integral closure of `A'` in `A' ⊗_A L`
  (`isIntegralClosure_tensorProduct`, from Mathlib's smooth base change of integral closures);
  (c) the local structure of a tame cover at a node / on the branch divisor is to come from the
  valuative route (no Kummer/tame-purity hypothesis is introduced); (iii) defectlessness of `C_p`-type fields and residue curves of
  divisorial valuations (Temkin route); (iv) the genus formula and finiteness of type-2 points of
  positive genus; (v) (SSR).

### 9.3 The wild case: choice of route and lemma-level blueprint

**Choice.** Deligne–Mumford needs Jacobians, Néron models, Raynaud's `Pic⁰` theorem and
`ℓ`-adic cohomology of abelian varieties: several independent libraries, none started. The
"cover-specific" routes (Lehr–Matignon, Obus–Wewers, Raynaud's `p`-cyclic analysis) only treat
special Galois groups; an induction along a solvable filtration fails because Galois groups of
covers of `E_q ∖ S` are arbitrary finite groups (every finite group occurs over `K̄(E)`), and
already the `ℤ/p` step needs the full degeneration-data theory. We therefore follow the
**valuative route** (Temkin, *Stable modification of relative curves*, J. Alg. Geom. 2010; Ducros;
Baldassarri–Poineau; exposition: Temkin's "Topological transcendence degree"), in the form
"semistable vertex sets" (Baker–Payne–Rabinoff, *On the structure of non-archimedean analytic
curves*, 2013) transported to valuation language. Everything is valuation theory of the function
field `F = C(T̄)` of a curve over `C = \widehat{K̄}`, plus the model/valuation dictionary.

Notation: `C` complete algebraically closed, `O_C`, `k = O_C/𝔪` (algebraically closed);
`F/C` a function field of one variable. A **type-2 valuation** of `F` is a valuation `w`
extending `v_C` with value group `|C^×|` and residue field `κ(w)` of transcendence degree 1
over `k` (a function field of a curve over `k`, the **residue curve** `C_w`).

| # | Statement | Remarks / inputs |
|---|---|---|
| W1 | Gauss valuations on `C(x)`: `w_{a,r}(Σ c_i (x−a)^i) = min (v(c_i) + i·r)`, `r ∈ v(C^×)`; they are valuations with residue field `k(x̄)` | explicit; Mathlib has `Polynomial` Gauss norms over normed fields |
| W2 | Every type-2 valuation of `C(x)` is a Gauss valuation `w_{a,r}` | uses: `C` algebraically closed (factor into linear factors) |
| W3 | (**Abhyankar inequality**) for any valuation `w` of `F` extending `v_C`: `trdeg_k κ(w) + rank_ℚ(Γ_w/Γ_C) ≤ 1` | Mathlib-level valuation theory; residue transcendence bounded by the transcendence degree |
| W4 | (**Stability / defectlessness**, Grauert–Remmert) for a finite extension `F'/F` and a type-2 valuation `w` of `F`: `Σ_{w'|w} [κ(w'):κ(w)]·e(w'|w) = [F':F]` | the key analytic input; proof via the `C`-Banach space `F' ⊗ \hat F_w` having an orthogonal basis — Temkin gives an algebraic proof using W2 + Hensel |
| W5 | Model/valuation dictionary: a normal proper `O_C`-model `𝒞` of `T̄` ↔ the finite set of type-2 valuations given by the generic points of `𝒞_s` ("vertex set"); every finite set of type-2 valuations containing a nonempty set is the vertex set of a unique normal model | Bosch–Lütkebohmert; algebraic: normalize a model in which the valuations are divisorial. **Formalized** as Zariski models (§9.6): joins of Gauss lines and their normalizations (M1–M6 proved) |
| W6 | Genus formula: for a finite vertex set `V`, `g(T̄) = Σ_{w ∈ V} g(C_w) + b₁(Γ_V) + (contributions of the complement)`, and `Σ_{w type 2} g(C_w) ≤ g(T̄)`; hence only finitely many `w` have `g(C_w) > 0` | Riemann–Hurwitz for the residue curves + W4 (for `F/C(x)` of degree `d`, `Σ_{w'|w_{a,r}}` of residue degrees `= d`) |
| W7 | (**Semistable vertex set**) there is a finite `V` containing all `w` with `g(C_w) > 0` such that every "connected component of the complement" is an open disc or annulus; in valuation language: every type-2 `w ∉ V` has residue curve `ℙ¹` and at most two "directions" towards `V` | W2 + W6 + a local analysis of residue curves of `F` over `w_{a,r}` via W4 |
| W8 | The model with vertex set `V` (W5) is semistable | local computation at nodes: the complement annuli give local rings `O_C[u,v]/(uv − c)` |
| W9 | Descent: the vertex set, the model and its semistability are defined over a finite extension `K'/K` | §9.8: D1–D3c proved (Gauss data, tree model + its semistability over a DVR, vertex sets of normalizations); D3d–e (residue fields, descent of semistability of normalizations) open |
| W10 | (SSR) for every finite étale `T → Y`, plus compatibility with a model of `Ȳ` (vertex sets pull back: the preimage of `V_Y` in `T̄` is contained in a vertex set of `T̄`) | W7 applied to `V ⊇ preimage` |

Realistic size: W1–W3 small/medium (weeks of agent time), W4 large (the heart; Temkin's
algebraic proof ~20 pages), W5 large (needs blow-ups or the `ModelCode`+normalization
dictionary), W6–W8 large, W9–W10 medium. Status: **W1–W3 proved; W4 proved in mixed characteristic** (`char C = 0`, residue characteristic `p`; §9.4, `SemistableReduction/GaussStability`); **W5: the valuative dictionary (M1–M6) and the semistable tree of `ℙ¹`s (M7) proved** (§9.6); normality and finite type of normalizations over a DVR (M8) proved; the scheme realization (M9) open.
dictionary), W6–W8 large, W9–W10 medium. Status: **W1–W3 proved; W4 proved in mixed characteristic** (`char C = 0`, residue characteristic `p`; §9.4, `SemistableReduction/GaussStability`). **W6 proved** (§9.5): Riemann–Roch spaces and genus (Part R); the genus reduction inequality `Σ g(κ(wᵢ)) ≤ g(F)` for finitely many distinct type-2 valuations and the finiteness of positive-genus type-2 points (`SemistableReduction/TypeTwo`), with the `b₁` refinement over one Gauss point (`SemistableReduction/GenusBetti`).
* W1 (`SemistableReduction/Gauss.lean`): `gauss v a r : Valuation K[X] Γ₀` (multiplicative
  convention, `w(Σ cᵢ(X−a)ⁱ) = max v(cᵢ)·rⁱ`, Gauss lemma `Gauss.sup_mul`), `gaussRat v a r` on
  `RatFunc K` extending `v`; for `v c = r` the residue of `(X − a)/c` is transcendental over
  `κ(v)` (`transcendental_residue_gaussGen`) and generates `κ(w)` (`adjoin_residue_gaussGen_eq_top`).
* W2 (`SemistableReduction/GaussClassification.lean`): `eq_gaussRat` — `K` algebraically closed,
  `w` on `K(X)` with `w|_K = v`, value group `v(K^×)`, `κ(w)` transcendental over `κ(v)` ⇒
  `w = gaussRat v a r`.
* W3 (`SemistableReduction/AbhyankarInequality.lean`): `trdeg_residueField_le`
  (`trdeg_{κ(v)} κ(w) ≤ trdeg_K L` for any extension `w` of `v`), `exists_pow_eq_of_transcendental`
  (`trdeg_K L ≤ 1`, `κ(w)` transcendental ⇒ `Γ_w/Γ_v` torsion), `exists_eq_of_transcendental`
  (`K` alg. closed ⇒ `Γ_w = Γ_v`); `eq_gaussRat'` combines W2 and W3 (no value-group hypothesis).

### 9.4 W4: stability of Gauss-valued rational function fields

**Statement (W4).** `C` algebraically closed, complete for a rank-one valuation `v` (residue field
`k`, algebraically closed; value group `Γ_C` divisible), `F = C(x)`, `w = w_{a,r}` a Gauss
valuation with `r ∈ Γ_C` (after `x ↦ (x − a)/c` we may take `w = w_{0,1}`; residue field `k(x̄)`,
value group `Γ_C`). For every finite `F'/F`: `Σ_{w'|w} e(w'|w) f(w'|w) = [F':F]`. Since `Γ_C` is
divisible, `e(w'|w) = 1` for all `w'` (proved: `ramificationIdx_eq_one_of_divisible`), so W4 says
`Σ_{w'|w} [κ(w') : k(x̄)] = [F':F]`. The case `char k = 0` is Ostrowski's lemma (no defect in
residue characteristic 0); the IUT application (`C = \widehat{\bar K}`, `K/ℚ_p` finite) is the
**mixed characteristic** case `char C = 0`, `char k = p`, which is also the hardest.

**Route comparison.**

| Route | Core mechanism | Infrastructure it needs (Mathlib status) | Verdict |
|---|---|---|---|
| (i) BGR §5.3.2 (Grauert–Remmert, Gruson) | weakly cartesian normed spaces over `C⟨X⟩`, Weierstrass division, "stable" normed fields, `\widehat{Q(T_n)}` | Tate algebras, Weierstrass preparation/division, cartesian/weakly cartesian normed spaces, orthogonal bases (none in Mathlib) | a second library (affinoid algebra theory) before the proof starts; rejected |
| (ii) Temkin, *Stable modification* §4 ("critical cosets" `b + S_{a,s}`) | reduce a defect to an immediate degree-`p` extension of a finite moderately ramified extension; normal form `T^p − aT + b` (both characteristics at once); orthogonal *Schauder* bases `{1} ⊔ U ⊔ U^p ⊔ …` built over a discretely valued `k₀ ⊂ C` with `k̃₀ = k`; closed discs in `𝔸^{1,an}` | Berkovich discs (can be replaced by root estimates + Krasner, which Mathlib has), perturbation lemmas `epsclose`/`fin`, Schauder bases of Banach spaces over a DVR, `\hat⊗`, moderately ramified closure | uniform in the characteristic, but analytic (completed tensor products, Schauder bases); rejected as primary, its critical-coset formulation is kept as a fallback for step F |
| (iii) Kuhlmann, *Elimination of ramification I* (TAMS 2010) §§2–5 | henselized function fields; Galois degree-`p` steps; normal forms of Artin–Schreier (char `p`) and Kummer (char 0) extensions in terms of a lifted *Frobenius-closed basis* of the residue function field (LFC); "inertially generated" fields and change of generator | valuation theory only: henselization, ramification field, Galois theory, Hensel's lemma; no analysis | algebraic, matches our `Valuation`/`ValuationSubring` setting; **chosen**, specialised to `K = C` algebraically closed, rank one, residue-transcendental |
| (iv) Ohm (1983/89), Matignon–Ohm | deduced from BGR 5.3.2 Prop. 3 | same as (i) | rejected |

**Choice and adaptations.** Kuhlmann's route restricted to the case needed here (`K = C`
algebraically closed of rank one, `F = C(x)`, `x` residue-transcendental), with two changes that
fit Mathlib better:

1. **Completion instead of henselization.** Mathlib has completions of valued/normed fields,
   the spectral norm (unique extension of the absolute value to algebraic extensions of a complete
   field), Krasner's lemma (`IsKrasner.of_completeSpace`) and approximation of monic polynomials
   over dense subfields (`Polynomial.exists_monic_and_natDegree_eq_and_norm_map_algebraMap_…`), but
   no henselization. In rank one the completion `\hat F` plays the role of `F^h` (Kuhlmann
   Lemma 2.3/Thm 2.8: `F^h ⊂ \hat F` dense, same finite extensions up to completion).
2. **Inertia group instead of absolute ramification field.** Kuhlmann reduces to degree-`p`
   steps inside `F^r` (needs: `Gal(F^sep/F^r)` is pro-`p`, and `d(E|F) = d(E.N|N)` for `N ⊂ F^r`,
   his [K6]). Here `Γ_F = Γ_C` is divisible, so tame = unramified, and for a finite Galois
   `N/M` it suffices that the inertia group `T` is a `p`-group and `N^T/M` is unramified
   (elementary Kummer argument, D2 below); the remaining extension is a tower of Galois
   extensions of degree `p` (`p`-groups are supersolvable). The base-change invariance is only
   needed for unramified `N`, where it is Hensel's lemma (D4).

Notation below: all valued fields have rank one; `M` henselian means the valuation ring is a
`HenselianLocalRing`; "defectless `L/M`" means `e·f = [L:M]` (unique extension).

**Lemma-level plan.** Sizes are rough Lean line counts.

*A. General valuation theory (route independent).* File `SemistableReduction/FundamentalInequality`.

| # | Statement | Status / API | Size |
|---|---|---|---|
| A1 | `valuation_sum_eq_sup`: `x₁…x_n ∈ O_w` with residues independent over `κ(v)` ⇒ `w(Σ aᵢxᵢ) = max w(aᵢ)` | **proved** (`Valuation.HasExtension`, `IsLocalRing.residue`) | done |
| A2 | `linearIndependent_mul`: residue-independent `xᵢ` and `πⱼ` with values in distinct classes mod `Γ_K` ⇒ `{πⱼ xᵢ}` `K`-independent; `ramificationIdx_mul_inertiaDeg_le`: `e·f ≤ [L:K]` | **proved** (`Subgroup.relIndex`, `Module.finBasis`) | done |
| A3 | `exists_pow_valuation_eq` (values of algebraic elements are torsion mod `Γ_K`), `ramificationIdx_eq_one_of_divisible(')` (`Γ_K` divisible ⇒ `e = 1`) | **proved** (`minpoly`, `pow_left_inj`) | done |
| A4 | towers: `e`, `f` multiplicative in `K ⊂ L ⊂ M`; defectless `M/K` ⇔ `M/L` and `L/K` defectless | **proved** (`SemistableReduction/DefectTower`: `ramificationIdx_tower`, `inertiaDeg_tower`, `defectless_tower_iff`) | done |
| A4' | finiteness for finite `L/K`: `f < ∞`, `e ≠ 0` | **proved** (`finite_residueField`, `ramificationIdx_ne_zero`) | done |
| A5 | distinct extensions of `v` to an algebraic `L` are incomparable; for the global statement: the extensions of `w` to `F'` are finitely many (`≤ [F':F]`) | **not needed**: B3 was done with the bijection; finiteness and `#{w'} = #{Pⱼ}` are `LocalGlobal.finite_extension`, `card_extension` | — |

*B. Global ↔ local (completion).* `F'/F` finite separable (in char `p` reduce first to the
separable case: `F'·F^{1/q} / F^{1/q}` is separable for `q` = inseparable degree, `F^{1/q} = C(x^{1/q})`
is again Gauss-valued with residue `k(x̄^{1/q})`, and sub-extensions of defectless extensions are
defectless by A2).

| # | Statement | API | Size |
|---|---|---|---|
| B1 | `\hat F` := completion of `(C(x), w)`: complete rank-one, `Γ_{\hat F} = Γ_C`, residue `k(x̄)` (dense subfield ⇒ same values and residues) | **proved** in general (`SemistableReduction/DenseCompletion`): for `j : A → B` with dense image into a non-archimedean normed field, `valueGroup_eq_of_denseRange`, `residueEquiv`; hence `ramificationIdx_eq_of_denseRange`, `inertiaDeg_eq_of_denseRange`; for `UniformSpace.Completion F`: ultrametric, nontrivially normed, `completion_valueGroup`, `completionResidueEquiv`; `Valuation.toAbsoluteValue` + `WithAbs` turn a real (e.g. Gauss) valuation into a normed field (`valuation_withAbs`) | done |
| B2 | `F' = F[X]/(P)`, `P = Π Pⱼ` over `\hat F` (distinct, separable); each `\hat F[X]/(Pⱼ)` with the spectral norm is complete, contains `F'` densely, so it is the completion `\hat F'_{wⱼ}` of `F'` at the induced valuation `wⱼ`; `e`, `f` agree | **proved** (`SemistableReduction/LocalGlobal`, any non-archimedean `F`, complete nontrivially normed `K ⊇ F` dense, `F'/F` finite separable): `factors`, `prod_factors`, `sum_natDegree_factors`, `Local K g` (spectral norm), `toLocal`, `denseRange_toLocal`, `extValuation`, `ramificationIdx_extValuation`, `inertiaDeg_extValuation` | done |
| B3 | `j ↦ wⱼ` is a bijection onto the extensions of `w` (kernel of `\hat F ⊗ F' → \hat F'_{w'}` is one `(Pⱼ)`; uniqueness of the extension of a complete rank-one valuation) | **proved**: `extensionEquiv : Factor F K F' ≃ Extension F F'` (extensions = real valuations of `F'` restricting to the norm valuation); surjectivity `exists_eq_extValuation` (complete `(F', w)`, extend `K →` completion by continuity, `spectralNorm_unique_field_norm_ext`), injectivity `extValuation_injective` (approximate a CRT idempotent by elements of `F'`) | done |
| B4 | **W4 from local stability**: if every finite extension of `\hat F` is defectless then `Σ_{w'} e f = Σⱼ deg Pⱼ = [F':F]` | **proved**: `finsum_ramificationIdx_mul_inertiaDeg` (hypothesis on the `Local K g`), `…_of_defectless`, `…_completion` (for `K = UniformSpace.Completion F`) | done |

*C. Hensel toolkit for complete rank-one fields.*

| # | Statement | Size |
|---|---|---|
| C1 | complete rank-one ⇒ `HenselianLocalRing O` (Newton iteration; Mathlib only has the `𝔪`-adic version, useless for dense value groups) | **proved** (`SemistableReduction/HenselComplete`: `henselianLocalRing` for any complete `IsUltrametricDist` normed field) |
| C2 | **proved** (`UnramifiedRoot`: `natDegree_le_inertiaDeg`, `unramified_of_root`; `SemistableReduction/Unramified`: `hensel_lift`, `unramified_of_root_separable` (root of a monic `q` with irreducible separable `q̄`, `[N:M] ≤ deg q` ⇒ `e = 1`, `f = [N:M]`, `κ_N/κ_M` separable, generated by `ȳ`), `exists_adjoin_eq_top_of_unramified` / `exists_unramified_generator` (conversely, `f = [N:M]` with separable `κ_N/κ_M` ⇒ `N = M(y)` with `y` a Hensel root of a monic lift of the minimal polynomial of a primitive `ȳ`), `exists_unramifiedClosure` (if the valuation rings of `N` and of all intermediate fields are Henselian: an intermediate `K` with `K/M` unramified, residue field = separable closure of `κ_M` in `κ_N`, containing every intermediate field `K'` with `f(K'/M) = [K':M]` and `κ_{K'}/κ_M` separable; this is also the uniqueness of unramified lifts inside `N`)). The existence of an unramified lift of an *abstract* finite separable `κ'/κ_M` (outside a given `N`) is not formalized (not needed: G2 only uses the closure inside `M`) | done |
| C3 | **proved** (`SemistableReduction/UniqueExtension`, for `K` complete non-archimedean with `u = NormedField.valuation`, `L/K` algebraic, `w` any extension of `u`): `valuation_le_one_iff` (`w x ≤ 1 ↔ ‖x‖_sp ≤ 1`, spectral norm; via the dominance lemma `not_aeval_eq_zero_of_dominant`), hence `valuationSubring_eq`/`isEquiv` (uniqueness of the extension), `valuation_algEquiv_apply` (`w ∘ σ = w` for `σ ∈ Aut(L/K)`); for `L/K` finite: `L` is complete for the spectral norm (Mathlib `spectralNorm.completeSpace`) and `henselianLocalRing_valuationSubring` (with C1); tower versions `henselianLocalRing_comap`, `valuation_algEquiv_apply'` for `K ⊆ M ⊆ N` (the Henselian/invariance hypotheses of C2, C4, D1–D3) | done |
| C4 | **proved** (`SemistableReduction/UnramifiedBaseChange`): `defect_eq_of_unramified` — for `M ⊆ E, N ⊆ P` finite with `P = E·N`, `N/M` unramified (`f = [N:M]`, separable residue extension) and Henselian valuation rings on `P`, `N` and the intermediate fields of `P/E`: `[E:M]·e(P/N)f(P/N) = [P:N]·e(E/M)f(E/M)`, i.e. `d(E/M) = d(E·N/N)`; `defectless_iff_of_unramified`. Key step `unramified_of_adjoin_simple_root`: `P = E(y)`, `ȳ` a simple root of `q̄` ⇒ `P/E` unramified with separable residue extension (Hensel root of the separable `minpoly ȳ` over `κ_E` plus uniqueness of simple Hensel roots, `mem_of_root_of_residue_mem`); no linear disjointness is needed | done |

*D. Reduction to Galois steps of degree `p`.*

| # | Statement | API | Size |
|---|---|---|---|
| D1 | **proved** (`SemistableReduction/Inertia`, hypothesis `hσ : ∀ σ x, w (σ x) = w x`, supplied by C3 `valuation_algEquiv_apply'`): `galAction` (`G = Aut(N/M)` acts on `O_N`), `residueHom : G →* Aut(κ_N/κ_M)`, `inertia u hσ` its kernel, `mem_inertia_iff` (`σ ∈ T ↔ ∀ x ∈ O_N, w(σx − x) < 1`); for `N/M` finite Galois `residueHom_surjective`, `normal_residueField` | `Ideal.Quotient.stabilizerHom_surjective`, `Algebra.IsInvariant` | done |
| D2 | **proved** (Kummer step `UnramifiedRoot.kummer_unramified`; `SemistableReduction/Inertia`: `notMem_inertia_of_orderOf_eq_prime`, `isPGroup_inertia` — if `Γ_M` is divisible and `M` contains a primitive `ℓ`-th root of unity for every prime `ℓ` invertible in `κ_M`, then `T` is a `ringChar κ_M`-group). The proof needs no Hensel: an element `σ ∈ T` of prime order `ℓ ≠ p` has an eigenvector `σθ = ζθ` (`minpoly_algEquiv_toLinearMap`), normalized to `w θ = 1` by divisibility, and `w(σθ − θ) < 1` forces `ζ̄ = 1`, contradicting `Σ ζ^i = 0`, `ℓ ≠ 0` in `κ_M` | `minpoly_algEquiv_toLinearMap`, `Module.End.hasEigenvalue_of_isRoot` | done |
| D3 | **proved** (`SemistableReduction/Inertia`): `isPurelyInseparable_residueField_fixedField` (`κ_N/κ_{N^T}` purely inseparable: D1 for `N/N^T` has trivial image, and a normal extension with trivial automorphism group has separable degree 1), `unramified_fixedField_inertia` (`e(N^T/M) = 1`, `f(N^T/M) = [N^T:M]`, `κ_{N^T}/κ_M` separable: `|Aut(κ_N/κ_M)| = [G:T] = [N^T:M]` is the separable degree of `κ_N/κ_M`, which equals that of `κ_{N^T}/κ_M` and is `≤ f(N^T/M) ≤ [N^T:M]`) | D1, `Normal.algHomEquivAut`, separable degree | done |
| D4 | **proved** (`SemistableReduction/PGroupChain`): `exists_normal_relIndex_eq` (a proper subgroup of a finite `p`-group is normal of index `p` in a larger subgroup; Sylow `exists_subgroup_card_pow_succ` + `normal_of_index_eq_minFac_card`), `exists_chain` (`H = H₀ ≤ H₁ ≤ ⋯ ≤ H_m = T`, `Hᵢ ◁ H_{i+1}` of index `p`) | `IsPGroup`, Sylow | done |

*E. Frobenius-closed bases of the residue function field* (`char k = p`, `k` algebraically
closed, `κ` a function field of one variable over `k`).

| # | Statement | Size |
|---|---|---|
| E1 | a "pole-order" function `‖·‖ : κ → ℕ` with `‖f+g‖ ≤ max`, `‖cf‖ ≤ ‖f‖` (`c ∈ k`), `‖f^p‖ = p‖f‖`, `‖f‖ = 0 ⇔ f ∈ k`: maximal pole order over the places of `κ/k` (needs: places are DVRs, only finitely many poles, a non-constant has a pole — Chevalley extension `ValuationSubring`) — shared with W3/W5/W6 (residue curves) | **proved** (`SemistableReduction/CurvePlace`: `IsCurveFunctionField`, `CurvePlace` = valuation subrings `≠ κ` containing `k`, `CurvePlace.isDiscreteValuationRing`, normalized `CurvePlace.valuation : Valuation κ ℤᵐ⁰`, `poleOrder`, `poleNorm` with `poleNorm_add_le`, `poleNorm_smul_le`, `poleNorm_pow`, `poleNorm_eq_zero_iff`; finiteness of poles is replaced by a uniform bound on pole orders, `CurvePlace.exists_valuation_le`: `ord_P(x − α), ord_P(x⁻¹) ≤ [κ : k(x)]` by the fundamental inequality) |
| E2 | (Temkin, Lemma `basislem`; Kuhlmann [K5, Thm 10]) there is `U ⊂ κ` with `B = {1} ⊔ U ⊔ U^p ⊔ U^{p²} ⊔ …` a `k`-basis of `κ` and `Span_k U ∩ κ^p = 0` (choose `U_n` lifting a basis of `V_n/V_{n−1}`, `V_n` = image of `{‖f‖ ≤ n}` in `κ/κ^p`; termination by `‖fᵢ‖ ≤ ‖f‖/pⁱ`); consequences: `Span U ∩ ℘(κ) = 0`, `Span U ∩ (κ^p + k) = 0` (Kuhlmann Lemma 4.8) | **proved** (`SemistableReduction/FrobeniusBasis`: structure `FrobeniusBasis k κ p` = family `u : ι → κ` with a `Module.Basis (Option (ℕ × ι)) k κ` given by `none ↦ 1`, `(i, q) ↦ u_q ^ p ^ i`, `eq_zero_of_eq_pow` (`Span u ∩ κ^p = 0`), `eq_zero_of_eq_pow_sub` (`Span u ∩ ℘(κ) = 0`), `eq_zero_of_eq_pow_add_algebraMap`, `u_notMem_pthPowers`; existence `IsFrobeniusNorm.nonempty_frobeniusBasis` for any `k` perfect with an abstract norm `IsFrobeniusNorm`, and `nonempty_frobeniusBasis` for function fields of one variable over algebraically closed `k` via `isFrobeniusNorm_poleNorm`; `℘`-part by the norm: `f = g^p − g ≠ 0` gives `p‖g‖ ≤ ‖g‖`) |

*F. Degree-`p` Galois extensions of inertially generated fields.* `M` is **inertially generated**
if `M` is a finite unramified extension of `\widehat{C(z)} ⊂ M` for some `z ∈ M` with `z̄`
transcendental over `k` (Kuhlmann §2.4). Then `Γ_M = Γ_C`, `κ_M/k(z̄)` finite separable.

| # | Statement | Size |
|---|---|---|
| F1 | (char 0) a discretely valued subfield `K₀ ⊂ C` with `v(K₀^×) = ℤ·v(p)` and residue field `k` (Zorn over such subfields: a maximal one has residue field `k`, since transcendental residues lift by A1, separable ones by Hensel in `C` + A2, purely inseparable ones by `p`-th roots in `C` + A2). In char `p` instead: a coefficient field `k ↪ C` (Teichmüller) and `κ_M ↪ M` by Hensel (Kuhlmann Lemma 4.10) | **proved** (char 0; `SemistableReduction/DiscreteCoefficients`): `exists_isDiscrete_residueSubfield_eq_top` (`K₀` with `‖K₀^×‖ ⊆ ‖p‖^ℤ`, `residueSubfield K₀ = ⊤`; Zorn from `ℚ`, `isDiscrete_bot`); general tools: `residueSubfield`, A1 over subfields `norm_sum_eq_sup'`, `isDiscrete_adjoin_of_transcendental`, `isDiscrete_adjoin_of_root` (the algebraic case needs no Hensel/separability: a lift of the minimal polynomial has a root near any lift, `exists_root_norm_sub_lt_one`), `isAlgClosed_residueField`. The char `p` variant (Teichmüller coefficient field) is not done (F3 skipped) |
| F2 | (LFC, Kuhlmann Lemmas 4.9–4.11) lift `B` of E2 to `𝓑 ⊂ M`: a valuation basis (orthonormal: `|Σ cᵦ b| = max |cᵦ|`, from A1) with `𝓑^p ⊂ 𝓑` whose `C`-span is dense in `M`; density from the discreteness of `K₀`/the coefficient field (iterating residue approximations converges) | **proved** (char 0; `SemistableReduction/InertiallyGenerated`): `IsInertiallyGenerated C z` (`‖z‖ ≤ 1`, `z̄` transcendental over `k`, `M` finite over `M₁ = genClosure C z` (closure of `C(z)`), `κ_M/κ_{M₁}` finite separable, `[M:M₁] ≤ [κ_M:κ_{M₁}]`); Gauss norm `nnnorm_aeval_eq`, `residueSubfield_genClosure` (`κ_{M₁} = k(z̄)`); **F2** `nonempty_liftedFrobeniusBasis` (`C` algebraically closed of char 0, `M` complete): `K₀` (F1) → `K₁ = K₀(z)` → Hensel lift `y'` of a primitive `ȳ` of `κ_M/k(z̄)` → `F₀ = K₁(y')` discrete with residue field `κ_M`; lifts `u_q ∈ F₀` of a Frobenius-closed basis (E2); density: `mem_topologicalClosure_of_isDiscrete` (`p`-adic expansion in `F₀`), `inv_mem_topologicalClosure` (closure of `C[F₀]` is a field), `M = M₁[y']` by A1 over `M₁` and the degree bound |
| F3 | **Artin–Schreier normal form** (char `p`, Kuhlmann Prop. 4.12): `E = M(ϑ)`, `ϑ^p − ϑ = a`; modulo `℘(M)` and elements of value `< 1` (Hensel) write `a = Σ cᵢuᵢ`, `uᵢ ∈ U` (push `c u^{p^i} ↦ c^{1/p} u^{p^{i−1}}`, `C` perfect); then the residue extension has degree `p` (inseparable if some `|cᵢ| > 1`, separable otherwise), so `E/M` is defectless | **skipped** (only needed for `char C = p`; the IUT case is char 0). The residue tests of F4 (`le_inertiaDeg_of_insep/_of_sep`, `irreducible_X_pow_sub_X_sub_C`) and the Frobenius-basis bookkeeping would carry over; missing: a coefficient field `k ↪ C` and `κ_M ↪ M` (char-`p` F1/F2) |
| F4 | **Kummer normal form** (char 0, `ζ_p ∈ C`, Kuhlmann Prop. 4.13 + Lemmas 2.10–2.12 on `p`-th roots of 1-units: `1 + b` is a `p`-th power if `v(b) > p v(p)/(p−1)`; substitution `X = γY + 1`, `γ^{p−1} = −p`): `E = M(ϑ)`, `ϑ^p = r·u`, `r = 1` or `r̄ ∉ κ^p`, `u = 1 + Σ cᵢuᵢ` in normal form; then `[κ_E : κ_M] = p`, so `E/M` is defectless | **proved** for any complete `M ⊇ C` (`C` algebraically closed) with a lifted Frobenius-closed basis (`KummerNormalForm.LiftedFrobeniusBasis`: `B` of E2, lifts `u_q`, dense `C`-span of `{1} ⊔ {u_q^{p^n}}`). `SemistableReduction/PthPower`: normed Hensel `exists_root`, Lemma 2.11 `exists_pow_eq_one_add`, Cor. 2.12 a/d `exists_eq_mul_pow`, `exists_eq_mul_pow_of_pow`. `SemistableReduction/KummerNormalForm`: Artin–Schreier irreducibility `irreducible_X_pow_sub_X_sub_C`; residue tests `le_inertiaDeg_of_insep`/`le_inertiaDeg_of_sep` (`χ = (ϑ−1)/t` root of a monic integral polynomial with reduction `X^p − w̄` resp. `X^p − X − w̄`); orthonormality `nnnorm_val` (A1); the procedure `phase1_step`/`phase1` (all `p`-th-power terms with `‖c‖ ≥ ‖p‖` removed at once, error contracts by `max ρ ‖p^{1/p}‖ < 1`, re-expanded by density — this replaces Kuhlmann's monomial bookkeeping, which does not apply to products of basis elements), `remove_const`, `phase2` (Cor. 2.12 d, induction on Frobenius depth), `visible_of_leading`, `exists_visible`; **F4**: `le_inertiaDeg_of_pow_eq` (`f ≥ p`), `defectless_of_pow_eq` (`e = 1`, `f = [E:M] = p`) |
| F5 | **(DP)** every Galois extension of degree `p` of an inertially generated `M` (and, in char `p`, every purely inseparable one: Kuhlmann Prop. 3.1) is defectless | F3/F4 | **proved** in char 0 (`SemistableReduction/KummerDefectless`: `defectless_of_isGalois`, `ramificationIdx_eq_one_and_inertiaDeg_eq`: for `C` algebraically closed of char 0 with `‖p‖ < 1`, `M` complete and inertially generated, `E/M` Galois of degree `p`, any valuation `w` on `E` extending the norm of `M`: `e = 1`, `f = [E:M] = p`; Kummer theory `exists_root_adjoin_eq_top_of_isCyclic` + F2 + F4). The char `p` and purely inseparable parts are not done (F3 skipped) |

*G. Assembly (Kuhlmann §5, residue-transcendental case).*

| # | Statement | Size |
|---|---|---|
| G1 | an inertially generated `M` has no proper immediate finite extension: for `E/M` immediate, `N` its Galois closure, `M₀ = N^T` (D3; unramified, so inertially generated with the same `z`); `d(E/M) = d(E·M₀/M₀)` (C4); `E·M₀ = N^H` with a D4-chain from `H` to `T`, the top step is Galois of degree `p` over `M₀` hence defectless (F5), so `d(E·M₀/M₀) < [E·M₀:M₀] ≤ [E:M]` | **proved** (char 0; `SemistableReduction/NoImmediate`, adapters in `SemistableReduction/NormedTower`; all fields normed, valuations `NormedField.valuation`): `IsGaussComplete C x` (`K` = closure of `C(x)`, `‖x‖ ≤ 1`, `x̄` transcendental; e.g. `genField C z`, `isGaussComplete_genField`); `isInertiallyGenerated_of_unramified` (a finite unramified `B/K` is inertially generated by `x`); `exists_norm_eq`/`exists_valuation_pow_eq` (values of inertially generated fields = values of `C`, via F2); wild step `eq_bot_of_isPurelyInseparable` (`M₀` inertially generated, `N/M₀` Galois with purely inseparable residue extension, `f(X/M₀) = 1` ⇒ `X = M₀`; D2 + D4 + F5); **G1'** `inertiaDeg_eq_finrank_of_isSeparable` (`K` Gauss-complete, `B/K` finite with `κ_B/κ_K` separable ⇒ `f(B/K) = [B:K]`: `B ⊆ K_T` because `K_T(B) ⊆ B(y)` (`y` a Hensel generator of `K_T/K`, C4 key step) has residues separable over `κ_K`, hence in `κ_{K_T}`, and the wild step applies over `K_T`, which is inertially generated); **G1** `finrank_eq_one_of_immediate` (any valuation `w` on `E` with `f(w/M) = 1`, via C3 `valuationSubring_eq`). The C4 base change is not needed (replaced by the residue-separability argument) |
| G2 | every finite `M/\hat F` is inertially generated: choose `z ∈ O_M` with `κ_M/k(z̄)` separable (a separating transcendence basis of `κ_M/k`, `k` perfect); `M` is finite over the closure `\widehat{C(z)}` of `C(z)` in `M` (take a dense function field `F_M ⊂ M` via Krasner + polynomial approximation and `z ∈ F_M`; the restriction of the valuation to `C(z)` is the Gauss valuation — W1/W2); `M` is immediate over the unramified closure `M'` of `\widehat{C(z)}` (C2, `Γ_M = Γ_C`), so `M = M'` by G1 | **proved** (char 0; `SemistableReduction/ChangeOfGenerator`): **G2** `exists_isInertiallyGenerated` (`M ⊇ C` complete, `‖z‖ ≤ 1`, `z̄` transcendental, `M` finite over `genClosure C z` ⇒ `∃ z'`, `IsInertiallyGenerated C z'`); `exists_transcendental_isSeparable` (separating element, from Mathlib's `exists_isTranscendenceBasis_and_isSeparable_of_perfectField` and a cardinality count of transcendence bases); `exists_isAlgebraic_adjoin_eq_top` (Krasner: `M = \widehat{C(z)}(θ)` with `θ` algebraic over `C(z)`, via Mathlib's approximation of monic polynomials over dense subfields, continuity of roots and `IsKrasner`, in the algebraic closure of `M` with the spectral norm); exchange `isAlgebraic_adjoin_of_isAlgebraic` and `isAlgebraic_adjoin_trans` (the algebraic matroid); `M` finite over `\widehat{C(z')}` since `\widehat{C(z')}(z, θ)` is complete, hence closed, and contains the dense `C(z, θ)`; then G1' |
| G3 | **local stability**: every finite `E/\hat F` is defectless — Galois closure `N`, `N^T/\hat F` unramified (D3), `N/N^T` a D4-tower of Galois degree-`p` steps whose bases are finite over `\hat F`, hence inertially generated (G2), hence defectless (F5); multiplicativity (A4) | **proved** (char 0; `SemistableReduction/LocalStability`): `IsGaussFinite C B` (finite over the closure of `C(z)`, `z̄` transcendental; passes to finite extensions, `IsGaussFinite.of_finite`); `exists_intermediateField_inertiaDeg_eq` (reduction step: `N^T ≠ B` unramified by D3, or else `Gal(N/B)` is a `p`-group (D2, with the values of `B` those of `C`) and the fixed field of a normal subgroup of index `p` (D4) is defectless by F5, `B` being inertially generated by G2); `inertiaDeg_eq_finrank_of_isGalois` (strong induction on `[N:B]`, the bases change along the induction); **G3** `ramificationIdx_eq_one_and_inertiaDeg_eq` (normed `L/K`) and `ramificationIdx_mul_inertiaDeg_eq` (any valuation `w` on `E/K` extending that of `K`), `K` Gauss-complete, via the normed Galois closure and A4 |
| G4 | **W4** = B4 + G3 | **proved** (char 0; `SemistableReduction/GaussStability`): `GaussField a r` (= `WithAbs w_{a,r}`, a nontrivially normed `C`-algebra), `isGaussComplete_genK` (its completion is Gauss-complete, generated by `(X − a)/c`, W1), `finsum_ramificationIdx_mul_inertiaDeg_eq_withAbs` (B4 `…_completion` + G3) and **W4** `finsum_ramificationIdx_mul_inertiaDeg_eq`: `C` algebraically closed, char 0, `‖p‖ < 1` (completeness of `C` is not needed), `v c = r`, `F'/C(X)` finite separable ⇒ `∑ᶠ w' : GaussExtension a r F', e(w'/w)·f(w'/w) = [F' : C(X)]` (sum over the real valuations of `F'` restricting to `gaussRat v a r`) |

**Estimate.** A ≈ 1.2k (0.6k done), B ≈ 1.7k, C ≈ 1.4k, D ≈ 1.1k, E ≈ 1.3k (E1 overlaps with
the residue-curve infrastructure W3/W5/W6), F ≈ 3.2k (F4, the mixed-characteristic Kummer normal
form, is the single largest and most delicate item), G ≈ 1.0k: **≈ 11k lines** in total, i.e.
of the order of the whole Abhyankar/tame development several times over. The critical path for
the IUT application is A → C → D → (E, F1, F2, F4) → G → B; F3 and the inseparable parts of B/F5 are
only needed for `char C = p`.

**Status. W4 is proved in mixed characteristic (the IUT case)**: G1–G4 (`SemistableReduction/NormedTower`, `SemistableReduction/NoImmediate`, `SemistableReduction/ChangeOfGenerator`, `SemistableReduction/LocalStability`, `SemistableReduction/GaussStability`; main theorem `GaussStability.finsum_ramificationIdx_mul_inertiaDeg_eq`). Only the equal-characteristic case (`char C = p`: F3, the inseparable parts of B/F5) remains open. A1–A3 proved (`SemistableReduction/FundamentalInequality`: `valuation_sum_eq_sup`, F (mixed characteristic, the IUT case) proved: F1 (`SemistableReduction/DiscreteCoefficients`), F2 (`SemistableReduction/InertiallyGenerated`, with the definition `IsInertiallyGenerated`), F4 (`SemistableReduction/PthPower`, `SemistableReduction/KummerNormalForm`), F5 (`SemistableReduction/KummerDefectless`); F3 (char `p`) skipped. Note for G2: `IsInertiallyGenerated C z` asks for `‖z‖ ≤ 1` with `z̄` transcendental over `k`, `[M : M₁] < ∞`, `κ_M/κ_{M₁}` finite separable and `[M : M₁] ≤ [κ_M : κ_{M₁}]` (`M₁ = genClosure C z`; `κ_{M₁} = k(z̄)` is `residueSubfield_genClosure`), stated with `DiscreteCoefficients.residueSubfield` for residue fields of subfields.
`linearIndependent_of_residue`, `linearIndependent_mul`, `ramificationIdx_mul_inertiaDeg_le`,
`exists_pow_valuation_eq`, `ramificationIdx_eq_one_of_divisible`); A4 proved (`SemistableReduction/DefectTower`); C1 proved (`SemistableReduction/HenselComplete`); E1 proved (`SemistableReduction/CurvePlace`); E2 proved (`SemistableReduction/FrobeniusBasis`). B1 proved (`SemistableReduction/DenseCompletion`); B2–B4 proved (`SemistableReduction/LocalGlobal`), for any non-archimedean normed field `F` and finite separable `F'/F`; A5 not needed. For the Gauss valuation take `F = WithAbs (gaussRat v a r).toAbsoluteValue` with `v = NormedField.valuation` of `C` (real-valued). Remaining in B for char `p`: the reduction of inseparable `F'/F` to the separable case. C2 proved (`SemistableReduction/UnramifiedRoot`, `SemistableReduction/Unramified`); C3 proved (`SemistableReduction/UniqueExtension`); C4 proved (`SemistableReduction/UnramifiedBaseChange`); D1–D3 proved (`SemistableReduction/Inertia`); D4 proved (`SemistableReduction/PGroupChain`). Layers C and D are complete; the Henselian and Galois-invariance hypotheses of C2/C4/D1–D3 are discharged over a complete base by C3 (`henselianLocalRing_valuationSubring`, `henselianLocalRing_comap`, `valuation_algEquiv_apply'`).

### 9.7 The W10 interface

**Targeted W10 statement: `Statement.StrongA`** (`SemistableReduction/StrongA.lean`). This is the
exact form that Theorem A (`andreEquiv`, branch `wp-andre`) consumes.

* **Inputs:** `K` complete discretely valued of characteristic `0` and **mixed characteristic**
  (`(p : O) ∈ 𝔪_O` for a prime `p`) with **perfect residue field**; `R` a smooth **domain** of dimension `1` (without
  equidimensionality the statement is false: `R = K[t] × K`);
  `B` finite étale over `R`; a finite group `G` acting `K`-linearly on `B`; finitely many
  `O`-models `c₀ i` with maps `j₀ i` over `O`.
* **Outputs:**
  * a finite Galois `K'/K`, with `O'` a DVR over `O` and a uniformizer `ϖ'`;
  * a semistable `c' : ModelCode O'`, and `c : ModelCode O` isomorphic to `c'` over `O`;
  * a scheme-theoretically dominant `j : Spec (K' ⊗ B) ⟶ c` over `O`;
  * a `G × Gal(K'/K)`-action on `c` over `O`, with `j` equivariant;
  * domination of the `c₀ i`, compatible with the `j₀ i`.
* **No x-line input:** the W10 proof builds a finite x-line internally, by Noether
  normalization (`exists_finite_aeval`, `Setup/NoetherLine.lean`).
* **`StrongComponent → StrongA`** is proved (`Statement.strongA_of_strongComponent`).

`Statement`, `Strong`, `Simultaneous`, `StrongComponent`, `HarmonicGeneral` and `HarmonicX` are
**untargeted**: they are kept for Theorem B, which is parked (Blueprint §10.3.7).

`SemistableReduction.Statement : Prop` (`SemistableReduction/Statement.lean`) is the exact form of
W10 targeted by the W-chain and consumed by §4 (André identification) and §5.1 (non-degeneracy):
for a henselian discretely valued `K` of characteristic `0`, a smooth affine curve `Spec R` over
`K` and a finite étale `R`-algebra `B`, there are a finite `K'/K` (valuation subring `O'` over
`O`, uniformizer `ϖ'`), a projective `O'`-model `c` (`ModelCode O'`) that is semistable
(`ModelCode.IsSemistable ϖ' c`: every point has an affine neighbourhood étale-locally a node or
`O'[u]`), and an open immersion `Spec (K' ⊗_K B) ⟶ c` over `Spec O'`. It is a definition only;
downstream branches may take `(h : Statement)` as a hypothesis **as an intermediate**; nothing
merged as genuine may depend on it until W10 is proved. Refinements of the statement (domination of
a given model, equivariance for `Aut_Y(T)`, compatibility in towers) will be added as further
named `Prop`s here when the consumers need them.

`Statement.Strong` (same file) adds the clauses requested by the André identification (§10 on
branch `wp-andre`): `K'/K` Galois; the semistable model as a projective `O`-model `c` (isomorphic
over `O` to the semistable `O'`-model); `j` scheme-theoretically dominant; an action of
`G × Gal(K'/K)` on `c` over `O` with `j` equivariant; domination of finitely many given models;
`dim` of the special fibre `≤ 1`. **W8′** (see below): for compatible
semistable models `𝒯 → 𝒯'`, node thicknesses `n_x/e(K''/K)`, the induced map of dual graphs is
harmonic (nodes to nodes or to points of components), `Y`-lengths `d_x·n_x` are preserved, and
every node of `𝒯'_s` on the image of a component `v` is hit by a node on `v`.

**W8′: harmonic maps of dual graphs** (branch `wp-w8prime`; consumer: Theorem B, B5).

*Dual graphs* (`SemistableReduction/DualGraph.lean`), read off on the special fibre
`Z c = specialFibre c.toSpec` of a `ModelCode`: vertices `components c` (maximal irreducible
subsets of `Z c`); edges the node points `IsNodePt c x` (in `Z c`, not étale-locally `O[u]`) with
thickness `IsNodeOfThickness ϖ c x n` (étale-locally `Node O (ϖ ^ n)`); incidence `x ∈ v`, walks
`Walk c` (`Joins`: self-loops only for nodes on a single component), cycles. Splitness
`IsSplit ϖ c` (`HasSplitNodes`: an étale node chart at a point with residue field `κ(O)`;
`HasGeomIrreducibleComponents`) makes this the geometric dual graph; it is an output of
`Statement.Strong`/`Statement.Simultaneous`. Local degrees `HasLocalDegree ϖ ψ x d`: étale-locally
`ψ^* u' = ε ϖ^a u^d`, `ψ^* v' = ε' ϖ^b v^d`.

*Statements* (`Statement.lean`): `ModelCode.IsHarmonic ϖ ψ` (finite `ψ`: thickness well defined
and `≥ 1`, a node of thickness `n'` maps to a node of thickness `d n'` or to a smooth point on one
component, components onto components, points over nodes are nodes), a clause of
`Statement.Simultaneous`; **`Statement.HarmonicGeneral`** (targeted; `ψ` finite on generic fibres
between split semistable models): (H1) every component over a branch at a node `x'` of
thickness `n'` starts a walk crossing `x'` to the other branch with `∑ dᵢ nᵢ = n'`; (H2) every
crossing walk has `∑ dᵢ nᵢ ≤ n'`; (H3) a node not over a node maps to a point of a single
component. `Statement.Harmonic` (finite `ψ`) and `Statement.Modification` (birational `ψ`) are
superseded and not targeted.

*Proof plan.*

| # | Statement | Status |
|---|---|---|
| H0 | **interfaces** `IsKummerAt` (tame: étale-locally a product of Kummer covers `u₁ = w^{dᵢ}` of the base node, coordinates unit multiples of the Zariski ones) and `IsAnnulusAt ϖ x y d 𝔭` (`AnnulusAt.lean`, shared with W7: étale-locally the singular point of `Node O (ϖ^n)` with `x = ε u'^d`, `y = ε' v'^d`) | **done** |
| H1 | `IsKummerAt.isAnnulusAt`: normalization commutes with étale base change (Mathlib `toIntegralClosure_bijective_of_smooth`) + local tame lemma (`Node.kummer_isIntegralClosure`, any `d`, incl. `p ∣ d`) | **proved** (`KummerNode.lean`) |
| H2 | `IsAnnulusAt.thickness_eq`: `x y = ϖ^N` ⇒ `N = d n`, `n ≥ 1` (flatness of étale charts over the domain `Node`) | **proved** (`AnnulusThickness.lean`) |
| H3 | thickness well defined: `n = min {k : ϖᵏ ∈ J_𝔭}` for the ideal `J` generated by the coordinates of the relations among two minimal generators of `Ω_{A_𝔭/O}` (for `Node`: `J = (u, v)`, relation `v du + u dv`; `Ω` of an étale neighbourhood is the base change, `tensorKaehlerEquivOfFormallyEtale`; independence of the minimal generating pair over a local ring; faithful flatness of local étale maps) | planned, 0.6k |
| H4 | finite case at the Zariski level (W5 models): a point of the normalization over a node chart of the Gauss tree with `IsAnnulusAt` is a node of thickness `N/d`, over a node: the two branches map to the two branches; points over smooth points are smooth (`IsAnnulusAt` / smoothness from W7); components onto components (normalization of a Gauss tree: vertex set = preimage, M6) | planned, 0.5k |
| H5 | **targeted form `Statement.HarmonicW`** (superseded for B5 by `Statement.HarmonicX`, below) (W-models over one x-line, `WModel.lean`; two bases `O' ⊆ O''`, ramification `e`): the arbitrary-model `HarmonicGeneral` needs étale-local positions (fibre products of schemes), so it is untargeted. For W-models positions are global: `pos(W) = W(s)` for the base edge coordinate `s ∈ K(x)`; a node with `s = ε ϖ^α u^d` spans `[α, α + d n]` (`exponent_eq_of_chart`, `IsBranchNode.positions`), so (H2) is the telescoping inequality (`abs_sub_le_sum_of_branchNodes`, **proved** at valuation level, `ZariskiHarmonic.lean`); (H1) monotone walks by edge lifting (points of the normalization over base nodes are nodes, W7 (c); finiteness of `𝒳'_V → 𝒳_V`); (H3) from W7 (c). Input from W7's S9: `IsBranchNode` (node coordinates and the two branch vertices) at every point over a base edge | valuative core done; Zariski assembly planned, 1k |
| H6 | scheme transfer (M9b/M9c: `chartOpen`, `chartEquiv`, `exists_projModelCode_normalization`): node points / components / thicknesses / local degrees of `projModelCode` = those of the Zariski model; discharges `IsHarmonic` (`Simultaneous`) and `HarmonicW` | planned, 1.5k |

**`Statement.HarmonicX`: intrinsic x-lengths (targeted; supersedes `HarmonicW` for B5).**
`HarmonicW` does not serve Theorem B (B5): members of its index system come from independent W10
calls over incomparable bases `K₁`, `K₂`; lengths pulled back from a fixed base vanish on nodes
over smooth points (an annulus mapped by `z ↦ z + ϖ/z` into a disc); degree multiplicativity
would need its own clause. `HarmonicW` stays a targeted intermediate but is **superseded for
B5**. Instead every node gets an **intrinsic x-length** (`XLength.lean`, `XHarmonic.lean`; agreed
with the B5 consumer):

* *Definition (valuation-theoretic, W5 dictionary, no Berkovich spaces).* A node `y` of a model
  of `L` over `O'` with sections `u, v` near `y`, vanishing at `y`, `u v = ϖ'ⁿ`, at the germs
  `P = germs c j y ⊆ L` (`ModelCode.germs`: images of sections near `y`, the Zariski point),
  joins its two branches. Its *interpolating monomial valuations* are the `U_s ⊇ P`,
  `0 ≤ s ≤ n` rational, with `U_s(u) = U_s(ϖ')^s` and transcendental residue of
  `u^{den s}/ϖ'^{num s}` (`IsMonomialPt`; `U_0`, `U_n` the branches). Restricted to the x-line
  they are Gauss valuations `w_{a,r}` (W2; `IsXGauss`, centres `a` algebraic over `K'`, taken in
  `F̄ = AlgebraicClosure L` through extensions `U'_s` of `U_s`, so that folded paths turning into
  non-rational directions are covered), with normalised log radius `ρ` (`r = |ϖ₀|^ρ`,
  `v(ϖ₀) = 1` for the base `O`). **`λ` = total variation of `ρ` along `s ↦ U_s|K̄'(x)`** = sum of
  `|Δ log radius|` over the finitely many monotone pieces, folds included (in the x-tree every
  edge changes the radius, so path length = TV of the log radius). Formally `IsXLength … λ :=
  IsGreatest {∑ |ρ_{i+1} − ρ_i| : chains 0 = s₀ < … < s_m = n}` (`XChain`), on schemes
  `ModelCode.IsXLength ϖ₀ O' ϖ' c j x y λ`.
* *Proved* (`XLength.lean`, `XHarmonic.lean`): `IsLogValue.unique`, `IsXGauss.rho_unique` (the
  radius does not depend on the centre), `IsXLength.unique`, `IsXLength.nonneg`,
  `IsXLength.le_of_chain`, `IsXLength.abs_sub_le` (`λ ≥ |ρ(W₂) − ρ(W₁)|`), `germs_iso` (germs
  invariant under isomorphisms of models compatible with the generic points).
* *Statement* `Statement.HarmonicX`: `K` complete discretely valued, char `0`; `K₁`, `K₂`
  arbitrary finite over `K`; `c` a W-model of `L₁` over `O₁`, `c'` a W-model of `L₂ ⊆ L₁` over
  `O₂`, same x-line `x ∈ L₂`; `ψ : c ⟶ c'` over `Spec O`, `j ≫ ψ = Spec(L₂ → L₁) ≫ j'`; both split,
  semistable, `NoLoops`. Conclusion `ModelCode.IsHarmonicX`: (X0) every node of `c` has an
  x-length and it is `> 0`; (X1) for a node `y'` of `c'` on `w₁' ≠ w₂'` and every component `v`
  over `w₁'` a crossing walk (`Walk.Crosses`) from `v` to a component over `w₂'` with
  `∑ λ(xᵢ) = λ'(y')`; (X2) every such crossing walk has `∑ λ(xᵢ) ≥ λ'(y')`; (X3) a node not over
  a node maps to a point on exactly one component.

**Status: PARKED** (Theorem B is parked; `Statement.HarmonicX` is only needed if B resumes). What is
proved and what remains is recorded row by row below and in the following summary.

*Done* (wp-tempered-hx; XL1 on wp-w8prime):
* XL0, the definitions; XL1 `ModelCode.exists_nodeGerm` (W8′, wp-w8prime `WModelGerm.lean`);
* XL2 interior: uniqueness `NodeGerm.eq_of_isMonomialPt` (`MonomialUnique`), existence
  `NodeGerm.exists_isMonomialPt` (`MonomialExists`, flatness over the node + Chevalley);
* XL3/XL4 unfolded, ring level (`XGauss`, `XLengthUnfolded`): Gauss formula over `K̄` from residue
  transcendence (`valuation_aeval_eq_sup_of_residue`); Gauss centres minimise the distance, so the
  x-radius is centre independent across constant fields (`valuation_sub_le_of_residue`);
  `UnfoldedNodeGerm.isXGauss` (radius `(ord β + α + e s)/e₀`), `UnfoldedNodeGerm.isXLength`
  (`λ = e n / e₀`), `exists_isXLength_pos` (X0 at ring level);
* XL7 (`XHarmonicGlue`): `germs_map`, `map_genericPoint`;
* XL8 interior restriction (`XResidue`, `XLift`): `NodeGerm.isMonomialPt_comap` (monomial points
  of a node over a node restrict to monomial points at `(r + p s) f₂ / f₁`),
  `IsResidueTranscendental.of_algebraic` / `of_pow` / `comap`, `IsLogValue.comap`;
* XL6 partial (W8′, wp-w8prime `NodeBranches.lean`): `IsOrdinaryDoublePoint.eq_unit_mul_of_dvd`
  (the divisor lemma `t = ε ϖ^α w^e`), `dvd_of_branches`, `swap`.

*Remaining* (≈ 3–3.5k lines):
* XL6: the branch valuation subrings `D_{𝔔ᵢ}` with uniqueness of the endpoint monomial points, the
  residue conditions of `UnfoldedNodeGerm`, and the base coordinate `t ∈ P` from `IsUnfolded`
  (Gauss-chart combinatorics), ≈ 0.6k;
* XL5: invariance of `IsXLength` under `u ↦ ε u^k, n ↦ k n` and under `u ↔ v`, ≈ 0.3k;
* component glue (C1) (germs at the generic point of a component are a DVR with a `K'`-rational
  Gauss centre) and (C2) (the branches of a node are its components), ≈ 0.4k;
* X2 (XL9) scheme assembly: telescoping of radii along the walk (centre independence at the ends),
  ≈ 0.3k given the above;
* X1 (XL8) edge lifting: the walk construction (a point of a component over `y'` is a node; zeros
  of the residue of `u'^D/ϖ^N` on contracted components are nodes with higher position; positions
  increase strictly), ≈ 1.5–2k;
* X3 (XL10), ≈ 0.3k.

*Proof plan* (all statements about valuation subrings of `L₁ ⊇ L₂`; scheme ↔ Zariski via H6):

| # | Statement | Inputs | Status |
|---|---|---|---|
| XL0 | definitions, uniqueness, telescoping lower bound, `germs_iso`, `IsMonomialPt.param_unique`; `IsMonomialPt` requires `U(ϖ') < 1`; `IsWModel` requires `L / K'(x)` algebraic (`IsWModelOf`); **`ModelCode.IsUnfolded`** (every node over a node of the Gauss tree, W7 (c)) | — | **done** |
| XL1 | **Zariski node coordinates**: at a node `y` of a W-model with split nodes and no loops, `germs c j y` is a local subring `P ⊆ L` with `NodeGerm O' ϖ P u v n` (`n` the thickness, `u v = ϖⁿ` exactly), `ϖ, u, v ∈ 𝔪_P`, `u` transcendental over `K'`, `P` flat over the node via `(u, v)` (image in `O'[u, v]`), and `u, v` sections over an open `V ∋ y` vanishing at `y` (the `ModelCode.IsXLength` data): `ModelCode.exists_nodeGerm` (`WModelGerm`; W-model charts `exists_wChart`, `WModelChart`: charts of `projModel` generate `L`); ring level `exists_nodeGerm_of_split` (`NodeGermL`) from `exists_exact_node_of_split` (`NodeGerm`: ODP by descent from the étale chart, `NodeDescent`) and `flat_node_of_isOrdinaryDoublePoint`; no loops gives two minimal primes (`NoLoopsPrimes`). Branch valuation subrings `W₁, W₂` and their uniqueness (XL1 (c)/(d)) not done | H3, H6, S9 | **done** (except (c)/(d)); parked |
| XL2 | **monomial points exist and are unique** (interior `0 < s < n`): uniqueness `NodeGerm.eq_of_isMonomialPt` (`MonomialUnique`: monomial points restrict to Gauss points on `K[u]`, `valuation_aeval_eq_sup_of_monomial`, exponent form `gaussExp`; approximation `P = A + J_N` from `P = O + (ϖ, u, v) P`; lower bound from a polynomial relation over `K[u]`; no completions); existence `NodeGerm.exists_isMonomialPt` (`MonomialExists`: a Gauss point of radius one in `g = u^d/ϖ^m`, properness of `𝔪_P + 𝔪_{U₀}` in `P[O_w]` from flatness of `P` over the node by the equational criterion, Chevalley). Endpoints `s = 0, n`: the branches (XL1 (c)/(d)) | `NodeGerm` (XL1), Mathlib flatness, `LocalSubring` | **interior done**; endpoints from XL1 |
| XL3 | **piecewise linearity**: for `f ∈ K̄'(x)ˣ`, `s ↦ log U_s(f)` is continuous, piecewise linear with integer slopes and finitely many breaks (Laurent expansion `Node.laurent` in the étale node chart: `U_s(Σ αᵢ uⁱ + Σ βⱼ vʲ) = max(|αᵢ| |ϖ|^{s i}, |βⱼ| |ϖ|^{(n−s) j})`; alternatively S1 + S2 for the norm to `K'(u)`); hence `s ↦ U_s|K̄'(x)` is a path with finitely many monotone pieces, every `U_s` has Gauss data (W2 over `K̄'`), and the chain through the breakpoints attains the supremum: **existence of `λ`** | S1, S2, `Node.laurent`, W2 | planned, 0.5k |
| XL4 | **(X0) positivity**: the `U_s` are pairwise distinct (`U_s(u)` differ) and each Gauss point of `K'(x)` has at most `[L : K'(x)]` extensions (W4), so the path is not constant on any interval; by XL3 a path of constant radius is constant (`s ↦ U_s(x − a)` continuous with values `max(r, |a − a_s|)`), so `λ = 0` is impossible | XL2, XL3, W4 | planned, 0.2k |
| XL5 | **well-definedness on schemes**: two coordinate systems `(u, v, n)`, `(u', v', n')` at `y` with chains give the same path up to an affine reparametrisation (`u' = ε ϖ^β u^γ`; divisors supported on the two branches; non-genuine choices admit no chain), so the same `λ`; transport along isomorphisms over `O'` (`germs_iso` + `appLE` of the sections; requested by B5 for Galois objects carried through `e : c ≅ c'`) | XL1, XL2 | planned, parked (Theorem B parked). Analysis: a chain for `(u', v', n')` forces `(u', v', n') = (ε u^k, ε⁻¹ v^k, k n)` up to swap (a factor `ϖ` in `u'` leaves no monomial point at `s = 0`), so XL5 = invariance of `IsXLength` under `u ↦ ε u^k, n ↦ k n` (`s ↦ s / k`) and `u ↔ v` (`s ↦ n − s`); ring input `IsOrdinaryDoublePoint.eq_unit_mul_of_dvd` (`NodeBranches`) |
| XL6 | **unfolded nodes** (all nodes of W7-produced models, W7 (c)): a node over a node of the base Gauss tree (`IsBranchNode`, `x − a = ε ϖ^α u^d`) has monotone path = the base edge: `λ = d n / e(O'/O)` = position difference (`IsBranchNode.positions`, `exponent_eq_of_chart`) | ZariskiHarmonic, AnnulusThickness | ring level in progress, parked: divisors of powers of `ϖ` on the node are `ε ϖ^α u^e` or `ε ϖ^α v^e` (`IsOrdinaryDoublePoint.eq_unit_mul_of_dvd`, Krull on the branch DVRs `dvd_of_branches`; normality of `P` by faithfully flat descent `isIntegrallyClosed_of_faithfullyFlat`, `NodeBranches`). Open: the target `UnfoldedNodeGerm` (HX, `XLengthUnfolded`): branch valuation subrings and their uniqueness, residue transcendence, and `t = (x − a)/β ∈ P` with `ϖ^m / t ∈ P` from `IsUnfolded` (Gauss-chart combinatorics) |
| XL7 | **restriction commutes**: for `U` a valuation of `L₁`, `(U ∩ L₂)` restricted to `K(x)` is `U` restricted to `K(x)`; the generic point of a component `v` of `c` with `ψ '' v = w'` has valuation ring `W_v ∩ L₂ = W_{w'}` (local map of DVRs of `L₁ ⊇ L₂`; domination ⇒ equality) | `ZariskiNormalization.comap_*` | planned, 0.1k |
| XL8 | **(X1) lifting**: the monomial points `U'_s` of `y'` (in `L₂`) lift, starting from `W_v` over `W_{w₁'}`, to a path of valuations of `L₁` centred at points over `y'`: over each open interval the extensions centred at a fixed point of `c` vary continuously and do not branch (tube degree constant, S5, applied to `L₁ / K₂'(u')`); finiteness of `c → c'` on generic fibres gives finitely many pieces, each the monomial path of a node `xᵢ` of `c` (XL2 uniqueness) or a vertex (an inner component, contracted to `y'` since centred at `y'`); nodes distinct (monotone in `s`). `x`-images coincide (XL7), TV is additive under concatenation: `∑ λ(xᵢ) = λ'(y')` | XL2, XL3, XL7, S5 | planned, 0.8k |
| XL9 | **(X2) no shortening**: the concatenated monomial paths of a crossing walk restrict to a path `Γ` in the closed tube of `y'` from `W_{w₁'}` to `W_{w₂'}` (inner components and nodes are centred over `y'`); `s(U) = log_{|ϖ'|} U(u')` is continuous along `Γ` and every `U` with `s(U) = s` is `U'_s` or lies in a disc hanging at `U'_s` (attached only there), so `Γ` passes through `U'_{s₁}, …, U'_{s_m}` in this order for every partition; hence `TV(x ∘ Γ) ≥ ∑ d(x(U'_{sᵢ}), x(U'_{sᵢ₊₁}))` and `∑ λ(xᵢ) = TV(x ∘ Γ) ≥ λ'(y')`. For unfolded `y'` (XL6) this is just the triangle inequality for positions (`abs_sub_le_sum_of_branchNodes`) | XL3, XL7, `IsXLength.le_of_chain` | planned, 0.6k |
| XL10 | **(X3)**: `ψ y ∈ Z c'` (`ψ` over `O`); not a node ⇒ smooth; a point of `Z` lies on some component (Zorn, `exists_preirreducible` in the subspace `Z`) and a smooth point on at most one (minimal primes of `O_{Z,y}` inject into those of a local étale neighbourhood of `κ[u]`, a domain; flat ⇒ going down) | DualGraph, LocalModel | planned, parked (Theorem B parked) |

**Convexity in `IsUnfolded` (2026-10-09, approved).** `ModelCode.IsUnfolded` now also requires
the Gauss data `(a, b)` to be convex and reduced (`GaussTree.IsConvex`, `GaussTree.IsReduced`).
Without convexity the claim "the x-path of every node is monotone" is false: for `L = K(x)` and
the discs `D(0, |ϖ|)`, `D(1, |ϖ|)` (join `D(0, 1)` missing) the join model is normal with special
fibre two lines meeting at `p`, `u = ϖ/x`, `v = ϖ/(x − 1)`, `(u − ϖ)(v + ϖ) = −ϖ²`, a split node of
thickness 2 without loops at which `IsUnfolded` held, but the x-path of `p` runs
`w_{0,|ϖ|} → w_{0,1} → w_{1,|ϖ|}` (radius `1 → 0 → 1`): `λ = 2`, position difference `0`. W7's
trees are convex and reduced (`W7.Statement`), and so are their descents to `E`
(`isConvex_descent`, `isReduced_descent` in W10Main), so the obligation on `StrongComponentA`
holds for the trees it uses. `CrossingX1` only consumes `IsUnfolded` and still builds.

**Scope (decided):** `Statement.HarmonicX` assumes `ModelCode.IsUnfolded` for `c` and `c'` (W7 (c), to be
output by W10's component clause for B5); λ keeps the folded-inclusive definition. Then XL3 is the
monotone case of XL6 (`t = ε u^e ϖ^α` at the base node: `ρ(s)` linear, centre `K'`-rational, Gauss data
over `K̄` from residue transcendence of `t ^ d / ϖ ^ N`), X2 is the triangle inequality for the tree
distance of `K'`-rational Gauss points, X1 is monotone edge lifting. **Untargeted extension:** the
folded case (nodes over smooth points of the Gauss tree): piecewise linearity and continuity of the
restricted path over `K̄` (turning into directions not defined over `K'`), ≈ 2–3k lines.

**W10 clause (done in the statement).** `Statement.StrongComponent`'s component clause now outputs
`ModelCode.IsUnfolded O' x₁ c₁' j₁'` (x₁ the image of the input `x ∈ R` in `L₁`) in place of
`IsWModel` (recovered by `IsUnfolded.isWModel`). Obligation on the W7 side (targeted): `IsWModelOf`
from W9/M9c (`L₁ / K'(x)` algebraic from `R` finite over `K[x]`) and the node condition from W7 (c)
(smoothness over smooth points of the base Gauss tree). Consumers destructuring the old `IsWModel`
conjunct apply `.isWModel`.

Estimate: ≈ 3.7k lines on top of W7 S5/S6 and H6. Split: XL1, XL5, XL6, XL10 and the H6 glue on the
W8′ branch (`NodeDeformation.exists_node`, `eq_or_eq_of_isDiscreteValuationRing`, `NodeLemma`);
XL2–XL4, XL7–XL9 on `wp-tempered-hx`.
### 9.7a W10 assembly: `W7.Statement → Statement.StrongA` (owner: W10 assembler, O7)

Inputs of StrongA: `K`, `O`, `R`, `B`, `G` acting on `R` and `B`, the models `c₀ i`, `j₀ i`.

1. **x-line.** `exists_finite_aeval_invariant` gives a `G`-invariant `x` with `R` finite over `K[x]`.
   Then `B` is finite over `K[x]`, and `B ⊗_{K[x]} K(x) = Π F_k` with `F_k / K(x)` finite. This
   needs `R` equidimensional (open point A below).
2. **Fields.** `C = K̄` with the spectral norm (`UniqueExtension`). The components `F'_l` of the
   `F_k ⊗_{K(x)} C(x)` are permuted by `Gal(C/K)`.
3. **W7.** Apply it to the family `(F'_l)` with `V₀` the union of:
   * the discs from O9: the restrictions to `C(x)` of the residue-transcendental centres of the
     models `projModel f_i` attached to the `c₀ i` (`f_i` are the coordinates of `j₀ i`);
   * their `Gal(C/K)`-orbits.

   Equivariance makes the resulting `V` `Gal`-stable.
4. **Descent.** Take `E / K` finite Galois containing the tree data, with D3c, D3d and S7.9
   holding. Over `O_E`:
   * the node charts are semistable by O1 (`IsNodeODP ⇒ IsOrdinaryDoublePoint ⇒` S9);
   * smooth, generic-fibre and component-generic points by the W10 descent helper.

   The normalization `𝒳'_{V,E}` of the `E`-tree model in each component of `Π F_k ⊗_K E` is
   semistable, of finite type (M8b) and projective (M9c, `projModelCode`).
5. **Scheme.**
   * `c' := ModelCode.sigma` of the component codes over `O_E`; semistable by
     `isSemistable_sigma`.
   * `c` over `O` with `e : c ≅ c'` (`baseChangeIso`, componentwise).
   * `act` from `actOfDominates`/`actOfGenericPt`: `G` fixes `x`, so it preserves the charts;
     `Gal(E/K)` preserves `V`.
   * `dom i` from M10 (`dominates_of_vertexSet_subset`, with `hV` by step 3), `homOfDominates`,
     and the closed immersion `projModelCode f_i ↪ c₀ i`.
   * `j`: `B_E` is the integral closure of `E[x]` in `Π F_k ⊗ E`, i.e. the root chart of
     `𝒳'_{V,E}` with `ϖ` inverted. So `j : Spec(E ⊗ B) → c` is the open immersion of the generic
     fibre of that chart; it is scheme-theoretically dominant (W10Scheme).

Open points (decision by the lead):
* (A) **Resolved:** `[IsDomain R]` added to StrongA (and to `andreEquiv`).
* (B) **Resolved:** StrongA requires mixed characteristic. Equal characteristic `0` is an
  untargeted extension (§9.12, E1).
* (D) **Resolved:** StrongA requires a perfect residue field: closed points of special fibres are
  made rational by unramified extensions `E'/E`, and semistability descends along the étale
  `B_E → B_E ⊗ O_{E'}` (normalization commutes with smooth base change). Imperfect residue
  fields: untargeted extension (§9.12, E2).
* (C) **Resolved:** `Setup/DVRNorm.lean` (norm of `K`, spectral norm of `K̄`, Galois isometric).

**Status (2026-10).** `W10Assembly.strongA_of_W7_of_tree : W7.Statement → W10.TreeChartsSemistable →
Statement.StrongA` is **proved** (`W10Main.lean`, standard axioms only). Files:
* x-line `W10Line`; fields and components `W10Fields`, `W10Action`, `W10Compare`, `W10Gen`;
  smooth ⇒ normal/reduced `Setup/SmoothNormal`;
* scheme layer `W10Scheme`, `W10Sigma`, `W10Union`, `W10Local` (local domination: morphisms are
  glued on basic opens, the chart-level `Dominates` is not needed), `W10SigmaLocal`, `W10Points`,
  `W10Code` (multi-θ base change, closed immersion into `c₀`), `W10Coords`, `W10Assembly`,
  `W10Final`;
* valuations `W10Discs` (type-2 subrings of `C(X)` are Gauss, RT transport, `exists_V0`),
  `W10Dom` (RT lifting, M10 ⇒ `hdom`), `W10Stable` (Galois stability of the points of the
  normalized tree model; note: `ratFuncMap σ` does not map the Segre charts onto charts, only
  locally), `W10Gal`, `W10Root`, `W10Component` (M9c + root chart);
* E-level and C-level glue `W10MainE`, `W10MainC`, `W10Main`; the hypothesis `DefinedOverDVR` of
  W7 for `C = K̄` (`W10DefinedOver.definedOverDVR`: base `K`, exhausted by the complete discretely
  valued `K(S)`).

The remaining input is **G4** `W10.TreeChartsSemistable` (`W10TreeStatement.lean`): for every
complete discretely valued `E ⊆ C` (perfect residue field, `C/E` algebraic) containing a finite
`S`, the charts of the normalized `E`-tree model in every `E`-form of `F'` are semistable. It is
reduced by the routing (G4(ii), branch `wp-tempered-g4`) to the pointwise statements
`SmoothDescentStatement` (smooth points, uniform in the residue direction `β`) and
`NodeDescentStatement` (`W10RouteStatements.lean`).

**Status (2026-10-08, G4).** `W10Route.smoothDescentStatement : SmoothDescentStatement` is proved
(`SmoothFinal.lean`: the point is made rational by an unramified `E'/E`, moved to the chart in
`x - β'`, and semistability descends along the étale `BD E F₀ → BD E' F₀'`), and the routing
`W10Route.treeChartsSemistable_of : SmoothDescentStatement → NodeDescentStatement →
W10.TreeChartsSemistable` is proved (`W10RouteSteps`: the three routed normalized charts over `E`
are identified with twisted charts; `W10RouteSpecial`: special fibre by lifting `W` to `F'` and
routing, generic fibre by refinement and generization; `W10RouteTree`: the finite set `S` and the
hypotheses from `W7.IsSemistableTree`). Hence `W10Assembly.strongA_of_W7_of_node : W7.Statement →
NodeDescentStatement → Statement.StrongA` (`W10RouteFinal.lean`); only `NodeDescentStatement` (O1)
remains on the W10 side.

### 9.6 W5: models and vertex sets

**Formulation (decision).** Models are formalized *birationally*, as Zariski's abstract varieties
(Zariski–Samuel II, Ch. VI §17): a **Zariski model** of a field `F` over a subring `R ⊆ F` is a
finite set of *charts*, subrings `A ⊆ F` containing `R` (`ZariskiModel R`). Its points are the
local rings `localAt A W = A_{𝔪_W ∩ A}` of the charts at the centers of valuation subrings
`W ⊇ A` of `F` (every prime of `A` is such a center, Chevalley); two charts are glued along their
common local rings. This fits the existing infrastructure: `ValuationSubring` (W1–W4), ring-level
local models (`LocalModel.lean`: `IsSemistableAt` is a property of a chart at a prime), Mathlib's
`LocalSubring.ofPrime`, integral closures, and it needs neither gluing of schemes nor blow-ups.
Scheme-theoretic properties are replaced by their valuative criteria:

* *separated* (`IsSeparated`): a valuation subring dominates at most one point, i.e. for charts
  `A, B ⊆ W`, `B ⊆ localAt A W` (Zariski's irredundance = valuative criterion of separatedness);
* *proper* (`IsProper`): every valuation subring `W ⊇ R` of `F` contains a chart (existence part
  of the valuative criterion; with finite type and separatedness this is properness);
* *normal* (`IsNormal`): charts integrally closed in `F`; *finite type* (`IsFiniteType`);
  flatness over `O` is automatic (charts are torsion free subrings of `F ⊇ K`).

The **specialization** of a valuation subring `W ⊇ R` (in particular of a `K̄`-point composed
with an extension of `v`) is its center `ZariskiModel.center W = localAt A W` (any chart
`A ⊆ W`). Over a valuation subring `O ⊆ K ⊆ F` (base ring `baseRing F O`), the **vertex set** is
the set of *type-2* valuation subrings `W` of `F` over `O` (`W ∩ K = O`, residue field
transcendental over `κ(O)`) which are points of the model; for normal models of finite type over a
DVR the type-2 condition is automatic (dimension theory; not formalized, and not needed: all
vertices produced are type 2).

**Case needed.** M1–M6, M7a and M9a hold for an *arbitrary* valuation ring `O` (any rank,
discrete or not) and arbitrary `K`; no completeness, algebraic closedness or discreteness is used.
M7b, M7c and M8a (the explicit tree) assume `O` of rank at most one (both `O_C`,
`C = \widehat{\bar K}`, and discrete `O_{K'}` qualify); the semistability statement M7c uses
thicknesses `ϖⁿ` as in `LocalModel.lean` (so a DVR, or a fixed `ϖ` over `O_C`); M8b (finite type
of normalizations) assumes `O` noetherian, i.e. a DVR `O_{K'}` (after the descent W9).

| # | Statement | Status / API | Size |
|---|---|---|---|
| M1 | `localAt A W`; `localAt_le`, `localAt_mono`, `inv_mem_localAt`; **gluing lemma** `localAt_eq_of_le` (`A ≤ B ≤ localAt A W ⇒ localAt B W = localAt A W`); `localAt_eq_localSubringOfPrime` (= Mathlib's `LocalSubring.ofPrime A (𝔪_W ∩ A)`, `centerIdeal`); `ZariskiModel`, `points`, `IsSeparated`, `IsProper`, `IsNormal`, `IsFiniteType`, `center` (`center_eq`, `center_le`, `mem_points_iff`), `specialFibre`, `vertexSet` (`mem_vertexSet_iff`: type 2, `W ∩ K = O`, `center W = W`) | **proved** (`SemistableReduction/ZariskiModel`) | 0.35k |
| M2 | Gauss coordinates `IsGaussCoord v w y` (`F = K(y)`, `w(Q(y)) = max v(Qᵢ)`), stable under `y ↦ y⁻¹`; chart `O[y] = {Q(y) : max v(Qᵢ) ≤ 1}` (`mem_polyChart_iff`); `localAt O[y] O_w = O_w` (generic point); for nontrivial `v`, `O_w` is the *only* valuation subring over `O` that is a local ring of `O[y]` (`eq_of_localAt_eq`: at a closed point `q(y)` and `ϖ` are incomparable — Gauss lemma + irreducible factor); `line v y` = `ℙ¹_O` (charts `O[y], O[y⁻¹]`): proper, separated, finite type, `line_vertexSet = {O_w}`; `gaussModel v a c` for `w_{a,r}` on `K(X)` (`isGaussCoord_gaussCoord`) | **proved** (`SemistableReduction/GaussModel`) | 0.4k |
| M3 | compatibility with `Models/Specialization.lean`: for `X → Spec O` universally closed + separated and a chart `ι : Spec A ⟶ X` over `Spec O`, an `Ω`-point factoring through `ι` via `φ : A → V` specializes to `ι(φ⁻¹ 𝔪_V)` (`sp_eq_of_chart`); for `A ⊆ F`, `j : F → Ω`, `φ⁻¹ 𝔪_V = 𝔪_W ∩ A` with `W = j⁻¹ V` (`asIdeal_comap_closedPoint`), whose local ring is `localAt A W`. So on any scheme glued from the charts (M9), scheme specialization = `center` | **proved** (`SemistableReduction/ChartSpecialization`) | 0.1k |
| M3b | reduction of geometric points: a place `D ⊇ K` of `F` with `ρ : D → Ω` (residue embedding) and `V ⊆ Ω` over `O` give the composite valuation subring `ρ⁻¹(V)` of `F` over `O` (`compositeValuationSubring`, `comap_compositeValuationSubring`); its specialization is the reduction of the point; specializations of valuations over `O` lie in the special fibre (`center_mem_specialFibre`) | **proved** (`SemistableReduction/PointReduction`) | 0.1k |
| M4 | type 2: `IsResidueTranscendental O W z` (`P(z)` a `W`-unit for all `P ∈ O[X]` with `P̄ ≠ 0`) ⇔ `Transcendental κ(O) z̄` (`isResidueTranscendental_iff`, residue algebra via the local map `toVal : O → W`); **residue generation** `exists_isResidueTranscendental_of_localAt_eq(_of_isIntegral)`: if a type-2 `W` is the local ring of a chart `C` integral over the ring generated by `O` and `S`, some `s ∈ S` has transcendental residue (residues of `C` are algebraic over `κ(O)(S̄)`); `eq_of_isResidueTranscendental`: `W ∩ K = O` and `ȳ` transcendental ⇒ `W = O_w` (cf. W2, no algebraic closedness) | **proved** (`ZariskiModel`, `GaussModel`) | 0.25k |
| M5 | **joins** `iJoin M` (charts `R ⊔ ⨆ Aᵢ`; the closure of the diagonal in the product): proper, separated, finite type preserved; `lines v y` (join of `ℙ¹_O` in Gauss coordinates `y i`): **vertex set exactly `{O_{w i}}`** (`lines_vertexSet`); `gaussJoinModel v a c`: every finite family of Gauss valuations `w_{a i, r i}` of `K(X)` is the vertex set of a proper separated finite-type model (`gaussJoinModel_vertexSet`) — W5 (ii)+(iii) on `ℙ¹` | **proved** (`ZariskiModel`, `GaussModel`) | 0.2k |
| M6 | **normalization** in an algebraic `F'/F` (`normalization F'`, charts = integral closures `normChart F' A`): proper, separated, normal (`integralClosure_le_localAt` via `scaleRoots`; `map_localAt_le`); **Kaplansky's lemma** `mem_or_inv_mem_localAt`; **Prüfer** `localAt_normChart_eq` (the integral closure of a valuation ring `W` localized at the center of `W' ⊇ W` is `W'`); **vertex set of the normalization of a join of Gauss lines = the valuation subrings of `F'` over the given Gauss valuations** (`lines_normalization_vertexSet`, `gaussJoinModel_normalization_vertexSet`) — W5 (ii) in the form used by W7–W10 (a vertex set of `F'` is the preimage of a vertex set of `K(x)`) | **proved** (`SemistableReduction/ZariskiNormalization`) | 0.5k |
| M7a | **annulus model** (two concentric discs, the local model at an edge of the tree): charts `O[y⁻¹]`, the node `O[y, c/y]`, `O[y/c]`; proper, separated, finite type, vertex set `{O_{w₁}, O_{w₂}}` (`annulus_vertexSet`); `O[y, c/y] ≅ Node O c` (`range_nodeLift`, `nodeLift_injective` via `Node.laurent` and Laurent evaluation at the transcendental `y`), hence normal (`isIntegrallyClosed_nodeChart`); `O[z] ≅ O[X]`; for `c = ϖⁿ` every chart is semistable in the sense of `LocalModel.IsSemistable` (`annulus_isSemistable`); on `K(X)`: `gaussAnnulusModel` (`_vertexSet`, `_isSemistable`) | **proved** (`SemistableReduction/AnnulusModel`) | 0.5k |
| M7b | **general convex trees**: `DiscLE`, `IsConvex` (closed under joins `D(a,r) ∨ D(b,s) = D(a, max(r,s,|a−b|))`), `IsReduced`, root; for `O` of rank ≤ 1 every point of the join model of a convex family is the point of a **standard chart** — a line chart `O[t i]`, `O[(t ρ)⁻¹]` or a node chart `O[u, (c j/c m)/u]`, `u = (x − a j)/c m`, for `D j ⊊ D m` (`GaussTree.exists_standard_localAt_eq`, `center_lines_eq`, `gaussJoinModel_center_eq`). Proof: the discs containing `W` form a chain (`discLE_or_discLE_of_mem`), `m` = the smallest; the center is a node iff `W` lies in the residue disc of a child (the child of maximal radius contains all discs below `m` in that residue disc, by convexity: `discLE_of_residue`); the other coordinates are units or inverses of units of the local ring (affine relations L1–L4) | **proved** (`SemistableReduction/GaussTree`) | 0.7k |
| M7c | **the tree of `ℙ¹`s is semistable**: `A[1/e]` is a localization away (`awayChart`, `isLocalization_awayChart`, étale); charts of finite type with the same local ring at `W` have a common basic open `B[1/u] = C[1/u']` (`exists_awayChart_eq`), so `IsEtaleLocallyAt`/`IsSemistableAt` transfer (`isSemistableAt_of_localAt_eq`); primes of charts are centers (`exists_centerIdeal_eq`, Chevalley); standard charts are `≅ O[X]` / `≅ Node O ϖⁿ` (`polyChart_isSemistable`, `nodeChart_isSemistable`). **`gaussJoinModel_isSemistable`**: for a convex reduced family over `O` of rank ≤ 1 with thicknesses `c j / c m = ϖⁿ`, every chart of `gaussJoinModel` is semistable (`LocalModel.IsSemistable`) | **proved** (`SemistableReduction/ChartLocalization`, `GaussTreeSemistable`) | 0.45k |
| M8 | **normality and finite type**: conductor argument `mem_of_forall_mem_localAt` (normality is local, `isIntegral_mem_of_forall`); `O[z]` (Gauss coordinate) has fraction field `F` and is integrally closed (`≅ O[X]`, Mathlib's `IsIntegrallyClosed R[X]`), node charts too; **`gaussJoinModel_isNormal`** (convex, rank ≤ 1); for `O` noetherian (a DVR) and `F'/K(X)` finite separable, **`gaussJoinModel_normalization_isFiniteType`** (charts noetherian via `isNoetherianRing_of_fg`, integral closures finite by `IsIntegralClosure.finite`) | **proved** (`SemistableReduction/GaussTreeNormal`, `GaussTreeFinite`) | 0.35k |
| M9a | the **projective model** of a finite family of nonzero functions `f : ι → F` (`projModel`, charts `R[f j / f i : j]`, the standard opens of the closure of `Spec F → ℙ^ι_R`): proper, separated, finite type. Lines are `f = (1, y)`, joins of lines are Segre families | **proved** (`SemistableReduction/ProjModel`) | 0.1k |
| M9b | **scheme realization of `projModel f` as a `ModelCode`** (`f : Fin (m+1) → F` nonzero, `O → F` with image `R`, any ring `O`): `toProj O hf : Spec F ⟶ ℙᵐ_O` (on `D₊(x_i) = Spec (O[x]_{x_i})₀` the map `a/x_iⁿ ↦ a(f)/f_iⁿ`, `awayEval`; independent of `i`, `toProj_eq`; over `Spec O`, `toProj_toSpec`); `projModelCode O hf := ⟨m, (toProj O hf).ker⟩` (scheme-theoretic image = closure); the opens `chartOpen i = D₊(x_i)` cover it (`exists_mem_chartOpen`) and `Γ(chartOpen i) ≃ₐ[O] R[f j / f i]` (`chartEquiv`, from `range_chartHom'`, `chartHom'_injective`, `chartHom'_algebraMap`); `chartι : Spec R[f j/f i] ⟶` model, open immersion over `Spec O` (`chartι_toSpec`), through which the generic point factors (`toImage_eq_SpecMap_comp_chartι`). **Transfer**: charts semistable ⇒ `ModelCode.IsSemistable` (`projModelCode_isSemistable`); **specialization**: `sp` of the `Ω`-point `Spec Ω → Spec F →` model is `chartι` of the center `𝔪_W ∩ R[f/f_i]`, `W = j⁻¹V` (`sp_projModelCode`, with M3 `asIdeal_comap_closedPoint`, `localAt_eq_localSubringOfPrime`). Joins of lines are projective: `lines v y = projModel (segre y)` (`lines_eq_projModel`, Segre family `∏_{σ i} y i`) | **proved** (`SemistableReduction/ProjScheme`, `SegreModel`) | 0.7k |
| M9c | **normalizations of projective models are projective**: for the normalization `M'` in `F'` of `projModel O f` (`f` finite nonempty, nonzero) of finite type (M8b), explicit homogeneous coordinates `normCoord` (`f k f iᴺ`, `b f i^{N+1}` for generators `b` of the charts `B_i` of `M'`; degree shifting `exists_mul_pow_mem_normChart`: `b (f_i/f_j)^e ∈ B_j`, via `scaleRoots`) with chart at `f_j^{N+1}` *equal* to `B_j` (`projChart_normCoord`); `exists_projModelCode_normalization`: there is `g : Fin (n+1) → F'` with `charts M' ⊆ charts (projModel g)`, the same points (`points_projModel_eq`), and: charts of `M'` semistable ⇒ `projModelCode O g` semistable (`projChart_isSemistable_of_normalization` via M7c's `isSemistableAt_of_localAt_eq`). With `lines_eq_projModel` this applies to `gaussJoinModel` (`gaussJoinModel_eq_projModel`) | **proved** (`SemistableReduction/ProjNormalization`, `ProjNormalizationCode`) | 0.6k |
| M10 | **domination of models with nested vertex sets** (`ZariskiModel.dominates_of_vertexSet_subset`): over a DVR `O`, `trdeg_K F ≤ 1`, `X` separated, normal, of finite type with charts of fraction field `F`, `Y` proper of finite type (not necessarily normal, e.g. `projModel f`); if every `W` with `W ∩ K = O` whose center on `Y` has transcendental residue (`∃ z ∈ B ⊆ W`, `IsResidueTranscendental O W z`) is a vertex of `X`, then every point of `X` contains a chart of `Y`. Proof: Mathlib's algebraic Zariski main theorem for `A[s] ⊇ A = O_P` (`le_of_quasiFiniteAt`); otherwise a non-maximal prime of the closed fibre (`quasiFiniteAt_of_forall_isMaximal`) gives a generator with transcendental residue (`exists_forall_aeval_notMem_of_not_isMaximal`), hence a vertex valuation of `Y` centered at `P` (special fibre) or a contradiction with `trdeg ≤ 1` (generic fibre, `false_of_trdeg_le_one`). No dimension theory, no normalization of `Y`. Open: finiteness of the set of such `W` (needs Krull–Akizuki-type finiteness). The full W5 (every finite set of type-2 valuations is the vertex set of a unique normal model) remains unplanned | **proved** (`SemistableReduction/ModelDomination`) | 0.5k |

**Downstream API.** W6 (genus formula) sums over `vertexSet` of `normalization` of `gaussJoinModel`
(= the extensions of the Gauss valuations, M6; W4 counts them). W7 produces a finite set of Gauss
valuations of `K(x)`; M5/M6 give the model, M7 + the local analysis of W8 its semistability; W9
descends it; W10 turns it into a `ModelCode` (M9). The reduction map for points is `center`
(valuation-theoretic) and `sp` (scheme-theoretic), equal by M3.

**Estimate.** Done: M1–M8 ≈ 4k lines (the valuative dictionary, normalization, the semistable
normal tree of `ℙ¹`s, finite type of its normalizations over a DVR). So over a DVR `O_{K'}`: for a
convex family `V'` of Gauss points of `K(x)` and `F'/K(x)` finite separable, the normalization of
`gaussJoinModel` in `F'` is a normal proper separated Zariski model of finite type with vertex set
the valuations over `V'` (W5 (ii) in the form used downstream). M9b+M9c (≈ 1.3k) give the scheme/projectivity
bridge to `ModelCode`: a semistable normalization of a projective (e.g. Gauss-join) model is a
semistable `ModelCode`, with scheme specialization = Zariski center. The W8 local analysis can now reuse
M6 (local rings of the normalization = localizations of integral closures of the standard local
rings) and M7c (transfer from local rings to `IsSemistableAt`).

`Statement.Simultaneous` (same file): for a tower `B' / B / R` of finite étale algebras, semistable
`O'`-models `c` of `K' ⊗ B` and `c'` of `K' ⊗ B'` with a finite morphism `c' ⟶ c` compatible with
the open immersions (simultaneous semistable reduction; produced by W7 via preimages of vertex
sets and normalization, M6). Requested by W8′ (finite maps only: with contracted components the
length clause fails).
### 9.5 W6: genus

Notation: `k` algebraically closed, `κ / k` a function field of one variable
(`IsCurveFunctionField k κ`), `CurvePlace k κ` its places (E1). `C`, `O_C`, `k` as in §9.3,
`F / C` a function field of one variable; a **type-2 valuation** of `F` is a real valuation `w`
extending `v_C` whose residue field `κ(w)` is transcendental over `k` (then `Γ_w = Γ_C` by W3 and
`κ(w)` is finite over `k(x̄)` for any `x` with `x̄` transcendental, so `κ(w)` is a function field
of one variable over `k`).

**Part R: Riemann–Roch spaces and genus over an algebraically closed field** (Stichtenoth,
*Algebraic Function Fields and Codes*, §§1.3–1.4, specialised to `k` algebraically closed, where
every place has degree `1`). All proved.

| # | Statement | Status / API |
|---|---|---|
| R1 | **Weak approximation** for finitely many pairwise incomparable valuations (any `Γ`): `u` with `v_i(u) < 1 < v_j(u)` (induction, `y ↦ y + z^r` with `r` avoiding finitely many exponents), then `(1 + u^s)⁻¹` | **proved** (`SemistableReduction/WeakApproximation`: `Incomparable`, `exists_lt_one_and_one_lt`, `valuation_inv_one_add_pow`); for places: `CurvePlace.incomparable` (DVRs of Krull dimension 1), `exists_valuation_sub_one_lt_one`, `exists_valuation_eq_and_le` (prescribed order at `P`, high order at finitely many `Q`) |
| R2 | `κ` is finite over `k(f)` for every `f ∉ k`; the residue field of every place is `k` | **proved** (`SemistableReduction/CurveDivisor`: `IsCurveFunctionField.isAlgebraic_adjoin` (exchange lemma of G2), `IsCurveFunctionField.finiteDimensional_adjoin` (`EssFiniteType` + algebraic), `transcendental_of_notMem_range`, `CurvePlace.exists_valuation_sub_lt_one` (otherwise `k(f) ⊆ O_P`, hence `κ ⊆ O_P`)) |
| R3 | for `f ∉ k`: `∑_{P ∈ S} ord_P(1/f)^+ ≤ [κ : k(f)]` for every finite set `S` of places, so `f` has finitely many poles; divisors, pole divisor, principal divisor | **proved** (`CurvePlace.sum_poleOrder_le`: the `w_{P,j}` of R1 with `ord_P = j < e_P` and high order at the other poles are `k(f)`-independent, the coefficients having a common order at all zeros of `1/f` (`exists_zpow_of_mem_adjoin`); `finite_setOf_notMem`; `CurveDivisor k κ := CurvePlace k κ →₀ ℤ`, `deg = Finsupp.degree`, `poleDivisor k f`, `divisor k f = (1/f)_∞ − (f)_∞`, `valuation_eq_exp_neg_divisor`, `divisor_mul`, `divisor_inv`) |
| R4 | `L(D) = {f | v_P(f) ≤ exp (D P)}`, `ℓ(D) = dim_k L(D) < ∞`, `ℓ(D') ≤ ℓ(D) + deg(D' − D)` for `D ≤ D'`, `ℓ(0) = 1`, `ℓ(D + (z)) = ℓ(D)` | **proved** (`SemistableReduction/RiemannRoch`: `rrSpace`, `ell`, `exists_rrSpace_add_single_le` (step `D → D + P`, uses R2), `finiteDimensional_rrSpace`, `ell_le_ell_add_degree`, `ell_zero`, `rrSpace_zero`, `mem_rrSpace_iff_le`, `ell_add_divisor`) |
| R5 | `deg (x)_∞ = [κ : k(x)]` for `x ∉ k`; principal divisors have degree `0` | **proved** (`degree_poleDivisor`: `≤` is R3, `≥` from `(m+1)[κ:k(x)] ≤ ℓ(m(x)_∞ + ∑ (uᵢ)_∞) ≤ 1 + m·deg (x)_∞ + deg ∑(uᵢ)_∞` for a basis `u` (`card_mul_le_ell`); `degree_divisor`). No integrality or fundamental equality needed |
| R6 | genus `g = sup_D (deg D + 1 − ℓ(D))` is finite; **Riemann's inequality** `ℓ(D) ≥ deg D + 1 − g`; `g(k(x)) = 0` | **proved** (`riemannDefect`, `riemannDefect_mono`, `riemannDefect_add_divisor`, `riemannDefect_nsmul_poleDivisor_le` (bounded on multiples of `(x)_∞`), `exists_add_divisor_le` (every `D` is equivalent to a divisor `≤ m(x)_∞`, Stichtenoth 1.4.15), `bddAbove_riemannDefect`, `genus`, `riemannDefect_le_genus`, `riemann_inequality`, `exists_riemannDefect_eq_genus`, `genus_eq_zero_of_adjoin_eq_top`, `isCurveFunctionField_ratFunc`, `genus_ratFunc`) |
| R7 | `ℓ(D) = deg D + 1 − g` for `deg D ≥ c` (no canonical divisor needed: `g` is attained at some `D₀`, and `D ~ D' ≥ D₀` once `ℓ(D − D₀) > 0`) | **proved** (`ell_eq_of_le_degree`) |

**Part G: the genus reduction inequality** `Σᵢ g(κ(wᵢ)) ≤ g(F)` for distinct type-2 `w₁, …, w_n`.

*Choice of proof.* The inequality is `p_a(𝒳_s) = g(F)` plus `p_a(𝒳_s) ≥ Σ g(components)` for the
normalization `𝒳` of `ℙ¹_{O_C}` in `F` (for a coordinate `x` in which all `wᵢ` lie over the Gauss
point). We transport this to valuations and Riemann–Roch spaces of `F` and of the residue curves,
comparing `L(m(x)_∞)` with its reductions (Matignon, *Genre et genre résiduel des corps de
fonctions valués*, Manuscripta Math. 58 (1987); Green–Matignon–Pop, *On valued function fields
I*, §3). The analytic proofs (Baker–Payne–Rabinoff genus formula) presuppose semistable
reduction and are circular here.

| # | Statement | Proof / inputs | Status |
|---|---|---|---|
| G6.1 | (common coordinate) there is `x ∈ F` with `wᵢ(x) = 1` and `x̄` transcendental in every `κ(wᵢ)`; then `wᵢ|_{C(x)} = w_{0,1}` for all `i`, so the `wᵢ` are among the extensions `w'₁, …, w'_s` of the Gauss valuation, and it suffices to prove `Σ_{j ≤ s} g(κ_j) ≤ g(F)` | distinct type-2 valuations are incomparable (rank one), R1 for real valuations; A1 for `Σ cⱼ xʲ` | **proved** (`TypeTwo`: structure `TypeTwo C F`, `valuation_aeval_eq_sup` (A1), `TypeTwo.exists_val_eq` (W3), `TypeTwo.eq_of_le`/`incomparable`, `TypeTwo.exists_common_coordinate`, `coordAlgHom`, `comap_eq_gauss1`, `toExt`) |
| G6.2 | `e(w'_j) = 1`, `Σ_j f_j = N := [F : C(x)]`, `κ_j / k(x̄)` finite, `κ_j` a curve function field | W4 (`GaussStability`), A3, A4' | **proved** (`GaussFibre`: `ramificationIdx_eq_one`, `finite_ext`, `sum_inertiaDeg_eq`; `ResidueCurve.isCurveFunctionField`, `finrank_adjoin_red_x`, `transcendental_red_x`) |
| G6.3 | (orthonormal basis) `b₁, …, b_N ∈ F` with `‖Σ φᵢ bᵢ‖ = maxᵢ |φᵢ|_{Gauss}` for `‖·‖ = max_j w'_j` | lift `k(x̄)`-bases of the `κ_j`, separate the `w'_j` by R1; residues independent ⇒ norm is the max (A1 for several valuations) | **proved** (`GaussFibre.exists_orthonormal_basis`) |
| G6.4 | (reduction dimension) for every finite-dimensional `C`-subspace `V ⊆ F`, the image `ρ(V°) ⊆ ⊕_j κ_j` of `V° = {‖f‖ ≤ 1}` has `k`-dimension `dim_C V` | clear denominators (Gauss is multiplicative): `qV ⊆ ⊕ᵢ C[x]_{≤M} bᵢ ≅ (C^{N(M+1)}, max)`, reduced row echelon form with maximal-entry pivots gives an orthonormal basis. No completeness or spherical completeness of `C` needed | **proved** (`LatticeReduction.exists_orthonormal_pi`, `exists_orthonormal_submodule`; `GaussReduction.finrank_le_of_red_mem`) |
| G6.5 | (integrality) `f` integral over `C[x]` with `‖f‖ ≤ 1` ⇒ `f` integral over `O_C[x]` ⇒ `f̄_j` integral over `k[x̄]`; the same at `∞`; hence `ρ(L(m(x)_∞)°) ⊆ W_m := ⊕_j L_{κ_j}(m(x̄)_∞)` | conjugates of `f` in a normal closure: `W(σf) = (W∘σ)(f) ≤ 1` since `W∘σ|_F` is some `w'_j` | **proved** (`ResidueCurve.red_mem_of_isIntegral` via the characteristic polynomial in the orthonormal basis instead of normal closures; `InfinityChart.red_mem_of_isIntegral_inv`; `GenusCount.red_mem_rrSpace`) |
| G6.6 | (counting) for `m ≫ 0`: `dim ρ(L(m(x)_∞)°) = mN + 1 − g`, `dim W_m = mN + s − Σ g_j`; hence `Σ g_j ≤ g + (s − 1) − codim_{W_m} ρ(L(m(x)_∞)°)`, in particular the **weak inequality** `Σ_j (g_j − 1) ≤ g − 1` | G6.4, G6.5, R5 (`deg (x)_∞ = N`, `deg (x̄)_∞ = f_j`), R7 on `F` and on each `κ_j` | **proved** (`GenusCount.ell_le_sum_ell`, weak inequality `sum_genus_le_add_card`) |
| G6.7 | (gluing conditions) for places `Q ∈ κ_j`, `Q' ∈ κ_{j'}` centred on the same maximal ideal of `𝓡 = ` integral closure of `O_C[x]` (resp. of `O_C[1/x]`, evaluating `f/xᵐ`), `f̄_j(Q) = f̄_{j'}(Q')` on `ρ(L(m(x)_∞)°)`; the conditions along a spanning forest of the incidence graph `Γ` (components, closed points of `𝒳_s`) are independent on `W_m` for `m ≫ 0` (R7 on `κ_j`: evaluation at finitely many places is surjective): `codim ≥ s − c(Γ)` | G6.5 | **proved** (`GraphCount.add_card_sub_one_le_finrank` (spanning tree, triangular functionals), `SharpGenus.glue`, `exists_glue`, `ell_add_card_sub_one_le`) |
| G6.8 | **(connectedness)** `Γ` is connected, i.e. `𝒳_s` is connected (Zariski) | G8.1–G8.5 below | **proved** (`Connectedness.no_split`; G8.1 `SharpGenus.cut` via `exists_edge_or_indicator` (CRT)) |
| G6.9 | consequences: `Σ g(κ(wᵢ)) ≤ g(F)`; at most `g(F)` type-2 valuations have positive genus residue curve (W7 input) | G6.1 + G6.6–G6.8 | **proved** (`SharpGenus.sum_genus_le` over one Gauss point; `TypeTwo.sum_genus_le`: `Σᵢ g(κ(wᵢ)) ≤ g(F)` for any finite set of distinct type-2 valuations; `TypeTwo.card_le_genus`: at most `g(F)` have positive genus; `TypeTwo.isCurveFunctionField`) |

*G6.8 (connectedness).* Equivalently: `H^0(𝒳_s, O) = k`, i.e. the reductions of `𝓡` and of
`𝓡_∞ = ` integral closure of `O_C[1/x]` meet in `k` inside `⊕_j κ_j`; equivalently the Čech
module `𝓡_{01}/(𝓡 + 𝓡_∞)` (`⊗ C = H^1(X, O)`, of dimension `g`) is torsion free. This is
Zariski's connectedness theorem for `𝒳 → Spec O_C`; the counts G6.4–G6.7 alone do not exclude a
disconnected `𝒳_s`. **Chosen proof** (elementary "GAGA for `ℙ¹`" by traces; `C` complete):
suppose `Γ` splits as `J₀ ⊔ J₁` (both nonempty, no common closed point in either chart).

| # | Step | Inputs |
|---|---|---|
| G8.1 | the kernels of `𝓡̄ → ⊕_{J₀} κ_j` and `𝓡̄ → ⊕_{J₁} κ_j` are comaximal (a maximal ideal containing both lies on a `J₀`- and a `J₁`-component: prime avoidance, and every maximal ideal of `𝓡̄/𝔭_j` is centred by a place of `κ_j`, Chevalley); CRT gives `e ∈ 𝓡` with `ē = (1_{J₀}, 0_{J₁})`, similarly `e' ∈ 𝓡_∞` | G6.5, `ValuationSubring` extension |
| G8.2 | the characteristic polynomial `χ_e ∈ O_C[x][T]` reduces to `(T − 1)^{N₀} T^{N₁}` (`N_i = Σ_{J_i} f_j ≥ 1`; reduce the matrix of `e` in the orthonormal basis of G6.3); for every `C`-point `P` of `F` over `α ∈ O_C`, `e(P) ≡ 1` or `≡ 0`; this partitions the fibres over `|α| ≤ 1` into `U₀ ⊔ U₁` with `N₀`, `N₁` points (with multiplicity); likewise over `|α| ≥ 1` with `e'`, and both agree over `|α| = 1` (maximum principle: `‖e − e'‖ < 1` and integrality over `O_C[x, 1/x]` bound values at points) | Part R for `F / C` (places = `C`-points), charpoly specialization `χ_h(α, T) = Π_{P|α} (T − h(P))^{e_P}` |
| G8.3 | for `y ∈ L(d(x)_∞)°`: `p_n := Tr_{F/C(x)}(N^n(e)·y) ∈ O_C[x]` (`N(t) = 3t² − 2t³`, `‖N^{n+1}(e) − N^n(e)‖ ≤ ‖e² − e‖^{2^n}`) is Cauchy for the Gauss norm, with pointwise limit `τ_y(α) = Σ_{P ∈ U₀, P|α} e_P y(P)` (trace specialization); at `∞`, `q_n := Tr(N^n(e')·y/x^d) ∈ O_C[1/x]` with limit `τ_y(α)/α^d` | G6.5, trace specialization |
| G8.4 | (Liouville) a restricted power series `Σ aᵢ xⁱ` and `x^d Σ bᵢ x^{-i}` agreeing on `|α| = 1` coincide with a polynomial of degree `≤ d` (a restricted Laurent series vanishing on the unit circle is `0`: reduce a maximal-norm part, `k` infinite); hence `τ_y ∈ C[x]`, and `y ↦ τ_y` is `C[x]`-linear | completeness of `C` (limits of coefficients) |
| G8.5 | trace duality: `τ_y = Tr(z y)` for some `z ∈ F`; at an étale fibre, interpolation (R7) gives `z(P) = 1_{U₀}(P)`, so `z² = z`, `z ∈ {0, 1}`, contradicting `N₀, N₁ ≥ 1` | nondegenerate trace form (char 0), R7 |

**Sharp form: proved.** `TypeTwo.sum_genus_le` (`C` complete, algebraically closed, char `0`,
residue characteristic `p`): for any finite set of distinct type-2 valuations, `Σ g(κ(wᵢ)) ≤ g(F)`;
`TypeTwo.card_le_genus`: at most `g(F)` type-2 valuations have residue curves of positive genus.

**`b₁(Γ)` refinement** (`GenusBetti`): `CurvePlace.exists_interpolating` (R7: prescribed exact
order at one place, higher order at finitely many others); edges with their branches (`GEdge`:
places `Q` of `κ(w)`, `Q'` of `κ(w')` through a common closed point of a chart, with the twist
`tau`); `exists_ell_add_le` and `sum_genus_add_le`: if the second branch of each of the edges
`e₀, …, e_{n-1}` is new (not a branch of an earlier edge, nor its own first branch), then
`Σ_w g(κ(w)) + n ≤ g(F) + #{w} − 1` over the Gauss point; for the nodes of a semistable special
fibre (each node an edge with two new branches) this is `Σ_w g(κ(w)) + b₁(Γ) ≤ g(F)`. No
connectedness is needed for this count. Not yet done: the transfer of the `b₁` form from one
Gauss point to an arbitrary finite vertex set (needs the edges of the dual graph of a vertex set,
i.e. W5).

**Status.** Part R complete (`SemistableReduction/WeakApproximation`,
`SemistableReduction/CurveDivisor`, `SemistableReduction/RiemannRoch`). Part G complete
(`GaussFibre`, `LatticeReduction`, `GaussReduction`, `ResidueCurve`, `InfinityChart`,
`GenusCount`, `Connectedness`, `SpecialFibre`, `GraphCount`, `SharpGenus`, `TypeTwo`,
`GenusBetti`). Original estimate: estimate G6.1–G6.7 ≈ 1.5–2k lines, G6.8 ≈ 2–2.5k lines (C-points and
charpoly/trace specialization for `F / C`, Newton traces, Laurent comparison, trace duality),
G6.9 small. Fallback if G6.8 stalls: restructure W7 along Temkin's valuative proof (*Stable
modification of relative curves*, §§3–5: finiteness of the vertex set from quasi-compactness of
the Riemann–Zariski space and local uniformization, genus only for contracting to the stable
model).

**W7→W8 interface (agreed).** W8 (node analysis, branch `wp-w8prime`) proves semistability and
harmonicity at a node of the normalization under the ring-level hypothesis `IsKummerAt` (file
`SemistableReduction/KummerNode.lean`): étale-locally at the node, `F'` is a product of twisted
pure Kummer extensions `T^{d_i} = ε_i·u` in the node coordinate. W7 must produce `IsKummerAt` at
every node of the chosen vertex set. Tame case: Abhyankar's lemma. Wild case (`p ∣ d`): this is
the **annulus theorem** (Bosch–Lütkebohmert: for a suitable vertex set, the preimage of an open
annulus of the base is a disjoint union of annuli mapping by `u' ↦ ε u'^d`) — the analytic heart
of W7, planned in §9.9.
### 9.8 W9: descent

**Setting.** `K` henselian discretely valued of characteristic `0`, `C ⊇ K` algebraically closed
and algebraic over `K` (e.g. `AlgebraicClosure K` with the unique extension `v` of the valuation;
W4 needs only algebraic closedness), `K ⊆ K' ⊆ C` finite subextensions with `v' = v|_{K'}`
(`O' = O_C ∩ K'`, a DVR, unique extension to `C` since `K'` is henselian). Embeddings are ring
homomorphisms `φ : K' → C`, `ratFuncMap φ : K'(X) → C(X)` (`X ↦ X`); models over `O'` are
compared with models over `O_C` by the **base change of Zariski models**
`ZariskiModel.baseChange ψ R M` (charts `R ⊔ ψ(A)`, the images of `A ⊗_{O'} O_C`).

| # | Statement | Status / API |
|---|---|---|
| D1 | **Gauss data descend.** `ratFuncMap φ (gaussCoord a c) = gaussCoord (φ a) (φ c)`; `gaussRat v (φ a) r` restricts to `gaussRat (v.comap φ) a r` (`gaussRat_comap`, `comap_valuationSubring_gaussRat`; via `Gauss.sup_map`, `gauss_map`); finitely many centres/radii lie in a finite subextension (`exists_gaussDescent`, `K' = K(a_i, c_i)`, `v(c_i) = r_i`); residue fields: the local map `O_{w'} → O_w` sends `x̄'` to `x̄` (`residue_gaussGen_map`), so `κ(w) = k(x̄)` is generated over `k` by the image of `κ(w') = κ(O')(x̄')` (`adjoin_residue_gaussGen_map_eq_top`) | **proved** (`SemistableReduction/GaussDescent`) |
| D2 | **The tree model descends.** `baseChange` commutes with joins (`iJoin_baseChange`), `O_C ⊔ φ(O'[y]) = O_C[φ y]` (`sup_map_polyChart`), lines and joins of lines base-change (`line_baseChange`, `lines_baseChange`), hence `gaussJoinModel_baseChange`: the tree model over `O'` base-changes to the tree model over `O_C`; packaged with D1 as `exists_gaussJoinModel_descent`. Convexity/reducedness descend (`isConvex_comap_iff`, `isReduced_comap_iff`). **Semistability over `O'`**: rescaling radii by units of `O` does not change the model (`polyChart_mul_unit`, `gaussJoinModel_mul_unit`); a DVR has rank one (`eq_or_eq_top_of_le`) and every `c ≠ 0` is a unit times `ϖ^n`, `n ∈ ℤ` (`exists_valuation_div_zpow_eq_one`), so the tree model of any convex reduced family over a DVR is semistable for its uniformizer (`gaussJoinModel_isSemistable_of_isDiscreteValuationRing`; node charts `O'[u, ϖ'^n/u]`). The radii must lie in `v(K'^×)`: this is what forces ramified `K'` | **proved** (`GaussDescent`) |
| D3a | **Unique extension of Gauss valuations along `K'(X) → C(X)`**: a valuation subring `W` of `C(X)` with `W ∩ C = O_C` and `W ∩ K'(X) = O_{w'_{a,r}}` (`a`, `c ∈ K'`, `v(c) = r`) is `O_{w_{a,r}}` (`eq_gaussRat_of_comap_eq`). Proof: the residue of `(X − a)/c` is transcendental over `κ(O')` (D1), `κ(O_C)/κ(O')` is algebraic (`isAlgebraic_residueField`, from `not_isResidueTranscendental_of_isAlgebraic`), so it is transcendental over `κ(O_C)`; conclude by `IsGaussCoord.eq_of_isResidueTranscendental` (M4/W2) | **proved** (`SemistableReduction/VertexDescent`) |
| D3b | **Vertex sets restrict onto each other.** `L'/K'(X)`, `L/C(X)` fields, `χ : L' → L` compatible with `ratFuncMap φ`: restriction along `χ` maps the vertex set of the normalization in `L` of the tree model over `O_C` *onto* the vertex set of the normalization in `L'` of the tree model over `O'` (`vertexSet_mapsTo`, `vertexSet_surjOn`); surjectivity: Chevalley extension of `W'` to `L`, its restriction to `C(X)` lies over `O_C` (unique extension `O' ⊆ O_C`) and over `w'_i`, hence is `w_i` by D3a. The unique-extension property is a hypothesis `huniq` (for henselian `K'` it is the standard characterization of henselianity; not formalized: Mathlib's `HenselianLocalRing` only covers monic simple roots, and the non-monic Hensel factorization needed is absent) | **proved** (`VertexDescent`: `comap_comap_eq_gaussRat`, `exists_comap_eq_gaussRat`, `vertexSet_mapsTo`, `vertexSet_surjOn`) |
| D3c | **Injectivity after enlarging `K'`**: if `L` is the directed union of subfields `E_j` (e.g. `E_j = L'·K_j`, `K_j ⊇ K'` finite), restriction to some `E_j` is injective on any finite set of valuation subrings of `L` (`exists_injOn_comap`). The vertex set over `C` is finite (W4: `≤ [L : C(X)]` points over each `w_i`), so with D3b: **for `K_j` large the vertex sets over `C` and over `K_j` are in bijection** by restriction. (Equivalently: `Gal(C/K')` permutes the finitely many vertices over `C`; the stabilizers are open, and over the fixed field of their intersection every vertex is fixed, so restriction is injective.) | **proved** (`exists_injOn_comap`; combined with D3b: `exists_vertexSet_bijOn`, a `Set.BijOn` for some `j`, `huniq` for each `K_j` reduces to the base by `eq_of_comap_eq_of_tower`); finiteness of the vertex set over `C` is a hypothesis (from W4/B3) |
| D3d | **Residue fields at the vertices.** For `L` finite over `C(X)` and a vertex `W` over `w_{a,r}`, `κ(W)` is generated over `k` by the residues of finitely many elements of `W` (`exists_finset_adjoin_residue`: `κ(W)` is finite over `κ(w_{a,r}) = k(x̄)` by `FundamentalInequality.finite_residueField`); hence for `L = ⋃ E_j` directed and a finite vertex set there is one `j` with `κ(W)` generated over `k` by the residues of `W ∩ E_j` for all vertices (`exists_adjoin_residue_eq_top`, via `exists_subset_subfield`). Ramification compatibility is not formalized (not needed for generator descent) | **proved** (`SemistableReduction/ResidueDescent`) |
| D3e | **Generator descent** (replaces descent of rings/normality, which would need Raynaud–Gruson and limit arguments). W7/W8 work over `C` and must *expose finitely many elements* witnessing semistability of the normalization `M_C` of the tree model in `F'·C`: (i) the Gauss data `a_i, c_i` (centres, radii; D1); (ii) for each chart, finitely many generators of the normalization chart over the tree chart (integral elements); (iii) at each node: the node coordinates `u', v'` with `u'v' = ε·c`, the units `ε, ε'` and the thickness parameter `c` (`IsAnnulusAt`); (iv) at each smooth or branch point: the étale-chart data (coordinates, units, the Kummer generator and its equation, `IsKummerAt`) — all elements of `F'·C` integral over the tree charts. **Generic lemma (proved):** `exists_isIntegral_of_le_iSup` (finitely many elements integral over a subring contained in a directed union of subrings `A_j` are integral over one `A_j`: the monic equations have coefficients in some `A_j`) and `exists_mem_and_isIntegral` (with `L = ⋃ E_j`: the elements lie in one `E_j = F'·K_j` and are integral over the tree chart `A_j` over `O_j`; the tree chart over `O_C` is the union of those over `O_j` by D2, `sup_map_polyChart`). Then the node/étale interface holds verbatim over the DVR `O_j` (the defining identities are identities in `E_j`), and W8's node lemma over a noetherian DVR gives semistability of the normalization over `O_j` directly; thicknesses are made powers of `ϖ_j` as in D2. No descent of rings, normality or flatness is needed | generic lemma **proved** (`ResidueDescent`); assembly waits for the W7/W8 interface |

**Downstream (W10).** For a finite étale `T → Y`: W7 gives Gauss data over `C`; D1/D2 descend the
tree model to `O'` (semistable over the DVR `O'` after enlarging `K'` so that the radii are in
`v(K'^×)`); D3a–c identify the vertex sets of the normalizations over `O_j` and `O_C`; D3d–e give
the semistable `O_j`-model, turned into a `ModelCode` by M9b/M9c.

### 9.9 W7: semistable vertex sets and the annulus theorem

**Setting.** `C` algebraically closed, complete, `char C = 0`, residue field `k` of
characteristic `p` (as W4); `F' / C(x)` finite separable of degree `n`; `w_s = w_{0,s}` the
Gauss points of the segment `s ∈ (r₁, r₂)` (`gaussRat v 0 s`). Model language as in §9.6: a
convex reduced Gauss tree `V` of `C(x)` (M7), its join model `𝒳_V` (semistable, M7c) and the
normalization `𝒳'_V` of `𝒳_V` in `F'` (M6: vertex set `V'` = all extensions of the `w ∈ V`).
An **edge** of `V` is a node chart `R = O_C[u, c/u]` (`u = (x − a)/c_m`, M7b); its *tube* is
the set of valuations of `C(x)` centred at the node, i.e. the open annulus `|c| < |u| < 1`
(Gauss points `w_{a, s}` on the open segment and everything in their residue discs).

**Target (W7).** A finite convex `V` such that
* (a) every type-2 `w'` of `F'` with `g(κ(w')) > 0` lies over `V` (W6: `TypeTwo.card_le_genus`,
  at most `g(F')` of them, on `wp-tempered-w6`), and every type-2 `w'` with *branching* (more
  than two essential directions, see (A3)) lies over `V`;
* (b) the branch points of `F'/C(x)` (zeros/poles of the discriminant of a primitive element,
  and `∞`) are separated by `V` (each lies in its own residue disc of `V`, and `V` contains the
  Gauss points `w_{α, |α − β|}` of pairs of branch points);
* (c) **(annulus theorem)** at every point `P'` of `𝒳'_V` over a node of `𝒳_V`, the local ring
  of the normalization is étale-locally a node `O_C[u', c'/u']` with `u = ε u'^d`, `ε` a unit
  and `d` the multiplicity (and over each open disc of the complement, the preimage is a
  disjoint union of discs, i.e. `𝒳'_V` is smooth at the points over smooth points).

**Interface correction (W7 → W8): `IsKummerAt` is false in the wild case.** Example: `F' = C(u)`,
`x = u^p + p u`. The branch points are `∞` and `x = (p − 1) u`, `u^{p−1} = −1` (all on
`|x| = 1`), so `A = {|p|^{p/(p−1)} < |x| < 1}` contains none; its preimage
`{|p|^{1/(p−1)} < |u| < 1}` is an open annulus (Newton polygon of `u^p + pu − x`), mapped with
degree `p`, residue extension `x̄ = ū^p` (purely inseparable) at every `w_s`, so every type-2
point over `A` is rational with two directions. The normalization of the node at `A` is the node
in `u`. But it is not a Kummer extension `T^p = ε x` with `ε` a unit of the (henselized) base
node: for such an extension the different of `\hat F'_{w'} / \hat F_{w_s}` is `|p|` for all `s`
(`O_{w'} = O_{w}[T']`, `T' = T/c^{1/p}`, `|x ∂_x ε| ≤ |ε − ε(0)| < 1`), while for
`x = u^p + pu` it is `|f'(u)|·|u|/|x| = |p|·s^{(1−p)/p}`, not constant (Cohen–Temkin–Trushin,
*Morphisms of Berkovich curves and the different function*, §3.4; Berkovich: only *tame* étale
covers of annuli are Kummer). Hence:
* `IsKummerAt` (W8, `KummerNode.lean`) remains the right hypothesis **only in the tame case**
  (`p ∤ d`, Abhyankar's lemma, §9.2 (i));
* in the wild case W7 must deliver the node itself: **`IsAnnulusAt`** — the local ring of the
  normalization at `P'` and `Node O_C c'` have a common étale neighbourhood (this is
  `LocalModel.IsSemistableAt`), together with the multiplicity datum `u = ε u'^d` for
  harmonicity (W8′). W8's node analysis then reduces to bookkeeping in the wild case.

**Choice of route for (c).** The literature proofs of the wild annulus theorem all rest on the
local structure of Berkovich curves (Bosch–Lütkebohmert, *Stable reduction and uniformization
of abelian varieties I*, §2–§5: reductions of affinoids and the reduced fibre theorem;
Baker–Payne–Rabinoff, *On the structure of non-archimedean analytic curves*: complements of a
semistable vertex set, which presupposes semistable reduction; Temkin, *Stable modification of
relative curves* §3–§5: local uniformization of one-dimensional valued field extensions;
Cohen–Temkin–Trushin: the different function is piecewise monomial). The route closest to the
existing infrastructure (W4, W5 M6/M7, W6 G6.4–G6.8) is the **tube-degree + δ-count** route:

| # | Statement | Inputs | Status | Size |
|---|---|---|---|---|
| S1 | **units of a base annulus**: `φ ∈ C(x)ˣ` with no zero/pole of absolute value in `S` is `c xᵐ (1 + g)` with `w_s(g) < 1` for `s ∈ S`; `w_s(φ) = |c| sᵐ` (`IsMonomialOn`, a subgroup) | Gauss lemma, `C` alg. closed | **proved** (`AnnulusUnit`) | 0.15k |
| S2 | **norm formula**: `w(N_{F'/C(x)} y) = Π_{w' ∣ w} w'(y)^{f(w')}` for a Gauss point `w` (W4: `e = 1`, local degree `= f`); hence `s ↦ Π_{w' ∣ w_s} w'(y)^{f(w')}` is piecewise monomial (S1 applied to `N(y)`), and so is every elementary symmetric function of the multiset `{w'(y)}` (charpoly coefficients; Newton polygon) | `LocalGlobal` (`Local K g`, `toLocal`), `Algebra.norm_eq_prod_embeddings`, `spectralNorm` = function of the minimal polynomial | **proved** in the general local–global form (`NormFormula`: `algebraMap_norm_eq_prod` `N(y) = ∏_g N_{Local K g/K}(toLocal g y)` via `embeddingOf_bijective`, `norm_algebraNorm_local`, `norm_algebraMap_norm_eq_prod` `‖N y‖ = ∏_g extValuation g (y)^{deg g}`); Gauss-point form proved (`GaussNorm`: `factorEquiv`, `natDegree_eq_ramificationIdx_mul_inertiaDeg` (local degree `= e f`, W4 termwise), `gaussRat_norm_eq_prod`: `w_{a,r}(N y) = ∏_{w'} w'(y)^{e(w') f(w')}`) | 0.4k |
| S3 | **two directions**: genus `0`, `z ∉ k` with one zero `P` and one pole `Q` ⇒ `κ = k(t)`, `(t) = P − Q`, `z = λ tᵈ`, `d = [κ : k(z)]` | R5–R7 | **proved** (`TwoDirections`) | 0.2k |
| S4 | **points over the node** (replaces the completion plan): the node chart `nodeRing c = O_C[x, c/x]` (= `AnnulusModel.nodeChart`) is integrally closed with fraction field `C(x)`, so characteristic polynomials of elements of `R' = integralClosure (nodeRing c) F'` lift to `nodeRing c` (`exists_lift_normPoly`); every element of `nodeRing c` is a constant plus something of value `< 1` on the whole open segment (`exists_const`), the node ideal `tubeIdeal c` is maximal; elements of `R'` have value `≤ 1` at all extensions over the open segment; the **centre** `{y ∈ R' : w'(y) < 1}` of each extension is a maximal ideal over the node (`center_isMaximal`) | `AnnulusModel`, Mathlib `minpoly.isIntegrallyClosed_eq_field_fractions'`, `Valuation.Integers` | **proved** (`GaussTube`, `TubePoints`) | 0.4k |
| S5 | **tube degree is constant**: the *tube count* `Σ_{g : ‖toLocal g y‖ < 1} deg g = natTrailingDegree (P mod 𝔭)` for any `y` with `‖y‖ ≤ 1` at all extensions and a lift `P ∈ A[X]` of its characteristic polynomial (`TubeCount.sum_natDegree_eq_natTrailingDegree`; the characteristic polynomial is the product of the local ones, `normPoly_map_eq_prod`, and residue orders add, `IsResOrder.mul`); along the open segment `𝔭 = tubeIdeal c` for every radius, so `Σ_{w' ∣ w_{0,s}, w'(y) < 1} e f` does not depend on `s` (`GaussTube.sum_ramificationIdx_mul_inertiaDeg_eq`); with a separating element `e ≡ 1` at `P'`, `e ∈` the other (finitely many) centres: **`tubeDegree_eq`** — `d_{P'} = Σ_{centre w' = P'} e f` is the same at all radii of the open segment (in `|C^×|`) | S2, S4, W4 | **proved** (`TubeCount`, `GaussTube`, `TubePoints`) | 0.7k |
| S6 | **matching at the vertices**: `d_{P'} = Σ_{(v, Q) at P'} ord_Q(x̄)` over the branches `Q` (zeros of `x̄` on the residue curves `κ(v)`, `v ∣ w_{0,1}`) of the outer component through `P'`. Proof: (i) **residue of the norm at the Gauss point** `res N(z) = ∏_v N_{κ(v)/κ(w_{0,1})}(z̄_v)` — the reduced matrix of `z` in the orthonormal basis of G6.3 is block diagonal (`GaussFibre.exists_orthonormal_basis'` now exposes the residues of the basis; `Matrix.det_blockDiagonal''` for blocks of varying size); (ii) **norm specialization at a place**: for `x ∈ κ ∖ k` and `f` regular at the zeros `Q` of `x`, `N_{κ/k(x)}(f)(0) = ∏_Q f(Q)^{ord_Q x}`, by a *ramified orthonormal basis* `b_{Q,j}` (`ord_Q b_{Q,j} = j`, high order at the other zeros): the key valuation computation gives independence, integrality of coordinates and triangularity of the reduced matrix of `f` — **no separability is needed**, so the Frobenius twist is unnecessary; (iii) glue: node chart elements are constants plus elements vanishing at all branches (`exists_const_red`); branch reductions `placeHom`, maximal ideals `placeIdeal` over the node; values at `x̄ = 0` of elements of `κ(w_{0,1})` are independent of the residue curve (`res_algebraMap_eq`); the reduction of the characteristic polynomial at a branch is `∏_v ∏_Q (X − ȳ(Q))^{ord_Q x̄}` (`map_lift_eq_prod`); with a separating element for `P'` among the centres and branch ideals: **`tubeDegree_eq_vertexDegree`** | S5, G6.3, R5 | **proved** (`ResidueNorm`, `PlaceNorm`, `VertexMatch` for the outer vertex; `InnerVertex` for the inner vertex: the inversion `x ↦ c/x` exchanges `w_{0,s}` and `w_{0,|c|/s}` and preserves the node chart, the twist `Inv c F'` makes the inner vertex the outer one, `tubeDegree_eq_vertexDegree_inv`) | 1.8k |
| S7 | **δ-count**: for the normalization `𝒳'_V`, `g(F') = Σ_{w' ∈ V'} g(κ(w')) + b₁(Γ_{V'}) + Σ_{P'} δ'_{P'}` with `δ'_{P'} = δ_{P'} − (r_{P'} − 1) ≥ 0` (`r` = number of branches), `δ'_{P'} = 0` iff the special fibre has an ordinary double (resp. smooth) point at `P'`; this is G6.6 with **equality** (the codimension of `ρ(L(m(x)_∞)°)` in `⊕ L_{κ_j}(m(x̄)_∞)` is the total `δ` of the special fibre: the gluing conditions of G6.7 at all branches of all closed points, independent for `m ≫ 0`) | G6.4–G6.8 (W6), R7 | planned (shares W6's sharp form) | 1.5k |
| S8 | **upper bound / local Riemann–Hurwitz**: for `V` satisfying (a), (b) and the two-direction condition on every type-2 point over every edge (S3) and the one-direction condition in every disc, `g(F') ≤ Σ_{V'} g + b₁(Γ_{V'})`; proof by comparing Riemann–Hurwitz for `F'/C(x)` (`2g − 2 = −2n + deg Diff`, char 0: tame at type-1 points) with Riemann–Hurwitz for the residue curves `κ(w')/k(x̄)` (wild/inseparable: Hurwitz with the residue different) through the **different function** along the edges (piecewise monomial by S2 applied to `y = P'(θ)` with `θ` a primitive element integral at the tube; slope at a vertex in direction `Q` = local contribution of `Q` to the residue different — CTT Thm 4.6.4 / 3.4, in valuative form). With S7: `δ' = 0` everywhere | S2, S3, S5, S6, CTT §3–§4 | planned (**hard core**) | 2–3k |
| S9 | **node lemma** (over a DVR `O`, for a normal chart `B` of finite type): if the special fibre has an ordinary double point at `𝔭` (`IsOrdinaryDoublePoint` on `B_𝔭`: maximal ideal `(ϖ, u', v')`, residue field that of `O`, `u' v' ∈ (ϖ)`, branches `𝔔₁ ∌ u'`, `𝔔₂ ∌ v'` with `e = 1`, no other components through `𝔭`), `s x ≡ η u'^d` mod `(ϖ, v')` (`s, η ∉ 𝔭`) and `y ∉ 𝔔₂`, then `IsAnnulusAt ϖ x y d 𝔭` (`isAnnulusAt_of_isOrdinaryDoublePoint`). Proof: finite Newton iteration in `B_𝔭` (`B_𝔭 = O + (ϖ, u, v)`) to `u v = c + ϖ^{N+2} g`; a Krull-divisor argument (`KrullDVR`) and the order on the outer branch bound `v(c) ≤ N`, so `u v = ϖⁿ · unit` exactly, `N = d n`, `x = ε u^d`, `y = ε' v^d` (`IsOrdinaryDoublePoint.exists_node`); the node embeds (`Node.lift_injective`, coordinates transcendental); `B_t` is unramified hence étale over the node at `𝔭` (`formallyUnramified_of_map_maximalIdeal`, `isEtaleAt_of_isUnramifiedAt` via Mathlib's unramified local structure, `EtaleLocalDomain`). No completion is used (over `O_C` the `𝔪`-adic completion collapses, `𝔪_C = 𝔪_C²`) | S6, `Node`, Mathlib ZMT / unramified local structure | **proved** (`NodeLemma`, `NodeDeformation`, `UnramifiedNode`, `KrullDVR`, `EtaleLocalDomain`; `wp-w7-s9`) | 1.3k |
| S10 | **choice of `V`** (a), (b): restrictions of the `≤ g(F')` positive-genus points (W2 + W6), the separating Gauss points of the branch points, and the finitely many breakpoints of the different function on the convex hull (S2/S8; outside the convex hull of the branch points every disc is mapped by discs, `d_{P'} = 1` beyond the last breakpoint); convex closure (M7b). **Also `ModelCode.NoLoops`** (requested by W10): every node point lies on two *distinct* components — achieved by subdividing every loop edge by an interior Gauss point of its annulus (a vertex in the middle of the segment; the tube degrees are unchanged by S5) | W2, W6, S2, S8 | planned | 0.6k |

**Tame case shortcut.** If `p ∤ [F' : C(x)]` (or more generally `p ∤ d_{P'}` for all `P'`),
S7–S8 are not needed: over the tube, `F'` is a product of Kummer extensions `T^d = φ` with `φ`
in normal form S1 (`p ∤ m` after a unit change), so `IsKummerAt` holds and W8's
`Node.kummer_isIntegralClosure` applies. This covers the pro-`p'` applications.

**Estimate and status.** S1, S3 and the general form of S2 proved (≈ 0.6k: `AnnulusUnit`, `TwoDirections`, `NormFormula`). The remainder ≈ **8–10k lines**, the core being
S7–S8 (a valuative local Riemann–Hurwitz formula / the different function of
Cohen–Temkin–Trushin) and S4–S6 (completed node rings and their decompositions; Mathlib has
adic completions and Hensel's lemma for adically complete rings, but no henselization). This is
substantially larger than the original W7 estimate; the alternative (Temkin's local
uniformization at type-5 points plus gluing of annuli along the segment) has the same core
(local structure of directions at type-2 points) and no smaller prerequisites.

**Targeted W10 Props (and the base).** The W-chain targets exactly: `Statement`, `Statement.Strong`,
`Statement.Simultaneous` (incl. the W8′ harmonic output clauses to be added there), all stated for
**complete** discretely valued `K` of characteristic `0` (`[IsAdicComplete (maximalIdeal O) O]`;
changed from henselian, since unique extension of valuations is proved for complete bases only).
`Statement.Harmonic` and `Statement.Modification` are **not targeted**; anything consuming them
must be re-planned on `Statement.Simultaneous`, or the needed birational clause (e.g. thicknesses
along the chain over a node add up) must first be added to the targeted list here. Consequence for
§4/§10: the identification with André's group (Theorem A) is claimed only for complete base fields;
for henselian non-complete `K` the tempered group is defined but not identified.
**Finiteness over `O_C` (resolved for S4–S6).** The integral closure `R'` of the node chart over
the non-noetherian `O_C` is *not* shown to be finite (finiteness is essentially equivalent to the
stabilization of normalizations under base change, i.e. part of the theorem). S4–S6 are therefore
formulated without it and without completions: points over the node are the centres of the
(finitely many, W4) extensions of the Gauss points, separated by products of elements of
maximal ideals, and tube degrees are computed by the tube count, whose right side
(`natTrailingDegree (P mod 𝔭)`) is algebraic. S7–S9 work with finitely many vertices and points,
so they can stay over `O_C`; where a noetherian argument is unavoidable (S7's `δ`-count uses
lengths of the special fibre), it is run over a DVR `O_E` after picking the field of definition
of the finitely many witnesses below (W9 D1–D3c).

**S9 over a DVR (replaces the earlier witness form).** The earlier plan stated S9 over `O_C` in
"witness form" with a birational chart `A' = O_C[u', v'][1/h]` and `F' = C(x)(u')`; this is false
in general (it forces `F'` rational: a node point is only *étale*-locally a node), and over `O_C`
the completion argument collapses and `R'` is not known to be of finite type (Mathlib's unramified
local structure needs it). S9 is therefore stated and proved over a DVR `O = O_E` for a normal chart
`B` of finite type (`isAnnulusAt_of_isOrdinaryDoublePoint`). Its hypotheses are special-fibre
statements delivered by S7/S8 over `O_E` (agreed with the S7 agent): `𝔭B_𝔭 = (ϖ, u', v')`,
`κ(𝔭) = κ(O_E)`, `u'v' ∈ ϖB_𝔭` (the reduced special fibre is the fibre product of the two branch
rings), the branches `𝔔₁, 𝔔₂` with `e = 1` and no others, `x ≡ η u'^d` on the outer branch (S6),
`y` a unit on the inner branch. The exact node identity `u v = ϖⁿ` is *produced* by S9 (Newton
iteration), not assumed. The étale neighbourhood is a basic open of `B_t` which is standard étale
over the node (Mathlib `IsEtaleAt.exists_isStandardEtale` gives explicit witnesses if W10 needs
them). **Branch data for W8′ H5**: the output coordinates satisfy `u ∉ 𝔔₁`, `v ∉ 𝔔₂`,
`u v = ϖⁿ`, and the only DVR primes of `B_𝔭` containing `ϖ` are `𝔔₁, 𝔔₂`
(`IsOrdinaryDoublePoint.eq_or_eq_of_isDiscreteValuationRing`), i.e. `IsBranchNode` with the
uniqueness of the two branch vertices (the translation to `ZariskiHarmonic.IsBranchNode` on
subrings of the function field is part of H5's assembly).

**S7 plan (δ-count; lemma level).** The count runs over `C`, because Riemann–Roch (Part R) exists
only over algebraically closed fields. The local structure is deduced over `C` and then transferred
to the DVR `O_E` of W9, where S9 consumes it (agreed with S9: hypotheses (h2), (h3) below). Notation:
`V` a convex Gauss tree with node charts, `V'` the extensions, `ρ` the reduction to the residue
curves `κ(w')` (`ρ_{w'}(y)` is the residue at `w'`), `R'_e = Rint` the integral closure of the
node chart of an edge `e` (normalized so that `e` joins `w_{0,1}` and `w_{0,|c|}`), and `P'` a
maximal ideal of `R'_e` over the node. Its branches are the pairs `(w', Q)`, where `Q` is a place
of `κ(w')` centred at `P'` (`placeIdeal`, S6). `Õ_{P'} = Π_{(w',Q)} O_Q`, `Ō_{P'} = ρ(R'_{e,P'})`,
the jet kernel is `K_M = {ord_Q ≥ M at every branch}`, and
`δ^{(M)}_{P'} = dim_k Õ/(Ō + K_M)`.

| # | Statement | Proof / inputs |
|---|---|---|
| S7.1 | **jet interpolation**: for `D` of large degree with `D(Q) = 0` on a finite set `S` of places, every family of targets `τ_Q ∈ O_Q` is matched to order `M` by some `f ∈ L(D)` | `exists_interpolating` (R7) yields `f_{Q,n}` of exact order `n` at `Q` and order `≥ M` at `S ∖ {Q}`. Correct the error one order at a time with `c = res((τ_Q − f)/f_{Q,n})` |
| S7.2 | **abstract δ-count**: `R ⊆ W = Π_j L(D_j)` (`deg D_j ≫ 0`). Points `p` have pairwise disjoint branch sets and condition spaces `Ō_p` with `R ⊆ Ō_p + K_{M,p}`. If `n_p` elements of `Õ_p` are independent modulo `Ō_p + K_{M,p}`, then `dim R + Σ_p n_p ≤ dim W` | S7.1 lifts the independent jets to elements of `W` that vanish to order `M` at the other points; linear algebra |
| S7.3 | `δ^{(M)} ≥ r − 1` for `M ≥ 1` (all residues of elements of `Ō` agree: `ρ(y)(Q) = y mod P'`); `δ^{(M)}` is monotone in `M` | the indicators of `r − 1` branches |
| S7.4 | **lattice reduction for several Gauss points**: for a finite set `V` of Gauss points and a finite-dimensional `U ⊆ F'`, `dim_k ρ(U°) = dim_C U` for `‖·‖ = max_{w ∈ V} gnorm_w` | for each `w`, G6.4 gives `T_w : U → C^{J_w}` with `‖T_w f‖ = |γ_w| gnorm_w f`. The map `(γ_w⁻¹ T_w)_w` is isometric into the sup norm; `exists_orthonormal_of_linearMap`. Needs the coordinate change `x ↦ (x − a)/c` (type synonym, as `Inv` in `InnerVertex`) |
| S7.5 | **the divisor**: `D_m = m Σ_{w ∈ V} (x − a_w)_0`, where the direction `x̄_w = 0` at `w` points to no vertex. For `f ∈ L(D_m)` with `‖f‖_V ≤ 1`, `ρ_{w'}(f) ∈ L_{κ(w')}(m (x̄_w)_0)`; at a node point, `f·h ∈ R'_e` for some `h ∈ R'_e ∖ P'` | G6.5 in the coordinate `x_w` with the twist `Π_u ((x − a_u)/λ_u)^m`; `∞` at the root via `x_w⁻¹`. The node chart needs the **maximum principle**: `y` integral over `C[x, x⁻¹]` with `w'(y) ≤ 1` at the extensions of both end points lies in `R'_e` (charpoly coefficients are Laurent polynomials bounded at both radii) |
| S7.6 | **δ-count over `C`**: for every finite set of node points and every `M`, `Σ_{V'} g(κ(w')) + Σ_{P'} δ^{(M)}_{P'} ≤ g(F') + #V' − 1`. With `b₁ = Σ_{P'} (r_{P'} − 1) − #V' + 1` this is `g(F') ≥ Σ g + b₁ + Σ δ'^{(M)}`; with S8 (`g(F') ≤ Σ g + b₁`, same `b₁`) every `δ'^{(M)}_{P'} = 0` | S7.2 with `R = ρ(L(D_m)°)`, S7.4 (`dim R = ℓ(D_m)`), R7 on `F'` and on the `κ(w')`, `deg D_m = m #V N` |
| S7.7 | **finiteness and conductor over `C`**: `Λ = ρ(R'_e)` is finite over `k[X, Y]/(XY)` (a submodule of the finite product of the integral closures of `k[x̄]`, `k[ȳ]` in the `κ(w')`; `k` perfect, separating element + Frobenius); a nonzerodivisor `s ∈ Λ` lies in the conductor, so `K_M ⊆ Ō` for `M ≫ 0` and `δ = δ^{(M)}` | `ChangeOfGenerator.exists_transcendental_isSeparable`, `IsIntegralClosure.finite` |
| S7.8 | **ordinary double point over `C`**: if `r = 2` and `δ' = 0`, then `Ō = {(a, b) : a(Q₁) = b(Q₂)}`, and for every `u', v' ∈ P'` with `w'₂(u') < 1`, `ord_{Q₁} ū' = 1`, `w'₁(v') < 1`, `ord_{Q₂} v̄' = 1`: `P' R'_{P'} = (u', v') + 𝔪_C R'_{P'}`. Also `x ≡ η u'^d` modulo `ker ρ`, `η ∉ P'`, by S6 | `ker ρ = 𝔪_C R'_{P'}` (the value group is `|C^×|` and the maximum principle of S7.5) |
| S7.9 | **transfer to `O_E`** (S9's (h2), (h3)): `E` large enough that (i) the vertices biject (D3c); (ii) `e_E = 1` and `f_E = f_C` (D3d gives `f_C ≤ f_E`, and the fundamental inequality gives `Σ e_E f_E ≤ N = Σ f_C`); (iii) `Λ_C = k·ρ(B_E)` (the finitely many generators of S7.7 descend, D3e); (iv) the branches and `κ(𝔭)` are `κ_E`-rational. Then `B/ϖB ↪ Π κ_E(w')` (reduced, (ii)), and `Λ_E ⊗ k = Λ_C` with `Λ_C ∩ Π κ_E(w') = Λ_E` (linear disjointness from (ii)). So `Ō_E` is the fibre product, and (h2) `𝔭 B_𝔭 = (ϖ, u', v') B_𝔭` holds for every `u', v'` as in S7.8 (Nakayama is not even needed: `ker ρ = ϖ B_𝔭` by e = 1 and the maximum principle over `E`), and (h3)(B) `x ≡ η u'^d mod ϖ B_𝔭` | D3a–D3e, `FundamentalInequality` |

Not delivered by S7: S9's (h1) `u' v' = ϖⁿ·unit` is not a special-fibre statement (δ' = 0 only gives
`u' v' ∈ ϖ B_𝔭`). Estimate: S7.1–S7.3 ≈ 0.4k, S7.4–S7.6 ≈ 1.2k, S7.7–S7.8 ≈ 0.6k, S7.9 ≈ 0.8k.
Files: `DeltaCount` (S7.1–S7.3).

**S7 status (wp-tempered-s7).** Proved over `C`: S7.1–S7.6 and S7.8, plus the conductor/closedness
part of S7.7.
- Files: `DeltaCount`, `DeltaGenus`, `MultiGauss`, `LatticeReduction`, `NodeMaximum`,
  `CurveIntegralClosure`, `CurveGenerators`, `ConductorLocal`, `NodeSide`, `NodeDouble`,
  `NodePoints`, `TreeData`, `TreeDivisor`, `TreeReduction`, `TreeNode`, `TreeCount`, `TreePoints`.
- The tree instantiation is over `TreeCount.TreeData` (vertices `(aᵢ, cᵢ)`, edges `par`/`chi`,
  free directions `bᵢ`). The node points of an edge `e` (`TreeData.NP`) are the points of
  `Rint c_e F` (chart `x_e = (x₀ − a_{χe})/c_{πe}`, `c_e = c_{χe}/c_{πe}`) that have an outer
  branch. `TreeData.Sp P` collects the outer and inner branches through `P`. The condition space
  `TreeData.Oc P` holds the fractions `y/s` of `R'_e` with `s ∉ P'`.
- `TreeData.delta_count`: `Σ_W g(κ(W)) + Σ_P (r_P − 1) ≤ g(F) + #S − 1`.
- `TreeData.jets_of_le`: under the reverse inequality, `eqRes ≤ Oc ⊔ K_M` at every node point.
- `TreeData.isNodeODP_of_le`: under the reverse inequality, every point with one outer and one
  inner branch is `GaussTube.IsNodeODP`. It goes through `GaussTube.isNodeODP_of_jets`, which
  uses `NodeDouble.exists_fp`.
- S7.9 (transfer to `O_E`) was reassigned to L3/R4/O1.

**Estimate and status.** Proved: S1, S2 (general and Gauss-point form), S3, S4, S5, S6 (outer
vertex) (`AnnulusUnit`, `NormFormula`, `GaussNorm`, `TwoDirections`, `TubeCount`, `GaussTube`,
`TubePoints`, `ResidueNorm`, `PlaceNorm`, `VertexMatch`; ≈ 3.3k lines) and the interface
`AnnulusAt`, plus `InnerVertex` (≈ 0.4k). Remaining: S7 (≈ 1.5k),
S8 (the hard core, ≈ 2–3k: a valuative local Riemann–Hurwitz formula / the different function of
Cohen–Temkin–Trushin), S9 (≈ 0.8k, witness form), S10 (≈ 0.6k): ≈ 6–7k lines.

**Targeted list update.** `Statement.StrongComponent` (`SemistableReduction/StrongComponent.lean`,
requested by Theorem B's domination step) supersedes `Statement.Strong`: identical except that the
connected-special-fibre clause is replaced by the component clause (for every primitive idempotent
`ε` of `K' ⊗_K B` a clopen split semistable sub-model with connected special fibre, stable under the
stabiliser of `ε`). The targeted W10 Props are now `Statement`, `Statement.StrongComponent`
(to be extended by `ModelCode.NoLoops` when it lands), `Statement.Simultaneous` (with
`IsHarmonic`) and `Statement.HarmonicGeneral` (with `NoLoops` hypothesis, (H2) as `≥`).
`Statement.Strong` is kept for reference, untargeted.

**S8 analysis (2026-10): the different-function route is circular; revised plan.**

*Finding.* Cohen–Temkin–Trushin (arXiv 1408.2949) work throughout with skeletons, i.e. they
*assume* the semistable reduction theorem (§3.5 "Global structure": "the semistable reduction
theorem asserts that any nice compact curve possesses a skeleton"). Every global statement about
the different function that S8 was to use depends on it: the restrictions on slopes (§4.2,
`restrictth`, proof via simultaneous semistable reduction along an interval), the triviality of
`δ_f` off a skeleton and `R_y = 0` at type-4 points (`deltatrivth`), and the genus formulas
(`genusth`, `genusth2`, `coverdisclem`). Only the *local* Riemann–Hurwitz formula at a single type-2
point (`prop:local_RH`) is skeleton-free, and it says nothing about genus hidden away from the type-2
points one looks at. CTT state the logical status themselves (remark after `unramparam`, §2.1): the
semistable reduction theorem is equivalent to Temkin's *uniformization of one-dimensional valued
fields* (every one-dimensional analytic `C`-field has an unramified parameter; Temkin, *Stable
modification of relative curves*, Thm `fieldunif1` of §2, proved in §6; "direct though involved"). Hence:

* the S8 row as planned (RH for `F'/C(x)` + RH for the residue curves + the different along the
  edges) cannot give `g(F') ≤ Σ g + b₁`: all three are compatible with genus hidden at non-type-2
  limit points (types 4 and 5), and the different is piecewise monomial with *finitely many*
  breakpoints only once a skeleton exists. The pointwise hypotheses of the S8 row (two directions
  over edges, one direction in discs, at every type-2 point) do not help for the same reason;
* the S10 claim "outside the convex hull of the branch points every disc is mapped by discs" is
  **false** in the wild case. Example (Matignon type): `p ∤ m ≥ 2`, `λ^{p−1} = −p`,
  `F' = C(x, y)`, `y^p = 1 + λ^p x^m`. The branch points are `∞` and the zeros of `1 + λ^p x^m`, on
  `|x| = R = |p|^{−p/(m(p−1))} > 1`, so `w_{0,1}` lies in the residue disc of `w_{0,R}` towards
  `0`, off the hull. With `y = 1 + λz` the equation becomes `z^p − z + (terms of norm < 1) = x^m`,
  so the residue curve over `w_{0,1}` is the Artin–Schreier curve `z̄^p − z̄ = x̄^m` of genus
  `(p−1)(m−1)/2 > 0`: the preimage of a branch-point-free disc carries genus.

*What is (and is not) needed.* With S7.6 (`g(F') ≥ Σ_{V'} g + b₁ + Σ_{P'} δ'_{P'}`) the hidden genus
`h(V) = g(F') − Σ_{V'} g − b₁(Γ_{V'})` is `≥ 0`, non-increasing under refinement of `V`, and local.
S8 must show `inf_V h(V) = 0`; this is the analytic genus formula, i.e. the content of the
semistable reduction theorem, and has to be proved, not quoted. Neither a Riemann–Hurwitz formula
nor the different function is needed for it. (A characteristic-free Riemann–Hurwitz formula in
Euler-characteristic form, `Σ_j (g(κ_j) − 1) + n = −Σ_u [O'_u : ⟨b⟩_{O_u}]` for a basis `b` of a
product of function fields `κ_j` over `k(t)`, proved from `ell_eq_of_le_degree` by comparing
`B ∩ tᵐ N` for `O_∞`-lattices `N`, localizes `h(V)` into lattice defects of the discs and annuli of
`V` without S7; it is a reformulation, not a proof, and is not pursued.)

*Revised lemma-level plan for S8 (existence form, merges S8 and S10).* **Superseded** (2026-10)
by the [AW] structure S8.A–S8.C of §9.10 ("Decision"); kept for the record.

| # | Statement | Inputs / remarks | Size |
|---|---|---|---|
| S8.0 | **limit valuations of `C(x)`**: every valuation `w` of `C(x)` extending `v_C` is approximated by Gauss points: for every polynomial `f` there is `a` with `w(f) = w_{a', w(x − a')}(f)` for all `a'` with `w(x − a') ≤ w(x − a)`; if `inf_a w(x − a)` is attained, `w = w_{a, w(x−a)}` (types 2, 3), otherwise `w` is the limit of a nested sequence of Gauss points (type 4) | factor into linear factors (as W2) | 0.2k, **proved** (`GaussLimit`) |
| S8.1 | **compactness (König)**: if `h(V) > 0` for every finite `V ⊇ V₀`, there is a limit point `ξ` (type 1, 3, 4, or a type-5 direction at a type-2 point) every neighbourhood of which (disc or annulus of some refinement) carries hidden genus | `h` is additive over the discs/annuli of `V` (S7 localization) and integer-valued; refinements split it | 0.8k |
| S8.2 | **type 1** (char 0): around `a ∈ P¹(C)` there is `s₀` such that the preimage of the disc `|x − a| < s₀` is a disjoint union of discs `y_P^{e_P} = (x − a)·ε_P` | Puiseux/algebraic power series converge (Eisenstein bounds); tube count S5 in the small disc | 1k |
| S8.3 | **type 5** (directions at a type-2 point `z`): for `z'` close to `z` in direction `u` the annulus `(z', z)` carries no hidden genus | W4 at `z`, separating residue parameter (Temkin `fieldunif1`(iii)), S5/S6 | 0.8k |
| S8.4 | **type 3** (Gauss points of irrational radius) | W4 for `r ∉ |C^×|` (cartesian, `e > 1` possible) | 0.6k |
| S8.5 | **type 4** (the core): a one-dimensional field of type 4 over `C` has an unramified parameter; hence a small disc around the type-4 point carries no hidden genus | Temkin 2010 §6.1–6.3 (immediate degree-`p` extensions, critical cosets `b + S_{a,s}`, uniformization of fields topologically generated by one element); alternative: Arzdorf–Wewers (arXiv 1211.4624: Galois closure, inertia at a type-4 point is a `p`-group, reduction to `p`-cyclic Kummer covers analysed with Matignon's `p`-Taylor expansions; needs Bosch–Lütkebohmert Lemma 2.4) | 4–6k |
| S8.6 | **assembly**: finitely many neighbourhoods of S8.2–S8.5 cover the limit points (S8.1), so some finite `V` has `h(V) = 0`; with S7, `δ' = 0` at every node point | S8.1–S8.5, S7 | 0.4k |

Revised estimate for S8 (with S10): **8–10k lines**, dominated by S8.5, which needs the theory of
type-4 valuations (completions of `C(x)` at non-Gauss valuations, immediate extensions) that the
project does not have yet. The tame case (all residue extensions over the relevant points of
degree prime to `p`, e.g. Galois group of order prime to `p`) needs none of this (Kummer, §9.2 (i)).

**S8.1–S8.4: lemma-level plan (2026-10, branch `wp-tempered-s81`).**

**Status: superseded by the Arzdorf–Wewers global structure (§9.10)**, which replaces the
compactness argument S8.1 and absorbs S8.2/S8.4. Kept as proved and possibly reusable: S8.1
(`DiscLimit`: limit valuations of nested discs, germs of annuli) and S8.2a (`SplitDisc`: Hensel
with a scaling in the completion of `E(x)` at an arbitrary valuation, splitting over small discs
at unramified classical points, local degree one). The rest of this plan is not pursued; the
type-5 analysis S8.3 reappears as §9.10 L3 (Bosch–Lütkebohmert Lemma 2.4).

*Interface with S7.* S7 (`DeltaGenus`, branch `wp-tempered-s7`) proves, for a fixed vertex set,
`Σ_{V'} g + b₁ + Σ_{P'} δ'_{P'} ≤ g(F')` with `b₁ = Σ_{P'}(r_{P'} − 1) − #V' + 1`
(`sum_genus_add_sum_card_sub_one_le`) and "`h(V) ≤ 0` ⇒ every `δ'_{P'} = 0`"
(`card_le_of_indep`). It does **not** give monotonicity of `h` under refinement or its locality
(both need the equality `g = Σ g + b₁ + Σ δ'`, i.e. S8 itself). Hence S8.1 is formulated without
`h`: it is the valuation-theoretic limit construction for nested pieces (discs, annuli) of
`P¹_C`, and the assembly S8.6 works with a predicate "the piece `U` is *good*" (its preimage
is a disjoint union of discs, resp. annuli), which is hereditary for sub-pieces, together with
S7's bound `Σ δ' ≤ h(V)` (finitely many bad pieces for a fixed `V`) and an S9-type bridge
"good piece ⇔ `δ' = 0` at the points over it".

*S8.1 (compactness: limits of nested pieces).* `K` algebraically closed with a valuation `v`
(any value group), pieces are closed discs `D(a, r) = {w : w(X − a) ≤ r}`.

| # | Statement | Inputs | Size |
|---|---|---|---|
| S8.1a | **eventual limits of valuations**: a sequence of valuations `wₙ` of a ring which is eventually constant at every element has a limit valuation `w` (`w f = wₙ f` for `n ≫ 0`) | — | 0.05k, **proved** (`DiscLimit.limit`) |
| S8.1b | **type 4**: for nested discs `D(aₙ, rₙ)` (`r_{n+1} ≤ rₙ`, `v(a_{n+1} − aₙ) ≤ rₙ`) without a common point of `K`, `w_{aₙ,rₙ}(f)` is eventually constant for every `f ∈ K(X)`; the limit `w` extends `v`, lies in every disc (`w(X − aₙ) ≤ rₙ`), is the **unique** valuation extending `v` with this property, and is not a Gauss valuation; `w(X − b) = v(b − a_m)` as soon as `b ∉ D(a_m, r_m)` | S8.1a, W1, `valuation_ratFunc_ext_of_linear` | 0.2k, **proved** (`DiscLimit`: `isEventuallyConst_gaussRat`, `limitVal`, `limitVal_lin_le`, `eq_limitVal`, `limitVal_ne_gaussRat`) |
| S8.1c | **common point**: if `b ∈ ⋂ D(aₙ, rₙ)` then `w_{aₙ,rₙ} = w_{b,rₙ}`; **type 1**: if moreover `rₙ` tends to `0` (below every unit), no valuation extending `v` lies in all discs, and `w_{aₙ,rₙ}(p) = v(p(b))` for `n ≫ 0` whenever `p(b) ≠ 0` | W1 | 0.1k, **proved** (`gaussRat_eq_of_le`, `not_forall_le_of_tendsto_zero`, `eventually_gaussRat_eq_eval`) |
| S8.1d | **types 3 and 5 (germs at a radius)**: for `φ ≠ 0` and a radius `ρ`, `φ` is monomial (S1) on a one-sided interval `(ρ, ρ')` (resp. `(ρ', ρ)`), and on a two-sided interval `(ρ₁, ρ₂) ∋ ρ` if `ρ ∉ v(K^×)` (no zero or pole of `φ` has absolute value `ρ`) | S1 (`AnnulusUnit`) | 0.1k, **proved** (`exists_isMonomialOn_above`, `_below`, `_around`) |

*S8.2 (type 1, `char C = 0`).*

| # | Statement | Inputs | Size |
|---|---|---|---|
| S8.2a | **split over a small disc at an unramified point**: `P ∈ C[x][Y]` monic in `Y`, `P(a, Y)` separable of degree `n`. There is `s₀ > 0` such that for **every** real valuation `w` of `C(x)` extending the norm of `C` with `w(x − a) < s₀` (any type), `P` has `n` distinct roots in the completion `\hat{C(x)}_w`; hence (B3) `w` has exactly `n` extensions to `F' = C(x)[Y]/(P)`, each of local degree `1` (`e = f = 1`, completions equal) | Hensel in the completion (`PthPower.exists_root`), `LocalGlobal` | 0.4k |
| S8.2b | **Kummer base change**: for `a ∈ C` and `E` divisible by all ramification indices over `x = a`, every factor of `F' ⊗ C(t)`, `t^E = x − a`, is unramified over `t = 0` (Abhyankar's lemma at the DVR `C[x]_{(x−a)}`, residue field `C` of characteristic `0`, so tame); hence it has a generator integral over `C[t]` with separable reduction at `t = 0`, and S8.2a applies in the `t`-disc | `Abhyankar`, S8.2a | 0.5k |
| S8.2c | **descent**: for `w` in the `x`-disc `|x − a| < s₀^E` the extensions of `w` to `F'` are restrictions of those of its extensions to the `t`-line; for a Gauss point the residue curves are subfields of `k(t̄)` containing `k(x̄)`, hence rational (Lüroth), with one point over `x̄ = 0` | S8.2b | 0.3k |

*S8.3 (type 5: a direction at a type-2 point; after a coordinate change `z = w_{0,1}`, direction
`x̄ = 0`).*

| # | Statement | Inputs | Size |
|---|---|---|---|
| S8.3a | **direction parameter**: for `w' ∣ w_{0,1}` and a place `Q` of `κ(w')` with `x̄(Q) = 0`, `e_Q = ord_Q x̄`, some `t ∈ F'` has `w'(t) = 1`, `t̄` a uniformizer at `Q`; `w'` restricts to the Gauss point `w^{(t)}_{0,1}` of `C(t)` | A1/`TypeTwo.valuation_aeval_eq_sup`, W2, R5 | 0.2k |
| S8.3b | **tube degree one**: choosing `t̄` with `Q` its only zero among the branches through the point `P'` of the `t`-node (Riemann–Roch R7, separation `TubePoints.exists_separating`), S6 for `F'/C(t)` gives tube degree `1` at `P'`: for `ρ` close to `1` exactly one extension of `w^{(t)}_{0,ρ}` is centred at `P'`, with `e = f = 1` and residue curve `k(t̄)` (two directions) | S5, S6 (`VertexMatch`, `InnerVertex`) | 0.5k |
| S8.3c | `x = ε t^{e_Q}` with `ε` a unit along `(ρ₀, 1)` (finitely many zeros/poles of `x / t^{e_Q}`, norm formula S2): the `t`-annulus maps onto the `x`-annulus `(ρ₀^{e_Q}, 1)` with degree `e_Q` | S1, S2 | 0.3k |

*S8.4 (type 3: `w_{a,r}`, `r ∉ |C^×|`).*

| # | Statement | Inputs | Size |
|---|---|---|---|
| S8.4a | **dominant monomials**: `w_{a,r}(Σ cᵢ (x − a)^i)` is attained at a unique `i`; residue field `k`, value group `|C^×| · r^ℤ`; extensions `w'` to `F'` have `f = 1` and `Γ_{w'} = |C^×| · ρ^ℤ` with `ρ^{e(w')} ∈ r · |C^×|` | W1, A3 | 0.2k |
| S8.4b | **stability at irrational radius** (W4 for type 3): `Σ_{w' ∣ w_{a,r}} e(w') = [F' : C(x)]`. Route as G1–G3: tame part `H((c(x − a))^{1/m})` is again of type 3; wild part a tower of Galois degree-`p` Kummer steps over type-3 fields, defectless because modulo `p`-th powers a `1`-unit has a dominant monomial `d yⁿ` with `p ∤ n` (orthogonal basis `{yⁿ}`, F4 simplified), so `e = p`; finiteness over the closure of `C(y)` as in G2 | G1–G3 pattern, `PthPower`, `LocalGlobal` B4 | 1.5k (the 0.6k of the S8 table was too low) |
| S8.4c | **no visible genus near `r`**: the finitely many type-2 points of positive genus (`TypeTwo.card_le_genus`) project to rational radii, so a small annulus `(r₁, r₂) ∋ r` avoids them | W6 | 0.2k |
| S8.4d | **unramified parameter**: `y ∈ F'` with `w'(y)` generating `Γ_{w'}` modulo `|C^×|`: by S8.4b for `F'/C(y)` the completion of `F'` at `w'` is that of `C(y)`; with S5 on a small `y`-annulus this gives tube degree `1` | S8.4b, S5 | 0.4k |

Order of work: S8.1a–d, S8.2a, S8.2b–c, S8.3a, S8.4a, S8.4c; then S8.3b–c and S8.4b, d.
`Statement.HarmonicX` (`XHarmonic.lean`, intrinsic x-lengths, arbitrary bases; §9.7) is added to
the targeted list and supersedes `Statement.HarmonicW` for Theorem B (B5).

**S7⁺ (genus equality; the "≤" direction).** S7 gives `p_a(𝒳_s) ≤ g(F)` (special-fibre sections
contain the reductions of the generic ones). S7⁺ gives the reverse: every section of the special
fibre lifts. The proof uses no S8 input and no completeness of `C`. It needs `C` algebraically
closed with `char C = 0` (`[CharZero C]`, for the trace form) and W4 (`e = 1`, so the norms take
values in `|C^×|`). Setting: the GaussFibre framework, i.e. `F / C(t)` finite for an arbitrary
transcendental `t ∈ F`, vertex set `Ext C F` (all extensions of the Gauss point of `C(t)`), and
charts `𝓡₀ = intRing t`, `𝓡_∞ = intRing t⁻¹` with reductions `Λ₀ = redRing t`, `Λ_∞ = redRing t⁻¹`.
Below, `x = t`.

| # | Statement | Proof / inputs |
|---|---|---|
| S7⁺.1 | **trace bound**: for an orthonormal basis `b ⊆ 𝓡₀` (G6.3, made integral), there is `Δ₀ ∈ O_C[x]` with Gauss norm `1` such that `Δ₀·φᵢ ∈ O_C[x]` for the coordinates `φ` of every `a ∈ 𝓡₀`. Hence `Δ̄₀ Λ₀ ⊆ ⊕ k[x̄] b̄ᵢ`, and `Λ₀` is a **finite free `k[x̄]`-module of rank `N`** | `Tr(a bⱼ) ∈ O_C[x]` (`exists_trace_eq`, `gauss1_trace_le`); Gram matrix `G`, `det G = γΔ₀`, `adj G`; then divide by `γ` (Gauss norm `≤ 1`). Over a PID: `Submodule.basisOfPid` |
| S7⁺.2 | **chart basis**: lifts `sᵢ ∈ 𝓡₀` of a `k[x̄]`-basis of `Λ₀` are an orthonormal `C(x)`-basis of `F` | if `‖Σφᵢsᵢ‖ < max|φᵢ|`, clear denominators to get a `k[x̄]`-relation among the `s̄ᵢ`; count `N` from `b` |
| S7⁺.3 | **no poles in the closed disc** (fibre argument): the coordinates of every `a ∈ 𝓡₀` in the basis `s` are `p/q` with `q` having no root in `|α| ≤ 1` and Gauss norm `≤ 1` | at a root `α` of `q` with `|α| ≤ 1`, `Σ pᵢ(α) sᵢ ∈ (x − α)·A₀`; normalized, `v = Σcᵢsᵢ/(x − α) ∈ 𝓡₀` (norm `1`), so `(x̄ − ᾱ) v̄ = Σ c̄ᵢ s̄ᵢ` contradicts the basis property; cancel `(x − α)`, induct on the roots. The same holds for `t⁻¹` (generic coordinate `ζ ∈ {X, X⁻¹}`) |
| S7⁺.4 | **Laurent split on the circle**: `φ = p/(q_out q_in)` (roots `|α| > 1`, resp. `< 1`) with `|φ| ≤ 1` is `φ₊ + φ₋`, `φ₊` regular on `|x| ≤ 1`, `φ₋` regular on `|x| ≥ 1` with `φ₋(∞) = 0`, both of Gauss norm `≤ 1` | Mathlib partial fractions (`div_eq_quo_add_rem_div_add_rem_div`); norm: `q̄_in = x̄^d`, `q̄_out = 1`, so `p̄ = P̄₊ x̄^d + r̄₂` with `deg r̄₂ < d` (degree separation) |
| S7⁺.5 | **lifting of sections** (integral Serre vanishing): there is `m₀` such that for `m ≥ m₀`, `a ∈ 𝓡₀`, `b ∈ 𝓡_∞` with `ā = x̄ᵐ b̄`, some `f ∈ L(m(x)_∞)` with `‖f‖ ≤ 1` has `f̄ = ā` | `d = a − xᵐb = Σχᵢsᵢ` with `χᵢ` regular on the circle (S7⁺.3 for `a`, for `b` in the basis `t`, and for `tⱼ`, `x^{-k}sᵢ`), `|χ| = ‖d‖ < 1`; split `γ⁻¹χ = χ₊ + χ₋` (S7⁺.4), `f = a − γΣχ₊sᵢ = xᵐb + γΣχ₋sᵢ`; `f ∈ A₀` and `x^{-m}f ∈ A_∞` by coprime denominators (roots `|α| > 1` vs `|α| < 1`), and `L(m(x)_∞) = A₀ ∩ xᵐA_∞` |
| S7⁺.6 | **genus formula with total δ**: for `m ≫ 0`, `g(F) = 1 + Σ_w (g(κ(w)) − 1) + codim_{Π L(m(x̄)_∞)} H_m` with `H_m = Λ₀ ∩ x̄ᵐΛ_∞` | S7⁺.5, `dim ρ(L_m°) = ℓ(L_m)` (G6.4 and independence of lifts), R7 on `F` and on the `κ(w)`, R5 |
| S7⁺.7 | **localization**: `codim H_m ≤ Σ_y δ_y^{(M)}` for `M ≫ 0` (points `y` = maximal ideals of `Λ₀`, and of `Λ_∞` over `x̄ = ∞`; `O_y = {a : ∃ s ∈ Λ ∖ y, s a ∈ Λ}`), i.e. `W_m ∩ ⋂_y (O_y + K_{M,y}) ⊆ H_m`. With S7.6 this gives the equality `g = 1 + Σ(g_w − 1) + Σ_y δ_y`, and the `δ'` form consumed by `card_le_of_indep` | conductor element `σ ∈ Λ₀` (finiteness of `Π_w Õ_w`, S7.7 `CurveIntegralClosure`); `K_M ⊆ O_y` at the finitely many `y ∋ σ` (CRT in `Λ₀`); `a ∈ O_y ∀ y ⇒ a ∈ Λ₀` |
| S7⁺.8 | **Gauss trees** (bridge; re-scoped as M10): for a finite convex Gauss tree `V` of `C(x)`, a `t ∈ C(x)` with `t⁻¹(w_{0,1}) = V`, and the identification of the normalization of `P¹_t` in `F` with `𝒳'_V` (M10-type uniqueness: a normal model is determined by its vertex set) | open; needed by R5 for `V` and `V ∪ {w_D}` |

**Status (S7⁺.1–S7⁺.7 proved, no S8 input, no completeness of `C`).**
`ChartBasis` (`IsCoord`, `exists_trace_bound`, `exists_chartBasis`, `exists_disc_coords`),
`LaurentSplit` (`exists_laurent_split`), `SectionLift` (`exists_lift`), `SectionGenus`
(`secSpace`, `secSpace_le_piRR`, `exists_finrank_secSpace_eq`, `genus_add_card_sub_one_eq`),
`ChartLocal` (abstract affine charts `IsChart`: `center_isMaximal`, `exists_center_eq`, `locSpace`,
local–global principle `mem_of_forall_mem_sup`, `delta`, counting lemmas
`finrank_le_finrank_add_sum_quot` / `finrank_add_sum_le_of_surj`, twisted jets
`exists_jet_twist`), `SectionLocal` (`exists_red_eq`, `exists_conductor`, `isChart_x`,
`isChart_x_inv`, **`exists_genus_eq_sum_delta`**: for `M ≫ 0`,
`g(F) + #{w} - 1 = Σ_w g(κ(w)) + Σ_y δ_y^{(M)}`, `y` over the closed points of the charts at `0` and
`∞` containing the conductor; every `y` with `δ_y ≠ 0` is among them). ≈ 3.9k lines.
S7⁺.8 is re-scoped as M10 (domination of models with nested vertex sets), not started.

### 9.10 S8.5: local uniformization at type-4 points (Arzdorf–Wewers)

**Sources** (in `.sources/`, gitignored): Arzdorf–Wewers, *Another proof of the semistable
reduction theorem*, arXiv 1211.4624 (`aw/ssredneu.tex`; cited **[AW]**); K. Arzdorf,
*Semistable reduction of prime-cyclic Galois covers*, Diss. Hannover 2012 (`arzdorf/thesis.pdf`,
`thesis.txt`; cited **[KA]**), which contains the proofs of the `p`-cyclic cases that [AW] only
sketches (Matignon's `p`-Taylor expansion in the "formal" form [KA §2.2.2]); Temkin, *Stable
modification of relative curves*, arXiv 0707.3953 §6 (`src-0707.3953/t.tex`; fallback, see the
end of this section); Bosch–Lütkebohmert, *Stable reduction and uniformization of abelian
varieties I*, Math. Ann. 270 (1985), Lemma 2.4 (only through [AW, Lemma 2.4/`BLlem`]).

**What [AW] prove at a type-4 point.** [AW, Thm 2.6 (`diskthm`)]: for a Galois cover
`φ : Y → X` of an open disc with `Y` not a disc, the set `𝒟` of *exhausting* affinoid discs
`D ⊆ X` (`Y ∖ φ⁻¹(D)` a disjoint union of open annuli) has a minimum. For solvable `G` this is
[AW §3] (induction on `|G|`, base cases `ℤ/p` over discs [KA Thm 2.1] and annuli [KA Thm 4.2]).
For general `G` [AW §4] takes the limit point `x = lim_{D ∈ 𝒟} x_D` (`𝒟` is totally ordered,
[AW Lemma 2.7(iii)]) and rules out its four types. **Type 4 is case (4)**: `⋂ 𝒟 = ∅`; for small
`D ∈ 𝒟` the preimage `φ⁻¹(D)` splits into one piece per point of `φ⁻¹(x)` (Berkovich: the local
ring at `x` is henselian), but `φ⁻¹(D)` is connected for exhausting `D` [AW Lemma 4.1(ii)], so
`φ⁻¹(x)` is one point `y`, `G = G_y`, and `G_y` is solvable (at a type-4 point it is the inertia
group of an immediate extension, a `p`-group); then the solvable case gives a minimum of `𝒟`,
contradicting `⋂ 𝒟 = ∅`. So the type-4 case costs: (i) the **Galois reduction**, (ii) the
**splitting** near a type-4 point, (iii) **`G_y` is a `p`-group**, and (iv) the **solvable
(`p`-group) case** of the disc theorem, which in turn needs the `p`-cyclic Kummer analysis over
discs *and annuli*. Everything else of [AW §4] is about types 1–3.

**Target statement (S8.5).** Notation: `ξ` a type-4 valuation of `C(x)` over `v_C` (S8.0,
`GaussLimit.forall_ne_gaussRat`): Gauss points `w_n = w_{a_n, r_n}` with `r_n` strictly
decreasing to `inf_a ξ(x − a)` (not attained), `ξ(f) = w_n(f)` for `n ≥ n_f`
(`GaussLimit.exists_forall_eq_gaussRat`); `U_n = {|x − a_{n+1}| < r_n}` the residue class of `w_n`
containing `ξ` (an open disc), `x_n` its residue point on the residue line of `w_n`, `R_n` the
local ring of the model `{w_n}` at `x_n` (`= O_C[t_n]_{(𝔪, t_n)}`, `t_n = (x − a_{n+1})/c_n`,
`|c_n| = r_n`), `D'_n` its integral closure in `F'` (semi-local; its maximal ideals over
`(𝔪, t_n)` are the points `y` over `x_n` of the normalization of any convex `V ∋ w_n` without
vertices in `U_n`). **S8.5:** *for `F'/C(x)` finite separable there is `N` such that every point
`y` of `D'_N` over `x_N` is a smooth point of the special fibre (one branch, `δ_y = 0`)*; in
particular the hidden genus of `U_N` vanishes (S7 localization), which is what S8.1/S8.6 consume.

**Decision (coordinator, 2026-10): [AW]'s global structure replaces S8.1–S8.4/S8.6.** The
targeted chain for W7 is now: **S7** (δ-count, `wp-tempered-s7`) + **S8 = [AW]** + **S9** (node
lemma) ⇒ W7. S8 in [AW] form:

| # | Statement | Inputs |
|---|---|---|
| S8.A | **improvement induction** [AW §2.4–2.5, Prop 2.8]: start with `V₀ = {w_{0,1}}` (`ℙ¹_{O}`); while the normalization of `𝒳_V` has a non-semistable point over a *critical* point `x` (a smooth point of `𝒳_{V,s}`: admissibility is preserved), add the Gauss point of the minimal exhausting disc of S8.B in the residue class of `x`; the measure `(δ_x, −m_x)` (`m ≤ δ + 1`) decreases lexicographically (R5), so the process stops with all points over `𝒳_{V,s}` semistable | R5, S8.B, S7 |
| S8.B | **disc theorem** [AW Thm 2.6]: for a Galois cover of an open residue disc `U` whose component is not a disc, the exhausting discs `D ⊆ U` have a minimum. Solvable / `p`-group case: L6. General case: the exhausting discs are totally ordered (R3/R4, [AW Lemma 2.7(iii)]); their limit (`DiscLimit`, branch `wp-tempered-s81`, = former S8.1) is of type 1, 2, 3 or 4 [AW Prop 4.2]; type 2 ⇒ L6 for the stabilizer; types 1, 3 ⇒ the stabilizer of the point over the limit is solvable and the limit is ruled out as in [AW §4.4] (= former S8.2 type 1 splitting, S8.4 type 3; at type 3 the decomposition group equals the inertia group (A4) and is solvable: wild part a `p`-group, tame quotient abelian); **type 4 ⇒ L7** | L2, L6, L7, `DiscLimit`, S8.2a, S8.4a/b |
| S8.C | **Galois reduction for the assembly** [AW Prop 2.1 (`relprop1`)]: a semistable `V` for the Galois closure is semistable for every intermediate field (Liu 10.3.48; smooth points: A6, nodes: the analogue of A6 with two branches) | A1, A2, A6, S9 |

Former rows: S8.1 → limits in S8.B (proved part `DiscLimit` kept); S8.2 → case (1) of S8.B;
S8.3 → R4 (BL Lemma 2.4); S8.4 → case (3) of S8.B; S8.6 → S8.A. The hidden-genus function
`h(V)` and König compactness are no longer needed. **Interface requirement on S7:** R5's
comparison formula [AW (2.3)] `δ_y = m_y − |S| + Σ_{V ∈ S} g_V + Σ_{y'} δ_{y'}` needs the genus
formula `g = 1 + Σ (g_V − 1) + Σ_y δ_y` *with equality* for the two models involved (or a local
version of it); S7 currently provides `≤` only (`DeltaGenus`: `g ≥ 1 + Σ(g_V − 1) + Σ δ_y`), and the reverse
inequality is the H⁰ base-change statement (reductions of `L(D)°` fill all special-fibre sections
with the local conditions; analogue of G6.8's trace/Laurent machinery). **New row S7⁺ (≈ 2.5k,
unassigned): `g = 1 + Σ(g_V − 1) + Σ δ_y` for normalizations of Gauss-tree models.** No local
substitute is known: already `δ_y ≥ Σ g_V + Σ δ_{y'} + |S| − m_y` is a lifting statement (gap
conditions on the exceptional fibre `W`). The S8.5 target below is used in the form "type 4
limits of exhausting discs do not occur" (T2′).

**L1. Galois reduction and quotients** (`SemistableReduction/GaloisReduction.lean`: A1–A5
**proved**, ≈ 0.45k lines; A6 waits for S7's `δ`).
`F''/F` finite Galois with group `G` (`F = C(x)` or an intermediate field), `H ≤ G`,
`E = F''^H`.

| # | Statement | Inputs | Size |
|---|---|---|---|
| A1 | **transitivity** (**proved**, `exists_smul_eq`): two valuation subrings `W''₁, W''₂` of `F''` with the same restriction to `F` are conjugate, `W''₂ = σ(W''₁)` for some `σ ∈ G` | integral closure `D` of `W = W''ᵢ ∩ F` in `F''` with the `G`-action, `Algebra.IsInvariant W D G` (`IsGalois.mem_bot_iff_fixed`), Mathlib `Algebra.IsInvariant.exists_smul_of_under_eq` on the centres, `localAt_normChart_eq` (Prüfer: `W''ᵢ` = localization of `D` at its centre) | 0.2k |
| A2 | **quotient charts** (**proved**: `algebraMap_mem_normChart_iff`, `algEquiv_mem_normChart_iff`, `mem_normChart_iff_forall_algEquiv`, fibres `comap_fixedField_eq_iff`; the surjectivity of restriction is Chevalley, as in `vertexSet_surjOn`): for a tower `F ⊆ E ⊆ F''`, `normChart E A` is the preimage of `normChart F'' A` (integrality is tested in `F''`); `normChart F'' A` is `G`-stable and its `H`-invariants are `normChart E A`; the vertex set of the normalization in `E` is the image of that in `F''` under restriction (`lines_normalization_vertexSet` + Chevalley extension), with fibres the `H`-orbits (A1 for `F''/E`) | `ZariskiNormalization`, A1 | 0.3k |
| A3 | **decomposition group** (**proved**: `valuation_apply_eq`, `decompositionGroup`, `decompositionField`, `valuation_decompositionField_apply`): `D_{W''} = {σ : σ(W'') = W''}`; for `σ ∈ D_{W''}`, `W''.valuation (σ x) = W''.valuation x` (an order automorphism of finite order of a linearly ordered group is trivial); hence the hypothesis `hσ` of `Inertia` holds for `F''/F''^{D_{W''}}` | `Inertia` (D1) | 0.2k |
| A4 | **inertia = decomposition at a residually algebraically closed point** (**proved**: `inertia_eq_top`, `exists_pow_eq_of_divisible`, `isPGroup_of_isAlgClosed`, `isPGroup_decompositionGroup`): if `κ(W ∩ F)` is algebraically closed (types 3, 4), `residueHom` has trivial target, so `T = D_{W''}`; with D2 (`isPGroup_inertia`: value group of `W ∩ F''^{D}` divisible — W4 `ramificationIdx_eq_one_of_divisible'` transports divisibility of `v(C^×) = ξ(C(x)^×)` up the finite extension — and `ζ_ℓ ∈ C`) the decomposition group of a type-4 point is a `p`-group | D2, A3 | 0.3k |
| A5 | **Kummer tower** (**proved** for one step: `exists_kummer_generator`): a D4 chain (`PGroupChain.exists_chain`) from `1` to `D_{W''}` gives `F''^{D} = L₀ ⊆ L₁ ⊆ ⋯ ⊆ L_m = F''` with `L_{i+1}/L_i` Galois cyclic of degree `p`, hence (`ζ_p ∈ C`) `L_{i+1} = L_i(y)`, `y^p = f_i` | D4, Mathlib `FieldTheory/KummerExtension` (`isCyclic_tfae`) | 0.2k |
| A6 | **smooth points descend to quotients** (needed because S8.5 is proved for the Galois closure `F''` and used for `F' = F''^H`): if every point of `D''` over `y ∈ D_E` is smooth, so is `y`. Proof: `P''` over `y` with stabilizer `H_{P''}`, unique branch `Q''` on the residue curve `κ''` of `w''`; `|H_{w''}| = [κ'' : κ']` (W4: `e = 1`, no defect, A1) and `H_{w''}` permutes the branches over the branch `Q'` of `y` transitively with stabilizer `H_{P''}`, so `e(Q''|Q') = |H_{P''}|`; for `s ∈ D''` a parameter at `P''` and a unit at the other points over `y` (CRT), `t = N_{F''/E}(s) ∈ D_E` has `ord_{Q''} t̄ = |H_{P''}|`, hence `ord_{Q'} t̄ = 1`; one branch + an element reducing to a uniformizer of it ⇒ `δ_y = 0` ([KA Lemma 1.28] in algebraic form: conductor argument). *Wild caveat*: `D_E ⊗ k ≠ (D'' ⊗ k)^H` in general (`s ↦ ζ_p s`), so the naive invariant-of-special-fibre argument is wrong; the norm argument avoids it | A1, W4, R5 (`degree_poleDivisor`: `Σ e = [κ'' : κ']`), S7 (`δ`), finiteness of the residue normalization | 0.6k; **S7(c) input proved**: `SmoothPoint` (abstract one-branch closedness/jets/uniformizer ⇒ `ρ(R)_P = O_Q`), `SmoothVertex` (vertex chart `DRint 0 1`, maximum principle, reduction, span/fractions/τ), `AffineTwist.exists_eq_of_uniformizer` (on `DRint a c F'`: a reduction to a uniformizer at the only zero `Q` of `t̄` with point `P'` ⇒ every `a ∈ O_Q` is `ρ y/ρ s`, `s ∉ P'`) — **owner: S8.A agent** (`S8Descent.lean`, with the node analogue, as `S8CDescent` O6.6) |

**L2. Splitting at a type-4 point** (replaces Berkovich's "the local ring at `x` is henselian"). **Done**
(`DiscCount`, `Splitting`, ≈ 0.95k lines).

| # | Statement | Inputs | Size |
|---|---|---|---|
| B1 | **disc count is constant on the disc** (**proved**, `DiscCount.sum_natDegree_eq_natTrailingDegree`, `mem_discIdeal_iff`, for the polynomial chart `O_C[t]`, `t = (x − a)/c`): for every rank-one `ν` of `C(x)` centred at `x_n` (types 1–4 inside `U_n`) the centre of `ν` on `R_n ∩ O_C[t_n]` is `(𝔪, t_n)`; hence for `s ∈ D'_n` the count `Σ_{ν' ∣ ν, ν'(s) < 1} [\hat F'_{ν'} : \hat C(x)_ν]` equals `natTrailingDegree (χ_s mod (𝔪, t_n))`, independent of `ν` | S5 machinery verbatim: `LocalGlobal` (any non-archimedean normed `F`, here `F = (C(x), ν)`), `TubeCount.sum_natDegree_eq_natTrailingDegree`, `GaussTube.exists_lift_normPoly` (chart integrally closed) | 0.3k |
| B2 | **disc degree** (**proved**, `DiscCount.discDegree_eq`; centres `center_isMaximal`) `d_y := Σ_{ν' ∣ ν centred at y} [\hat F'_{ν'} : \hat C(x)_ν]` is independent of `ν` (B1 with a separating `s`: in the centre `y`, a unit at the other points over `x_n`; centres are maximal, S4 `center_isMaximal` for the disc chart); `Σ_y d_y = [F' : C(x)]` | B1, R1 (CRT), S4 | 0.3k |
| B3 | **separation for large `n`** (**proved**, `Splitting.exists_center_ne`; on the polynomial chart: the separating element is made integral over `C[x]` by a polynomial multiple normalized to `ξ`-value 1, `exists_nnnorm_eq`): distinct extensions `ξ'₁ ≠ ξ'₂` of `ξ` have distinct centres on `D'_n` for `n ≫ 0` (an `e ∈ F'` with `ξ'₁(e) < 1`, `ξ'₂(e − 1) < 1`, `ξ'(e) ≤ 1` for all `ξ' ∣ ξ` (R1, B3 of §9.4); the coefficients of `χ_e` lie in `R_n` once `U_n` avoids their poles (finitely many classical points, `⋂ U_n = ∅`) and `w_n = ξ` on them (S8.0)) | S8.0, R1 | 0.3k |
| B4 | **splitting** (**proved**: `DiscCount.discDegree_pos` (B4a, every point over `x_n` has positive disc degree at every disc valuation), `Splitting.exists_center_eq`, `exists_center_injective`, `finite_extensions`): for `n ≫ 0`, `ξ' ↦ centre of ξ'` is a bijection from the extensions of `ξ` onto the points `y` over `x_n`, and `d_y = [\hat F'_{ξ'} : \hat C(x)_ξ]`; for `F'` Galois, the stabilizer of `y` is the decomposition group of `ξ'`, a `p`-group (A4) | B2, B3, every `y` over `x_n` is the centre of a valuation over `ξ` (B2: `d_y ≥ 1` computed at `w_{n+1}`, every point of the special fibre lies on a component — G8.1) | 0.3k |

**L3. Discs, annuli and improvements in valuative form** (the rigid notions of [AW §2–3]).
Over `O_C` (not noetherian) completions of local rings are avoided wherever possible; where
[AW]/[KA] use complete noetherian local rings (L3–L5), the finitely many data are descended to
a DVR `O_E`, `E/K` finite (W9 D1–D3e), after which `E` may be enlarged finitely ([AW] does the
same). *Permanence* ([AW Prop 2.3], Epp) is automatic over `C` (`e = 1` at all type-2 points,
value group divisible) and is achieved over `E` by W9 D3 (vertex sets and residue fields
stabilize).

| # | Statement | Inputs | Size |
|---|---|---|---|
| R0 | **local rings of residue classes**: for a smooth point `y` (descended to `O_E`), `\hat{(D'_E)}_y ≅ O_E[[s]]` for `s ∈ D'_E` reducing to a uniformizer of the branch ([KA Lemma 1.28 + 1.29]: a local map of complete noetherian local rings inducing isomorphisms on residue fields and cotangent spaces is an isomorphism); for an ordinary double point `≅ O_E[[u, v]]/(uv − c)` ([KA Lemma 1.30], [Liu 10.3.20]) — the node case is S9 | Mathlib `AdicCompletion`, `PowerSeries`, S9 | 0.6k |
| R1 | **recognition of discs**: one branch + `t` with `v_η(t) = (0, 1)` (rank-two boundary valuation `v_η` = Gauss valuation composed with `ord` at the branch) ⇒ disc with parameter `t` [KA Lemma 1.28]; algebraic form = A6's conductor argument | A6 | **proved** in algebraic form (`BranchRecognition.maximalIdeal_eq_span_of_branch`: `D` local noetherian normal over a DVR, one reduced branch `𝔔` with a finite normalization `V` (kernel `𝔔`, residue field that of `D`) in which `t̄` generates the maximal ideal ⇒ `𝔪_D = (ϖ, t)`; via `mem_span_of_forall_mem` (`(ϖ) = ⋂ 𝔔`, Krull) and Nakayama `surjective_of_finite`); consumed by A6 after descent |
| R2 | **recognition of annuli**: two branches, `N_{B/A}(w) = t^m u`, `gcd(m, n) = 1` ⇒ annulus of thickness `ε/n` [KA Lemmas 1.30, 1.31] | S9 node lemma, R0 | 0.4k; [KA 1.30] **proved** in algebraic form (`BranchRecognition.isOrdinaryDoublePoint_of_branches`: two reduced branches with finite normalizations in which `ū'`, `v̄'` are uniformizers, `u' v' ∈ (ϖ)` ⇒ `IsOrdinaryDoublePoint ϖ u' v' 𝔔₁ 𝔔₂`, the input of `NodeLemma.isAnnulusAt_of_isOrdinaryDoublePoint`); the norm form [KA 1.31] remains (it needs the branch orders of the base parameter, `ord_{Q₁} t̄ = n`, i.e. S6 locally, or R0 on the formal side) |
| R3 | **exhausting discs / separating boundary domains** as statements about Gauss trees: `D = D(a, ρ) ⊆ U_n` is exhausting iff, in the normalization of `{w_n, w_{a,ρ}}`, all points over the node are ordinary double points (S9 / `IsAnnulusAt`); boundary domains likewise for annuli [AW §3.1, KA Def. 1.26] | M7a/M7b, S9 | 0.3k; **proved over `C` (definitions + recognition)**: `AffineTwist.IsExhausting a hc0 hc' hc0' F'` (every maximal ideal of `Rint c' (Aff a c F')` over `tubeIdeal c'` is `GaussTube.IsNodeODP`: one outer, one inner branch (`outerBranches`, `innerBranches`), local ring reaches the fibre product exactly); recognition `isNodeODP_of_params` from parameters of the two branches ([KA 1.30] over `C`, `NodeRecognition.exists_jet₂` + `NodeDouble.exists_fp`); the twist `AffineTwist` (`x ↦ (x − a)/c`, `drintEquiv`, `extAff`) puts the disc chart `DRint a c` and the node chart in `t` on the standard charts. Upward closure (R4(i)) not done: it needs the local structure of the tube of an ODP (S9 over `C`: the extensions of the Gauss points inside the tube are Gauss points in the node coordinate) |
| R4 | **BL Lemma 2.4** (as used in [AW Lemma 2.4/`BLlem`, Lemma 2.7]): (i) a disc containing an exhausting disc is exhausting; (ii) there is `ε₀ < 1` such that all discs of radius `≥ ε₀` are exhausting; (iii) over a thickness-0 closed annulus `{|t| = ε}` with `D(0, ε)` exhausting the preimage is a disjoint union of thickness-0 annuli, so residue classes of it pull back to disjoint unions of discs. Valuative proof: (ii) is S8.3 (a type-5 direction at `w_n`: the annulus between `w_n` and a nearby Gauss point carries no hidden genus / has annulus preimage), (i) and (iii) follow from S5/S6 (tube degrees, one branch per side) | S8.3, S5, S6 | 0.4k; **(i) proved over `C` modulo the open obligation O1** (`GaussTube.isNodeODP_of_le`, `NodeUpward`/`NodeUpwardMain`): for `|c'| < |c''| < 1`, a point `P''` of `Rint c'' F'` over the node lying over a point `P'` of `Rint c' F'` with one outer branch and exact node data `NodeData` is `IsNodeODP` (outer branches of `P''` ⊆ those of `P'`; every point is a centre, `exists_center_eq`; S6 at both vertices; at an inner branch `(c''/x)‾ = λ v̄₀^d`, so the vertex count `d` forces one inner branch with `v̄₀` a uniformizer; parameters `σ_u u` and `σ σ_v (κ/γ) v`, `κ^d = c''`). **(ii) proved over `C`, unconditionally** (`NearBoundary`: `GaussTube.belowGerm`, `exists_near_isNodeODP`, `exists_near_nodeData`): near the outer boundary the exact node data are constructed directly (germ bridge `isGermLE_of_red`, integrality near the boundary `exists_valuation_le_one_near` via residue norms + Lagrange interpolation, pole clearing `exists_tau_near`, residue lifting `exists_lift_red`, reusable `nonempty_nodeData_of_coord`), so (ii) needs neither O1 nor `DefinedOverDVR`; (iii) open |
| O1 | **proved (2026-10-08)**: under `DefinedOverDVR C F'` (`DefinedOverDVR.lean`), every `IsNodeODP` point `P'` of `Rint c F'` with outer branch `b₁` admits `GaussTube.NodeData hc P' b₁` (`DVRDescent.exists_nodeData`: descent to a discretely valued `E` (S7.9), the fibre product of the branches over `O_E` is an ordinary double point (`isOrdinaryDoublePoint_of_fibreProduct`, `BranchData`, `NodeDescentAlgebra`), exact coordinates `u v = ϖⁿ`, `x = ε u^d` (`DVRDescent.nonempty_nodeData`)). Consumers: `ExhaustGluing.nodeDataOfODP : DefinedOverDVR C F' → NodeDataOfODP C F'` (`NodeDataODP.lean`), `ExhaustGluing.tubeOfExhausting_of_definedOverDVR`; also `W10Route.nodeDescentStatement` (`DVRDescentRoute`) | O1 helper (branch `wp-tempered-o1`) | done |
| R5 | **improvements** [AW Def 2.5, Lemma 2.6, Lemma 2.9]: genus formula `g = 1 + Σ(g_V − 1) + Σ δ_y` (S7), the comparison (`improveeq1`) `δ_y = m_y − |S| + Σ_{V ∈ S} g_V + Σ_{y' ∈ U} δ_{y'}` for the modification at an exhausting disc; *not an improvement* ⇒ unique singular point `y'`, rational unibranch components; *minimal exhausting* ⇔ improvement; termination measure `(δ, −m)` with `m ≤ δ + 1` | S7, G6.7 (`δ` as gluing conditions) | 0.6k |

**L4. `p`-cyclic Kummer covers of a disc** ([KA §2], mixed characteristic, `ζ_p ∈ C`).
**Decision (2026-10): no completions of local rings (no R0); power series over the field `C`
(complete, algebraically closed — the S7/S8 setting), Gauss norms `PowerSeries.gaussNorm`.**
The base of a Kummer step is a degree-one disc point `P'` of an intermediate field `L/C(x)`
(B5); its functions are identified with power series by the **bridge** (`DiscGerm`, **proved**):
for `y ∈ R'` there is `G = Σ aᵢ tⁱ`, `|aᵢ| ≤ 1`, with `Σ_{i<N} aᵢ tⁱ → y` at the extension centred
at `P'` of every disc valuation (any type), and `w'(y) = sup_i |aᵢ| |l|^i` at the Gauss point
`w_{a,|lc|}` (`exists_germ`, `exists_germ_gaussNorm`; construction by traces
`Tr(Nⁿ(e) y) ∈ O_C[t]` of the idempotent iteration `N(u) = 3u² − 2u³` of a separating `e`, whose
coefficients converge — no Hensel, no completion of local rings). In the rows below `A = O_C⟦t⟧`
(power series with integral coefficients, Gauss norms at radii `< 1`), `f ∈ A^×` the germ of the
Kummer generator; statements about the cover are transported back to valuations by the bridge.

| # | Statement | Inputs | Size |
|---|---|---|---|
| K1 | **best approximation** [KA Prop 2.2, Cor 2.4/2.5, 2.16, 2.23] (**power-series part proved**, `CriticalRadius.exists_precise`, over any algebraically closed ultrametric `C`, no completeness): at a radius `‖l‖ < 1` (where suprema are attained, `exists_dom`) either `f` is approximable by `p`-th powers up to every bound `> A = ‖γ‖^p` (degenerate: split or Artin–Schreier at the Gauss point), or there is a *precise* `h`: `g = f - h^p`, `g₀ = 0`, `Dom (term g l) M m` (maximum `M > A` first attained at `m`, `p ∤ m`), `p`-indices strictly below the segment `P'₀P_m`; `(M, m)` is independent of the precise `h` (K2 both ways). `pBound_eq`: `pBound = A^(1 - 1/p^(n+1))`. *Over `C` the boundary data of the open disc need not be attained, so the analysis is done at a radius `< 1`*; the cover-side statements (`B = A[w]`, one boundary point, disc iff `m = 1`) are transported in K6 | (revised: no normality of `A[w]`) for `h ∈ A` the bridge puts `f - h^p` into the completions at the Gauss points `w_{a,|lc|}`; the extension of the degree-one point there is `K(φ(f)^{1/p})` and its residue extension is read off by F4 (`KummerNormalForm`) at each radius | 0.7k |
| K2 | **recognizing best approximations** (**proved**, `KummerDisc.not_better`, over `C` without attained suprema) [KA Lemma 2.7, Rem 2.8]: `p ∤ m̃` ⇒ `v_η(f − h̃^p) = (μ, m)`; stable under algebraic base change | binomial expansion | 0.1k |
| K3 | **formal `p`-Taylor expansion** (**proved**, `PTaylor.exists_pTaylor`, over the coefficient field `C`; Matignon [Mat03], [KA Def 2.9, Lemma 2.10, Prop 2.12]): for every level `n` there are `h ∈ A^×` with `f − h^p = Σ a'ᵢ tⁱ`, `a'₀ = 0`, `v(a'_{pj}) ≥ ν_n = 1 + 1/p + ⋯ + 1/pⁿ`. *Only this part of Matignon's theory is used* (no equidistant geometry, no global `p`-Taylor polynomials). Over `O_C` it is elementary (`C` perfect: `b_j = a_{pj}^{1/p}`, induction on `n` with the binomial estimate `v(binom(p, j)) ≥ 1`); over `O_E` it needs the explicit finite extensions of [KA Lemma 2.10] (`p`-power roots of a uniformizer) | `PowerSeries` over `O_C`/`O_E` | 0.4k |
| K4 | **level suffices** [KA Cor 2.16, 2.23, Prop 2.28, Def 2.30] (**proved**, `CriticalRadius.exists_crit` for sequences, `exists_critRadius` for series): for precise data the modified Newton polygon (virtual start `(0, A)`) has critical radius `θ₀ ∈ |C^×|` (`‖l₀‖`): on `(‖l₀‖, 1)` the index `m` strictly dominates with value `> A`; at `‖l₀‖` all terms are `≤`, `p`-indices `<`, and either value `= A` (Artin–Schreier, `P_l = P'₀`) or value `> A` with smallest dominant index `k`, `0 < k < m`, `p ∤ k` | finite maxima (no Newton polygons of power series needed) | 0.6k |
| K5 | **good centre** [KA Prop 2.31] (**proved**, `GoodCentre.exists_good_centre`, ≈ 1.2k lines, over algebraically closed `C`, no completeness): for a polynomial `f` (the germ enters through DiscGerm's polynomial approximants, which give the same local Kummer extensions inside `|t| ≤ ‖l‖`) with data `(M, m)`, `m ≥ 2`, `p ∤ m`, `A < M ≤ 1`, there are `‖τ‖ < 1` and `h` with `f(τ + s) − h^p` precise with the same data and **linear coefficient `0`**. Proof replaces KA's integral extensions of `O⟦T⟧` + Weierstrass by: the generic truncated `p`-Taylor algorithm with symbolic roots over `C[T]` (`genH`, `genE`), the iterated `μ_p`-norm of the linear coefficient (`normAll`, a polynomial in the centre), its estimate `‖a(τ) − f'(τ)^(p^N)‖ < M^(p^N)` on the closed disc (all root choices, `conc_inv`), maximum modulus and Gauss's lemma ⇒ `a` has a root `‖τ‖ < 1`; at the root some root choice kills the linear coefficient | finite maxima; no Newton polygons of power series | 0.6k |
| K6 | **minimal exhausting disc** [KA Prop 2.33 = AW Prop 3.4] (**exhaustion, purely inseparable case, proved** relative to a degree-one sheet point `P'` of `L` at radius `‖l‖ < 1` (option (a)): `KummerNodeData.isNodeODP_kummer` — every point of the node chart `Rint c'' (Aff a (l c) F')` over the node and over `P'` is `IsNodeODP`, for `F' ⊇ L(θ)`, `θ^p = f`, `θ` integral over `O_C[t]`, Kummer data `(f̃, h̃, λ, m)` at `‖l‖` (strict dominance of `m`) and `(f̃, h̃, λ', m)` at `‖l c''²‖`; route: unique outer/inner branches (`KummerAnnulus.outerBranches_eq_singleton`, `innerBranches_eq_singleton`: `κ(v)^p ⊆ k(x̄)`), `ord_Q x̄ = p`, `ord_Q w̄ = m` (`outer_orders`), coordinate `u = w^α/x^β` with a separating `S` (`exists_S`) and the node maximum principle, `nonempty_nodeData_of_coord` + `isNodeODP_of_le`; **open**: the Artin–Schreier case and minimality): `D = {v(t) ≥ ρ₀}` is exhausting (on `X ∖ D`: `f − h^p = c₁^p t^m u₁`, R2) and minimal: on `D` the reduction is `w̄^p + c̄ w̄ = ḡ` (Artin–Schreier, genus `(p−1)(m−1)/2 > 0`) if `P_l = P'₀`, else `w̄^p = ḡ` with `t̄^l ∣ ḡ`, `1 < l < m`, `p ∤ lm`, singular at ≥ 2 zeros of `dḡ`; R5 ⇒ improvement | K1–K5, R2, R5, W4 F4 (`KummerNormalForm`: the residue extension at the Gauss point of `D`) | 0.6k |

**L5. `p`-cyclic Kummer covers of an annulus** ([KA §4], [AW §3.3] only sketches it: "the
annulus case uses the same methods, but is slightly more complicated"). `A = O[[t, s]]/(ts − c)`,
`f = c' t^m u` (Laurent series), separating boundary domains: [KA Thm 4.2]. Same steps as K1–K6
with formal Laurent series (`p`-Taylor for Laurent series [KA §4.5.1, uses the stronger estimate
of Lemma 2.10], two boundary valuations, [KA Lemma 1.33] for maximality). Estimate **1.5–2k**.
Needed only inside the induction step of L6 (the quotient `Y/H` may be an annulus over a disc);
see the fallback paragraph for avoiding it at type 4.

**L6. The `p`-group (solvable) case** [AW Prop 3.1 (`solvprop`) §3.2, §3.5].

| # | Statement | Inputs | Size |
|---|---|---|---|
| P1 | reduction to `≤ 1` branch point (disc) / `0` (annulus) by passing to the maximal branch-point-free boundary domain and induction on the number of branch points [AW §3.2] | R3, R4 | 0.3k |
| P2 | `ℓ ≠ p` and the trivial cases [AW §3.3] (tame Kummer, Hensel) — for `p`-groups only the `ℓ = p` case occurs, but the branch-point argument of P1 uses the "no branch point" claim of [AW §3.3] | Kummer, W8 `KummerNode` | 0.2k |
| P3 | **induction step** [AW §3.5]: `H ◁ G` of index `p` (D4), `Z = Y/H` (A2: an intermediate field), the maximal separating boundary domain of `Z → X`, a component `Y₁` over it with stabilizer `G₁`, `H₁ = G₁ ∩ H`, the `H₁`-cover `Y₁ → Z₁` (disc or annulus); uniqueness ⇒ `G₁/H₁`-stability; the image is maximal separating for `φ` | A1, A2, K6, L5 | 0.4k |

**L7. Type-4 conclusion.**

| # | Statement | Inputs | Size |
|---|---|---|---|
| T1 | for `F''` Galois and `n ≫ 0` (B4), the component `Y_n` of the preimage of `U_n` through `ξ''` is a Galois cover of `U_n` with group `D_{ξ''}`, a `p`-group (A4) | B4, A4 | 0.1k |
| T2 | **descent**: apply L6 to `Y_n → U_n`: either `Y_n` is a disc (done), or there is a minimal exhausting disc `D_min ⊂ U_n` (a type-2 point). If `ξ ∉ D_min`, then `U_{n'} ⊆ U_n ∖ D_min` for `n' ≫ 0` (`⋂ U_n = ∅` and discs are nested or disjoint), whose preimage is a union of annuli; R4(iii) ⇒ the points over `x_{n'}` are smooth. If `ξ ∈ D_min`, then `U_{n'}` lies in the residue class `X'` of `D_min` containing `ξ`, the component over `X'` is again a `p`-group cover of a disc, and its point has strictly smaller `(δ, −m)` (R5: minimal ⇒ improvement). The measure is well-founded (`m ≤ δ + 1`), so after finitely many steps the component is a disc | L6, R4, R5, S8.0 | 0.4k |
| T0 | **exhausting discs have connected preimage** [AW Lemma 2.7(i), 4.1(ii)]: for `D` exhausting, the components over the Gauss point of `D` form a connected special fibre `W` whose points over the outer direction are smooth, so `W°` is connected; hence all `w' ∣ w_D` are centred at the same point over the residue point of any `w_n` with `D ⊆ U_n` | `Connectedness` (G6.8), B2, R3 | 0.3k |
| T2′ | **[AW] case (4)** (the form used by S8.B): if the exhausting discs of a Galois cover `Y → U` (`Y` not a disc) shrink to a type-4 `ξ`, then for `D ⊆ U_n` exhausting, T0 + B4 give a single point over `x_n`, so `G = D_{ξ''}` is a `p`-group (A4) and L6 gives a minimum — contradicting `⋂ D = ∅`. (T2 is the equivalent formulation for the pointwise target above.) | T0, B4, A4, L6 | 0.2k |
| T3 | **S8.5 for arbitrary `F'`**: Galois closure `F''`, T2 for every point over `ξ`, A6 for `F' = F''^H` | A6, T2 | 0.1k |

**How type-4 valuations are handled.** Never through a model containing `ξ` (impossible: `ξ` is
not a vertex of any finite tree). `ξ` enters only (a) through S8.0 (`w_n(f) = ξ(f)` for
`n ≥ n_f`), used in B3 and T2 to transfer finitely many inequalities from `ξ` to `w_n`; and
(b) through its completion `\hat C(x)_ξ` in B1/B2, where `LocalGlobal`/`TubeCount` already work
for any rank-one valued field (no Gauss hypothesis); the local degree `[\hat F'_{ξ'} : \hat C(x)_ξ]`
is a defect (`e = f = 1`), no stability/defectlessness of `\hat C(x)_ξ` is needed (it is false).
New completion infrastructure: none for L1–L2; complete noetherian local rings
`O_E[[t]]`, `O_E[[u, v]]/(uv − c)` for L3–L5 (R0), and formal power/Laurent series over `O_E`.

**Where Temkin §6 is the fallback.** (1) *If L5 (annuli, [KA §4]) turns out too costly*: at a
type-4 point the annulus base case can be avoided by inducting along the Kummer tower A5 instead
of [AW §3.5]: each step `L_{i+1}/L_i` is `ℤ/p` with a *unique* point over the restricted type-4
point, and Temkin's analysis of an immediate degree-`p` extension of a type-4 field (§6.3, proof of
Thm `fieldunif`, case `a = 0`: `L = \hat{C(α)}` for `α` with `|α^p + b| < s = inf|b + K^p|`,
Lemmas `epsclose`, `fin`, `212lem`, `lemrank1`) gives a generator; together with B4 for
`F'/C(α)` ("local degree 1 ⇒ smooth points") this yields the disc property without annuli. The
price is a comparison of the neighbourhood bases of `ξ'` in `x`- and `α`-coordinates (hidden
genus must be shown to be monotone under inclusions of residue classes taken in different
coordinates: ≈ 0.8k); estimated 2.5k instead of L5 + P3. (2) *Henselian splitting*: if B3/B4 run
into trouble, Temkin's Lemma `fin` (close isometric embeddings have the same degree) gives the
continuity of local degrees directly. (3) [AW Lemma 4.3] (types 1, 3: `G_y` solvable via
Berkovich's quasi-completeness) is not needed for type 4 (A4 is purely algebraic).

**Estimate.** L1 1.8k, L2 1.2k, L3 2.3k, L4 2.9k, L5 1.5–2k, L6 0.9k, L7 0.6k: **≈ 11–12k
lines** for S8.5 (previous estimate 4–6k was based on Temkin §6 alone and did not count the
disc/annulus infrastructure). With the structural remark above, S8.1, S8.2, S8.4 and S8.6 shrink
to ≈ 1k together (AW §2.5, §4 cases (1)–(3)), so S8 as a whole: **≈ 13–15k**.

#### 9.10a The type-3 germ (O6.1h) and STAB3 (O13): route (T3, 2026-10-08)

Notation: `ρ ∉ |C^×|`, `w_ρ = w_{a,ρ}`, `K = \hat{C(x)}_{w_ρ}`, `ξ'_1, …, ξ'_r` the extensions of
`w_ρ` to `F`, `A = |p|^{p/(p-1)}`, `π` with `π^{p-1} = -p` (so `(1 + πX)^p = 1 + π^p (X^p - X) + E(X)`,
`|E(X)| ≤ |π|^{p+1} max(1, |X|)^{p-1}`, `E = 0` for `p = 2`). A complete `M ⊇ C` is **type 3**
(`IsType3 C y`, from `Type3Basic`) if `M` is the closure of `C(y)`, `|y| ∉ |C^×|`: Laurent
polynomials in `y` over `C` are dense, every `m ≠ 0` is `c yⁿ (1 + ε)`, `|ε| < 1`, residue field `k`.

**Part I: local stability at type 3 (STAB3), no Kuhlmann, no defect theory.**
* (I.1) *Approximation lemma*: a closed subgroup `V` of a complete `E` with `∀ x, ∃ v ∈ V,
  |x - v| ≤ δ |x|` (`δ < 1` fixed) is `E`.
* (I.2) *Generator lemma*: `M` type 3 (`y`), `E = M(η)` of prime degree `q`, `η^q = a y^m (1 + ε)`,
  `q ∤ m`, `|ε| < 1`. Then `e(E/M) = q` and `E` is type 3 with `z = η^α y^β`, `α m + β q = 1`:
  `y = c₁ z^q (1 + ε₁)`, `η = c₂ z^m (1 + ε₂)`, the basis `ηⁱ` (`i < q`) is orthogonal, so Laurent
  approximations `Σ fᵢ(n) yⁿ ηⁱ` are Laurent polynomials in `z` up to relative error
  `max |εᵢ| < 1`; (I.1) for `V` = closure of `C(z)`.
* (I.3) *Kummer step of prime degree `q`* (`ζ_q ∈ C`): `E = M(θ)`, `θ^q = c y^j (1 + ε)`. If `q ∤ j`:
  (I.2). If `q | j` and `q ≠ p`: `1 + ε` is a `q`-th power (contraction), contradiction. If `q = p`,
  `u = 1 + ε` (a `1`-unit, not a `p`-th power) — **the dichotomy "e = p or a p-th power"**:
  - *Phase 1 (additive `p`-Taylor, K3 at the real radius):* `u - h^p = G_{p'} + r` with `G_{p'}` a
    Laurent polynomial with exponents prime to `p` and `|r| ≤ B`; one step (Frobenius root of the
    `p`-indexed part of a Laurent approximation of `r`, multinomial estimate
    `|(Σ xᵢ)^p - Σ xᵢ^p| ≤ |p| max |xᵢ|^p`) gives `B' = |p| B^{1/p}`, so `B → A`. If ever
    `|G_{p'}| > B`, the dominant monomial of `u/h^p - 1` has exponent prime to `p` and value `> A`,
    and `η = θ/h - 1` satisfies (I.2) (`e = p`). Otherwise reach `|u/h^p - 1| ≤ A T`, `T = |π|^{-1/2}`.
  - *Phase 2 (Artin–Schreier regime, termination):* `u/h^p = 1 + π^p c`, `|c| ≤ T`. Approximate `c`
    by a Laurent polynomial `Φ` (`|c - Φ| ≤ ε₀ = max(|π|^{1/2}, |π|^{p-1}) < 1`). For a term of `Φ`
    at an exponent `i` with `p | i` replace `h` by `h (1 + π b)`, `b = β y^{i/p}` (`β^p = Φᵢ`;
    for `i = 0` instead `b ∈ C` with `b^p - b = Φ₀`): `c ↦ c - (b^p - b) + r`, `|r| ≤ ε₀`, and
    `Φ ↦ Φ - Φᵢ yⁱ + β y^{i/p}`. The measure `Σ_{i ∈ supp Φ} (v_p(i) + 1)` (`v_p(0) := 0`)
    drops by `≥ 1`, so the process terminates with `Φ` supported on exponents prime to `p`
    (none `0`). Then either `|c| < 1`, so `1 + π^p c` is a `p`-th power (contraction) and `u` is a
    `p`-th power — contradiction; or `|c| > 1` (`|c| = 1` is impossible, `ρ` irrational), the
    dominant exponent of `c` is prime to `p`, and `X = (θ/h - 1)/π` has `X^p = c (1 + ε')`, (I.2).
  So the termination of the critical-radius iteration comes from the exactness of the `p`-th roots
  of monomials (`(β y^{i/p})^p = Φᵢ yⁱ`) and the finiteness of `v_p` of the exponents.
* (I.4) *Galois induction* (as G3 `LocalStability`): `N/M` Galois, `G = Gal(N/M)`; residue field
  of `N` is `k` (so `G` acts trivially on residues), `Γ_N = |C^×| |z|^ℤ`; `χ(σ) = res(σ z / z)` is
  a homomorphism `G → k^×` whose kernel is a `p`-group (eigenvector argument of D2). Hence `G ≠ 1`
  has a normal subgroup `H` of prime index (`ker χ^{m/ℓ}` or, for `χ = 1`, a `p`-group); (I.3) for
  `N^H/M`, induction for `N/N^H`. Result: every finite `L/K` has `e = [L : K]`, `f = 1`.
* (I.5) STAB3: `Σ_{w' | w_ρ} e(w') f(w') = [F : C(x)]` by B4 (`finsum_ramificationIdx_mul_inertiaDeg_completion`).

**Part II: the germ.** For `|a - b| ≤ r₁ < ρ` the annulus `{r₁ < |x - b| < R}` equals
`{r₁ < |x - a| < R}`, so all choices below are uniform in the centre `b` of `EdgeGood`.
* (II.1) S5/S6 at `ρ`: with STAB3 the tube count (`sum_ramificationIdx_mul_inertiaDeg_eq`,
  `tubeDegree_eq`, `exists_center_eq`) holds at the irrational radius `ρ`.
* (II.2) Thin annuli: for finitely many `y ∈ F` integral at all `ξ'ᵢ` there is a neighbourhood of
  `ρ` (no poles of the coefficients of the characteristic polynomials, `near_valuation_le_one`) on
  which `τ y ∈ R'` for some `τ ∈ O_C[x, c/x] ∖` node ideal; separating elements make the centres
  of the `ξ'ᵢ` distinct, so every node point `P'` is the centre of exactly one `ξ'ᵢ`, and
  `vertexDegree P' = tubeDegree_ρ P' = eᵢ` (STAB3, `f = 1`).
* (II.3) Node data: `zᵢ ∈ F` with `ξ'ᵢ(zᵢ)^{eᵢ} = ρ` (`Γ_{ξ'ᵢ} = |C^×| ρ^{ℤ/eᵢ}`), `zᵢ ≡ 1` at
  `ξ'ⱼ`, `j ≠ i` (weak approximation); then `σ x = e zᵢ^{eᵢ}` with `σ, e ∈ R' ∖ P'`, and at every
  outer branch of `P'` the order of `x̄` is `eᵢ · ord z̄ᵢ ≥ eᵢ`; the branch orders sum to
  `vertexDegree P' = eᵢ`, so `P'` has one outer branch and `z̄ᵢ` is a uniformizer there:
  `nonempty_nodeData_of_coord`.
* (II.4) NodeData on the inverted chart of `{r₁ < |x - b| < R}` + R4(i) `isNodeODP_of_le` +
  `nodeGood_of_inv` give `IsExhausting` for `{r₁ < |x - b| < |c₂|}`, `ρ < |c₂| ≤ ρ₂ < R`.

**Hypotheses:** none beyond `p` prime, `‖p‖ < 1` (`DefinedOverDVR` is not used). Not used:
(D⇐), (T⇐), (T⇒), `aboveGerm_of`, `S8BMinFor`, `TypeFourGoodFor`, `NodeDataOfODP`.

**Status (2026-10-09): proved**, standard axioms, branch `wp-tempered-s8b`.
* Part I: `Type3Gen` (I.2), `Type3Root` (contractions, tame roots, `π^{p-1} = -p`), `Type3Wild`
  (Phase 1), `Type3AS` (Phase 2), `Type3Kummer` (I.3, `kummer_step`), `Type3Galois` (I.4,
  `ramificationIdx_eq_finrank_of_isGalois`), `Type3Stab` (I.5:
  `Type3.finsum_ramificationIdx_mul_inertiaDeg_eq_of_irrat`, **STAB3**).
* Part II as implemented. `Type3Tube`: tube degree at an irrational radius (local stability).
  `Type3Node`: one outer branch and `NodeData` from a coordinate `σ x = e uᵈ` with
  `vertexDegree ≤ d`. `Type3Core` (`exists_nodeData_of_type3`): good elements (`IsGood`: `τ y ∈ R'`
  for some `τ ∉` node ideal) separate the extensions, and a coordinate condition with an auxiliary
  factor `S` (`ξ(S) = 1`, `S x / uᵈ` good) give NodeData at every node point. `Type3Chart`: the
  inverted chart `s = κ / (x - b)` (`Chart F b C₀ c₃`, `κ = c₃ C₀`), and `isGood_chart` (good
  elements via the node maximum principle, for `y = a / ∏ (x - zᵢ)` with `a` integral over `C[x]`
  and no `zᵢ` in the annulus). `Type3Approx`: weak approximation at the extensions of `w_ρ` (CRT
  density over the completion) and denominators `∏ (x - zᵢ)`. `Type3Value`: `ξ(z)ᵈ ρ = |c|` with
  `d ≥ e(ξ)` (the value group is cyclic over `|C^×|`). `Type3Germ`: per extension `ξ` fixed `u`
  (`ξ(u)ᵈ ρ = |c₀|`, `|c₀| ≥ ρ`, `u ≡ 1` elsewhere) and `S` (`ξ(S) = 1`, `ξ'(S) < ρ / |c₀|`),
  chosen before the radii; `near_valuation_le_one` and the finitely many pole radii give
  `r₁ < ρ < |C₀|`; for each chart only the scalar `μ` (`μᵈ = κ / c₀`) depends on `κ`
  (`exists_chart_nodeData`). The assembly (R4(i), the chart identification `chart_aff_eq`,
  `nodeGood_of_inv`) gives the two-sided germ `S8A.typeThreeGermTwoFor` and
  `S8A.typeThreeGermFor hp hp1 _hdef : TypeThreeGermFor C F`.

### 9.11 The field `C`: algebraic closure vs. its completion (open, found 2026-10)

*Finding.* Two settings for the coefficient field `C` coexist on the targeted chain:
* W9 descent (`GaussDescent`, `ResidueDescent`, D3e) needs `C` **algebraic** over `K`
  (`[Algebra.IsAlgebraic K C]`: Gauss data and the finitely many generators lie in a finite
  subextension; the tree chart over `O_C` is the union of those over the `O_j`);
* W6 sharp genus (`TypeTwo`, `SharpGenus`, `Connectedness`) and S8.5 (`DiscGerm`, the power-series
  bridge of L4) assume `C` **complete** (`[CompleteSpace C] [IsAlgClosed C]`).
No field satisfies both (for `K` discretely valued, `K̄` is not complete), and Mathlib does not
prove that the completion `\widehat{K̄}` is algebraically closed (`PadicComplex` has no
`IsAlgClosed` instance). The W10 assembly therefore needs a bridge:

| # | Statement | Status |
|---|---|---|
| C0 | `IsAlgClosed (UniformSpace.Completion K̄)` for `K̄` algebraically closed nonarchimedean valued of characteristic `0` (continuity of roots + Krasner) | **proved** (`SemistableReduction/CompletionAlgClosed`: `UniformSpace.Completion.isAlgClosed`, from Mathlib's `IsAlgClosed.of_denseRange`; instances `IsUltrametricDist`, `CharZero`, `NontriviallyNormedField` on the completion) |
| C1 | (dropped by the revised decision below) **Transfer `K̄ → Ĉ`**: for `F'/K̄(x)` finite, `F'_Ĉ = F' ⊗_{K̄(x)} Ĉ(x)` (a field); restriction is a bijection between type-2 points of `F'_Ĉ` with radius in `|K̄^×|` and type-2 points of `F'` (centres approximated by density, W2), with residue fields equal; consequently vertex sets, residue genera, `δ`, and the node/smooth-point data (`IsNodeODP`, exact node data) transfer, and the generators exposed for D3e can be chosen in `F'` | open |
**Decision (coordinator, 2026-10).** C0 first (generic, upstreamable; then W4/W6/DiscGerm apply to
`Ĉ = \widehat{K̄}` while W9 works over `K̄`); C1 only as a thin transfer layer where the W10 assembly
needs it; C2 (dropping completeness) only where it is trivially unused. Owner: agent `cbridge`
(branch `wp-tempered-cbridge`).

**Phase 1 finding and revised decision (2026-10).** C0 is essentially in Mathlib
(`IsAlgClosed.of_denseRange`; only the instances `IsUltrametricDist`, `NontriviallyNormedField`,
`CharZero` of the completion are missing). Completeness of `C` is genuinely used only in W6's
`no_split` (`Connectedness`; inherited by `SharpGenus`, `TypeTwo`) and in `DiscGerm.exists_germ`.
**Targeted setting: `C` algebraically closed (char 0, `‖p‖ < 1`), no completeness**, so W9 descent
works over `K̄` and C1 is not needed. `Ĉ` (algebraically closed by C0) is used inside proofs as an
auxiliary coefficient field: `no_split` over algebraically closed `C` (limits in `F ⊗_C Ĉ`, plus
"`F ⊗_C L` has no nontrivial idempotents"), `DiscGerm` with germs in `PowerSeries Ĉ`, K5 by
Weierstrass over `Ĉ` and approximation of the centre in `C`.

Alternatively C1 is avoided where a `Ĉ`-statement has a proof valid for algebraically closed `C`
(as W4: "completeness of `C` is not needed").

*Where completeness is used (audit, 2026-10).* In W6 only through `GaussFibre.no_split`
(`Connectedness`: the coefficients of the traces `Tr(Nⁿ(e) d_k)` converge in `C`,
`exists_tendsto_sup_sub`); `cut`/`sum_genus_le` (`SharpGenus`) and `TypeTwo.sum_genus_le`/
`card_le_genus` inherit it, W4 and G6.3 (`finite_ext`, `sum_inertiaDeg_eq`,
`exists_orthonormal_basis`) do not use it. In S8.5 only in `DiscGerm.exists_germ` (the germ's
coefficients are limits; they need not lie in `K̄`). **Planned thin bridge (C2′)**: prove
`no_split` for `C` algebraically closed by taking the coefficient limits in `Ĉ` (the limit idempotent
lies in `F ⊗_C Ĉ`, which has no nontrivial idempotents for `C` algebraically closed: Nullstellensatz
points of a finitely generated subalgebra), after which W6 holds over `K̄`; `DiscGerm` with germs in
`PowerSeries Ĉ` when a consumer needs it over `K̄`.

*Status (2026-10).* **`no_split` over algebraically closed `C` proved**, `CompleteSpace C` removed from
`Connectedness`, `SharpGenus`, `TypeTwo` (W6 now holds over `K̄`): `SemistableReduction/
TensorIdempotent` — `eq_zero_or_eq_one_of_isIdempotentElem` (idempotents of `L ⊗[C] F` are `0`, `1`
for fields `F`, `L` over algebraically closed `C`; points of `C[Xᵢ]/ker` by Mathlib's
Nullstellensatz `IsPrime.vanishingIdeal_zeroLocus`), `exists_tendsto_of_approx_idempotent`
(Cauchy coordinates of approximate idempotents in a fixed finite family converge to those of `0` or
`1`; limit in `Ĉ ⊗[C] F`); `GaussFibre.no_split` truncates the traces at degree `D'`, takes a common
denominator `h` of the structure constants and applies it. **`DiscGerm` done**: `exists_germ`,
`exists_germ_gaussNorm` no longer assume `CompleteSpace C` (nor `IsAlgClosed C`); they return the
approximants `Qₙ ∈ O_C[t]` (converging to `y` at every disc valuation) and the germ
`G : PowerSeries Ĉ` (`Qₙ → G` uniformly on `|t| ≤ |l| < 1`, value of `y` at `w_{a,|lc|}` = Gauss
norm of `G`). No `CompleteSpace C` remains in `SemistableReduction`.

### 9.12 Open obligations (must be discharged before anything downstream is called proved)

**Status 2026-10-09: all obligations on the targeted chain are discharged.**
`TemperedFundamentalGroups.SemistableReduction.Statement.strongA : Statement.StrongA`
(`SemistableReduction/StrongAProof.lean`, via `W7.statement : W7.Statement`,
`W7.openLeaves`, `W7Final.lean`, `W10Assembly.strongA_of_W7`) and Theorem A without `hW`,
`TemperedFundamentalGroups.andreEquiv'` (`Andre/TheoremAFinal.lean`), depend only on
`propext`, `Classical.choice`, `Quot.sound`. Rows below record the history; rows still marked
"open" that are not on the targeted chain (e.g. O2 superseded by `DefinedOverDVR.of_finite`, O5)
are not needed.

| # | Obligation | Discharged by | Status |
|---|---|---|---|
| O1 | R4's interim **exact node data** hypothesis (`u v = γ`, `σ x = e u^d`, `ord_{Q₁} ū = 1` at points over the node) | (a1): S7(b)/S7.9 descent to `IsOrdinaryDoublePoint` over `O_E` + `NodeDeformation.exists_node`, under `DefinedOverDVR F'` — O1 helper (`wp-tempered-o1`) | **done**: `ExhaustGluing.nodeDataOfODP` (`NodeDataODP.lean`), `W10Route.nodeDescentStatement` (`DVRDescentRoute.lean`) |
| O2 | `DefinedOverDVR` passes to intermediate fields of the Galois closure | R4 step 3 | open |
| O5 | S7⁺.8: identification of the normalized `P¹_t`-model with the Gauss-tree model `𝒳'_V` when `t⁻¹(η) = V` (and existence of such `t`), unless R5 is restated on `t`-models | S7⁺ (after S7⁺.7); needed by S8.A (global induction: `h(V) > 0 ⇒ δ > 0` somewhere on `𝒳'_V`), **not** by R5 (R5 runs on the two local `t`-models `P¹_s`, `P¹_{s + c'/s}`) | open |
| O3 | `IsUnfolded` output of `Statement.StrongComponent` | — | **dropped**: the targeted W10 statement is now `Statement.StrongA`, which has no component/W-model clause |
| O6 | S8.A (AW global improvement induction on Gauss trees) ⇒ **`W7.Statement`** (`SemistableReduction/W7Statement.lean`, agreed with S7 and the W10 assembler, 2026-10): for a finite family `F' k / C(x)` (`C` algebraically closed, char 0, `‖p‖ < 1`, not complete) and discs `V₀`, a convex reduced Gauss tree `V ⊇ V₀` (disc-wise, `W7.DiscsLE`) with `W7.IsSemistableTree` for every `F' k` (node points of edge charts `Rint (c_j/c_m) (Aff a_j c_m F')` are `IsNodeODP`; points of vertex charts off the child directions and over `∞` of the root are `SmoothVertex.IsDiscSmooth`; no fixed `ϖ`), and **equivariance**: `τ V₀ = V₀` ⇒ `τ V = V` for isometric `τ ∈ Aut(C)` extending to a `τ`-semilinear automorphism of `Π F' k`. Replaces the monotone form (`h(V) = 0` does not imply semistability: points with `r ≥ 3` branches and `δ = r − 1`). Proof plan: canonical iteration "add `D_min` at all bad points simultaneously" (AW improvement, `D_min` unique), equivariance by transport invariance of `IsNodeODP`/`IsDiscSmooth`/exhausting | S8.A agent (`wp-tempered-s8a`) | statement fixed; **global argument proved modulo the interfaces**: `W7.statement_of_interfaces : GaloisInputs → S8CReduction → W7.Statement` (`S8Main`; `BallTree`, `S8Global`, `S8Assembly`, `S8Equivariance`; axioms: propext, choice, Quot.sound). Open: O6.1–O6.6, O10 |
| O6.1 | `S8A.S8BMinFor` (S8.B, [AW Thm 2.6]): for `F/C(x)` finite Galois, a bad open residue ball `ball b ‖c‖` (`¬ BallGood`) contains a smallest exhausting disc (`IsMinExh`: `EdgeGood D (closedBall b ‖c‖)`, contained in every other) | S8.B agent (`wp-tempered-s8b`): limit argument [AW §4] in `S8BLimit` | **reduced**: `S8A.s8bMinFor_of_open` (`S8BAssembly`) from O6.1c `L7For`, (T⇒)/(T⇐)/(D⇒)/(D⇐) (M10/O9), O6.1f(i) `KummerUnramFor`, O6.1f(iii) `A6For`, O6.1h `TypeThreeGermFor`; O6.1g proved |
| O6.1a | `S8A.R4ExFor`: every residue ball contains an exhausting disc (weakest form of R4(ii)) | R4 agent (`a4a2998`, R4(ii) on `wp-tempered-s81`) | **reduced** (`S8A.r4ExFor_of`, `ExhInter`) to (T⇒), (T⇐): R4(ii) `GaussTube.belowGerm` (proved) + representation independence of exhaustion `edgeGood_of_isExhausting` |
| O6.1b | `S8A.ExhInterFor` ([AW Lemma 2.7(iii)]): two exhausting discs of a bad residue ball intersect | S8.B agent (via O11g and goodness off an exhausting disc; δ-count route shared with `a89e`) | **reduced** (`S8A.exhInterFor_of`, `ExhInter`) to (T⇒) `ExhaustGluing.TubeOfExhausting`, (D⇐) `ExhaustGluing.SmoothOfDiscCond` (M10/O9 agent) and O11g `GoodGluingFor` (O6.1e); goodness off an exhausting disc `discSmooth_off` proved from (T⇒), (D⇐) |
| O6.1c | `S8A.L7For` ([AW §4 case (4)], type 4): pairwise intersecting exhausting discs of a bad ball have a common point (`⋂₀ ExhSet ≠ ∅`; includes limits at points of `Ĉ ∖ C`) | S8.5 agent (`wp-tempered-s85`) | **reduced** (`S8A.l7For_of`, `TypeFourLimit`) to (T⇒) `TubeOfExhausting` and (D⇐) `SmoothOfDiscCond`: if `⋂₀ ExhSet = ∅`, every Gauss point of the ball lies outside some exhausting disc, hence is a tube disc (recentering `ExhaustGluing.isTubeDisc_of_norm_sub_le`), so `DiscCond` holds and (D⇐) makes the ball good. The type-4 content is in (D⇐), i.e. in the leaf T4 `S8A.TypeFourGoodFor` (S8.5 agent) |
| T4 | Leaf `S8A.TypeFourGoodFor C F` (type 4, every finite `F`) | S8.5 agent (`wp-tempered-s85`) | **reduced to CoreGFor + A6** (`TypeFour.typeFourGoodFor_of_coreG hp hp1 hG hA6`, `TypeFourKummerAssembly`, standard axioms; hypotheses `CharZero C`, `p` prime, `‖p‖ < 1`). Remaining: `TypeFour.CoreGFor C L` for `L` Galois (geometric comparison; T4G helper) and `ClassicalSmooth.A6For`. **Proved**: local uniformization `UnifFor` (`unifFor_of_kummerStep`); the Kummer step (`kummerStepFor_of`: germ approximants, `σ`-argument `lt_valuation_pow_sub`, endgame `mem_vClosure_endgame`); and the degree reduction `DegRed.degreeReductionFor : DegreeReductionFor C p` (Temkin Prop. 6.3.3 / Lemma 6.3.6), with both cases done. The purely inseparable case `μ > A` is `TypeFourDegreeReduction`: derivative bound `η(b') r ≤ μ`. The Artin–Schreier case `μ = A` is `TypeFourDegreeReductionAS`: the invariant `ℓ = β̄₁ + Σ β̄_{p^k}^{1/p^k}` with `|ℓ|ρ ≤ λ` at Gauss points (`nnnorm_ell_mul_le`) and `|ℓ| = L > 1/r` via type4lem on `(α - z₀)^{1/p^N}` (`exists_ell_eq`). No use of (D⇐), (T⇐), `S8BMinFor` **Done (2026-10-09)**: CoreGFor proved (`TypeFour.coreGFor`, T4G), A6 proved (`a6For`), so `TypeFourGoodFor` holds unconditionally (used in `W7Final`). |
| O6.1d | `S8A.O11For`: the (⇐) direction of O11 verbatim (`ExhaustGluing.isExhausting_iff_of_le`); `S8A.edgeGood_glue` is its `EdgeGood` form | M10/O9 agent (O11) | **reduced** (`S8A.o11For_of`) to (T⇒), (T⇐) via `ExhaustGluing.isExhausting_iff_of_le` |
| O6.1e | `S8A.GoodGluingFor` (O11g): `closedBall a ‖e‖ ⊊ ball a ‖u‖ ⊆ B`, `closedBall a ‖e‖` exhausting in `B`, `ball a ‖u‖` good ⇒ `B` good. Bridge: single-centre O11g `ExhaustGluing.discSmooth_iff_of_le` (`wp-tempered-m10` 1046e8a, under its named hypotheses) + representation independence `S8A.discGood_iff_of_ball_eq` (O6.5) | M10/O9 agent (O11g) + S8.A agent (O6.5) | **reduced** (`S8A.goodGluingFor_of`, `ExhInter`) to (T⇒), (D⇒), (D⇐) via `ExhaustGluing.discSmooth_iff_of_le` and `Transport.ballGood_iff` |
| O6.1f | `S8A.ClassicalGoodFor` (S8.2, type 1): for every `a ∈ C` the residue balls `ball a ‖c‖`, `‖c‖ ≤ s₀`, are good | S8.B agent (SplitDisc + Kummer base change + DiscCount + `exists_eq_of_uniformizer`) | **reduced** (`ClassicalSmooth.classicalGoodFor_of`, `TypeOneGerm`) to O6.1f(i) `KummerUnramFor` (Kummer base change; **proved**: `ClassicalSmooth.kummerUnramFor` in `KummerUnram`, for `L` in the universe of `F`: Abhyankar's local step on place valuation rings, `y` a uniformizer at every zero of `y`, unramified datum via Riemann–Roch separating functions) and O6.1f(iii) `A6For` (A6 in its owner's form; **proved, hypothesis-free** 2026-10-08: `ClassicalSmooth.a6For hp hp1 : A6For C E L` (`S8DescentA6`), from `S8A.Descent.isDiscSmooth_of_galois` (`S8DescentChart`: norm argument, Galois action on branches, `e = |H_P|`); uses none of (T⇒)/(T⇐)/(D⇒)/(D⇐)/`TypeFourGoodFor`); unramified case (`ballGood_of_unramDatum`) and chart comparison (`PowTransport`) proved |
| O6.1g | `S8A.TypeTwoGermFor` (dual R4(ii), type 2), **chart-wise for a fixed centre** `a₀` (no representation independence of `IsExhausting` needed; the threshold may depend on `a₀`): `∃ ρ' > ‖z‖`, `IsExhausting a₀ d c'` whenever `‖d c'‖ = ‖z‖`, `‖d‖ ≤ ρ'` | S8.B agent (Inv-transport of `IsExhausting` + rescaling (S8.A `isExhausting_iff_of_rescale`) applied to R4(ii)) | **done** (`S8A.typeTwoGermFor`, `TypeTwoGerm.lean`: R4(ii) `GaussTube.belowGerm` for `Inv z (Aff a₀ 1 F)`, rescaling, `nodeGood_of_inv` (`InvSwap`)); needs `[CharZero C]`, `p` with `‖p‖ < 1` |
| O6.1h | `S8A.TypeThreeGermFor` (S8.4, type 3): for `ρ ∉ |C^×|` some `‖c₁‖ < ρ < ρ₂` with `EdgeGood (closedBall a ‖c₁‖) (closedBall a ‖c₂‖)` for `ρ < ‖c₂‖ ≤ ρ₂` | S8.B agent; T3 helper | **proved** (T3, `wp-tempered-s8b`, `Type3Germ`): `S8A.typeThreeGermFor hp hp1 _hdef` (matches `W7.Leaves.typeThree`; `DefinedOverDVR` unused), via the two-sided germ `S8A.typeThreeGermTwoFor : TypeThreeGermTwoFor C F` (`TypeThreeGermTwo`: `r₁ ≤ ‖c₁‖ < ρ < ‖c₂‖ ≤ ρ₂`); route §9.10a; uses STAB3 (O13), R4(i), `nodeGood_of_inv`; no (T⇐)/(D⇐)/(T⇒)/(D⇒), `aboveGerm_of`, `S8BMinFor`, `TypeFourGoodFor`, `NodeDataOfODP`; standard axioms |
| O6.2 | `S8A.R5MeasureFor` (R5, [AW Lemma 2.6, §2.5]): for `F` Galois, `μ : Set C → ℕ` with `μ B' < μ B` for every bad residue ball `B'` of the smallest exhausting disc of a bad ball `B` (`(δ, −m)` encoded in `ℕ`, `m ≤ δ + 1`) | S8.5 agent (R5 + S7⁺ equality as needed) | **reduced to `ExhaustGlueFor` (2026-10-09, helper R5M, `R5Charts.lean`, `R5Measure.lean`)**: `S8A.r5MeasureFor_of hp hp1 : ExhaustGluing.ExhaustGlueFor C F → S8A.R5MeasureFor C F` (any finite `F/C(x)`; no Galois, `DefinedOverDVR` or badness hypotheses used; standard axioms). `μ(B) = (N+1)·δ(B) + (N − m(B))`, `N = [F:C(x)]`, `δ` = total `δ` over `x̄ = 0` of `Aff a c F`, `m` = number of zeros of `x̄` (`mm_le_finrank` via `GaussTube.sum_sum_ord`); representative independence via `R5Charts` (`repφ`: `x' = (c/c') x + (a−a')/c'`, `ChartChange.tot0_x_eq`). Improvement step `R5Measure.exists_smaller`: local formula + `tot0_t_of_nodeGood` give `δ(B') ≤ Δ(G) ≤ δ(B) − (m(B) − #Ext G) − gsum`; equality of `μ` forces rational residue curves with one point over `0` and `∞` (tube circle), the other classes good (`tot0_add_le`, `not_mem_both`), then `GaussTube.belowGerm` + `ExhaustGlueFor` give a smaller exhausting disc. By-product: **`R5Measure.edgeGood_of_isExhausting`** — exhaustion in one representative is exhaustion in all (`isExhausting_transfer`, by the δ-count `NodeBridge.nodeGood_of_tot0_le`), *unconditional* (the ExhInter version needed (T⇒),(T⇐)). Acyclic: uses none of (D⇐), (T⇐), `S8BMinFor`, `TypeFourGoodFor`, `aboveGerm_of` **Done (2026-10-09)**: `ExhaustGlueFor` proved (`ExhaustGlue.exhaustGlueFor`), hence `S8A.r5MeasureFor_of hp hp1 (ExhaustGlue.exhaustGlueFor hp hp1)` unconditional |
| O6.3 | `S8A.FiniteBadFor`: a disc has only finitely many bad residue balls (finitely many non-smooth points over a vertex component) | S7 (S7.7-type conductor finiteness); S8.A agent | **proved, hypothesis-free** (2026-10-08): `S8A.finiteBadFor hp hp1 F : FiniteBadFor C F` (`S8FiniteBad`): the reduced charts of `Aff β 1 G` and `G = Aff a c F` agree (`FiniteBad.isLocalIso_aff`, `u = u' = 1`); a non-smooth point over `x̄ = β̄` carries `δ ≠ 0` (`DiscBridge.dinf_eq_zero_iff`), its transport is one of the finitely many closed points of `G` with `δ ≠ 0` (`LocalFormula.finite_dinf₀`) and contains `x̄ - β̄` (`finite_badResidues`). Uses none of (T⇒), (T⇐), (D⇒), (D⇐), `TypeFourGoodFor`, `DefinedOverDVR` |
| O6.4 | `S8A.InftyGoodFor`: for `‖c‖ ≥ R₀`, every point over the residue class at `∞` of `closedBall 0 ‖c‖` is smooth (chart `c/x`; the assembly centres the root at `0`, `BallTree.famA_eq_zero`) | S8.B agent (type-1 germ at `∞`) | **reduced** (`ClassicalSmooth.inftyGoodFor_of`, `InftyGerm`) to S8.2 for `Inv 1 F`, i.e. to O6.1f(i) `KummerUnramFor` and O6.1f(iii) `A6For` for `Inv 1 F` (S8.B agent) |
| O10 | `S8A.EdgeRepairFor`: for discs `D ⊆ D'`, the breaks `Brk F D D'` (discs strictly between over which no good edge of the segment passes) are finite, and every sub-edge `G₁ ⊊ G₂` of the segment (`D ⊆ G₁`) containing no break is good. Needed because `conv(V₀ ∪ root)` may have bad edges (AW's induction only starts from admissible models; the monotone form is false, example `u² = x`) | M10/O9 agent (`a89e8e036af335e98`), via R4(ii) and dual, type-3 local edges, exhaustion gluing (O11) | open |
| O6.5 | `S8A.TransportFor`: `BallGood`, `EdgeGood` invariant under isometric `τ ∈ Aut(C)` extending to a `τ`-semilinear automorphism of `F` (and under change of representative) | S8.A agent | **done**: `S8A.Transport.transportFor : TransportFor C F` (`S8Transport`; τ-semilinear `semData`, `discGood_semilinear`, `isExhausting_semilinear`); also representative invariance `discGood_iff_of_ball_eq`, rescaling `isExhausting_iff_of_rescale`, `nodeODP_transport_id`. Removed from `GaloisInputs` |
| O6.6 | `S8A.S8CDescent` (S8.C descent, [AW Prop 2.1], L1 A6 + node analogue): for the Galois hull `galoisHull C F'` (compositum of the normal closures of the `F' k` in `AlgebraicClosure C(x)`), `IsSemistableTree V (galoisHull C F') ⇒ IsSemistableTree V (F' k)` for all `k` | S8.5/L1 owner (A6, node analogue); S8.A agent | **reduced** (2026-10-08; `S8CDescent` now assumes `∀ k, DefinedOverDVR C (F' k)`, approved): `S8A.s8cDescent_of (hOff : ∀ C … F, DefinedOverDVR C F → OffSkeletonOfExhausting C F) (hT' : ∀ C … F, DefinedOverDVR C F → ExhaustingOfTube C F) : S8CDescent` (`S8DescentTree`; `hOff` at universe `u` for the hull, `hT'` at universe `v` for the members). Smooth/root clauses: A6 (`isDiscSmooth_of_galois`, hypothesis-free). Node clause: (T⇒) for the hull (`nodeDataOfODP` + `hOff`), the valuative tube condition descends (`S8DescentTube.tubeCond_descent`: Lüroth `genus_eq_zero_of_algebra`, surjectivity of restriction of places and of extensions of `w_{0,1}`), then (T⇐) for `F' k`. Uses no `TypeFourGoodFor`, (D⇒), (D⇐). Previously: **the rest of S8.C is proved** (`S8Galois`: hull finite Galois, embeddings, lift of semilinear automorphisms `exists_lift`; `s8cReduction_of_descent`; `W7.statement_of_interfaces' : GaloisInputs → S8CDescent → W7.Statement`) |
| O8 | Bridge `TreeData` (S7.5's tree `(a, c, par, chi)` + free directions) ↔ `gaussJoinModel` charts (consumed by W10) | S8.A agent (`TreeBridge`) | **done**: `TreeBridge.treeData` (every convex reduced `(a, c)` over algebraically closed `C` gives tree data with the same `ι, a, c`; edges = minimal strict inclusions `IsEdge`; free points from the infinite residue field); charts as subrings of `F'`: `edgeChart_eq` (S7's `R'_e` = `normChart F' (nodeChart (coord X a_{χe} c_{πe}) c_e)`), `map_rint_aff`, `map_drint_aff`, `drint_eq` (twisted node/vertex charts); vertices: `mem_S_iff`, `valuationSubring_mem_vertexSet` (`S ↪` vertex set of the normalization; surjectivity onto valuation subrings not proved, not needed so far) |
| O4 | §9.11: C0, `no_split` over algebraically closed `C`, `DiscGerm` over `Ĉ`; `CompleteSpace C` removed from the targeted chain | `cbridge` | **done** (C0, `no_split`/W6 over `K̄`, `DiscGerm` with `G : PowerSeries Ĉ`) |
| O9 | Finitely many residue-transcendental centres of a finite-type model over `O` of a curve function field (`[IsCurveFunctionField K F]`, any valuation subring `O`, no properness): `ZariskiModel.finite_residueTranscendental_centres`. No dimension theory and no Krull–Akizuki: some chart generator `t` has transcendental residue (`exists_isResidueTranscendental_of_mem`); `W` restricts on `K(t)` to the Gauss valuation of `t` (`valuation_aeval_eq_of_isResidueTranscendental`, `comap_adjoin_eq_of_isResidueTranscendental`); a valuation subring has finitely many extensions to the finite extension `F/K(t)` (`finite_extensions`: centres in the integral closure `D`, Prüfer, `D/𝔪D` finite-dimensional hence Artinian) | M10 agent (`SemistableReduction/ResidueCentres`) | **done** |
| O10 | **EdgeRepair** in the S8.A form `S8A.EdgeRepairFor` (wp-tempered-s8a 7060859): for a segment `D ⊆ D'` of closed discs the breaks are finite and every sub-edge without a break is good (`EdgeGood`). Needed because the monotone form of W7 is false (S8.A agent: `u² = x`, `V' = {w_{0,1}, w_{b,r}}`, `r < |b| < 1`) and W10 needs `∀ V₀ ∃ V ⊇ V₀` | M10 agent (`SemistableReduction/EdgeRepair`) | **reduced (2026-10-07)** to (T⇒), (T⇐) and the type-3 germ: `EdgeRepair.edgeRepairFor_of` (`EdgeRepairGerms`; `BelowGerm` = `GaussTube.belowGerm` (`belowGerm_holds`), `AboveGerm` from `S8A.typeTwoGermFor` + `S8A.edgeGood_of_isExhausting` (`aboveGerm_of`)). Earlier form: `EdgeRepair.edgeRepairFor` from (T⇒) `TubeOfExhausting`, (T⇐) `ExhaustingOfTube` (O11/O12), **R4(ii)** `BelowGerm C F` (all `D(a,|cc'|)`, `|e| ≤ |c'| < 1`, exhausting in `|x-a| < |c|`; R4 agent, open), its **dual** `AboveGerm C F` (open; S8.B agent via `Inv`-transport) and the **type-3 germ** `TypeThreeGerm C F` (= `S8A.TypeThreeGermFor`, S8.B agent, open). Under (T⇔) an edge is good iff all radii of its annulus are clean (`Clean`, pointwise in the radius), so the second clause needs no gluing; finiteness by compactness of `[r(D), r(D')]` and density of `|C^×|` |
| O11 | **Gluing** of exhaustion: `D ⊂ D(a,|ce|) ⊂ U' ⊂ U`, `D(a,|ce|)` exhausting in `U` ⇒ (`D` exhausting in `U` ⇔ in `U'`) (S8.5 K6, S8.B, O10); companion **O11g**: same configuration ⇒ (`U` good ⇔ `U'` good) | M10 agent (`SemistableReduction/ExhaustGluing`) | **proved modulo named hypotheses**: `ExhaustGluing.isExhausting_iff_of_le`, `discSmooth_iff_of_le` are formal gluings over overlapping segments of the valuative conditions `TubeCond a c c'` (every Gauss point of the open annulus `|c'| < |t| < 1`, `t = (x-a)/c`: extensions with rational residue curve and one point over `t̄ = ∞`, plus one over `t̄ = 0` on the skeleton, for every centre of the open disc of that radius) and `DiscCond a c` (every Gauss point of `|t| < 1`: rational, one point over `∞`). Consumed: **(T⇒)** `TubeOfExhausting C F'` (exhausting ⇒ `TubeCond`) — **skeleton clause proved** (`TubeSkeleton`: `ExhaustGluing.isTubeCircle_of_exhausting`, `tube_of_ext`; `tubeOfExhausting` assembles (T⇒) from the named hypotheses `NodeDataOfODP C F'` (exact node data at `IsNodeODP` node points of every twist; to be discharged by O1 under `DefinedOverDVR`) and `OffSkeletonOfExhausting C F'` (off-skeleton clause) — **proved modulo `NodeDataOfODP`** (`OffSkeleton.lean`: `ExhaustGluing.offSkeletonOfExhausting hp hp1 : NodeDataOfODP C F' → OffSkeletonOfExhausting C F'`; residue discs `|x − (a+cβ)| < |cβ|` of skeleton points are good, `discSmooth_of_exhausting`, from the node coordinate `u` at the centre (`vertex_data`, `exists_coord_data`) and `OffSkeletonBase.isDiscSmooth_of_coord`, then (D⇒)); **(D⇒)** `DiscCondOfSmooth C F'` (good disc ⇒ `DiscCond`) — **proved, no hypotheses** (`DiscCondSmooth.lean`: `ExhaustGluing.discCondOfSmooth hp hp1`; lemma (L) in valuative form `SmoothDisc.exists_disc_coord`, `tube_of_coord`: at a smooth point a uniformizer `s` gives `u = s + xᵐ` with `x` integral over `O_C[u]` (`SmoothDiscBase`), disc degree one in `u` (`SmoothDiscCount.exists_count`), the extension is attached to a factor of degree one over a Gauss point `w_{a',|c'|}` of `C(u)` (`SmoothDiscLocal`), `κ = k(Z̄)`, `Z = (u − a')/c'`, and `x̄` is a polynomial in `Z̄`; neither uses (D⇐), (T⇐), `TypeFourGoodFor`); **(T⇐)/(D⇐)** are O12. Also proved: `mem_rint_iff_and` (`Rint c' = Rint e ∩ Rint(c'/u)`) |
| O13 | **Stability at type-3 points (STAB3)** `TypeThree.Stab3For`: for `F / C(x)` finite separable, `a ∈ C` and `ρ ∉ |C^×|`, `Σ_{ν′ ∣ w_{a,ρ}} e(ν′ | w_{a,ρ}) = [F : C(x)]` (`f = 1` automatically; no defect). The exact analogue of W4 for value-transcendental Gauss points (Temkin, *Stable modification of relative curves*: type 3 points are stable; Kuhlmann's stability theorem). Expected route: adapt W4's proof (G1–G4: `NoImmediate`, `InertiallyGenerated`, `LocalStability`, `GaussStability`, residue-transcendental) to a value-transcendental generator. Not deducible from the Abhyankar equality case; algebraic maximality of the completion (AM) plus the Galois-tower argument gives STAB3, but proving AM directly needs convergence of algebraic pseudo-Cauchy sequences (C not spherically complete). Consumed by O6.1h | **proved** (T3, `Type3Stab`): `Type3.finsum_ramificationIdx_mul_inertiaDeg_eq_of_irrat` (for `p` prime, `‖p‖ < 1`; char 0), route §9.10a Part I (no Kuhlmann/AM: the dichotomy "e = p or a p-th power" terminates by an Artin–Schreier measure on exponents); local form `Type3.ramificationIdx_eq_finrank` (every finite extension of a complete type-3 field has `e = [L : K]`, `f = 1`); standard axioms |
| O12 | **(T⇐)** `ExhaustGluing.ExhaustingOfTube C F'`: `∀ a c c' (hc : c ≠ 0) (hc' : ‖c'‖ < 1) (hc0' : c' ≠ 0), TubeCond F' a hc c' → IsExhausting a hc hc' hc0' F'` (an open annulus satisfying the valuative tube condition has only ordinary double points over its node), and **(D⇐)** `SmoothOfDiscCond C F'`: `∀ a c hc, DiscCond F' a hc → DiscSmooth F' a hc`. Not obtainable from S7's global δ-count for the two-vertex model (the reverse inequality is global); expected from the local improvement formula R5 (`δ_y = m_y − |S| + Σ g_V + Σ δ_{y'}`) | S8.A agent (R5) | M10 agent (from S8.A) | **reduced (2026-10-09, R5)** to the δ-count interfaces `ExhaustGluing.ExhaustDescentFor`, `ExhaustGlueFor` (`ExhaustInterfaces`), both **proved** unconditionally: `ExhaustDescent.exhaustDescentFor`, `ExhaustGlue.exhaustGlueFor` (local δ-formula `LocalFormula.local_formula`; `DiscBridge` (DiscSmooth ⇔ total δ over x̄=0 vanishes); `NodeBridge`/`NodeCount` (node points ↔ reduced two-vertex chart, IsNodeODP ⇔ one outer + one inner branch and δ=1, δ-count of good nodes); `ChartChange`); (D⇐)/(T⇐) from these by germ/limit arguments: helper DT. Earlier **plan** (R5 + O12, agreed with the lead): (1) *local δ-formula* (AW 2.3) by subtracting S7⁺ for `ℙ¹_s` and `ℙ¹_t`, `t = s + c/s`: done so far — `TwoVertex` (`ψ : C(t) → C(x)`, the Gauss point of `t` has exactly the extensions `w_{0,1}`, `w_{0,|c|}`, `extU`/`extD`/`ext_cases`; the twist `TwoV c F'` is finite over `C(X)`) and `SectionLocal.genus_eq_sum_delta_of_conductor` (S7⁺ for arbitrary conductors, so conductors of the two models can be chosen with common points: products `σ τ`); to do — (a) transport of places along residue-field isomorphisms (`CurvePlace` comap; `valuation`, `res`), (b) an abstract locality lemma for `ChartLocal.delta` (branches, centres and `δ` agree at points where the two charts agree after inverting a unit `u`, here `u = s̄` resp. `s̄⁻¹`; inputs: `s^N f ∈ intRing s` for `f ∈ intRing t`, `s^M g ∈ intRing t` for `g ∈ intRing s`), (c) assembly `Σ_{x/s̄=0} δ_x = Σ_node δ + Σ_{D-mid} δ + Σ_{D,∞} δ + Σ_{w∣w_D} g(κ_w) − |S_D|`; (2) (D⇐) from DiscCond + `ClassicalGoodFor` (S8.B, type-1 germ); (3) (T⇐): `f(ρ)` = total δ of `M_ρ` over `t̄ = 0` is ℕ-valued and monotone (`f(r) − f(r') = Σ_P (out_P − 1) + Σ_P (δ_P − r_P + 1)` under TubeCond and (D⇐)), locally constant by the germs (BelowGerm, AboveGerm, TypeThreeGerm), hence `δ_P = r_P − 1`, `r_P = 2`, IsNodeODP by the jets route; (4) R5MeasureFor from the formula (AW Lemma 2.6/2.9). Estimate 6–9k lines **2026-10-09**: both δ-count steps proved (`ExhaustDescent.exhaustDescentFor`, `ExhaustGlue.exhaustGlueFor`, R5); (D⇐),(T⇐) from them by `ExhaustGluing.smoothOfDiscCond_and_exhaustingOfTube` (DT), modulo `S8A.TypeThreeGermTwoFor` and `TypeFourGoodFor` |
| O12′ | (lead's note on O12) **(T⇐) valuative tube characterization**: if every intermediate Gauss point of an annulus has extensions with rational residue curves and exactly two branches in the tube directions (plus endpoint branch conditions), every node point of the normalized node chart is `IsNodeODP`. Consumed by O11 (⇐) and O10. The global δ-count does not localize; expected from R5's local formula + S7 jets | S8.A agent (with R5, O6.2) | open |
| W7L | **Leaves of W7** (2026-10-07): `W7.statement_of_leaves : W7.Leaves → W7.Statement` (`W7Leaves.lean`, standard axioms). `W7.Leaves` collects exactly the open W7-side inputs: `NodeDataOfODP` (O1), `OffSkeletonOfExhausting` (lemma (L)), `DiscCondOfSmooth` (D⇒), `ExhaustingOfTube` (T⇐), `SmoothOfDiscCond` (D⇐), `L7For` (O6.1c), `A6For` (O6.1f(iii)), `TypeThreeGermFor` (O6.1h), `R5MeasureFor` (O6.2), `FiniteBadFor` (O6.3), `S8CDescent` (O6.6); O6.1a/b/d/e/f/g, O6.4, O6.5, O10 are assembled from these | tempered lead | glue proved; leaves open **2026-10-08 final glue**: `W7.leaves_of_open : W7.OpenLeaves → W7.Leaves` and **`W10Assembly.strongA_of_openLeaves : W7.OpenLeaves → Statement.StrongA`** (`W7Final.lean`, standard axioms). Proved leaves: NodeDataOfODP (`nodeDataOfODP`), L7 (`l7For_of` from (T⇒)+(D⇐)), A6 (`a6For`), FiniteBad (`finiteBadFor`), S8CDescent (`s8cDescent_of` from off-skeleton + (T⇐)), (D⇒) (`discCondOfSmooth`, helper L). Off-skeleton (L) proved (`offSkeletonOfExhausting`, helper L, 2026-10-09). CoreGFor proved (`TypeFour.coreGFor`, T4G); (D⇐),(T⇐) from `smoothOfDiscCond_and_exhaustingOfTube` (DT; needs the two-sided type-3 germ `S8A.TypeThreeGermTwoFor`); `ExhaustDescentFor` proved (`ExhaustDescent.exhaustDescentFor`, R5). `ExhaustGlueFor` proved (`ExhaustGlue.exhaustGlueFor`, R5). Type-4 leaf proved (`TypeFour.typeFourGoodFor_of_coreG`, degree reduction `DegRed.degreeReductionFor`, S8.5). Type-3 germ proved (`S8A.typeThreeGermTwoFor`, `S8A.typeThreeGermFor`, T3). R5MeasureFor proved (`S8A.r5MeasureFor_of`, R5M). **All leaves proved: `W7.openLeaves`, `W7.statement`, `Statement.strongA` (`StrongAProof.lean`).** STAB3 (O13) proved (`Type3.finsum_ramificationIdx_mul_inertiaDeg_eq_of_irrat`). |
| O7 | W10 assembly: `W7.Statement` + W9 descent ⇒ **`Statement.StrongA`** (the targeted W10; D3e, S9 over `O_{K'}`, M9, actions, domination) | André agent (`wp-tempered-w10`); G4 (`wp-tempered-g4`) | **reduced to W7 + O1**: `W10Assembly.strongA_of_W7_of_node : W7.Statement → W10Route.NodeDescentStatement → Statement.StrongA` (`W10RouteFinal.lean`, standard axioms); smooth descent `W10Route.smoothDescentStatement` proved (`SmoothFinal.lean`); G4 `W10Route.treeChartsSemistable_of : SmoothDescentStatement → NodeDescentStatement → W10.TreeChartsSemistable` proved (`W10RouteSteps`, `W10RouteSpecial`, `W10RouteTree`). **W10 side closed (2026-10-08)**: `W10Route.nodeDescentStatement` proved (`DVRDescentRoute.lean`), hence `W10Route.treeChartsSemistable : W10.TreeChartsSemistable` and **`W10Assembly.strongA_of_W7 : W7.Statement → Statement.StrongA`** (`W10RouteFinal.lean`, standard axioms). Remaining: W7 only |
| E1 | (untargeted extension) equal characteristic `0`: a tame W7 (all covers tame, Kummer) to extend `StrongA` and Theorem A to residue characteristic `0` | — | not planned |


## 10. André's group and the `ℤ`-witness (branch `wp-andre`)

This section turns steps 1–2 of §4 and item G1 of §5 into theorems. The only geometric inputs
are W10 (`SemistableReduction.Statement`) and two clauses stated in the same file, D and H below.
They enter only as hypotheses on `wp-andre`.

### 10.1 What "André's group" means here

Berkovich spaces are not available, so André's group is defined as in **Lepage/André
III.2.1.5**: through tempered coverings read off from *semistable* models of finite étale covers.

* A level with a model is **semistable** (`IsSemistableLevel`) if its model is, over `O`, a
  semistable projective model over the valuation ring `O'` of a finite extension `K'/K`
  (`ModelCode.IsSemistable`).
* `semistableObj ⊆ TempObj` is the full subcategory of tempered coverings presented through
  semistable levels. **André's group** is
  `andreGroup := Aut (tempFibre|_semistableObj)`, with the topology of pointwise convergence
  (`Andre/Defs.lean`).

Via the Raynaud–Berkovich retraction onto the skeleton, the covering spaces of the special fibre
of a semistable model are the topological coverings of `T^an` (§1). Restricting to semistable
levels is therefore exactly André's definition, with "topological covering of `T^an`" made
model-theoretic.

**Theorem A** (`temperedPi1 ≃ₜ* andreGroup`, restriction). Assume W10 in the form
`Statement.Strong`, that `Ω` is algebraically closed, and that `A` acts `K`-linearly.

### 10.2 Lemma chain for Theorem A

| # | Statement | Status |
|---|---|---|
| A1 | Restricting fibre-functor automorphisms to a full subcategory is an isomorphism of topological groups when (S1) every object has an admissible `Φ`-bijective span to the subcategory and (S2) admissible spans refine along morphisms. | `FibreFunctor/SpanRealization.lean`, **[L]** |
| A2 | Pullback `π*X` of a tempered covering along a morphism of levels with models (`LevelHom`), with the cartesian morphism `π*X ⟶ X` and its universal property. Along a **refinement** (`IsRefinement`: `H'⁰ ↠ H⁰`, the kernel is transitive on the fibres of `F_{L'} → F_L`, `F_{L'} ↠ F_L`, the model map is equivariant), `Φ(π*X) → Φ(X)` is bijective. Equivariance follows from the scheme-theoretic density of `j`. | `Andre/Pullback.lean`, in progress |
| A3 | Every level has a semistable refinement (W10 base change `B ↦ K' ⊗_K B`, `H ↦ H × Gal(K'/K)`, model `c` dominating the given one). Two refinements over a morphism `u` have a common semistable refinement (W10 applied to `B₁ ⊗ B₂` with two models to dominate). | `Andre/Refinement.lean`, in progress |
| A4 | Admissible spans are `X ⟵ π*X = π*X` for semistable refinements, so (S1) and (S2) follow from A2 and A3. This proves Theorem A. | next |

The Galois theory of `TempObj` is not needed for Theorem A. It is needed for Theorem B: universal
coverings of special fibres (N1, `Topology/UniversalCovering.lean`, in progress), the stage groups
`Π_Lv` (orbifold fundamental groups of `[Z/H]`), and Lepage's limit formula
`andreGroup ≃ lim_{Galois semistable levels} Π_Lv`.

### 10.3 The `ℤ`-witness (Theorem B)

**Theorem B** (`exists_surjective_temperedPi1_int`). Let `Y = E_q ∖ S` be a Tate curve minus a
finite Galois-stable set, over a complete discretely valued `K` of characteristic `0`. Under W10,
D, H and W8′ below, there is a continuous surjective homomorphism `temperedPi1 → ℤ`.

1. **X₀.** A semistable `O`-model `𝒴` of `E_q` whose special fibre is an `n`-gon, and on it the
   universal `ℤ`-covering of the `n`-gon. This gives an object `X₀` over a good level, together
   with its deck torsor `ℤ →* Aut X₀`, so `deckCharacter : Aut Φ →* ℤ` is continuous (§5.1). The
   model is either explicit (the blow-up of the Weierstrass model at the node) or obtained from
   W10 applied to `Y`; in the second case one also needs that the dual graph has a cycle (the Tate
   curve does not have potentially good reduction).
2. **Surjectivity** means some `α` translates by `1`. By G4, `α` is a compatible family
   `(π_Lv) ∈ lim Π_Lv` with `χ(π_{Lv₀}) = 1`. The index system is uncountable and the kernels are
   infinite discrete, so compactness is needed. For each good `Lv` over `Lv₀`, let `S_Lv` be the
   set of `π ∈ Π_Lv` with `χ(π) = 1` whose displacement of the base vertex of the universal tree
   is at most `ℓ(Tate loop)`, measured in the pulled-back metric: an edge of `Z̃_Lv` has length
   (thickness) × (local degree over `𝒴`).
   * `S_Lv` is finite, because the tree is locally finite and lengths are bounded below.
   * `S_Lv` is nonempty, by path lifting along a harmonic morphism.
   * `S_Lv` is mapped into `S_Lv'`, because lengths are preserved.

   König's lemma (compactness of `lim` of finite nonempty sets) then gives `α`.
3. **W8′ (harmonic morphisms)**, to be proved in the W-chain (ABBR, *Lifting harmonic morphisms I*,
   §4). For compatible semistable models of `T → T'`, the dual graphs carry thicknesses and the
   map of dual graphs is harmonic: edges go to edges or vertices, with stretching factor equal to
   the local degree, and every edge at the image of a vertex lifts.

#### 10.3.1 Galois theory needed for Theorem B (scheme case `A = 1`)

| # | Statement |
|---|---|
| B1 | **Galois closure of levels.** For a level `(B, H)` there is a Galois level `(B', Gal)`, where `Gal = Aut_R(B')` acts simply transitively on `F_{B'}`, with `B ⊆ B'`. The restriction `(B', H'_res) → (B, H)`, `H'_res = {g : g(B) = B, g|_B ∈ H}`, is a refinement. Proof: finite étale `R`-algebras form a Galois category (pi1, `FEt`); use Mathlib's Galois objects. |
| B2 | **Induction.** `(B', H'') → (B', H)` for `H'' ≤ H` sends `P` to `H ×^{H''} P`. The resulting morphism is `Φ`-bijective, so every semistable object has an admissible span to an object over a semistable Galois level. |
| B3 | **Universal objects.** For a pointed semistable Galois level `(Lv, t₀)` with `Z = |𝒯_s|` connected, `U_Lv = (Z̃ × Π)/π₁` is a covering (N1), where `Π` is the group of lifts of `H` to `Z̃`. It pro-represents `Φ` on objects over semistable Galois levels. |
| B4 | **Lepage's formula.** `andreGroup ≃ₜ* lim_{pointed semistable Galois} Π_Lv`. |
| B5 | **König.** Given the finite nonempty sets `S_Lv ⊆ Π_Lv` of §10.3 (they need W8′), `lim S_Lv ≠ ∅` (Mathlib `nonempty_sections_of_finite_cofiltered_system`). Any element of the limit translates `X₀` by `1`. |
| B6 | **X₀.** An explicit flat projective `O`-model of `E : y² + xy = x³ + a₄x + a₆` with `a₄, a₆ ∈ 𝔪²` (split multiplicative reduction of type `I_n`, `n ≥ 2`): the blow-up of the Weierstrass model at the node. Its special fibre is the strict transform together with the exceptional curve, meeting in two points, so it contains a cycle and carries a `ℤ`-covering. `X₀` need not be semistable; Theorem A transports `α` to it. |
| B6′ | **Ÿ** (`Andre/TateObjectDouble.lean`, [EtTh] §1; IUT wall step 2). For Tate data with an element `e` such that `2` and `c = x − e` are units of `R` (`DoubleData`; `e` = the `x`-coordinate of the `2`-torsion point `√q`, so `R[t]/(t² − c)` is the `2`-isogeny covering `E_{√q} → E_q` over `Spec R`; this needs `Spec R` to avoid `(e, ·)`), `Yddot` is the object with level `quadLevel` (`R[t]/(t² − c)`, **trivial** `H`), the Tate model of `X₀` (`j` through `Spec R`) and the same `ℤ`-covering of the special fibre. `deck₂ : ℤ × ℤ/2 →* Aut Ÿ` acts simply transitively on the fibre (`isDeckTorsor₂`), giving `character₂ : temperedPi1 → ℤ × ℤ/2` and `piYddot = ker character₂` (open, normal, the stabilizer of the base point). `proj : Ÿ ⟶ X₀`, `character_eq_fst` (`χ_Y = pr₁ ∘ χ_Ÿ`), `piYddot_le_ker_character` (`Π_Ÿ ≤ Π_Y`), `relIndex_le_two`, and `relIndex_eq_two` given an element of `Π_Y` acting on `X'` by the involution; **`relIndex_eq_two_of_galois`**: index `2` as soon as some element of the decomposition group of `V` moves `√c` (`galoisToTempered`: Galois elements lie in `Π_Y`, `character_galois`, and act on `Ÿ` by `(0, 1)`, `character₂_galois`), i.e. when `X'` is not split at `V`. [L] |

#### 10.3.2 What is required of `j`, and transfer to the IUT orbicurves

**`j`.** A level with a model (`Level`, §3.2) requires only three things of `j : Spec B ⟶ 𝒯`: it
is a morphism, it lies over `Spec O` (`j_toSpec`), and it is `H`-equivariant (`ρ_j`). It does not
need to be an open immersion or schematically dense. This is intended (§3.2): each such datum
defines a genuine tempered covering, and Theorem A shows that the extra models do not change
`Aut Φ`. So `TateObject.X₀` is a legitimate object, and its character
`temperedPi1 →* ℤ` is well defined and continuous as it stands. Open immersion or density is used
only in two places: for the semistable models of Theorem A (supplied by W10.Strong), and to get
equivariance of model maps automatically
(`LevelHom.isEquivariant_of_isSchemeTheoreticallyDominant`). For the Tate model it is not needed.
Its generic fibre is still identified with `E` via `[x:y:z] ↦ [x:y:πz]`.

**Transfer to `[Y/A]`**, where `Y = E_q ∖ (E[ℓ]+M)` and `A = M` or `M ⋊ {±1}`.
`TateOrbicurve.character` is the character for `A = 1`, i.e. on `temperedPi1(Y)`. For the
orbifold `[Y/A]`:

* (T1) **Restriction to the scheme cover.** The functor `Res : TempObj(R, A) ⥤ TempObj(R, 1)`
  forgets the `A`-part. A level `(B, H)` goes to `(B, H⁰)`, with the same model and `ρ|_{H⁰}`,
  and covering spaces are restricted to `H⁰`. The fibre functor is unchanged, since
  `Φ = (F × P)/H⁰` in both categories. Restriction along `Res` (A2) gives a continuous
  homomorphism `temperedPi1(Y) → temperedPi1([Y/A])`.
* (T2) **Induction.** The functor `Ind : TempObj(R, 1) ⥤ TempObj(R, A)` sends
  `(B, H⁰, 𝒯, P)` to the induced level `(∏_{a∈A} B^{(a)}, H⁰ ≀ A)`, with model `∐_a 𝒯` and
  covering `∐_a P`. For finite `A` the model is again projective (a disjoint union of `|A|`
  copies, embedded in one `ℙ^N` by Segre plus a coordinate shift). There are natural bijections
  `Φ(Ind X) ≅ A × Φ(X)`.
* (T3) **Open finite-index image.** Using T1 and T2, `temperedPi1(Y) → temperedPi1([Y/A])` is
  injective with open image of index `|A|`: the image is the stabiliser of the base component
  of `Φ(Ind 1)`. This is the tempered analogue of `π₁(Y) ⊴ π₁([Y/A])` with quotient `A`.
* (T4) **Non-degeneracy for `[Y/A]`.** Theorem B for `A = 1` gives a continuous surjection
  `χ : temperedPi1(Y) ↠ ℤ`. The group `U = temperedPi1(Y)` is an open subgroup of finite index in
  `Γ = temperedPi1([Y/A])`. Its normal core `N` is again open of finite index, so
  `χ(N) = kℤ` with `k ≥ 1`. Hence `Γ` has the infinite discrete quotient `Γ ↠ Γ/ker(χ|_N)`, and
  it is not profinite. This is the non-degeneracy that IUT uses. A surjection `Γ ↠ ℤ` itself is
  not needed; if wanted, it would come from the transfer map.

**The Tate curve over `K_v`.** A Tate curve `E_q` with `v(q) ≥ 1` over a complete DVR has a
Weierstrass equation `y² + xy = x³ + a₄(q)x + a₆(q)` with `a₄, a₆ ∈ q·O`. `TateModel` needs
`a₄, a₆ ∈ π²O`, which holds when `v(q) ≥ 2`. For `v(q) = 1`, pass first to the ramified
quadratic extension. This is a finite étale cover of `Y ⊗ K_v`, so it is covered by T3 or T4 in
the form "finite étale covers induce open finite-index maps". IUT's Tate curves have `v(q)` as
large as needed (they are `ℓ`-th power cusps), so `v(q) ≥ 2` holds as is.

**Status of T1–T4.**
* T1 is **[L]** (`Andre/Transfer.lean`: `resFunctor`, `resFibreIso`, `restrictHom`,
  `continuous_restrictHom`).
* The general T4 group lemma is **[L]** (`exists_open_normal_infinite_quotient`).
* Non-degeneracy for `[Y/A]` is **[L]**, conditional only on surjectivity of the `A = 1` character
  (Theorem B). It is `TateOrbicurve.nondegenerate_of_character` in `Andre/TransferTate.lean`, and
  bypasses T2/T3. The induced object `indObj` is taken over the `A`-torsor level `(R^A, A)`,
  reusing the Tate model and covering of `X₀`. The stabiliser of finitely many of its fibre
  points is an open normal subgroup with infinite quotient.
* T2/T3 are open and are not needed for non-degeneracy: a general induction functor would need a
  `ModelCode` for `∐_{a ∈ A} 𝒯` inside a single `ℙ^N`.

#### 10.3.3 Theorem B in Lean: the formal reduction (K1–K3)

Because of the transfer (§10.3.2) it suffices to treat `A` trivial (`[Subsingleton A]`). Write
`C = TempObj O R A` and `Φ = tempFibre`.

* **K1 (formal; Galois objects).** Let `𝒢` be a class of objects with three properties:
  - Galois: `Aut G` acts simply transitively on `Φ G`;
  - pointwise domination: for finitely many `(X_k, x_k)` there are `G ∈ 𝒢`, `g ∈ Φ G` and morphisms
    `f_k : G ⟶ X_k` with `Φ f_k g = x_k`;
  - rigidity: two morphisms `G ⟶ X` that agree on one fibre element are equal.

  Then automorphisms of `Φ` correspond to compatible families `(γ_{(G,g)})` with
  `γ_{(G,g)} ∈ Φ G`, indexed by the cofiltered category of pointed objects of `𝒢`. Concretely:
  every compatible family defines `α ∈ Aut Φ` with `α_G(g) = γ_{(G,g)}`.
  File: `FibreFunctor/GaloisLimit.lean`.
* **K2 (formal; König).** If `S_{(G,g)} ⊆ Φ G` are finite and nonempty and are mapped into each
  other by pointed morphisms, a compatible family through them exists. This is Mathlib's
  `nonempty_sections_of_finite_cofiltered_system`, applied after `Small`/`ULift`
  bookkeeping.
* **K3 (geometry; the Galois objects).**
  - For a pointed semistable level `(Lv, t₀)` with Galois level (`H⁰` simply transitive on
    `F_L`) and connected special fibre, `U_Lv = (Z̃ × Π)/π₁(Z)` is a Galois object. Here `Z̃` is
    the universal covering from N1 and `Π` is the group of lifts of `H` to `Z̃`.
  - The objects `U_Lv` dominate pointwise. This uses the Galois closure of levels, semistable
    base change from W10, and lifting through `Z̃`.
  - File: `Andre/GaloisObject.lean`.
* **B5** combines K2 with `S_{(G,g)} := {γ : Φ f(γ) = δ(1)·x₀ and Y-length(γ) ≤ ℓ(Tate loop)}`.
  Finiteness, the maps `S → S` and nonemptiness come from W8′. Then
  `deckCharacter(α) = 1`.

#### 10.4 Base fields

W10 is stated for **complete** discretely valued `K` of characteristic `0`
(`[IsAdicComplete (maximalIdeal O) O]`, since the unique extension of valuations used in the
descent step W9 needs completeness). So Theorem A, the identification with André's group, holds
for complete base fields such as IUT's `K_v`. For a henselian `K` that is not complete, the
tempered group is still defined, but it is not identified with André's group.

#### 10.3.4 B5 re-planned: only targeted statements

The geometric input is **`Statement.HarmonicGeneral`**, which is targeted. It concerns any
`ψ : c ⟶ c'` over `O` between split semistable models that is finite on generic fibres. For each
node `x'` of thickness `n'`:

* (H1) a crossing walk exists from every non-contracted component over a branch, with
  `Σ dᵢnᵢ = n'`;
* (H2) every crossing walk has `Σ dᵢnᵢ ≤ n'`;
* (H3) a node that does not map to a node maps to a smooth point of a single component.

B5 does not use `Statement.Modification` (an untargeted draft). `Statement.Simultaneous` alone is
not enough. The index system of K1 contains Galois objects over all split semistable models of
each level, so its model maps are arbitrary, and they need not factor through a semistable model.
Simultaneous only produces new models for a tower.

**Length.** Let `U` be a Galois object over the split semistable level `Lv` with model `c`. For
`γ ∈ Φ U`, let `e(γ)` be the deck element in `Π` taking the base point to `γ`. Its length is
`len(γ) := Σ dᵢnᵢ` (the `d`'s are degrees over `Y`) over the nodes crossed by the reduced edge path
in the universal cover of the dual graph from `z̃₀` to `e(γ) z̃₀`.

* **Finite:** for each bound `L`, only finitely many `γ` have length at most `L`. The dual graph is
  finite, lengths are positive, and the fibres of `Π → H` are deck orbits.
* **Non-increasing:** `len(Φ f γ) ≤ len(γ)` along pointed morphisms, by (H2) and (H3).
* **Lifts:** the Tate loop lifts with `len = ℓ₀`, by (H1).

Then `S_p := {γ : Φ f_p γ = δ(1)·x₀, len γ ≤ ℓ₀}` is finite, nonempty, and preserved by pointed
morphisms, and K2 gives `α` with `deckCharacter α = 1`.

#### 10.5 Status of Theorem A

**[L], unconditional (2026-10-09).** `andreEquiv' (V hV) [IsDomain R] [PerfectField κ_O] (hp) (hR)`
(`Andre/TheoremAFinal.lean`) is `andreEquiv` with `hW := SemistableReduction.Statement.strongA`
(W10 proved, §9.12); standard axioms only. The conditional form: `andreEquiv (V hV) (hW : Statement.StrongA) [IsDomain R] [PerfectField κ_O] (hp : ∃ p, p.Prime ∧ (p : O) ∈ 𝔪_O) (hR : ringKrullDim R = 1) :
temperedPi1 O R A V hV ≃ₜ* andreGroup O R A V hV` is in `Andre/Refinement.lean`. It uses
`andreInput` with base-change refinements, together with `pullback_input`. The standing
hypotheses are:

* `CharZero K` and `IsDiscreteValuationRing O`, mixed characteristic `(p : O) ∈ 𝔪_O` (W7 is proved
  for residue characteristic `p > 0`), perfect residue field (W10 descent), and `R` a domain (StrongA is false otherwise);
* `IsAdicComplete (maximalIdeal O) O`;
* `Algebra.Smooth K R`;
* `SMulCommClass A K R` and `Finite A`;
* `IsAlgClosed Ω`.

`#print axioms` gives only `propext`, `Classical.choice`, `Quot.sound`.

#### 10.3.5 Domination re-planned (Galois objects over levels with trivial `H`)

The first Galois class did not work (`Andre/GaloisClass.lean`, branch `wp-andre-d`): Galois
levels in the sense "`H⁰` acts simply transitively" fail (dom). An object `X` over `(B, 1)` with
`deg B ≥ 2` receives no morphism from an object over a level whose `H⁰` acts transitively
(`comp_eq_of_subsingleton`). The reason is that morphisms of levels must intertwine the groups.

**New Galois class.** We stay in the scheme case `A = 1`. Take objects over levels `(B*, H = 1)`,
where:

* `B*` is a connected Galois finite étale `R`-algebra;
* the model `c` carries an action of `G = Aut_R(B*)` over `O`, and `j` is `G`-equivariant and
  scheme-theoretically dominant;
* `c` is semistable and its special fibre `Z` is connected;
* the covering is `P = Z̃`, the universal covering from N1.

The automorphisms are **level automorphisms** `(f = σ ∈ G, r = id_1)`, combined with the model
action `ρ(σ)` and a lift of `ρ_s(σ)` to `Z̃`. Together they form the group `Π` (as in K3, with
`G` in place of `H`), and `Φ(U) = {(t, p)}` is a `Π`-torsor.

* **Rigidity.** If two morphisms out of `U` agree at one fibre point, then their `f`'s agree
  (`B*` connected, `algHom_eq_of_comp_eq`). Their model maps agree because `j` is dominant, and
  their covering maps agree by lift uniqueness. So rigidity holds on the nose.
* **Domination.** Let `X` be over `(B, H)`. A level morphism `(B*, 1) → (B, H)` only needs an
  `R`-algebra map `B → B*`; equivariance is vacuous because the source group is trivial. The
  covering map is a lift through `P_X`, using the universal property of `Z̃`. Finitely many
  points are handled by `isDominating_of_forall_exists`.
* **Models.** Apply W10.Strong to `B*` with `G = Aut_R(B*)`. It acts `K`-linearly only if `B*` is
  geometrically connected over `K`; in general `G` acts semilinearly over the constant field
  `K'' = B*^{...} ∩ K̄`. So:
  1. Replace `B*` by a Galois closure containing the Galois extension `K'` that W10 produces.
     Concretely, take `B* := ` a connected component of `K' ⊗_K B*`, Galois over `R`.
  2. Take as model the **closure of that component** in the W10 model. Distinct generic
     components have disjoint closures, because the local rings `O[u,v]/(uv − ϖⁿ)` and `O[u]`
     are domains. So the closure is open and closed in `c`, and it is again a semistable
     `ModelCode` (cut out by an idempotent ideal sheaf).
  3. **Connected special fibre.** This is Zariski connectedness for normal proper models. It is
     requested from the W-chain as an output clause of `Statement.Strong`: *the special fibre
     of `c` has at most as many connected components as `Spec (K' ⊗_K B)`*.

**Update (x-line).** `StrongComponent` now takes a finite x-line `x ∈ R`, i.e. a finite map
`K[x] → R`. So Theorem A carries the hypothesis
`hxR : ∃ x : R, (Polynomial.aeval (R := K) x).toRingHom.Finite`. It follows from Noether
normalization (Mathlib `exists_finite_inj_algHom_of_fg`) once one knows that the number of
variables equals `ringKrullDim R = 1`. This is now proved as `exists_finite_aeval` (`Setup/NoetherLine.lean`), so `hxR` is discharged.

#### 10.3.6 B5 in Lean: the plan

Status: K1 and K2 (`GaloisLimit`) are done, as are `galClass₂` with gal, rig and dom
(`galoisLimitData₂`, from `StrongComponent`) and `exists_finite_aeval`.

1. **Fixed base model.** Fix the x-line `x` from `exists_finite_aeval`. Apply `StrongComponent`
   to `B = R` with `c₀ = ` the Tate model of `X₀` (`Andre/TateModel.lean`). This gives a W-model
   `𝒴` of `Y` over some `O₀'`, together with a map `𝒴 → 𝒯_Tate`.
2. **Model predicate.** Set `M c := (c is a W-model on x) ∧ (c has a map to 𝒴 compatible with
   the generic points)`. Restrict to `galClass₂ M`. Domination with `M` comes from `dom_core`,
   adding `𝒴` to the list of `c₀` and threading the `IsWModel` conjunct of `StrongComponent`.
   Morphisms between members commute with the maps to `𝒴`, because `j` is dominant.
3. **Y-length.** For a member `U` with model `c₁` over `O''`, an edge (node) `x` of `Z(c₁)` has
   `len_Y(x) = d_{x/𝒴} · n_x / e(O''/O)`. Here `d_{x/𝒴}` is the local degree of `c₁ → 𝒴`
   (`HarmonicW`, `HasLocalDegree`). For `γ ∈ Φ U` with `γ = (t, p)` and base point `(t₀, p₀)`,
   set `len(γ) := ` the length of the reduced edge path from `p₀` to `p` in the universal cover
   `Z̃` (a tree).
   * **Finite:** for every bound, only finitely many `γ` have bounded length (`Z̃` is locally
     finite and lengths are positive).
   * **Monotone:** `len(Φ f γ) ≤ len γ` along morphisms `f` of the index, by (H2)/(H3) of
     `HarmonicW` for `c₁ → c₁'` and multiplicativity of local degrees over `𝒴`.
4. **The Tate loop.**
   * Pull `X₀` back to the level of `𝒴` (cartesian, Φ-bijective; `Andre/Pullback.lean`). Its
     ℤ-covering corresponds to `π₁(Z(𝒴)) → ℤ`.
   * A loop of `Z(𝒴)` mapping to the generator needs `π₁(Z(𝒴)) → π₁(Z(𝒯_Tate)) = ℤ` to be
     surjective. This holds if `ψ_s : Z(𝒴) → Z(𝒯_Tate)` is surjective with connected fibres
     (Zariski, since `𝒯_Tate` is normal). **Possibly missing geometric input;** if so, it is to be
     requested as a targeted clause.
   * `ℓ₀` is the `Y`-length of that loop. Path lifting via (H1) in each member gives nonempty
     `S_p := {γ : Φ f_p γ = δ(1)·x₀, len γ ≤ ℓ₀}`. The index is restricted to the cofinal pointed
     objects over `(X₀, x₀)`.
5. **K2** gives `α`, with `deckCharacter α = 1`.

**Status (branch `wp-andre-b5b`).** Items 2–4 are proved from `Statement.HarmonicX` (targeted)
and the named local input `Statement.NodeOfTwoComponents` (`SemistableReduction/TwoComponents.lean`:
a point on two components of the special fibre of a semistable model is a node):
`Topology/CoverLength.lean` (tree lengths `tlen` with near endpoints; finiteness; connectivity;
monotonicity along maps of tree coverings with harmonic weights, `tlen_map_le`, including the
shortening of crossing walks to walks with distinct nodes and no backtracking),
`Topology/UniversalLength.lean` (closed maps of curves: components contracted or mapped onto
components), `Andre/FracMap.lean` (level maps are injective; finite extension of function
fields), `Andre/WData.lean` (bundled `Level.IsW`; model maps are x-harmonic, `WData.isHarmonicX`),
`Andre/WHarmonicWeight.lean` (components of `Lv.Z` vs the dual graph; x-length weights are
harmonic, `WData.isHarmonicWeight`), `Andre/LengthW.lean` (`lenW`, `lenW_self`,
`finite_lenW_le`, `lenW_map_le`), `Andre/TheoremBW.lean` (`exists_character_eq_of_lenW`,
`nondegenerate_of_lenW`, `exists_character_eq_of_lenW_lift`). Lengths are `ℝ≥0∞`-valued
(`exists_deckCharacter_eq_of_length'`). **Remaining (item 4, Tate loop):** the lifting property
`hlift` (fibre elements lift along pointed morphisms of members without increasing `lenW`, from
(X1) by path lifting in the trees, plus surjectivity of level maps on geometric points) and the
base loop `hbase` (one pointed member over `(X₀, x₀)` has a fibre element over `δ(n) x₀`); the
reduction of the loop to these is `exists_loop_of_lift`.

#### 10.3.7 B5 status after the length construction: the Tate loop is blocked as designed

`lenW` measures tree distance from the base point's vertex `vtx(g)` (`Andre/LengthW.lean`). It
is monotone and has finite sublevel sets, but the loop hypotheses fail:

* **`hlift` is false.** Blow up a member at `sp(t₀)`. The base point then specialises onto a
  contracted component, and every lift of a length-0 element has length at least `μ > 0`.
* **`hloop` (a uniform bound `ℓ₀`) fails.** Refine with Gauss points centred at `x(t₀)` with
  radii tending to 0. Elements over `δ(n)·x₀` then need length about `2·log(r₀/r_k)`, which is
  unbounded.

The base point is a type-I point, and its retraction to the skeleton moves under refinement.

* **`hbase`.** A surjective map with finitely many components per fibre does not force a
  nonzero stabiliser. Example: a chain of two `P¹`'s mapping onto a 2-gon. What is needed is
  harmonicity of positive degree of the map onto the Tate `n`-gon, so that `H₁` maps with finite
  index.

**Options.**
1. **Core-anchored length.** Use `len_p(πg) = d(a_p, π a_p)` with `a_p = proj_{Core_p} vtx(g)`.
   It has finite sublevel sets. Monotonicity can fail where hanging trees of `p` map into
   `Core_q`; the error is `2·d(a_q, proj b)`. This needs an extra argument (e.g. `p` refined so
   that hanging trees are contracted over `q`) or a different anchor.
2. **Translation length on the axis.** Use `S_p = {πg : π ↦ δ(1), τ(π) ≤ ℓ₀, axis(π) passes
   within D of a_p}`. Finiteness and maps need the same anchor compatibility.
3. **Make the Tate level a W-level** on the chosen x-line, together with harmonicity of
   positive degree onto it. This gives `hbase`, and `X₀` becomes a member.

**Decision (coordinator).** Theorem B is **parked**. No merged theorem claims it.
`nondegenerate_of_length` / `nondegenerate_of_lenW` are formal reductions with hypotheses that
are not satisfiable as designed, as recorded in their docstrings. The genuineness of the
tempered group rests on Theorem A (`andreEquiv`, modulo the targeted `StrongComponent`);
non-degeneracy of André's group is a known fact in the literature.

#### 10.3.8 Theorem B restarted: the height-corrected length (design)

**Decision (coordinator, 2026-10-07).** Theorem B is **resumed** on `wp-andre-b` with this design.
`StrongComponent` (as `StrongA` + component clause) and `HarmonicX` are **targeted for Theorem B
only**. `StrongA`/Theorem A keep priority; the meaning of `StrongA` is unchanged, and the
strengthened W10 must keep implying `StrongA`. The deliverable is first Theorem B and IUT
non-degeneracy with hypotheses `StrongComponent` and `HarmonicX`, then the discharge of both.

**Status of the candidate inputs (2026-10-07, `origin/wp-tempered`).** Only `Statement.StrongA` is
targeted. `Statement`, `Strong`, `Simultaneous`, `StrongComponent`, `HarmonicGeneral`,
`HarmonicW` and `HarmonicX` are untargeted (§9.7). `HarmonicX` has a proved valuative core
(XL0–XL2 interior, XL6 partial, XL7) and about 3–3.5k lines remaining (§9.7, rows XL3–XL10).
The W10 component clause (`IsUnfolded` output, O3) was dropped together with `StrongComponent`.
`Statement.NodeOfTwoComponents` is **proved** (`nodeOfTwoComponents`). `HarmonicGeneral` (arbitrary
semistable models) needs étale-local positions and is the most expensive of all.

**Why no route works from `StrongA` alone.** Every route needs **path lifting with lengths** for the
model maps between members of the Galois class: a fibre element over `δ(1)·x₀` is produced by
lifting a loop, and König needs a quantity that is finite, monotone and uniformly bounded on
those lifts. `StrongA` produces semistable models with no metric or harmonic information. For its
arbitrary models, lifting is `HarmonicGeneral`, the most expensive input. The cheapest correct
input is `HarmonicX` on unfolded W-models, which in turn needs W10 to output unfolded W-models
(`StrongComponent`). Model-independence of the stage groups `Π_Lv` (option 3) only removes the
model index. It does not supply finite sets: those still need lengths, and the lengths need
harmonicity.

**The flaw of §10.3.7 is the uniform bound, not the anchor.** In Berkovich terms, let `x_T` be
the retraction of the lifted base point to the skeleton, `Q_T(π) = d(x_T, π x_T)` (the metric
pulled back from `Y`), and `h_T = d(image of x_T, Σ_Y)`, the *height* of the anchor. For
`f : T' → T`, write `e = d(f x_{T'}, x_T)`. Then for `χ(π) ≠ 0`:

* the geodesic `[x', πx']` must leave the hanging tree at `x_T` and re-enter at `fπ x_T`, so
  `Q_T(fπ) ≤ Q_{T'}(π) − 2e`;
* the triangle inequality gives `h_{T'} ≤ h_T + e`.

Hence `D_T(π) := Q_T(π) − 2 h_T` is **monotone**. It has finite sublevel sets for each fixed `T`.
It is `≤ ℓ₀` on some `π` with `χ(π) = 1`: go up to `Σ_Y` (cost `h_T`), lift the Tate loop
(`ℓ₀`), and come back down to the translate of the anchor (`h_T`). The design of §10.3.6 used
`Q_T` with a uniform bound, which is false (§10.3.7). The corrected sets are
`S_p = {γ over δ(1)x₀ : D_p(γ) ≤ ℓ₀}`.

**Combinatorial form (on members, no Berkovich spaces).**

* *Members.* Members are as in `galClassW`: Galois objects over levels `(B*, 1)` whose models are
  unfolded W-models on a fixed finite x-line. In addition each member's model maps to a fixed
  W-model `𝒴` of `Y` (model predicate; domination adds `𝒴` to the list `c₀` of `StrongComponent`;
  the maps are unique by dominance of `j`).
* *Length data.* `Q` is `tlen` with the x-length weights (`lenW`). Let `N_p` be the set of
  component vertices of the tree whose component is **not contracted** over `𝒴`. For a near vertex
  `b` of the anchor, `d(b) := tlen(b, N_p)`.
* *Corrected length.* `D_p(γ) := min_{b near a, b' near πa} [tlen(b, πb') − d(b) − d(b')]`. Taking
  the minimum over the near vertices of a node anchor makes the inequalities exact; with a single
  "near" convention there is an error of the node's weight.
* *(mono)* `D_q(fγ) ≤ D_p(γ)` for `χ(γ) ≠ 0`. Cut an optimal walk at its first and last component
  that is not contracted into `c_q` (initial and final costs `e₁`, `e₃`). The image of the middle
  part has cost at most `tlen − e₁ − e₃` (X2/X3, `exists_walk_img`). Then `d_p ≤ e₁ + d_q` and
  `d_p ≤ e₃ + d_q`, by lifting the optimal `q`-walk to `N_q` (X1, equal sums; a lift of a
  vertex of `N_q` lies in `N_p`). If the walk contains no non-contracted component, then
  `fπ` fixes the anchor and `χ = 0`.
* *(fin)* `finite_lenW_le` with the bound `ℓ₀ + 2 max d`.
* *(ne)* Let `n ∈ N_p` be a vertex at distance `d(b)`, over the component `w` of `𝒴`. Lift
  (X1, member → `𝒴`) a fixed closed walk `C_w` of `Z(𝒴)` at `w` whose image in `Z(𝒯_Tate)` is the
  generator. It ends at `n'` over `w`, at cost `ℓ(C_w)`. By G-transitivity (below), `n' = σ n`
  in `Z`, and some `π ∈ Aut U_p` over `σ` has `π ñ = ñ'`. Then `χ(π) = 1`, and
  `D_p(π) ≤ ℓ₀ := max_w ℓ(C_w)`.

**New inputs.**

| # | Input | Status / owner | Size |
|---|---|---|---|
| I1 | `Statement.StrongComponent` (unfolded W-model members on a finite x-line, connected special fibre, equivariance, domination); to be restated as `StrongA` + a separate component clause under `StrongA`'s hypotheses (mixed characteristic, perfect residue field, domain) | **targeted for Theorem B** (2026-10-07, coordinator); owner: Theorem B agent | ≈ 5–7k beyond `StrongA` (estimate, see below) |
| I2 | `Statement.HarmonicX` (X0–X3), for member → member and member → `𝒴` | **targeted for Theorem B** (2026-10-07, coordinator); owner: Theorem B agent | ≈ 3–3.5k (W-chain estimate) |
| I3 | `NodeOfTwoComponents` | **proved** | — |
| I4 | **G-transitivity**: `Aut_R(B*)` acts transitively on the components of a member's model over a given component of `𝒴`. The DVRs at generic points restrict to the same DVR of `K(Y)`; Galois acts transitively on primes of the integral closure (Mathlib `Algebra.IsInvariant.exists_smul_of_under_eq`); centres move with the model action | provable here | ≈ 1k |
| I5 | **The base loop** `C_w` in `Z(𝒴)`. `𝒴` comes from `StrongComponent` for `B = R`, `G = ⟨[-1]⟩`, `c₀ = 𝒯_Tate`. `Z(𝒴)` is connected; the component over each of the two Tate components is unique (I4 with trivial group); contracted chains meeting `v₁, v₂` map to a single node, so connectedness gives a crossing over one node. `[-1] : (x, y) ↦ (x, −y−x)` (linear on `ℙ²`) preserves `𝒯` and swaps its two nodes, and dominance makes `dom` equivariant, so there is a crossing over the other node as well. No Zariski connectedness is needed | provable here | ≈ 1.5k |
| I6 | tree combinatorics: the split image lemma, walk lifting from X1, π-lifts of `σ` in `Aut U_p` | provable here | ≈ 1.5k |
| I7 | assembly: the class with maps to `𝒴`, `D_p`, K2 (`exists_deckCharacter_eq_of_sets`), IUT statement via `nondegenerate_of_character_ne_one` | provable here | ≈ 1k |

**Final statement (target).** `exists_surjective_temperedPi1_int` and
`TateOrbicurve.nondegenerate` take hypotheses `StrongComponent` and `HarmonicX` (and nothing
else, assuming `[-1]` acts on `R`). They do **not** reach "only `StrongA`": that would require
`HarmonicGeneral` for `StrongA`'s arbitrary models, which is more expensive than I1 + I2.
`StrongComponent → StrongA` is proved, so Theorem A is unaffected.

**`StrongComponent − StrongA` (the extra W10 output for Theorem B).** Theorem B (via
`dom_midW`) uses only these extra outputs: `topologicalKrullDim ≤ 1` of the special fibre, and the
component clause for a primitive idempotent `ε`:

* a clopen sub-model `c₁ ⊆ c` (closure of the generic component) that is split, semistable and
  without loops;
* `j₁` dominant;
* the stabiliser of `ε` acting on `c₁`;
* **connected special fibre** of `c₁`;
* `c₁'` an **unfolded W-model** on the given finite x-line.

It does not use split/no loops of `c` itself, `IsOpenImmersion j`, or the fibre clause. Plan:
state `Statement.StrongComponentA` with **exactly the inputs of `StrongA`** (mixed
characteristic, perfect residue field, `IsDomain R`, `G` acting on `R`) plus the x-line input
`x : R` (`R` finite over `K[x]`). Its output is the `StrongA` output conjunction together with
`dim ≤ 1` and the component clause. Then `StrongComponentA → StrongA` is a projection,
`StrongComponent → StrongComponentA` by dropping clauses, and the lead's `StrongA` construction
(W-models from W7, descent W9) is reused verbatim. The present `StrongComponent` has no
mixed-characteristic hypothesis, so as stated it is out of reach of the W-chain (W7 is proved for
residue characteristic `p > 0`); Theorem B only needs it for IUT's `K_v`.

**Connected special fibres: `Statement.ZariskiConnected` (2026-10-09, approved interim).**
The component clause needs `ConnectedSpace (specialFibre c₁.toSpec)`. It is taken as the named,
targeted hypothesis `Statement.ZariskiConnected` (`SemistableReduction/ZariskiConnected.lean`):
a semistable projective model over `O'` (finite over a complete DVR, char 0) with integral
generic fibre (scheme-theoretically dominant `Spec L ⟶ c'` over `O'`) has a connected special
fibre. *Why true:* semistable ⇒ normal and flat; projective ⇒ proper; Stein factorization gives
`Γ(c', O)` finite over `O'` and inside `L`, a domain finite over the henselian `O'`, hence local,
so the special fibre is connected (Zariski). *Routes to discharge it:*
* (i) a tree version of G8 (`GaussFibre.no_split`): traces of Newton iterates on all charts of
  the tree model and a Liouville theorem for restricted functions on the tree, or induction over
  the tree via blow-downs `T → M_ρ` with a disc version of `no_split` for connected fibres.
  The single-vertex `no_split` does not suffice: in the coarse model the closures of the two
  halves of a splitting may meet over child directions, so the CRT idempotent need not exist.
  ≈ 3–5k, high risk.
* (ii) formal functions over the complete `O'` (Stein factorization): a Mathlib-level project,
  probably larger than (i).
* (iii) avoid it by working with connected components of special fibres of levels: a refactor
  of the tempered/Galois-object layer.

**Status of `StrongComponentA` (2026-10-09).**
* *Dimension clause:* proved, with no extra hypothesis. `ModelCode.topologicalKrullDim_le_one_of_iso`
  (`SemistableFibreDim.lean`) derives it from two existing clauses: `IsSemistable ϖ' c'` and
  `c.toSpec = e.hom ≫ c'.toSpec ≫ Spec φ`.
  * Semistable at `𝔭₀` ⇒ no chain `𝔭₂ < 𝔭₁ < 𝔭₀` of primes containing `ϖ`
    (`IsSemistableAt.not_chain`, `SemistableDim.lean`).
  * Proof: going down along the flat map `A → C`, then incomparability along the quasi-finite
    étale map `M → C`, then `dim M/(ϖ) ≤ 1` for `O[X]` and for the node. About 0.25k lines.
* *Integration:* `strongComponentA_body_of_data` / `_of_tree` (`W10ComponentData.lean`,
  `W10ComponentTree.lean`) give every clause of `StrongComponentA` with `K' = E`.
  * Connectedness comes from `Statement.ZariskiConnected`, transported along `eComp`.
  * Still open, as the hypothesis `hunf` over all component models of the tree: split nodes,
  no loops and the node clause of `IsUnfolded`. The W-model, convexity and reducedness parts
  of `IsUnfolded` are proved (`isWModelOf_projModelCode`, `GaussValTransfer.lean`).
* `Statement.HarmonicX` is proved (`SemistableReduction.harmonicX`). The crossing forms of
  Theorem B and of the IUT corollary no longer assume it.

**Status of `StrongComponentA`, continued (2026-10-09).**
* *(a), NoLoops and the node clause* (`NodeBranchVertex`, `NoLoopsBranches`, `EdgeNodeClause`,
  `ComponentUnfolded`).
  * Setting: at a node point whose germs are the normalized edge chart `O[t, c'/t]`, localized at
    a valuation `W` centred on its node (the edge case of G4′).
  * Going down along `nodeChart ⊆ normChart` gives branch valuations over both Gauss vertices of
    the edge. `nodeChart` is integrally closed (`isIntegrallyClosed_nodeChart`).
  * Their centres are generic points of two distinct components through the node. Maximality uses
    the dimension bound.
  * The germs from `K(X)` lie in both (distinct) Gauss rings.
* *Top level:* `Statement.strongComponentA_of` gives `StrongComponentA` from two inputs:
  `W10.TreeComponentsUnfolded` and `Statement.ZariskiConnected`. W7 and G4 are proved.
  * `W10.TreeComponentsUnfolded` is targeted: every semistable component model with the points of
    the normalized tree model is split, has no loops and is unfolded.
  * It is to follow from: G4′ (`TreeChartsSplit`, split nodes, the edge form of node points), plus
    `noLoops_isUnfolded_projModelCode`, plus `HasGeomIrreducibleComponents` (≈1.5k lines, decision
    pending).
* *Theorem B:* `TateOrbicurve.nondegenerate_of_unfolded` and
  `TateObject.exists_character_ne_one_of_unfolded` assume only these two inputs. `HarmonicX`,
  `CrossingX1` and `NodeOfTwoComponents` are proved.

**Status, end of 2026-10-09.**
* `W10.TreeComponentsUnfolded` is proved from `W10.TreeComponentsGeomIrred` (`W10.treeComponentsUnfolded_of`).
  The proof uses G4′ (`W10Route.treeChartsSplit`), `projModelCode_split_of_points`,
  `exists_routedEdge_of_isNodePt` and `noLoops_isUnfolded_projModelCode`.
* `TateOrbicurve.nondegenerate_of_geomIrred` (Theorem B for IUT) assumes exactly two targeted inputs:
  * `W10.TreeComponentsGeomIrred`: geometric irreducibility of the components. About 1.5k lines,
    via the DVR at the generic point, a vertex Gauss point and `linDisj_resE`. Not started; the
    decision is pending.
  * `Statement.ZariskiConnected`: the long-term route is the owner's decision.

**(β) applied: split nodes suffice (2026-10-09, approved).** Dry check: `IsSplit.2`
(`HasGeomIrreducibleComponents`) is never used. CrossingX1, HarmonicX and the node lemmas use only
`HasSplitNodes`, and nothing on the Andre side reads `.2`.
* *Generalised copies:* `Statement.CrossingX1S`, `Statement.HarmonicXS` and
  `Statement.StrongComponentAS` (`HasSplitNodes` in place of `IsSplit`). `crossingX1S` and
  `harmonicXS` are proved, and `crossingX1`, `harmonicX` and `strongComponentAS_of_strongComponentA`
  are derived from them. The originals are untouched.
* *In place* (Andre-internal structures, consumers only get stronger): `WData.split` and the
  `Level.IsW` field are now `HasSplitNodes`, and `galoisLimitDataW` takes `StrongComponentAS`.
  * The internal lemmas take `HarmonicXS` / `CrossingX1S`.
  * The public Theorem B forms (`exists_character_ne_one`, `nondegenerate`, the crossing forms)
    drop the `HarmonicX` hypothesis and take `StrongComponentAS`.
* *W10 chain:* it produces `StrongComponentAS` with only split nodes. `W10.treeComponentsUnfolded`
  is unconditional, `Statement.strongComponentAS_of hZ` holds, and
  `TateOrbicurve.nondegenerate_of_zariski` needs only `Statement.ZariskiConnected`.
  * `W10.TreeComponentsGeomIrred` is no longer needed.
  * The earlier `strongComponentA_of` (`IsSplit` output) is replaced by `strongComponentAS_of`.

**Plan: `v(q) = 1` by ramified quadratic base change (2026-10-09, owner's request).**
For `v(q) = 1` (in normal form `v(a₄), v(a₆) ≥ 1` with `v(a₆) = 1`), no `π ∈ 𝔪_O` has
`π² | a₄, a₆`. The special fibre of the minimal model is a 1-gon (a loop), so `NoLoops` fails and
the crossing argument does not apply. Over `K' = K(√ϖ)` (`e = 2`) we have `v'(q) = 2`, and
`π = √ϖ` is a good Tate presentation: `b₆` is a unit, so the special fibre is a 2-gon.
*How nondegeneracy reaches `K`.* `temperedPi1 O R A` is arithmetic: its levels are arbitrary
finite étale `R`-algebras over `K`.
* Route A (descent of groups). Restriction of scalars `TempObj O' (K' ⊗ R) A → TempObj O R A`
  identifies `temperedPi1` over `K'` with an open subgroup of finite index of the one over `K`
  (the stabiliser of an embedding `K' → Ω`).
  * Then nondegeneracy descends: take the normal core of the image of `N'`.
  * The cost is the comparison of the two Galois categories: an equivalence onto the slice over
    `Spec (K' ⊗ R)`, the fibre functors, and the surjectivity of the restriction map. Plus
    `geomOrbicurveRing` of the base-changed curve ≅ `K' ⊗ geomOrbicurveRing`. Estimated 3–4k,
    high risk.
* Route B (chosen). Run Theorem B in the category over `K` itself, with the Tate object
  `X₀` replaced by the restriction of scalars of the Tate object over `K'`:
  * the level `B = K' ⊗_K R` (finite étale over `R`, `H` acting through `A`);
  * the model is the Tate 2-gon model over `O'`, presented over `O` by the multi-theta base change
    (`baseChangeIsoFin`, as in the W10 assembly), with special fibre homeomorphic to that over `O'`;
  * the covering space is the `ℤ`-cover of the 2-gon, as now.
  The character, the induction to `A` (`InducedTate`) and the nondegeneracy argument stay in the
  `K`-category. No comparison of fundamental groups is needed.
  * B1. The extension (≈0.3k): `K' = K[X]/(X² - ϖ)` is a field (Eisenstein). `O'` is its
    valuation ring over `O`, a complete DVR with uniformizer `√ϖ`, `O' ∩ K = O`. Reuse
    `W10Apply.OE` and `W10Gal` (normed structure, DVR, generators θ of `O'` over `O`).
  * B2. The Tate data over `K'` (≈0.1k): `a₄ = (√ϖ)² u₄`, `a₆ = (√ϖ)² ε`, `b₆ = ε` a unit,
    with `x, y ∈ K' ⊗ R`.
  * B3. Generalise `TateObject.Data` (≈1.5–2.5k, the bulk). The Tate data may live over a finite
    extension `(K', O')` and in a level `B` over `R`. `X₀` then has level `B` and the
    theta-presented model.
    * The Tate-model lemmas (`TateModel*`, `TateNode*`, `TateCrossing*`) are already generic in
      `(K, O)` and are applied at `(K', O')`.
    * The files that use `X₀` as an object over `O` (`TateObject`, `TateSurjective`, `TateLoop`,
      `TateG1`, `TateCrossing`, `TateThreeGon`, `TransferTate`, `NonzeroCharacter`,
      `TheoremBFinal`; ≈4k lines) need their model identifications transported along the
      theta isomorphism. `CrossingX1S` already allows a target over any `O₂`.
  * *The level needs `H = {1, σ}` (early check, 2026-10-09).*
    * With `B = K' ⊗ R` and `H = 1`, `Hom_R(B, Ω) = {t₁, t₂}` (the two embeddings of `K'`). The
      fibre would be `{t₁, t₂} × P_ȳ`, on which the deck group `ℤ` is not transitive, so no
      character.
    * Take `H = {1, σ}` (`σ ⊗ 1`, over the trivial `A`), so that `H⁰ = H`. The fibre is
      `({t₁, t₂} × P_ȳ)/⟨σ⟩ ≅ P_ȳ`, since `σ` swaps `t₁` and `t₂`; this is a `ℤ`-torsor again.
    * `ρ(σ)` is the semilinear involution `(X₀:X₁:X₂) ↦ (X₀:X₁:−X₂)`, `π ↦ −π`, of the model
      `X₁²X₂ + X₀X₁X₂ = πX₀³ + πb₄X₀X₂² + b₆X₂³` (every term changes sign; `b₄, b₆ ∈ K`).
      Through the theta presentation it is an `O`-automorphism.
    * On the special fibre, `C = {X₂ = 0}` is fixed pointwise, `E` is preserved and
      `p = [1:0:0]`, `q = [1:−1:0]` are fixed. So `σ` acts trivially on the dual 2-gon, lifts to
      the `ℤ`-cover commuting with the deck shifts, and the orientation (the `ℤ`-character) is
      preserved.
  * B4. The IUT corollary for every `E_q` (≈0.2k). `v(q) ≥ 2` uses the existing route; `v(q) = 1`
    uses B1–B3.
  * Total ≈2.2–3.2k, stop and report at 3k.

**Status of `v(q) = 1` (2026-10-09, route B as implemented; cap 5k).**
* The level is `B = R[t]/(t² - ϖ)` with `H = ⟨σ⟩` (`QuadraticLevel`), not `K' ⊗ R`.
* The model is the Tate model over `O'` presented over `O` (`modelR`, via `baseChangeIsoFin`).
* `ρ(σ)` is the semilinear involution of the projective `O'`-model (`TateRestrictSigma`).
* `X₀'`, its deck torsor and its character are in `TateRestrictObject`.
* *σ-invariance is proved, not assumed.*
  * `ρ(σ)` preserves `C, Cp, Cq` (`mem_imageι_ρ'_iff`).
  * Model maps from a member to `X₀'` agree up to `ρ(σ)` (`TateRestrict.modelUnique'`), from
    the dichotomy for maps `R[t]/(t² - ϖ) → B`, `B` connected
    (`QuadraticLevel.eq_or_eq_comp_σ_of_idem`).
  * Hence `tateNuG` and `HCWG` do not depend on the model map (`Pres.ModelUnique`).
  * The model map determines the level map (`TateRestrict.φf_eq_of_ψ_eq`).
* The middle layer is stated for any target `X₀` (`tateMapG`, `exists_character_eq_of_loopG`).
  The Tate-object forms are corollaries.
* The induction to `[Spec R / A]` (`TateRestrictInduced`) uses the level
  `(A → R[t]/(t² - ϖ), A × ⟨σ⟩)` and the generic transfer
  `exists_open_normal_infinite_quotient_of_ne_one_gen`.
* The geometric inputs for `X₀'` are proved: S1/G1 (`Pres.exists_image_eq_C_R`) and
  `HarmonicTateR` from `CrossingX1S` (`Pres.harmonicTateR_of_crossingX1`).
* IUT data: `IsTate1`, with `d` squarefree over `O'` derived from `Δ ≠ 0` (`TateRestrictOrbicurve`).

**Theorem B is complete (2026-10-09).** `TateOrbicurve.nondegenerate_of_normalForm`
(`Andre/TateRestrictIUT.lean`) covers every Tate curve in normal form `a₁ = 1`, `a₂ = a₃ = 0`,
`a₄ = ϖ^m u₄`, `a₆ = ϖ^m ε` (`ε` a unit, `m ≥ 1`):
* the hypotheses are only these data, `ϖ` a uniformizer, `1 ≤ ℓ`, `M` finite, `p ∈ 𝔪` prime and a
  perfect residue field;
* the conclusion is that `temperedPi1 [Y/A]` has an open normal subgroup with infinite quotient;
* `m = 1` goes through `nondegenerate_of_isTate1` (`X₀'`), and `m ≥ 2` through
  `nondegenerate_of_goodTate` (`X₀`).
* No hypotheses remain open: `ZariskiConnected`, `HarmonicX`, `CrossingX1`,
  `NodeOfTwoComponents` and `StrongComponentAS` are all proved.

**Invariant line (2026-10-09, approved).** `Statement.StrongComponentA` additionally assumes
`∀ g : G, g • x = x`: the W10 construction builds its models from a `G`-invariant line
(`W10Line.exists_invariant_line`) and the `G × Gal`-stability of the Gauss tree needs the line to
be invariant; for a non-invariant `x` there is no reason for a `G`-stable model to be a W-model on
`x`. The only consumer (`galoisLimitDataW`, `G` acting trivially on `R`) satisfies it, and the
projection to `StrongA` uses `exists_finite_aeval_invariant`.

Cost estimate beyond `StrongA` (high uncertainty):
* unfolded W-model output (W7 (c) node condition, transport of `IsWModelOf` through M9c) ≈ 1–1.5k;
* split and no loops after a further finite extension and refinement of the Gauss tree ≈ 0.5–1k;
* the clopen component sub-model (cut out by an idempotent, again a `ModelCode`) ≈ 1k;
* connectedness of the special fibre of the normal proper model of a geometrically connected
  component (Zariski connectedness; the hardest part) ≈ 2–4k.

Total ≈ 5–7k.

**Update (2026-10-08): route of §10.3.8 as implemented.**

* *I7 assembly* (`Andre/TheoremBH.lean`, `TateObject.exists_character_eq_of_hcw`) is proved. Its
  inputs are:
  * gal/dom/rig of `galClassW`; domination now comes from `StrongComponentA` (mixed
    characteristic, perfect residue field);
  * `HarmonicX` + `NodeOfTwoComponents`;
  * a pointed member `(Y₀, y₀)` over `(X₀, x₀)`;
  * `hfin` (the sets `HCW ≤ ℓ₀` are finite) and `hne` (a loop element exists in every member over
    `Y₀`).

  The sets are `S_p = {γ | ∃ a : G ⟶ X₀, a g = x₀, a γ = δ(d) x₀, HCW(g, γ) ≤ ℓ₀}` over the
  members admitting a map to `Y₀` (`GaloisLimit.overY`).
* *The base loop `C_w` and the base model `𝒴` are dropped.* `hne` for every `p` over
  `(Y₀, y₀)` comes from **one** loop element `γ₀` of `Y₀` (`a₀ γ₀ = δ(d) x₀`), by transport:
  1. Conjugate the automorphism `κ` of `Y₀` (`κ y₀ = γ₀`) by tree deck transformations `τ`.
     The character is unchanged, and the displacement at any component vertex is at most
     `ℓ₀ = max` over the finitely many component labels of `Y₀`.
  2. Lift the `Y₀`-walk via (X1).
  3. Realise the end by `π ∈ End(U_p)`, a σ-lift (`liftHom`, `exists_lift`, `hom_ext`). Here `σ`
     comes from I4 in **relative** form: `Aut_{B₀}(B)` is transitive on the components over a
     given component of `Y₀`.
* *Remaining geometric inputs:*
  * (G1) Some component of each member is not contracted over the Tate model `𝒯`.
  * (hbase) Some member `Y₀` has an element over `δ(d) x₀` with `d ≠ 0`, i.e. a winding
    crossing at both nodes of the Tate 2-gon. This uses the predecessor's `[-1]`-symmetry. The
    automorphism `[-1]` of `R = geomOrbicurveRing W ℓ M` is `⟨-1, 0⟩ ∈ affGroup W M true`
    (`Orbicurve/GeomStable.lean`), for every IUT orbicurve; `±1 ⊆ A` is not needed.
* **Non-degeneracy condition `T.x` transcendental (counterexample without it).**
  `TateObject.Data` allows constant data `x, y ∈ K` (a `K`-rational point of the Tate curve).
  Then:
  * `j : Spec R → 𝒯` factors through the closure of one point of the generic fibre;
  * every member's model map to `𝒯` sends its special fibre into the specialization of that
    point;
  * the covering maps to `X₀` land in a single sheet, so the deck character of every element of
    `temperedPi1` is trivial.

  Theorem B for `X₀` is therefore **false** for constant data. The final TateObject-level
  theorem carries the explicit named hypothesis `hx : Transcendental K T.x`. It is
  **discharged for the IUT data** `data hW hπ hπm ℓ M`, where `x` is the coordinate function
  (`TateOrbicurve.transcendental_data_x`, `Andre/TateOrbicurve.lean`). The IUT-level corollary
  will therefore carry no such hypothesis. G1 uses it, through the
  dominance of `j_𝒯` (`TateNormal.closure_range_toProj`).

**hbase via HarmonicTate (decision 2026-10-08).**

* *The old I5 (`[-1]`-symmetry) is unsound.* A crossing over `p` and one over `q` do not force a
  non-trivial winding. Counterexample (dual graph): components `a` (over `C`), `b` (over `E`),
  `c` (over `C`) with `a —p— b —q— c`, and the involution `ι` swapping `a ↔ c` and fixing `b`.
  * Both nodes are crossed and the configuration is `ι`-symmetric.
  * The dual graph is a tree, so every deck element has character `0`.

  Only harmonicity (positive degree onto the 2-gon) excludes it. **Do not revive I5.**
* *What forces winding:* crossing from **every** component. Suppose every component over `C`
  (resp. `E`) has, at each node `y' ∈ {p, q}`, a crossing chain to a component over the other
  branch: special points over `y'`, inner components contracted to `y'`. Then alternate the
  crossings `C →p→ E →q→ C →p→ …`. Finitely many components give a closed walk.

  Sheet calculus on `X₀ = ℤ`-cover:
  * a `p`-crossing keeps the sheet;
  * a `q`-crossing `E → C` lowers it by `1`.

  The closed walk lifts to a deck transformation of character `−(number of rounds) ≠ 0`.
* *`Statement.HarmonicTate`* (targeted, internal, owned by the Theorem B agent). It is (X1) for
  the model map `ψ : c → 𝒯` of a member over `X₀`, at the two nodes `p, q` of the Tate model,
  stated only for these members.

  **Proof (record of truth, via Zariski's main theorem):**
  1. Let `v` be a component over `C` and `z ∈ v` with `ψ(z) = p`.
  2. Let `Ñ` be the normalization of `𝒯` in `Frac B`, and `n ∈ Ñ` the image of `z`. The map
     `c → 𝒯` factors through `Ñ` because `c` is normal.
  3. `𝒯` is normal (`TateModelNormal`) and `Ñ` is a domain integral over `O_{𝒯,p}`, so
     going-down gives generalizations of `n` in the special fibre of `Ñ` over both `η_C` and
     `η_E`. These are components of `Ñ_s` through `n` over both branches.
  4. `c → Ñ` is proper and birational with normal target, so its fibre over `n` is connected
     (Zariski).
  5. That fibre is contained in `ψ⁻¹(p)`. It meets `v` and the strict transform of a component
     over `E`. Hence a chain of components contracted to `p` joins `v` to a component over `E`.

  *Degenerate check:* if some component is contracted to `p`, the chain simply passes through
  it, so the statement is unaffected. Zariski connectedness via coherent cohomology / formal
  functions is out of scope.
* *Lean route of record:* generalise the target of `HarmonicX` from "unfolded W-model on `x`" to
  "a normal model through which the W-models factor". Then `HarmonicX` and `HarmonicTate` come
  from one valuative W-chain argument (path lifting on skeleta). This is subject to a bounded
  feasibility check. Fallback: prove `HarmonicTate` directly by skeleton path lifting.

**`Statement.CrossingX1` (shared core of `HarmonicX` (X1) and `HarmonicTate`; approved 2026-10-08).**

* *Statement.*
  * `c` is an unfolded split semistable W-model without loops: the model of a member, the
    source.
  * `c'` is a normal projective `O₂`-model with generic point `j'`, and `y'` is a point of `c'`
    on two components `w₁' ≠ w₂'` such that the germ ring at `y'` is a `NodeGerm`
    (`MonomialUnique.lean`).
  * `ψ : c ⟶ c'` is compatible with the generic points.

  Conclusion: every component `v` of `c` with `ψ '' v = w₁'` has a walk crossing `y'` (special
  points over `y'`, inner components contracted to `y'`) to a component over `w₂'`.
* *Proof:* XL8 (lifting the monomial path of `y'` by tube degree, S5, applied to
  `L₁ / K₂'(u')`), XL2 (monomial points of a `NodeGerm`), and XL7. The x-line of the target is
  used only for lengths (XL3, XL6, XL9). Then:
  * `HarmonicX` (X1) is `CrossingX1` plus the length equality;
  * `HarmonicTate` is `CrossingX1` with `c' = 𝒯` and `y' ∈ {p, q}`.
* *`NodeGerm` at the nodes of `𝒯` (checked on paper).* Work in the chart `X₀ = 1` with
  `s = X₁/X₀` and `w = X₂/X₀`. There `F / X₀³ = w (s (1 + s) − b₆ w²) − π (1 + b₄ w²)`.
  * At `p = (s, w) = (0, 0)` take `u = w` and `v = (s(1 + s) − b₆ w²) / ((1 + b₄ w²) ε)`, where
    `π = ε ϖᵉ` and `ε ∈ Oˣ`. Then `u v = ϖᵉ` exactly, with `1 + b₄ w²` a unit at `p`.
  * The maximal ideal is `(ϖ, u, v)`, since `s ≡ v · unit mod (w, ϖ)`. The residue field is `k`,
    the fraction field is `TateField`, and it is algebraic over `K(u)`.
  * At `q = (−1, 0)` the same argument applies with `1 + s` and `s` exchanged.

**Reducible conic (`b₆ ∈ 𝔪`), recorded 2026-10-09.** `IsTate W π b₄ b₆` allows `b₆ ∈ 𝔪`.

* *Special fibre.* `E' = {G = 0}` reduces to the two lines `L₁ = {X₁ = 0} ∋ p` and
  `L₂ = {X₀ + X₁ = 0} ∋ q`. They meet at `r = [0 : 0 : 1]`. The special fibre of `𝒯` is the
  **3-gon** `C, L₁, L₂`, with nodes `p = C ∩ L₁`, `q = C ∩ L₂`, `r = L₁ ∩ L₂`.
* *What still holds.* G1 (surjectivity, a component over `C`) uses only `C` and holds as before.
  The `ℤ`-cover `X₀` (`Decomp` with `E = L₁ ∪ L₂`) is unchanged.
* *Winding argument, modified.* `Pres.HarmonicTate` (generalised) asks for two kinds of walk:
  * from every component over `C`, a crossing at `p` to a component mapped into `E` and not
    contracted;
  * from every such component, a walk to a component over `C` whose special points avoid `p`
    (through `r`, then `q`).

  A crossing at `r` keeps the sheet (`r ∉ Cp ∪ Cq`), so the pigeonhole/sheet argument
  (`exists_sheet_ne`) is unchanged.
* *`NodeGerm` at `r`.* In the chart `X₂ = 1` (`a = X₀/X₂`, `b = X₁/X₂`) the equation is
  `b(a + b) − b₆ = π a (a² + b₄)`. With `U = b − π b₄` and `W = a + b + π b₄` this becomes
  `U W = c + π a³`, where `c = b₆ − π² b₄²`.
  * So the local ring at `r` is an ordinary double point: its maximal ideal is `(ϖ, U, W)`, its
    residue field is `k`, `U W ∈ (ϖ)`, and it is normal (`TateModelNormal`).
  * It is **not** an exact node in these coordinates.
  * The exact Zariski-local node `u v = ϖⁿ · unit` comes from the deformation step
    `NodeDeformation.exists_node` (Newton iteration plus termination), as for W-models.
  * At `p` and `q` the exact form is explicit: `u = w`, `v = (s(1+s) − b₆ w²)/((1 + b₄ w²) ε)`.

**Update (2026-10-09): `HarmonicTate` from `CrossingX1`, `b₆` a unit (done).**

* *Target.* `TateObject.tgtModel T = projModelCode O hf`, the projective model of
  `TateField`. It is identified with `𝒯` by `TateNormal.modelIso` (from `modelIdeal_eq_ker`).
  Its generic point is `genericPt` (`TateNormal.toModel_comp_modelIso`).
* *Fields.* `L₂ = TateField` embeds into `L₁` by `TateNormal.toField` (`X ↦ x/π`, `Y ↦ y/π`).
  `L₁/L₂` is finite (`finiteDimensional_of_transcendental`, transcendence degree one).
* *Node germs.* The germs at a chart point are the localization of the chart
  (`ProjScheme.germs_chartι`, `mem_imageι_chartι_iff`). At `p` and `q` this is a node germ with
  `u = w`, `v = (s(s+1) − b₆w²)/((1+b₄w²)ε)`, and `u`, `v` are non-units
  (`TateNormal.nodeGerm_p`, `nodeGerm_q`).
* *Assembly.* `Pres.crossing_tate` and `Pres.harmonicTate_of_crossingX1`.
  `HarmonicTate` is now relative to a family `ℰ` of components of the conic (`{E}` for `b₆` a
  unit, `{L₁, L₂}` for the 3-gon).
* *Result.* With `crossingX1` proved, `TateObject.exists_character_ne_one_of_crossing` and
  `TateOrbicurve.nondegenerate_of_crossing` need neither `HarmonicTate` nor `CrossingX1`, for
  `IsUnit b₆`.
* *`CrossingX1` strengthened (2026-10-09).* The hypotheses `IsSemistable` (source) and
  `FiniteDimensional L₂ L₁` are dropped from `Statement.CrossingX1`; the proof `crossingX1` never
  used them (non-smooth points are node points by definition; split nodes and no loops suffice).
* *3-gon, case (i) (done, 2026-10-09).* Write `c = b₆ − π² b₄²`. In the chart `x₂ = 1`, set
  `U = b − π b₄` and `W = a + b + π b₄`. Then `U W = c + π a³`. If `c ≠ 0` and `c ∣ π`, say
  `π = c t`, this is `c (1 + t a³)`, where `1 + t a³` is a unit at `r`. This gives exact node
  coordinates `u = U` and `v = W / (ε (1 + t a³))` (`TateNormal.nodeGerm_chart_two`,
  `nodeGerm_of_mem_two`).
  * *Walks.* From a component over `L₁`, cross `r` to `L₂`, then `q` to `C`. From `L₂`, cross
    `q` to `C`. From `C`, cross `p` to `L₁`. Assembled in `Pres.harmonicTate_of_crossingX1_threeGon`
    with `ℰ = {L₁, L₂}`.
  * *Result.* `TateObject.exists_character_ne_one_of_crossing` assumes
    `IsUnit b₆ ∨ (c ≠ 0 ∧ c ∣ π)` on the Tate data.
* *Choice of π (IUT corollary).* The object `temperedPi1 (geomOrbicurveRing W ℓ M)` depends on
  `W` only, and `(π, b₄, b₆)` only factors `a₄ = π² b₄` and `a₆ = π² b₆`. So the corollary
  `TateOrbicurve.nondegenerate_of_crossing` takes the W-only hypothesis
  `HasGoodTatePresentation W O`, which is `∃ π b₄ b₆, IsTate W π b₄ b₆ ∧ … ∧ (IsUnit b₆ ∨ (c ≠ 0 ∧ c ∣ π))`.
  * *Valuations.* For `π' = ϖ^k`: `c' = (a₆ − a₄²)/π'²`, and
    `a₆ − a₄² = −Δ − 64 a₄³ − 432 a₆² + 72 a₄ a₆`.
    Case (i) holds iff `v(a₆) = 2k`, or `a₆ ≠ a₄²` and `v(a₆ − a₄²) ≤ 3k`.
  * *Normal-form `E_q`.* Here `v(a₄) ≥ m` and `a₆ = ϖ^m · unit`, with `m = v(q)`. For `m ≥ 2`,
    take `k = ⌊m/2⌋`. Then `b₆` is a unit for `m` even, and `c = ϖ · unit` for `m` odd
    (`hasGoodTatePresentation_of_normalForm`, stated with these valuation hypotheses).
  * *Where the facts live.* The facts `v(a₄(q)) ≥ v(q)` and `a₆(q) = q · unit` belong to
    tate-curves-theta / iut. The instance for `tateCurve q` should be stated there.
  * *The hypothesis is not vacuous for general `W`.* For example, take `v(a₄) = 2` and
    `v(a₆) = 5`. Then `v(Δ) = 4`, the only `k` is `1`, and `v(a₆ − a₄²) = 4 > 3`, so
    `v(c) = 2 > v(π) = 1`.
* *Not built (estimates).*
  * *`m = v(q) = 1`.* There is no IsTate presentation, since `π² ∣ a₄` fails. The fix is a
    ramified quadratic base change `K'/K`, after which `v(q) = 2`. Nondegeneracy should
    descend, because `temperedPi1` over `K'` sits with finite index in the one over `K`.
    Estimate ≈ 1.5–3k lines: base change of the tempered category / `temperedPi1`, and the
    finite-index comparison.
  * *General `W`.* A shape-preserving variable change `x = x' + r`, `y = y' + s x' + t` with
    `u = 1 + 2s`, `3r = s + s²`, `t = −r/2` would bring `W` to normal form. Transporting
    `geomOrbicurveRing` and `temperedPi1` along it is estimated at ≈ 1–2k lines.
  * *Case (ii) (`v(c) > v(π)`).* Via `NodeDeformation`, ≈ 1.5–3k lines, with risk.

**`Statement.CrossingX1` corrected (2026-10-09).** As first written it was false (counterexamples
by the CrossingX1 helper):
* *Target not dominated by `j'`.* Take `c' = c ∪ E` with an extra special-fibre line `E` through
  a point of `c`. A node germ exists there, but no crossing can reach `E`.
* *`NodeGerm` with `u` a unit.* At a pinched point of a non-normal target, `NodeGerm` says nothing.

Added hypotheses: `j'` dominant, and `u, v` non-units of the germ ring. Then `P` is a
2-dimensional noetherian local ring with maximal ideal `(ϖ, u, v)`, and exactly one component
through `y'` has `u` (resp. `v`) as a unit.

*Proof plan (repaired positions argument).* Always choose the next node as a zero of the residue
of `u'^D / ϖ^N` on the current component.
1. The first point `z ∈ v` over `y'` is a node (at a smooth point `ϖ` is prime, which would make
   `u'` a unit).
2. The divisor lemma gives `u' = ε a^e` with `e ≥ 1` along `v`.
3. Across the chosen node the position strictly increases, and the residue on the next component
   has a pole at the entry node, hence also a zero.
4. Positions in `(0, n')` mean the component is contracted to `y'`. Position `n'` means the
   component lies over `w₂'`.
5. Finitely many components give termination.

Plain "positions increase across any node" was false: sideways nodes `u' = ε ϖ^α`, and rational
tails with constant residue. Estimate ≈ 2.5–4k lines.

*CrossingX1 proof plan (Lean, helper, 2026-10-09).* All local arguments are valuation-theoretic.
Points are seen through their germ rings: `germs = range (stalk → L)`. Centres come from
`ValuativeCentre`.

| # | Statement (file) | Size |
|---|---|---|
| CX1 | **Centres and germs** (`CentreGerms`): `germs = range` of the stalk map; `IsCentre g W x ↔ W` dominates `germs x`; valuation rings dominating `germs x` with the same contraction to `germs x` have the same centre; centres map along `ψ` (`W ↦ W ∩ L₂`); `germs y` with residue field from the base forces `y` closed | 0.4k |
| CX2 | **Composite valuations** (`CompositeValuation`): inside a valuation ring `W` there is `R ≤ W` dominating any local ring mapping into `W`; a unit `g` of `W` with `g⁻¹ ∈ 𝔪_R` for some `R ≤ W` over the base also has `g ∈ 𝔪_{R'}` for some `R' ≤ W` (residue of `g` transcendental: zero of a non-constant function) | 0.3k |
| CX3 | **Unit branch is unique** (`NodeUnitBranch`): `P` noetherian local, `P = O + ϖP + uP + vP`, `u ∈ 𝔪_P`; two valuation rings `⊇ P` with `ϖ, v ∈ 𝔪` and `u` a unit have the same contraction to `P` (gen-expansion in `u`, Krull intersection) | 0.2k |
| CX4 | **Smooth points** (`SmoothPrime`): at a smooth point `ϖ` is prime in the germs (étale over `O[X]`, `isDomain_localization_of_etale` over `k[X]`, faithful flatness), so divisors of `ϖ^M` are `ε ϖ^α` | 0.3k |
| CX5 | **Node divisors**: `exists_nodeGerm` also outputs `t ∣ ϖ^M ⇒ t = ε ϖ^α u^e` or `ε ϖ^α v^e` (`IsOrdinaryDoublePoint.eq_unit_mul_of_dvd`, `D` integrally closed by faithfully flat descent) | 0.15k |
| CX6 | **Step** (`CrossingStep`): from a component of position `p < top` and a valuation `R ≤ W_v` centred at `z` over `y'` with `u'^{e₂}/ϖ^p ∈ 𝔪_R`, the point `z` is a node; the other component through it has position `p' > p`, and the residue there has a zero at some point over `y'` (if `p' < top`) | 0.5k |
| CX7 | **Target side** (`CrossingTarget`): exactly one of `u, v` is a unit at each of `η(w₁')`, `η(w₂')`, and they differ; position `top` means the component lies over `w₂'`; positions in `(0, top)` mean contracted | 0.3k |
| CX8 | **Walk assembly** (`CrossingX1Proof`): induction on `top − p`, distinct nodes (at most two components per node), `Walk.Crosses` | 0.5k |

Total ≈ 2.7k lines. No closedness of `ψ` is needed: `ψ '' v = w₂'` uses CX2 at each point of `w₂'`.

**Status (2026-10-09): `Statement.CrossingX1` is proved** (`crossingX1`, `CrossingX1Proof.lean`;
axioms `propext`, `Classical.choice`, `Quot.sound`). About 2.8k lines in 21 files (`Centre*`,
`Composite*`, `NodeUnitBranch`, `NodeCore`, `NodeDivisors`, `FaithfullyFlatNormal`, `ModelBase`,
`UniqueExtDVR`, `SmoothPrime`, `WModelPoints`, `Crossing*`). Notes:
* `exists_nodeGerm` (and `exists_nodeGerm_of_split`, `exists_exact_node_of_split`) gained an
  output: the germ ring is the image of a noetherian normal ordinary double point (`IsODPGerm`),
  the input of the divisor lemma. `isIntegrallyClosed_of_faithfullyFlat` moved to
  `FaithfullyFlatNormal`.
* `IsSemistable` of the source is not used (non-smooth points of the special fibre are node
  points by definition, and `node_data` needs only split nodes and no loops).
* `j'` need not be compatible with the `O₂`-structure of `L₂`. The hypothesis that `ψ` lies over
  `O` gives the compatibility on `O` (`baseHom_target`). Unique extension over the complete `O`
  (`eq_of_comap_eq_dvr`) puts `O₁`, `O₂` into the relevant valuation rings.

**Split nodes for `StrongComponentA` (helper (b), 2026-10-09).**

* *Ring level.* `IsSplitNodePt ϖ 𝔭` is a common étale neighbourhood with the node at its singular
  point (`u, v ∈ 𝔮`) whose point `𝔮` has the residue field of `O`. `IsSplitSemistableAt` means
  `O[X]` étale-locally or a split node (`SplitNode`, `SplitNodeGen`).
  * Generization: étale maps are quasi-finite, and the node off `u = 0` (or `v = 0`) is
    `O[X][1/X]`.
* *Node descent costs no new constants.* The neighbourhood of the node lemma S9 is a
  localization of `B`, and O1 already has rational residues (`hres`). Hence:
  * the split forms `isAnnulusAt_and_isSplitNodePt_of_isOrdinaryDoublePoint`,
    `exists_finset_forall_isSplitNodePt`;
  * `W10Route.nodeDescentSplitStatement`, with the same `S`.

  The original theorems are re-derived from these.
* *G4′* (`W10.TreeChartsSplit`, `W10Route.treeChartsSplit`). Every prime of every chart of the
  normalized `E`-tree model is in `SplitClass`: either `O_E[X]` étale-locally, or a split node
  that is the center of a valuation `W` routed to an edge chart (`RoutedEdge`), with the same
  local ring as the normalized edge chart. Inputs:
  * `SmoothDescentSplitStatement` (part (a));
  * the split node descent.
* *Scheme level.* `projModelCode_hasSplitNodes`, `exists_component_model_split`: the component
  model code has `HasSplitNodes`.
* *Any coordinates.* `projModelCode_split_of_points` gives split nodes and a germ bridge for every
  `g` with the points of a finite-type model.
* *Node points lie over edges.* `W10Route.exists_routedEdge_of_isNodePt`: at a node point the
  germs are the local ring of a normalized edge chart (`RoutedEdge`) at a valuation `W`.
* *Open:* `HasGeomIrreducibleComponents` (linear disjointness at the vertex Gauss points, ≈ 1.5k).

## 11. Functoriality and dual graphs (IUT wall P1)

The IUT consumers ([EtTh], [SemiAnbd], IUT I–III) need, beyond the definition and Theorems A/B,
that **maps of curves induce maps of tempered groups** (finite étale covers, removal of points,
orbifold covers `Y → [Y/A]`, base change to finite extensions) and that these maps are read off
**on dual graphs of semistable models** (harmonic morphisms with thicknesses). This section is the
lemma-level plan; status as in the legend.

### 11.1 Functoriality of `temperedPi1` in the orbifold

A **map of affine orbifolds** `μ : OrbMap R A R' A'` (`[Spec R' / A'] → [Spec R / A]`) is an
injective ring map `R → R'` (`Algebra R R'`, over `K`) and `α : A' →* A` with
`α(a') • r ↦ a' • r'`. Injectivity is used once: `B → R' ⊗_R B` is injective (flatness of `B`),
so `H ×_A A'` embeds into the automorphisms of `R' ⊗_R B`.

| # | Statement | File | Status |
|---|---|---|---|
| F1 | **Base change of levels**: `(B, H) ↦ (R' ⊗_R B, H ×_A A')`, `(h, a')` acting by `a' ⊗ σ_h` (`SemilinearTensor.tensorEquiv`, semilinear over `h.a` on `R`); coded by the chosen presentation; `bcEquiv : H ×_A A' ≃* H'`, `bcι : B → B'`, `bcPr : H' → H` (`H'⁰ ≅ H⁰`: `bcH0`, `bcPr_bcH0`, `bcH0_bcPr`); morphisms `bcMap`, functor `FiniteLevel.bcFunctor` | `Tempered/BaseChangeLevel.lean` | [L] |
| F2 | **Base change of tempered coverings**: same model and covering space, `j' = Spec ι ≫ j`, `ρ' = ρ ∘ bcPr` (`Level.baseChange`, `TempObj.baseChange`, `TempObj.bcFunctor`); geometric points `R' ⊗_R B → Ω` over `R'` = points `B → Ω` over `R` (`bcRes`, `bcExt`), specialization unchanged (`bc_sp`); `bcFibreIso : bcFunctor μ ⋙ tempFibre(R', A') ≅ tempFibre(R, A)` | `Tempered/BaseChange.lean` | [L] |
| F3 | `temperedPi1Map μ : temperedPi1 O R' A' V hV →* temperedPi1 O R A V hV`, continuous | same | [L] |
| F4 | functoriality: `temperedPi1Map_id` (`OrbMap.id`) and `temperedPi1Map_comp` (`OrbMap.comp`), via comparison morphisms `bc_id Y ⟶ Y` and `bc₂ (bc₁ Y) ⟶ bc₁₂ Y` compatible with the fibre isomorphisms | `Tempered/BaseChangeComp.lean` | [L] |
| F5 | compatibility with the étale comparison: base change `EquivEtaleBC.bcEtFunctor : EquivEtale R A ⥤ EquivEtale R' A'` (`a'` acting by `a' ⊗ act (α a')`), `etalePi1Map μ` (continuous), and `temperedToEtale_temperedPi1Map`: `temperedToEtale ∘ temperedPi1Map μ = etalePi1Map μ ∘ temperedToEtale` (via the comparison morphism `etaleToTemp (bcEt X) ⟶ bc (etaleToTemp X)`) | `Tempered/BaseChangeEtale.lean` | [L] |
| F6 | T1 as a special case: `R' = R`, `A'` trivial (`Y → [Y/A]`, the `OrbMap` `toTrivialOrbMap A'` with identity ring map and trivial `α`) recovers `restrictHom`: `restrictHom_eq_temperedPi1Map` (`restrictHom O R A A' V hV = temperedPi1Map (toTrivialOrbMap A') V hV`), via the comparison morphism `bc Y ⟶ res Y` (`TempObj.bcResHom`: `b ↦ 1 ⊗ b`, `H ×_A A' → H⁰`) compatible with the fibre isomorphisms (`TempObj.resFibreEquiv_bcResHom`) | `Andre/TransferCompare.lean` | [L] |
| F7 | finite étale `R → R'`, scheme case (`A`, `A'` trivial): `temperedPi1Map` is injective with open image of finite index, the stabilizer of the base point `R' → Ω` of the cover `Spec R' → Spec R` (`temperedPi1Map_injective`, `mem_range_temperedPi1Map`, `isOpen_range_temperedPi1Map`, `finiteIndex_range_temperedPi1Map`), and it is an open embedding (`isOpenEmbedding_temperedPi1Map`); for a Galois cover (every geometric point is the base point composed with an endomorphism of `R'`) the image is normal (`normal_range_temperedPi1Map`); `γ'` fixes `x` iff its image fixes `ι x` (`temperedPi1Map_app_pushι`). Proof: the abstract `PushData` lemma (`FibreFunctor/PushRestrict.lean`: push functor `P` with fibre injections `ι`, the cover `E` with `x₀`, `τ : P X' ⟶ E` with image of `ι` = fibre over `x₀`, counit `P (G Y) ⟶ Y`, unit `X' ⟶ G (P X')`) applied to the restriction of scalars `TempObj.pushFunctor` (`Tempered/PushLevel.lean`, `Tempered/CoverImage.lean`) | `Tempered/CoverImage.lean` | [L] |
| F7′ | the orbifold case (`R = R'`, `μ.α : A' →* A`; T3 of §10.3.2), for `A` finite, `R` a noetherian domain, `A'` acting faithfully and `A` acting `K`-linearly: `temperedPi1Map` is injective (`temperedPi1Map_injective_orbifold`), an open embedding (`isOpenEmbedding_temperedPi1Map_orbifold`), with image the stabilizer of the base point of the cover `Ind_A 1'` (`range_temperedPi1Map_orbifold`), of finite index (`finiteIndex_range_temperedPi1Map_orbifold`). Proof: the *wreath product* induction `(B', H') ↦ (∏_{A/A'} B', H' ≀ A/A')` does **not** work in this formalism (the unit `X' ⟶ bc (Ind X')` and the counit need group homomorphisms `H' → H' ≀ A/A'` resp. `H' ≀ A/A' → H` that need not exist, e.g. `A = D₄ ⊃ A' = V`, `H' = ℤ/4 × ℤ/2`). Instead: induction along `S × H'` for *induction data* (`IndData`: a finite group `S`, `α : S ↠ A`, `β : H' →* S` over `μ.α`): level `(Π_{x:S} B'^{(α x)}, S × H')` with `(s, k)` acting by `φ ↦ (x ↦ σ_k (φ (s⁻¹ x β k)))` (`Tempered/InducedAlg.lean`), model `∐_S 𝒯'` (W10's `ModelCode.sigma`), covering space the pullback of `P'` along the fold map (`Tempered/InducedLevel.lean`); morphisms (`Tempered/InducedHom.lean`), the injection `ι` of `F'(X')` as the copy `1` (`Tempered/InducedFibre.lean`), the unit (`Tempered/InducedUnit.lean`), the image of `ι` (`Tempered/InducedRange.lean`). The push is `S = A`; the counit is a span `Ind_A (bc Y) ⟵ Ind_H (bc Y) ⟶ Y` (`S = H`, `Tempered/InducedCounit.lean`); the abstract criterion `SpanPushData` (`FibreFunctor/SpanPushRestrict.lean`) allows a push defined only on *good* objects (`B'` faithful over `R`; the others have empty fibres since `R` is a domain) | `Tempered/OrbifoldCover.lean` | [L] |
| F7′ (mixed) | composites (by F4): injectivity, the open embedding property and finite index of the image are stable under `OrbMap.comp` (`temperedPi1Map_comp_eq`, `temperedPi1Map_comp_injective`, `isOpenEmbedding_temperedPi1Map_comp`, `range_temperedPi1Map_comp`, `index_range_temperedPi1Map_comp` (index multiplicative), `finiteIndex_range_temperedPi1Map_comp`). Mixed case `Spec R' → Spec R → [Spec R / A]` (`μ₁ : OrbMap R A R A₁`, `A₁` trivial; `μ₂ : OrbMap R A₁ R' A₂` finite étale, `A₂` trivial; hypotheses of F7′ for `μ₁` (`A` finite, `R` noetherian domain, `A` acting `K`-linearly) and of F7 for `μ₂`): `temperedPi1Map_injective_mixed`, `isOpenEmbedding_temperedPi1Map_mixed`, `finiteIndex_range_temperedPi1Map_mixed`, `range_temperedPi1Map_mixed` (image = image of the F7 stabilizer). Since F7 needs trivial groups and an orbifold cover over a trivial group with faithful action has trivial `A''`, other composites of F7 and F7′ are either orbifold covers (F7′ directly) or covered by the generic `_comp` lemmas | `Tempered/MixedCover.lean` | [L] |
| F9 | André's group is functorial (`andreGroupMap μ`, restriction along base change of semistable coverings: the model is kept, so semistability is preserved) and Theorem A is natural: `andreRestrict_temperedPi1Map`, `andreEquiv'_temperedPi1Map` | `Andre/Functoriality.lean` | [L] |
| F8 | base change of the valued field `(K, O) → (K', O')` (`O'.comap (algebraMap K K') = O`), along any `μ : OrbMap R A R' A'` with `R'` a `K'`-algebra (e.g. `R' = K' ⊗_K R`): the continuous homomorphism `temperedPi1FieldMap hO μ V hV' : temperedPi1 O' R' A' V hV' →* temperedPi1 O R A V _` (`continuous_temperedPi1FieldMap`), restriction along the functor `TempObj.fcFunctor` with `fcFibreIso`. The model of the base change is the scheme-theoretic image of `Spec (R' ⊗_R B)` in `𝒯 ×_O O'` (`Models/BaseChange.lean`: `ModelCode.baseChange`, a fibre product by oka's `ProjectiveSpace.isPullback_map`; `Models/Image.lean`: `ModelCode.image`, `imageMap`); using the image makes `j'` scheme-theoretically dominant, so base-changed model maps are equivariant (needed since `TempObj.Hom.ψ` need not be). Specialization commutes with the field change (`TempObj.sp_bcFst`, `TempObj.fcS_sp`). **Composition and factorization** (`Tempered/FieldChangeComp.lean`): `temperedPi1FieldMap_comp` (`fc (μ₁ ∘ μ₂) = temperedPi1Map μ₁ ∘ fc μ₂`, via the comparison morphism `TempObj.fcCmpHom : fc₂ (bc₁ Y) ⟶ fc₁₂ Y` — both models are images in the same `𝒯 ×_O O'`), hence `temperedPi1FieldMap_eq_comp`/`_eq_comp'`: every field change is the *pure* field change `temperedPi1FieldMap hO (OrbMap.id R' A') : temperedPi1 O' R' A' →* temperedPi1 O R' A'` followed by `temperedPi1Map μ` over `O`. **Image** (`Tempered/FieldChangeImage.lean`): `temperedPi1 O R A` is the *arithmetic* group (levels include constant extensions `K'' ⊗ R`), so for `K'/K` finite (separable) and `R' = K' ⊗_K R` the expected answer is an open subgroup of finite index, the stabilizer of the base point of `Spec R' → Spec R`, not an isomorphism. Proved: `range_temperedPi1FieldMap_le` (image ⊆ image of `temperedPi1Map μ`), and in the scheme case with `R'` finite étale over `R` `fixes_coverFibrePt_of_mem_range_temperedPi1FieldMap` (unconditional), `temperedPi1FieldMap_injective_of_pure`, `isOpenEmbedding_temperedPi1FieldMap_of_pure`, `range_temperedPi1FieldMap_of_pure`, `mem_range_temperedPi1FieldMap_of_pure` (= stabilizer), `finiteIndex_range_temperedPi1FieldMap_of_pure` (assuming the pure field change is injective / an open embedding / surjective). **Pure field change is an isomorphism** (`Tempered/FieldChangePure.lean`, for `O'` finite over `O`, i.e. `(valMap hO).Finite`, e.g. `K'/K` finite and `O` henselian): `bijective_temperedPi1FieldMap_pure`, `isOpenEmbedding_temperedPi1FieldMap_pure`, `temperedPi1FieldEquiv : temperedPi1 O' R' A' ≃ₜ* temperedPi1 O R' A'`. Ingredients: (i) `Models/RestrictScalars.lean`: for a finite ring map `f : R₀ → R₁` with generators `b₀, …, bₙ`, `Proj` of the graded map `R₀[y_{(i,j)}] → R₁[x₀, …, xₘ]`, `y_{(i,j)} ↦ bᵢ xⱼ` (surjective in positive degrees, `ProjEmb.surj`) is a closed immersion `ProjEmb.emb : ℙᵐ_{R₁} ⟶ ℙᴺ_{R₀}` over `Spec R₁ → Spec R₀` (`ProjEmb.isClosedImmersion_map`, `ProjEmb.emb_toSpec`; no Segre embedding needed), giving `ModelCode.restrictScalars` with `rsIso` and, for local `R₀ → R₁`, `rsSpecialHomeo` (equal special fibres); (ii) `FibreFunctor/SectionRestrict.lean`: abstract criterion — if every `X'` receives `w : G (S X') ⟶ X'` surjective on fibres then `FibreAut.restrict G e` is injective and inducing (`injective_restrict_of_dominated`, `isInducing_restrict_of_dominated`); with bijective natural `w` and `π : S (G Y) ⟶ Y` compatible with `e` (`SectionData`) it is an isomorphism of topological groups (`SectionData.restrictEquiv`); (iii) `TempObj.rsObj` (restriction of scalars of tempered coverings: same level, model `restrictScalars`, covering transported), `rsMap`, comparison morphisms `rsW : fc (rsObj X') ⟶ X'` (bijective on fibres, `bijective_fibreMap_rsW`, natural, `rsW_natural`) and `rsπ : rsObj (fc Y) ⟶ Y` (`fibreMap_rsπ`), `TempObj.rsSectionData`. **Unconditional F8 (scheme case, `R'` finite étale over `R`, `O'` finite over `O`)**: `temperedPi1FieldMap_injective`, `isOpenEmbedding_temperedPi1FieldMap`, `range_temperedPi1FieldMap` / `mem_range_temperedPi1FieldMap` (image = stabilizer of the base point of `Spec R' → Spec R`), `finiteIndex_range_temperedPi1FieldMap`. **Theorem A** (`Andre/FieldChange.lean`): under Theorem A hypotheses over both `(K, O)` and `(K', O')`, `andreFieldEquiv : andreGroup O' R' A' ≃ₜ* andreGroup O R' A'` with `andreFieldEquiv_andreRestrict`. **(d) `O'` finite over `O`** (`Setup/CompleteDVRExtension.lean`, `Tempered/FieldChangeFinite.lean`): for `O` a complete DVR and `K'/K` finite separable (e.g. `CharZero K`), the integral closure of `O` in `K'` is local (`isLocalRing_integralClosure`, via `isLocalRing_of_finite_maximal`: a finite torsion-free domain over a complete local PID with finitely many maximal ideals is local — `B` is finite free hence `𝔪`-adically complete, `isPrecomplete_of_basis`; a CRT element `x` with `x - x² ∈ √(𝔪B)` is refined by `1 - (1 - xⁿ)ⁿ` and the Newton iteration `x ↦ 2x² - x⁴`, `idemNewton`, to an idempotent separating two maximal ideals) and is the unique valuation ring over `O` (`mem_integralClosure_of_mem`, `finite_of_isLocalHom`), so `valMap_finite : (valMap hO).Finite` (with `isLocalHom_valMap`). Unconditional versions: `temperedPi1FieldEquiv'`, `bijective_temperedPi1FieldMap_pure'`, `temperedPi1FieldMap_injective'`, `isOpenEmbedding_temperedPi1FieldMap'`, `range_temperedPi1FieldMap'`, `mem_range_temperedPi1FieldMap'`, `finiteIndex_range_temperedPi1FieldMap'`, and `andreFieldEquiv'` / `andreFieldEquiv'_andreRestrict` (`Andre/FieldChange.lean`, adding only `FiniteDimensional K K'` to the Theorem A hypotheses). **(b) Orbifolds** (`Tempered/FieldChangeOrbifold.lean`): for any `μ`, `range_temperedPi1FieldMap_eq` (image of the field change = image of `temperedPi1Map μ`), `temperedPi1FieldMap_injective_iff`, `isOpenEmbedding_temperedPi1FieldMap_iff`; hence F8 for orbifold covers (`temperedPi1FieldMap_injective_orbifold`, `isOpenEmbedding_…_orbifold`, `range_…_orbifold`, `finiteIndex_…_orbifold`) and the mixed case (`isOpenEmbedding_temperedPi1FieldMap_mixed`, `finiteIndex_…_mixed`). For a finite étale map of orbifolds `ν : OrbMap R A R' A'` (`R → R'` finite étale, `A`, `A'` finite, `R`, `R'` noetherian domains; e.g. `A' = A`), `EtaleOrb.comp_eq` (`ν ∘ (Spec R' → [Spec R'/A']) = (Spec R → [Spec R/A]) ∘ (Spec R' → Spec R)`) and the mixed case give `isOpen_range_temperedPi1Map_etaleOrb`, `finiteIndex_range_temperedPi1Map_etaleOrb`, `finite_ker_temperedPi1Map_etaleOrb`, `ker_inf_range_temperedPi1Map_etaleOrb`, and the F8 image statement `isOpen_range_temperedPi1FieldMap_etaleOrb`, `finiteIndex_range_temperedPi1FieldMap_etaleOrb`. **(b′) Finite étale maps of orbifolds are open embeddings** (`Tempered/EtaleOrbCover.lean`, adding `[FaithfulSMul A' R']`): `temperedPi1Map_injective_etaleOrb`, `isOpenEmbedding_temperedPi1Map_etaleOrb`, and for the field change `temperedPi1FieldMap_injective_etaleOrb`, `isOpenEmbedding_temperedPi1FieldMap_etaleOrb`. Proof: an element `g` of the kernel fixes the base point of `E' = Ind_{A'} 1` (hence lies in the image of `temperedPi1 O R' 1`, which meets the kernel trivially): via `m₁ : E' ⟶ etaleToTemp E'_et` (injective on fibres, `E'` one-sheeted), the equivariant map `f : E'_et ⟶ bcEt ν Yet` (`Yet = Π_{a : A} R'^{(a)}`, `r ⊗ φ ↦ (x ↦ r · φ (α x))`), injective on geometric points because `ker α` acts freely on geometric points of `Spec R'` (rigidity `algHom_eq_of_comp_eq` and faithfulness, `comp_F_injective`), and the étale comparison `temperedToEtale_temperedPi1Map`. **(c′) Direct field change on André's groups** (`Andre/FieldChangeDirect.lean`): restriction of scalars `TempObj.rsFunctor` (with `rsFibreIso`) preserves semistable levels (`isSemistableLevel_rs`, `K'/K` finite), giving without Theorem A `temperedPi1Rs` (inverse of the pure field change: `temperedPi1Rs_temperedPi1FieldMap`, `temperedPi1Rs_eq_symm`) and **`andreFieldMap : andreGroup O R' A' →* andreGroup O' R' A'`** (restriction along `rsSemistable`, continuous, `andreRestrict_temperedPi1Rs`); with Theorem A it is the inverse of `andreFieldEquiv'` (`andreFieldMap_andreFieldEquiv'`, `andreFieldEquiv'_symm_apply`, `bijective_andreFieldMap`, `andreFieldEquivDirect` with `andreFieldEquivDirect_symm : andreFieldEquivDirect.symm = andreFieldEquiv'`). The direct map goes `O → O'` because base change `fc` does not preserve semistable levels: its model is the image in `𝒯 ×_{O''} O₁` for an order `O₁` of a factor of `K'' ⊗_K K'`, in general not normal, whereas semistable models (étale-locally `O[u, v]/(uv - ϖⁿ)` or `O[u]`) are normal (making it semistable would need normalization of coded models). | `Tempered/FieldChange.lean`, `Tempered/FieldChangeComp.lean`, `Tempered/FieldChangeImage.lean`, `Models/RestrictScalars.lean`, `FibreFunctor/SectionRestrict.lean`, `Tempered/FieldChangePure.lean`, `Setup/CompleteDVRExtension.lean`, `Tempered/FieldChangeFinite.lean`, `Tempered/FieldChangeOrbifold.lean`, `Tempered/EtaleOrbCover.lean`, `Andre/FieldChange.lean`, `Andre/FieldChangeDirect.lean` | [L] (map, factorization, pure field change iso — unconditional for `O` complete DVR and `K'/K` finite separable —, open embedding onto the finite-index stabilizer in the scheme, orbifold-cover and mixed cases, open embedding with open finite-index image for finite étale maps of orbifolds, André groups with the direct field change) |

### 11.2 Dual graphs and their functoriality

For a split semistable model `c` without loops (`IsSplit`, `NoLoops`, outputs of W10), the dual
graph is `components c` (vertices) and node points (edges) with thicknesses
(`SemistableReduction/DualGraph.lean`). For a morphism `ψ : c ⟶ c'` over `O` finite on generic
fibres (in particular every morphism of tempered coverings between semistable levels):

| # | Statement | Status |
|---|---|---|
| G1 | components map onto components or are contracted to points (`curveConfig_contr_or`, `Topology/UniversalLength.lean`) | [L] (topological form) |
| G2 | (X3, XL10) a node not over a node maps to a point on exactly one component (`ModelCode.x3`, `SemistableReduction/HarmonicX3.lean`) | [L] |
| G3 | (X1 without lengths) edge lifting: from every component over a branch of a node `y'` a crossing walk to the other branch (`crossingX1`) | [L] |
| G5 | metric harmonicity for unfolded W-models: positive x-lengths (X0), crossing walks of the same total length (X1), no shortening (X2), X3: `Statement.HarmonicX` proved (`harmonicX`, `SemistableReduction/HarmonicXProof.lean`) | [L] |
| G4 | the bundled **harmonic map of dual graphs** (`Andre/DualGraphMap.lean`): `ModelCode.IsDualGraphMap ψ` (special fibre to special fibre; (G1) components contracted or onto components, `contracted_or_mem_components` for closed `ψ` with `dim Z c' ≤ 1`, via `mem_components_iff`: components = irreducible components of `Z c`; (G2) X3; (G3) edge lifting), with the data `IsDualGraphMap.vertexMap : components c → components c' ⊕ c'` and `edgeMap : nodes c → nodes c' ⊕ c'` and incidence compatibility (`apply_eq_of_vertexMap_inr`, `mem_of_vertexMap_inl_of_edgeMap_inl`, `vertexMap_eq_of_edgeMap_inr`); metric form `ModelCode.IsHarmonicDualGraphMap` (= `IsDualGraphMap` ∧ `IsHarmonicX`). **`isHarmonicDualGraphMap_of_harmonicX`** (and `…_of_harmonicXS`, split nodes only): under the hypotheses of `Statement.HarmonicX` and closedness of `ψ` (`isClosedMap_of_comp_eq` over a common base) `ψ` is a harmonic map of dual graphs (the target x-length from `x0`) | [L] |
| G6 | dual-graph description of the tempered group ([SemiAnbd]; roadmap P13): the stage groups `Π_Lv` of the Galois objects `U_Lv = (Lv, Ind Z̃)` (`Z̃` the tree covering of the incidence graph of components and nodes, `Topology/UniversalCovering.lean`, `CurveCovering.lean`) as extensions of the Galois group of the level by the deck group of the tree, their functoriality, and `andreGroup ≅ lim Π_Lv`. Lemma-level plan and status: §11.3 | [L] (scheme case G6.1–G6.6, orbifold case G6.7–G6.12, §11.3) |

### 11.3 G6: the stage groups `Π_Lv` and `andreGroup ≅ lim Π_Lv`

Scheme case (`[Subsingleton A]`). The dominating Galois class is `galW = galClassW (Level.IsW x)`
(`Andre/GaloisDomW.lean`): `U_Lv = universalObj Lv` over a level with trivial `H`, Galois
(`Aut_R(B)` simply transitive on `F_L = Hom_R(B, Ω)`), connected `B`, semistable unfolded W-model.

| # | Statement | File | Status |
|---|---|---|---|
| G6.1 | **group form of K1**: for (gal), (rig) the stage group `stageGroup Φ G` (permutations of `Φ G` induced by `Aut G`) acts simply transitively on `Φ G` (`stageGroup_eq_of_apply_eq`, `exists_stageGroup_apply_eq`, `stageEquiv`); pointed morphisms `f : p ⟶ q` induce `transition f : stageGroup p.G →* stageGroup q.G`, the unique `τ` with `τ ∘ f = f ∘ σ` (`transition_comm`, `transition_id`, `transition_comp`); with (dom), `fibreAutEquiv : FibreAut Φ ≃* limGroup Φ 𝒢` (`α ↦ σ_p`, `σ_p(p.g) = α⁻¹(p.g)`; `fibreAutEquivOp` with `α` itself is an anti-isomorphism) | `FibreFunctor/GaloisGroupLimit.lean` | [L] |
| G6.2 | **`andreGroup ≃* lim Π_Lv`**: `galoisLimitData_galW` ((gal), (dom), (rig) for `galW`, unconditional via `strongComponentAS_of zariskiConnected`), `stageLimit`, `temperedPi1EquivLim : temperedPi1 ≃* stageLimit`, `andreGroupEquivLim : andreGroup ≃* stageLimit` (with `andreEquiv'`) | `Andre/StageLimit.lean` | [L] |
| G6.3 | **`Π_Lv` as an extension** (`H` trivial): the level coordinate `TempObj.levelPt : Φ(X) → F_L` (`[t, p] ↦ t`, natural: `levelPt_fibreMap`), `stageLevel : stageGroup Φ X →* Perm F_L` (`stageLevel_levelPt`, `stageLevel_stageOf`: `t ↦ t ∘ φ.f`); for `U_Lv = obj Lv hp hc`: `levelPt_surjective`, `deckStage : deckGroup Lv p →* stageGroup Φ U_Lv` (`deckStage_apply`: `[t, (1, e)] ↦ [t, (1, τ e)]`), `deckStage_injective`, **`ker_stageLevel`** (`ker stageLevel = range deckStage`: an element fixing one level coordinate is a deck transformation, by equal specializations, `exists_lift` and rigidity), `exists_autPerm`, `exists_stageLevel_eq` (image = `{t ↦ t ∘ σ | σ ∈ Aut_R(B)}`, `autPerm`, by (gal) and `algHom_eq_of_comp_eq`); packaged: **`stageGroup_extension`**; `deckFibreEquiv`: the deck group is a torsor on each fibre of `Z̃` (for the tree covering: the reduced closed walks at the root, i.e. `π₁` of the dual graph); `1 → π₁(Z) → Π_Lv → Aut_R(B)ᵒᵖ → 1`, `π₁(Z)` = deck group of the tree covering of the dual graph; **combinatorial `π₁`**: `CurveConfig.Loop K r` (reduced closed walks at the root component `r` of the incidence graph) is a group under concatenation and reduction (`mulList`, `Tree.translate`: left translation of the tree; tree maps preserving labels and adjacency are rigid, `Tree.IsHom.ext`, and surjective, `Tree.IsHom.surjective`; `instGroupLoop`), acting on the tree covering by homeomorphisms over `Z` (`coverHom`); `isUniversalCovering_proj`, `loopDeck : Loop →* deckGroup`, **`deckLoopEquiv : deckGroup Lv (K.proj r) ≃* K.Loop r`** (base point `(z, root)`, `z` non-special on `r`; `deckLoopEquiv_eq`: the tree coordinate of `deckFibreEquiv τ`), `universalCovering.deckLoopEquiv` for the covering of `universalObj` (`curveConfig_η_notMem_S`) | `Andre/StageGroup.lean`, `Topology/DualGraphPi1.lean`, `Andre/DualGraphPi1.lean` | [L] |
| G6.4 | **functoriality**: `stageLevel_comm`/`stageLevel_transition` (the transition along a pointed morphism with underlying `F` acts on `t ∘ φ.f` as `σ` on `t`, composed with `φ.f`); `stageLevel_eq_one_of_apply_eq` (connected `B`: fixing one level coordinate fixes all), hence **`transition_mem_ker`**: transition maps send deck subgroups to deck subgroups; `treeMap F : Z̃ → Z̃'` (the map of tree coverings induced by `F : U_Lv ⟶ U_Lv'`, `continuous_treeMap`, `treeMap_spec`: over `ψ`), `treeMap_comp_deck`, and **`exists_deck_transition`**: the element intertwined with `deckStage τ` by `F` is `deckStage τ'` with `τ' ∘ treeMap F = treeMap F ∘ τ` (the map of fundamental groups of dual graphs induced by the map of trees) | `Andre/StageFunctor.lean` | [L] |
| G6.5 | **dual-graph maps along transitions**: `WData.isHarmonicDualGraphMap`: for `m : X ⟶ Y` and W-model data `D`, `D'` on the levels (`WData.nonempty_of_isW`, e.g. members of `galW`), `D.e.inv ≫ m.ψ ≫ D'.e.hom` is a harmonic map of dual graphs (`WData.isHarmonicX`, closedness from `isClosedMap_of_comp_eq`, `contracted_or_mem_components`, the target x-length from (X0) of the identity) | `Andre/WDualGraphMap.lean` | [L] |
| G6.6 | topology: `GaloisLimit.fibreAutHomeo : FibreAut Φ ≃ₜ* limGroup` (discrete stage groups, inverse-limit topology; `continuous_fibreAutEquiv` via `isOpen_setOf_app_eq`, `continuous_fibreAutEquiv_symm` via (dom): a stabilizer of finitely many points contains `{γ | γ_q = 1}` for a dominating `q`); `temperedPi1HomeoLim`, **`andreGroupHomeoLim : andreGroup ≃ₜ* lim Π_Lv`** | `FibreFunctor/GaloisGroupLimit.lean`, `Andre/StageLimit.lean` | [L] |

| G6.7 | **orbifold Galois objects** (`A` nontrivial): `OrbGal.obj D hX hp hc = Ind_1^S Z̃` over the level `(Π_{x : S} B^{(α x)}, S)` induced (F7′, `IndData` along `μ₁ : OrbMap R A R A₁`, `A₁` trivial, `β = 1`) from a scheme level `Lv₁` with `B` connected, Galois over `R` and **over `[Spec R / A]`** (every `a ∈ A` lifts to a semilinear automorphism of `B`, each extending to the model); `p = inc₁ ∘ p₁` (`isUniversalCovering_proj`, the copy `1` is clopen). A connected `B` can never map to the level of `Spec R → [Spec R / A]`, so the dominating levels must be induced. **Twisted automorphisms** `twIso` (`φ ↦ (x ↦ γ (φ (x c)))` for `γ` over `α c`, the copy `x` to `x c` through `ψ_γ`, a lift of `ψ_γ` to `Z̃`); **(gal)** `exists_iso_preMap`/`exists_iso_fibreMap` (every pair is a twisted translate of the base pair); **(rig)** `fibreMap_eq_of_eq` (via `ev_comp_eq`: on the copy `x` level maps are determined by `ev₁` through `r(x)`, two maps differ by `r_g(x) r_f(x)⁻¹ ∈ H⁰`); the class `galClassO` with `isGaloisClass_galClassO`, `isRigid_galClassO` | `Andre/OrbGalois.lean`, `OrbGaloisAut.lean`, `OrbGaloisGal.lean`, `OrbGaloisRigid.lean`, `OrbGaloisClass.lean` | [L] |
| G6.8 | **(dom)** for `galClassO`: Galois closures over `[Spec R / A]` (`Components.exists_galoisClosure_sym`: the factorwise action `powMap` of a semilinear automorphism of `B₀` on `⨂ B₀` moves the component `ε` to a component through an injective tuple of points — `diag_ring`, the diagonal idempotent at ring-valued points — hence to `ε` up to a permutation of the factors; `exists_symClosure` for `B₀ = Π_{a ∈ A} C^{(a)}`); W10 (`StrongComponentAS`) for `B` with the group `SemilinearAut R A B` (`finite_semilinearAut`) on the invariant x-line; every semilinear automorphism of the component `Q = (B ⊗_K K') ⧸ (1 - ε)` comes from the stabilizer of `ε` (`exists_stab_lift`, `exists_stab_linear`, `exists_stab_eq`) and extends to the component model (`dom_midO`); the core level of `Q` (`dom_coreQ`) and the level maps `indℓ` out of the induced level for `S = A ×_A Π_k H_k` (`fibProd`) (`dom_coreO`); `isDominating_galClassO`, `galoisLimitDataO` | `Andre/OrbClosure.lean`, `OrbGaloisLevel.lean`, `OrbGaloisDom.lean`, `OrbGaloisMid.lean` | [L] |
| G6.9 | **G6 for orbifolds**: `galO`, `galoisLimitData_galO` (unconditional), `stageLimitO`, `temperedPi1HomeoLimO`, **`andreGroupHomeoLimO : andreGroup O R A ≃ₜ* lim Π_U`** (`A` finite, acting `K`-linearly) | `Andre/OrbStageLimit.lean` | [L] |
| G6.10 | **Open-immersion model maps** (W10-OI, `docs/w10-open-immersion.md`): `Statement.StrongComponentASOI` (`StrongComponentAS` with `IsOpenImmersion j`, `IsOpenImmersion j₁`), proved from `ZariskiConnected` (`strongComponentASOI_of`). The root chart `C` of each component model has `C[1/ϖ] = D 𝔪` (`exists_component_model_root`), so `homOfLocal = Spec (C → C[1/ϖ]) ≫ chartι` (`isOpenImmersion_homOfLocal_of_root`, `isOpenImmersion_jC`). `galClassOI` (`galClassO` with `IsOpenImmersion Lv₁.j`) has (gal), (rig) (inherited) and (dom) (`isDominating_galClassOI`); `galoisLimitData_galOI` (unconditional) | `SemistableReduction/W10OpenImmersion.lean`, `W10ComponentOI.lean`, `W10AssemblyOI.lean`, `StrongComponentASOI.lean`, `Andre/OrbGaloisOI.lean` | [L] |

| G6.10 | **orbifold stage groups as extensions**: `deckStageO : deckGroup → Π_U` (deck transformations of `Z̃`, `[t, (1, e)] ↦ [t, (1, τ e)]`) is injective (`deckStageO_injective`; rigidity on the stage group `stage_ext`), and **`mem_range_deckStageO_iff`**: `σ ∈ Π_U` comes from the deck group iff it preserves all level classes (`SameLevel`: `H⁰`-equivalent level coordinates); the key step `tw_level_eq`: a twisted automorphism `(x, γ)` preserving the level class of the base point has `x ∈ ker α` and `γ = 1`, so it acts as a deck transformation (`tw_quot`). Hence `1 → π₁(Z₁) → Π_U → (permutations of level classes induced by the twisted level automorphisms) → 1` | `Andre/OrbStageGroup.lean` | [L] |

| G6.11 | **explicit image on level classes** (`Andre/LevelClass.lean`, `Andre/OrbStageLevel.lean`): level classes `LevelCls = F_L / H⁰`, `stageCls`/`stageLevelO : Π_U →* Perm LevelCls` with **`ker_stageLevelO`** (= `range deckStageO`); the group `twGroup D = S ×_A SemilinearAut R A B` (`{(x, γ) | γ.a = α x}`), `twF_mul`, the right action `twPerm : (twGroup D)ᵐᵒᵖ →* Perm LevelCls` with kernel `{(x, 1) | α x = 1}` (`mem_ker_twPerm`) and **`range_stageLevelO = range twPerm`**, `twRangeEquiv : range twPerm ≃* (SemilinearAut R A B)ᵐᵒᵖ`; **`stageSemilinO : Π_U →* (SemilinearAut R A B)ᵐᵒᵖ`**, surjective with kernel `range deckStageO` (`ker_stageSemilinO`, `stageSemilinO_surjective`), `stageQuotEquivO`, packaged as **`stageGroupO_extension`**: `1 → deck(Z̃) → Π_U → (SemilinearAut R A B)ᵐᵒᵖ → 1` | `Andre/LevelClass.lean`, `Andre/OrbStageLevel.lean` | [L] |
| G6.12 | **functoriality of orbifold stage groups** (`Andre/OrbStageFunctor.lean`): `stageCls_transition` (transitions act on level classes along `[t] ↦ [t ∘ φ.f]`, `levelMap`), `stageLevelO_eq_one_of_apply_eq`, **`transition_mem_range_deckStageO`** (transition maps send deck subgroups to deck subgroups), **`exists_deck_transitionO`**, the map of trees `treeMapO` (`continuous_treeMapO`, `proj_treeMapO_eq`) and **`treeMapO_comp_deck`** (`τ' ∘ treeMapO F = treeMapO F ∘ τ`: the induced map of deck groups is the map of trees) | `Andre/OrbStageFunctor.lean` | [L] |

G6 is complete (scheme and orbifold cases); nothing remains open in §11.


## 12. Semi-graphs of anabelioids and the combinatorial Grothendieck conjecture (IUT wall P13)

Sources: [SemiAnbd] S. Mochizuki, *Semi-graphs of anabelioids*, Publ. RIMS 42 (2006), §§1–3;
[CombGC] S. Mochizuki, *A combinatorial version of the Grothendieck conjecture*, Tohoku Math. J.
59 (2007). Neither paper is in `.sources/`. The numbers cited below were **checked** (2026-10-12)
against the author's preprints on his web page (`Semi-graphs of Anabelioids.pdf`, dated October
2005, and `Combinatorial Grothendieck Conjecture.pdf`, dated April 2007; the published numbering
is assumed to agree): [SemiAnbd] Lemma 1.8 (finite groups acting on trees: (ii)(a) fixed vertex
or edge, (b) geodesics, (c) three fixed vertices), Def. 2.1 (semi-graph of anabelioids, `B(𝒢)`),
Def. 2.4 ((i) elevated vertex, (iv) aloof/estranged edge), Prop. 2.6 (commensurability), Cor. 2.7
((i) commensurators `C(Π_H) = Π_H`, (iii) incomparability), Prop. 3.6 (tempered group of a
semi-graph of anabelioids), **Thm. 3.7** ((i) verticial subgroups, (ii) intersections of distinct
verticial subgroups have infinite index, (iii) every compact subgroup lies in a verticial one,
(iv) maximal compact = verticial), Cor. 3.9 (reconstruction of the semi-graph), Example 3.10 and
Cor. 3.11 (curves); [CombGC] Def. 1.1 (PSC type, sturdy), Prop. 1.2 (commensurable terminality),
Def. 1.4 (graphic, group-theoretically verticial/edge-like/cuspidal), **Prop. 1.5** ((i)
incidence, (ii) graphic ⇔ group-theoretically edge-like and verticial), **Thm. 1.6** ((i)
numerically cuspidal ⇔ group-theoretically cuspidal, (ii) graphic ⇔ graphically
filtration-preserving, (iii) for sturdy `𝒢`: verticially filtration-preserving ⇔
group-theoretically verticial). Earlier versions of this section cited [CombGC] Thm. 1.6 for
"graphic ⇔ group-theoretically verticial" (that is Prop. 1.5(ii), with the edge-like condition)
and [SemiAnbd] 3.7(i)/(iv) for W3/W6 (they are Cor. 2.7(i)/Thm. 3.7(ii) and Thm. 3.7(iii)); these
are corrected below. Status legend as at the top of this file.

### 12.0 Scope decisions

* **D1 (anabelioids in group form).** A connected anabelioid is a Galois category; with a fibre
  functor `F` it is `B(Π)` for the profinite group `Π = Aut F`, and `Π` is determined up to inner
  automorphism (Mathlib: `PreGaloisCategory.functorToContAction F : C ≌ ContAction FintypeCat
  (Aut F)`, `Aut F` is profinite). A semi-graph of anabelioids is therefore presented by profinite
  vertex and edge groups and continuous branch homomorphisms (one choice of base points). The
  outer ambiguity (branch homomorphisms are only defined up to conjugation) is recorded, not
  formalized.
* **D2 (the fundamental groups).** The profinite group `Π_𝒢` is defined as the automorphism
  group of the fibre functor on the category `B(𝒢)` of finite `𝒢`-coverings (vertex objects glued
  along closed edges). That `B(𝒢)` is a Galois category, and the description of `Π_𝒢` as the
  profinite fundamental group of a graph of profinite groups, are not formalized: Mathlib has
  neither Bass–Serre theory nor profinite trees. The profinite form of [SemiAnbd] Thm. 3.7 needs the
  fixed point theorem for finite groups acting on *profinite* trees (Zalesskii–Melnikov), which
  is out of reach (**[✗]**).
* **D3 (tempered groups through tree towers).** The tempered group `Π^tp_𝒢` is
  `lim_i Π_i`, where `Π_i` is the Galois group of the universal combinatorial covering of a
  finite Galois covering `𝒢_i → 𝒢`, a discrete group acting on the tree `T_i` (the universal
  covering of the barycentric subdivision of the underlying semi-graph of `𝒢_i`). This is the
  same shape as `andreGroupHomeoLim` (§11.3, G6): `andreGroup ≃ₜ* lim Π_Lv`, `Π_Lv` acting on
  the tree covering `Z̃` of the incidence graph of components and nodes. All group-theoretic
  statements of [SemiAnbd] §3 are therefore proved for an abstract **tree tower** (12.4), with
  the hypotheses that encode "PSC type" made explicit, and then specialised to curves (12.5).
* **D4 (comparison with curves).** The comparison `Π^tp(X) ≅ Π^tp_𝒢` with vertex groups the
  fundamental groups of the tubes of the components (a van Kampen theorem for Berkovich spaces),
  and its admissible version (vertex groups the admissible fundamental groups of the normalised
  components minus the nodes, edge groups `ℤ̂(1)`-type inertia, via log geometry), are **[✗]**:
  the repository has no analytic spaces and no log structures. What is formalized is the
  graph-theoretic half: the stage groups and their trees (G6) and the tree tower of a curve.
  Identifying its verticial subgroups with fundamental groups of components is not attempted.

### 12.1 Semi-graphs (`SemiAnbd/SemiGraph.lean`)

| # | Statement | Status |
|---|---|---|
| S1 | `SemiGraph`: vertices `V`, edges `E`, each edge with two branches `E × Bool`, each branch abutting to a vertex or to nothing (`ζ : E × Bool → Option V`); `IsClosedEdge` (both branches abut), `IsOpenEdge` (cusps: exactly one abuts), `Abuts` | [L] |
| S2 | the incidence (barycentric) graph `incGraph : SimpleGraph (V ⊕ E)` (`v ~ e` iff a branch of `e` abuts to `v`), 2-coloured (`kind`, `kind_ne_of_adj`); `SemiGraph.Connected` | [L] |
| S3 | `SemiGraph.Hom` (vertices to vertices, edges to edges, branches to branches, compatible with `ζ`), `Hom.id`, `Hom.comp`; `Hom.incHom` (map of incidence graphs, `incHom_comp`, colour-preserving `kind_incHom`) | [L] |

### 12.2 Anabelioids and semi-graphs of anabelioids (`SemiAnbd/Anabelioid.lean`)

| # | Statement | Status |
|---|---|---|
| A1 | the anabelioid group of a Galois category with fibre functor: `anabelioidGroup F := ProfiniteGrp.of (Aut F)` and `anabelioidEquiv F : C ≌ ContAction FintypeCat (Aut F)` (Mathlib's `functorToContAction`) | [L] |
| A2 | `SemiGraphOfAnabelioids 𝔾`: profinite groups `vGrp v`, `eGrp e`, continuous branch homomorphisms `br e b v : eGrp e ⟶ vGrp v` for abutting branches (`brHom`) | [L] |
| A3 | `B(𝒢)` = `SemiGraphOfAnabelioids.Cov`: finite `𝒢`-coverings (finite `Π_v`-sets `S_v` with open stabilizers, for each closed edge a `Π_e`-equivariant gluing `S_{v₁} ≃ S_{v₂}`), morphisms, the category, the fibre functor `fibre v₀`, **`Pi v₀ := Aut (fibre v₀)`** | [L] |
| A4 | the verticial homomorphism `vertHom v₀ : Π_{v₀} →* Π_𝒢` (action on `S_{v₀}`, `vertAut`), and `edgeHom` for branches abutting to `v₀` | [L] |
| A5 | `B(𝒢)` is a connected Galois category for connected `𝔾`; `Π_𝒢` is the profinite completion of the graph-of-groups fundamental group | [✗] (D2) |

### 12.3 Trees: fixed points and geodesics (`SemiAnbd/TreeFixedPoint.lean`)

For a tree `T` (Mathlib `SimpleGraph.IsTree`) and a group acting by graph automorphisms.

| # | Statement | Status |
|---|---|---|
| T1 | **gate lemma** `TreeGeom.dist_eq_gate'`: for adjacent `x ~ z` with `z` closer to `y` and `x` closer to `s`, `d(y, s) = d(z, y) + 1 + d(x, s)` (via `eq_of_adj_of_dist_lt`: at most one neighbour is closer to a given vertex) | [L] |
| T2 | **centre of a finite set** `TreeGeom.adj_of_mem_centre`: two different minimisers of the eccentricity `ecc G S x = max_{s ∈ S} d(x, s)` are adjacent; `exists_centre` | [L] |
| T3 | **fixed point theorem** `TreeGeom.exists_fixed`: a group acting by graph automorphisms without inversions (no vertex moved to a neighbour, e.g. colour-preserving on an incidence graph) with a finite nonempty invariant set `S` fixes a vertex within `ecc S x` of every `x ∈ S`; `exists_fixed_of_finite` (finite groups), `exists_fixed_of_bounded` (bounded orbits in locally finite trees) | [L] |
| T4 | **geodesics** `TreeGeom.smul_eq_of_mem_geodesic`: an automorphism fixing `x` and `y` fixes every `w` with `d(x, w) + d(w, y) = d(x, y)` (`eq_of_mem_geodesic`); `exists_adj_geodesic` (the neighbour of `x` towards `y`) | [L] |
| T5 | `TreeGeom.dist_map_le`: non-expanding maps do not increase distances; `finite_ball`: balls of connected locally finite graphs are finite; `isAcyclic_of_rank`: graphs with a rank function and unique parents are acyclic | [L] |

### 12.4 Tree towers: verticial subgroups and [SemiAnbd] §3 (`SemiAnbd/TreeTower.lean`, `SemiAnbd/TreeTowerCompact.lean`)

A **tree tower** over a group `Π`: a cofiltered small category `J`; for `j : J` a group `G j`, a
homomorphism `ρ j : Π →* G j`, a tree `T j` with a 2-colouring (`kind`: vertex/edge type)
preserved by an action of `G j` by graph automorphisms; for `f : j ⟶ k` a map `T j → T k` that is
`ρ`-equivariant and non-expanding (functoriality, `TreeTower.IsFunctorial`, is not required: for
curves, transition maps contract components and the induced vertex maps need not compose; only
W5 uses it). A **system** is a compatible family `s j ∈ T j`;
`Π` acts on systems, and `stab s := {g | ∀ j, ρ j g • s j = s j}`. **Verticial subgroups** are
`stab s` for systems of vertex type, **edge-like subgroups** those of edge type. Hypothesis
**(HI s)** (edge groups have infinite index in vertex groups, "sturdiness"): for every `n` and `j`
there are `f : k ⟶ j` such that for every neighbour `e` of `s k` the subgroup
`{g ∈ stab s | ρ k g • e = e}` has index `> n` (or infinite) in `stab s`. (HI) is the tempered
form of [SemiAnbd] Def. 2.4(i) ("`v` is elevated"), and follows from it (W10); [CombGC]'s
"sturdy" (components of genus `≥ 2`, Def. 1.1(ii), Rem. 1.1.5) plays the corresponding role for
the unramified quotient.

| # | Statement | Status |
|---|---|---|
| W1 | `TreeTower.stab_smul`: `stab (g • s) = g (stab s) g⁻¹`; `ne_of_ne`: systems differing at `j` differ at every `k ⟶ j` | [L] |
| W2 | `TreeTower.exists_adj_fixed_inf`: for systems with `s k ≠ s' k`, `stab s ⊓ stab s'` fixes the neighbour of `s k` towards `s' k` (T4) | [L] |
| W3 | **commensurable terminality** ([SemiAnbd] Cor. 2.7(i), Thm. 3.7(ii)-type; [CombGC] Prop. 1.2(ii)) `TreeTower.commensurator_stab`: under (HI s), `commensurator (stab s) = stab s`; `normalizer_stab` | [L] |
| W4 | **distinct systems give incomparable subgroups** ([SemiAnbd] Thm. 3.7(ii), Cor. 2.7(iii)-type) `TreeTower.eq_of_stab_le`: under (HI s), `stab s ≤ stab s' → s = s'`; `eq_of_stab_eq` | [L] |
| W5 | **fixed systems for bounded subgroups** `TreeTower.exists_le_stab_of_bounded`: with `J` cofiltered, functorial tree maps (`TreeTower.IsFunctorial`) and locally finite trees, if `H ≤ Γ` moves a system `x` by at most `D` at every level, then `H ≤ stab s` for a system `s` with `d(x j, s j) ≤ D` (T3 levelwise, König's lemma `nonempty_sections_of_finite_cofiltered_system`) | [L] |
| W6 | **compact subgroups lie in verticial subgroups** ([SemiAnbd] Thm. 3.7(iii); (iv) "maximal compact = verticial" follows with W4). Mochizuki's proof: a compact `H` has finite images, so fixes a vertex at each level (Lemma 1.8(ii)(a)); total estrangement bounds the fixed sets of nontrivial `H` (≤ 2 vertices joined by an edge) at cofinally many levels; a compatible system is chosen from these finite sets. Formalized as `TreeTower.exists_sys_of_finite_fixSet` (`SemiAnbd/TreeTowerCompact.lean`): in a *functorial* tower, a subgroup fixing a vertex of a map-stable set `P j` at every level, with finitely many fixed vertices in `P` at cofinally many levels, fixes a system with values in `P` (fixed sets intersected with all images of finite deeper fixed sets form an inverse system of finite nonempty sets; König), and `exists_le_stab_of_finite_fixSet`. Unconditional for the abstract tower is impossible: without estrangement-type hypotheses, fixed sets can be infinite and systems need not exist (and without functoriality "systems" are not stable under the inverse-limit argument) | [L] (conditional: functorial; W9 gives the estranged form) |
| W7 | **graphicity skeleton** ([SemiAnbd] Cor. 3.9 / [CombGC] Prop. 1.5(ii) shape): `TreeTower.VertexCorrespondence α` (a bijection `e` of verticial systems with `(HI)`, `TreeTower.VSys`, with `α (stab s) = stab (e s)`); `nonempty_vertexCorrespondence` for `α` mapping verticial subgroups onto verticial subgroups; uniqueness `ext'`, equivariance `e_smul`, group-theoretic adjacency `adjG_iff` (`AdjG s s'`: different, `stab s ⊓ stab s' ≠ ⊥`) | [L] |
| W8 | `VertexCorrespondence.limAdj_iff`: under `PSCAdj` (group-theoretic adjacency of verticial systems ⇔ `LimAdj`, distance `≤ 2` at every level) for both towers, `e` preserves adjacency of the limit trees. This is a direct consequence of the hypothesis; the content is W7 | [L] (conditional on `PSCAdj`) |
| W9 | **estrangement** `TreeTower.Estranged` ([SemiAnbd] Def. 2.4(iv), in the form used in the proof of Thm. 3.7(iii): at cofinally many levels a nontrivial element fixes a set of diameter `≤ 2`); `finite_fixSet_of_estranged` (locally finite trees); **`exists_le_stab_of_estranged`**: in functorial, locally finite, estranged towers every nontrivial subgroup with finite images at all levels lies in `stab s` for a system `s`; **`exists_isVert_le_stab_of_estranged`**: if moreover the maps preserve colours (`PreservesKind`) and elements fixing an edge vertex fix its neighbours (`NoBranchSwap`, "the action is over `𝒢`"), `s` is verticial — the tree-tower form of [SemiAnbd] Thm. 3.7(iii) | [L] |
| W10 | **elevated systems** `TreeTower.Elevated` ([SemiAnbd] Def. 2.4(i), level form: arbitrarily large subgroups `N` of the image `ρ_k(stab s)` in the level group `G k` meeting the stabilizers of all neighbours of `s k` trivially) and **`HI_of_elevated`** (the index estimate of [SemiAnbd] Prop. 2.6: `|N| = [N : N ∩ Stab w] ≤ [ρ_k(stab s) : ρ_k(stab s) ∩ Stab w] = [stab s : stab s ∩ fixAt k w]`) | [L] |
| W11 | **the adjacency hypothesis** `PSCAdj` from Mochizuki-type hypotheses: `limAdj_of_adjG` (estrangement: group-theoretically adjacent ⇒ distance `≤ 2` at all levels, no functoriality needed); `adjG_of_limAdj` (functorial, `NoBranchSwap`, nontrivial stabilizers of eventually-edge-kind systems: the midpoints of two verticial systems adjacent in the limit form an edge-like system `e` with `stab e ≤ stab s ⊓ stab s'`); **`pscAdj_of_estranged`** | [L] |
| W12 | **subsystems of levels** `TreeTower.restrict F` along a functor `F : J' ⥤ J`, `isFunctorial_restrict` (functorial if the maps compose along the image of `F`), `restrictSys`, `stab_le_stab_restrict` | [L] |

### 12.5 The tree tower of a curve (`SemiAnbd/IncidenceTree.lean`, `SemiAnbd/CoverVertex.lean`, `Andre/StageTorsion.lean`, `Andre/StageTree.lean`, `Andre/StageTower.lean`, `Andre/CurveTower.lean`, `Andre/CurveTowerFunctor.lean`, `Andre/CurveTowerFull.lean`, `Andre/CurveTowerNodes.lean`, `Andre/CurveTowerBranches.lean`, `SemistableReduction/NodeReflection.lean`, `SemistableReduction/BranchSwap.lean`, `SemistableReduction/UnfoldedNoSwap.lean`)

| # | Statement | Status |
|---|---|---|
| C1 | `CurveConfig.treeGraph K r`, **`CurveConfig.isTree_treeGraph`**: the tree covering `K.Tree r` of the incidence graph (§11.3, G6.3) with `Tree.Adj` is a tree in Mathlib's sense (acyclic by `isAcyclic_of_rank` with the walk length), 2-coloured by the type of its head (`Tree.kind`, `Tree.kind_ne_of_adj`) | [L] |
| C2 | `instMulActionLoopTree`: the deck group (`Loop`, acting by `translate`) acts by coloured graph automorphisms (`adj_smul_iff`, `kind_smul`, `not_adj_smul`), freely (`eq_one_of_smul_eq`) | [L] |
| C3 | `CurveConfig.eq_one_of_isOfFinOrder`: the combinatorial `π₁` of the dual graph has no torsion (T3); `deck_eq_one_of_isOfFinOrder` for the deck group of `Z̃` (`deckLoopEquiv`), `universalCovering.deck_eq_one_of_isOfFinOrder` (`Andre/StageTorsion.lean`) | [L] |
| C4 | `eq_one_of_isOfFinOrder_of_stageLevel`, `injective_stageLevel_comp_subtype`, `universalObj_injective_stageLevel`: every finite subgroup of a stage group `Π_Lv` embeds into the permutations of `F_L`, i.e. into `Aut_R(B)ᵒᵖ` (`ker_stageLevel` + C3) | [L] |
| C5 | **the stage groups act on the trees of the dual graphs** (`SemiAnbd/CoverVertex.lean`, `Andre/StageTree.lean`): canonical points `canon` (`(η_i, t)` over components, `(s, t)` over special points) and the induced map of vertices `vmap hη f t` (tree coordinate of `f (canon t)`) of a continuous map of tree coverings, **non-expanding** (`vmap_adj`: canonical points specialise to the canonical points of their neighbours, and specialisation in the tree covering moves the tree coordinate by at most one step in the Alexandrov topology of the tree); maps over `ψ : Z → Z'` sending generic points to generic points and preserving/reflecting special points preserve canonical points and sheets and colours (`preservesCanon_of_over`, `preservesSheets_of_over`, `kind_vmap_of_over`), with the composition rules `vmap_comp_of_preservesCanon`/`…Sheets`; homeomorphisms of a curve permute components, generic points and special points (`curveConfig_η_homeo`, `curveConfig_mem_S_homeo`); `treeMap_comp`, `treeMap_id`, **`treeMap_eq_of_fibreMap_eq`** (same map of fibres ⇒ same map of trees: rigidity of connected étale algebras, dominance of `j`, unique lifting); **`autTree : Aut U →* Perm (K.Tree r)`** for `U = universalObj` by coloured graph automorphisms (`adj_autTree_iff`, `kind_autTree`); `UData` (identification of a Galois object with `universalObj`), **`UData.stageTree`**: the stage group acts on the tree | [L] |
| C6 | **the tree tower of a curve** (`Andre/StageTower.lean`, `Andre/CurveTower.lean`): the maps of vertices along morphisms `UData.vmapHom` (non-expanding, equivariant along transitions `vmapHom_treeAut`), **`stageTower hgal hrig D : TreeTower (limGroup Φ 𝒢) (PtGal Φ 𝒢)`**, `curveTower` on `stageLimit` (members of `galW` are universal Galois objects, `nonempty_uData_of_galClassW`), **`andreTower`** on André's group (pull-back `TreeTower.comap` along `andreGroupHomeoLim`). Stage stabilizers of vertices are finite (`UData.finite_stab`: an automorphism fixing a vertex and the level is trivial on fibres, `stageOf_eq_one_of_fixed`; `End_R(B)` is finite), hence **verticial and edge-like subgroups of `lim Π_Lv` and of André's group are compact** (`isCompact_stab`, `isCompact_stab_curveTower`, `isCompact_stab_andreTower`). W1, W2 apply unconditionally, W3, W4, W7 under `(HI)`. Not proved: `(HI)` for curves (C10) and the identification of the verticial subgroups with fundamental groups of components (D4) | [L]; (HI), D4 [✗] |
| C7 | **local finiteness** (`Andre/CurveTowerFunctor.lean`): `CurveConfig.finite_neighborSet` (finitely many components: a vertex has one parent and its children are determined by their last vertex, a component or one of the finitely many special points), `finite_neighborSet_stageTower` | [L] |
| C8 | **functoriality of the curve tower**: `stageTower_map_id`; **`stageTower_map_comp_eq_or_adj`**: `map (f ≫ g) x` and `map g (map f x)` are equal or adjacent (`CurveConfig.vmap_comp_eq_or_adj`: the image of a point of a sheet over a component is a specialisation of the image of the generic point, and specialisation moves the tree coordinate by at most one step), so the tower is functorial up to one step; `UData.NonContracting`, `NonContracting` (the map of tree coverings sends canonical points to canonical points: no component goes to a closed non-special point), **`stageTower_map_comp`** (functorial along non-contracting morphisms) and **`isFunctorial_restrict_stageTower`**: the curve tower restricted to any subsystem `F : J' ⥤ PtGal` of levels with non-contracting transition maps is functorial. **Superseded by C11** (functoriality on all levels from node reflection, no subsystem needed). A *cofiltered, cofinal* non-contracting subsystem is **not expected to exist** in André's tower once wild coverings are present: fix `j₀` in such a subsystem and a type-2 point `ξ` of `X_{j₀}` reducing to a non-special closed point of the model of `j₀` (there are infinitely many); if some finite étale covering has a point of positive genus over `ξ` (resolution of non-singularities, known for Mumford curves over `ℚ̄_p` by Lepage, *Publ. RIMS* 49 (2013) — not checked against the source), a level `l → j₀` of the subsystem dominating it has a component (every semistable model contains the positive-genus points as generic points of components) mapping to the reduction of `ξ`, contradicting non-contraction. Tame coverings alone do admit such subsystems (normalisations of a fixed semistable model; Abhyankar's lemma), but the repository's levels are all W-model levels of all coverings. W5/W6 cannot be run with the "functorial up to one step" maps directly: compatible systems are defined by exact compatibility, and an inverse system along non-functorial maps has no König sections in general | [L]; cofinal non-contracting subsystem not expected (wild coverings) |
| C9 | **W6 and `PSCAdj` for André's group, conditional**: `finite_map_of_isCompact`, `finite_map_of_isCompact_andre` (compact subgroups have finite images in the discrete stage groups); **`exists_le_stab_restrict_andreTower`**: for a cofiltered non-contracting subsystem `F` on which `andreTower.restrict F` is estranged, every nontrivial compact subgroup of André's group fixes a compatible system of vertices; **`pscAdj_restrict_andreTower`**: with moreover `NoBranchSwap` and nontrivial edge-like subgroups, `PSCAdj` holds (so CG3' applies). The hypotheses (estrangement: nontrivial elements of decomposition groups of components fix only small subtrees; no branch inversions; nontrivial node inertia) are the PSC-type properties of the pro-`Σ` admissible tower ([SemiAnbd] Example 2.10: totally elevated, totally estranged); they need the geometry of coverings of the special fibre and are not proved | [L] (conditional) |
| C10 | **(HI) for curves.** By W10 it suffices that vertex systems are elevated. The precise hypothesis is not combinatorial: (HI) concerns the decomposition groups `stab s` of components, not the deck group, so "the dual graph has a cycle" or "the deck group is infinite" (e.g. Tate curves) is irrelevant. **Tame towers, bridges: (HI) fails.** For a system of semistable bridges (components `ℙ¹` with exactly two nodes at every level, e.g. along the skeleton of a Tate curve) in a tower of tame coverings, the decomposition group is the common inertia group of both nodes (`π₁^tame(𝔾_m) = ℤ^{(p')}(1)` is the inertia group at either end), so it fixes the neighbours at every level and `(HI)` fails: `TreeTower.not_HI_of_le_fixAt` (`Andre/CurveTowerFull.lean`) is the formal mechanism. **André's tower, bridges: the counterexample does not apply.** Wild coverings change the picture: if `X` has resolution of non-singularities (C8), every type-2 point, in particular the Gauss point of a bridge, lies under positive-genus points of some covering, and conjugate points of a Galois covering have equal genus; so every vertex system lying over the bridge becomes a *hyperbolic* component at some deeper level, and since `(HI s)` only asks for suitable levels below every level, `(HI)` for André's tower reduces to the hyperbolic case. **Hyperbolic components (not proved).** For a system that is hyperbolic from some level on, `(HI)` follows from elevatedness (W10) once the decomposition group surjects onto (a pro-`Σ`, `p ∉ Σ`, quotient of) the fundamental group of the component minus its nodes, in which the inertia groups of the nodes have infinite index ([SemiAnbd] Ex. 2.10). That surjection is the **missing theorem M2** (specialization of admissible coverings, see C12) | [✗] (tame bridge mechanism [L]: `not_HI_of_le_fixAt`) |
| C11 | **Functoriality of André's tower on all levels from node reflection** (`Andre/CurveTowerFull.lean`). The maps of vertices fail to compose only when a non-special point `z` of a component `C` (the image of a canonical point, e.g. a contracted component) goes to a node while the generic point of `C` does not (C8). `CurveConfig.ReflectsSpecial ψ` (*a point on a single component goes to a special point only if the generic point of its component does*) and **`CurveConfig.preservesSheets_of_reflectsSpecial`**: maps of tree coverings over such `ψ` preserve sheets, hence compose; `uZMap` (map of special fibres), `UData.ReflectsNodes`, `UData.vmapHom_comp_of_reflectsNodes`, `ReflectsNodes` (pointed morphisms), **`stageTower_map_comp_of_reflectsNodes`**, **`isFunctorial_stageTower`**, **`isFunctorial_andreTower`**: if every transition map reflects nodes (`hN`), André's tree tower is functorial on **all** levels (contractions of components to points, even to nodes, are allowed). Consequences, with `hN`: **`exists_le_stab_andreTower`** ([SemiAnbd] Thm. 3.7(iii), system form: estranged ⇒ every nontrivial compact subgroup of André's group fixes a compatible system of vertices of all levels), **`exists_le_stab_andreTower_of_le`** (the same for compact subgroups of a subgroup `Δ`, e.g. the geometric subgroup, assuming only that the tower pulled back to `Δ` is estranged), **`exists_eq_stab_of_maximal`** (3.7(iv), system form: nontrivial maximal compact subgroups are stabilizers of systems; uses C6 compactness), **`pscAdj_andreTower`**, **`isGraphic_iff_andreTower`** (CG3' for André's group against any functorial estranged tower without branch inversions, e.g. André's tower of a second curve). *Why "system form"*: transition maps do not preserve colours (components contracted onto nodes, nodes mapped to smooth points (X3)), so W9's verticial form (`PreservesKind`) does not apply, and it is false as stated: a system `s` with `(HI)` that is of edge kind at some level (a component of a deeper level lying over a node) has a compact stabilizer contained in no `IsVert` stabilizer (`TreeTower.isVert_of_stab_le`, W4). For curves "verticial" must be read as "stabilizer of a system (of vertex kind at all sufficiently deep levels)". **Node reflection is proved (M1, C13)**, so `hN` holds for all transition maps of `galW` and all of these consequences hold without it (`Andre/CurveTowerNodes.lean`) | [L]; `hN` discharged by C13 |
| C12 | **Estrangement, no branch inversions, nontrivial edge-like subgroups for curves: status.** (a) *Arithmetic vs geometric.* `andreGroup` is the arithmetic group (levels include constant extensions). [SemiAnbd] Thm. 3.7 and Cor. 3.11 concern the geometric group (and, for the reconstruction, its pro-`Σ` quotient with `p ∉ Σ`). Estrangement of the arithmetic tower is doubtful: e.g. for a curve with semistable reduction over `K`, a wild inertia element in the decomposition group of a `K`-rational point is expected to act trivially on the fibres of all prime-to-`p` coverings (their points over a `K`-point are tamely ramified), hence trivially on the trees of those levels, so estrangement would have to come from wild levels alone; hence `exists_le_stab_andreTower_of_le` (hypotheses only on a subgroup `Δ`). (b) *Tame part.* For the pro-`Σ` tower of admissible coverings (`p ∉ Σ`) all three properties are [SemiAnbd] Ex. 2.10 (totally estranged: distinct cusp inertia groups of the pro-`Σ` `π₁` of a hyperbolic component meet trivially; edge-like subgroups contain `ℤ_Σ(1)`), given **missing theorem M2** (*specialization of admissible coverings*: every admissible `Σ`-covering of the geometric special fibre of a semistable model lifts to a finite étale covering of `X_{K̄}` whose normalised model realises it; Grothendieck SGA 1 XIII for the smooth part, Saïdi, Compositio 1997 / Mochizuki [Mzk1] §3 for semistable curves — not checked against the sources). The repository has no pro-`Σ` quotient of André's group and no admissible coverings. (c) *Wild part.* For André's full geometric group, estrangement also asks that every nontrivial element of `ker(Δ → Δ^Σ)` (which acts trivially on all tame levels) fix only sets of diameter `≤ 2` at suitable wild levels: a statement about wild coverings of the special fibre (of the same nature as resolution of non-singularities), **missing theorem M4**, not known to us in this form. (d) *No branch inversions*: **proved (M3, C14)** | [✗] (M2, M4); (d) [L] (C14) |
| C13 | **Node reflection (M1)** (`SemistableReduction/NodeReflection.lean`, `Andre/CurveTowerNodes.lean`). *Let `ψ : c₁ ⟶ c₂` be a morphism of projective models over discrete valuation rings `O₁, O₂` with `ψ^*(ϖ₂) ^ a = ϖ₁ ^ m ε` (`a ≥ 1`, `ε` a unit; e.g. both over a common `O`, `ModelCode.exists_rel_of_comp_eq`), `c₂` semistable. If `z` is a smooth point of the special fibre of `c₁`, `η` a generization of `z` which is a generic point of the special fibre, and `ψ z` a node, then `ψ η = ψ z`* (**`ModelCode.map_eq_of_isNodePt`**). No Zariski main theorem and no dominance are needed. Proof (ring form **`comap_eq_of_isNodeAt`**): base change the node chart `u v = ϖ₂ ^ n` at `ψ z` to a common étale neighbourhood `E = C_z ⊗ C_y` of `z` and of a point of `O₁[X]`; in `E_𝔰`, `ϖ₁` generates a prime (the special fibre of `E` is étale over the normal domain `κ[X]`, `isPrime_map_localization_of_etale`) and is a non-zero-divisor (flatness), so `u^a v^a = ϖ₁ ^ N · unit` with `u, v` in the maximal ideal forces `u, v ∈ ϖ₁ E_𝔰` (**`mem_span_of_mul_eq_pow_mul`**, `exists_prime_of_etale_polynomial`); the prime `P = ϖ₁ E_𝔰 ∩ E` lies over `η` (going down for the flat map `A → E`, minimality of `η`) and over the point of `ψ z` in the node chart (`u, v ∈ P`, quasi-finiteness: **`eq_of_le_of_u_v_mem`**). For André's tower: **`WData.map_eta_eq`**, **`WData.reflectsSpecial`** (transport along `WData.mem_Z_iff`, `WData.compSet`, `NoLoops` for the source, `nodeOfTwoComponents` for the target, uniformizers related through `O`: `WData.exists_rel`), `curveData` now chosen with W-model data (`curveData_isW`), **`reflectsNodes_curveData`**; hence, unconditionally, **`isFunctorial_andreTower_galW`**, and under estrangement alone **`exists_le_stab_andreTower_of_estranged`**, **`exists_le_stab_andreTower_of_le_estranged`**, **`exists_eq_stab_of_maximal_of_estranged`**, `pscAdj_andreTower_of_estranged`, `isGraphic_iff_andreTower_of_estranged` | [L] |
| C14 | **No branch inversions (M3)** (`SemistableReduction/BranchSwap.lean`, `SemistableReduction/UnfoldedNoSwap.lean`, `Andre/CurveTowerBranches.lean`). Algebra (**`not_branch_swap`**): if `x - a = β ϖ'^α t` with `t` residually transcendental at `W₁` and `t / ϖ'^N ∈ W₂` (`N ≥ 1`; Gauss points with centre `a` and radii `|β ϖ'^α| > |β ϖ'^(α+N)|`), no field endomorphism `σ` of `L` fixing `x` and a subfield `K₀` (with `K'/K₀` algebraic, `ϖ₀ ∈ K₀` a power of `ϖ'` up to a unit) satisfies `g ∈ W₂ ↔ σ g ∈ W₁`: `σ` preserves absolute values of constants (`valuation_map_eq`), so `|x - σa|_{W₁} = |x - a|_{W₂} < |β ϖ'^α|`, and the residue of `t` at `W₁` would be that of the algebraic element `(σ a - a)/(β ϖ'^α)` (`not_valuation_sub_lt_one`). Geometry (**`CrossingSource.exists_branches_not_swapped`**): at a node `y` of an unfolded split W-model without loops, the two branches `v₁ ≠ v₂` (the only components through `y`, `two_components`) carry such centre valuations (`exists_unfoldedNodeGerm`), and an endomorphism `τ` with `j ≫ τ = Spec σ ≫ j` mapping `v₁` onto `v₂` would give `σ⁻¹(W₁) = W₂` (`IsCentre.comap`, `centreDetermines_gp`). For André's tower: the automorphism `fracEnd` of the function field of a tempered automorphism fixes `x ∈ R` and `K` (`WData.j₁_comp_wMap`, `fracEnd_xL`, `fracEnd_algebraMap_K`), so **an automorphism fixing a special point fixes the components through it** (**`WData.compHomeo_eq_of_fixed`**); an edge vertex of the tree has one neighbour over each of them (`Tree.eq_nbr`, `autVmap_head_inr`, `autVmap_head_inl`, `autTree_adj_fixed`), whence **`noBranchSwap_curveTower`**, **`noBranchSwap_andreTower`** (unconditional), **`pscAdj_andreTower_of_estranged'`**, **`isGraphic_iff_andreTower_of_estranged'`** and **`isGraphic_iff_andreTower_andreTower`** (CG3' between the André groups of two curves) under estrangement and nontrivial edge-like subgroups only | [L] |

### 12.6 The combinatorial Grothendieck conjecture (`SemiAnbd/CombGC.lean`, items CG1–CG4)

[CombGC] Prop. 1.5(ii) (checked): let `𝒢`, `ℋ` be semi-graphs of anabelioids of (pro-`Σ`) PSC
type and `α : Π_𝒢 ≅ Π_ℋ` an isomorphism of profinite groups. Then `α` is **graphic** (it arises
from an isomorphism of semi-graphs of anabelioids, Def. 1.4(i)) if and only if it is
**group-theoretically edge-like and group-theoretically verticial** (it maps the edge-like, resp.
verticial, subgroups onto the edge-like, resp. verticial, subgroups, Def. 1.4(iv)). [CombGC]
Thm. 1.6 (checked) is the "criterion for graphicity": (i) numerically cuspidal ⇔
group-theoretically cuspidal; (ii) graphic ⇔ graphically filtration-preserving (on the
abelianizations of all finite étale coverings); (iii) for sturdy `𝒢`, `ℋ`, an isomorphism of the
unramified quotients is verticially filtration-preserving ⇔ group-theoretically verticial. The
tree-tower statement CG3 below is the tempered analogue of Prop. 1.5(ii) in which the edge-like
condition is replaced by the adjacency hypothesis `PSCAdj` (edges are recovered as group-theoretic
adjacency); Thm. 1.6 (filtrations, weights) is not formalized.

| # | Statement | Status |
|---|---|---|
| CG1 | `TreeTower.IsGroupTheoreticallyVerticial α`, `TreeTower.IsGraphic α` (a vertex correspondence preserving `LimAdj`) | [L] |
| CG2 | `IsGraphic.isGroupTheoreticallyVerticial` (the easy direction) | [L] |
| CG3 | `isGraphic_of_isGroupTheoreticallyVerticial`, `isGraphic_iff_isGroupTheoreticallyVerticial`: verticial ⇔ graphic for tree towers under `PSCAdj` (W7 + W8); [CombGC] Prop. 1.5(ii)-type | [L] (conditional on `PSCAdj`) |
| CG3' | **`isGraphic_iff_of_estranged`**: the same for functorial, estranged towers without branch inversions whose edge-like subgroups are nontrivial (W11: these imply `PSCAdj`) | [L] (conditional on these hypotheses) |
| CG4 | the profinite statement (needs profinite trees, D2) and the PSC-type hypotheses for curves (D4) | [✗] |

### 12.7 Status of P13

Formalized: semi-graphs and semi-graphs of anabelioids in group form with `B(𝒢)` and `Π_𝒢`
(S1–S3, A1–A4); the fixed point theory of groups acting on trees (T1–T5); tree towers with
verticial subgroups, commensurable terminality, incomparability, fixed systems of bounded
subgroups and vertex correspondences (W1–W5, W7, W8); the tree-tower form of [SemiAnbd]
Thm. 3.7(iii) ("compact ⇒ verticial") for functorial estranged towers (W6, W9), (HI) from
elevatedness (W10), `PSCAdj` from estrangement, no branch inversions and nontrivial edge-like
subgroups (W11), subsystems of levels (W12); the tree-tower form of the combinatorial
Grothendieck conjecture (CG1–CG3, CG3'); for curves, the tree of the dual graph, torsion-freeness
of its `π₁`, finite subgroups of stage groups, the action of the stage groups on the trees and the
tree tower `andreTower` on André's group, whose verticial and edge-like subgroups are compact
(C1–C6); local finiteness, functoriality up to one step and along non-contracting morphisms
(C7–C9); **functoriality of André's tower on all levels from node reflection** and, with it,
[SemiAnbd] Thm. 3.7(iii)/(iv) in system form for André's group and its subgroups, `PSCAdj` and
CG3' for André's group (C11); **node reflection M1** (C13) and **no branch inversions M3** (C14),
both unconditional; the tame-bridge mechanism against (HI) (C10). Theorem numbers of
[SemiAnbd], [CombGC] checked against the author's preprints (§12, Sources). Conditional: W3, W4,
W7 need `(HI)`; W8, CG3 need `PSCAdj`; W5, W6, W9, W11 need functoriality (proved for André's
tower, C13).

**What is unconditional for curves, and what is missing (2026-10-12, after M1 and M3).**
Unconditional for André's tower (smooth affine curves `Spec R`, `R` a domain, over a complete
discretely valued `K` of characteristic `0` with perfect residue field of characteristic
`p > 0`, scheme case `A = 1`):
C1–C9, **functoriality on all levels** (`isFunctorial_andreTower_galW`, from M1) and **no
branch inversions** (`noBranchSwap_andreTower`, M3). Conditional on **estrangement alone**:
every nontrivial compact subgroup of André's group (or of a subgroup `Δ`, assuming the
estrangement of the tower pulled back to `Δ`) fixes a compatible system of vertices of all
levels, and nontrivial maximal compact subgroups are stabilizers of systems
(`exists_le_stab_andreTower_of_estranged`, `exists_le_stab_andreTower_of_le_estranged`,
`exists_eq_stab_of_maximal_of_estranged`). Conditional on **estrangement and nontrivial
edge-like subgroups**: `PSCAdj` (`pscAdj_andreTower_of_estranged'`) and CG3', also between the
André groups of two curves (`isGraphic_iff_andreTower_of_estranged'`,
`isGraphic_iff_andreTower_andreTower`). `(HI)` is still needed for W3, W4, W7. The exact
remaining hypotheses, as stated in Lean:

* `(andreTower V hV hp hR).Estranged` (resp. `((andreTower V hV hp hR).comap Δ.subtype).Estranged`
  for a subgroup `Δ`, e.g. the geometric one);
* `∀ e : (andreTower V hV hp hR).Sys, (∀ j, ∃ k (_ : k ⟶ j), kind k (e.1 k) = false) →
  TreeTower.stab e ≠ ⊥` (nontrivial edge-like subgroups);
* for W3/W4/W7: `(andreTower V hV hp hR).HI s`.

The missing theorems behind them:

* **M1** (node reflection, C11): **proved** (C13). The proof is local commutative algebra
  (étale node chart pulled back to an étale neighbourhood of a smooth point, divisibility by the
  prime `ϖ`, going down and quasi-finiteness of étale maps); no Zariski main theorem is needed.
* **M2** (specialization of admissible coverings, C10, C12): lifting admissible `Σ`-coverings
  (`p ∉ Σ`) of the special fibre to coverings of `X_{K̄}`; gives (HI) for hyperbolic components,
  estrangement and nontrivial edge-like subgroups for the tame part ([SemiAnbd] Ex. 2.10).
* **M3** (no branch inversions, C12): **proved** (C14), from the x-line structure of unfolded
  W-models: the two branches of a node restrict to Gauss points of the x-line with the same
  centre and different radii, and automorphisms fix `x` and preserve radii of constants.
* **M4** (wild estrangement, C12): small fixed sets, at suitable wild levels, of the elements of
  the geometric group acting trivially on all tame levels; together with resolution of
  non-singularities (which reduces (HI) for semistable bridges to the hyperbolic case, C10) this
  is the input specific to André's full tower. Not known to us in this form. Precise statement
  (`WildEstrangement`), reduction of the consumers to it, necessary conditions and the line case:
  §12.10. There also: the tame half at the rigid levels is proved (`tameEstrangement_rigid`), and
  relative to them M4 is exactly the estrangement of the elliptic elements
  (`EllipticEstrangement`, `wildEstrangement_rigid_iff`), the whole remaining input for Thm.
  3.7(iii)/(iv) (`exists_le_stab_andreTower_of_elliptic`). For Tate curves (E12–E15): elliptic
  elements lie in `Π^tp_Y`, elements with `χ_Y ≠ 0` are estranged unconditionally, and the
  remaining input is `TateWildPart` (elliptic elements of `Π^tp_Ÿ`) plus `TateInvolutionPart`
  (`estranged_comap_andreTower_iff_tate`); by E16 the involution part follows from the wild part
  (involutions of `Π^tp` do not move `√(x − e)`), so the whole remaining input is `TateWildPart`
  (`estranged_comap_andreTower_iff_tateWild`).

Out of reach: A5 and CG4 (Galois-category structure of `B(𝒢)`, profinite trees); D4 (verticial
subgroups as fundamental groups of components; analytic or log geometry).

### 12.8 Plan for M2 (specialization of admissible coverings), step 3 of the IUT wall roadmap

**Statement (SGA 1 XIII 2.10; Saïdi, Compositio 1997; [Mzk1] §3).** Let `O` be a complete DVR with
residue characteristic `p`, `𝒳/O` a proper semistable curve with smooth generic fibre, and
`Y_s → 𝒳_s` an *admissible* covering of degree prime to `p`: finite, étale over the smooth locus of
`𝒳_s` (and the cusps, tamely), and at every node `uv = 0` locally of the form
`s^e = u, t^e = v` with the same index `e` on both branches. Then after a finite extension `O'/O`
(of ramification index divisible by the indices `e`) there is a finite étale covering
`Y_{K'} → 𝒳_{K'}` whose normalised model has special fibre `Y_s` (as a covering of `𝒳_s`), and the
lift is unique up to unique isomorphism.

**Standard proof and what it needs in Lean.**

| # | Step | Needs | Status |
|---|---|---|---|
| M2.1 | **Local model at a node** (`SemistableReduction/Node.lean`, `TameLocal.lean`, `KummerNodeEtale.lean`): `B = O'[s,t]/(st − π)` over the node ring `A = O'[u,v]/(uv − π^e)` via `u ↦ s^e`, `v ↦ t^e`; `B` is finite over `A`, carries the `μ_e`-action `s ↦ ζs, t ↦ ζ⁻¹t` over `A`, is étale over `A[1/u]` (and `A[1/v]`), and its special fibre is the admissible covering `s^e = u`, `t^e = v` of the two branches | commutative algebra | [L]: `Node.kummer_finite`, `Node.kummer_injective`, `Node.kummer_isIntegralClosure` (existing); new: `KummerEtale.rot` (`rot_mul`, `rot_one`: the `μ_e`-action), `KummerEtale.etale` (`B_s` standard étale over `A_u` for `e` invertible, `presentation`); the special-fibre description is immediate (not stated separately) |
| M2.2 | **Lifting étale algebras** along a `ϖ`-adically complete ring `Â` (topological invariance of the étale site / Hensel): finite étale `Â/ϖ`-algebras lift to finite étale `Â`-algebras, uniquely up to unique isomorphism (uniqueness: `Algebra.FormallyEtale`) | existence of lifts is not in Mathlib | **monogenic case [L]** (`SemistableReduction/EtaleLiftMonogenic.lean`): `EtaleLift.exists_lift` (a monogenic étale `A/I`-algebra `(A/I)[X]/(f₀)` lifts to the finite free étale `A[X]/(f)`, `f` a monic lift, with `B/IB ≅ B₀`), via `map_le_jacobson` (`IB ⊆ J(B)` for integral `B`), `isUnit_of_isUnit_mk`, `etale_of_isUnit`; **monogenic uniqueness [L]** (`SemistableReduction/EtaleLiftUnique.lean`): `EtaleLift.equivOfLift` (two monic étale lifts of the same `f₀` give `A[X]/(f) ≃ₐ[A] A[X]/(g)`), via `CompleteFree.isAdicComplete_map` (a finite free `A`-algebra is `IB`-adically complete, hence Henselian), Hensel lifting of the root (`exists_hom`) and `eq_of_isRoot_of_sub_mem` (simple roots congruent mod `J(B)` agree); uniqueness of the isomorphism among maps lifting the root mod `IB`: `hom_eq`; **general uniqueness [L]** (`SemistableReduction/EtaleLiftHom.lean`, 2026-10-17): for any formally étale `R`-algebra `A` and `J`-adically complete `S`, `EtaleLift.homEquiv : (A →ₐ[R] S) ≃ (A →ₐ[R] S ⧸ J)` (lifts to `S/J^{n+1}` by formal smoothness/unramifiedness along nilpotent kernels, assembled by `IsAdicComplete.liftAlgHom`), hence `EtaleLift.algEquivOfQuot`: formally étale `B`, `B'` complete along `I` with `B/IB ≃ B'/IB'` are isomorphic by the unique lift — the overlap uniqueness needed in M2.3; **general existence [L]** (`SemistableReduction/EtaleLiftExists.lean`, 2026-10-17): `EtaleLiftExists.exists_finite_etale_lift` — for `A` Noetherian and `I`-adically complete, every finite étale `A/I`-algebra `S₀` is `B/IB` for a finite étale `A`-algebra `B` (Stacks 09ZL, essential surjectivity): a global étale presentation of `S₀` (standard smooth of relative dimension `0`) is lifted to `A`, giving an étale `C' = (A[x]/(f))[1/Δ]` (`etale_loc`) with `C'/IC' ≅ S₀` (`quotLocEquiv`); `B` is the `IC'`-adic completion of `C'`: flat, finite by complete Nakayama (`CompleteFinite.finite_of_finite_quotient`, Stacks 031D), unramified by Nakayama on `Ω_{B/A}` (`formallyUnramified_of_quotient`); **completeness of finite algebras [L]** (`SemistableReduction/CompleteFinite.lean`): `CompleteFinite.isAdicComplete_of_finite` (Stacks 031B + Krull), so over a complete Noetherian base the completeness hypotheses of `algEquivOfQuot` are automatic (`CompleteFinite.finiteEtaleEquivOfQuot`), and reduction is fully faithful on finite étale algebras (`CompleteFinite.finiteEtaleHomEquiv`), so with existence it is the equivalence of Stacks 09ZL for complete Noetherian `(A, I)` |
| M2.3 | **Formal patching**: glue the lifts of the smooth affine pieces (M2.2) and of the node neighbourhoods (M2.1, after completion) into a compatible system of finite coverings of `𝒳_n = 𝒳 ⊗ O'/ϖ^{n+1}` (flat over `ℙ¹`, see M2.4; for the Tate model the nodes `p`, `q` have Zariski-local coordinates `u = w`, `v = (s(s+1) − b₆w²)/((1 + b₄w²)ε)` with `uv = ϖⁿ`, `TateNormal.nodeGerm_chart_zero`); uses the uniqueness of lifts on overlaps and the tameness (the `μ_e`-torsor structure is rigid) | M2.1, M2.2, gluing of finite algebras along affine covers | **level-`n` étale lifts [L]**: `CompleteFinite.isAdicComplete_of_pow_eq_bot` (complete for a nilpotent ideal), `EtaleLiftExists.exists_finite_etale_lift_of_pow_eq_bot` (FEt lifts along `O/ϖⁿ⁺¹ → O/ϖ`-type thickenings); **Zariski descent [L]** (`SemistableReduction/ZariskiAlgebraDescent.lean`, generic): `ZariskiDescent.Datum` (algebras over the basic opens `D(∏_{j∈J} s_j)`, functorial localizing restrictions — no separate cocycle), `Datum.glued`, `isLocalization_eval` (the glued algebra localizes to each piece), `finite_glued`, `flat_glued`, `flat_glued_of` (flat over a base, e.g. a chart of `ℙ¹`), `bijective_lift`/`liftEquiv` (uniqueness, Stacks 00EK); **formal glueing [L]** (`SemistableReduction/FormalGlueing.lean`, generic): for `R → S` flat with `S = R + fᵏS`, `P` over `R_f`, `N` over `S` without `f`-torsion, `Q = N_f = S ⊗_R P`: `FormalGlueing.glued` `= P ×_Q N`, `isLocalization_fst` (localizes to `P`), `isBaseChange_snd` (base change to `S` is `N`; essential surjectivity in Stacks 05ES, elementwise proof), `finite_glued` (finite if `P` is finite over `R_f`, `N` over `S` and `R/fᵏ ↪ S/fᵏS`), `flat_glued_of` (flat over a base `A → R`, e.g. a chart of `ℙ¹`, if `P` and `N` are), `bijective_liftGlued` (uniqueness: an algebra localizing to `P` and base-changing to `N` compatibly is the glued one), `isBaseChange_snd_completion`, `finite_glued_completion` (`S` the `f`-adic completion of a Noetherian `R`, Stacks 05ET); **admissible coverings [L]** (`SemistableReduction/AdmissibleCovering.lean`): `Admissible.Covering` — the scheme-theoretic, chart-wise notion following [SemiAnbd] Ex. 3.10, Cor. 3.11 and [Mzk1] §3 (a finite `R`-algebra, étale over `D(f)`, `V(f)` = nodes and marked points, formally Kummer along `V(f)`: `R̂ ⊗ C ≅ ∏_j (R̂/(1−ε_j)) ⊗_{k[u,v]/(uv)} k[s,t]/(st) × ∏_i (R̂/(1−δ_i))[t']/(t'^{e'_i} − t)`, `u = s^{e_j}`, `v = t^{e_j}`, the same tame index on both branches, tame ramification over the marked points, w.r.t. given formal coordinates; checked against [Mzk1] §3.5, §3.9 (1′A), (1′B), §3.11, §3.23 (2026-10-18): it is (1′) in split form — [Mzk1] works in the strict henselization, so it also allows constant unit twists and separable residue extensions at the nodes, which disappear after a finite separable constant extension; for the geometric special fibre the notions agree (not formalized)); **Kummer node over the punctured neighbourhood [L]** (`NodeCoeff.lean`, `KummerNodePunctured.lean`): the node `O[u,v]/(uv − a)` has the monomial basis over any `O` (`Node.coeff_injective`), `u^e + v^e` is a nonzerodivisor, so `u + v` is a nonzerodivisor on `S ⊗_A B` for `S` flat over `A` (`KummerEtale.eq_zero_of_mul_eq_zero_tensor`), and `B_{u+v}` is étale over `A_{u+v}` (`KummerEtale.etale_away`, `e` invertible); **level-`n` patching [L]** (`FormalPatchLevel.lean`, `KummerPatch.lean`): for `J` nilpotent, a map into a flat module bijective modulo `J` is bijective (`FormalPatchLevel.bijective_of_mod`, via `ker β ∩ JM = J ker β`), so an identification `α₀ : P → N_f/J` (formally étale `P` over `D(f)`) whose `R̂`-linear extension is bijective mod `J` lifts to `α : P → N_f` with `R̂ ⊗_R P ≅ N_f` (`isBaseChange_lift`); the patched algebra is finite, localizes to `P`, completes to `N` (`finite_patch`, `isLocalization_patch`, `isBaseChange_patch`); for the Kummer algebra `N = R̂ ⊗_A B` (`R̂` flat over `A`, `f ↦ u + v`) all hypotheses except `α₀` hold (`KummerPatch.patch_spec`); **`α₀` from the special fibre [L]** (`FormalPatchEquiv.lean`, `FormalPatchReduction.lean`): any `R̂`-algebra isomorphism `Φ : (R̂ ⊗_R P)/J ≅ N_f/J` gives `α₀ = alphaOfEquiv Φ` satisfying `hsurj`, `hinj`; `specialFibreEquiv σ κ` builds `Φ` from `σ : P/JP ≅ C_f` (the étale lift of the special-fibre covering `C` on `D(f)`) and `κ : R̂ ⊗_R C ≅ N/JN` (tensor/quotient/localization identifications); **Tate chart near the nodes [L]** (`Andre/TateNodeChart.lean`, `QuadraticNodeChart.lean`, `QuadNodeLevel.lean`): `TateNormal.quadChartEquiv` (`(A[S]/(S²+S−c))[1/D] ≅ (chart 0)[1/D]`, `D = 1 + b₄w²`, via `nodeToL_injective`, `quadToL_injective` and equal images in `L`), `QuadNodeLevel.equiv` (its reduction mod `I` is the quadratic node chart over `A π e`, `π^e = ϖⁿ mod I`), `QuadNode.flat_hat` (the completion along `f = u + v` of a quadratic node chart is flat over `A π e`, so `KummerPatch` applies); **products [L]** (`FormalPatchProd.lean`): no `f`-torsion, `(∏_j N_j)_f = ∏_j (N_j)_f` and its flatness over `R̂` pass to finite products of formal models; `S/(1 − ε)` is flat over `A` if `S` is (`flat_quotient_one_sub`, the bases of the Kummer factors); a Kummer factor `S ⊗_A B` over any `A`-flat base is finite, without `(u+v)`-torsion, and flat over `S` away from the node (`KummerFactor.lean`); `S ⊗_R C ≅ S' ⊗_{R/J} C` for `S' = S/JS` and an `R/J`-algebra `C` (`TensorQuotBase.equiv`); `Node O a ⧸ I ≅ Node (O/I) (a mod I)` (`Node.quotEquiv`); **`κ` and the level-`n` patch of an admissible covering [L]** (2026-10-18): `CompletionQuot.ψ` (for `R` Noetherian the completion `R̂ → (R/J)^∧` is surjective with kernel `JR̂`, Stacks 00MA, via `AdicCompletion.map_exact`), `TensorQuotTensor.equiv` (`(S ⊗_A B)/K ≅ S' ⊗_{A'} B'` along compatible surjections), `Node.baseMap`/`Node.ker_baseMap` (reduction `O[u,v]/(uv−a) → k[u,v]/(uv−θa)` with kernel `(ker θ)·Node`); `AdmissibleLift.pieceEquiv` (a lifted Kummer factor `(R̂/(1−ε̃)) ⊗ O[s,t]/(st−π)` reduces to `Admissible.KummerPiece`), `AdmissibleLift.kappa` (**`κ : R̂ ⊗_R C ≅ N/JN`** for an admissible covering without marked points and lift data `KummerLift`: deformation parameters `π_j`, formal node coordinates `χ_j` over `O` reducing to `φ`, lifted idempotents), **`AdmissibleLift.patch_spec`** (`AdmissiblePatch.lean`: with `R̂` flat over the node rings, `χ_j(u+v) = f`, `O` local, `J` nilpotent and a formally étale lift `P` of `C_f`, the patched algebra is finite, equal to `P` on `D(f)` and to the lifted Kummer model `N = ∏_j (R̂/(1−ε̃_j)) ⊗ O[s,t]/(st−π_j)` along the nodes); **compatibility in `n` [L]** (`FormalGlueingQuot.lean`, generic): `FormalGlueingQuot.equiv` — for `R` Noetherian and an `R`-algebra `R'` with surjective structure map `q` (kernel `I`; e.g. the chart of the next lower level), glueing data over `R` and over `R'` related by surjections `ρP`, `ρN` with kernels `IP`, `IN` (`ρN` semilinear over the completion map `R̂ → R'^∧`, `CompletionSurj.ψ`: surjective with kernel `IR̂`, Stacks 00MA via `CompletionQuot`) and compatible with `α`, `α'` give `R' ⊗_R G ≃ G'` (via `bijective_liftGlued` over `R'`; `isBaseChange_of_surjective`, `IsBaseChange.of_comp`); **Tate lift coordinates [L]** (`QuadNodeLift.lean`): on the quadratic node chart, `QuadNode.χ` (node coordinates of any index `e'` with `π'^{e'} = π^e`), `flat_χ`, `χ_fA` (the `hflat`, `hf` hypotheses of `patch_spec`); **étale lift over `D(f)` [L]** (`AdmissibleEtaleLift.lean`, 2026-10-18): `AwayLift.exists_lift` (`R_f/JR_f ≅ (R/J)_f̄`, so `C_f` is finite étale over it; `exists_finite_etale_lift_of_pow_eq_bot` over `R_f` gives `P` formally étale over `R`, finite over `R_f`, `P/JP ≅ C_f`); **node charts [L]** (`QuadNodePatch.lean`): for any chart `R` over the node ring `A = O[u,v]/(uv−π^e)` with `R̂` flat over `A` (the quadratic node chart: `QuadNode.nodeChart_hyps`), `NodeChart.φ` (formal node coordinates `u, v ↦ ū, v̄` of the special fibre), `NodeChart.hχ` (`ψ ∘ χ = φ ∘ nodeCongr ∘ baseMap`, checked on `O, u, v`), `NodeChart.kummerLift`, **`NodeChart.patch_spec`** (an admissible covering of the special fibre without marked points, with `π'_j^{e_j} = π^e`, has lift data and an étale lift `P` such that the patched algebra is finite, equal to `P` on `D(f)` and to the Kummer model along the nodes); **marked points [L]** (`AdmissibleCusp.lean`, `AdmissibleCuspPatch.lean`): lifted cusp factors `(R̂/(1−δ̃))[X]/(X^e − t̃)`, `cuspEquiv` (reduction to `Admissible.CuspPiece`, via `AdjoinRoot.quotEquivQuotMap`), free/finite/flat after localization, no `f`-torsion if `f` is regular on `R̂`; `kappaF`, **`patch_specF`** (patching with Kummer and cusp factors, `CuspLift`); **levels [L]** (2026-10-18, continuation 10; `FormalPatchCompat.lean`, `CompletionMap.lean`, `CompletionSurj.lean`, `CoveringTransport.lean`, `KummerReduce.lean`, `LevelStep.lean`, `LevelEtale.lean`, `LevelModel.lean`): `FormalPatchCompat.hcompat` (the `hcompat` of `FormalGlueingQuot.equiv` for lifted identifications `α = lift α₀`, `α' = lift α₀'` holds once it holds modulo `J'`, by uniqueness of lifts out of the formally étale `P`; `ρQ` the localization of `ρN`), `CompletionMap.map`/`equiv` (completions are functorial in ring maps), **`Admissible.Covering.transport`** (an admissible covering of `(R₁, f, φ, ψ)` transported along a `k`-algebra isomorphism `e : R₁ ≃ R₂` with `e f = f₂` to `(R₂, f₂, Ê ∘ φ, Ê ∘ ψ)`), `KummerLift cov π` (deformation parameters as a parameter, shared by all levels); `KummerReduce.ρF` (reduction `NF → NF'` of the full lifted model of Kummer and cusp factors along `R → R'`, surjective with kernel `I·NF`, `R`-linear, semilinear over `ψ`); `LevelStep.square` (`ψ_{R'} ∘ ψ_q = Ê ∘ ψ_R` on `R̂`, for the special-fibre isomorphism `e` induced by `q`), `eq_idem` (lifted idempotents of consecutive levels agree, Stacks 00J9), `pieceEquiv_ρ`, `cuspEquiv_ρc` (the reduction equivalences of the factors commute with `ρ` and the transport); `LevelBase.lean` (all levels carry transports `cov₀.transport e_n` of one base covering `cov₀` of `R₀`, so they share algebra, indices and ramification definitionally; `square_base`, `pieceEquiv_ρ_base`, `cuspEquiv_ρc_base`; `Admissible.hatEquiv_trans`, `hatEquiv_symm`, `transport_kummer_one_tmul`); `LevelStep.ρP` (`LevelEtale.lean`: the étale lifts `P`, `P'` of consecutive levels: `ρP : P → P'` lifting `P/JP ≅ C_f ≅ P'/J'P'`, `R' ⊗_R P ≅ P'` (`bijective_g`), `surjective_ρP`, `ker_ρP = IP`); `kappaF_one_tmul` (the comparisons `κ` of consecutive levels are compatible), **`hmod`** (the patching data `α₀ = alphaOfEquiv (specialFibreEquiv σ κ)` agree modulo `J'`, via `FormalPatchLevel.alphaOfEquiv_spec`), **`LevelStep.stepEquiv`** (`R' ⊗_R G_{n+1} ≃ₐ[R'] G_n` for the patched algebras of the transports of an admissible covering `cov₀`, with Kummer and cusp factors, at consecutive levels, given lift data related by reduction); **tower [L]** (continuation 11): `KummerFactorQuot.lean` (at a finite level the formal neighbourhood is killed by `I = (ϖⁿ⁺¹)`, so it is never flat over the node ring of the DVR; `KummerFactorQuot.equiv`: `S ⊗_A B ≃ S ⊗_{A_I} B_I` for an algebra `S` over the reduced node ring `A_I = (O/I)[u,v]/(uv − π̄^e)`, via `TensorQuotTensor.equiv`; `eq_zero_of_mul_eq_zero`, `flat_localization` for `S` flat over `A_I` only; `KFlat I χ` (node coordinates flat modulo `I`), `KFlat.of_flat`; the flatness hypotheses of `noTorsion`, `flat_loc`, `patch_spec`, `patch_specF`, `stepEquiv` weakened to `KFlat`), `LevelTower.lean` (`LevelStep.stepEquiv₂`: the step for any target element `f₂` with `q f = f₂`; `ker_includeRight`: `G → R' ⊗_R G` has kernel `(ker q) G`, Mathlib `Algebra.TensorProduct.rTensor_ker`; `trans₂`, `surjective_trans₂`, `ker_trans₂`), `LevelTowerData.lean` (`LevelTower.Level n`: patching data of the transported covering `cov₀.transport (e n)` at level `n`; `Level.spec`; **`LevelTower.tr`**: transition maps `G (n+1) → G n` of the tower, surjective with kernel `(ker q_n) G (n+1)`, `tr_algebraMap`; `LevelStep.eq_idem₂`), `LevelTowerMk.lean` (`LevelTower.mkLevel`: the level data from node coordinates `χ n`, cusp coordinates `t n` compatible under `ψ₂`, idempotents and étale lifts `P n` chosen independently at each level (`exists_idem_lift`, `AwayLift.exists_lift`), the idempotents automatically compatible (`hεε_mk`, `hδδ_mk`); **`trMk`**, `surjective_trMk`, `ker_trMk`, `spec_mk`); **Tate instance of the tower [L]** (`QuadNodeTower.lean`): levels `R n = R̄/ϖⁿ⁺¹R̄` of the quadratic node chart `R̄ = QuadNode.R π e c D` over the base `O` (all lift data over the same `O`), `eqv n : R̄/J ≃ₐ[k] R n/J` (compatible with the surjections and with `f = u + v`), `φT_eq` (the transported node coordinates of the special fibre of `R̄` are those of `R n`), node coordinates `χn` (`NodeChart.χ` at every level, compatible under `ψ₂`: `hcχ`), cusp coordinate `X ↦ τ̄` (`ψb`, `tn`, `hct`), **`kflat`** (the node coordinates at level `n` are flat modulo `ϖⁿ⁺¹`: `QuadNodeLevel.equiv` and `QuadNode.flat_hat` over `O/ϖⁿ⁺¹`, transported along the completion isomorphism `CE`), `hreg` (`u + v` regular on `R̂_n`, `KFlat.eq_zero_of_mul_eq_zero`), `hJ` (`J^{n+1} = 0` if `ker θ ⊆ (ϖ)`); **`QuadNodeTower.tower`** (a `LevelTower.Data`: the generic tower data bundled in one structure, with `Data.G`, `Data.tr`, `Data.surjective_tr`, `Data.ker_tr`/`ker_tr_of`, `Data.spec`, so that concrete towers are single definitions and the generic statements apply without re-elaborating the patched algebras), **`QuadNodeTower.G n`**, **`QuadNodeTower.tr`**: for any admissible covering `cov₀` of the special fibre of `R̄` and deformation parameters `π'_j^{e_j} = π^e`, the tower of patched algebras with surjective transition maps (`Data.surjective_tr`) of kernel `ϖⁿ⁺¹ G (n+1)` (`Data.ker_tr_of` with `QuadNodeTower.ker_succ`), each `G n` finite over `R n` (`Data.spec`); `TowerSystem.lean`/`LevelTowerSystem.lean`: the inverse system `Data.trLe h : G n → G m` (`m ≤ n`, composites of the `tr`, `trLe_comp`), surjective, with **kernel `I^{m+1} G n`** (`Data.ker_trLe`; Tate: `I = (ϖ)` via `ker_succ`, `kill`) — the transition maps of an adic system up to the index shift; `TwoChartTower.lean`: morphisms of two-chart rings (`TwoChartMap`, `toHom`, `isHom`: morphisms of chart algebras) and **`TwoChartTower.system`/`systemShift`**: a tower of `ProjectiveLine.TwoChartRings` with surjective successor maps of kernel `Iⁿ⁺¹` (levels killed by `Iⁿ⁺¹`, charts finite over `A[X]`) is an `AdicChartAlgSystem I` — the input of `exists_algebraization` (what is missing is the tower of two-chart rings itself: the patched algebras `G n` over the preimages of the two charts of `ℙ¹` and their overlap, step (f)); **the Tate model over `ℙ¹` as two-chart rings [L]** (`SemistableReduction/TateTwoChart.lean`, 2026-10-18): the charts of the projection `[v − t w : u]` (`TateProjection.toP1`) built algebraically, `T0 = O[h][z]/(G₀)` (`h = u/ℓ₀`) and `T1 = O[h'][w]/(G₁)` (`h' = ℓ₀/u`), free of rank three over `O[X]`, chart equation `eqn1` (`w (s² + s − b₆ w²) = π (1 + b₄ w²)`, `s = h' + t w`), overlap `T1[1/h'] ≅ T0[1/h]` (`overlapEquiv`, `rho0`), **`TateTwoChart.twoChart : ProjectiveLine.TwoChartRings O`**; **coordinate comparison with the node chart [L]** (`TateTwoChartNode.lean`): `liftT1`, `liftNR` (maps out of `T1` and out of the quadratic node chart by the chart equation), **`TateTwoChartNode.chartEquiv : T1[1/D] ≃ₐ[O] QuadNode.R ϖ m c D`** (`D = 1 + b₄ w²`, `π = ε ϖᵐ`; `w ↦ u`, `s ↦ S`), and `chartEquiv_h1`: the `ℙ¹` coordinate `h'` is `S − t u` on the node chart (`coordP1`; the identification of `T0`, `T1` with `Γ(toP1⁻¹ U_k)` is not formalized); **two-piece Zariski glueing [L]** (`ZariskiTwo.lean`, generic): `glued = Ba ×_{Bab} Bb`, `isLocalization_fst`/`isLocalizedModule_snd`, `finite_glued`, `bijective_lift`/`liftEquiv` (Stacks 00EK) — for glueing the node patch with étale lifts on `T1 = D(D) ∪ D(w)` and on `T0 = D(h) ∪ D(1 + h)`; **levels [L]** (`TateLevel.lean`): `T1n`, `T0n`, `T01n` (charts modulo `ϖⁿ⁺¹`), `isLocalization_quotMap` (a localization stays one modulo an ideal of the base), **`TateLevel.isLocalization_Rn`** (the level-`n` node chart `QuadNodeTower.Rn n` carrying the patched algebras `G n` is `T1n[1/D]`, via `toRn`), `isLocalization_rho0n`/`isLocalization_rho1n` (the overlap at level `n` is `T0n[1/h] = T1n[1/h']`); **assembly [L]** (`TwoChartGlue.lean`, generic): `TwoChartGlue.twoChart` (two-chart rings `R0 = Q ×_{P0ab} P0b`, `R1 = Y1`, `R01 = Q = Y1[1/y]` from the sections over `U₁` and a second piece over `D(b₀) ⊆ toP1⁻¹U₀`), `finite_aeval_mulLeft` (finiteness of chart modules); **étale pieces and tower tools [L]** (2026-10-18, continuation 14; generic): `EtaleNil.lean` (`J ⊆ R` nilpotent, formally étale `R`-algebras: `EtaleNil.lift`/`ext` (maps exist for and are determined by their reductions, Stacks 00UQ via `EtaleLift`), **`bijective_of_red`** (bijective reduction ⇒ bijective), **`isLocalization_of_red`** (reduction a localization away from `r` ⇒ localization away from `r`), `isLocalization_red` (localizations stay localizations modulo `J`)), `EtaleNilStep.lean` (`surjective_of_red`, `ker_of_red`: over a surjection `R → R'` with kernel `K`, a map of formally étale algebras with bijective reduction is surjective with kernel `K B`), **`EtaleTower.lean`** (a special-fibre covering `C` of a chart `T`, finite over `Ts = T/(ker θ)T` and étale over `D(b̄)`: `EtaleTower.lift n` (formally étale lift over `D(b)` at level `Tn n = T/ϖⁿ⁺¹`, `σ : E/JE ≃ C[1/b̄]`, `AwayLift.exists_lift`), **`EtaleTower.succ`** (`E (n+1) → E n`, compatible with `σ`, **surjective with kernel `ϖⁿ⁺¹ E (n+1)`**: `surjective_succ`, `ker_succ`) — the étale pieces `E1`, `E0` over `D(w) ⊆ T1`, `D(1+h) ⊆ T0` are instances), `ZariskiTwoMap.lean` (**`ZariskiTwo.map`**, `surjective_map`, `ker_map`: compatible surjections of the pieces with kernels `K·` give a surjection of glued algebras with kernel `K · glued`, via `bijective_lift` on `glued/K`), **overlap with the node patch [L]** (`AwayDvd.lean`: `away_of_dvd` (a localization away from `x y` is one away from `y` if `x ∣ yᵏ`), `dvd_pow_of_mul_eq` (`uv = p`, `pᴺ = 0` ⇒ `u + v ∣ u^{2N}`); `EtaleOverlap.lean`: for `G` over `A = R[1/a]` localizing to a formally étale `P` away from `f`, an étale piece `E` over `D(b)` and a special-fibre map `χ̄ : P/JP → E[1/a]/J` which is a localization away from `b`, **`EtaleOverlap.ρa : G → E[1/a]` is a localization away from `b`** if `f ∣ bᵏ` (`isLocalization_ρa`); `TateOverlap.lean`: on the level-`n` Tate node chart `f ∣ w^{2(n+1)}` (`fn_dvd_w`) and `f ∣ (h'(1+h'))^{2(n+1)}` (`fn_dvd_g`: the overlaps `D(D w)` and `D(h(1+h))` miss the nodes)), **the piece over `V₀` as a parameter [L]** (`TwoChartPatch.lean`: `TwoChartGlue.Patch0` — a piece over `D(b₀) ⊆ V₀` with overlap maps from it and from `Q = Y1[1/y]` that are localizations away from `x₀` resp. `b₀`; `Patch0.twoChart`; the étale lift over `D(1+h)` and a cusp patch at `[0:1:0]` are both instances, the assembly does not depend on the choice); scope: the étale pieces cover only coverings of `𝒯_s` étale outside the nodes (marked points/cusps, e.g. the origin `[0:1:0] ∈ V₀`, need a cusp patch on `V₀`, which enters the assembly as a general piece over `D(b₀) ⊆ V₀`); **the covering over `V₁` at each level [L]** (2026-10-18, continuation 15): `EtaleOverlapFibre.lean` (generic: the special-fibre map `χ̄ = μ ∘ σP : P/JP → E[1/a]/J` built from `σP : P/JP ≃ Cc[1/f]`, `σE : E/JE ≃ C1[1/b]` and `ι : C1 → Cc` a localization away from `a`, **`OverlapFibre.isLocalization_χ`**: a localization away from `b` if `f ∣ bᵏ`; `away_of_mul`, `away_mul_of_isUnit`), `NodeEtaleGlue.lean` (generic over a tower `LevelTower.Data` on node charts `R n = B n[1/a n]` of base charts `B n`: `NodeEtaleGlue.Special` (a special-fibre covering `C1` of the base chart, finite, étale over `D(b̄)`, with `ι₀ : C1 → cov₀.C` exhibiting the covering of the node chart as `C1[1/ā]`), `σPn`, `ιn`, `χn`, **`NodeEtaleGlue.ρa n : G n → E n[1/a]`** with **`isLocalization_ρa`** (away from `b`), **`NodeEtaleGlue.Y n = G n ×_{E n[1/a]} E n`**), `TateGlue1.lean` (Tate instance over `V₁`: `Special1` (scope: coverings étale outside the nodes on `V₁`), `toNodeJ`, `hφs` (`QuadNodeTower.eqv` is the reduction of `toRn`), `E1 n` (`EtaleTower.lift` over `D(w)`), **`TateGlue1.Y1 n`**); **the tower over `V₁` (generic) [L]** (continuation 15): `LevelTowerFst.lean` (`LevelStep.ρP₂`, `trans₂_fst_eq`, `σP_ρP₂`, `Tmap`; **`LevelTower.Data.tr_fst_eq`**: the `D(f)`-component of the transition map of a tower of patched algebras is the reduction `ρP` of the étale parts, compatible with `σP` via `Tmap`), `NodeEtaleGlueTower.lean` (with base-chart maps `B (n+1) → B n` and successor maps `sE` of the étale pieces compatible with `σE`: `sab`, **`κ_succ`**, **`ρa_tr`** (the overlap maps commute with the transition maps, by `EtaleNil.ext` modulo `J`), the glueings `Y0 n` over a common base `B0` (`span {a0, b0} = B0`), **`Ymap`** (`ZariskiTwo.map`), **`surjective_Ymap`**, **`ker_Ymap`** (kernel `K n · Y0 (n+1)` from the kernels of `tr` and `sE`)), `NodeEtaleGlueInput.lean` (**`NodeEtaleGlue.Input`**: all data bundled, `Input.Y`, `Input.hkG` (from the kernels `hkR` of the node charts; the input never mentions the patched algebras), `Input.Ymap`, `surjective_Ymap`, `ker_Ymap`), **the Tate tower over `V₁` [L]** (continuation 16): `TateGlue1Tower.lean` (**`TateGlue1.input : NodeEtaleGlue.Input`**: node patches on `D(D)`, étale lifts `E1 n` on `D(w)` with `EtaleTower.succ`, `span_DT_w1`, kernels `hkR`, `hkE` (`EtaleTower.ker_succ_base`); so `(input ..).Ymap n` is surjective with kernel `ϖⁿ⁺¹`), `TateGlue0.lean` (`EtaleTower.Special` (a special-fibre covering of a chart, finite, étale over `D(b̄)`) with its lifts and successor maps (`surjective_succ'`, `ker_succ'`); **`TateGlue0.Special0`** over `V₀` étale over `D(1 + h̄)`, **`E0 n`**, `sE0`, `surjective_sE0`, `ker_sE0`), `ZariskiTwoLoc.lean` (**`ZariskiTwo.isLocalization_map`**: localization commutes with the two-piece glueing; `pieceL`, `isLocalizedModule_pieceL`; **`isLocalization_mapL`**: `(glued)[1/c]` is the glueing of the localized pieces), `NodeEtaleGlueLoc.lean` (**`Input.isLocalization_Yloc`**: `Y n[1/c] = G n[1/c] ×_{E n[1/a][1/c]} E n[1/c]`, the restriction of the covering over `V₁` to the overlap with `V₀`); **the piece over `V₀` (generic) [L]** (continuation 17): `EtaleNilLoc.lean` (`EtaleNil.liftLoc`, `isLocalization_liftLoc`, `ext_of_comp`: the étale lift between formally étale algebras whose special fibres are localizations `C[1/s]`, `C[1/(s t)]` of one ring is a localization away from `t`), `EtaleOverlapGlue.lean` (**`EtaleOverlap.glueEquiv`**: a formally étale `M` with `M/JM = C1[1/g]` is the glueing `G[1/g] ×_{E[1/a][1/g]} E[1/g]` if `f ∣ gᵏ`, via `liftLoc` and `ZariskiTwo.bijective_lift`; `eG : G[1/g] ≅ P[1/g]`), `NodeEtaleGlueOverlap.lean` (**`Input.glueM`**, **`Input.ψ : Y n → M`**, `isLocalization_ψ`: a localization away from `g`, with `Input.isLocalization_Yloc`), `EtaleOverlapPiece.lean` (`OverlapPiece.M = E0[1/x₀]` over the level `Bn` through the overlap `Wn`, `formallyEtale_M`, **`γM`**, `isLocalization_γM`: `M/JM = C1[1/ḡ]`), `NodeEtaleGlueV0.lean` (**`NodeEtaleGlue.Overlap I`**: the second chart `V₀`, the overlaps, the covering over `V₀` away from the nodes (`C0` over `Bs'`, étale lifts `E0 n` over `D(c₀)`) and the **overlap datum `ω : C0[1/x̄₀] ≃ₐ[Ws] C1[1/x̄₁]`** over the special fibre `Ws` of the overlap chart; `C0`, `C1`, `ω` (with `cov₀`) are a **chart description (glueing data) of one covering of the special fibre** — when (g) identifies `T0`, `T1` with `Γ(toP1⁻¹U_k)` of `TateModel.model`, it has to be shown that this description is equivalent to giving the covering as a scheme over the special fibre; `Overlap.ψ`, **`Overlap.ρ0a : Y n[1/x₁] → E0 n[1/x₀]`** (`isLocalization_ρ0a`: away from `c₀`), `ρ0b`, **`Overlap.patch0 n`** (a `TwoChartGlue.Patch0`), **`Overlap.twoChart n`** (the two-chart rings of the covering at level `n`)); `TateGlue0Overlap.lean` (the special fibre `T01s` of the Tate overlap chart, `T01s = (T1/J)[1/h̄'] = (T0/J)[1/h̄]`, and the algebra structures `algC1x`, `algC0x` in which the Tate `ω` is stated); `TateGlue0V0.lean` (continuation 18: **`TateGlue0.overlap Sp Sp0 ω : NodeEtaleGlue.Overlap (TateGlue1.input ..)`**, the Tate instance — `V₀ = Spec T0` with levels `T0n`, overlap `T01` with levels `T01n`, `x₀ = h`, `c₀ = 1 + h`, `x₁ = h'`, `g = h'(1 + h')` (`fn_dvd_g1`: `D(g)` misses the nodes), the étale lifts `E0 n` of `Sp0` over `D(1 + h)`, and the overlap datum `ω : TateGlue0.Omega Sp Sp0` over `T01/J`); **the level tower and its algebraization [L]** (continuation 18): `Overlap` extended by the successor data over `V₀` (`sE0`, `hσE0`, levels of the overlap `W n`, `ϖ`, kernels, `V₀ = D(x₀) ∪ D(c₀)`, finiteness of the charts over `O[X]` and of the étale pieces), `NodeEtaleGlueOverlapSucc.lean` (**`Input.ψ_succ`**: the restriction maps `ψ : Y n → M` commute with the successor maps, by `EtaleNil.ext` on both components of the localized glueing, via the compatibility of the special fibres `γP`, `γE` with `ρP`, `sE`), `NodeEtaleGlueV0Succ.lean` (`Overlap.sM`, **`γM_succ`** (from `hσE0`, `ω` fixed), **`Overlap.ψ_succ`**), `NodeEtaleGlueV0Tower.lean` (`qmap` (surjective, kernel `ϖⁿ⁺¹`), `f0` (`ZariskiTwo.map` over `B0'`), **`Overlap.succ : TwoChartMap (twoChart (n+1)) (twoChart n)`**, `surjective_f0`, `ker_f0'`, `ker_f1`, `kill0`, `kill1`, **`Overlap.system`** (`TwoChartTower.systemShift`), **`Overlap.exists_algebraization`**), `NodeEtaleGlueV0Finite.lean` (`finite0`, `finite1`: the charts of each level are finite over `O[X]`, via `ZariskiTwo.finite_glued`), `TateGlue0Tower.lean` (**`TateGlue0.exists_algebraization`**: for `O` Noetherian and `ϖ`-adically complete, the Tate covering (étale outside the nodes, with overlap datum `ω`) is algebraized to a coherent chart algebra on `ℙ¹_O` whose reductions mod `ϖⁿ` are its levels); **the piece over `D(c₀)` as a parameter [L]** (continuation 19): `NodeEtaleGlueV0Piece.lean` (**`NodeEtaleGlue.Piece0`**: a piece `P n` over `D(c₀) ⊆ V₀` at every level, formally étale on the overlap `D(c₀ x₀)` with a special-fibre map `ℓ0 : C0 → P n[1/x₀]/J` exhibiting it as `C0[1/(c̄₀ x̄₀)]`, successor maps (surjective, kernel `ϖⁿ⁺¹`) compatible with `ℓ0`; **`Piece0.ofEtale`**: the étale lifts of a covering étale over `D(c̄₀)`), `Overlap` takes the piece `P0 : Piece0` as a field (and `c₀ x₁^{k} = g` for any `k`), `OverlapPiece` works from any `ℓ0`; **a formal patch as the piece over `D(c₀)` [L]** (`NodeEtaleGlueV0Patch.lean`: **`NodeEtaleGlue.PatchInput`** — a tower of patched algebras `LevelTower.Data` (Kummer and cusp factors, `patch_specF`) on the charts `R n = B' n[1/c₀]` of an admissible covering of `C0[1/c̄₀]` whose formal coordinate satisfies `f n ∣ x₀ᵏ` (the marked points lie in `D(c₀) ∖ D(x₀)`); `G n[1/x₀] ≃ P n[1/x₀]` (`PatchInput.e`), the special fibre `ℓ0` via `σP`, successor maps compatible via `tr_fst_eq`/`σP_ρP`; **`PatchInput.piece : Piece0`** — so coverings tamely ramified over marked points of `V₀` enter the assembly and the algebraization unchanged); **cusp patches [L]** (continuation 19): `CuspTower.lean` (**`CuspTower.tower`**: for any Noetherian chart `T` with levels `T/ϖⁿ⁺¹` and a coordinate `s` regular on the levels, an admissible covering of `T/J` without nodes (`IsEmpty cov.ι`) with cusp factors along `s` has a tower of patched algebras; `eqv` via `EtaleTower.qbar`, `hreg` via `IsSMulRegular.of_flat` and `AdicCompletion.flat_of_isNoetherian`), `CuspInput.lean` (**`CuspTower.CuspSpecial`**, **`CuspTower.cuspInput`** (a `PatchInput` on `D(c₀)` with `s = x₀`), **`CuspTower.cuspPiece`** (a `Piece0`)), `TateGlue0Cusp.lean` (**`TateGlue0.isSMulRegular_h0`**: `h` is regular on the levels of `T0`, via `BasisIdeal.repr_mem`/`mem_of_repr_mem` in the power basis over `O[h]`), `TateGlue0V0.lean` (`TateGlue0.overlapP`: the Tate `Overlap` for any `C0`, `ω` and piece over `D(1 + h)`), `TateGlue0CuspTower.lean` (**`TateGlue0.overlapCusp`**, **`TateGlue0.exists_algebraization_cusp`**: the Tate coverings tamely ramified over the origin `[0:1:0]` — over `D(1 + h)` an admissible covering without nodes with cusp factors `X^e = h` over the three points of `V(h)`, index `1` over `[0:±√b₆:1]` (split form, as for the [Mzk1] check above) — are algebraized to coherent chart algebras on `ℙ¹_O`); still ✗: flatness of `G_n` over `O_n[X]` (`flat_glued_of`; `N` needs the fibre argument); earlier Tate items: done [L]: `QuadraticEtale.etale` (`(A[S]/(S² + S − c))[1/(2S+1)]` étale over `A`), `Andre/TateNodeConj.lean`: `TateNormal.nodeToL` (the node ring in the function field), `sL_sq_add_sL` (`s² + s = c`), `eq_zero_of_nodeToL_add_mul_sL_eq_zero` (`1, s` independent over the node ring, via the conjugation `b ↦ −a − b`); both used by `quadChartEquiv` above), the compatibility in `n` (glueing commutes with `R → R/ϖⁿ⁺¹`, via `bijective_liftGlued`). Note: the Kummer covering is not flat over the node ring (fibre dimension `2e − 1`); the covering is flat over `ℙ¹` (normal surfaces are Cohen–Macaulay), which is what `ChartModule.flat_of_system` uses |
| M2.4 | **Grothendieck existence** for the proper curve `𝒳/O'`: the compatible system of coherent algebras algebraizes to a finite covering `𝒴 → 𝒳`, flat over `ℙ¹_{O'}` and over `O'` (not flat over `𝒳` at the nodes: the Kummer algebra `O'[s,t]/(st − ϖ)` over `O'[u,v]/(uv − ϖᵉ)` has fibre `k[s,t]/(sᵉ, tᵉ, st)` of length `2e − 1` at the origin) | theorem on formal functions / coherent cohomology of projective schemes: not in Mathlib | partial: on `ℙ¹_A` it is in the dependency `formal-schemes` (`AdicChartAlgSystem.exists_algebraization`, `ChartModule.flat_of_system`, relative `Spec` `AlgStr.toP1`); **bridge [L]** (`SemistableReduction/ModelChartAlgebra.lean`): `projSpace R 1 = ProjectiveLine.scheme R` (`projSpace_one_eq`), a locally quasi-finite `π : 𝒳 ⟶ ℙ¹_R` over `R` is finite (`isFinite_of_locallyQuasiFinite`), and finite covers of `𝒳` along a finite `π` are chart algebras on `ℙ¹_R` (`chartAlgebraOfFinite`, `relSpecIsoOfFinite`); **linear projections [L]** (`SemistableReduction/LinearProjection.lean`, `ModelProjection.lean`): for linear forms `ℓ₀, ℓ₁` and a closed subscheme `Z ⊆ ℙᵐ_O` missing `V(ℓ₀, ℓ₁)`, the projection `LinearProjection.proj : Z ⟶ ℙ¹_O` (glued from the charts `D₊(ℓ_k) ≅ Spec (O[x]_{(ℓ_k)})₀ ⟶ Spec (O[y]_{(y_k)})₀`, over `Spec O`: `proj_toSpec`), locally quasi-finite as soon as the coordinate functions `x_i / ℓ_k` are integral over `O[ℓ_{1-k}/ℓ_k]` on `Z ∩ D₊(ℓ_k)` (`locallyQuasiFinite_proj`; the charts `Z ∩ D₊(ℓ_k) ⟶ Spec O[ℓ_{1-k}/ℓ_k]` are then finite, `isFinite_chartSpec_comp`; integrality may be checked up to nilpotents, `isNilpotent_secRes`); **step 4(c) for the Tate model [L]** (`Andre/TateProjection.lean`): projection from `[0 : t : 1]` with `t² − b₆` a unit (`t ∈ {0, 1}` over a local ring) is a finite morphism `TateModel.model ⟶ ℙ¹_O` over `O` (`TateProjection.isFinite_toP1`, `exists_isFinite_toP1`; the defining cubic divided by `ℓ₀³`, resp. `u³`, is monic in `w/ℓ₀`, resp. `w/u`, up to the unit `t² − b₆`), so finite covers of the Tate model are chart algebras on `ℙ¹_O`; open: a quasi-finite `π` for the W-models of deeper levels (the coordinate `x` contracts components of the Gauss-join model) |
| M2.5 | `𝒴_{K'} → 𝒳_{K'}` is finite étale, `𝒴` is normal, so it is the normalised model and its special fibre is `Y_s` | M2.1, M2.4, normality criteria | ✗ |
| M2.6 | **Consequences for P13** (C10, C12(b)): with the pro-`Σ` quotient of André's group (not in the repository) and the identification of admissible coverings with tame levels: `(HI)` for hyperbolic components (the decomposition group surjects onto the pro-`Σ` `π₁` of the component minus its nodes), estrangement and nontrivial edge-like subgroups of the tame tower ([SemiAnbd] Ex. 2.10) | M2.1–M2.5, pro-`Σ` quotients, admissible coverings as objects of the tempered category | ✗ |

The repository's tempered category uses *topological* covering spaces of the special fibre (the
graph part), which see no ramification at the nodes; admissible coverings with `e > 1` appear
only through levels (finite étale `R`-algebras) and their normalised models, so M2.6 also needs a
comparison between tame levels and admissible coverings of the special fibre (one direction is
Abhyankar's lemma, §9.2, `SemistableReduction/Abhyankar*.lean`).

**From M2 to the P13 hypotheses (M2.6, not formalised; the reduction made precise).** Let
`Σ` be a set of primes with `p ∉ Σ`, `Δ^Σ` the maximal pro-`Σ` quotient of the geometric
subgroup `Δ` of André's group, and assume M2 for all semistable models `𝒳_j` of the levels `j`
of `galW` with `[K_j : K]` prime to `p` (the tame tower). Then, for the tree tower of `Δ^Σ`
(the stabilizers of vertices of the tame tower):

1. *Edge-like subgroups are nontrivial.* For a node `x` of `𝒳_{j,s}` and `e ∈ Σ`, M2.1 + M2 give
   an admissible covering of `𝒳_{j,s}` with ramification index `e` at `x` (the Kummer covering at
   `x`, extended by an étale covering of the rest of the special fibre, which exists for `e` in
   the image of the inertia of the dual-graph `π₁`); its lift is a level `j' → j` with a node over
   `x` whose inertia group is `μ_e`. A compatible system of these inertia groups gives a nontrivial
   compact subgroup fixing a compatible system of edges, hence `stab e ≠ ⊥`.
2. *Estrangement (tame part).* For a component `C` of `𝒳_{j,s}` and a nontrivial `γ` in the
   decomposition group of `C`, M2 identifies the image of the decomposition group in `Δ^Σ` with
   `π₁^{adm,Σ}(C ∖ nodes)` (surjectivity: every admissible `Σ`-covering of `C ∖ nodes` extends to
   an admissible covering of `𝒳_{j,s}`; injectivity: normalisation, Abhyankar §9.2). In this
   profinite surface group distinct cusp inertia groups meet trivially and are self-normalising
   ([SemiAnbd] Ex. 2.10, totally elevated/estranged), so `γ` fixes at most the edges at one node:
   the fixed subtree of `γ` has diameter `≤ 2`.
3. *(HI) for hyperbolic components.* By the same identification the decomposition group of a
   hyperbolic component surjects onto `π₁^{adm,Σ}(C ∖ nodes)`, in which node inertia groups have
   infinite index; W10 then gives (HI).

**Caveat for M2.6: `hedge` is stronger than what M2 delivers (found 2026-10-17, MR12 step 0).**
The hypothesis `hedge` (nontrivial stabilisers of edge-like systems) in `CurveTowerBranches`,
`CurveTowerFull`, `CurveTowerNodes`, `CurveTowerFunctor`, `WildEstrangement`, `TateInvolution`
quantifies over *every* system of `andreTower` that is of edge kind cofinally. M2 controls
admissible (tame) coverings, i.e. edges lying over nodes of the models; but edges also arise over
the smooth locus of a base model, from refined W-models and from wild levels, and for those M2
gives nothing (the wild ones need Blueprint C12(c)). So M2.6 will probably have to work with a
**restricted `hedge`**, e.g. only the midpoint systems used in `adjG_of_limAdj` (between two
adjacent verticial systems), and the consumers must be checked to need only that form. The
Tate-only shortcut (explicit levels `x ↦ x^e`) does not help: those levels are unramified over the
cusps and not cofinal, and on the restricted tower `Estranged` fails
(MR12 plan, step-0 verdict).

**Status (2026-10-23): the restricted `hedge` is proved for André's tower, without M2.**
`TreeTower.LimAdjInf` (`SemiAnbd/MidpointAdj.lean`: verticial systems adjacent in the limit tree
have intersecting stabilizers) is all that `PSCAdj` needs (`pscAdj_of_estranged_of_limAdjInf`), and
`limAdjInf_andreTower` (`Andre/LimAdjInfAndre.lean`) proves it unconditionally. Argument: at a level
`j₀` where the systems differ, the valuation of the component of `s` has `ϖ = u tⁿ`; for a prime
`ℓ > n` a level `p` containing `ϖ^{1/ℓ}` dominates `j₀` (`exists_ptGal_pow_eq`). At every level
`l ⟶ p` a composite valuation `W` centred at the midpoint node and contained in the valuation of
the (non-contracted, `VertexPoints`) component satisfies the Kummer condition, so `W ∩ F₀` has a
unique extension to `F₀(ϖ^{1/ℓ})` and some `σ ∈ Gal(L/F₀)` with `σ W = W` moves `ϖ^{1/ℓ}`
(`KummerValuation`); its model automorphism fixes the node (`CentreMove`), a deck correction fixes
the midpoint vertex (`StageFix`), and König (`LimGroupKonig`) gives a nontrivial element of André's
group fixing both systems. Hedge-free consumers: `pscAdj_andreTower_of_estranged''`,
`isGraphic_iff_andreTower_andreTower'`, `…_of_tame_wild'`, `…_of_tateWild'`. The elements are
arithmetic (they act on `ϖ^{1/ℓ}`); a geometric (`Δ` / pro-`Σ`) version would still need M2.

Missing in the repository for each step: the pro-`Σ` quotient of André's group and its tree
tower, admissible coverings as objects of the tempered category (levels with Kummer ramification
at nodes, compare `Andre/QuadraticLevel.lean` for `e = 2` at a single level), the identification
of the decomposition groups of components with `π₁^{adm}` of the components (D4), and M2 itself
(M2.3–M2.5).

### 12.9 Temp-slimness (`SemiAnbd/TempSlim.lean`, `Andre/TempSlim.lean`; for [EtTh] Cor. 2.19(i))

A topological group is **temp-slim** (`TempSlim P`) if every open subgroup has trivial
centralizer ([Mzk14] = [SemiAnbd], Example 3.10). It is the hypothesis of [EtTh], Prop. 2.11(ii)
(recovering `μ_N = ker(Π[μ_N] ↠ Π)` as the union of the centralizers of open subgroups), the
first step of cyclotomic rigidity [EtTh] Cor. 2.19(i), consumed by `iut`
(`Iut/EtaleTheta/CyclotomicEnvelope.lean`, whose `Iut.EtaleTheta.TempSlim` has the same body).

| # | Statement | Lean | Status |
|---|---|---|---|
| TS1 | invariance under `≃ₜ*`; open subgroups and kernels of continuous characters to discrete groups inherit temp-slimness | `TempSlim.of_continuousMulEquiv`, `TempSlim.congr`, `TempSlim.of_isOpen`, `TempSlim.ker` | [L] |
| TS2 | extensions: `f : P →* Q` open, `ker f` and `Q` temp-slim ⇒ `P` temp-slim (`Δ ⊆ Π ↠ G_K`) | `TempSlim.of_extension` | [L] |
| TS3 | **[SemiAnbd] Ex. 3.10, the argument**: a compact, commensurably terminal, temp-slim subgroup makes the ambient topological group temp-slim | `TempSlim.of_commensurator_eq` | [L] |
| TS4 | tree towers: `HI s` + `stab s` compact and temp-slim ⇒ the tower group is temp-slim (W3 + TS3) | `TreeTower.tempSlim_of_HI` | [L] |
| TS5 | André's tower: `VerticialTempSlim` (∃ system `s` with `HI s` and `TempSlim (stab s)`) ⇒ `andreGroup`, `temperedPi1` (Theorem A), every open subgroup, `Π^tp_Y = ker(TateObject.character)`, `Π^tp_Ÿ = piYddot` are temp-slim | `tempSlim_andreGroup`, `tempSlim_temperedPi1`, `tempSlim_of_isOpen`, `tempSlim_ker_character`, `tempSlim_piYddot` | [L], conditional on `VerticialTempSlim` |
| TS6 | `VerticialTempSlim` for a hyperbolic curve: `HI s` for a hyperbolic component (M2, §12.8) and slimness of the decomposition group of a component (D4: decomposition group = arithmetic profinite `π₁` of the component; slimness of `G_K` for `p`-adic `K` and of profinite surface groups, then TS2) | — | ✗ (not in the repository) |

Compactness of verticial subgroups (C6, `isCompact_stab_andreTower`) and commensurable
terminality under `HI` (W3) are the proved inputs of TS5; the open input is TS6.


### 12.10 M4: wild estrangement (`SemiAnbd/Estrangement.lean`, `Andre/WildEstrangement.lean`, `Andre/TateEstrangement.lean`, `Andre/TateInvolution.lean`, `SemiAnbd/FixedArc.lean`, `Andre/TateWildFin.lean`)

**Statement.** Estrangement (W9, `TreeTower.Estranged`) is a condition on single elements:
`EstrangedElt g` := at cofinally many levels `k` the fixed set of `g` in the tree `T k` has
diameter `≤ 2` (`SmallFixAt k g`); `EstrangedOn S` := every nontrivial element of `S` is
estranged. For a set `P` of levels (intended: the **tame** levels, coverings whose geometric
Galois group has order prime to `p`; the repository has no such predicate, so `P` is a
parameter) let `actKer P` be the subgroup of elements acting trivially on the trees of all
`P`-levels (`TreeTower.actKer`). For a subgroup `Δ` of André's group (e.g. the geometric one):

```
def WildEstrangement (Δ : Subgroup (andreGroup O R A V hV))
    (P : PtGal (tempFibre O R A V hV) (galW O R A Ω hR) → Prop) : Prop :=
  (andreTower V hV hp hR).WildEstranged Δ P
-- WildEstranged Δ P := EstrangedOn (Δ ⊓ actKer P)
-- i.e. ∀ g ∈ Δ, (∀ j, P j → ∀ v, ρ j g • v = v) → g ≠ 1 →
--   ∀ j, ∃ k (_ : k ⟶ j), ∀ x y, ρ k g • x = x → ρ k g • y = y → dist x y ≤ 2
def TameEstrangement Δ P : Prop := (andreTower V hV hp hR).TameEstranged Δ P
-- TameEstranged Δ P := EstrangedOn {g | g ∈ Δ ∧ g ∉ actKer P}
```

This is C12(c) made precise: **M4** = `WildEstrangement Δ P` for `P` the tame levels;
`TameEstrangement` is the part which, for the pro-`Σ` quotient, is [SemiAnbd] Ex. 2.10 given M2
(§12.8).

| # | Statement | Lean | Status |
|---|---|---|---|
| E1 | element-wise estrangement; `Estranged ↔ EstrangedOn univ`; pulling back along an injective homomorphism / `Δ.subtype` | `estranged_iff_estrangedOn_univ`, `estranged_comap_iff`, `estranged_comap_subtype_iff`, `estrangedOn_union` | [L] |
| E2 | **estrangement over `Δ` = tame part + wild part (M4)**; M4 weakens as `P` grows; with `P = ∅` M4 is the whole estrangement of `Δ` | `estrangedOn_iff_tame_wild`, `estranged_comap_of_tame_wild`, `WildEstranged.mono`, `wildEstranged_bot_iff` | [L] |
| E3 | **necessary condition**: if every tree has two vertices at distance `> 2`, an estranged element moves a vertex at cofinally many levels; so under M4 every nontrivial element of the wild kernel `Δ ⊓ actKer P` acts nontrivially on the tree of a **non-`P`** level below every level (M4 cannot be verified on tame levels) | `SmallFixAt.exists_moved`, `exists_moved_of_estrangedElt`, `WildEstranged.exists_not_mem`, `WildEstrangement.exists_not_mem` | [L] |
| E4 | **line levels** (dual graph a cycle — the Tate `2`-gon and its topological coverings — whose tree is a line, every vertex of degree `≤ 2`): an automorphism fixing two distinct vertices is trivial, so a nontrivially acting element fixes at most one vertex; an element acting nontrivially at cofinally many line levels is estranged; **for a tower of line trees, estrangement ⇔ every nontrivial element acts nontrivially at cofinally many finite levels** | `smul_eq_of_lineAt`, `smallFixAt_of_lineAt`, `estrangedElt_of_lineAt`, `estranged_iff_of_lineAt` | [L] |
| E5 | reduction to sub-towers: estrangement along a subsystem `F : J' ⥤ J` mapping to every level implies estrangement of `T` | `estrangedElt_of_restrict` | [L] |
| E6 | **consumers for André's group**: tame estrangement + M4 ⇒ [SemiAnbd] Thm. 3.7(iii) for `Δ` and (iv) for André's group (system form); with nontrivial edge-like subgroups, `PSCAdj` and CG3' | `estranged_comap_andreTower_iff`, `estranged_andreTower_iff`, `exists_le_stab_andreTower_of_tame_wild`, `exists_eq_stab_of_maximal_of_tame_wild`, `pscAdj_andreTower_of_tame_wild`, `isGraphic_iff_andreTower_of_tame_wild` | [L] (conditional) |
| E7 | `TameEstrangement` and `WildEstrangement` for some curve and some non-empty set of levels containing a nontrivially acting element | — | ✗ (but see E9: tame half at rigid levels; E13: the elements outside `Π^tp_Y` of a Tate curve are estranged unconditionally; E16: for a Tate curve the whole remaining input is `TateWildPart`; E17: it reduces to `TateWildFin`, fixed arcs of finite special fibres) |
| E8 | **hyperbolic elements are estranged; only elliptic elements matter** (`SemiAnbd/EllipticEstrangement.lean`): an element fixing no vertex at one level fixes none at any level mapping to it (cofiltered), so it is estranged at all deeper levels, wild ones included; `Estranged ↔ EstrangedOn elliptic`; the same for the tame and wild halves; tame half from hyperbolicity on the `P`-levels; elements of subgroups with finite images are elliptic, so hyperbolic elements lie in no compact subgroup; Thm. 3.7(iii) needs only the estrangement of the elements of `H`; towers of lines with non-constant maps satisfy the tame half for every `Δ`, `P` | `estrangedElt_of_hyperbolicAt`, `estrangedOn_iff_elliptic`, `estranged_iff_estrangedOn_elliptic`, `tameEstranged_iff_elliptic`, `wildEstranged_iff_elliptic`, `tameEstranged_of_hyperbolicAt`, `elliptic_of_mem`, `not_hyperbolicAt_of_mem`, `exists_le_stab_of_estrangedOn`, `estrangedElt_of_lineAt_of_moved`, `tameEstranged_of_lineAt` | [L] |
| E9 | **tame half for André's tower at rigid levels** (`Andre/TameEstrangement.lean`): a nontrivial stage element acting trivially on the level fixes no tree vertex (deck transformations act freely, `UData.stageOf_eq_one_of_fixed`); `RigidLevel q`: the level ring has no `R`-endomorphism but the identity (e.g. `B = R`); **`TameEstrangement Δ RigidLevel` holds unconditionally**; relative to the rigid levels M4 is exactly **`EllipticEstrangement Δ`**, equivalent to the estrangement of the tower over `Δ`; Thm. 3.7(iii)/(iv) from `EllipticEstrangement` (or from `WildEstrangement Δ RigidLevel`) with no tame hypothesis | `hyperbolicAt_curveTower_of_lev`, `hyperbolicAt_andreTower_of_rigid`, `not_elliptic_of_rigid`, `tameEstrangement_rigid`, `EllipticEstrangement`, `estranged_comap_andreTower_iff_elliptic`, `wildEstrangement_rigid_iff`, `estranged_comap_andreTower_iff_wild_rigid`, `exists_le_stab_andreTower_of_elliptic`, `exists_le_stab_andreTower_of_wild_rigid`, `exists_eq_stab_of_maximal_of_elliptic` | [L] |
| E10 | **explicit Tate line tower** (`SemiAnbd/DihedralLine.lean`): `D_∞ = DihedralGroup 0` acting on the line `ℤ` (nodes even, components odd; `r i` translation by `2i` = deck group of `Y → X`, `sr i` the reflection `x ↦ -2i - x` = the involution `x ↦ q^i/x`), constant over any category of levels (the cyclic graph coverings have the same universal covering line); it is a tree, every level a line; translations are hyperbolic, `sr i` fixes exactly `-i`; the tower is estranged, its elliptic elements are `1` and the reflections; systems are constant, `stab (vsys x) = {1, sr (-x)}`; Thm. 3.7(iii): every nontrivial finite subgroup fixes a system; Thm. 3.7(iv): the maximal finite subgroups are exactly the system stabilizers | `isTree_lineGraph`, `lineAt`, `hyperbolicAt_r`, `sr_smul_eq_iff`, `estranged`, `tame_wild`, `elliptic_iff`, `eq_vsys`, `mem_stab_vsys`, `exists_le_stab_vsys`, `exists_eq_stab_of_maximal`, `maximal_stab_vsys` | [L] |
| E11 | **comparison with André's tower** `TateLineLevel q χ`: an equivariant (along `χ : andreGroup →* D_∞`) graph isomorphism of the tree at `q` with the line; consequences: the tree at `q` is a line, `χ`-translations are hyperbolic, `χ`-reflections fix one vertex at `q`, and for `χ` valued in translations the tame half holds for `P = {q}` | `TateLineLevel`, `lineAt_of_tateLineLevel`, `hyperbolicAt_of_tateLineLevel`, `smallFixAt_of_tateLineLevel`, `tameEstrangement_of_tateLineLevel` | [L] (conditional on `TateLineLevel`, not proved) |
| E12 | **characters detected at a level** (`SemiAnbd/CharacterEstrangement.lean`): if `χ : Γ →* M` is trivial on the kernel of the action at a level `j₀` with finite vertex stabilizers, elliptic elements have `χ g` of finite order, so for torsion-free `M` they lie in `ker χ`, and elements with `χ g ≠ 1` fix no vertex at `j₀` and are estranged; estrangement need only be checked on `ker χ`; `g ^ n` estranged ⇒ `g` estranged | `isOfFinOrder_of_elliptic`, `eq_one_of_elliptic`, `hyperbolicAt_of_ne_one`, `estrangedElt_of_ne_one`, `estrangedOn_iff_ker`, `EstrangedElt.of_pow`, `Elliptic.pow`, `isOfFinOrder_multiplicative_int` | [L] |
| E13 | **Tate curve, the `ℤ`-part, unconditionally** (`Andre/TateEstrangement.lean`): every pointed object is detected at one level (domination by a pointed Galois object); hence `χ_Y` (`charY`, transported along Theorem A) is detected at a level of André's tower, where stabilizers are finite (`UData.finite_stab`): **elliptic elements lie in `Π^tp_Y`**, compact subgroups too, squares of elliptic elements lie in `Π^tp_Ÿ`; **every element with `χ_Y ≠ 1` is estranged**; for good Tate data such elements exist (Theorem B) | `exists_level_fix`, `exists_level_charY`, `charY_eq_one_of_elliptic`, `le_ker_charY_of_isCompact`, `charYY_sq_eq_one_of_elliptic`, `exists_hyperbolicAt_of_charY_ne_one`, `estrangedElt_of_charY_ne_one`, `exists_estranged_of_goodTate` | [L] |
| E14 | **the `Ÿ`-levels in the model**: the involution of `Ÿ → Y` acts trivially on the covering space of the special fibre (it fixes the skeleton of `G_m`); model tower `yddotTower` (`ℤ × ℤ/2` on the line through the `ℤ`-component): in a line tower pulled back along `χ : Γ →* D_∞`, `g` is estranged iff `χ g ≠ 1`; the involution `(0, 1)` is not estranged, the model tower is not estranged, all system stabilizers equal `{0} × ℤ/2` | `deckHom₂_h_involution`, `DihedralLine.dist_ge`, `estrangedElt_comap_iff`, `yddot_estrangedElt_iff`, `not_estrangedElt_involution`, `not_estranged_yddot`, `mem_stab_yddot` | [L] |
| E15 | **reduction for the Tate curve**: estrangement of André's tower over `Δ` ⇔ `EllipticEstrangement Δ` ⇔ `TateWildPart Δ` (nontrivial elliptic elements of `Δ ∩ Π^tp_Ÿ` estranged) ∧ `TateInvolutionPart Δ` (elliptic `g ≠ 1`, `g² = 1` estranged); Thm. 3.7(iii)/(iv) from the two parts; comparison `TateLevel q` (`actKer {q} = Π^tp_Y`, implied by `TateLineLevel q (tateLineHom ∘ χ_Y)`): tame half for `P = {q}`, and **M4 for `P = {q}` ⇔ wild part ∧ involution part** | `TateWildPart`, `TateInvolutionPart`, `estranged_comap_andreTower_iff_tate`, `ellipticEstrangement_iff_tate`, `exists_le_stab_andreTower_of_tate`, `exists_eq_stab_of_maximal_of_tate`, `TateLevel`, `tateLevel_of_tateLineLevel`, `tameEstrangement_of_tateLevel`, `wildEstrangement_tateLevel_iff`, `wildEstrangement_of_tate` | [L] (reduction); `TateInvolutionPart` [L] given `TateWildPart` (E16); `TateWildPart`, `TateLevel` ✗ |
| E16 | **no Kummer involutions; the wild part suffices** (`Tempered/EtaleInvolution.lean`, `Setup/NegOneSumSq.lean`, `Andre/TateInvolution.lean`): (a) `−1` is a sum of squares in a complete valued field of characteristic `0` and residue characteristic `p > 0` (Hensel: `y² + y + 2` if `2 ∈ 𝔪`, giving `−7 = □`; `a² + b² ≡ −1 mod p` otherwise); (b) **if `−1 ∈ ΣK²` and `2 ∈ Rˣ`, every `g ∈ π₁ᵉᵗ(Spec R)` with `g² = 1` fixes the geometric points of `R[√c]` for every `c ∈ Rˣ`** — elementary (Artin–Schreier style): the action `ptAct g` on points of finite étale `R`-algebras is natural; if `g` swaps `±√−1`, the square-root classes fixed by `g` contain the squares and are closed under sums (for a point `P` of `R[√x, √y, i, √(√x + √y i)]`, `P(w)·(gP)(w)` is a fixed square root of `x + y`, by naturality along `i ↦ −i` and `g² = 1`), so `√−1` is fixed, a contradiction; if `g` fixes `±√−1` and swaps `±√c`, a fourth root `w` of `c` has `gw = ±iw` and `g²w = −w`; (c) through `Ÿ → Spec R[√c]` (Tate model ↦ trivial model, `ℤ`-covering ↦ one sheet), the `ℤ/2`-component of `χ_Ÿ(α)` is the action of `temperedToEtale α` on `±√c`, hence trivial for `α² = 1`; (d) elliptic involutions of André's group lie in `Π^tp_Ÿ`, **`TateWildPart Δ ⇒ TateInvolutionPart Δ`**, and **estrangement over `Δ` ⇔ `EllipticEstrangement Δ` ⇔ `TateWildPart Δ`**; Thm. 3.7(iii)/(iv) from `TateWildPart` alone; `PSCAdj` and CG3' from `TateWildPart ⊤` and nontrivial edge-like subgroups (M2) | `isSumSq_neg_one`, `EtaleInvolution.ptAct`, `ptAct_comp`, `fixQ_or_swapQ`, `fixQ_add`, `fixQ_of_isSumSq`, `fixQ_of_fixQ_neg_one`, `fixQ_of_mul_self_eq_one`, `not_swapQ_of_mul_self_eq_one`, `TateObject.toKummer`, `ptAct_kummer`, `character₂_snd_eq_one_of_mul_self`, `charYY_snd_eq_one_of_sq`, `charYY_eq_one_of_elliptic_of_sq`, `tateInvolutionPart_of_tateWildPart`, `estranged_comap_andreTower_iff_tateWild`, `ellipticEstrangement_iff_tateWild`, `estranged_andreTower_iff_tateWild`, `exists_le_stab_andreTower_of_tateWild`, `exists_eq_stab_of_maximal_of_tateWild`, `pscAdj_andreTower_of_tateWild`, `isGraphic_iff_andreTower_of_tateWild` | [L]; `TateWildPart` ✗, edge-like subgroups (M2) ✗ |
| E17 | **arcs and the finite-level reduction** (`SemiAnbd/FixedArc.lean`, `Andre/TateWildFin.lean`): (a) *exact tree criterion*: in a 2-coloured tree the fixed set of `g` has diameter `≤ 2` iff `g` fixes no **arc** `x₀ – x₁ – x₂ – x₃` (consecutive vertices adjacent, `x₀ ≠ x₂`, `x₁ ≠ x₃`; the ends of an arc are at distance `3`, by the colours and uniqueness of the closer neighbour; conversely the first four vertices of a geodesic of length `> 2` between fixed vertices form a fixed arc); so `g` is estranged iff below every level some level has no fixed arc, and **`TateWildPart Δ` is equivalent to its arc form**; a fixed arc at all levels below one level refutes it; (b) *finite shadow*: the last vertex of a reduced walk is a local isomorphism from the tree `K.Tree r` to the finite incidence graph of the special fibre (components and special points), and the stage group acts over the homeomorphism `zAct` of the special fibre of the level's W-model; a fixed arc of the tree projects to a reduced walk of length `3` of the incidence graph whose generic points / special points are fixed by `zAct` (`CurveConfig.FixedArc`); (c) **`TateWildFin Δ`** (every nontrivial elliptic `g ∈ Δ ∩ Π^tp_Ÿ` has, below every level, a level `k` at which `andreZAct k g` fixes no reduced walk of length `3` of the special fibre of the W-model of `k`) **⇒ `TateWildPart Δ`** ⇒ estrangement of André's tower over `Δ`; sufficient only (a fixed walk downstairs need not lift) | `TreeTower.FixedArcAt`, `two_lt_dist_of_arc`, `fixedArcAt_of_two_lt_dist`, `smallFixAt_iff_not_fixedArcAt`, `estrangedElt_iff_not_fixedArcAt`, `not_estrangedElt_of_forall_fixedArcAt`, `CurveConfig.pt`, `CurveConfig.FixedArc`, `CurveConfig.Tree.eq_of_adj_of_head_eq`, `CurveConfig.pt_fixed_of_vmap_eq`, `CurveConfig.fixedArc_of_tree`, `UData.zAct`, `UData.fixedArc_of_stageTree`, `andreZAct`, `AndreFixedArc`, `fixedArc_of_fixedArcAt_andreTower`, `smallFixAt_andreTower_of_not_andreFixedArc`, `estrangedElt_andreTower_of_fin`, `tateWildPart_iff_fixedArcAt`, `TateWildFin`, `tateWildPart_of_fin`, `estranged_comap_andreTower_of_tateWildFin`, `FixedArcBelow`, `not_tateWildPart_of_fixedArcBelow` | [L] (reductions); `TateWildFin` ✗ |

**What would become unconditional.** With `TameEstrangement ⊤ P` and M4 (`WildEstrangement ⊤ P`):
`exists_le_stab_andreTower_of_estranged`, `exists_eq_stab_of_maximal_of_estranged` (Thm.
3.7(iii)/(iv), system form; functoriality M1 is proved). Adding nontrivial edge-like subgroups
(M2, §12.8 step 1): `pscAdj_andreTower_of_estranged'`, `isGraphic_iff_andreTower_of_estranged'`,
and for two curves `isGraphic_iff_andreTower_andreTower`. For `Δ` the geometric subgroup:
`exists_le_stab_andreTower_of_le_estranged`. M4 does **not** feed temp-slimness (§12.9):
`VerticialTempSlim` needs `HI` and slimness of a verticial subgroup, not estrangement. W3, W4, W7
still need `(HI)` (M2).

**Tame half at rigid levels and the elliptic reduction (E8, E9).** The only elements whose
estrangement can be propagated from one level to all deeper (wild) levels without geometric input
are the *hyperbolic* ones: a fixed vertex at a deeper level maps to a fixed vertex. At a rigid
level of André's tower (no nontrivial `R`-endomorphism of the level ring — the levels over the base
curve, whose universal Galois object is the tree covering of the dual graph of a W-model of `X`)
the stage group is the deck group of the tree covering, which acts freely; so every element acting
nontrivially there is hyperbolic and estranged: `tameEstrangement_rigid` is unconditional. For the
Tate curve these are the elements with nonzero image under the graph character (the Tate character
of `TateObject.character` when the W-model is the Tate model). Consequently, *relative to the rigid
levels the tame hypothesis disappears* from the consumers: `exists_le_stab_andreTower_of_wild_rigid`
and `exists_eq_stab_of_maximal_of_elliptic` need only M4 for `P = RigidLevel`, which is exactly
`EllipticEstrangement` (`wildEstrangement_rigid_iff`). This does not make Thm. 3.7(iii)/(iv)
unconditional for any curve: hyperbolic elements lie in no compact subgroup
(`not_hyperbolicAt_of_mem`), and the remaining input, the estrangement of the *elliptic* elements
(those fixing a vertex at every level: the elements of decomposition groups of components and
nodes), is open; caveat (1) below applies to it in full. It is not shown here that `galW` contains
rigid levels (that `X` itself, with some W-model, is a member); without them `RigidLevel` is empty
and `tameEstrangement_rigid` says nothing.

**The explicit Tate model (E10, E11).** For the Tate curve `X` (André's tower needs `A` trivial)
the graph part is the translation action of `ℤ` on the line; it consists of hyperbolic elements
and Thm. 3.7(iii) is vacuous for it. The `±1`-quotient adds the reflections, the elliptic elements
of the model; `DihedralLine.tower` proves estrangement and Thm. 3.7(iii)/(iv) for `D_∞` on the
line. The comparison with André's tower is isolated as `TateLineLevel q χ` (one level); it is not
proved (`curveData` picks arbitrary W-models), and even granted it only controls level `q`: the
reflections' fixed sets at deeper, non-line levels are not controlled (caveat (1)).

**Tate curves via the explicit coverings (E12–E15).** The explicit Tate coverings do not need
to be levels of André's tower to be useful: a continuous character to a discrete group is
detected at one level (every pointed object is dominated by a pointed Galois object over a W-model
level), and the stage groups have finite vertex stabilizers. For the torsion-free `ℤ` of `Y → X`
this shows that **the elements relevant for M4 on the Tate side all lie in `Π^tp_Y`** (elliptic
elements, in particular elements of compact subgroups, have `χ_Y = 0`), and that every element
with `χ_Y ≠ 0` is estranged at all deeper levels, wild ones included — the statement of E11 at a
single level `q` now holds without `TateLineLevel`. On `Π^tp_Y` the next explicit covering is
`Ÿ → Y` with group `ℤ/2`. Its involution `ü ↦ −ü` fixes the skeleton of `G_m` pointwise (the
covering of skeleta is the homeomorphism `x ↦ 2x`, ramified along the edges), so it acts
trivially on the dual graph; in the repository's `Yddot` it acts trivially on the covering space
of the special fibre (`deckHom₂_h_involution`). Consequently the dual graph of the `Ÿ`-level is the
same line, not a line with doubled vertices, and no explicit Tate level detects the Kummer
elements (`χ_Ÿ = (0, 1)`): in the model tower `yddotTower` the involution fixes the whole line at
every level and is not estranged (`not_estranged_yddot`), and all system stabilizers coincide, so
neither full estrangement nor the injectivity part of Thm. 3.7(iv) holds in a model built from
these levels alone. (Geometrically the Kummer elements become estranged only at deeper levels,
e.g. coverings ramified at cusps, where their action on the dual graph becomes nontrivial; these
are not explicit in the repository.) What remains is reduced as far as group theory allows: an
elliptic Kummer element `g` has `g² ∈ Π^tp_Ÿ` and its fixed set is contained in that of `g²`, so
the estrangement of André's tower over `Δ` is equivalent to **`TateWildPart Δ`** (nontrivial
elliptic elements of `Δ ∩ Π^tp_Ÿ`, i.e. acting trivially on the fibres of all explicit Tate
coverings: the genuinely wild part, open) together with **`TateInvolutionPart Δ`** (elliptic
involutions). The involution part is no extra input (E16): an elliptic involution `g` has
`χ_Y(g) = 0`, and the `ℤ/2`-component of `χ_Ÿ(g)` is the action of the image of `g` in
`π₁ᵉᵗ(Spec R)` on `±√(x − e)`, which an involution cannot swap when `−1` is a sum of squares in
`K` (Artin–Schreier: `K` admits no ordering); so `g ∈ Π^tp_Ÿ` and `TateWildPart` covers it. Full
torsion-freeness of `Π^tp` is *not* proved (it would need the structure of `π₁ᵉᵗ` as an
extension of `G_K` by a profinite surface group); only the Kummer part, which is what E15
needs, is. The comparison with André's tower is the named
statement `TateLevel q` (`actKer {q} = Π^tp_Y`, implied by `TateLineLevel q`); under it the tame
half for `P = {q}` holds and M4 for `P = {q}` is equivalent to the two parts
(`wildEstrangement_tateLevel_iff`). `TateLevel` is not proved for the same reason as
`TateLineLevel` (`curveData` picks arbitrary W-models); note that it is only needed to phrase the
result as `WildEstrangement Δ P` for a concrete `P`: the estrangement statements E13, E15 do not
use it.

**What `TateWildPart` needs (assessment).** After E13–E16 the remaining input for Tate curves is
exactly `TateWildPart Δ`: every nontrivial elliptic `g ∈ Δ ∩ Π^tp_Ÿ` has, below every level, a
level at which its fixed tree has diameter `≤ 2`. Such `g` fix a vertex at every level, so their
images in all stage groups are of finite order (finite vertex stabilizers), and they act
trivially on the fibres of all explicit Tate coverings (`X₀`, `Ÿ`) and on all Kummer square roots
of units (E16 applies to `g` only through `g²`). Their estrangement can only be witnessed at
levels whose dual graphs are not lines: finite étale coverings of `X` ramified over the cusps
(Kummer coverings `√f` of non-constant units, `ℓ`-th roots, `ℓ ≠ 2`) and wild coverings (degree
divisible by `p`). For these the repository has semistable models (W10) but no description of
their dual graphs or of the action of `g` on them; computing them is the stable reduction of
(wild) coverings, research-level. Characters to finite groups do not help: E12 needs a
torsion-free target, and the `ℤ/2`-example `not_estranged_yddot` shows that an element can act
nontrivially on a finite covering while fixing its whole tree. Hence `TateWildPart` is kept as
the single named open input. It is not known to hold vacuously: elements of compact subgroups
are elliptic, and a nontrivial compact subgroup `H` (e.g. a decomposition group of a component, if
nontrivial) meets the open subgroup `Π^tp_Ÿ` nontrivially unless `H` has order `≤ 2`. Nothing
smaller that implies it is known to us.

**Finite levels and model dependence (E17).** *Reduction.* By the arc criterion, `TateWildPart Δ`
says exactly: every nontrivial elliptic `g ∈ Δ ∩ Π^tp_Ÿ` fixes, below every level, no arc of the
tree at some level (`tateWildPart_iff_fixedArcAt`). Projecting arcs to the finite incidence graph
of the special fibre of the level's W-model gives the finite-level sufficient condition
**`TateWildFin Δ`** (`tateWildPart_of_fin`): `g` acts on the special fibre of some level below any
given level without fixing two distinct components meeting in a special point together with one
further special point on one of them (or the dual configuration). This is the cleanest
statement about finite coverings that we can extract; it cannot be reduced to one explicit family
of coverings, for three reasons. (i) *No witnesses at tame levels.* `EstrangedElt` asks for a
witness below *every* level, and below a level whose degree is divisible by `p` every level is;
smallness of fixed sets does not propagate to deeper levels (the maps of trees contract), so no
part of `TateWildPart` can be proved on tame levels alone. (ii) *The suggested explicit families
see nothing.* Every finite étale covering of the complete Tate curve (`G_m/q^{Nℤ}`, the
`μ_N`-coverings `t ↦ t^N`, `E_{q^{1/N}} → E_q`, roots of `u` or of the theta function along the
Tate parameter) has a cycle as dual graph, and its `μ`-part acts trivially on it — the skeleton
map is a homeomorphism of circles, exactly as for `Ÿ` (`deckHom₂_h_involution`); in the language of
E17 these elements fix arcs at all such levels (a cycle of length `≥ 2` contains a reduced walk of
length `3`). Detecting elements of `Π^tp_Ÿ` needs coverings ramified over the cusps of `X` (or wild
ones), whose W-models and dual graphs the repository does not construct. (iii) **Model
dependence.** `curveData` picks *any* W-model of each level: `GaussTree.IsReduced` only asks that
the discs be distinct, so refined Gauss trees — extra discs inside an annulus, giving a chain
`C₁ – n – C₂ – n' – C₃` of components where the stable model has one node — are admitted, and
the tower contains levels with such models (nothing in `galW` excludes them; below such a level
all W-models refine it). Sketch: let `g` lie in the inertia of the annulus `A` spanned by the
chain (an edge-like element; nontrivial such elements exist geometrically, M2 is not proved).
For every *tame* covering `k → j`, the preimage of `A` is a disjoint union of annuli mapping by
`z ↦ z^m`; `g` stabilises the one containing its node and acts on it by a rotation, fixing its
skeleton pointwise, so `g` fixes the lifted chain, an arc, at every tame level below `j`.
So for such `g` the condition `FixedArcBelow j g` (which refutes `TateWildPart`,
`not_tateWildPart_of_fixedArcBelow`) can only fail through wild coverings: there the preimage of
`A` may acquire components of positive genus, but the wild part of the inertia of a node acts
trivially on the adjacent components (`ζ_p ≡ 1`), so whether `g` loses its fixed arc depends on the
tame part of its action on those components. Hence the truth of `TateWildPart` may depend on the
choice of W-models in `curveData`; with stable models the edge-like case would be immediate
(fixed set: a node and its two branches). We do not claim a counterexample: refuting
`TateWildPart` along these lines needs (1) a refined level in `galW` (a refined Tate model, not
constructed), (2) a nontrivial edge-like element (M2), and (3) control of *all* levels below,
wild ones included. A fix on the construction side would be to restrict `galW` to minimal
(stable) W-models; then `TateWildFin` is the expected form of [SemiAnbd] estrangement.

**Why the Tate curve is not instantiated.** E4 covers exactly the explicit case (dual graph a
single cycle): there, estrangement reduces to faithfulness at finite levels. To apply it to
`andreTower` one would need (i) a level of `galW` whose W-model is the Tate model, with its tree
identified with the line covering the `2`-gon (`TateObject.X₀` is the `ℤ`-covering of the special
fibre of the Tate model, but `curveData` chooses an *arbitrary* W-model of each level, so this
identification is not available), and (ii) the result is only about the levels whose dual graph
stays a cycle, e.g. the topological (graph) coverings of the `2`-gon. Deeper levels — coverings
ramified over the punctures of `Spec R`, and wild coverings — acquire components of positive
genus and vertices of degree `> 2`, where E4 says nothing. In particular E4 does not touch the
elements that M4 is about as soon as `P` contains the graph coverings (they are étale over the
special fibre, hence admissible): an element of the wild kernel acts trivially on their trees.

**Two caveats on the split.** (1) *Tame estrangement is more than Ex. 2.10.* `Estranged` asks for
small fixed sets at levels *below every level*, and below a wild level all levels are wild. An
element acting nontrivially on the tree of a tame level `t` has small fixed sets at tame levels
by Ex. 2.10, but the fixed set at a deeper wild level `k → t` only maps into the small fixed set
at `t`; the map of trees is non-expanding and contracts components, so the fixed set at `k` may
be large (e.g. a whole subtree over a contracted vertex). Diameter bounds do not propagate to
deeper levels. So `TameEstrangement` for André's full tower also needs control of wild levels.
(2) *A weaker hypothesis suffices for Thm. 3.7(iii).* W6 (`exists_sys_of_finite_fixSet`) only
needs **finite** fixed sets of the compact subgroup at cofinally many levels; distance `≤ 2` is
used only for `PSCAdj` (`limAdj_of_adjG`). A variant M4' ("finite fixed sets") would suffice for
the system form of Thm. 3.7(iii)/(iv) and is the natural first target.

**Assessment.** M4 is a statement about the stable reduction of *wild* finite étale coverings of
`X_{ℂ_p}`: for `γ ≠ 1` in `ker(Δ → Δ^Σ)` one needs coverings `Y → X` on whose stable model `γ`
fixes only a vertex, an edge, or two vertices joined by an edge of the tree of the dual graph. In
[SemiAnbd] (Ex. 2.10, Cor. 3.11; not re-checked for this section) estrangement is established for
semi-graphs of anabelioids of PSC type, i.e. for the pro-`Σ` theory with vertex groups the
profinite surface groups of the components, where it reduces to "distinct cusp inertia groups of
a surface group meet trivially"; the wild part of `Π^tp` does not fit that framework, because
wild coverings are not admissible over a fixed model (new components appear: resolution of
non-singularities, Lepage, *Publ. RIMS* 49 (2013), for Mumford curves over `ℚ̄_p`; not checked).
André ("On a geometric description of `Gal(ℚ̄_p/ℚ_p)` and a `p`-adic avatar of `GT`", Duke 2003)
treats the tempered group through Berkovich geometry and its compact subgroups through
decomposition groups of points of the Berkovich space (not checked against the source here); a
proof of M4 along those lines would identify the fixed set of `γ` in the limit tree with the
locus of a Berkovich skeleton fixed by `γ` and show it is small after passing to deeper
coverings. We know of no reference proving M4 in the form above; it is of the same nature and
difficulty as resolution of non-singularities (open in general for curves over `p`-adic fields;
known for Mumford curves over `ℚ̄_p` by Lepage). Formalization prerequisites beyond the
repository: stable models of wild coverings (semistable reduction is formalized only in the
`SemistableReduction` part for the W-model levels used here), pro-`Σ` quotients, and the
comparison of decomposition groups of components with `π₁` of components (D4). **Status: open,
research-level; not targeted.** The formal content proved here is the precise statement, its
equivalence with the estrangement hypothesis of the consumers, necessary conditions, and the
line (single-cycle) case.

### 12.11 The tree tower of `G^Σ` for the stable 1-gon (bridges B1, B2b, B4; MR13)

`G^Σ` of the stable 1-gon (`SemiAnbd/OneGonSigma.lean`) is a loop of groups: vertex group
`Π^Σ_{0,3}`, edge group `ℤ^Σ`, branches `c₀`, `c₁⁻¹`. Its tempered fundamental group is the inverse
limit of the HNN extensions `Q_N *_{φ_N}` over the open normal `N ⊴ Π^Σ_{0,3}` on which both branches
have the same preimage (the level groups of [SemiAnbd] §3 for a loop), acting on their Bass–Serre
trees (decision (c) of the MR12 plan).

| # | Statement | Lean | Status |
|---|---|---|---|
| B1a | depth criterion for trees; `t`-length of HNN elements (Britton); the subdivided Bass–Serre graph of an HNN extension is a tree, `H` acts by automorphisms | `SimpleGraph.isTree_of_depth` (`SemiAnbd/DepthTree.lean`), `HNNExtension.tLength_mul_of_mul_t_pow` (`SemiAnbd/HNNLength.lean`), `HNNExtension.isTree_bassSerreGraph`, `bassSerreGraph_adj_smul` (`SemiAnbd/HNNTree.lean`) | [L] |
| B1b | levels of a loop of groups (closed under `⊓`), HNN level groups, transition maps (functorial), the inverse limit `loopGroup`, the functorial tree tower | `LoopTower.Level`, `levelGroup`, `levelMap_comp`, `loopGroup`, `LoopTower.tower`, `isFunctorial_tower` (`SemiAnbd/LoopTower.lean`) | [L] |
| B4 | inverse-limit topology (topological group, Hausdorff); for compact `Π` separated by the levels, the stabilizer of the base vertex system is `Π` as a topological group, compact | `instIsTopologicalGroup`, `stab_baseSys_eq_range`, `vertexEquiv`, `isCompact_stab_baseSys` (`SemiAnbd/LoopTowerVertex.lean`) | [L] |
| B2b | [SemiAnbd] Def 2.4(i) at cofinally many levels (level form) ⇒ `HI` of the base system ([SemiAnbd] Prop 2.6 argument); then TS4 ⇒ temp-slim loop group | `LoopTower.HI_baseSys`, `tempSlim_loopGroup` | [L] |
| 1-gon | approximators are levels; levels separate points of `Π^Σ_{0,3}` (pi1 Lemma A); `HI`; **`π^temp(G^Σ)` of the stable 1-gon is temp-slim** for `Σ ∋ ℓ` | `oneGon_level_of_approximator`, `oneGon_sep`, `oneGon_HI`, **`oneGon_tempSlim`** (`SemiAnbd/OneGonTower.lean`) | [L] |
| B3a | the other hypotheses of `pscAdj_of_estranged` / CG3' for the loop tower: cofiltered levels, colours preserved, no branch inversions, nontrivial edge-like subgroups (commutative edge group); for the 1-gon: `ℤ^Σ` commutative, second branch nontrivial at a level | `LoopTower.instIsCofiltered`, `preservesKind_tower`, `noBranchSwap_tower`, `stab_ne_bot_of_edge` (`SemiAnbd/LoopTowerEdge.lean`); `oneGon_comm`, `oneGon_hnt`, `oneGon_hedge` | [L] |
| B3 | totally estranged `G^Σ` ⇒ `Estranged` of the tower; then `PSCAdj`, CG3' | — | ✗ (needs the pro-`Σ` estrangement of cusp inertia in `Π^Σ_{0,3}`, MR12/pi1) |
