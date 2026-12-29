/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import TemperedFundamentalGroups.SemistableReduction.W10SigmaLocal
import TemperedFundamentalGroups.SemistableReduction.W10Root

/-!
# Open immersions from a root chart (W10 with an open-immersion model map)

The generic point `homOfLocal : Spec D ⟶ projModelCode O hf` of a projective model, built from
local domination (`W10Local`), is an **open immersion** as soon as some chart `C = R[f / f l]`
of the model is contained in `D` and `D = C[1/ϖ]` for an element `ϖ ∈ C` invertible in `D`:
then `homOfLocal` is `Spec (C → C[1/ϖ]) ≫ chartι l` (`homOfLocal_eq_of_root`), a composite of
two open immersions (`isOpenImmersion_homOfLocal_of_root`). In the W10 assembly, `C` is the root
chart (the normalization of the Segre chart `O[(X - a i)/c i]` of the tree of lines) and `ϖ` a
uniformizer of `O` (`W10ComponentOI`).

* `isOpenImmersion_sigmaMap`: coproducts of open immersions are open immersions;
* `isIntegral_pow_mul_of_monic`: scaling a root of a monic polynomial by `w ^ k`, where `w ^ k`
  clears the denominators of the coefficients, gives an integral element (`scaleRoots`);
* `exists_pow_mul_mem_normChart`: if `ϖ ∈ A ⊆ K(X)` and `A[1/ϖ] ⊇ K[X]`, every element of `F'`
  integral over `K[X]` lands in the normalization of `A` in `F'` after multiplication by a power
  of `ϖ`.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Polynomial

namespace SemistableReduction

open TemperedFundamentalGroups ProjScheme ZariskiModel

/-- A coproduct of open immersions is an open immersion. -/
lemma isOpenImmersion_sigmaMap {σ : Type u} {A B : σ → Scheme.{u}} (f : ∀ i, A i ⟶ B i)
    [∀ i, IsOpenImmersion (f i)] : IsOpenImmersion (Limits.Sigma.map f) := by
  have h : Limits.Sigma.map f = Sigma.desc fun i ↦ f i ≫ Sigma.ι B i :=
    Sigma.hom_ext _ _ fun i ↦ by rw [Limits.Sigma.ι_map, Limits.Sigma.ι_desc]
  haveI : ∀ i, IsOpenImmersion (Sigma.ι B i) := fun i ↦ (sigmaOpenCover B).map_prop i
  rw [h]
  refine isOpenImmersion_sigmaDesc _ _ fun i j hij ↦ ?_
  have hd := disjoint_opensRange_sigmaι B i j hij
  change Disjoint (Set.range (f i ≫ Sigma.ι B i)) (Set.range (f j ≫ Sigma.ι B j))
  rw [Set.disjoint_iff_forall_ne]
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
  have hx : (f i ≫ Sigma.ι B i) x ∈ ((Sigma.ι B i).opensRange : Set _) := ⟨f i x, rfl⟩
  have hy : (f j ≫ Sigma.ι B j) y ∈ ((Sigma.ι B j).opensRange : Set _) := ⟨f j y, rfl⟩
  rw [hxy] at hx
  have hmem : (f j ≫ Sigma.ι B j) y ∈ (Sigma.ι B i).opensRange ⊓ (Sigma.ι B j).opensRange :=
    ⟨hx, hy⟩
  rw [hd.eq_bot] at hmem
  exact hmem

section Root

variable {O : Type u} [CommRing O] {F : Type u} [Field F] [Algebra O F] {m : ℕ}
  {f : Fin (m + 1) → F} (hf : ∀ i, f i ≠ 0) (D : Subring F)
  (hloc : LocallyDominates (algebraMap O F).range (RingHom.id F) D.subtype f)
  {l : Fin (m + 1)} (hle : projChart (algebraMap O F).range f l ≤ D)
  {ϖ : F} (hϖ : ϖ ∈ projChart (algebraMap O F).range f l) (hϖ0 : ϖ ≠ 0) (hϖD : ϖ⁻¹ ∈ D)
  (hD : ∀ d ∈ D, ∃ k : ℕ, ϖ ^ k * d ∈ projChart (algebraMap O F).range f l)

/-- The inclusion of the root chart into `D`. -/
abbrev rootAlgebra : Algebra (projChart (algebraMap O F).range f l) D :=
  (Subring.inclusion hle).toAlgebra

include hle hϖ0 hϖD hD in
/-- `D` is the localization of the root chart away from `ϖ`. -/
lemma isLocalization_root :
    letI := rootAlgebra D hle
    IsLocalization.Away (⟨ϖ, hϖ⟩ : projChart (algebraMap O F).range f l) D := by
  letI := rootAlgebra D hle
  have hunit : IsUnit (algebraMap (projChart (algebraMap O F).range f l) D ⟨ϖ, hϖ⟩) :=
    IsUnit.of_mul_eq_one (b := ⟨ϖ⁻¹, hϖD⟩) (Subtype.ext (mul_inv_cancel₀ hϖ0))
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, k, rfl⟩
    rw [map_pow]
    exact hunit.pow k
  · intro z
    obtain ⟨k, hk⟩ := hD z z.2
    refine ⟨(⟨ϖ ^ k * z, hk⟩, ⟨⟨ϖ, hϖ⟩ ^ k, k, rfl⟩), Subtype.ext ?_⟩
    change (z : F) * ϖ ^ k = ϖ ^ k * z
    ring
  · intro x y h
    obtain rfl : x = y := Subtype.ext (congrArg (fun z : D ↦ (z : F)) h)
    exact ⟨1, rfl⟩

include hle in
/-- **The generic point factors through the root chart.** -/
theorem homOfLocal_eq_of_root :
    letI := rootAlgebra D hle
    homOfLocal (R₁ := (algebraMap O F).range) (RingHom.id F) Subtype.val_injective rfl hf hloc =
      Spec.map (CommRingCat.ofHom
        (algebraMap (projChart (algebraMap O F).range f l) D)) ≫
        chartι (algebraMap O F).range rfl hf l := by
  letI := rootAlgebra D hle
  haveI : IsDominant (Spec.map (CommRingCat.ofHom D.subtype)) :=
    isDominant_SpecMap_of_injective _ Subtype.val_injective
  refine ext_of_isDominant (Spec.map (CommRingCat.ofHom D.subtype)) ?_
  rw [SpecMap_comp_homOfLocal, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    genericPt_eq_chartι _ rfl hf l]
  simp only [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
  rfl

include hle hϖ hϖ0 hϖD hD in
/-- **The generic point is an open immersion** if a chart `C ⊆ D` has `C[1/ϖ] = D`. -/
theorem isOpenImmersion_homOfLocal_of_root :
    IsOpenImmersion (homOfLocal (R₁ := (algebraMap O F).range) (RingHom.id F)
      Subtype.val_injective rfl hf hloc) := by
  letI := rootAlgebra D hle
  haveI := isLocalization_root D hle hϖ hϖ0 hϖD hD
  haveI := IsOpenImmersion.of_isLocalization (S := D)
    (⟨ϖ, hϖ⟩ : projChart (algebraMap O F).range f l)
  rw [homOfLocal_eq_of_root hf D hloc hle]
  infer_instance

end Root

section Integral

/-- Scaling a root `z` of a monic polynomial `p` by `w ^ k`, where `w ∈ S` and `w ^ k` clears the
denominators of the coefficients of `p` (into the subring `S`), gives an element integral over
`S`. -/
lemma isIntegral_pow_mul_of_monic {F' : Type*} [CommRing F'] (S : Subring F') {p : F'[X]}
    (hp : p.Monic) {z : F'} (hz : aeval z p = 0) {w : F'} (hw : w ∈ S) {k : ℕ}
    (hk : ∀ i, w ^ k * p.coeff i ∈ S) : IsIntegral S (w ^ k * z) := by
  set q := p.scaleRoots (w ^ k) with hq
  have hqm : q.Monic := (monic_scaleRoots_iff _).2 hp
  have hcoeff : ∀ i, q.coeff i ∈ S := by
    intro i
    rw [hq, coeff_scaleRoots]
    rcases lt_trichotomy i p.natDegree with hi | hi | hi
    · obtain ⟨d, hd⟩ : ∃ d, p.natDegree - i = d + 1 := ⟨p.natDegree - i - 1, by omega⟩
      have : p.coeff i * (w ^ k) ^ (d + 1) = (w ^ k) ^ d * (w ^ k * p.coeff i) := by ring
      rw [hd, this]
      exact S.mul_mem (S.pow_mem (S.pow_mem hw k) d) (hk i)
    · rw [hi, Nat.sub_self, pow_zero, mul_one, ← Polynomial.leadingCoeff, hp.leadingCoeff]
      exact S.one_mem
    · rw [coeff_eq_zero_of_natDegree_lt hi, zero_mul]
      exact S.zero_mem
  have hlifts : q ∈ Polynomial.lifts S.subtype :=
    (Polynomial.lifts_iff_coeff_lifts q).2 fun i ↦ ⟨⟨q.coeff i, hcoeff i⟩, rfl⟩
  obtain ⟨q', hq'map, -, hq'm⟩ := lifts_and_natDegree_eq_and_monic hlifts hqm
  refine ⟨q', hq'm, ?_⟩
  have h₁ : eval₂ (algebraMap S F') (w ^ k * z) q' = aeval (w ^ k * z) q := by
    rw [← hq'map, aeval_def, eval₂_map]
    rfl
  rw [h₁, hq]
  have := scaleRoots_aeval_eq_zero (A := F') (r := w ^ k) hz
  simpa using this

variable {E : Type*} [Field E] {F' : Type*} [Field F'] [Algebra E[X] F'] [Algebra (RatFunc E) F']
  [IsScalarTower E[X] (RatFunc E) F']

/-- If `ϖ ∈ A ⊆ K(X)` and every polynomial lies in `A` after multiplication by a power of `ϖ`,
then every element of `F'` integral over `K[X]` lies in the normalization of `A` in `F'` after
multiplication by a power of `ϖ`. -/
lemma exists_pow_mul_mem_normChart {A : Subring (RatFunc E)} {ϖ : RatFunc E} (hϖ : ϖ ∈ A)
    (hA : ∀ p : E[X], ∃ k : ℕ, ϖ ^ k * algebraMap E[X] (RatFunc E) p ∈ A) {z : F'}
    (hz : IsIntegral E[X] z) :
    ∃ k : ℕ, algebraMap (RatFunc E) F' ϖ ^ k * z ∈ normChart F' A := by
  classical
  obtain ⟨p, hpm, hpz⟩ := hz
  choose kk hkk using fun i ↦ hA (p.coeff i)
  set k := ∑ i ∈ Finset.range (p.natDegree + 1), kk i with hkdef
  refine ⟨k, ?_⟩
  set S := A.map (algebraMap (RatFunc E) F')
  have hw : algebraMap (RatFunc E) F' ϖ ∈ S := ⟨ϖ, hϖ, rfl⟩
  have hcoeff : ∀ i, algebraMap (RatFunc E) F' ϖ ^ k *
      (p.map (algebraMap E[X] F')).coeff i ∈ S := by
    intro i
    rw [coeff_map]
    by_cases hi : i ≤ p.natDegree
    · have hle : kk i ≤ k := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
      refine ⟨ϖ ^ (k - kk i) * (ϖ ^ kk i * algebraMap E[X] (RatFunc E) (p.coeff i)),
        A.mul_mem (A.pow_mem hϖ _) (hkk i), ?_⟩
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle, map_mul, map_pow,
        ← IsScalarTower.algebraMap_apply]
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi), map_zero, mul_zero]
      exact S.zero_mem
  have hint := isIntegral_pow_mul_of_monic S (hpm.map (algebraMap E[X] F'))
    (by rw [aeval_map_algebraMap]; exact hpz) hw hcoeff
  exact hint

end Integral

end SemistableReduction
