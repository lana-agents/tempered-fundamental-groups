/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import TemperedFundamentalGroups.SemistableReduction.W10Component
import TemperedFundamentalGroups.SemistableReduction.W10OpenImmersion

/-!
# The semistable model of one component, with its root chart

`exists_component_model_root`: the strengthened copy of `exists_component_model` (W10Component)
which also records the **root chart** `C = projChart g l` (the normalization of the Segre chart
`O[(X - a i)/c i : i]` of the tree of lines): `C ⊆ D` and `D = C[1/ϖ]` for a uniformizer `ϖ` of
`O`, provided every element of `D` is integral over `E[X]` (`D` is then the integral closure of
`E[X]`). With `isOpenImmersion_homOfLocal_of_root` (W10OpenImmersion) the generic point
`Spec D ⟶ projModelCode g` is an open immersion.

* `exists_pow_mul_mem`: every element of `E` lands in the valuation ring after multiplication by
  a power of a uniformizer;
* `exists_pow_mul_mem_segreChart`: every polynomial lands in the Segre chart at `σ = false` after
  multiplication by a power of a uniformizer.
-/

universe u

open Polynomial

namespace SemistableReduction

open ZariskiModel ProjScheme

section Pow

variable {E : Type*} [Field E] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  {v : Valuation E Γ₀} [IsDiscreteValuationRing v.valuationSubring]

/-- Denominators in `E` are powers of a uniformizer. -/
lemma exists_pow_mul_mem {ϖ : v.valuationSubring} (hϖ : Irreducible ϖ) (e : E) :
    ∃ k : ℕ, (ϖ : E) ^ k * e ∈ v.valuationSubring := by
  rcases v.valuationSubring.mem_or_inv_mem e with he | he
  · exact ⟨0, by simpa using he⟩
  · by_cases he0 : e = 0
    · exact ⟨0, by simp [he0]⟩
    have hne : (⟨e⁻¹, he⟩ : v.valuationSubring) ≠ 0 := fun h ↦
      inv_ne_zero he0 (congrArg Subtype.val h)
    obtain ⟨n, w, hw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne hϖ
    refine ⟨n, ?_⟩
    have h₁ : e⁻¹ = (w : E) * (ϖ : E) ^ n := congrArg Subtype.val hw
    have hw0 : ((w : v.valuationSubring) : E) ≠ 0 := fun h ↦
      w.ne_zero (Subtype.ext h)
    have h₂ : (ϖ : E) ^ n * e = ((w⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring) := by
      have hwinv : ((w⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring) * w = 1 := w.inv_mul
      have hwinv' : (((w⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring) : E) * (w : E) = 1 :=
        congrArg Subtype.val hwinv
      have hpow : (ϖ : E) ^ n = (w : E)⁻¹ * e⁻¹ := by
        rw [h₁, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul]
      rw [hpow, mul_assoc, inv_mul_cancel₀ he0, mul_one]
      exact (eq_inv_of_mul_eq_one_left hwinv').symm
    rw [h₂]
    exact Subtype.prop _

variable {ι : Type*} [Fintype ι] [Nonempty ι] {a c : ι → E}

omit [Fintype ι] in
/-- Every polynomial lies in the Segre chart at `σ = false` (the chart `O[(X - a i)/c i : i]`)
after multiplication by a power of a uniformizer. -/
lemma exists_pow_mul_mem_segreChart (hc : ∀ i, c i ≠ 0) {ϖ : v.valuationSubring}
    (hϖ : Irreducible ϖ) (p : E[X]) :
    ∃ k : ℕ, algebraMap E (RatFunc E) (ϖ : E) ^ k * algebraMap E[X] (RatFunc E) p ∈
      segreChart v (fun i ↦ gaussCoord (a i) (c i)) (fun _ ↦ false) := by
  set A := segreChart v (fun i ↦ gaussCoord (a i) (c i)) (fun _ ↦ false)
  set w := algebraMap E (RatFunc E) (ϖ : E)
  have hbase : ∀ e ∈ v.valuationSubring, algebraMap E (RatFunc E) e ∈ A := fun e he ↦
    le_sup_left (a := baseRing (RatFunc E) v.valuationSubring) (algebraMap_mem_baseRing he)
  have hw : w ∈ A := hbase _ ϖ.2
  have hconst : ∀ e : E, ∃ k : ℕ, w ^ k * algebraMap E (RatFunc E) e ∈ A := fun e ↦ by
    obtain ⟨k, hk⟩ := exists_pow_mul_mem hϖ e
    exact ⟨k, by rw [← map_pow, ← map_mul]; exact hbase _ hk⟩
  have hX : ∃ k : ℕ, w ^ k * algebraMap E[X] (RatFunc E) X ∈ A := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨k₁, hk₁⟩ := hconst (c i)
    obtain ⟨k₂, hk₂⟩ := hconst (a i)
    have hg : gaussCoord (a i) (c i) ∈ A := by
      have h := polyChart_le_segreChart (v := v) (fun i ↦ gaussCoord (a i) (c i))
        (fun _ ↦ false) i
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact h (Subring.subset_closure (Or.inr rfl))
    refine ⟨k₁ + k₂, ?_⟩
    rw [RatFunc.algebraMap_X, X_eq_gaussCoord (a := a i) (hc i)]
    have : w ^ (k₁ + k₂) * (algebraMap E (RatFunc E) (c i) * gaussCoord (a i) (c i) +
        algebraMap E (RatFunc E) (a i)) = w ^ k₂ * (w ^ k₁ * algebraMap E (RatFunc E) (c i)) *
        gaussCoord (a i) (c i) + w ^ k₁ * (w ^ k₂ * algebraMap E (RatFunc E) (a i)) := by ring
    rw [this]
    exact A.add_mem (A.mul_mem (A.mul_mem (A.pow_mem hw _) hk₁) hg)
      (A.mul_mem (A.pow_mem hw _) hk₂)
  induction p using Polynomial.induction_on with
  | C e =>
    obtain ⟨k, hk⟩ := hconst e
    exact ⟨k, by rw [RatFunc.algebraMap_C]; exact hk⟩
  | add p q hp hq =>
    obtain ⟨k, hk⟩ := hp
    obtain ⟨j, hj⟩ := hq
    refine ⟨k + j, ?_⟩
    have : w ^ (k + j) * algebraMap E[X] (RatFunc E) (p + q) =
        w ^ j * (w ^ k * algebraMap E[X] (RatFunc E) p) +
          w ^ k * (w ^ j * algebraMap E[X] (RatFunc E) q) := by rw [map_add]; ring
    rw [this]
    exact A.add_mem (A.mul_mem (A.pow_mem hw _) hk) (A.mul_mem (A.pow_mem hw _) hj)
  | monomial n e hp =>
    obtain ⟨k, hk⟩ := hp
    obtain ⟨j, hj⟩ := hX
    refine ⟨k + j, ?_⟩
    have : w ^ (k + j) * algebraMap E[X] (RatFunc E) (C e * X ^ (n + 1)) =
        (w ^ k * algebraMap E[X] (RatFunc E) (C e * X ^ n)) *
          (w ^ j * algebraMap E[X] (RatFunc E) X) := by
      rw [pow_succ, ← mul_assoc, map_mul (algebraMap E[X] (RatFunc E)) (C e * X ^ n) X]; ring
    rw [this]
    exact A.mul_mem hk hj

end Pow

variable {E : Type u} [Field E] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  {v : Valuation E Γ₀} [IsDiscreteValuationRing v.valuationSubring]
  {F₀ : Type u} [Field F₀] [Algebra E F₀] [Algebra (RatFunc E) F₀]
  [IsScalarTower E (RatFunc E) F₀] [FiniteDimensional (RatFunc E) F₀]
  [Algebra.IsSeparable (RatFunc E) F₀] [Algebra v.valuationSubring F₀]
  [IsScalarTower v.valuationSubring E F₀] [Algebra E[X] F₀] [IsScalarTower E[X] (RatFunc E) F₀]
  {ι : Type*} [Fintype ι] [Nonempty ι] {a c : ι → E}

/-- **`exists_component_model` with the root chart**: additionally a chart `C = projChart g l`
with `C ⊆ D` and `D = C[1/t]` for a uniformizer `t` (if `D` is integral over `E[X]`). -/
theorem exists_component_model_root (hc : ∀ i, c i ≠ 0) (hconv : GaussTree.IsConvex v a c)
    (hred : GaussTree.IsReduced v a c) (ϖ : v.valuationSubring)
    (hcharts : ∀ Cc ∈ ((gaussJoinModel v a c).normalization F₀).charts,
      ∀ [Algebra v.valuationSubring Cc], (∀ o, ((algebraMap v.valuationSubring Cc o : Cc) : F₀) =
        algebraMap v.valuationSubring F₀ o) → IsSemistable ϖ Cc)
    (D : Subring F₀) (hD : ∀ z : F₀, IsIntegral E[X] z → z ∈ D)
    (hRD : (algebraMap v.valuationSubring F₀).range ≤ D)
    (hDint : ∀ z ∈ D, IsIntegral E[X] z) :
    ∃ (n : ℕ) (g : Fin (n + 1) → F₀) (hg : ∀ l, g l ≠ 0),
      (projModel (algebraMap v.valuationSubring F₀).range g).points =
        ((gaussJoinModel v a c).normalization F₀).points ∧
      TemperedFundamentalGroups.SemistableReduction.ModelCode.IsSemistable ϖ
        (projModelCode v.valuationSubring hg) ∧
      LocallyDominates (algebraMap v.valuationSubring F₀).range (RingHom.id F₀) D.subtype g ∧
      ∃ (l : Fin (n + 1)) (t : v.valuationSubring), Irreducible t ∧
        algebraMap v.valuationSubring F₀ t ≠ 0 ∧ (algebraMap v.valuationSubring F₀ t)⁻¹ ∈ D ∧
        projChart (algebraMap v.valuationSubring F₀).range g l ≤ D ∧
        ∀ d ∈ D, ∃ k : ℕ, algebraMap v.valuationSubring F₀ t ^ k * d ∈
          projChart (algebraMap v.valuationSubring F₀).range g l := by
  classical
  obtain ⟨ϖ₀, hϖ₀⟩ := IsDiscreteValuationRing.exists_irreducible v.valuationSubring
  have hfin := gaussJoinModel_normalization_isFiniteType (F' := F₀) hc hconv hred
    (eq_or_eq_top_of_le hϖ₀)
  have hcz : ∀ i, gaussCoord (a i) (c i) ≠ 0 := fun i ↦ gaussCoord_ne_zero (hc i)
  rw [gaussJoinModel_eq_projModel (v := v) hc] at hfin hcharts ⊢
  obtain ⟨n, g, hg, hch, hpts, hss⟩ := exists_projModelCode_normalization
    (F := RatFunc E) (f := segre fun i ↦ gaussCoord (a i) (c i)) (segre_ne_zero hcz) hfin
  have hR := range_algebraMap_eq_baseRing (v := v) (F' := F₀)
  -- the root chart: the normalization of the Segre chart at `σ = false`
  set A := projChart (baseRing (RatFunc E) v.valuationSubring)
    (segre fun i ↦ gaussCoord (a i) (c i)) (fun _ ↦ false) with hAdef
  have hAeq : A = segreChart v (fun i ↦ gaussCoord (a i) (c i)) (fun _ ↦ false) :=
    projChart_segre hcz _
  have hA : normChart F₀ A ∈
      ((projModel (baseRing (RatFunc E) v.valuationSubring)
        (segre fun i ↦ gaussCoord (a i) (c i))).normalization F₀).charts :=
    mem_normalization_charts.2 ⟨A, mem_projModel_charts.2 ⟨_, rfl⟩, rfl⟩
  obtain ⟨l, hl⟩ := mem_projModel_charts.1 (hch hA)
  have hApoly : ∀ t ∈ A, t ∈ (algebraMap E[X] (RatFunc E)).range := fun t ht ↦ by
    rw [hAeq] at ht
    exact mem_range_of_mem_segreChart (fun i ↦ ⟨gaussLin (a i) (c i), rfl⟩) ht
  have hl' : projChart (algebraMap v.valuationSubring F₀).range g l = normChart F₀ A := by
    rw [hR]; exact hl
  have hw : algebraMap v.valuationSubring F₀ ϖ₀ =
      algebraMap (RatFunc E) F₀ (algebraMap E (RatFunc E) (ϖ₀ : E)) := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply v.valuationSubring E F₀]
    rfl
  have hϖ0 : (ϖ₀ : E) ≠ 0 := fun h ↦ hϖ₀.ne_zero (Subtype.ext h)
  refine ⟨n, g, hg, ?_, hss ϖ hcharts, locallyDominates_root D hD hRD hApoly hl', l, ϖ₀, hϖ₀,
    ?_, ?_, ?_, fun d hd ↦ ?_⟩
  · rw [hR]; exact hpts
  · rw [hw]
    exact (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 hϖ0)
  · have hC : algebraMap E (RatFunc E) ((ϖ₀ : E)⁻¹) =
        algebraMap E[X] (RatFunc E) (Polynomial.C (ϖ₀ : E)⁻¹) := by
      rw [RatFunc.algebraMap_C]; rfl
    rw [hw, ← map_inv₀, ← map_inv₀, hC, ← IsScalarTower.algebraMap_apply]
    exact hD _ isIntegral_algebraMap
  · rw [hl']
    exact fun z hz ↦ hD _ (isIntegral_of_mem_normChart hApoly hz)
  · have hwA : algebraMap E (RatFunc E) (ϖ₀ : E) ∈ A := by
      rw [hAeq]
      exact le_sup_left (a := baseRing (RatFunc E) v.valuationSubring)
        (algebraMap_mem_baseRing ϖ₀.2)
    obtain ⟨k, hk⟩ := exists_pow_mul_mem_normChart (F' := F₀) hwA
      (fun p ↦ by rw [hAeq]; exact exists_pow_mul_mem_segreChart hc hϖ₀ p) (hDint d hd)
    refine ⟨k, ?_⟩
    rw [hl', hw]
    exact hk

end SemistableReduction
