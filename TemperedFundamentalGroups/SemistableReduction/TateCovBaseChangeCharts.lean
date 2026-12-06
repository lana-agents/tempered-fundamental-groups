/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import TemperedFundamentalGroups.SemistableReduction.TateCuspResidueLift
import TemperedFundamentalGroups.SemistableReduction.TateNodeResidueLift

/-!
# The charts of a Tate cover after base change, with `π ↦ π'` (MR12 S5.7 (c), debt R1)

For the base change of a tame cover `C` of the Tate model along `O → O'` to a cover over `O'`
(parameters `ϖ', b₄', …` the images in `O'`, `π' = ε' ϖ'ᵐ`), the chart isomorphisms and their
compatibility with the structure maps of the two-chart rings and of the node chart:

* `TateTwoChart.baseChangeT1'`, `TateTwoChart.baseChangeT01'`: `O' ⊗_O T1 ≃ T1'`,
  `O' ⊗_O T01 ≃ T01'` with `π ↦ π'` (as `baseChangeT0'`), with `root`, `of`, `algebraMap`, `hinv`;
* **`TateTwoChart.rho0_baseChange`**: `ρ₀' (1 ⊗ x) = 1 ⊗ ρ₀ x`;
* `TateTwoChart.baseChangeT1'_DT`, `baseChangeT0'_c0`: the localized elements `D`, `1 + h`;
* **`TateTwoChartNode.toNode_baseChange`**: the node chart map commutes with base change.
-/

universe u

open Polynomial TensorProduct

namespace SemistableReduction

namespace TateTwoChart

noncomputable section

variable {O : Type u} [CommRing O] (π b₄ t κ : O) (O' : Type u) [CommRing O'] [Algebra O O']
  (π' : O') (hπ : algebraMap O O' π = π')

/-- **`T1` commutes with base change**, with the parameter `π` mapped to a given `π'`. -/
def baseChangeT1' : O' ⊗[O] T1 π b₄ t κ ≃ₐ[O']
    T1 π' (algebraMap O O' b₄) (algebraMap O O' t) (algebraMap O O' κ) :=
  (adjoinRootBaseChange O' (G1 π b₄ t κ)).trans
    (AdjoinRoot.mapAlgEquiv AlgEquiv.refl _ _
      ⟨1, by rw [Units.val_one, mul_one, ← hπ, ← map_G1_baseChange]; exact Polynomial.map_id⟩)

@[simp] lemma baseChangeT1'_root :
    baseChangeT1' π b₄ t κ O' π' hπ (1 ⊗ₜ AdjoinRoot.root _) = AdjoinRoot.root _ := by
  rw [baseChangeT1', AlgEquiv.trans_apply, adjoinRootBaseChange_root, AdjoinRoot.coe_mapAlgEquiv,
    AdjoinRoot.map_root]

@[simp] lemma baseChangeT1'_of (a : O[X]) :
    baseChangeT1' π b₄ t κ O' π' hπ (1 ⊗ₜ AdjoinRoot.of _ a) =
      AdjoinRoot.of _ (a.map (algebraMap O O')) := by
  rw [baseChangeT1', AlgEquiv.trans_apply, adjoinRootBaseChange_of, AdjoinRoot.coe_mapAlgEquiv,
    AdjoinRoot.map_of]
  rfl

/-- **The overlap `T01 = T1[1/h']` commutes with base change**, with `π ↦ π'`. -/
def baseChangeT01' : O' ⊗[O] T01 π b₄ t κ ≃ₐ[O']
    T01 π' (algebraMap O O' b₄) (algebraMap O O' t) (algebraMap O O' κ) :=
  (IsLocalization.Away.tensorProductEquivTMulRight O O' (h1 π b₄ t κ) (T01 π b₄ t κ)).trans
    (IsLocalization.algEquivOfAlgEquiv (M := Submonoid.powers ((1 : O') ⊗ₜ h1 π b₄ t κ))
      (T := Submonoid.powers (h1 π' (algebraMap O O' b₄) (algebraMap O O' t)
        (algebraMap O O' κ))) (Localization.Away _) (T01 _ _ _ _) (baseChangeT1' π b₄ t κ O' π' hπ)
      (by rw [Submonoid.map_powers]; congr 1; simp [h1]))

lemma baseChangeT01'_algebraMap (x : T1 π b₄ t κ) :
    baseChangeT01' π b₄ t κ O' π' hπ (1 ⊗ₜ algebraMap _ (T01 π b₄ t κ) x) =
      algebraMap _ _ (baseChangeT1' π b₄ t κ O' π' hπ (1 ⊗ₜ x)) := by
  rw [baseChangeT01', AlgEquiv.trans_apply, IsLocalization.Away.tensorProductEquivTMulRight_tmul,
    IsLocalization.algEquivOfAlgEquiv_eq]

lemma baseChangeT01'_hinv :
    baseChangeT01' π b₄ t κ O' π' hπ (1 ⊗ₜ hinv π b₄ t κ) =
      hinv π' (algebraMap O O' b₄) (algebraMap O O' t) (algebraMap O O' κ) := by
  have h2 : baseChangeT01' π b₄ t κ O' π' hπ (1 ⊗ₜ algebraMap _ _ (h1 π b₄ t κ)) *
      baseChangeT01' π b₄ t κ O' π' hπ (1 ⊗ₜ hinv π b₄ t κ) = 1 := by
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, h1_mul_hinv,
      ← Algebra.TensorProduct.one_def, map_one]
  have e1 : baseChangeT1' π b₄ t κ O' π' hπ (1 ⊗ₜ h1 π b₄ t κ) =
      h1 π' (algebraMap O O' b₄) (algebraMap O O' t) (algebraMap O O' κ) := by
    rw [h1, baseChangeT1'_of, Polynomial.map_X]
  rw [baseChangeT01'_algebraMap, e1] at h2
  exact eq_of_mul_eq_one h2 (h1_mul_hinv _ _ _ _)

/-- **`ρ₀` commutes with base change.** -/
lemma rho0_baseChange (x : T0 π b₄ t κ) :
    rho0 π' (algebraMap O O' b₄) (algebraMap O O' t) (algebraMap O O' κ)
        (baseChangeT0' π b₄ t κ O' π' hπ (1 ⊗ₜ x)) =
      baseChangeT01' π b₄ t κ O' π' hπ (1 ⊗ₜ rho0 π b₄ t κ x) := by
  let f : T0 π b₄ t κ →ₐ[O] T01 π' (algebraMap O O' b₄) (algebraMap O O' t) (algebraMap O O' κ) :=
    ((rho0 π' (algebraMap O O' b₄) (algebraMap O O' t) (algebraMap O O' κ)).restrictScalars O).comp
      (((baseChangeT0' π b₄ t κ O' π' hπ).toAlgHom.restrictScalars O).comp
        Algebra.TensorProduct.includeRight)
  let g : T0 π b₄ t κ →ₐ[O] T01 π' (algebraMap O O' b₄) (algebraMap O O' t) (algebraMap O O' κ) :=
    (((baseChangeT01' π b₄ t κ O' π' hπ).toAlgHom.restrictScalars O).comp
        Algebra.TensorProduct.includeRight).comp (rho0 π b₄ t κ)
  have hfg : f = g := by
    refine AdjoinRoot.algHom_ext' (Polynomial.algHom_ext ?_) ?_
    · change rho0 _ _ _ _ (baseChangeT0' π b₄ t κ O' π' hπ (1 ⊗ₜ AdjoinRoot.of _ X)) =
        baseChangeT01' π b₄ t κ O' π' hπ (1 ⊗ₜ rho0 π b₄ t κ (AdjoinRoot.of _ X))
      rw [baseChangeT0'_of, Polynomial.map_X]
      change rho0 _ _ _ _ (h0 _ _ _ _) = baseChangeT01' π b₄ t κ O' π' hπ
        (1 ⊗ₜ rho0 π b₄ t κ (h0 π b₄ t κ))
      rw [rho0_h0, rho0_h0, baseChangeT01'_hinv]
    · change rho0 _ _ _ _ (baseChangeT0' π b₄ t κ O' π' hπ (1 ⊗ₜ AdjoinRoot.root _)) =
        baseChangeT01' π b₄ t κ O' π' hπ (1 ⊗ₜ rho0 π b₄ t κ (AdjoinRoot.root _))
      rw [baseChangeT0'_root]
      change rho0 _ _ _ _ (z0 _ _ _ _) = baseChangeT01' π b₄ t κ O' π' hπ
        (1 ⊗ₜ rho0 π b₄ t κ (z0 π b₄ t κ))
      rw [rho0_z0, rho0_z0, ← one_mul (1 : O'), ← Algebra.TensorProduct.tmul_mul_tmul, map_mul,
        baseChangeT01'_hinv, wo, baseChangeT01'_algebraMap, w1, baseChangeT1'_root]
  exact AlgHom.congr_fun hfg x

/-- **`DT` commutes with base change.** -/
lemma baseChangeT1'_DT :
    baseChangeT1' π b₄ t κ O' π' hπ (1 ⊗ₜ TateTwoChartNode.DT π b₄ t κ) =
      TateTwoChartNode.DT π' (algebraMap O O' b₄) (algebraMap O O' t) (algebraMap O O' κ) := by
  change ((baseChangeT1' π b₄ t κ O' π' hπ).toAlgHom.restrictScalars O).comp
    Algebra.TensorProduct.includeRight (TateTwoChartNode.DT π b₄ t κ) = _
  rw [TateTwoChartNode.DT, map_add, map_one, map_mul, map_pow, AlgHom.commutes]
  change 1 + _ * baseChangeT1' π b₄ t κ O' π' hπ (1 ⊗ₜ AdjoinRoot.root _) ^ 2 = _
  rw [baseChangeT1'_root, IsScalarTower.algebraMap_apply O O']
  rfl

/-- **`c0 = 1 + h` commutes with base change.** -/
lemma baseChangeT0'_c0 :
    baseChangeT0' π b₄ t κ O' π' hπ (1 ⊗ₜ TateGlue0.c0 π b₄ t κ) =
      TateGlue0.c0 π' (algebraMap O O' b₄) (algebraMap O O' t) (algebraMap O O' κ) := by
  simp [TateGlue0.c0, h0, TensorProduct.tmul_add, ← Algebra.TensorProduct.one_def]

end

end TateTwoChart

namespace TateTwoChartNode

open TateTwoChart

noncomputable section

variable {O : Type u} [CommRing O] {b₄ b₆ ϖ t κ ε : O} {m : ℕ} (O' : Type u) [CommRing O']
  [Algebra O O']

/-- **The node chart map `toNode` commutes with base change.** -/
lemma toNode_baseChange (hκ : κ * (t ^ 2 - b₆) = 1)
    (hκ' : algebraMap O O' κ * (algebraMap O O' t ^ 2 - algebraMap O O' b₆) = 1)
    (π' : O') (hπ : algebraMap O O' (ε * ϖ ^ m) = π')
    (hπ' : π' = algebraMap O O' ε * algebraMap O O' ϖ ^ m) (x : T1 (ε * ϖ ^ m) b₄ t κ) :
    toNode (algebraMap O O' b₄) hκ' hπ' (baseChangeT1' (ε * ϖ ^ m) b₄ t κ O' π' hπ (1 ⊗ₜ x)) =
      baseChangeNR b₄ b₆ ϖ m ε O' (1 ⊗ₜ toNode b₄ hκ rfl x) := by
  let f : T1 (ε * ϖ ^ m) b₄ t κ →ₐ[O]
      NR (algebraMap O O' b₄) (algebraMap O O' b₆) (algebraMap O O' ϖ) m (algebraMap O O' ε) :=
    ((toNode (algebraMap O O' b₄) hκ' hπ').restrictScalars O).comp
      (((baseChangeT1' (ε * ϖ ^ m) b₄ t κ O' π' hπ).toAlgHom.restrictScalars O).comp
        Algebra.TensorProduct.includeRight)
  let g : T1 (ε * ϖ ^ m) b₄ t κ →ₐ[O]
      NR (algebraMap O O' b₄) (algebraMap O O' b₆) (algebraMap O O' ϖ) m (algebraMap O O' ε) :=
    (((baseChangeNR b₄ b₆ ϖ m ε O').toAlgHom.restrictScalars O).comp
        Algebra.TensorProduct.includeRight).comp (toNode b₄ hκ rfl)
  have hfg : f = g := by
    refine AdjoinRoot.algHom_ext' (Polynomial.algHom_ext ?_) ?_
    · change toNode _ hκ' hπ' (baseChangeT1' (ε * ϖ ^ m) b₄ t κ O' π' hπ
          (1 ⊗ₜ AdjoinRoot.of _ X)) = mapNR b₄ b₆ ϖ m ε O' (toNode b₄ hκ rfl (AdjoinRoot.of _ X))
      rw [baseChangeT1'_of, Polynomial.map_X]
      change toNode _ hκ' hπ' (h1 _ _ _ _) = mapNR b₄ b₆ ϖ m ε O' (toNode b₄ hκ rfl (h1 _ _ _ _))
      simp only [toNode, liftT1_h1, map_sub, map_mul, mapNR_SR, mapNR_uR, mapNR_algebraMap]
    · change toNode _ hκ' hπ' (baseChangeT1' (ε * ϖ ^ m) b₄ t κ O' π' hπ
          (1 ⊗ₜ AdjoinRoot.root _)) = mapNR b₄ b₆ ϖ m ε O' (toNode b₄ hκ rfl (AdjoinRoot.root _))
      rw [baseChangeT1'_root]
      change toNode _ hκ' hπ' (w1 _ _ _ _) = mapNR b₄ b₆ ϖ m ε O' (toNode b₄ hκ rfl (w1 _ _ _ _))
      simp only [toNode, liftT1_w1, mapNR_uR]
  exact AlgHom.congr_fun hfg x

end

end TateTwoChartNode

end SemistableReduction
