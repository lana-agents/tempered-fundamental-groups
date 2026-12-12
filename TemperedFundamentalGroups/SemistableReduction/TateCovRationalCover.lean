/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import TemperedFundamentalGroups.SemistableReduction.TateCovRationalLift
import TemperedFundamentalGroups.SemistableReduction.TateFactorResidue
import TemperedFundamentalGroups.SemistableReduction.TateCovRationalSep

/-!
# `CovRational` after an unramified base change, from the data of the cover (S5.7 (c), debt R1)

The residue facts `TateS6.CovRational θ M' C` of a tame cover `C` of the Tate curve hold for every
cover over a separably closed residue field (`TateS6.covRational_of_isSepClosed`); over a finite
(more generally perfect) residue field `k` they hold after a finite unramified base change
`O → O'`. This file assembles the steps of that route which only involve the cover `C` itself:

* **`TateS6.Cov.isKummerNormAt_Bn`**, **`TateS6.Cov.isCuspNormAt_Bc`**, **`TateS6.Cov.finite_Bc`**:
  the node chart `C.Bn` of a tame cover is tamely Kummer at the two nodes, its cusp chart `C.Bc`
  is tamely Kummer at the cusp points and finite over `Rc` (from the fields `hL`, `hd`, `hunr₁`,
  `hunr₀` of `C`; `TateTwoChartNode.isKummerNormAt_NR`, `TateCuspCov.isCuspNormAt_cusp`);
* **`TateS6.Cov.exists_unramifiedLift_residueFacts`**: there is a finite unramified
  `O' = O[X]/(f)` (`f` monic with irreducible separable reduction) and a surjection `θ' : O' ↠ k'`
  over `θ` such that `O' ⊗_O C.Bn` and `O' ⊗_O C.Bc` satisfy the residue facts
  `NodeNbhdRes θ'`, `CuspNbhdRes θ'` over the charts of `O'`
  (`TateS6.exists_unramifiedLift_residueFacts` with the inputs above);
* **`TateS6.covRational_of_isLocalization_away`** (factor step): a cover `C'` whose node and cusp
  charts are direct factors `X[1/e]` (`e` idempotent) of algebras `X` with the residue facts
  satisfies `CovRational`.

So `CovRational θ' M' C'` holds for every cover `C'` over `O'` whose charts are direct factors of
`O' ⊗_O C.Bn`, `O' ⊗_O C.Bc`; the normalisation of the base-changed Tate model in a field factor
of `O' ⊗_O C.L` is such a cover (`BaseChangeFactors.exists_idempotent_factorSurj`,
`FactorLocalization.isLocalization_away_lift`).
-/

-- TODO(MR13): debt R1, last step: build the cover `C'` over `O'` (a field factor `F` of
-- `O' ⊗_O C.L`, its normalisations `B₀'`, `B₁'`, `Bn'`, `Bc'` and the fields `hρ`, `h1L`, `hL`,
-- `hd`, `hBn`, `hBc`, `hunr₀`, `hunr₁` of `CovData`) and identify `C'.Bn`, `C'.Bc` with
-- `(O' ⊗_O C.Bn)[1/e]`, `(O' ⊗_O C.Bc)[1/e']`; then `covRational_of_isLocalization_away` and
-- `Cov.exists_unramifiedLift_residueFacts` give `CovRational θ' M' C'`.

universe u

open Module Polynomial TensorProduct

namespace SemistableReduction

namespace FactorLocalization

/-- **Base change commutes with inverting one element**: if `Bn = B₁[1/d]`, then `O' ⊗_O Bn` is
`(O' ⊗_O B₁)[1/(1 ⊗ d)]` (through `id ⊗ (B₁ → Bn)`). With `isLocalization_away_lift`, the
normalisation of a chart localization in a field factor of `O' ⊗_O L` is a localization of
`O' ⊗_O Bn` at an idempotent. -/
theorem isLocalization_away_baseChange (O O' : Type*) [CommRing O] [CommRing O'] [Algebra O O']
    {B₁ Bn : Type*} [CommRing B₁] [CommRing Bn] [Algebra O B₁] [Algebra O Bn] [Algebra B₁ Bn]
    [IsScalarTower O B₁ Bn] (d : B₁) [IsLocalization.Away d Bn] :
    letI := (Algebra.TensorProduct.map (AlgHom.id O' O')
      (IsScalarTower.toAlgHom O B₁ Bn)).toRingHom.toAlgebra
    IsLocalization.Away ((1 : O') ⊗ₜ[O] d) (O' ⊗[O] Bn) := by
  letI := (Algebra.TensorProduct.map (AlgHom.id O' O')
    (IsScalarTower.toAlgHom O B₁ Bn)).toRingHom.toAlgebra
  haveI : IsScalarTower O' (O' ⊗[O] B₁) (O' ⊗[O] Bn) :=
    .of_algebraMap_eq fun x ↦ by simp [RingHom.algebraMap_toAlgebra]
  have h := IsLocalization.tensorProduct_tensorProduct_right O O' (Submonoid.powers d) Bn
    (by ext; simp [RingHom.algebraMap_toAlgebra])
  simp only [Submonoid.map_powers, Algebra.TensorProduct.includeRight_apply] at h
  exact h

end FactorLocalization

namespace TateS6

open TateTwoChart TateTwoChartNode TateGlue0 KummerBaseChange IsLocalRing
open AdmissibleLift (J)

/-- **`CovRational` for a cover whose charts are direct factors of algebras with the residue
facts** (S5.7 (c), factor step): if `C.Bn = Xn[1/eₙ]` and `C.Bc = Xc[1/e_c]` for idempotents
`eₙ`, `e_c`, and `Xn`, `Xc` satisfy `NodeNbhdRes θ`, `CuspNbhdRes θ`, then `CovRational θ M' C`. -/
theorem covRational_of_isLocalization_away {O : Type u} [CommRing O] {k : Type u} [Field k]
    {θ : O →+* k} (hθ : Function.Surjective θ) {ϖ b₄ b₆ t κ ε : O} {m : ℕ}
    {hκ : κ * (t ^ 2 - b₆) = 1} {q e : ℕ} {K : Type u} [Field K]
    [Algebra (T1 (ε * ϖ ^ m) b₄ t κ) K] [Algebra (NR b₄ b₆ ϖ m ε) K]
    [Algebra (RcT (ε * ϖ ^ m) b₄ t κ) K] (M' : ℕ) (C : Cov ϖ b₄ b₆ t κ ε m hκ q e K)
    {Xn Xc : Type u} [CommRing Xn] [CommRing Xc] [Algebra (NR b₄ b₆ ϖ m ε) Xn]
    [Algebra (RcT (ε * ϖ ^ m) b₄ t κ) Xc]
    (hN : NodeNbhdRes θ b₄ b₆ ϖ m ε M' Xn)
    (hC : TateCuspCov.CuspNbhdRes θ (ε * ϖ ^ m) b₄ t κ e Xc)
    [Algebra Xn C.Bn] [IsScalarTower (NR b₄ b₆ ϖ m ε) Xn C.Bn] (eₙ : Xn)
    (heₙ : IsIdempotentElem eₙ) [IsLocalization.Away eₙ C.Bn]
    [Algebra Xc C.Bc] [IsScalarTower (RcT (ε * ϖ ^ m) b₄ t κ) Xc C.Bc] (e_c : Xc)
    (he_c : IsIdempotentElem e_c) [IsLocalization.Away e_c C.Bc] :
    CovRational θ M' C :=
  ⟨(hN.of_isLocalization_away hθ eₙ heₙ).nodeNbhdRational,
    (hC.of_isLocalization_away e_c he_c).cuspNbhdRational⟩

section Cover

set_option linter.unusedSectionVars false

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {k : Type u} [Field k]
  {θ : O →+* k} [hθ : Fact (Function.Surjective θ)]
  {ϖ b₄ b₆ t κ ε εi : O} {m : ℕ} [NeZero m]
  (hϖ : Irreducible ϖ) (hker : RingHom.ker θ = Ideal.span {ϖ})
  {hκ : κ * (t ^ 2 - b₆) = 1} (hε : εi * ε = 1) (h3 : (3 : O) ≠ 0)
  (hE : TemperedFundamentalGroups.TateNormal.tateE (ε * ϖ ^ m) b₄ b₆ ≠ 0) (hb₆ : IsUnit b₆)
  {q M' : ℕ} (hqM : q * M' = m) (hq : 0 < q) (hM' : 0 < M')
  [CharZero O] {e : ℕ} [NeZero e]
  {K : Type u} [Field K] [Algebra (T1 (ε * ϖ ^ m) b₄ t κ) K]
  [IsFractionRing (T1 (ε * ϖ ^ m) b₄ t κ) K] [Algebra (NR b₄ b₆ ϖ m ε) K]
  (hK : ∀ x, algebraMap (NR b₄ b₆ ϖ m ε) K (toNode b₄ hκ rfl x) =
    algebraMap (T1 (ε * ϖ ^ m) b₄ t κ) K x)
  [Algebra (RcT (ε * ϖ ^ m) b₄ t κ) K] [IsFractionRing (RcT (ε * ϖ ^ m) b₄ t κ) K]
  {ζ : K} (hζ : IsPrimitiveRoot ζ M') {ζe : K} (hζe : IsPrimitiveRoot ζe e)

include hϖ hker hε h3 hE hqM hq hM' hK hζ in
/-- **The node chart of a tame cover is tamely Kummer at the nodes** (from `hL`, `hunr₁`). -/
theorem Cov.isKummerNormAt_Bn (C : Cov ϖ b₄ b₆ t κ ε m hκ q e K) (j : Fin 2) :
    IsKummerNormAt ϖ m M' (uR b₄ b₆ ϖ m ε) (vR b₄ b₆ ϖ m ε) C.Bn
      (nodeIdeal b₄ b₆ ϖ m ε (θ_ϖ hker) (Nat.pos_of_neZero m) j) := by
  letI : Algebra (T1 (ε * ϖ ^ m) b₄ t κ) C.L := C.algT1
  haveI : IsScalarTower (T1 (ε * ϖ ^ m) b₄ t κ) K C.L := C.towT1
  letI : Algebra (T1 (ε * ϖ ^ m) b₄ t κ) C.B₁ := C.algB₁
  haveI : IsScalarTower (T1 (ε * ϖ ^ m) b₄ t κ) C.B₁ C.L := C.towB₁
  haveI : IsIntegralClosure C.B₁ (T1 (ε * ϖ ^ m) b₄ t κ) C.L := C.intB₁
  haveI : IsLocalization.Away (algebraMap (T1 (ε * ϖ ^ m) b₄ t κ) C.B₁
    (DT (ε * ϖ ^ m) b₄ t κ)) C.Bn := C.locBn
  haveI := TateGlue1.isFractionRing_NR hϖ hκ hε h3 hE K hK
  haveI := TateGlue1.isIntegralClosure_B hϖ hκ hε K hK C.L C.B₁ C.Bn
  exact isKummerNormAt_NR hϖ hker (.of_mul_eq_one_right εi hε) hqM hq hM' K hζ C.L C.hL
    (hunrLoc hker C.Bn (TateGlue1.hunr_B hκ hε C.B₁ C.Bn C.hBn C.hunr₁)) C.Bn j

include hϖ hker hε h3 hE hζe in
/-- **The cusp chart of a tame cover is tamely Kummer at the cusp points** (from `hd`,
`hunr₀`). -/
theorem Cov.isCuspNormAt_Bc (C : Cov ϖ b₄ b₆ t κ ε m hκ q e K)
    (𝔪 : Ideal (RcT (ε * ϖ ^ m) b₄ t κ)) [𝔪.IsMaximal]
    (hJ : J θ (R := RcT (ε * ϖ ^ m) b₄ t κ) ≤ 𝔪)
    (hs : CuspTower.sC (T0 (ε * ϖ ^ m) b₄ t κ) (TateGlue0.c0 (ε * ϖ ^ m) b₄ t κ)
      (h0 (ε * ϖ ^ m) b₄ t κ) ∈ 𝔪)
    (hz : algebraMap (T0 (ε * ϖ ^ m) b₄ t κ) (RcT (ε * ϖ ^ m) b₄ t κ)
      (z0 (ε * ϖ ^ m) b₄ t κ) ∈ 𝔪) :
    Cusp.IsCuspNormAt O e (CuspTower.sC (T0 (ε * ϖ ^ m) b₄ t κ)
      (TateGlue0.c0 (ε * ϖ ^ m) b₄ t κ) (h0 (ε * ϖ ^ m) b₄ t κ)) C.Bc 𝔪 := by
  letI : Algebra (T0 (ε * ϖ ^ m) b₄ t κ) C.L := C.algT0
  haveI : IsScalarTower (T0 (ε * ϖ ^ m) b₄ t κ) (RcT (ε * ϖ ^ m) b₄ t κ) C.L := C.towT0
  letI : Algebra (T0 (ε * ϖ ^ m) b₄ t κ) C.B₀ := C.algB₀
  haveI : IsScalarTower (T0 (ε * ϖ ^ m) b₄ t κ) C.B₀ C.L := C.towB₀
  haveI : IsIntegralClosure C.B₀ (T0 (ε * ϖ ^ m) b₄ t κ) C.L := C.intB₀
  haveI : IsLocalization.Away (algebraMap (T0 (ε * ϖ ^ m) b₄ t κ) C.B₀
    (TateGlue0.c0 (ε * ϖ ^ m) b₄ t κ)) C.Bc := C.locBc
  haveI := TateCuspCov.isIntegralClosure_B (π := ε * ϖ ^ m) (b₄ := b₄) (t := t) (κ := κ)
    C.L C.Bc C.B₀
  exact TateCuspCov.isCuspNormAt_cusp hϖ hker rfl (.of_mul_eq_one_right εi hε) h3 hE hκ K hζe
    C.L C.hd C.Bc (fun P _ hϖP Q _ hQ hz ↦ TateS5.hunr_Bc hκ C.hBc C.hunr₀ P hϖP Q hQ hz)
    𝔪 hJ hs hz

include hϖ hker hε h3 hE hb₆ in
/-- The cusp chart of a tame cover is finite over `Rc`. -/
theorem Cov.finite_Bc (C : Cov ϖ b₄ b₆ t κ ε m hκ q e K) :
    Module.Finite (RcT (ε * ϖ ^ m) b₄ t κ) C.Bc := by
  letI : Algebra (T0 (ε * ϖ ^ m) b₄ t κ) C.L := C.algT0
  haveI : IsScalarTower (T0 (ε * ϖ ^ m) b₄ t κ) (RcT (ε * ϖ ^ m) b₄ t κ) C.L := C.towT0
  letI : Algebra (T0 (ε * ϖ ^ m) b₄ t κ) C.B₀ := C.algB₀
  haveI : IsScalarTower (T0 (ε * ϖ ^ m) b₄ t κ) C.B₀ C.L := C.towB₀
  haveI : IsIntegralClosure C.B₀ (T0 (ε * ϖ ^ m) b₄ t κ) C.L := C.intB₀
  haveI : IsLocalization.Away (algebraMap (T0 (ε * ϖ ^ m) b₄ t κ) C.B₀
    (TateGlue0.c0 (ε * ϖ ^ m) b₄ t κ)) C.Bc := C.locBc
  haveI := TateCuspCov.isIntegralClosure_B (π := ε * ϖ ^ m) (b₄ := b₄) (t := t) (κ := κ)
    C.L C.Bc C.B₀
  have hεu : IsUnit ε := .of_mul_eq_one_right εi hε
  haveI := TateCuspCov.isDomain_Rc' hϖ rfl hεu h3 hE hκ
  haveI := TateCuspCov.isIntegrallyClosed_Rc' (θ := θ) hϖ hker rfl (Nat.pos_of_neZero m) hεu
    h3 hE hκ hb₆
  exact IsIntegralClosure.finite (RcT (ε * ϖ ^ m) b₄ t κ) K C.L C.Bc

/-- The `O`-algebra structure on a chart algebra `B` over an `O`-algebra `R` (through `R`). -/
abbrev algO {R B : Type u} [CommRing R] [Algebra O R] [CommRing B] [Algebra R B] : Algebra O B :=
  ((algebraMap R B).comp (algebraMap O R)).toAlgebra

include hϖ hker hε h3 hE hb₆ hqM hq hM' hK hζ hζe in
/-- **The unramified lift for a tame cover** (S5.7 (c), debt R1): over a perfect residue field,
there is a finite unramified `O' = O[X]/(f)` (`f` monic with irreducible separable reduction) and
a surjection `θ' : O' ↠ k'` over `θ` such that `O' ⊗_O C.Bn` and `O' ⊗_O C.Bc` satisfy the residue
facts `NodeNbhdRes θ'` and `CuspNbhdRes θ'` over the charts of `O'`. -/
theorem Cov.exists_unramifiedLift_residueFacts [PerfectField k] [hsq : Fact (IsSquare (θ b₆))]
    (C : Cov ϖ b₄ b₆ t κ ε m hκ q e K) :
    letI : Algebra O C.Bn := algO (R := NR b₄ b₆ ϖ m ε)
    letI : Algebra O C.Bc := algO (R := RcT (ε * ϖ ^ m) b₄ t κ)
    haveI : IsScalarTower O (NR b₄ b₆ ϖ m ε) C.Bn := IsScalarTower.of_algebraMap_eq' rfl
    haveI : IsScalarTower O (RcT (ε * ϖ ^ m) b₄ t κ) C.Bc := IsScalarTower.of_algebraMap_eq' rfl
    ∃ (f : O[X]) (_ : f.Monic) (_ : Irreducible (f.map (Ideal.Quotient.mk (maximalIdeal O)))),
      (f.map (Ideal.Quotient.mk (maximalIdeal O))).Separable ∧
      ∃ (k' : Type u) (_ : Field k') (θ' : AdjoinRoot f →+* k'), Function.Surjective θ' ∧
        (letI := baseChangeAlgebra O (AdjoinRoot f) (NR b₄ b₆ ϖ m ε) C.Bn
        letI : Algebra (NR (algebraMap O (AdjoinRoot f) b₄) (algebraMap O (AdjoinRoot f) b₆)
            (algebraMap O (AdjoinRoot f) ϖ) m (algebraMap O (AdjoinRoot f) ε))
            (AdjoinRoot f ⊗[O] C.Bn) :=
          ((algebraMap (AdjoinRoot f ⊗[O] NR b₄ b₆ ϖ m ε) (AdjoinRoot f ⊗[O] C.Bn)).comp
            (baseChangeNR b₄ b₆ ϖ m ε (AdjoinRoot f)).symm.toRingHom).toAlgebra
        NodeNbhdRes θ' (algebraMap O (AdjoinRoot f) b₄) (algebraMap O (AdjoinRoot f) b₆)
          (algebraMap O (AdjoinRoot f) ϖ) m (algebraMap O (AdjoinRoot f) ε) M'
          (AdjoinRoot f ⊗[O] C.Bn)) ∧
        ∀ (π' : AdjoinRoot f) (hπ : algebraMap O (AdjoinRoot f) (ε * ϖ ^ m) = π')
          [Algebra (RcT π' (algebraMap O (AdjoinRoot f) b₄) (algebraMap O (AdjoinRoot f) t)
            (algebraMap O (AdjoinRoot f) κ)) (AdjoinRoot f ⊗[O] C.Bc)],
          (∀ x, algebraMap (RcT π' (algebraMap O (AdjoinRoot f) b₄)
            (algebraMap O (AdjoinRoot f) t) (algebraMap O (AdjoinRoot f) κ))
              (AdjoinRoot f ⊗[O] C.Bc) x =
                baseChangeMap O (AdjoinRoot f) (RcT (ε * ϖ ^ m) b₄ t κ) C.Bc
                  ((baseChangeRc' (ε * ϖ ^ m) b₄ t κ (AdjoinRoot f) π' hπ).symm x)) →
          TateCuspCov.CuspNbhdRes θ' π' (algebraMap O (AdjoinRoot f) b₄)
            (algebraMap O (AdjoinRoot f) t) (algebraMap O (AdjoinRoot f) κ) e
            (AdjoinRoot f ⊗[O] C.Bc) := by
  letI : Algebra O C.Bn := algO (R := NR b₄ b₆ ϖ m ε)
  letI : Algebra O C.Bc := algO (R := RcT (ε * ϖ ^ m) b₄ t κ)
  haveI : IsScalarTower O (NR b₄ b₆ ϖ m ε) C.Bn := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower O (RcT (ε * ϖ ^ m) b₄ t κ) C.Bc := IsScalarTower.of_algebraMap_eq' rfl
  haveI := C.finite_Bc hϖ hker hε h3 hE hb₆
  have hker' : RingHom.ker θ = maximalIdeal O := by
    rw [hker, ← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ]
  have hπ0 : θ (ε * ϖ ^ m) = 0 := by
    rw [map_mul, map_pow, θ_ϖ hker, zero_pow (NeZero.ne m), mul_zero]
  have hr : θ (Classical.choose (hθ.out (Classical.choose hsq.out))) ^ 2 = θ b₆ := by
    rw [Classical.choose_spec (hθ.out (Classical.choose hsq.out)), sq]
    exact (Classical.choose_spec hsq.out).symm
  exact TateS6.exists_unramifiedLift_residueFacts (b₄ := b₄) (b₆ := b₆) (ε := ε) (π := ε * ϖ ^ m)
    (t := t) (κ := κ) hθ.out hker' (θ_ϖ hker) (Nat.pos_of_neZero m) M' C.Bn
    (C.isKummerNormAt_Bn hϖ hker hε h3 hE hqM hq hM' hK hζ)
    hπ0 hκ hr e C.Bc
    (fun 𝔪 _ hJ hs hz ↦ C.isCuspNormAt_Bc hϖ hker hε h3 hE hζe 𝔪 hJ hs hz)

end Cover

end TateS6

end SemistableReduction
