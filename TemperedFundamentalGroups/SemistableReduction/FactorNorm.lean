/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import TemperedFundamentalGroups.SemistableReduction.BaseChangeFactors
import TemperedFundamentalGroups.SemistableReduction.FactorLocalization

/-!
# The normalisation in a field factor as a direct factor (MR12 S5.7 (c), debt R1)

For `O → O'` finite étale and flat, `B` the normalisation of `T` in `L` and a field factor
`f : O' ⊗_O L ↠ F`, the normalisation `factorNorm` of `T' ≅ O' ⊗_O T` in `F` is the image of
`O' ⊗_O B` (`mem_factorNorm`); here:

* `BaseChangeFactors.factorSurj`: the surjection `O' ⊗_O B ↠ factorNorm`;
* **`BaseChangeFactors.exists_idempotent_factorSurj`**: its kernel is the annihilator of an
  idempotent of `O' ⊗_O B` mapping to `1` in `F`
  (`FactorLocalization.exists_idempotent_of_surjective` in the reduced artinian `O' ⊗_O L`, and
  the idempotent is integral over `T'`).
-/

universe u

open TensorProduct

namespace SemistableReduction

namespace BaseChangeFactors

variable {O O' : Type u} [CommRing O] [CommRing O'] [Algebra O O'] {T : Type u} [CommRing T]
  [Algebra O T] {L : Type u} [Field L] [Algebra O L] [Algebra T L] [IsScalarTower O T L]
  {T' : Type*} [CommRing T'] [Algebra O' T'] {e : O' ⊗[O] T ≃ₐ[O'] T'} {F : Type*} [Field F]
  [Algebra T' F] (B : Type*) [CommRing B] [Algebra O B] [Algebra T B] [Algebra B L]
  [IsScalarTower O T B] [IsScalarTower O B L] [IsScalarTower T B L] [IsIntegralClosure B T L]

/-- **The surjection `O' ⊗_O B ↠ factorNorm`.** -/
def factorSurj (hO : (algebraMap O O').Etale)
    (f : @AlgHom T' (O' ⊗[O] L) F _ _ _ (baseChangeAlgebraOfEquiv O O' e L) _) :
    O' ⊗[O] B →+* factorNorm O O' T L e f :=
  letI := baseChangeAlgebraOfEquiv O O' e L
  (f.toRingHom.comp (baseChangeMap O O' B L).toRingHom).codRestrict
    (factorNorm O O' T L e f) fun x ↦ (mem_factorNorm O O' hO B f _).2 ⟨x, rfl⟩

lemma factorSurj_apply (hO : (algebraMap O O').Etale)
    (f : @AlgHom T' (O' ⊗[O] L) F _ _ _ (baseChangeAlgebraOfEquiv O O' e L) _) (x : O' ⊗[O] B) :
    (factorSurj B hO f x : F) = f (baseChangeMap O O' B L x) := rfl

lemma factorSurj_surjective (hO : (algebraMap O O').Etale)
    (f : @AlgHom T' (O' ⊗[O] L) F _ _ _ (baseChangeAlgebraOfEquiv O O' e L) _) :
    Function.Surjective (factorSurj B hO f) := by
  rintro ⟨y, hy⟩
  obtain ⟨b, rfl⟩ := (mem_factorNorm O O' hO B f y).1 hy
  exact ⟨b, rfl⟩

/-- **The normalisation in a factor is cut out by an idempotent of `O' ⊗_O B`.** -/
theorem exists_idempotent_factorSurj [Module.Finite O O'] [Module.Flat O O']
    (hO : (algebraMap O O').Etale)
    (f : @AlgHom T' (O' ⊗[O] L) F _ _ _ (baseChangeAlgebraOfEquiv O O' e L) _)
    (hf : Function.Surjective f) :
    ∃ ee : O' ⊗[O] B, IsIdempotentElem ee ∧ f (baseChangeMap O O' B L ee) = 1 ∧
      ∀ x, factorSurj B hO f x = 0 ↔ ee * x = 0 := by
  letI := baseChangeAlgebraOfEquiv O O' e L
  haveI := isArtinianRing_baseChange O O' L
  haveI := isReduced_baseChange O O' L hO
  obtain ⟨ε, hε, hε1, hker⟩ :=
    FactorLocalization.exists_idempotent_of_surjective (f : O' ⊗[O] L →+* F) hf
  letI := baseChangeAlgebra O O' B L
  have hB : IsIntegralClosure (O' ⊗[O] B) T' (O' ⊗[O] L) :=
    isIntegralClosure_baseChange_of_equiv O O' T L B hO e
  have hint : IsIntegral T' ε := by
    refine ⟨Polynomial.X * (Polynomial.X - Polynomial.C 1),
      Polynomial.monic_X.mul (Polynomial.monic_X_sub_C 1), ?_⟩
    simp [Polynomial.eval₂_sub, mul_sub, hε.eq]
  obtain ⟨b, hb⟩ := (hB.isIntegral_iff (R := T')).1 hint
  have hinj : Function.Injective (baseChangeMap O O' B L) :=
    FactorLocalization.injective_baseChange _ (IsIntegralClosure.algebraMap_injective B T L)
  have hb' : baseChangeMap O O' B L b = ε := hb
  refine ⟨b, ?_, ?_, fun x ↦ ?_⟩
  · change b * b = b
    apply hinj
    rw [map_mul, hb', hε.eq]
  · rw [hb']
    exact hε1
  · rw [← Subtype.coe_inj, factorSurj_apply, ZeroMemClass.coe_zero]
    refine (hker _).trans ?_
    rw [← hb', ← map_mul, ← map_zero (baseChangeMap O O' B L)]
    exact hinj.eq_iff

end BaseChangeFactors

end SemistableReduction
