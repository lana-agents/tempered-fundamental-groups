/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Mathlib

/-!
# Field factors and localizations at idempotents (MR12 S5.7 (c), debt R1, factor step)

Generic commutative algebra for the base change of a tame cover along a finite étale `O → O'`:
the function field `L` becomes the reduced artinian ring `O' ⊗_O L`, the base changed cover is a
field factor `F` of it, and its normalisations are direct factors of the base changed
normalisations.

* **`FactorLocalization.exists_idempotent_of_surjective`**: a surjection `g : R → F` from a reduced
  artinian ring onto a field is cut out by an idempotent `e`: `g e = 1` and `g x = 0 ↔ e x = 0`;
* `FactorLocalization.injective_baseChange`: base change along a flat `O → O'` preserves injective
  algebra maps;
* **`FactorLocalization.isLocalization_away_lift`**: if `R = R₁[1/d]`, `s : R₁ → S₁` is a surjection
  onto a domain with `s x = 0 ↔ e x = 0` for an idempotent `e`, and `Y = S₁[1/s d]` with
  `s d ≠ 0`, then `Y = R[1/e]` through the induced map `R → Y`.
-/

universe u

open TensorProduct

namespace SemistableReduction

namespace FactorLocalization

/-- **A field factor of a reduced artinian ring is cut out by an idempotent.** -/
theorem exists_idempotent_of_surjective {R F : Type*} [CommRing R] [IsArtinianRing R]
    [IsReduced R] [Field F] (g : R →+* F) (hg : Function.Surjective g) :
    ∃ e : R, IsIdempotentElem e ∧ g e = 1 ∧ ∀ x, g x = 0 ↔ e * x = 0 := by
  classical
  haveI hmax : (RingHom.ker g).IsMaximal := RingHom.ker_isMaximal_of_surjective g hg
  let I : MaximalSpectrum R := ⟨RingHom.ker g, hmax⟩
  let E := IsArtinianRing.equivPi R
  let e : R := E.symm (Pi.single I 1)
  have hEe : ∀ J, E e J = Pi.single (M := fun J : MaximalSpectrum R ↦ R ⧸ J.asIdeal) I 1 J :=
    fun J ↦ by rw [AlgEquiv.apply_symm_apply]
  have hmk : ∀ x : R, g x = 0 ↔ Ideal.Quotient.mk I.asIdeal x = 0 := fun x ↦ by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    rfl
  have he1 : Ideal.Quotient.mk I.asIdeal e = 1 := by
    have h := hEe I
    rw [Pi.single_eq_same] at h
    exact h
  refine ⟨e, ?_, ?_, fun x ↦ ?_⟩
  · apply E.injective
    funext J
    rw [map_mul, Pi.mul_apply, hEe J]
    by_cases hJ : J = I
    · subst hJ; rw [Pi.single_eq_same, one_mul]
    · rw [Pi.single_eq_of_ne hJ, zero_mul]
  · have h : g (e - 1) = 0 := by
      rw [hmk, map_sub, he1, map_one, sub_self]
    rwa [map_sub, map_one, sub_eq_zero] at h
  · rw [hmk]
    constructor
    · intro hx
      apply E.injective
      funext J
      rw [map_mul, Pi.mul_apply, hEe J, map_zero, Pi.zero_apply]
      by_cases hJ : J = I
      · subst hJ
        rw [Pi.single_eq_same, one_mul]
        exact hx
      · rw [Pi.single_eq_of_ne hJ, zero_mul]
    · intro hx
      have h := congrArg (fun y ↦ E y I) hx
      simp only [map_mul, Pi.mul_apply, hEe I, Pi.single_eq_same, one_mul, map_zero,
        Pi.zero_apply] at h
      exact h

/-- **Flat base change preserves injective algebra maps.** -/
lemma injective_baseChange {O O' B L : Type*} [CommRing O] [CommRing O'] [CommRing B]
    [CommRing L] [Algebra O O'] [Algebra O B] [Algebra O L] [Module.Flat O O'] (f : B →ₐ[O] L)
    (hf : Function.Injective f) :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id O' O') f) := by
  have h := Module.Flat.lTensor_preserves_injective_linearMap (M := O') f.toLinearMap hf
  convert h using 1
  funext x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- **The localization of a direct factor**: let `R = R₁[1/d]`, `s : R₁ → S₁` a surjection onto a
domain whose kernel is the annihilator of an idempotent `e`, and `Y = S₁[1/s d]` with `s d ≠ 0`.
Then the induced map `R → Y` is the localization away from (the image of) `e`. -/
theorem isLocalization_away_lift {R₁ R S₁ Y : Type*} [CommRing R₁] [CommRing R] [CommRing S₁]
    [IsDomain S₁] [CommRing Y] [Algebra R₁ R] (d : R₁) [IsLocalization.Away d R]
    (s : R₁ →+* S₁) (hs : Function.Surjective s) (e : R₁) (he : IsIdempotentElem e)
    (hker : ∀ x, s x = 0 ↔ e * x = 0) [Algebra S₁ Y] [IsLocalization.Away (s d) Y]
    (hd : s d ≠ 0) :
    letI := (IsLocalization.Away.lift (S := R) d (g := (algebraMap S₁ Y).comp s)
      (IsLocalization.Away.algebraMap_isUnit (s d))).toAlgebra
    IsLocalization.Away (algebraMap R₁ R e) Y := by
  set ψ : R →+* Y := IsLocalization.Away.lift (S := R) d (g := (algebraMap S₁ Y).comp s)
    (IsLocalization.Away.algebraMap_isUnit (s d)) with hψdef
  letI := ψ.toAlgebra
  have hψ : ∀ x, ψ (algebraMap R₁ R x) = algebraMap S₁ Y (s x) := fun x ↦
    IsLocalization.Away.lift_eq d _ x
  have hse : s e = 1 := by
    have h := (hker (1 - e)).2 (by rw [mul_sub, mul_one, he.eq, sub_self])
    rwa [map_sub, map_one, sub_eq_zero, eq_comm] at h
  have hinj : Function.Injective (algebraMap S₁ Y) :=
    IsLocalization.injective Y (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  rw [IsLocalization.Away, isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    change IsUnit (ψ (algebraMap R₁ R e ^ n))
    rw [map_pow, hψ, hse, map_one, one_pow]
    exact isUnit_one
  · intro z
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (s d)) z
    obtain ⟨a, rfl⟩ := hs a
    refine ⟨(IsLocalization.mk' R a (⟨d ^ n, n, rfl⟩ : Submonoid.powers d), 1), ?_⟩
    change _ * ψ 1 = ψ (IsLocalization.mk' R a (⟨d ^ n, n, rfl⟩ : Submonoid.powers d))
    rw [map_one, mul_one, IsLocalization.mk'_eq_iff_eq_mul]
    have h := congrArg ψ (IsLocalization.mk'_spec R a (⟨d ^ n, n, rfl⟩ : Submonoid.powers d))
    rw [map_mul, hψ, hψ, map_pow] at h
    exact h.symm
  · intro x y hxy
    obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, hr⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers d) (x - y)
    have h0 : ψ (x - y) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.2 hxy
    have h := congrArg ψ (IsLocalization.mk'_spec R r (⟨d ^ n, n, rfl⟩ : Submonoid.powers d))
    simp only at hr
    rw [map_mul, hψ, hψ, hr, h0, zero_mul, eq_comm] at h
    have hsr : s r = 0 := hinj (h.trans (map_zero _).symm)
    refine ⟨⟨algebraMap R₁ R e, 1, pow_one _⟩, ?_⟩
    rw [← sub_eq_zero, ← mul_sub, ← hr, IsLocalization.mul_mk'_eq_mk'_of_mul, (hker r).1 hsr,
      IsLocalization.mk'_zero]

end FactorLocalization

end SemistableReduction
