/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import TemperedFundamentalGroups.SemistableReduction.TateCovRationalLift
import TemperedFundamentalGroups.SemistableReduction.FactorShrink

/-!
# The residue facts of a Tate cover pass to direct factors (S5.7 (c), debt R1, factor step)

For `Y = X[1/e]`, `e ∈ X` idempotent (a direct factor of `X`, e.g. the normalisation in one field
factor of `O' ⊗_O L` inside the normalisation `O' ⊗_O B` in `O' ⊗_O L`):

* `FactorShrink.surjective_algebraMap_of_isIdempotentElem`: `X → Y` is surjective;
* **`TateTwoChartNode.NodeNbhdRes.of_isLocalization_away`**: the residue facts at the nodes pass
  from `X` to `Y` (`IsKummerNormAtRes.of_isLocalization_away`);
* `TateCuspCov.surjective_residue_of_surjective`: the residue condition at the étale points passes
  along surjections;
* **`TateCuspCov.CuspNbhdRes.of_isLocalization_away`**: the residue facts on the cusp chart pass
  from `X` to `Y`.
-/

universe u

open TensorProduct

namespace SemistableReduction

namespace FactorShrink

/-- The localization away from an idempotent is a quotient. -/
lemma surjective_algebraMap_of_isIdempotentElem {X Y : Type*} [CommRing X] [CommRing Y]
    [Algebra X Y] {e : X} (he : IsIdempotentElem e) [IsLocalization.Away e Y] :
    Function.Surjective (algebraMap X Y) := by
  have hu : IsUnit (algebraMap X Y e) := IsLocalization.Away.algebraMap_isUnit e
  have h1 : algebraMap X Y e = 1 := by
    obtain ⟨u, hu⟩ := hu
    have h := congrArg (algebraMap X Y) he.eq
    rw [map_mul, ← hu] at h
    have := congrArg (· * ((u⁻¹ : Yˣ) : Y)) h
    simp only [mul_assoc, Units.mul_inv, mul_one] at this
    exact hu ▸ this
  intro y
  obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers e) y
  refine ⟨x, ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq, map_pow, h1, one_pow, mul_one]

end FactorShrink

namespace TateTwoChartNode

variable {O : Type u} [CommRing O] {k : Type u} [Field k] {θ : O →+* k} {b₄ b₆ ϖ : O} {m : ℕ}
  {ε : O} {M' : ℕ}

/-- **The residue facts at the nodes pass to a direct factor** `Y = X[1/e]`. -/
theorem NodeNbhdRes.of_isLocalization_away (hθ : Function.Surjective θ) {X Y : Type u}
    [CommRing X] [CommRing Y] [Algebra (NR b₄ b₆ ϖ m ε) X] [Algebra (NR b₄ b₆ ϖ m ε) Y]
    [Algebra X Y] [IsScalarTower (NR b₄ b₆ ϖ m ε) X Y]
    (h : NodeNbhdRes θ b₄ b₆ ϖ m ε M' X) (e : X) (he : IsIdempotentElem e)
    [IsLocalization.Away e Y] : NodeNbhdRes θ b₄ b₆ ϖ m ε M' Y := fun hϖ hm j ↦
  haveI := isMaximal_nodeIdeal (b₄ := b₄) (b₆ := b₆) (ε := ε) hθ hϖ hm j
  (h hϖ hm j).of_isLocalization_away e he

end TateTwoChartNode

namespace TateCuspCov

open TateTwoChart
open AdmissibleLift (J)
open FormalKummer (Cs Rs sIdeal)

variable {O : Type u} [CommRing O] {k : Type u} [Field k] {θ : O →+* k}

/-- The residue condition at the étale points passes along surjections `B → B'` (generic in the
chart `R`). -/
lemma surjective_residue_of_surjective {R : Type u} [CommRing R] [Algebra O R] {B B' : Type u}
    [CommRing B] [CommRing B'] [Algebra R B] [Algebra R B'] (φ : B →ₐ[R] B')
    (hφ : Function.Surjective φ) (𝔪s : Ideal (Rs θ R))
    (h : ∀ P : Ideal (Cs θ R B), P.IsPrime → P.comap (algebraMap (Rs θ R) (Cs θ R B)) = 𝔪s →
      Function.Surjective ((Ideal.Quotient.mk P).comp (algebraMap (Rs θ R) (Cs θ R B))))
    (P : Ideal (Cs θ R B')) (hP : P.IsPrime)
    (hPc : P.comap (algebraMap (Rs θ R) (Cs θ R B')) = 𝔪s) :
    Function.Surjective ((Ideal.Quotient.mk P).comp (algebraMap (Rs θ R) (Cs θ R B'))) := by
  have hle : (J θ (R := R)).map (algebraMap R B) ≤
      ((J θ (R := R)).map (algebraMap R B')).comap (φ : B →+* B') := by
    rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.comp_apply, AlgHom.coe_toRingHom, φ.commutes]
    exact Ideal.mem_map_of_mem _ ha
  let ψ : Cs θ R B →+* Cs θ R B' :=
    Ideal.quotientMap ((J θ (R := R)).map (algebraMap R B')) (φ : B →+* B') hle
  have hψs : Function.Surjective ψ := Ideal.quotientMap_surjective hφ
  have hψ : ∀ x : Rs θ R, ψ (algebraMap _ (Cs θ R B) x) = algebraMap _ (Cs θ R B') x := fun x ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.algebraMap_quotient_map_quotient,
      Ideal.Quotient.algebraMap_quotient_map_quotient, Ideal.quotientMap_mk]
    exact congrArg _ (φ.commutes x)
  haveI : (P.comap ψ).IsPrime := Ideal.comap_isPrime _ _
  have hQc : (P.comap ψ).comap (algebraMap (Rs θ R) (Cs θ R B)) = 𝔪s := by
    rw [← hPc, Ideal.comap_comap]
    congr 1
    exact RingHom.ext hψ
  have hsurj := h _ inferInstance hQc
  intro y
  obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨c, rfl⟩ := hψs c'
  obtain ⟨x, hx⟩ := hsurj (Ideal.Quotient.mk _ c)
  refine ⟨x, ?_⟩
  rw [RingHom.comp_apply, Ideal.Quotient.eq] at hx ⊢
  rw [← hψ, ← map_sub]
  exact hx

variable {π b₄ t κ : O} {e₀ : ℕ}

/-- **The residue facts on the cusp chart pass to a direct factor** `Y = X[1/e]`. -/
theorem CuspNbhdRes.of_isLocalization_away {X Y : Type u} [CommRing X] [CommRing Y]
    [Algebra (RcT π b₄ t κ) X] [Algebra (RcT π b₄ t κ) Y] [Algebra X Y]
    [IsScalarTower (RcT π b₄ t κ) X Y] (h : CuspNbhdRes θ π b₄ t κ e₀ X) (e : X)
    (he : IsIdempotentElem e) [IsLocalization.Away e Y] : CuspNbhdRes θ π b₄ t κ e₀ Y := by
  intro 𝔪 _ hJ hs
  obtain ⟨h1, h2⟩ := h 𝔪 hJ hs
  refine ⟨fun hz ↦ (h1 hz).of_isLocalization_away e he, fun hz ↦ ?_⟩
  exact surjective_residue_of_surjective (IsScalarTower.toAlgHom (RcT π b₄ t κ) X Y)
    (FactorShrink.surjective_algebraMap_of_isIdempotentElem he) _ (h2 hz)

end TateCuspCov

end SemistableReduction
