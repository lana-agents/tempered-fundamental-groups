/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import TemperedFundamentalGroups.SemistableReduction.TateTwoChart
import TemperedFundamentalGroups.SemistableReduction.UnramifiedHorizontal
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# The origin section of the chart `T0` and the horizontal half of `hunr₀` (MR13)

The origin `O` of the Tate curve is the section `h = z = 0` of the chart `T0 = O[h][z]/(G₀)`,
with ideal `I₀ = (h, z)` (the exceptional prime of `hunr₀`). Here:

* **`TateOrigin.ev0`**: the evaluation `T0 → O` at `h = z = 0` (`G₀(0, 0) = 0`);
* **`TateOrigin.sub_ev0_mem`**: `x − ev0 x ∈ I₀` for every `x ∈ T0` (so `T0/I₀ ≅ O`);
* **`TateOrigin.eq_origin`**: over a DVR `O` with uniformizer `ϖ`, a prime of `T0` containing
  `h` and `z` but not `ϖ` is `I₀` (the origin of the generic fibre);
* **`TateOrigin.exists_notMem`**: every prime `𝔮 ∌ ϖ` of `T0` other than `I₀` avoids `h` or `z`;
* **`TateOrigin.hunr₀_of_away`**: the `hunr₀`-shaped statement for the normalisation `B₀` of `T0`
  in `L` from the cover being unramified over `D(ϖ h)` and `D(ϖ z)` (the generic fibre of `V₀`
  minus the origin) and the vertical case (debt A1).
-/

universe u

open Polynomial

namespace SemistableReduction

open TateTwoChart

namespace TateOrigin

noncomputable section

variable {O : Type u} [CommRing O] (π b₄ t κ : O)

lemma eval₂_G0 : (G0 π b₄ t κ).eval₂ (Polynomial.evalRingHom (0 : O)) 0 = 0 := by
  simp only [G0, eval₂_add, eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_C, coe_evalRingHom,
    eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_one]
  ring

/-- **The evaluation `T0 → O` at the origin `h = z = 0`.** -/
def ev0 : T0 π b₄ t κ →+* O :=
  AdjoinRoot.lift (Polynomial.evalRingHom (0 : O)) 0 (eval₂_G0 π b₄ t κ)

/-- The ideal `I₀ = (h, z)` of the origin section. -/
abbrev originIdeal : Ideal (T0 π b₄ t κ) := Ideal.span {h0 π b₄ t κ, z0 π b₄ t κ}

lemma ev0_mk (p : O[X][X]) :
    ev0 π b₄ t κ (AdjoinRoot.mk _ p) = (p.coeff 0).coeff 0 := by
  rw [ev0, AdjoinRoot.lift_mk, Polynomial.eval₂_at_zero, Polynomial.coe_evalRingHom,
    ← Polynomial.coeff_zero_eq_eval_zero]

/-- **`x − ev0 x ∈ I₀`.** -/
theorem sub_ev0_mem (x : T0 π b₄ t κ) :
    x - algebraMap O (T0 π b₄ t κ) (ev0 π b₄ t κ x) ∈ originIdeal π b₄ t κ := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨r, hr⟩ := Polynomial.X_dvd_sub_C (p := p)
  obtain ⟨r', hr'⟩ := Polynomial.X_dvd_sub_C (p := p.coeff 0)
  obtain ⟨c, hc⟩ : ∃ c, (p.coeff 0).coeff 0 = c := ⟨_, rfl⟩
  have hp : p = X * r + C (X * r') + C (C c) := by
    rw [← hr, ← hr', ← hc, map_sub]
    ring
  have hx : AdjoinRoot.mk (G0 π b₄ t κ) p -
      algebraMap O (T0 π b₄ t κ) (ev0 π b₄ t κ (AdjoinRoot.mk _ p)) =
      z0 π b₄ t κ * AdjoinRoot.mk _ r + h0 π b₄ t κ * AdjoinRoot.of _ r' := by
    rw [ev0_mk, hc]
    conv_lhs => rw [hp]
    rw [map_add, map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.mk_C, map_mul,
      AdjoinRoot.algebraMap_eq', RingHom.comp_apply, Polynomial.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
    simp only [h0, z0, AdjoinRoot.of, RingHom.comp_apply]
    ring
  rw [hx]
  exact add_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

/-- **The origin of the generic fibre**: over a DVR `O` with uniformizer `ϖ`, a prime of `T0`
containing `h` and `z` but not `ϖ` is `I₀`. -/
theorem eq_origin [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ)
    (𝔮 : Ideal (T0 π b₄ t κ)) [h𝔮 : 𝔮.IsPrime] (hϖ𝔮 : algebraMap O (T0 π b₄ t κ) ϖ ∉ 𝔮)
    (hh : h0 π b₄ t κ ∈ 𝔮) (hz : z0 π b₄ t κ ∈ 𝔮) : 𝔮 = originIdeal π b₄ t κ := by
  have hI : originIdeal π b₄ t κ ≤ 𝔮 := by
    rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hh, hz⟩
  refine le_antisymm (fun x hx ↦ ?_) hI
  set p := 𝔮.comap (algebraMap O (T0 π b₄ t κ))
  have hp0 : p = ⊥ := by
    by_contra hne
    have hmax : p.IsMaximal := IsPrime.to_maximal_ideal hne
    have hϖp : ϖ ∈ p := by
      rw [IsLocalRing.eq_maximalIdeal hmax]
      exact (IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ.not_isUnit
    exact hϖ𝔮 hϖp
  have hev : ev0 π b₄ t κ x ∈ p := by
    change algebraMap O (T0 π b₄ t κ) (ev0 π b₄ t κ x) ∈ 𝔮
    have h1 := hI (sub_ev0_mem π b₄ t κ x)
    have h2 := 𝔮.sub_mem hx h1
    rwa [sub_sub_cancel] at h2
  rw [hp0, Ideal.mem_bot] at hev
  have h := sub_ev0_mem π b₄ t κ x
  rwa [hev, map_zero, sub_zero] at h

/-- **Every prime `𝔮 ∌ ϖ` of `T0` other than the origin avoids `h` or `z`.** -/
theorem exists_notMem [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ)
    (𝔮 : Ideal (T0 π b₄ t κ)) (h𝔮 : 𝔮.IsPrime) (hϖ𝔮 : algebraMap O (T0 π b₄ t κ) ϖ ∉ 𝔮)
    (hne : 𝔮 ≠ originIdeal π b₄ t κ) :
    ∃ g ∈ ({h0 π b₄ t κ, z0 π b₄ t κ} : Set (T0 π b₄ t κ)), g ∉ 𝔮 := by
  by_contra hall
  push Not at hall
  exact hne (eq_origin π b₄ t κ hϖ 𝔮 hϖ𝔮 (hall _ (by simp)) (hall _ (by simp)))

/-- **`hunr₀` from the cover data and the vertical case**: if the normalisation `B₀` of `T0` in
`L` is unramified over `D(ϖ h)` and `D(ϖ z)` (the cover is unramified over the generic fibre of
`V₀` off the origin) and at the vertical primes, then the `hunr₀` hypothesis of the Tate S5/S6
chain (`TateS6.CovData.hunr₀`) holds. -/
theorem hunr₀_of_away [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ)
    [IsDomain (T0 π b₄ t κ)] {K L B₀ : Type*} [Field K] [Algebra (T0 π b₄ t κ) K]
    [IsFractionRing (T0 π b₄ t κ) K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [Algebra (T0 π b₄ t κ) L] [IsScalarTower (T0 π b₄ t κ) K L]
    [CommRing B₀] [Algebra (T0 π b₄ t κ) B₀] [Algebra B₀ L] [IsScalarTower (T0 π b₄ t κ) B₀ L]
    [IsIntegralClosure B₀ (T0 π b₄ t κ) L]
    (hh : Algebra.FormallyUnramified (T0 π b₄ t κ) (Localization.Away
      (algebraMap (T0 π b₄ t κ) B₀ (algebraMap O (T0 π b₄ t κ) ϖ * h0 π b₄ t κ))))
    (hz : Algebra.FormallyUnramified (T0 π b₄ t κ) (Localization.Away
      (algebraMap (T0 π b₄ t κ) B₀ (algebraMap O (T0 π b₄ t κ) ϖ * z0 π b₄ t κ))))
    (hV : ∀ (P : Ideal (T0 π b₄ t κ)) [P.IsMaximal], algebraMap O (T0 π b₄ t κ) ϖ ∈ P →
      ∀ (Q : Ideal B₀) [Q.IsPrime], Q.comap (algebraMap (T0 π b₄ t κ) B₀) < P →
        Q.comap (algebraMap (T0 π b₄ t κ) B₀) ≠ originIdeal π b₄ t κ →
        algebraMap O (T0 π b₄ t κ) ϖ ∈ Q.comap (algebraMap (T0 π b₄ t κ) B₀) →
        Algebra.IsUnramifiedAt (T0 π b₄ t κ) Q) :
    ∀ (P : Ideal (T0 π b₄ t κ)) [P.IsMaximal], algebraMap O (T0 π b₄ t κ) ϖ ∈ P →
      ∀ (Q : Ideal B₀) [Q.IsPrime], Q.comap (algebraMap (T0 π b₄ t κ) B₀) < P →
        Q.comap (algebraMap (T0 π b₄ t κ) B₀) ≠ originIdeal π b₄ t κ →
        Algebra.IsUnramifiedAt (T0 π b₄ t κ) Q :=
  UnramifiedHorizontal.hunr_of_away_ne K L (algebraMap O (T0 π b₄ t κ) ϖ)
    (originIdeal π b₄ t κ) {h0 π b₄ t κ, z0 π b₄ t κ}
    (fun g hg ↦ by
      rcases hg with rfl | hg
      · exact hh
      · rw [Set.mem_singleton_iff.mp hg]
        exact hz)
    (fun 𝔮 h𝔮 hϖ𝔮 hne ↦ exists_notMem π b₄ t κ hϖ 𝔮 h𝔮 hϖ𝔮 hne) hV

end

end TateOrigin

end SemistableReduction
