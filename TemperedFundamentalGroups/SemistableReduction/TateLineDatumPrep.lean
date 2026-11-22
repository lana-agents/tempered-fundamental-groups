/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import TemperedFundamentalGroups.SemistableReduction.TateLineSpecial
import TemperedFundamentalGroups.SemistableReduction.P1ThreeDedekind

/-!
# Inputs of the vertex datum of a Galois Tate cover (MR13 step 7, D1)

* **`P1Three.y1bar_ne_zero`**: `ȳ ≠ 0` in `R1/J` (`R1/J ≃ R1 k ā` and `k[Y] → R1 k ā` is
  injective);
* **`TateS6.vertexSp_y_ne_zero`**: `ȳ ≠ 0` in the vertex chart over `V₁`;
* **`TateS6.vertexSp_etale`**: the vertex chart is étale over `R1/J`;
* **`TateS6.vertexActHom`**, **`vertexActHom_one`**, **`vertexActHom_mul`**: the action of
  `Γ_v` on the vertex chart as a multiplicative family of `R1/J`-algebra maps;
* **`TateS6.CovData.card_stabilizer_ne_zero`** (tameness of `Γ_v`): `|Stab(Q)|` is invertible
  in `k` if `[L : K] ∣ e` and `e` is invertible in `k`.
-/

universe u

open Polynomial
open scoped Pointwise

namespace SemistableReduction

namespace P1Three

variable {O : Type u} [CommRing O] (a : O) {k : Type u} [Field k] {θ : O →+* k}
  [Fact (Function.Surjective θ)]

/-- **`ȳ ≠ 0` in `R1/J`.** -/
lemma y1bar_ne_zero :
    (Ideal.Quotient.mk (AdmissibleLift.J θ (R := R1 O a)) (y1 O a) : EtaleTower.Ts θ (R1 O a)) ≠
      0 := by
  intro h
  have h1 := congrArg (tsEquiv1 a (θ := θ)) h
  rw [tsEquiv1_mk, map_zero, y1, toBar1_of, Polynomial.map_X] at h1
  have hdeg : (G1 k (θ a)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (monic_G1 k (θ a)).ne_zero, natDegree_G1]
    exact_mod_cast (by norm_num : (3 : ℕ) ≠ 0)
  exact Polynomial.X_ne_zero ((AdjoinRoot.of.injective_of_degree_ne_zero hdeg)
    (h1.trans (map_zero _).symm))

end P1Three

open TateTwoChart TateTwoChartNode TateGlue0 EtaleTower

namespace TateS6

noncomputable section

/-- **Tameness of the decomposition groups**: `|Stab(Q)| ∣ |Gal(L/K)| = [L : K] ∣ e`. -/
theorem CovData.card_stabilizer_ne_zero {A : Type u} [CommRing A] {K : Type u} [Field K]
    {D : ProjectiveLine.TwoChartRings A} {Rn Rc : Type u} [CommRing Rn] [CommRing Rc]
    [Algebra D.R1 K] [Algebra Rn K] [Algebra Rc K] [Algebra D.R0 Rc] {toN : D.R1 → Rn}
    {dT : D.R1} {c0 : D.R0} {ϖ1 : D.R1} {ϖ0 : D.R0} {I0 : Ideal D.R0} {q e : ℕ}
    (C : CovData K D Rn Rc toN dT c0 ϖ1 ϖ0 I0 q e) (Q : Ideal C.B₁) {k : Type*} [Field k]
    (he : (e : k) ≠ 0) :
    (Nat.card (MulAction.stabilizer (C.L ≃ₐ[K] C.L) Q) : k) ≠ 0 := by
  have h1 : Nat.card (MulAction.stabilizer (C.L ≃ₐ[K] C.L) Q) ∣ e :=
    (Subgroup.card_subgroup_dvd_card _).trans
      ((IsGalois.card_aut_eq_finrank K C.L).symm ▸ C.hd)
  obtain ⟨c, hc⟩ := h1
  intro h
  apply he
  rw [hc, Nat.cast_mul, h, zero_mul]

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {k : Type u} [Field k]
  {θ : O →+* k} [hθ : Fact (Function.Surjective θ)]
  {ϖ b₄ b₆ t κ ε εi : O} {m : ℕ} [NeZero m]
  (hϖ : Irreducible ϖ) (hker : RingHom.ker θ = Ideal.span {ϖ})
  {hκ : κ * (t ^ 2 - b₆) = 1} (hε : εi * ε = 1) (h3 : (3 : O) ≠ 0)
  (hE : TemperedFundamentalGroups.TateNormal.tateE (ε * ϖ ^ m) b₄ b₆ ≠ 0)
  {q e : ℕ} {K : Type u} [Field K] [Algebra (T1 (ε * ϖ ^ m) b₄ t κ) K]
  [IsFractionRing (T1 (ε * ϖ ^ m) b₄ t κ) K] [Algebra (NR b₄ b₆ ϖ m ε) K]
  [Algebra (RcT (ε * ϖ ^ m) b₄ t κ) K]

set_option quotPrecheck false in
/-- `P_ℓ` for the Tate data of the section. -/
local notation "𝓅" => lineP (ε * ϖ ^ m) b₄ t κ (θπ (ε := ε) (m := m) hker)

variable (a : O) (ha0 : θ a ≠ 0) (ha1 : θ a ≠ 1) (C : Cov ϖ b₄ b₆ t κ ε m hκ q e K)

include hϖ hε h3 hE

/-- **The vertex chart is a domain.** -/
theorem vertexSp_isDomain (𝔓 : Ideal C.B₁) [𝔓.IsPrime] [𝔓.LiesOver 𝓅] :
    IsDomain (vertexSp hϖ hker hε h3 hE a ha0 ha1 C 𝔓).C1 :=
  ComponentChart.isDomain_C1 (Q := 𝔓)
    (glD_notMem_lineP (ε := ε) (m := m) (b₄ := b₄) (t := t) (κ := κ) hker)

/-- **The vertex chart is étale over `R1/J`.** -/
theorem vertexSp_etale (𝔓 : Ideal C.B₁) [𝔓.IsPrime] [𝔓.LiesOver 𝓅] :
    Algebra.Etale (Ts θ (P1Three.R1 O a)) (vertexSp hϖ hker hε h3 hE a ha0 ha1 C 𝔓).C1 :=
  haveI := vertexChart_etale hϖ hker hε h3 hE C 𝔓
  P1Three.CuspChart.etale_via
    (vertexBaseEquiv (ε := ε) (m := m) (b₄ := b₄) (t := t) (κ := κ) hker a ha0 ha1)
    (ComponentChart.C1 𝓅 (glD (ε * ϖ ^ m) b₄ t κ) 𝔓)

/-- **`ȳ ≠ 0` in the vertex chart.** -/
theorem vertexSp_y_ne_zero (𝔓 : Ideal C.B₁) [𝔓.IsPrime] [𝔓.LiesOver 𝓅] :
    algebraMap (Ts θ (P1Three.R1 O a)) (vertexSp hϖ hker hε h3 hE a ha0 ha1 C 𝔓).C1
      (Ideal.Quotient.mk _ (P1Three.y1 O a)) ≠ 0 := by
  have hinj := ComponentChart.injective_algebraMap_R (Q := 𝔓)
    (glD_notMem_lineP (ε := ε) (m := m) (b₄ := b₄) (t := t) (κ := κ) hker)
  intro h
  have h' : algebraMap (ComponentChart.R 𝓅 (glD (ε * ϖ ^ m) b₄ t κ))
      (ComponentChart.C1 𝓅 (glD (ε * ϖ ^ m) b₄ t κ) 𝔓)
      ((vertexBaseEquiv (ε := ε) (m := m) (b₄ := b₄) (t := t) (κ := κ) hker a ha0 ha1).symm
        (Ideal.Quotient.mk _ (P1Three.y1 O a))) = 0 := h
  refine P1Three.y1bar_ne_zero a (θ := θ)
    ((vertexBaseEquiv (ε := ε) (m := m) (b₄ := b₄) (t := t) (κ := κ) hker a ha0 ha1).symm.injective
      ((hinj (h'.trans (map_zero _).symm)).trans (map_zero _).symm))

/-- **The action of `Γ_v` on the vertex chart** as `R1/J`-algebra maps. -/
def vertexActHom (𝔓 : Ideal C.B₁) [𝔓.IsPrime] [𝔓.LiesOver 𝓅] :
    MulAction.stabilizer (C.L ≃ₐ[K] C.L) 𝔓 →
      ((vertexSp hϖ hker hε h3 hE a ha0 ha1 C 𝔓).C1 →ₐ[Ts θ (P1Three.R1 O a)]
        (vertexSp hϖ hker hε h3 hE a ha0 ha1 C 𝔓).C1) :=
  vertexAct hϖ hker hε h3 hE a ha0 ha1 C 𝔓

theorem vertexActHom_one (𝔓 : Ideal C.B₁) [𝔓.IsPrime] [𝔓.LiesOver 𝓅] :
    vertexActHom hϖ hker hε h3 hE a ha0 ha1 C 𝔓 1 = AlgHom.id _ _ :=
  AlgHom.ext fun x ↦ vertexAct_one hϖ hker hε h3 hE a ha0 ha1 C 𝔓 x

theorem vertexActHom_mul (𝔓 : Ideal C.B₁) [𝔓.IsPrime] [𝔓.LiesOver 𝓅]
    (σ τ : MulAction.stabilizer (C.L ≃ₐ[K] C.L) 𝔓) :
    vertexActHom hϖ hker hε h3 hE a ha0 ha1 C 𝔓 (σ * τ) =
      (vertexActHom hϖ hker hε h3 hE a ha0 ha1 C 𝔓 σ).comp
        (vertexActHom hϖ hker hε h3 hE a ha0 ha1 C 𝔓 τ) :=
  AlgHom.ext fun x ↦ vertexAct_mul hϖ hker hε h3 hE a ha0 ha1 C 𝔓 σ τ x

end

end TateS6

end SemistableReduction
