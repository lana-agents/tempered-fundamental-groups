/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import TemperedFundamentalGroups.SemistableReduction.TateLineDatumPrep
import TemperedFundamentalGroups.SemistableReduction.P1ThreeDatumOfCover

/-!
# The vertex datum of a Galois Tate cover (MR13 step 7, D1)

For a tame Galois cover `C : TateS6.Cov …` (`[L : K] ∣ e`, `e` invertible in `k`) and a
component `𝔓` of the special fibre of `C.B₁` over the generic point `P_ℓ` of the line `ℓ`, the
decomposition group `Γ_v = Stab(𝔓)` acts on the tame cover of `ℙ¹_k ∖ {0, 1, ā}` defined by the
component (`P1Three.datumOfCover` applied to the vertex chart `TateS6.vertexSp` over `V₁`):

* **`TateS6.vertexDatum`**: the datum `P1Three.Datum O θ a` (`Sp` = the vertex chart over `V₁`,
  `S0` = the normalisation of `R0/J` in `Sp.C1[1/ȳ]`, `ω` the overlap identification);
* **`TateS6.vertexDatumAct`**: the action `Γ_v → (vertexDatum).Hom (vertexDatum)`, with
  **`vertexDatumAct_one`**, **`vertexDatumAct_mul`**;
* the hypotheses of B4′ (`P1ThreeCuspStab.exists_cusp_stabilisers`) in the form of its
  consumers: **`vertexDatumAct_faithful`** (`hfaith`), **`vertexDatum_conn`** (`hconn`),
  **`vertexDatum_finrank`** (`hdeg`) and **`vertexDatum_card_ne_zero`** (`hG`).
-/

universe u

open Polynomial
open scoped Pointwise

namespace SemistableReduction

open TateTwoChart TateTwoChartNode TateGlue0 EtaleTower

namespace TateS6

noncomputable section

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {k : Type u} [Field k]
  [IsAlgClosed k] {θ : O →+* k} [hθ : Fact (Function.Surjective θ)]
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
  (he : (e : k) ≠ 0)

include hϖ hε h3 hE he

/-- **The vertex datum of the component `𝔓`**: the tame cover of `ℙ¹_k ∖ {0, 1, ā}` given by
the vertex chart over `V₁` and its normalisation over `V₀`. -/
def vertexDatum (𝔓 : Ideal C.B₁) [𝔓.IsPrime] [𝔓.LiesOver 𝓅] : P1Three.Datum O θ a :=
  haveI := vertexSp_isDomain hϖ hker hε h3 hE a ha0 ha1 C 𝔓
  haveI := vertexSp_etale hϖ hker hε h3 hE a ha0 ha1 C 𝔓
  P1Three.datumOfCover ha0 ha1 (vertexSp hϖ hker hε h3 hE a ha0 ha1 C 𝔓)
    (vertexSp_y_ne_zero hϖ hker hε h3 hE a ha0 ha1 C 𝔓)
    (vertexActHom hϖ hker hε h3 hE a ha0 ha1 C 𝔓)
    (vertexActHom_one hϖ hker hε h3 hE a ha0 ha1 C 𝔓)
    (vertexActHom_mul hϖ hker hε h3 hE a ha0 ha1 C 𝔓)
    (vertexAct_faithful hϖ hker hε h3 hE a ha0 ha1 C 𝔓)
    (vertexSp_finrank hϖ hker hε h3 hE a ha0 ha1 C 𝔓)
    (C.card_stabilizer_ne_zero 𝔓 he)

/-- `vertexDatum` over `V₁` is the vertex chart. -/
lemma vertexDatum_Sp (𝔓 : Ideal C.B₁) [𝔓.IsPrime] [𝔓.LiesOver 𝓅] :
    (vertexDatum hϖ hker hε h3 hE a ha0 ha1 C he 𝔓).Sp = vertexSp hϖ hker hε h3 hE a ha0 ha1 C 𝔓 :=
  rfl

/-- **The action of `Γ_v = Stab(𝔓)` on the vertex datum.** -/
def vertexDatumAct (𝔓 : Ideal C.B₁) [𝔓.IsPrime] [𝔓.LiesOver 𝓅]
    (σ : MulAction.stabilizer (C.L ≃ₐ[K] C.L) 𝔓) :
    (vertexDatum hϖ hker hε h3 hE a ha0 ha1 C he 𝔓).Hom
      (vertexDatum hϖ hker hε h3 hE a ha0 ha1 C he 𝔓) :=
  haveI := vertexSp_isDomain hϖ hker hε h3 hE a ha0 ha1 C 𝔓
  haveI := vertexSp_etale hϖ hker hε h3 hE a ha0 ha1 C 𝔓
  P1Three.actOfCover ha0 ha1 (vertexSp hϖ hker hε h3 hE a ha0 ha1 C 𝔓)
    (vertexSp_y_ne_zero hϖ hker hε h3 hE a ha0 ha1 C 𝔓)
    (vertexActHom hϖ hker hε h3 hE a ha0 ha1 C 𝔓)
    (vertexActHom_one hϖ hker hε h3 hE a ha0 ha1 C 𝔓)
    (vertexActHom_mul hϖ hker hε h3 hE a ha0 ha1 C 𝔓)
    (vertexAct_faithful hϖ hker hε h3 hE a ha0 ha1 C 𝔓)
    (vertexSp_finrank hϖ hker hε h3 hE a ha0 ha1 C 𝔓)
    (C.card_stabilizer_ne_zero 𝔓 he) σ

/-- On `V₁`, `vertexDatumAct σ` is the action of `σ` on the vertex chart. -/
lemma vertexDatumAct_φ1 (𝔓 : Ideal C.B₁) [𝔓.IsPrime] [𝔓.LiesOver 𝓅]
    (σ : MulAction.stabilizer (C.L ≃ₐ[K] C.L) 𝔓) :
    (vertexDatumAct hϖ hker hε h3 hE a ha0 ha1 C he 𝔓 σ).φ1 =
      vertexAct hϖ hker hε h3 hE a ha0 ha1 C 𝔓 σ :=
  rfl

/-- **`vertexDatumAct` preserves the identity.** -/
theorem vertexDatumAct_one (𝔓 : Ideal C.B₁) [𝔓.IsPrime] [𝔓.LiesOver 𝓅] :
    vertexDatumAct hϖ hker hε h3 hE a ha0 ha1 C he 𝔓 1 = P1Three.Datum.Hom.id _ :=
  haveI := vertexSp_isDomain hϖ hker hε h3 hE a ha0 ha1 C 𝔓
  haveI := vertexSp_etale hϖ hker hε h3 hE a ha0 ha1 C 𝔓
  P1Three.actOfCover_one ha0 ha1 _ _ _ _ _ _ _ _

/-- **`vertexDatumAct` preserves products.** -/
theorem vertexDatumAct_mul (𝔓 : Ideal C.B₁) [𝔓.IsPrime] [𝔓.LiesOver 𝓅]
    (σ τ : MulAction.stabilizer (C.L ≃ₐ[K] C.L) 𝔓) :
    vertexDatumAct hϖ hker hε h3 hE a ha0 ha1 C he 𝔓 (σ * τ) =
      (vertexDatumAct hϖ hker hε h3 hE a ha0 ha1 C he 𝔓 σ).comp
        (vertexDatumAct hϖ hker hε h3 hE a ha0 ha1 C he 𝔓 τ) :=
  haveI := vertexSp_isDomain hϖ hker hε h3 hE a ha0 ha1 C 𝔓
  haveI := vertexSp_etale hϖ hker hε h3 hE a ha0 ha1 C 𝔓
  P1Three.actOfCover_mul ha0 ha1 _ _ _ _ _ _ _ _ σ τ

/-- **`hfaith`**: `Γ_v` acts faithfully on the vertex datum. -/
theorem vertexDatumAct_faithful (𝔓 : Ideal C.B₁) [𝔓.IsPrime] [𝔓.LiesOver 𝓅]
    (σ : MulAction.stabilizer (C.L ≃ₐ[K] C.L) 𝔓)
    (h : ∀ c, (vertexDatumAct hϖ hker hε h3 hE a ha0 ha1 C he 𝔓 σ).φ1 c = c) : σ = 1 :=
  vertexAct_faithful hϖ hker hε h3 hE a ha0 ha1 C 𝔓 σ h

/-- **`hconn`**: the vertex datum is connected over `V₁`. -/
theorem vertexDatum_conn (𝔓 : Ideal C.B₁) [𝔓.IsPrime] [𝔓.LiesOver 𝓅]
    (x : (vertexDatum hϖ hker hε h3 hE a ha0 ha1 C he 𝔓).Sp.C1)
    (hx : IsIdempotentElem x) : x = 0 ∨ x = 1 :=
  vertexSp_connected hϖ hker hε h3 hE a ha0 ha1 C 𝔓 x hx

/-- **`hdeg`**: the degree of the vertex datum is `|Γ_v|`. -/
theorem vertexDatum_finrank (𝔓 : Ideal C.B₁) [𝔓.IsPrime] [𝔓.LiesOver 𝓅] :
    Module.finrank (Ts θ (P1Three.R1 O a)) (vertexDatum hϖ hker hε h3 hE a ha0 ha1 C he 𝔓).Sp.C1 =
      Nat.card (MulAction.stabilizer (C.L ≃ₐ[K] C.L) 𝔓) :=
  vertexSp_finrank hϖ hker hε h3 hE a ha0 ha1 C 𝔓

omit hϖ hε h3 hE [IsAlgClosed k] hθ [IsDomain O] [IsDiscreteValuationRing O] [NeZero m]
  [IsFractionRing (T1 (ε * ϖ ^ m) b₄ t κ) K] in
/-- **`hG`**: `|Γ_v|` is invertible in `k`. -/
theorem vertexDatum_card_ne_zero (𝔓 : Ideal C.B₁) :
    (Nat.card (MulAction.stabilizer (C.L ≃ₐ[K] C.L) 𝔓) : k) ≠ 0 :=
  C.card_stabilizer_ne_zero 𝔓 he

end

end TateS6

end SemistableReduction
