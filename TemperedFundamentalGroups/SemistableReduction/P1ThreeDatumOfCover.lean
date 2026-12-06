/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import TemperedFundamentalGroups.SemistableReduction.P1ThreeCoverAction
import TemperedFundamentalGroups.SemistableReduction.P1ThreeCuspSpecialMk
import TemperedFundamentalGroups.SemistableReduction.P1ThreeHomDatum
import TemperedFundamentalGroups.SemistableReduction.P1ThreeSpecialChart

/-!
# The datum of a tame cover of `ℙ¹_k ∖ {0, 1, ā}` from a Galois cover over `V₁` (MR13 S7/S8)

Let `Sp : P1Three.Special1 O θ a` be a covering over `V₁` whose algebra `C1` is a domain, étale
over `R1/J`, with `ȳ ≠ 0` on `C1`, and let a finite group `G` act faithfully on `C1` by
`R1/J`-algebra maps `act1 g`, with `[C1 : R1/J] = |G|` invertible in `k`. Then:

* `C' = C1[1/ȳ]` (`CbC`) is a finite étale domain over `R01/J = (R0/J)[1/x̄]` of rank `|G|`
  (`AwayAlg`), with the action `σ g = CbMap (act1 g)` (`σ1`);
* the normalisation `C0 = C0c Sp` of the Dedekind domain `A = R0/J ≅ k[t]` in `C'`
  (`NormalizationChart`) is finite flat over `A`, `C0[1/x̄] = C'`, étale over `D(x̄)`, with DVRs
  and ramification indices dividing `|G|` at the cusps; hence a cusp special datum
  `S0OfCover` (`CuspSpecial.ofTame`) and an overlap identification `omegaOfCover`;
* **`P1Three.datumOfCover`**: the datum `⟨Sp, S0, ω⟩`;
* **`P1Three.actOfCover`**: the action of `G` on the datum by morphisms of data (`φ1 = act1 g`,
  `φ0` the restriction of `σ g` to the normalisation), with **`actOfCover_one`**,
  **`actOfCover_mul`**, **`actOfCover_φ1`**, and the hypotheses of the consumers
  **`actOfCover_faithful`**, **`datumOfCover_conn`**, **`datumOfCover_finrank`**.
-/

universe u v

set_option linter.unusedSectionVars false

namespace SemistableReduction

open Module EtaleTower AdmissibleLift CuspTower

namespace P1Three

/-- **Extensionality for generic morphisms of data.** -/
theorem HomG.ext' {A1 A0 C1 C1' C0 C0' : Type u} [CommRing A1] [CommRing A0] [CommRing C1]
    [CommRing C1'] [CommRing C0] [CommRing C0'] [Algebra A1 C1] [Algebra A1 C1'] [Algebra A0 C0]
    [Algebra A0 C0'] {P : (C1 →ₐ[A1] C1') → (C0 →ₐ[A0] C0') → Prop} {f g : HomG P}
    (h1 : f.φ1 = g.φ1) (h0 : f.φ0 = g.φ0) : f = g := by
  cases f
  cases g
  cases h1
  cases h0
  rfl

/-- The composite algebra structure `A → W → C'`. -/
@[reducible] noncomputable def compAlg (A W C' : Type*) [CommRing A] [CommRing W] [CommRing C']
    [Algebra A W] [Algebra W C'] : Algebra A C' :=
  ((algebraMap W C').comp (algebraMap A W)).toAlgebra

/-- The composite algebra structure is a scalar tower. -/
theorem tower_compAlg (A W C' : Type*) [CommRing A] [CommRing W] [CommRing C'] [Algebra A W]
    [Algebra W C'] : letI := compAlg A W C'; IsScalarTower A W C' :=
  letI := compAlg A W C'
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

noncomputable section

variable {O : Type u} [CommRing O] {k : Type u} [Field k] {θ : O →+* k}
  [hθ : Fact (Function.Surjective θ)] {a : O}

variable (a θ) in
/-- **`R0/J ≅ k[t]` is a Dedekind domain.** -/
theorem isDedekindDomain_Ts_R0 : IsDedekindDomain (Ts θ (R0 O a)) := by
  haveI : IsDomain (Ts θ (R0 O a)) :=
    Function.Injective.isDomain (tsEquiv a (θ := θ)).toRingHom (tsEquiv a (θ := θ)).injective
  haveI : IsPrincipalIdealRing (Ts θ (R0 O a)) :=
    IsPrincipalIdealRing.of_surjective (tsEquiv a (θ := θ)).symm.toRingHom
      (tsEquiv a (θ := θ)).symm.surjective
  infer_instance

/-! ### The cover `C' = C1[1/ȳ]` over `R01/J` -/

section Cover

variable (Sp : Special1 O θ a)

/-- `C' = C1[1/ȳ]`. -/
abbrev CbC : Type u := Cb θ (R1 O a) Sp.C1 (y1 O a)

/-- `C'` over `R01/J` (`algC1x`). -/
@[reducible] def algWC : Algebra (R01s O a θ) (CbC Sp) := algC1x a Sp.C1 (θ := θ)

/-- `C'` over `A = R0/J`, through `R01/J`. -/
@[reducible] def algAC : Algebra (Ts θ (R0 O a)) (CbC Sp) :=
  letI := alg0s O a θ
  letI := algWC Sp
  compAlg (Ts θ (R0 O a)) (R01s O a θ) (CbC Sp)

lemma towerAC : @IsScalarTower (Ts θ (R0 O a)) (R01s O a θ) (CbC Sp) (alg0s O a θ).toSMul
    (algWC Sp).toSMul (algAC Sp).toSMul :=
  @tower_compAlg (Ts θ (R0 O a)) (R01s O a θ) (CbC Sp) _ _ _ (alg0s O a θ) (algWC Sp)

/-- **The normalisation `C0` of `R0/J` in `C'`.** -/
abbrev C0c : Type u :=
  letI := algAC Sp
  NormalizationChart.C0 (Ts θ (R0 O a)) (CbC Sp)

/-- `C0` over `R0/J`. -/
@[reducible] def algC0c : Algebra (Ts θ (R0 O a)) (C0c Sp) :=
  letI := algAC Sp
  inferInstanceAs (Algebra (Ts θ (R0 O a)) (integralClosure (Ts θ (R0 O a)) (CbC Sp)))

variable [IsDomain Sp.C1] [Algebra.Etale (Ts θ (R1 O a)) Sp.C1]
  (hy : algebraMap (Ts θ (R1 O a)) Sp.C1 (Ideal.Quotient.mk (J θ (R := R1 O a)) (y1 O a)) ≠ 0)

omit [Algebra.Etale (Ts θ (R1 O a)) Sp.C1] in
include hy in
lemma injective_CbC : Function.Injective (algebraMap Sp.C1 (CbC Sp)) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hy)

omit [Algebra.Etale (Ts θ (R1 O a)) Sp.C1] in
include hy in
lemma isDomain_CbC : IsDomain (CbC Sp) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _
    (powers_le_nonZeroDivisors_of_noZeroDivisors hy)

omit [IsDomain Sp.C1] in
lemma etale_CbC : letI := algWC Sp; Algebra.Etale (R01s O a θ) (CbC Sp) :=
  letI := alg1s O a θ
  haveI := isLocalization_alg1s O a θ
  AwayAlg.etale_alg (C := Sp.C1) (W := R01s O a θ) (Ideal.Quotient.mk (J θ (R := R1 O a)) (y1 O a))

omit [IsDomain Sp.C1] [Algebra.Etale (Ts θ (R1 O a)) Sp.C1] in
lemma finite_CbC : letI := algWC Sp; Module.Finite (R01s O a θ) (CbC Sp) :=
  letI := alg1s O a θ
  haveI := isLocalization_alg1s O a θ
  haveI := Sp.finite
  AwayAlg.finite_alg (C := Sp.C1) (W := R01s O a θ) (Ideal.Quotient.mk (J θ (R := R1 O a)) (y1 O a))

omit [IsDomain Sp.C1] [Algebra.Etale (Ts θ (R1 O a)) Sp.C1] in
include hy in
lemma finrank_CbC : letI := algWC Sp
    finrank (R01s O a θ) (CbC Sp) = finrank (Ts θ (R1 O a)) Sp.C1 :=
  letI := alg1s O a θ
  haveI := isLocalization_alg1s O a θ
  haveI := isDomain_Ts_R1 a (θ := θ)
  AwayAlg.finrank_alg (C := Sp.C1) (W := R01s O a θ)
    (Ideal.Quotient.mk (J θ (R := R1 O a)) (y1 O a))
    fun h ↦ hy (by rw [h, map_zero])

/-! ### The normalisation `C0` -/

include hy in
lemma isLocalization_C0c :
    letI := alg0s O a θ; letI := algWC Sp; letI := algAC Sp
    IsLocalization.Away (algebraMap (Ts θ (R0 O a)) (C0c Sp)
      (Ideal.Quotient.mk (J θ (R := R0 O a)) (x0 O a)))
      (CbC Sp) :=
  letI := alg0s O a θ
  haveI := isLocalization_alg0s O a θ
  letI := algWC Sp
  letI := algAC Sp
  haveI := towerAC Sp
  haveI := isDomain_CbC Sp hy
  haveI := etale_CbC Sp
  haveI := finite_CbC Sp
  haveI := isDedekindDomain_Ts_R0 θ a
  NormalizationChart.isLocalization (Ts θ (R0 O a)) (Ideal.Quotient.mk (J θ (R := R0 O a)) (x0 O a))
    (R01s O a θ) (CbC Sp)

include hy in
lemma finite_C0c : letI := algC0c Sp; Module.Finite (Ts θ (R0 O a)) (C0c Sp) :=
  letI := alg0s O a θ
  haveI := isLocalization_alg0s O a θ
  letI := algWC Sp
  letI := algAC Sp
  haveI := towerAC Sp
  haveI := isDomain_CbC Sp hy
  haveI := etale_CbC Sp
  haveI := finite_CbC Sp
  haveI := isDedekindDomain_Ts_R0 θ a
  NormalizationChart.finite (Ts θ (R0 O a))
    (Ideal.Quotient.mk (J θ (R := R0 O a)) (x0 O a)) (R01s O a θ) (CbC Sp)

include hy in
lemma flat_C0c : letI := algC0c Sp; Module.Flat (Ts θ (R0 O a)) (C0c Sp) :=
  letI := alg0s O a θ
  haveI := isLocalization_alg0s O a θ
  letI := algWC Sp
  letI := algAC Sp
  haveI := towerAC Sp
  haveI := isDomain_CbC Sp hy
  haveI := etale_CbC Sp
  haveI := finite_CbC Sp
  haveI := isDedekindDomain_Ts_R0 θ a
  NormalizationChart.flat (Ts θ (R0 O a))
    (Ideal.Quotient.mk (J θ (R := R0 O a)) (x0 O a)) (R01s O a θ) (CbC Sp)

include hy in
/-- **`C0[1/x̄]` is étale over `(R0/J)[1/x̄]`.** -/
lemma etale_C0c : letI := algC0c Sp
    (Localization.awayMap (algebraMap (Ts θ (R0 O a)) (C0c Sp))
      (Ideal.Quotient.mk (J θ (R := R0 O a)) (x0 O a))).Etale :=
  letI := alg0s O a θ
  haveI := isLocalization_alg0s O a θ
  letI := algWC Sp
  letI := algAC Sp
  haveI := towerAC Sp
  haveI := etale_CbC Sp
  haveI := isLocalization_C0c Sp hy
  CoverAction.etale_awayMap (Ts θ (R0 O a))
    (Ideal.Quotient.mk (J θ (R := R0 O a)) (x0 O a)) (R01s O a θ)
    (C0c Sp) (CbC Sp)

/-- **The overlap identification** `C0[1/x̄] ≃ C1[1/ȳ]` over `R01/J`. -/
def omegaOfCover : letI := algC0c Sp; OmegaC Sp (C0c Sp) :=
  letI := alg0s O a θ
  haveI := isLocalization_alg0s O a θ
  letI := algWC Sp
  letI := algAC Sp
  haveI := towerAC Sp
  haveI := isLocalization_C0c Sp hy
  CoverAction.omegaEquiv (Ts θ (R0 O a))
    (Ideal.Quotient.mk (J θ (R := R0 O a)) (x0 O a)) (R01s O a θ)
    (C0c Sp) (CbC Sp)

end Cover

/-! ### The action of `G` -/

section Action

variable (Sp : Special1 O θ a) {G : Type v} [Group G]
  (act1 : G → (Sp.C1 →ₐ[Ts θ (R1 O a)] Sp.C1))

/-- **The action of `g` on `C' = C1[1/ȳ]`.** -/
abbrev σ1 (g : G) : CbC Sp →+* CbC Sp := CbMap (R1 O a) (y1 O a) (act1 g)

variable {Sp act1}

lemma σ1_algebraMap (g : G) (c : Sp.C1) :
    σ1 Sp act1 g (algebraMap Sp.C1 (CbC Sp) c) = algebraMap Sp.C1 (CbC Sp) (act1 g c) :=
  CbMap_algebraMap (R1 O a) (y1 O a) (act1 g) c

lemma σ1_one (hone : act1 1 = AlgHom.id _ _) (z : CbC Sp) : σ1 Sp act1 1 z = z :=
  (congrArg (fun φ : Sp.C1 →ₐ[Ts θ (R1 O a)] Sp.C1 ↦ CbMap (R1 O a) (y1 O a) φ z) hone).trans
    (RingHom.congr_fun (CbMap_id (R1 O a) (y1 O a)) z)

lemma σ1_mul (hmul : ∀ g h, act1 (g * h) = (act1 g).comp (act1 h)) (g h : G) (z : CbC Sp) :
    σ1 Sp act1 (g * h) z = σ1 Sp act1 g (σ1 Sp act1 h z) :=
  (congrArg (fun φ : Sp.C1 →ₐ[Ts θ (R1 O a)] Sp.C1 ↦ CbMap (R1 O a) (y1 O a) φ z) (hmul g h)).trans
    (RingHom.congr_fun (CbMap_comp (R1 O a) (y1 O a) (act1 h) (act1 g)) z)

lemma σ1_algebraMapW (g : G) (w : R01s O a θ) :
    letI := algWC Sp
    σ1 Sp act1 g (algebraMap (R01s O a θ) (CbC Sp) w) = algebraMap (R01s O a θ) (CbC Sp) w :=
  letI := alg1s O a θ
  haveI := isLocalization_alg1s O a θ
  letI := algWC Sp
  haveI := towerC1x a Sp.C1 (θ := θ)
  CoverAction.map_algebraMap_W (C := Sp.C1) (Ideal.Quotient.mk (J θ (R := R1 O a)) (y1 O a))
    (σ1 Sp act1 g) (act1 g)
    (σ1_algebraMap g) w

lemma σ1_faithful [IsDomain Sp.C1]
    (hy : algebraMap (Ts θ (R1 O a)) Sp.C1 (Ideal.Quotient.mk (J θ (R := R1 O a)) (y1 O a)) ≠ 0)
    (hfaith : ∀ g, (∀ c, act1 g c = c) → g = 1) (g : G) (hg : ∀ z, σ1 Sp act1 g z = z) :
    g = 1 :=
  hfaith g fun c ↦ injective_CbC Sp hy ((σ1_algebraMap g c).symm.trans (hg _))

/-- `σ g` as an `R0/J`-algebra map of `C'`. -/
abbrev σA (g : G) : letI := algAC Sp; CbC Sp →ₐ[Ts θ (R0 O a)] CbC Sp :=
  letI := alg0s O a θ
  letI := algWC Sp
  letI := algAC Sp
  haveI := towerAC Sp
  CoverAction.σA (σ1 Sp act1 g) (σ1_algebraMapW g)

/-- **The action of `g` on the normalisation** `C0`. -/
def φ0OfCover (g : G) : letI := algC0c Sp; C0c Sp →ₐ[Ts θ (R0 O a)] C0c Sp :=
  letI := alg0s O a θ
  letI := algWC Sp
  letI := algAC Sp
  haveI := towerAC Sp
  CoverAction.restrictσ (σ1 Sp act1 g) (σ1_algebraMapW g)

lemma algebraMap_φ0OfCover (g : G) (c : C0c Sp) :
    letI := algAC Sp
    algebraMap (C0c Sp) (CbC Sp) (φ0OfCover (act1 := act1) g c) =
      σ1 Sp act1 g (algebraMap (C0c Sp) (CbC Sp) c) :=
  rfl

/-- **Tameness of `C0` over the cusps.** -/
theorem tame_C0c [Finite G] [IsDomain Sp.C1] [Algebra.Etale (Ts θ (R1 O a)) Sp.C1]
    (hy : algebraMap (Ts θ (R1 O a)) Sp.C1 (Ideal.Quotient.mk (J θ (R := R1 O a)) (y1 O a)) ≠ 0)
    (hone : act1 1 = AlgHom.id _ _) (hmul : ∀ g h, act1 (g * h) = (act1 g).comp (act1 h))
    (hfaith : ∀ g, (∀ c, act1 g c = c) → g = 1)
    (hdeg : finrank (Ts θ (R1 O a)) Sp.C1 = Nat.card G) :
    letI := algC0c Sp
    ∀ (P : Ideal (C0c Sp)) [P.IsPrime],
      algebraMap (Ts θ (R0 O a)) (C0c Sp) (Ideal.Quotient.mk (J θ (R := R0 O a)) (x0 O a)) ∈ P →
      ∃ _ : IsDomain (Localization.AtPrime P), IsDiscreteValuationRing (Localization.AtPrime P) ∧
        P.ramificationIdx (Ts θ (R0 O a)) ∣ Nat.card G :=
  letI := alg0s O a θ
  haveI := isLocalization_alg0s O a θ
  letI := algWC Sp
  letI := algAC Sp
  haveI := towerAC Sp
  haveI := isDomain_CbC Sp hy
  haveI := etale_CbC Sp
  haveI := finite_CbC Sp
  haveI := isDedekindDomain_Ts_R0 θ a
  letI := CoverAction.mulSemiringAction (σ1 Sp act1) (σ1_one hone) (σ1_mul hmul)
  haveI := CoverAction.smulCommClass (σ1 Sp act1) (σ1_one hone) (σ1_mul hmul) (Ts θ (R0 O a))
    fun g r ↦ (σA (act1 := act1) g).commutes r
  haveI := CoverAction.faithfulSMul (σ1 Sp act1) (σ1_one hone) (σ1_mul hmul)
    (σ1_faithful hy hfaith)
  CoverAction.tame (Ts θ (R0 O a))
    (Ideal.Quotient.mk (J θ (R := R0 O a)) (x0 O a)) (R01s O a θ) (CbC Sp) G
    ((finrank_CbC Sp hy).trans hdeg)

end Action

/-! ### The datum and the action -/

section Datum

variable [IsAlgClosed k] (ha0 : θ a ≠ 0) (ha1 : θ a ≠ 1) (Sp : Special1 O θ a)
  [IsDomain Sp.C1] [Algebra.Etale (Ts θ (R1 O a)) Sp.C1]
  (hy : algebraMap (Ts θ (R1 O a)) Sp.C1 (Ideal.Quotient.mk (J θ (R := R1 O a)) (y1 O a)) ≠ 0)
  {G : Type v} [Group G] [Finite G] (act1 : G → (Sp.C1 →ₐ[Ts θ (R1 O a)] Sp.C1))
  (hone : act1 1 = AlgHom.id _ _) (hmul : ∀ g h, act1 (g * h) = (act1 g).comp (act1 h))
  (hfaith : ∀ g, (∀ c, act1 g c = c) → g = 1)
  (hdeg : finrank (Ts θ (R1 O a)) Sp.C1 = Nat.card G) (hG : (Nat.card G : k) ≠ 0)

/-- The `k`-algebra map out of the node (there are no nodes; any choice works). -/
def φ₀Zero : Node k (0 : k) →ₐ[k]
    Admissible.Hat (fbar θ (sC (R0 O a) 1 (x0 O a))) :=
  Node.lift 0 0 (by rw [mul_zero, map_zero])

/-- **The cusp special datum over `V₀`** of the normalisation `C0`. -/
def S0OfCover : CuspTower.CuspSpecial (R0 O a) 1 (x0 O a) (θ := θ) :=
  letI := algC0c Sp
  haveI := finite_C0c Sp hy
  haveI := flat_C0c Sp hy
  CuspSpecial.ofTame (C0c Sp) ha0 ha1 (etale_C0c Sp hy) hG
    (tame_C0c hy hone hmul hfaith hdeg) φ₀Zero

/-- **The datum of the tame cover defined by a Galois cover over `V₁`.** -/
def datumOfCover : Datum O θ a :=
  ⟨Sp, S0OfCover ha0 ha1 Sp hy act1 hone hmul hfaith hdeg hG, omegaOfCover Sp hy⟩

lemma datumOfCover_Sp : (datumOfCover ha0 ha1 Sp hy act1 hone hmul hfaith hdeg hG).Sp = Sp :=
  rfl

lemma datumOfCover_C0 :
    (datumOfCover ha0 ha1 Sp hy act1 hone hmul hfaith hdeg hG).S0.C0 = C0c Sp :=
  rfl

/-- **The action of `g ∈ G` on the datum.** -/
def actOfCover (g : G) :
    (datumOfCover ha0 ha1 Sp hy act1 hone hmul hfaith hdeg hG).Hom
      (datumOfCover ha0 ha1 Sp hy act1 hone hmul hfaith hdeg hG) :=
  ⟨act1 g, φ0OfCover (act1 := act1) g, fun z ↦
    letI := alg0s O a θ
    haveI := isLocalization_alg0s O a θ
    letI := algWC Sp
    letI := algAC Sp
    haveI := towerAC Sp
    haveI := isLocalization_C0c Sp hy
    CoverAction.omegaEquiv_compat (Ts θ (R0 O a))
      (Ideal.Quotient.mk (J θ (R := R0 O a)) (x0 O a)) (R01s O a θ)
      (C0c Sp) (CbC Sp) (AlgHom.toRingHom (φ0OfCover (act1 := act1) g)) (σ1 Sp act1 g)
      (algebraMap_φ0OfCover (act1 := act1) g) _
      (CbMap_algebraMap (R0 O a) (x0 O a) (φ0OfCover (act1 := act1) g)) z⟩

lemma actOfCover_φ1 (g : G) :
    (actOfCover ha0 ha1 Sp hy act1 hone hmul hfaith hdeg hG g).φ1 = act1 g :=
  rfl

/-- **`actOfCover` preserves the identity.** -/
theorem actOfCover_one :
    actOfCover ha0 ha1 Sp hy act1 hone hmul hfaith hdeg hG 1 = Datum.Hom.id _ :=
  HomG.ext' hone (AlgHom.ext fun c ↦ Subtype.ext (σ1_one hone (Subtype.val c)))

/-- **`actOfCover` preserves products.** -/
theorem actOfCover_mul (g h : G) :
    actOfCover ha0 ha1 Sp hy act1 hone hmul hfaith hdeg hG (g * h) =
      (actOfCover ha0 ha1 Sp hy act1 hone hmul hfaith hdeg hG g).comp
        (actOfCover ha0 ha1 Sp hy act1 hone hmul hfaith hdeg hG h) :=
  HomG.ext' (hmul g h) (AlgHom.ext fun c ↦ Subtype.ext (σ1_mul hmul g h (Subtype.val c)))

/-- **Faithfulness** in the form of the consumers. -/
theorem actOfCover_faithful :
    ∀ g, (∀ c, (actOfCover ha0 ha1 Sp hy act1 hone hmul hfaith hdeg hG g).φ1 c = c) → g = 1 :=
  hfaith

/-- **Connectedness** in the form of the consumers. -/
theorem datumOfCover_conn :
    ∀ e : (datumOfCover ha0 ha1 Sp hy act1 hone hmul hfaith hdeg hG).Sp.C1,
      IsIdempotentElem e → e = 0 ∨ e = 1 :=
  fun (_ : Sp.C1) he ↦ (IsIdempotentElem.iff_eq_zero_or_one (G₀ := Sp.C1)).mp he

/-- **The degree** in the form of the consumers. -/
theorem datumOfCover_finrank :
    finrank (Ts θ (R1 O a)) (datumOfCover ha0 ha1 Sp hy act1 hone hmul hfaith hdeg hG).Sp.C1 =
      Nat.card G :=
  hdeg

end Datum

end

end P1Three

end SemistableReduction
