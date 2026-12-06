/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import TemperedFundamentalGroups.SemistableReduction.NormalizationChart
import TemperedFundamentalGroups.SemistableReduction.AwayAlgFinite

/-!
# A Galois cover over a principal open and the normalisation chart (MR13 S7/S8, generic part)

Generic algebra (over abstract rings) for building a `P1Three.Datum` with a group action from a
Galois cover over `V₁` (`P1ThreeDatumOfCover`):

* **`CoverAction.map_algebraMap_W`**: a ring endomorphism of `C' = C[1/s]` induced by an
  `S`-algebra endomorphism of `C` is `W`-linear, `W = S[1/s]`;
* **`CoverAction.mulSemiringAction`**, `smulCommClass`, `faithfulSMul`: a group action by ring
  endomorphisms `σ g` of `C'`;
* **`CoverAction.omegaEquiv`**: for the normalisation `C0` of `A` in `C'` (or any `C0` with
  `C0[1/x] = C'`), the `W`-algebra isomorphism `C0[1/x] ≃ C'` (`W = A[1/x]`), with
  `C0[1/x]` over `W` through `AwayAlg.alg`;
* **`CoverAction.etale_awayMap`**: `C0[1/x]` is étale over `A[1/x]` if `C'` is étale over `W`;
* **`CoverAction.tame`**: the tameness hypothesis of `P1Three.CuspSpecial.ofTame` for the
  normalisation `C0` (DVRs at the primes containing `x`, ramification indices dividing `|G|`);
* **`CoverAction.σA`**, **`CoverAction.restrictσ`**: `σ g` as an `A`-algebra map and its
  restriction to `C0`; **`CoverAction.omegaEquiv_compat`**: compatibility with `omegaEquiv`.
-/

universe u

open Module

namespace SemistableReduction

namespace P1Three

namespace CoverAction

noncomputable section

/-! ### Linearity of the induced maps on `C[1/s]` -/

section Linear

variable {S W C C' : Type*} [CommRing S] [CommRing W] [CommRing C] [CommRing C'] [Algebra S W]
  [Algebra S C] [Algebra C C'] [Algebra W C'] [Algebra S C'] [IsScalarTower S C C']
  [IsScalarTower S W C'] (s : S) [IsLocalization.Away s W]

include s in
/-- **A ring endomorphism of `C'` induced by an `S`-algebra endomorphism of `C` is `W`-linear**
(`W = S[1/s]`). -/
theorem map_algebraMap_W (f : C' →+* C') (φ : C →ₐ[S] C)
    (hf : ∀ c, f (algebraMap C C' c) = algebraMap C C' (φ c)) (w : W) :
    f (algebraMap W C' w) = algebraMap W C' w := by
  have h : f.comp (algebraMap W C') = algebraMap W C' :=
    IsLocalization.ringHom_ext (Submonoid.powers s) (RingHom.ext fun t ↦ by
      simp only [RingHom.comp_apply]
      rw [← IsScalarTower.algebraMap_apply S W C', IsScalarTower.algebraMap_apply S C C', hf,
        AlgHom.commutes])
  exact RingHom.congr_fun h w

end Linear

/-! ### Group actions by ring endomorphisms -/

section Action

variable {G : Type*} [Group G] {C' : Type*} [CommRing C'] (σ : G → C' →+* C')
  (hone : ∀ z, σ 1 z = z) (hmul : ∀ g h z, σ (g * h) z = σ g (σ h z))

/-- **The action of `G` on `C'` by the ring endomorphisms `σ g`.** -/
@[reducible] def mulSemiringAction : MulSemiringAction G C' where
  smul g z := σ g z
  one_smul := hone
  mul_smul g h z := hmul g h z
  smul_zero g := map_zero (σ g)
  smul_add g := map_add (σ g)
  smul_one g := map_one (σ g)
  smul_mul g := map_mul (σ g)

/-- The action is `R`-linear if every `σ g` fixes the image of `R`. -/
theorem smulCommClass (R : Type*) [CommRing R] [Algebra R C']
    (hfix : ∀ g r, σ g (algebraMap R C' r) = algebraMap R C' r) :
    letI := mulSemiringAction σ hone hmul
    SMulCommClass G R C' :=
  letI := mulSemiringAction σ hone hmul
  ⟨fun g r z ↦ by
    change σ g (r • z) = r • σ g z
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hfix]⟩

/-- The action is faithful if only `1` acts trivially. -/
theorem faithfulSMul (hfaith : ∀ g, (∀ z, σ g z = z) → g = 1) :
    letI := mulSemiringAction σ hone hmul
    FaithfulSMul G C' :=
  letI := mulSemiringAction σ hone hmul
  ⟨fun {g₁ g₂} h ↦ by
    have h1 : g₂⁻¹ * g₁ = 1 := hfaith _ fun z ↦ by
      rw [hmul]
      change σ g₂⁻¹ (g₁ • z) = z
      rw [h z]
      change σ g₂⁻¹ (σ g₂ z) = z
      rw [← hmul, inv_mul_cancel, hone]
    exact (inv_mul_eq_one.mp h1).symm⟩

end Action

/-! ### The normalisation chart -/

section Omega

variable (A : Type u) [CommRing A] (x : A) (W : Type u) [CommRing W] [Algebra A W]
  [IsLocalization.Away x W] (C0 C' : Type u) [CommRing C0] [CommRing C'] [Algebra A C0]
  [Algebra C0 C'] [Algebra A C'] [IsScalarTower A C0 C'] [Algebra W C'] [IsScalarTower A W C']
  [IsLocalization.Away (algebraMap A C0 x) C']

/-- **The overlap identification** `C0[1/x] ≃ₐ[W] C'` (`W = A[1/x]`), `C0[1/x]` over `W` through
`AwayAlg.alg`. -/
def omegaEquiv :
    letI := AwayAlg.alg (C := C0) (W := W) x
    Localization.Away (algebraMap A C0 x) ≃ₐ[W] C' :=
  letI := AwayAlg.alg (C := C0) (W := W) x
  haveI := AwayAlg.tower (C := C0) (W := W) x
  AlgEquiv.ofRingEquiv
    (f := (IsLocalization.algEquiv (Submonoid.powers (algebraMap A C0 x))
      (Localization.Away (algebraMap A C0 x)) C').toRingEquiv) fun w ↦ by
    have h : ((IsLocalization.algEquiv (Submonoid.powers (algebraMap A C0 x))
        (Localization.Away (algebraMap A C0 x)) C').toRingEquiv.toRingHom.comp
        (algebraMap W (Localization.Away (algebraMap A C0 x)))) = algebraMap W C' :=
      IsLocalization.ringHom_ext (Submonoid.powers x) (RingHom.ext fun t ↦ by
        simp only [RingHom.comp_apply]
        have h1 : algebraMap W (Localization.Away (algebraMap A C0 x)) (algebraMap A W t) =
            algebraMap C0 (Localization.Away (algebraMap A C0 x)) (algebraMap A C0 t) :=
          (IsScalarTower.algebraMap_apply A W _ t).symm.trans
            (IsScalarTower.algebraMap_apply A C0 _ t)
        rw [h1]
        exact (AlgEquiv.commutes _ _).trans ((IsScalarTower.algebraMap_apply A C0 C' t).symm.trans
          (IsScalarTower.algebraMap_apply A W C' t)))
    exact RingHom.congr_fun h w

/-- `omegaEquiv` is compatible with `C0 → C0[1/x]` and `C0 → C'`. -/
theorem omegaEquiv_algebraMap (c : C0) :
    omegaEquiv A x W C0 C' (algebraMap C0 (Localization.Away (algebraMap A C0 x)) c) =
      algebraMap C0 C' c :=
  AlgEquiv.commutes _ c

/-- **`C0[1/x]` is étale over `A[1/x]`** if `C' = C0[1/x]` is étale over `W = A[1/x]`. -/
theorem etale_awayMap [Algebra.Etale W C'] :
    (Localization.awayMap (algebraMap A C0) x).Etale := by
  letI := AwayAlg.alg (C := C0) (W := W) x
  haveI := AwayAlg.tower (C := C0) (W := W) x
  haveI : Algebra.Etale W (Localization.Away (algebraMap A C0 x)) :=
    Algebra.Etale.of_equiv (omegaEquiv A x W C0 C').symm
  have hW : (algebraMap W (Localization.Away (algebraMap A C0 x))).Etale :=
    RingHom.etale_algebraMap.mpr inferInstance
  let e1 : Localization.Away x ≃ₐ[A] W :=
    IsLocalization.algEquiv (Submonoid.powers x) (Localization.Away x) W
  have hc : Localization.awayMap (algebraMap A C0) x =
      (algebraMap W (Localization.Away (algebraMap A C0 x))).comp e1.toRingEquiv.toRingHom :=
    IsLocalization.ringHom_ext (Submonoid.powers x) (RingHom.ext fun t ↦ by
      simp only [RingHom.comp_apply]
      rw [show e1.toRingEquiv.toRingHom (algebraMap A (Localization.Away x) t) =
          algebraMap A W t from e1.commutes t]
      have h1 : Localization.awayMap (algebraMap A C0) x (algebraMap A (Localization.Away x) t) =
          algebraMap C0 (Localization.Away (algebraMap A C0 x)) (algebraMap A C0 t) :=
        IsLocalization.map_eq _ _
      exact h1.trans ((IsScalarTower.algebraMap_apply A W _ t).symm.trans
        (IsScalarTower.algebraMap_apply A C0 _ t)).symm)
  rw [hc]
  exact RingHom.Etale.respectsIso.2 _ _ hW

/-- **Compatibility of `omegaEquiv` with induced maps**: if `f` on `C0[1/x]` is induced by `φ0`
on `C0` and `σ` on `C'` restricts to `φ0` on `C0`, then `ω ∘ f = σ ∘ ω`. -/
theorem omegaEquiv_compat (φ0 : C0 →+* C0) (σ : C' →+* C')
    (hσ : ∀ c, algebraMap C0 C' (φ0 c) = σ (algebraMap C0 C' c))
    (f : Localization.Away (algebraMap A C0 x) →+* Localization.Away (algebraMap A C0 x))
    (hf : ∀ c, f (algebraMap C0 _ c) = algebraMap C0 _ (φ0 c))
    (z : Localization.Away (algebraMap A C0 x)) :
    omegaEquiv A x W C0 C' (f z) = σ (omegaEquiv A x W C0 C' z) := by
  letI := AwayAlg.alg (C := C0) (W := W) x
  have h : (omegaEquiv A x W C0 C').toRingEquiv.toRingHom.comp f =
      σ.comp (omegaEquiv A x W C0 C').toRingEquiv.toRingHom :=
    IsLocalization.ringHom_ext (Submonoid.powers (algebraMap A C0 x)) (RingHom.ext fun c ↦ by
      simp only [RingHom.comp_apply]
      change omegaEquiv A x W C0 C' (f (algebraMap C0 _ c)) =
        σ (omegaEquiv A x W C0 C' (algebraMap C0 _ c))
      rw [hf, omegaEquiv_algebraMap, omegaEquiv_algebraMap, hσ])
  exact RingHom.congr_fun h z

end Omega

section Normalization

open NormalizationChart

variable (A : Type u) [CommRing A] [IsDedekindDomain A] (x : A)
  (W : Type u) [CommRing W] [Algebra A W] [IsLocalization.Away x W]
  (C' : Type u) [CommRing C'] [IsDomain C'] [Algebra W C'] [Algebra A C'] [IsScalarTower A W C']
  [Algebra.Etale W C'] [Module.Finite W C']

/-- **Tameness of the normalisation**: at every prime `P ∋ x` of `C0`, `C0_P` is a DVR and the
ramification index of `P` over `A` divides `|G|`, for a faithful `A`-linear action of `G` on `C'`
with `|G| = rank_W C'`. -/
theorem tame (G : Type*) [Group G] [Finite G] [MulSemiringAction G C'] [SMulCommClass G A C']
    [FaithfulSMul G C'] (hG : finrank W C' = Nat.card G) :
    ∀ (P : Ideal (C0 A C')) [P.IsPrime], algebraMap A (C0 A C') x ∈ P →
      ∃ _ : IsDomain (Localization.AtPrime P), IsDiscreteValuationRing (Localization.AtPrime P) ∧
        P.ramificationIdx A ∣ Nat.card G := by
  intro P _ hxP
  haveI := NormalizationChart.isDedekindDomain A x W C'
  haveI := NormalizationChart.finite A x W C'
  have hdvr := NormalizationChart.isDiscreteValuationRing A x W C' P hxP
  have hP : P ≠ ⊥ := by
    rintro rfl
    have h0 : algebraMap A (C0 A C') x = 0 := (Ideal.mem_bot).mp hxP
    haveI := faithfulSMul_C0 A x W C'
    exact NormalizationChart.ne_zero A x W C'
      (FaithfulSMul.algebraMap_injective A (C0 A C') (h0.trans (map_zero _).symm))
  haveI : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP
  exact ⟨inferInstance, hdvr,
    NormalizationChart.ramificationIdx_dvd_card A x W C' G hG (P.under A) P⟩

end Normalization

section Restrict

open NormalizationChart

variable {A W C' : Type u} [CommRing A] [CommRing W] [CommRing C'] [Algebra A W] [Algebra W C']
  [Algebra A C'] [IsScalarTower A W C']

/-- `σ : C' → C'` fixing the image of `W` as an `A`-algebra map. -/
def σA (σ : C' →+* C') (hσ : ∀ w : W, σ (algebraMap W C' w) = algebraMap W C' w) :
    C' →ₐ[A] C' where
  toRingHom := σ
  commutes' r := by
    change σ (algebraMap A C' r) = algebraMap A C' r
    rw [IsScalarTower.algebraMap_apply A W C', hσ]

/-- **The restriction of `σ` to the normalisation** `C0`. -/
def restrictσ (σ : C' →+* C') (hσ : ∀ w : W, σ (algebraMap W C' w) = algebraMap W C' w) :
    C0 A C' →ₐ[A] C0 A C' :=
  NormalizationChart.restrict (σA σ hσ)

theorem algebraMap_restrictσ (σ : C' →+* C')
    (hσ : ∀ w : W, σ (algebraMap W C' w) = algebraMap W C' w) (c : C0 A C') :
    algebraMap (C0 A C') C' (restrictσ σ hσ c) = σ (algebraMap (C0 A C') C' c) :=
  rfl

end Restrict

end

end CoverAction

end P1Three

end SemistableReduction
