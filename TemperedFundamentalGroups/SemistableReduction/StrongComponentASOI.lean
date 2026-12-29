/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import TemperedFundamentalGroups.SemistableReduction.StrongComponentAS

/-!
# `Statement.StrongComponentASOI`: `StrongComponentAS` with open-immersion model maps

The copy of `Statement.StrongComponentAS` which additionally asks the model map
`j : Spec (K' ⊗_K B) ⟶ c` and the component maps `j₁ : Spec ((K' ⊗_K B) ⧸ (1 - ε)) ⟶ c₁` to be
**open immersions** (the generic fibre is an open subscheme of the model; the clause
`IsOpenImmersion j₁` of the untargeted `Statement.StrongComponent`, dropped as unused in
`StrongComponentA`, is restored). It is proved from `Statement.ZariskiConnected`
(`Statement.strongComponentASOI_of`, W10MainComponent).

* `Statement.strongComponentAS_of_strongComponentASOI`: dropping the two clauses;
* `isOpenImmersion_of_comp_quotient`: the component clause `j₁ ≫ ι₁ = Spec (mk) ≫ j` with `ι₁` an
  open immersion makes `j₁` an open immersion as soon as `j` is one (the quotient by `1 - ε`, `ε`
  idempotent, is a localization).
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace TemperedFundamentalGroups.SemistableReduction

/-- If `j : Spec T ⟶ Y` and `ι₁ : X ⟶ Y` are open immersions and `j₁ ≫ ι₁` is the restriction of
`j` to the clopen `Spec (T ⧸ (1 - ε))` (`ε` idempotent), then `j₁` is an open immersion. -/
theorem isOpenImmersion_of_comp_quotient {T : Type u} [CommRing T] {ε : T}
    (hε : IsIdempotentElem ε) {X Y : Scheme.{u}} {j : Spec (CommRingCat.of T) ⟶ Y}
    [IsOpenImmersion j] {ι₁ : X ⟶ Y} [IsOpenImmersion ι₁]
    {j₁ : Spec (CommRingCat.of (T ⧸ Ideal.span {1 - ε})) ⟶ X}
    (h : j₁ ≫ ι₁ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {1 - ε}))) ≫ j) :
    IsOpenImmersion j₁ := by
  have : IsLocalization.Away (1 - (1 - ε)) (T ⧸ Ideal.span {1 - ε}) :=
    IsLocalization.away_of_isIdempotentElem hε.one_sub (by simp) Ideal.Quotient.mk_surjective
  haveI := IsOpenImmersion.of_isLocalization (S := T ⧸ Ideal.span {1 - ε}) (1 - (1 - ε))
  haveI : IsOpenImmersion (j₁ ≫ ι₁) := by
    rw [h]
    exact IsOpenImmersion.comp _ _
  exact IsOpenImmersion.of_comp j₁ ι₁

/-- **W10 for Theorem B with split nodes and open-immersion model maps**: `StrongComponentAS`
with `IsOpenImmersion j` and `IsOpenImmersion j₁`. -/
def Statement.StrongComponentASOI : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (O : ValuationSubring K) [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [PerfectField (IsLocalRing.ResidueField O)]
    (p : ℕ) (_ : p.Prime) (_ : (p : O) ∈ IsLocalRing.maximalIdeal O)
    (R : Type u) [CommRing R] [IsDomain R] [Algebra K R] [Algebra.Smooth K R]
    (_ : ringKrullDim R = 1) (x : R) (_ : (Polynomial.aeval (R := K) x).toRingHom.Finite)
    (B : Type u) [CommRing B] [Algebra R B] [Algebra K B] [IsScalarTower K R B]
    [Algebra.Etale R B] [Module.Finite R B]
    (G : Type u) [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G K B]
    [MulSemiringAction G R] [SMulCommClass G K R]
    (_ : ∀ (g : G) (r : R), g • algebraMap R B r = algebraMap R B (g • r))
    (_ : ∀ g : G, g • x = x)
    (ι : Type u) [Finite ι] (c₀ : ι → TemperedFundamentalGroups.ModelCode O)
    (j₀ : ∀ i, Spec (CommRingCat.of B) ⟶ (c₀ i).scheme)
    (_ : ∀ i, j₀ i ≫ (c₀ i).toSpec = Spec.map (CommRingCat.ofHom
      ((algebraMap K B).comp O.subtype))),
    ∃ (K' : Type u) (_ : Field K') (_ : Algebra K K') (_ : FiniteDimensional K K')
      (_ : IsGalois K K')
      (O' : ValuationSubring K') (_ : O'.comap (algebraMap K K') = O)
      (_ : IsDiscreteValuationRing O') (ϖ' : O') (_ : Irreducible ϖ')
      (c' : TemperedFundamentalGroups.ModelCode O') (c : TemperedFundamentalGroups.ModelCode O)
      (e : c.scheme ≅ c'.scheme)
      (j : Spec (CommRingCat.of (TensorProduct K K' B)) ⟶ c.scheme)
      (act : G × (K' ≃ₐ[K] K') →* Aut c.scheme)
      (dom : ∀ i, c.scheme ⟶ (c₀ i).scheme),
      ModelCode.IsSemistable ϖ' c' ∧
      e.hom ≫ c'.toSpec ≫ Spec.map (CommRingCat.ofHom
        ((algebraMap K K').restrict O O' (fun x hx => by
          rw [← ‹O'.comap (algebraMap K K') = O›] at hx; exact hx))) = c.toSpec ∧
      IsSchemeTheoreticallyDominant j ∧ IsOpenImmersion j ∧
      j ≫ c.toSpec = Spec.map (CommRingCat.ofHom
        ((Algebra.TensorProduct.includeLeftRingHom).comp ((algebraMap K K').comp O.subtype))) ∧
      (∀ gσ : G × (K' ≃ₐ[K] K'), (act gσ).hom ≫ c.toSpec = c.toSpec) ∧
      (∀ gσ : G × (K' ≃ₐ[K] K'),
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.congr (gσ.2⁻¹)
          (MulSemiringAction.toAlgAut G K B gσ.1⁻¹)).toRingHom) ≫ j = j ≫ (act gσ).hom) ∧
      (∀ i, j ≫ dom i = Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight.toRingHom : B →+* TensorProduct K K' B)) ≫ j₀ i) ∧
      (∀ i, dom i ≫ (c₀ i).toSpec = c.toSpec) ∧
      topologicalKrullDim (specialFibre c.toSpec) ≤ 1 ∧
      (∀ ε : TensorProduct K K' B, IsIdempotentElem ε → ε ≠ 0 →
        (∀ f : TensorProduct K K' B, IsIdempotentElem f → f * ε = 0 ∨ f * ε = ε) →
        ∃ (c₁' : TemperedFundamentalGroups.ModelCode O')
          (c₁ : TemperedFundamentalGroups.ModelCode O)
          (e₁ : c₁.scheme ≅ c₁'.scheme) (ι₁ : c₁.scheme ⟶ c.scheme)
          (j₁ : Spec (CommRingCat.of (TensorProduct K K' B ⧸ Ideal.span {1 - ε})) ⟶ c₁.scheme),
          ModelCode.IsSemistable ϖ' c₁' ∧ ModelCode.HasSplitNodes ϖ' c₁' ∧ ModelCode.NoLoops c₁' ∧
          e₁.hom ≫ c₁'.toSpec ≫ Spec.map (CommRingCat.ofHom
            ((algebraMap K K').restrict O O' (fun x hx => by
              rw [← ‹O'.comap (algebraMap K K') = O›] at hx; exact hx))) = c₁.toSpec ∧
          IsOpenImmersion ι₁ ∧ ι₁ ≫ c.toSpec = c₁.toSpec ∧ IsSchemeTheoreticallyDominant j₁ ∧
          IsOpenImmersion j₁ ∧
          j₁ ≫ ι₁ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {1 - ε}))) ≫ j ∧
          (∀ gσ : G × (K' ≃ₐ[K] K'), Algebra.TensorProduct.congr (gσ.2⁻¹)
              (MulSemiringAction.toAlgAut G K B gσ.1⁻¹) ε = ε →
            ∃ ψ : c₁.scheme ⟶ c₁.scheme, ψ ≫ ι₁ = ι₁ ≫ (act gσ).hom) ∧
          ConnectedSpace (specialFibre c₁.toSpec) ∧
          ∃ (L₁ : Type u) (_ : Field L₁)
            (_ : Algebra (TensorProduct K K' B ⧸ Ideal.span {1 - ε}) L₁)
            (_ : IsFractionRing (TensorProduct K K' B ⧸ Ideal.span {1 - ε}) L₁)
            (_ : Algebra K' L₁) (_ : Algebra O' L₁) (_ : IsScalarTower O' K' L₁)
            (j₁' : Spec (CommRingCat.of L₁) ⟶ c₁'.scheme),
            algebraMap K' L₁ = (algebraMap (TensorProduct K K' B ⧸ Ideal.span {1 - ε}) L₁).comp
              ((Ideal.Quotient.mk (Ideal.span {1 - ε})).comp
                Algebra.TensorProduct.includeLeftRingHom) ∧
            ModelCode.IsUnfolded O' (algebraMap (TensorProduct K K' B ⧸ Ideal.span {1 - ε}) L₁
              (Ideal.Quotient.mk _ (1 ⊗ₜ algebraMap R B x))) c₁' j₁' ∧
            j₁' = Spec.map (CommRingCat.ofHom
              (algebraMap (TensorProduct K K' B ⧸ Ideal.span {1 - ε}) L₁)) ≫ j₁ ≫ e₁.hom)

/-- `StrongComponentASOI` implies `StrongComponentAS` (dropping the open-immersion clauses). -/
theorem Statement.strongComponentAS_of_strongComponentASOI
    (h : Statement.StrongComponentASOI.{u}) : Statement.StrongComponentAS.{u} := by
  intro K _ _ O _ _ _ p hp hpm R _ _ _ _ hR x hx B _ _ _ _ _ _ G _ _ _ _ _ _ hGR hxG ι _ c₀ j₀ hj₀
  obtain ⟨K', i1, i2, i3, i4, O', hO', i5, ϖ', hϖ', c', c, e, j, act, dom, h₁, h₂, h₃, -, h₄,
    h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := h K O p hp hpm R hR x hx B G hGR hxG ι c₀ j₀ hj₀
  refine ⟨K', i1, i2, i3, i4, O', hO', i5, ϖ', hϖ', c', c, e, j, act, dom, h₁, h₂, h₃, h₄, h₅, h₆,
    h₇, h₈, h₉, fun ε hε h0 hprim ↦ ?_⟩
  obtain ⟨c₁', c₁, e₁, ι₁, j₁, a1, a2, a3, a4, a5, a6, a7, -, rest⟩ := h₁₀ ε hε h0 hprim
  exact ⟨c₁', c₁, e₁, ι₁, j₁, a1, a2, a3, a4, a5, a6, a7, rest⟩

end TemperedFundamentalGroups.SemistableReduction
