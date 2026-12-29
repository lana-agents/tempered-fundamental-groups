/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import TemperedFundamentalGroups.Andre.OrbStageLimit
import TemperedFundamentalGroups.SemistableReduction.W10MainComponent

/-!
# Orbifold Galois objects with an open-immersion model map (Blueprint §11.3, G6)

`galClassOI O R A Ω A₁`: the subclass of `galClassO` (`Andre/OrbGaloisClass.lean`) whose scheme
level `Lv₁` has an **open immersion** `Lv₁.j : Spec B₁ ⟶ 𝒯₁` as model map (not only a
scheme-theoretically dominant one), i.e. the generic fibre of the level is an open subscheme of
its model.

* **(gal)** `isGaloisClass_galClassOI` and **(rig)** `isRigid_galClassOI`: inherited from
  `galClassO` (`galClassOI_le`);
* **(dom)** `isDominating_galClassOI`: the copy of `isDominating_galClassO` from
  `Statement.StrongComponentASOI` (W10 with open-immersion model maps `j₁`): the dominating
  objects built as in `dom_midO` (from the component model `j₁` of W10) keep the open-immersion
  property (`dom_coreOI`, `dom_coreQOI`, `dom_midOI`);
* `galoisLimitData_galOI`: (gal), (dom), (rig) for `galOI = galClassOI O R A Ω Unit₁`,
  unconditionally (`Statement.strongComponentASOI_of zariskiConnected`), so `galOI` gives a
  `GaloisLimitData` like `galO`.
-/

universe u

open CategoryTheory AlgebraicGeometry Pi1.Orbifold TensorProduct

set_option linter.unusedSectionVars false

namespace TemperedFundamentalGroups

noncomputable section

open TempObj GaloisObject GaloisLimit Components OrbGal

section Class

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A] [MulSemiringAction A R]
  [SMulCommClass A K R]

variable (O R A) in
/-- **The class of orbifold Galois objects with an open-immersion model map**: `galClassO` with
`IsOpenImmersion Lv₁.j` (the generic fibre of the level is an open subscheme of its model). -/
def galClassOI (Ω : Type u) [Field Ω] [Algebra R Ω] (A₁ : Type u) [Group A₁] [Subsingleton A₁]
    [MulSemiringAction A₁ R] : ObjectProperty (TempObj O R A) := fun X =>
  ∃ (Lv₁ : Level O R A₁) (_ : Subsingleton Lv₁.L.H) (_ : TopologicalSpace.NoetherianSpace Lv₁.Z)
    (_ : T0Space Lv₁.Z) (_ : QuasiSober Lv₁.Z) (_ : ConnectedSpace Lv₁.Z)
    (hdim : topologicalKrullDim Lv₁.Z ≤ 1) (z₀ : Lv₁.Z)
    (D : IndData (μ₁ A A₁) (universalObj Lv₁ hdim z₀))
    (hX : IndFaithful (universalObj Lv₁ hdim z₀)),
    Nonempty (Lv₁.L.B →ₐ[R] Ω) ∧
    (∀ t t' : Lv₁.L.B →ₐ[R] Ω, ∃ σ : Lv₁.L.B ≃ₐ[R] Lv₁.L.B,
      t.comp (σ : Lv₁.L.B →ₐ[R] Lv₁.L.B) = t') ∧
    (∀ e : Lv₁.L.B, IsIdempotentElem e → e = 0 ∨ e = 1) ∧
    (∀ a : A, ∃ γ : SemilinearAut R A Lv₁.L.B, γ.a = a) ∧
    (∀ γ : SemilinearAut R A Lv₁.L.B, ∃ ψ : Lv₁.c.scheme ⟶ Lv₁.c.scheme,
      ψ ≫ Lv₁.c.toSpec = Lv₁.c.toSpec ∧
      Lv₁.j ≫ ψ = Spec.map (CommRingCat.ofHom (γ.σ : Lv₁.L.B →+* Lv₁.L.B)) ≫ Lv₁.j) ∧
    IsSemistableLevel Lv₁ ∧ IsSchemeTheoreticallyDominant Lv₁.j ∧ IsOpenImmersion Lv₁.j ∧
    Nonempty (X ≅ OrbGal.obj D hX (universalCovering.isUniversalCovering.{u, u, u} hdim z₀)
      (universalCovering.isUniversalCovering.{u, u, u} hdim z₀).countable_fibre)

variable (O R A) in
/-- `galClassOI ≤ galClassO`. -/
theorem galClassOI_le (Ω : Type u) [Field Ω] [Algebra R Ω] (A₁ : Type u) [Group A₁]
    [Subsingleton A₁] [MulSemiringAction A₁ R] {X : TempObj O R A}
    (hX : galClassOI O R A Ω A₁ X) : galClassO O R A Ω A₁ X := by
  obtain ⟨Lv₁, i1, i2, i3, i4, i5, hdim, z₀, D, hX, h1, h2, h3, h4, h5, h6, h7, -, h8⟩ := hX
  exact ⟨Lv₁, i1, i2, i3, i4, i5, hdim, z₀, D, hX, h1, h2, h3, h4, h5, h6, h7, h8⟩

open IndData in
/-- The model map of an induced level is an open immersion as soon as that of `X'` is. -/
theorem _root_.TemperedFundamentalGroups.IndData.isOpenImmersion_j {A₁ : Type u} [Group A₁]
    [Subsingleton A₁] [MulSemiringAction A₁ R] {X' : TempObj O R A₁} (D : IndData (μ₁ A A₁) X')
    [IsOpenImmersion X'.Lv.j] : IsOpenImmersion D.j := by
  have hiso : ∀ x : D.S, IsIso (Spec.map (CommRingCat.ofHom (D.twTo x))) := fun x =>
    ⟨Spec.map (CommRingCat.ofHom (D.twFrom x)), D.specMap_twTo_twFrom x,
      D.specMap_twFrom_twTo x⟩
  have h : D.jAlg = inv (sigmaSpec D.rings) ≫
      (Limits.Sigma.map fun x : D.S => Spec.map (CommRingCat.ofHom (D.twTo x)) ≫ X'.Lv.j) ≫
        (SemistableReduction.ModelCode.sigmaIso fun _ : D.S => X'.Lv.c).hom := by
    refine congrArg (inv (sigmaSpec D.rings) ≫ ·) (Limits.Sigma.hom_ext _ _ fun x => ?_)
    rw [Limits.Sigma.ι_desc, Limits.Sigma.ι_map_assoc]
    rfl
  haveI := SemistableReduction.isOpenImmersion_sigmaMap fun x : D.S =>
    Spec.map (CommRingCat.ofHom (D.twTo x)) ≫ X'.Lv.j
  haveI : IsIso (Spec.map (CommRingCat.ofHom (D.E.symm : D.Alg →+* D.level.B))) :=
    ⟨Spec.map (CommRingCat.ofHom (D.E : D.level.B →+* D.Alg)), by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact Spec.map_id _ ▸ congrArg _ (CommRingCat.hom_ext (RingHom.ext fun x => by simp)),
      by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact Spec.map_id _ ▸ congrArg _ (CommRingCat.hom_ext (RingHom.ext fun x => by simp))⟩
  rw [IndData.j, h]
  infer_instance

/-- The map of generic fibres of an isomorphism of `TempObj` is an isomorphism. -/
lemma isIso_specMap_hom_f {X Y : TempObj O R A} (e : X ≅ Y) :
    IsIso (Spec.map (CommRingCat.ofHom (e.hom.φ.f : Y.Lv.L.B →+* X.Lv.L.B))) :=
  ⟨Spec.map (CommRingCat.ofHom (e.inv.φ.f : X.Lv.L.B →+* Y.Lv.L.B)), by
    rw [← TempObj.spec_map_comp_f (φ := e.hom.φ) (ψ := e.inv.φ)]
    have : e.hom.φ ≫ e.inv.φ = 𝟙 _ := congrArg TempObj.Hom.φ e.hom_inv_id
    rw [this, TempObj.spec_map_id_f],
    by
    rw [← TempObj.spec_map_comp_f (φ := e.inv.φ) (ψ := e.hom.φ)]
    have : e.inv.φ ≫ e.hom.φ = 𝟙 _ := congrArg TempObj.Hom.φ e.inv_hom_id
    rw [this, TempObj.spec_map_id_f]⟩

/-- The model map is transported along an isomorphism of `TempObj`. -/
lemma isOpenImmersion_j_of_iso {X Y : TempObj O R A} (e : X ≅ Y) (hY : IsOpenImmersion Y.Lv.j) :
    IsOpenImmersion X.Lv.j := by
  haveI := isIso_specMap_hom_f e
  haveI : IsIso e.hom.ψ :=
    ⟨e.inv.ψ, congrArg TempObj.Hom.ψ e.hom_inv_id, congrArg TempObj.Hom.ψ e.inv_hom_id⟩
  have h : X.Lv.j =
      (Spec.map (CommRingCat.ofHom (e.hom.φ.f : Y.Lv.L.B →+* X.Lv.L.B)) ≫ Y.Lv.j) ≫
        inv e.hom.ψ := by
    rw [← e.hom.j_ψ]
    simp
  rw [h]
  infer_instance

variable (O R A) in
/-- **The model map of every object of `galClassOI` is an open immersion**: the model map of the
induced level is a coproduct of copies of `Lv₁.j`, and an isomorphism of `TempObj` transports
it. -/
theorem isOpenImmersion_j_of_galClassOI (Ω : Type u) [Field Ω] [Algebra R Ω] (A₁ : Type u)
    [Group A₁] [Subsingleton A₁] [MulSemiringAction A₁ R] {X : TempObj O R A}
    (hX : galClassOI O R A Ω A₁ X) : IsOpenImmersion X.Lv.j := by
  obtain ⟨Lv₁, i1, i2, i3, i4, i5, hdim, z₀, D, hF, -, -, -, -, -, -, -, hOI, ⟨e⟩⟩ := hX
  haveI : IsOpenImmersion (GaloisObject.universalObj Lv₁ hdim z₀).Lv.j := hOI
  have : IsOpenImmersion D.j := D.isOpenImmersion_j
  exact isOpenImmersion_j_of_iso e this

variable {Ω : Type u} [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω]
  (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O)
  (A₁ : Type u) [Group A₁] [Subsingleton A₁] [MulSemiringAction A₁ R]

/-- **(gal)** for `galClassOI`. -/
theorem isGaloisClass_galClassOI :
    IsGaloisClass (tempFibre O R A V hV) (galClassOI O R A Ω A₁) := fun X hX =>
  isGaloisClass_galClassO V hV A₁ X (galClassOI_le O R A Ω A₁ hX)

/-- **(rig)** for `galClassOI`. -/
theorem isRigid_galClassOI : IsRigid (tempFibre O R A V hV) (galClassOI O R A Ω A₁) :=
  fun X hX => isRigid_galClassO V hV A₁ X (galClassOI_le O R A Ω A₁ hX)

end Class

section Core

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A] [MulSemiringAction A R]
  [SMulCommClass A K R] [IsNoetherianRing R] [Finite A]
  {Ω : Type u} [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω]
  (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O)
  (A₁ : Type u) [Group A₁] [Subsingleton A₁] [MulSemiringAction A₁ R]

open OrbGal in
/-- **The core of domination** by orbifold Galois objects with an open-immersion model map. -/
theorem dom_coreOI {n : ℕ} (P : Fin n → Σ X : TempObj O R A, (tempFibre O R A V hV).obj X)
    (Lv₁ : Level O R A₁) [Subsingleton Lv₁.L.H] [TopologicalSpace.NoetherianSpace Lv₁.Z]
    [T0Space Lv₁.Z] [QuasiSober Lv₁.Z] [ConnectedSpace Lv₁.Z]
    (hdim : topologicalKrullDim Lv₁.Z ≤ 1) (z₀ : Lv₁.Z)
    (hgal : ∀ t t' : Lv₁.L.B →ₐ[R] Ω, ∃ σ : Lv₁.L.B ≃ₐ[R] Lv₁.L.B,
      t.comp (σ : Lv₁.L.B →ₐ[R] Lv₁.L.B) = t')
    (hidem : ∀ e : Lv₁.L.B, IsIdempotentElem e → e = 0 ∨ e = 1)
    (hsym : ∀ a : A, ∃ γ : SemilinearAut R A Lv₁.L.B, γ.a = a)
    (hact : ∀ γ : SemilinearAut R A Lv₁.L.B, ∃ ψ : Lv₁.c.scheme ⟶ Lv₁.c.scheme,
      ψ ≫ Lv₁.c.toSpec = Lv₁.c.toSpec ∧
      Lv₁.j ≫ ψ = Spec.map (CommRingCat.ofHom (γ.σ : Lv₁.L.B →+* Lv₁.L.B)) ≫ Lv₁.j)
    (hss : IsSemistableLevel Lv₁) [hdom : IsSchemeTheoreticallyDominant Lv₁.j]
    [hoi : IsOpenImmersion Lv₁.j]
    (t₀ : Lv₁.L.B →ₐ[R] Ω)
    (m : ∀ k, (P k).1.Lv.L.B →ₐ[R] Lv₁.L.B)
    (hm : ∀ k, t₀.comp (m k) = (Quotient.out (P k).2 : PreFibre Ω V hV (P k).1).1.1)
    (dom : ∀ k, Lv₁.c.scheme ⟶ (P k).1.Lv.c.scheme)
    (hdS : ∀ k, dom k ≫ (P k).1.Lv.c.toSpec = Lv₁.c.toSpec)
    (hdj : ∀ k, Lv₁.j ≫ dom k =
      Spec.map (CommRingCat.ofHom (m k : (P k).1.Lv.L.B →+* Lv₁.L.B)) ≫ (P k).1.Lv.j) :
    ∃ G, galClassOI O R A Ω A₁ G ∧ Nonempty ((tempFibre O R A V hV).obj G) ∧
      ∀ k, ∃ (f : G ⟶ (P k).1) (u : (tempFibre O R A V hV).obj G),
        (tempFibre O R A V hV).map f u = (P k).2 := by
  classical
  let L : Fin n → FiniteLevel R A := fun k => (P k).1.Lv.L
  let X₁ : TempObj O R A₁ := universalObj Lv₁ hdim z₀
  haveI : Nontrivial Lv₁.L.B := t₀.domain_nontrivial
  haveI : Nontrivial X₁.Lv.L.B := ‹Nontrivial Lv₁.L.B›
  haveI : Subsingleton X₁.Lv.L.H := ‹Subsingleton Lv₁.L.H›
  haveI : IsSchemeTheoreticallyDominant X₁.Lv.j := hdom
  haveI : Fintype (fibProd L) := Fintype.ofFinite _
  let D : IndData (μ₁ A A₁) X₁ := data X₁ (fibProd L) (fibα L) (fibα_surjective L)
  have hX : IndFaithful X₁ := indFaithful
  let hp := universalCovering.isUniversalCovering.{u, u, u} hdim z₀
  let hc := hp.countable_fibre
  haveI := hp.connectedSpace
  obtain ⟨e₀, he₀⟩ := hp.isCoveringMap.surjective_of_connectedSpace (Lv₁.sp V hV t₀)
  let q₀ := basePre D hX hp hc V hV t₀ e₀ he₀
  refine ⟨OrbGal.obj D hX hp hc, ⟨Lv₁, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hdim, z₀, D, hX, ⟨t₀⟩, hgal, hidem, hsym, hact, hss, hdom, hoi,
    ⟨Iso.refl _⟩⟩, ⟨Quotient.mk _ q₀⟩, fun k => ?_⟩
  obtain ⟨f, -, hf⟩ := exists_hom_preMap V hV (Lv := D.lv hX)
    (hp := isUniversalCovering_proj D hX hp) (hc := countable_proj D hX hc)
    (indℓ D hX (m k) (fibθ L k) (fibθ_a L k) (hdS k) (hdj k))
    (indℓ_isEquivariant D hX (m k) (fibθ L k) (fibθ_a L k) (hdS k) (hdj k)) q₀ e₀ rfl
    (Quotient.out (P k).2) (by
      refine AlgHom.ext fun b => ?_
      change t₀ (D.ev 1 (indF D (m k) (fibθ L k) (fibθ_a L k) b)) = _
      rw [ev₁_indF, ← hm k]
      rfl)
  refine ⟨f, Quotient.mk _ q₀, ?_⟩
  change Quotient.mk _ (preMap V hV f q₀) = (P k).2
  rw [hf]
  exact Quotient.out_eq _

end Core

section CoreQ

variable {K : Type u} [Field K] {O : ValuationSubring K} [IsDiscreteValuationRing O]
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A] [MulSemiringAction A R]
  [SMulCommClass A K R] [IsNoetherianRing R] [Finite A]
  {Ω : Type u} [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω]
  (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O)
  (A₁ : Type u) [Group A₁] [Subsingleton A₁] [MulSemiringAction A₁ R]

/-- **Domination from a Galois-over-`[Spec R / A]` component** `Q` with a model `𝒯₁`: the core
level of `Q` (over `A₁`) satisfies the conditions of `galClassOI` (`j₁` an open immersion) and
`dom_coreOI` applies. -/
theorem dom_coreQOI {n : ℕ} (Pt : Fin n → Σ X : TempObj O R A, (tempFibre O R A V hV).obj X)
    (Q : Type u) [CommRing Q] [Algebra R Q] [Algebra.Etale R Q] [Module.Finite R Q]
    (hQc : ∀ e : Q, IsIdempotentElem e → e = 0 ∨ e = 1)
    (hQg : ∀ t t' : Q →ₐ[R] Ω, ∃ σ : Q ≃ₐ[R] Q, t.comp (σ : Q →ₐ[R] Q) = t')
    (hQsym : ∀ a : A, ∃ γ : SemilinearAut R A Q, γ.a = a)
    (s' : Q →ₐ[R] Ω) (c₁ : ModelCode O) (j₁ : Spec (CommRingCat.of Q) ⟶ c₁.scheme)
    (hj₁ : j₁ ≫ c₁.toSpec = Spec.map (CommRingCat.ofHom
      ((algebraMap R Q).comp ((algebraMap K R).comp O.subtype))))
    [IsSchemeTheoreticallyDominant j₁] [IsOpenImmersion j₁]
    (hss : ∃ (K' : Type u) (_ : Field K') (_ : Algebra K K') (_ : FiniteDimensional K K')
      (O' : ValuationSubring K') (h : O'.comap (algebraMap K K') = O)
      (_ : IsDiscreteValuationRing O') (ϖ' : O') (_ : Irreducible ϖ')
      (c' : ModelCode O') (e : c₁.scheme ≅ c'.scheme),
      SemistableReduction.ModelCode.IsSemistable ϖ' c' ∧
        e.hom ≫ c'.toSpec ≫ Spec.map (CommRingCat.ofHom
          ((algebraMap K K').restrict O O' (fun x hx => by rw [← h] at hx; exact hx))) =
          c₁.toSpec)
    [ConnectedSpace (specialFibre c₁.toSpec)]
    (hdim : topologicalKrullDim (specialFibre c₁.toSpec) ≤ 1)
    (hact : ∀ γ : SemilinearAut R A Q, ∃ ψ : c₁.scheme ⟶ c₁.scheme, ψ ≫ c₁.toSpec = c₁.toSpec ∧
      j₁ ≫ ψ = Spec.map (CommRingCat.ofHom (γ.σ : Q →+* Q)) ≫ j₁)
    (f : ∀ k, (Pt k).1.Lv.L.B →ₐ[R] Q)
    (hf : ∀ k, s'.comp (f k) = (Quotient.out (Pt k).2 : PreFibre Ω V hV (Pt k).1).1.1)
    (dom : ∀ k, c₁.scheme ⟶ (Pt k).1.Lv.c.scheme)
    (hdomS : ∀ k, dom k ≫ (Pt k).1.Lv.c.toSpec = c₁.toSpec)
    (hdomj : ∀ k, j₁ ≫ dom k = Spec.map (CommRingCat.ofHom (f k : (Pt k).1.Lv.L.B →+* Q)) ≫
      (Pt k).1.Lv.j) :
    ∃ G, galClassOI O R A Ω A₁ G ∧ Nonempty ((tempFibre O R A V hV).obj G) ∧
      ∀ k, ∃ (m : G ⟶ (Pt k).1) (u : (tempFibre O R A V hV).obj G),
        (tempFibre O R A V hV).map m u = (Pt k).2 := by
  let L : FiniteLevel R A₁ := trivialHLevel Q
  haveI : Subsingleton L.H := subsingleton_trivialLevel Q
  let φQ : Q ≃ₐ[R] L.B := coreEquiv (A := A₁) Q
  let Lv : Level O R A₁ := coreLevel Q c₁ j₁ hj₁
  haveI : Subsingleton Lv.L.H := subsingleton_trivialLevel Q
  haveI : IsIso (CommRingCat.ofHom (φQ : Q →+* L.B)) := φQ.toRingEquiv.toCommRingCatIso.isIso_hom
  haveI hdomj' : IsSchemeTheoreticallyDominant Lv.j :=
    (inferInstance : IsSchemeTheoreticallyDominant
      (Spec.map (CommRingCat.ofHom (φQ : Q →+* L.B)) ≫ j₁))
  haveI : IsOpenImmersion Lv.j :=
    (inferInstance : IsOpenImmersion (Spec.map (CommRingCat.ofHom (φQ : Q →+* L.B)) ≫ j₁))
  haveI : Nonempty Lv.Z := inferInstanceAs (Nonempty (specialFibre c₁.toSpec))
  haveI : ConnectedSpace Lv.Z := inferInstanceAs (ConnectedSpace (specialFibre c₁.toSpec))
  let z₀ : Lv.Z := Classical.arbitrary _
  have hconn : ∀ e : L.B, IsIdempotentElem e → e = 0 ∨ e = 1 := fun e he => by
    rcases hQc (φQ.symm e) (he.map φQ.symm) with h | h
    · left; simpa using congrArg φQ h
    · right; simpa using congrArg φQ h
  have hgalL : ∀ t t' : L.B →ₐ[R] Ω, ∃ σ : L.B ≃ₐ[R] L.B, t.comp (σ : L.B →ₐ[R] L.B) = t' := by
    intro t t'
    obtain ⟨σ', hσ'⟩ := hQg (t.comp (φQ : Q →ₐ[R] L.B)) (t'.comp (φQ : Q →ₐ[R] L.B))
    refine ⟨(φQ.symm.trans σ').trans φQ, ?_⟩
    ext y
    have := DFunLike.congr_fun hσ' (φQ.symm y)
    simpa using this
  have hsymL : ∀ a : A, ∃ γ : SemilinearAut R A L.B, γ.a = a := fun a => by
    obtain ⟨γ, hγ⟩ := hQsym a
    exact ⟨SemilinearAut.transport φQ.symm γ, hγ⟩
  have hactL : ∀ γ : SemilinearAut R A Lv.L.B, ∃ ψ : Lv.c.scheme ⟶ Lv.c.scheme,
      ψ ≫ Lv.c.toSpec = Lv.c.toSpec ∧
      Lv.j ≫ ψ = Spec.map (CommRingCat.ofHom (γ.σ : Lv.L.B →+* Lv.L.B)) ≫ Lv.j := fun γ => by
    obtain ⟨ψ, hψ, hjψ⟩ := hact (SemilinearAut.transport φQ γ)
    refine ⟨ψ, hψ, ?_⟩
    change (Spec.map (CommRingCat.ofHom (φQ : Q →+* L.B)) ≫ j₁) ≫ ψ =
      Spec.map (CommRingCat.ofHom (γ.σ : L.B →+* L.B)) ≫
        Spec.map (CommRingCat.ofHom (φQ : Q →+* L.B)) ≫ j₁
    rw [Category.assoc, hjψ, ← Category.assoc, ← Category.assoc, ← Spec.map_comp,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 3
    ext y
    simp
  have hssL : IsSemistableLevel Lv := by
    obtain ⟨K', i1, i2, i3, O', hO', i4, ϖ', hϖ', c', e, h1, h2⟩ := hss
    exact ⟨K', i1, i2, i3, O', hO', i4, ϖ', hϖ', c', e, h1, h2⟩
  let t : L.B →ₐ[R] Ω := s'.comp (φQ.symm : L.B →ₐ[R] Q)
  exact dom_coreOI V hV A₁ Pt Lv hdim z₀ hgalL hconn hsymL hactL hssL t
    (fun k => (φQ : Q →ₐ[R] L.B).comp (f k))
    (fun k => by
      rw [← hf k]
      ext y
      simp [t])
    dom hdomS (fun k => by
      change (Spec.map (CommRingCat.ofHom (φQ : Q →+* L.B)) ≫ j₁) ≫ dom k = _
      rw [Category.assoc, hdomj, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rfl)

end CoreQ

section Mid

variable {K : Type u} [Field K] [CharZero K] {O : ValuationSubring K} [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  {R : Type u} [CommRing R] [Algebra K R] [Algebra.Smooth K R] [IsDomain R] [IsNoetherianRing R]
  {A : Type u} [Group A] [MulSemiringAction A R] [SMulCommClass A K R] [Finite A]
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω]
  (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O)
  (A₁ : Type u) [Group A₁] [Subsingleton A₁] [MulSemiringAction A₁ R]

/-- **Domination by orbifold Galois objects with an open-immersion model map** from a
Galois-over-`[Spec R / A]` algebra `B` (W10 with open-immersion model maps). -/
theorem dom_midOI (hW : SemistableReduction.Statement.StrongComponentASOI.{u})
    [PerfectField (IsLocalRing.ResidueField O)] (p : ℕ) (hp : p.Prime)
    (hpm : (p : O) ∈ IsLocalRing.maximalIdeal O) (hR : ringKrullDim R = 1) {n : ℕ}
    (P : Fin n → Σ X : TempObj O R A, (tempFibre O R A V hV).obj X)
    (B : Type u) [CommRing B] [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]
    (hBc : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1)
    (hBg : ∀ t t' : B →ₐ[R] Ω, ∃ σ : B ≃ₐ[R] B, t.comp (σ : B →ₐ[R] B) = t')
    (hBsym : ∀ a : A, ∃ γ : SemilinearAut R A B, γ.a = a)
    (t₀ : B →ₐ[R] Ω) (f : ∀ k, (P k).1.Lv.L.B →ₐ[R] B)
    (hf : ∀ k, t₀.comp (f k) = (Quotient.out (P k).2 : PreFibre Ω V hV (P k).1).1.1) :
    ∃ G, galClassOI O R A Ω A₁ G ∧ Nonempty ((tempFibre O R A V hV).obj G) ∧
      ∀ k, ∃ (m : G ⟶ (P k).1) (u : (tempFibre O R A V hV).obj G),
        (tempFibre O R A V hV).map m u = (P k).2 := by
  classical
  letI : Algebra K B := ((algebraMap R B).comp (algebraMap K R)).toAlgebra
  haveI : IsScalarTower K R B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let G := SemilinearAut R A B
  letI : MulSemiringAction G B := actionOf (MonoidHom.id G)
  haveI : SMulCommClass G K B := smulCommClass_actionOf (MonoidHom.id G)
  letI : MulSemiringAction G R :=
    MulSemiringAction.compHom R ((MulSemiringAction.toRingAut A R).comp SemilinearAut.toA)
  haveI : SMulCommClass G K R := ⟨fun g k r => smul_comm g.a k r⟩
  haveI : Finite G := finite_semilinearAut hBc t₀ hBsym
  have hGR : ∀ (g : G) (r : R), g • algebraMap R B r = algebraMap R B (g • r) :=
    fun g r => g.map_algebraMap r
  obtain ⟨x, hxG, hx⟩ := exists_finite_aeval_invariant (K := K) (G := G) hR
  let c₀ : ULift.{u} (Fin n) → ModelCode O := fun i => (P i.down).1.Lv.c
  let j₀ : ∀ i, Spec (CommRingCat.of B) ⟶ (c₀ i).scheme := fun i =>
    Spec.map (CommRingCat.ofHom (f i.down : (P i.down).1.Lv.L.B →+* B)) ≫ (P i.down).1.Lv.j
  have hj₀ : ∀ i, j₀ i ≫ (c₀ i).toSpec = Spec.map (CommRingCat.ofHom
      ((algebraMap K B).comp O.subtype)) := fun i => by
    simp only [j₀, c₀, Category.assoc]
    rw [(P i.down).1.Lv.j_toSpec, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext o
    simp only [levelStructureMap, RingHom.comp_apply, AlgHom.coe_toRingHom]
    exact (f i.down).commutes _
  obtain ⟨K', _, _, _, _, O', hO', _, ϖ', hϖ', c', c, e, j, act, dom, hss, he, -, -, hjS,
    hact, hactj, hdomj, hdomS, hdim, hcomp⟩ :=
    hW K O p hp hpm R hR x hx B G hGR hxG (ULift.{u} (Fin n)) c₀ j₀ hj₀
  haveI hK' : Algebra.Etale K K' :=
    ⟨Algebra.FormallyEtale.of_isSeparable K K',
      Algebra.FinitePresentation.of_finiteType.1 inferInstance⟩
  let C := TensorProduct K B K'
  haveI : Algebra.Etale R C := Algebra.Etale.comp R B C
  haveI : Module.Finite R C := Module.Finite.trans B C
  let a : K' →ₐ[K] Ω := IsAlgClosed.lift (R := K) (S := K') (M := Ω)
  let s'' : C →ₐ[R] Ω := Algebra.TensorProduct.lift t₀ a (fun _ _ => Commute.all _ _)
  obtain ⟨ε', hε', hsε'⟩ := exists_isPrimitive s''
  let κ : TensorProduct K K' B ≃ₐ[K] C := Algebra.TensorProduct.comm K K' B
  let ε := κ.symm ε'
  have hε : IsPrimitive ε := hε'.map_ringEquiv κ.symm.toRingEquiv
  have hε0 : ε ≠ 0 := fun h => by
    have h' : ε' = 0 := by simpa [ε] using congrArg κ h
    rw [h', map_zero] at hsε'
    exact zero_ne_one hsε'
  obtain ⟨c₁', c₁, e₁, ι₁, j₁, hss₁, hsplit₁, hloop₁, he₁, hι₁, hι₁S, hj₁d, hj₁oi, hj₁ι, hstab,
    hconn, L₁, _, _, _, _, _, _, j₁', hK'L₁, hWM, hj₁'⟩ := hcomp ε hε.1 hε0 hε.2
  let Q := C ⧸ Ideal.span {1 - ε'}
  haveI : Algebra.Etale R Q := quotient_etale hε'.1
  haveI : Module.Finite R Q := Module.Finite.trans C Q
  have hI : Ideal.span {1 - ε'} = (Ideal.span {1 - ε}).map (κ : TensorProduct K K' B →+* C) := by
    rw [Ideal.map_span, Set.image_singleton]
    congr 2
    change 1 - ε' = κ (1 - κ.symm ε')
    rw [map_sub, map_one, AlgEquiv.apply_symm_apply]
  let ξ : TensorProduct K K' B ⧸ Ideal.span {1 - ε} ≃+* Q :=
    Ideal.quotientEquiv _ _ κ.toRingEquiv hI
  let ξr : TensorProduct K K' B ⧸ Ideal.span {1 - ε} →+* Q := ξ
  let j₁Q : Spec (CommRingCat.of Q) ⟶ c₁.scheme := Spec.map (CommRingCat.ofHom ξr) ≫ j₁
  let s' : Q →ₐ[R] Ω := liftPoint s'' hsε'
  have hQc := isConnected_quotient hε'
  have hdesc : ∀ Θ : C ≃ₐ[R] C, Θ ε' = ε' →
      Ideal.span {1 - ε'} = (Ideal.span {1 - ε'}).map (Θ : C →+* C) := fun Θ hΘ => by
    rw [Ideal.map_span, Set.image_singleton]
    congr 2
    change 1 - ε' = Θ (1 - ε')
    rw [map_sub, map_one, hΘ]
  have hQg : ∀ v v' : Q →ₐ[R] Ω, ∃ σ : Q ≃ₐ[R] Q, v.comp (σ : Q →ₐ[R] Q) = v' := by
    intro v v'
    obtain ⟨δ, γ, hΘε, hΘw⟩ := exists_galois_component hBg hε'
      (v.comp (Ideal.Quotient.mkₐ R _)) (v'.comp (Ideal.Quotient.mkₐ R _)) (comp_mk_eps v)
      (comp_mk_eps v')
    refine ⟨Ideal.quotientEquivAlg _ _ (Algebra.TensorProduct.congr δ γ) (hdesc _ hΘε),
      Ideal.Quotient.algHom_ext R (AlgHom.ext fun x => ?_)⟩
    have := DFunLike.congr_fun hΘw x
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgEquiv.coe_toAlgHom] at this ⊢
    rw [Ideal.quotientEquivAlg_mk]
    exact this
  haveI := hι₁
  haveI := hj₁d
  -- the action of `G × Gal(K'/K)` in the two conventions
  have hcongrG : ∀ (h : G × (K' ≃ₐ[K] K')) (y : TensorProduct K K' B),
      Algebra.TensorProduct.congr ((h.1⁻¹, h.2⁻¹) : G × (K' ≃ₐ[K] K')).2⁻¹
        (MulSemiringAction.toAlgAut G K B ((h.1⁻¹, h.2⁻¹) : G × (K' ≃ₐ[K] K')).1⁻¹) y =
      κ.symm ((Θt h).σ (κ y)) := by
    intro h y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul k b =>
      simp only [inv_inv, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
      rfl
  -- semilinear automorphisms of `Q`
  have hsymQ : ∀ a' : A, ∃ γ : SemilinearAut R A Q, γ.a = a' := fun a' => by
    obtain ⟨g, hg⟩ := hBsym a'
    obtain ⟨h, ha, hh⟩ := exists_stab_lift hBg hε' s'' hsε' g
    exact ⟨Θq h hh, ha.trans hg⟩
  have hactQ : ∀ γQ : SemilinearAut R A Q, ∃ ψ : c₁.scheme ⟶ c₁.scheme,
      ψ ≫ c₁.toSpec = c₁.toSpec ∧
      j₁Q ≫ ψ = Spec.map (CommRingCat.ofHom (γQ.σ : Q →+* Q)) ≫ j₁Q := by
    intro γQ
    obtain ⟨h, hh, hγ⟩ := exists_stab_eq hBg hε' s'' hsε' hQc hBsym γQ
    obtain ⟨ψ, hψ⟩ := hstab (h.1⁻¹, h.2⁻¹) (by
      rw [hcongrG]
      change κ.symm ((Θt h).σ (κ (κ.symm ε'))) = κ.symm ε'
      rw [AlgEquiv.apply_symm_apply, hh])
    refine ⟨ψ, ?_, ?_⟩
    · rw [← hι₁S, ← Category.assoc, hψ, Category.assoc, hact]
    · rw [← cancel_mono ι₁]
      simp only [j₁Q, Category.assoc]
      rw [hψ, ← Category.assoc j₁, hj₁ι, Category.assoc, ← hactj]
      simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 3
      refine RingHom.ext fun y => ?_
      change ξ (Ideal.Quotient.mk _ (Algebra.TensorProduct.congr
        ((h.1⁻¹, h.2⁻¹) : G × (K' ≃ₐ[K] K')).2⁻¹
        (MulSemiringAction.toAlgAut G K B ((h.1⁻¹, h.2⁻¹) : G × (K' ≃ₐ[K] K')).1⁻¹) y)) =
        γQ.σ (ξ (Ideal.Quotient.mk _ y))
      rw [hcongrG]
      change Ideal.Quotient.mk _ (κ (κ.symm ((Θt h).σ (κ y)))) =
        γQ.σ (Ideal.Quotient.mk _ (κ y))
      rw [AlgEquiv.apply_symm_apply, hγ]
  -- `K → K' → Q` is the structure map `K → R → Q`
  have hKQ : ∀ k : K, ξ (Ideal.Quotient.mk _ ((algebraMap K K' k) ⊗ₜ[K] (1 : B))) =
      algebraMap R Q (algebraMap K R k) := by
    intro k
    change Ideal.Quotient.mk _ (κ ((algebraMap K K' k) ⊗ₜ[K] (1 : B))) =
      Ideal.Quotient.mk _ (algebraMap R C (algebraMap K R k))
    congr 1
    rw [← IsScalarTower.algebraMap_apply K R C, Algebra.TensorProduct.algebraMap_apply,
      Algebra.TensorProduct.comm_tmul, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  have hj₁Q : j₁Q ≫ c₁.toSpec = Spec.map (CommRingCat.ofHom
      ((algebraMap R Q).comp ((algebraMap K R).comp O.subtype))) := by
    simp only [j₁Q, ← hι₁S, Category.assoc]
    rw [← Category.assoc j₁, hj₁ι, Category.assoc, hjS]
    simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun o => hKQ o
  haveI : IsIso (CommRingCat.ofHom ξr) :=
    (ConcreteCategory.isIso_iff_bijective (CommRingCat.ofHom ξr)).2 ξ.bijective
  haveI : IsSchemeTheoreticallyDominant j₁Q := inferInstanceAs (IsSchemeTheoreticallyDominant
    (Spec.map (CommRingCat.ofHom ξr) ≫ j₁))
  haveI := hj₁oi
  haveI : IsOpenImmersion j₁Q := inferInstanceAs (IsOpenImmersion
    (Spec.map (CommRingCat.ofHom ξr) ≫ j₁))
  haveI : ConnectedSpace (specialFibre c₁.toSpec) := hconn
  have hdim₁ : topologicalKrullDim (specialFibre c₁.toSpec) ≤ 1 := by
    refine le_trans (Topology.IsInducing.topologicalKrullDim_le
      (f := specialFibreMap ι₁ hι₁S) ?_) hdim
    exact (Topology.IsInducing.subtypeVal.of_comp_iff).1
      (ι₁.isOpenEmbedding.isInducing.comp Topology.IsInducing.subtypeVal)
  let f' : ∀ k, (P k).1.Lv.L.B →ₐ[R] Q := fun k =>
    (Ideal.Quotient.mkₐ R _).comp ((Algebra.TensorProduct.includeLeft : B →ₐ[R] C).comp (f k))
  exact dom_coreQOI V hV A₁ P Q hQc hQg hsymQ s' c₁ j₁Q hj₁Q
    ⟨K', inferInstance, inferInstance, inferInstance, O', hO', inferInstance, ϖ', hϖ', c₁',
      e₁, hss₁, he₁⟩ hdim₁ hactQ f' (fun k => by
        rw [← hf k]
        ext y
        change liftPoint s'' hsε' (Ideal.Quotient.mk _ (f k y ⊗ₜ[K] 1)) = t₀ (f k y)
        rw [liftPoint_mk]
        change Algebra.TensorProduct.lift t₀ a _ (f k y ⊗ₜ[K] 1) = _
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]) (fun k => ι₁ ≫ dom ⟨k⟩)
    (fun k => by rw [Category.assoc, hdomS, hι₁S]) (fun k => by
      simp only [j₁Q, Category.assoc]
      rw [← Category.assoc j₁, hj₁ι, Category.assoc, hdomj]
      simp only [j₀, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 3)

/-- **(dom)** The orbifold Galois objects with open-immersion model maps dominate. -/
theorem isDominating_galClassOI (hW : SemistableReduction.Statement.StrongComponentASOI.{u})
    [PerfectField (IsLocalRing.ResidueField O)] (p : ℕ) (hp : p.Prime)
    (hpm : (p : O) ∈ IsLocalRing.maximalIdeal O) (hR : ringKrullDim R = 1) :
    IsDominating (tempFibre O R A V hV) (galClassOI O R A Ω A₁) := by
  classical
  refine isDominating_of_forall_exists (isGaloisClass_galClassOI V hV A₁) fun n P => ?_
  let q : ∀ k, PreFibre Ω V hV (P k).1 := fun k => Quotient.out (P k).2
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    obtain ⟨B, _, _, _, _, t₀, -, hBc, hBg, hsym⟩ :=
      exists_symClosure (A := A) (Ω := Ω) R (Algebra.ofId R Ω)
    obtain ⟨G, hG, hne, -⟩ := dom_midOI V hV A₁ hW p hp hpm hR P B hBc hBg hsym t₀
      (fun k => k.elim0) (fun k => k.elim0)
    exact ⟨G, hG, hne, fun k => k.elim0⟩
  · haveI : ∀ k, Algebra.Etale R ((P k).1.Lv.L.B) := fun k => (P k).1.Lv.L.etale
    haveI : ∀ k, Module.Finite R ((P k).1.Lv.L.B) := fun k => (P k).1.Lv.L.finite
    let B₀ := Π k, (P k).1.Lv.L.B
    obtain ⟨B, _, _, _, _, t₀, hpts, hBc, hBg, hsym⟩ := exists_symClosure (A := A) B₀
      ((q ⟨0, hn⟩).1.1.comp (Pi.evalAlgHom R (fun k => (P k).1.Lv.L.B) ⟨0, hn⟩))
    have hf : ∀ k, ∃ f : (P k).1.Lv.L.B →ₐ[R] B, t₀.comp f = (q k).1.1 := fun k => by
      obtain ⟨g, hg⟩ := hpts ((q k).1.1.comp (Pi.evalAlgHom R (fun k => (P k).1.Lv.L.B) k))
      exact exists_algHom_of_pi hBc g t₀ k _ hg
    choose f hf using hf
    obtain ⟨G, hG, hne, hdom⟩ := dom_midOI V hV A₁ hW p hp hpm hR P B hBc hBg hsym t₀ f hf
    exact ⟨G, hG, hne, fun k => let ⟨m, u, h⟩ := hdom k; ⟨m, u, h⟩⟩

/-- **(gal), (dom), (rig) for the orbifold Galois objects with open-immersion model maps**, from
W10 with components and open-immersion model maps. -/
theorem galoisLimitDataOI (hW : SemistableReduction.Statement.StrongComponentASOI.{u})
    [PerfectField (IsLocalRing.ResidueField O)] (p : ℕ) (hp : p.Prime)
    (hpm : (p : O) ∈ IsLocalRing.maximalIdeal O) (hR : ringKrullDim R = 1) :
    IsGaloisClass (tempFibre O R A V hV) (galClassOI O R A Ω A₁) ∧
      IsDominating (tempFibre O R A V hV) (galClassOI O R A Ω A₁) ∧
      IsRigid (tempFibre O R A V hV) (galClassOI O R A Ω A₁) :=
  ⟨isGaloisClass_galClassOI V hV A₁, isDominating_galClassOI V hV A₁ hW p hp hpm hR,
    isRigid_galClassOI V hV A₁⟩

end Mid

section Stage

variable {K : Type u} [Field K] [CharZero K] {O : ValuationSubring K} [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [PerfectField (IsLocalRing.ResidueField O)]
  {R : Type u} [CommRing R] [Algebra K R] [Algebra.Smooth K R] [IsDomain R]
  {A : Type u} [Group A] [MulSemiringAction A R] [SMulCommClass A K R] [Finite A]
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω]
  (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O)
  (hp : ∃ p : ℕ, p.Prime ∧ (p : O) ∈ IsLocalRing.maximalIdeal O) (hR : ringKrullDim R = 1)

variable (O R A Ω) in
/-- **The orbifold Galois objects with an open-immersion model map.** -/
abbrev galOI : ObjectProperty (TempObj O R A) := galClassOI O R A Ω OrbGal.Unit₁.{u}

include hp hR in
/-- **(gal), (dom), (rig) for `galOI`, unconditionally.** -/
theorem galoisLimitData_galOI :
    IsGaloisClass (tempFibre O R A V hV) (galOI O R A Ω) ∧
      IsDominating (tempFibre O R A V hV) (galOI O R A Ω) ∧
      IsRigid (tempFibre O R A V hV) (galOI O R A Ω) :=
  haveI := Algebra.FiniteType.isNoetherianRing K R
  galoisLimitDataOI V hV OrbGal.Unit₁ (SemistableReduction.Statement.strongComponentASOI_of
    SemistableReduction.Statement.zariskiConnected) hp.choose hp.choose_spec.1
    hp.choose_spec.2 hR

end Stage

end

end TemperedFundamentalGroups
