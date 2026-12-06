/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Mathlib
import TemperedFundamentalGroups.SemistableReduction.UnramifiedLiftResidue

/-!
# Residue fields of the neighbourhoods and the unramified lift receiving them

S5.7 (c), the discharge of debt R1 over a finite unramified base change (MR12 c58). Generic
lemmas:

* `EtaleResidue.finite_isSeparable_residueField`, **`EtaleResidue.exists_residueMap`**: the
  residue field of a prime `𝔫` of an étale neighbourhood `N₁` of a residue-rational point
  `𝔪 ⊆ N` (`O → N/𝔪` onto, `θ : O ↠ k`) is a finite separable extension `κ/k`, with a map
  `ι : N₁ → κ` of kernel `𝔫` compatible with `θ`;
* `EtaleResidue.resEquiv` (`k ≅ N/𝔪`), **`EtaleResidue.exists_residueMap_of_finite`**: the same
  for a prime of a finite `N`-algebra over a perfect `k`;
* **`UnramifiedLift.exists_galois_embeddings`**: finitely many finite separable `κᵢ/k` embed into
  one finite Galois `E/k` (normal closure of their compositum in a separable closure);
* `EtaleResidue.splits_minpoly`: minimal polynomials of a field embedding into a normal `k'/k`
  split over `k'`;
* **`EtaleResidue.surjective_of_tensor_splits`**: for compatible `θ : O ↠ k`, `θ' : O' ↠ k'` and a
  surjection `g : O' ⊗_O B → D` onto a domain killing `ker θ'`, if every `b ∈ B` is killed by a
  lift of a nonzero polynomial over `k` splitting over `k'`, then `O' → D` is onto (the residue
  fields of `O' ⊗_O B` at points over split points are `k'`).
-/

universe u v

open Polynomial TensorProduct

namespace SemistableReduction

namespace EtaleResidue

/-- At a prime `𝔫` of an étale `N`-algebra over a maximal ideal `𝔪`, the residue field
extension `κ(𝔪) → κ(𝔫)` is finite and separable. -/
theorem finite_isSeparable_residueField {N N₁ : Type*} [CommRing N] [CommRing N₁] [Algebra N N₁]
    [Algebra.Etale N N₁] (𝔪 : Ideal N) [𝔪.IsMaximal] (𝔫 : Ideal N₁) [𝔫.IsPrime]
    [𝔫.LiesOver 𝔪] :
    letI := Localization.AtPrime.algebraOfLiesOver 𝔪 𝔫
    Module.Finite 𝔪.ResidueField 𝔫.ResidueField ∧
      Algebra.IsSeparable 𝔪.ResidueField 𝔫.ResidueField := by
  letI := Localization.AtPrime.algebraOfLiesOver 𝔪 𝔫
  haveI : Algebra.IsUnramifiedAt N 𝔫 := inferInstance
  exact ⟨inferInstance, inferInstance⟩


/-- **The residue field of an étale neighbourhood of a rational point** (S5.7 (c), step 1): if
`O → N/𝔪` is onto with kernel containing `ker θ` (`θ : O ↠ k`), `N₁` is étale over `N` and `𝔫` a
prime of `N₁` over `𝔪`, then there is a finite separable extension `κ/k` and `ι : N₁ → κ` with
kernel `𝔫`, compatible with `θ` on `O` (`κ = κ(𝔫)`). -/
theorem exists_residueMap {O : Type u} [CommRing O] {k : Type u} [Field k] (θ : O →+* k)
    (hθ : Function.Surjective θ) {N : Type u} [CommRing N] [Algebra O N] (𝔪 : Ideal N)
    [𝔪.IsMaximal] (hres : Function.Surjective ((Ideal.Quotient.mk 𝔪).comp (algebraMap O N)))
    (hker : ∀ a : O, θ a = 0 → algebraMap O N a ∈ 𝔪)
    {N₁ : Type u} [CommRing N₁] [Algebra N N₁] [Algebra.Etale N N₁] (𝔫 : Ideal N₁) [𝔫.IsPrime]
    (h𝔫 : 𝔫.comap (algebraMap N N₁) = 𝔪) :
    ∃ (κ : Type u) (_ : Field κ) (_ : Algebra k κ), FiniteDimensional k κ ∧
      Algebra.IsSeparable k κ ∧ ∃ ι : N₁ →+* κ, RingHom.ker ι = 𝔫 ∧
        ∀ a : O, ι (algebraMap N N₁ (algebraMap O N a)) = algebraMap k κ (θ a) := by
  haveI : 𝔫.LiesOver 𝔪 := ⟨h𝔫.symm⟩
  letI := Localization.AtPrime.algebraOfLiesOver 𝔪 𝔫
  obtain ⟨hfin, hsep⟩ := finite_isSeparable_residueField 𝔪 𝔫
  -- `k ≅ N/𝔪 ≅ κ(𝔪)`
  have hk : RingHom.ker θ ≤ RingHom.ker ((Ideal.Quotient.mk 𝔪).comp (algebraMap O N)) :=
    fun a ha ↦ by
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact hker a ha
  let ρ₀ : k →+* N ⧸ 𝔪 := (Ideal.Quotient.lift (RingHom.ker θ)
    ((Ideal.Quotient.mk 𝔪).comp (algebraMap O N)) hk).comp
      (RingHom.quotientKerEquivOfSurjective hθ).symm.toRingHom
  have hρ₀ : ∀ a : O, ρ₀ (θ a) = Ideal.Quotient.mk 𝔪 (algebraMap O N a) := fun a ↦ by
    simp only [ρ₀, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [show (RingHom.quotientKerEquivOfSurjective hθ).symm (θ a) =
      Ideal.Quotient.mk (RingHom.ker θ) a from
        (RingHom.quotientKerEquivOfSurjective hθ).symm_apply_eq.2 rfl]
    rfl
  let ρ : k →+* 𝔪.ResidueField := (algebraMap (N ⧸ 𝔪) 𝔪.ResidueField).comp ρ₀
  have hρ : Function.Bijective ρ := by
    refine ⟨ρ.injective, fun y ↦ ?_⟩
    obtain ⟨x, rfl⟩ := (Ideal.bijective_algebraMap_quotient_residueField 𝔪).2 y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a, ha⟩ := hres (Ideal.Quotient.mk 𝔪 x)
    exact ⟨θ a, by simp only [ρ, RingHom.comp_apply, hρ₀]; rw [← ha]; rfl⟩
  let eρ : k ≃+* 𝔪.ResidueField := RingEquiv.ofBijective ρ hρ
  letI : Algebra k 𝔫.ResidueField := ((algebraMap 𝔪.ResidueField 𝔫.ResidueField).comp ρ).toAlgebra
  have hcomp : (algebraMap k 𝔫.ResidueField).comp (eρ.symm : 𝔪.ResidueField →+* k) =
      algebraMap 𝔪.ResidueField 𝔫.ResidueField := by
    refine RingHom.ext fun y ↦ ?_
    change algebraMap 𝔪.ResidueField 𝔫.ResidueField (eρ (eρ.symm y)) = _
    rw [RingEquiv.apply_symm_apply]
  refine ⟨𝔫.ResidueField, inferInstance, inferInstance, ?_, ?_,
    algebraMap N₁ 𝔫.ResidueField, Ideal.ker_algebraMap_residueField 𝔫, fun a ↦ ?_⟩
  · exact Module.Finite.of_equiv_equiv eρ.symm (RingEquiv.refl _) hcomp
  · exact Algebra.IsSeparable.of_equiv_equiv eρ.symm (RingEquiv.refl _) hcomp
  · change _ = algebraMap 𝔪.ResidueField 𝔫.ResidueField
      (algebraMap (N ⧸ 𝔪) 𝔪.ResidueField (ρ₀ (θ a)))
    rw [hρ₀, Ideal.algebraMap_quotient_residueField_mk]
    exact (Ideal.ResidueField.map_algebraMap 𝔪 𝔫 (algebraMap N N₁) h𝔫.symm _).symm


/-- `k ≅ N/𝔪` for a residue-rational point `𝔪` (`O → N/𝔪` onto, kernel containing `ker θ`). -/
noncomputable def resEquiv {O : Type u} [CommRing O] {k : Type u} [Field k] (θ : O →+* k)
    (hθ : Function.Surjective θ) {N : Type u} [CommRing N] [Algebra O N] (𝔪 : Ideal N)
    [𝔪.IsMaximal] (hres : Function.Surjective ((Ideal.Quotient.mk 𝔪).comp (algebraMap O N)))
    (hker : ∀ a : O, θ a = 0 → algebraMap O N a ∈ 𝔪) : k ≃+* N ⧸ 𝔪 :=
  RingEquiv.ofBijective ((Ideal.Quotient.lift (RingHom.ker θ)
    ((Ideal.Quotient.mk 𝔪).comp (algebraMap O N)) fun a ha ↦ by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact hker a ha).comp
      (RingHom.quotientKerEquivOfSurjective hθ).symm.toRingHom)
    ⟨RingHom.injective _, fun y ↦ by
      obtain ⟨a, ha⟩ := hres y
      refine ⟨θ a, ?_⟩
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      rw [show (RingHom.quotientKerEquivOfSurjective hθ).symm (θ a) =
        Ideal.Quotient.mk (RingHom.ker θ) a from
          (RingHom.quotientKerEquivOfSurjective hθ).symm_apply_eq.2 rfl]
      exact ha⟩

lemma resEquiv_apply {O : Type u} [CommRing O] {k : Type u} [Field k] (θ : O →+* k)
    (hθ : Function.Surjective θ) {N : Type u} [CommRing N] [Algebra O N] (𝔪 : Ideal N)
    [𝔪.IsMaximal] (hres : Function.Surjective ((Ideal.Quotient.mk 𝔪).comp (algebraMap O N)))
    (hker : ∀ a : O, θ a = 0 → algebraMap O N a ∈ 𝔪) (a : O) :
    resEquiv θ hθ 𝔪 hres hker (θ a) = Ideal.Quotient.mk 𝔪 (algebraMap O N a) := by
  simp only [resEquiv, RingEquiv.ofBijective_apply, RingHom.comp_apply,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  rw [show (RingHom.quotientKerEquivOfSurjective hθ).symm (θ a) =
    Ideal.Quotient.mk (RingHom.ker θ) a from
      (RingHom.quotientKerEquivOfSurjective hθ).symm_apply_eq.2 rfl]
  rfl

/-- **The residue field of a finite algebra over a rational point** (S5.7 (c), the étale points
of the cusp chart): if `O → N/𝔪` is onto with kernel containing `ker θ`, `N₁` is finite over `N`,
`𝔫` a prime of `N₁` over `𝔪` and `k` is perfect, there is a finite separable `κ/k` and
`ι : N₁ → κ` with kernel `𝔫`, compatible with `θ` (`κ = N₁/𝔫`). -/
theorem exists_residueMap_of_finite {O : Type u} [CommRing O] {k : Type u} [Field k]
    [PerfectField k] (θ : O →+* k) (hθ : Function.Surjective θ) {N : Type u} [CommRing N]
    [Algebra O N] (𝔪 : Ideal N) [𝔪.IsMaximal]
    (hres : Function.Surjective ((Ideal.Quotient.mk 𝔪).comp (algebraMap O N)))
    (hker : ∀ a : O, θ a = 0 → algebraMap O N a ∈ 𝔪)
    {N₁ : Type u} [CommRing N₁] [Algebra N N₁] [Module.Finite N N₁] (𝔫 : Ideal N₁) [𝔫.IsPrime]
    (h𝔫 : 𝔫.comap (algebraMap N N₁) = 𝔪) :
    ∃ (κ : Type u) (_ : Field κ) (_ : Algebra k κ), FiniteDimensional k κ ∧
      Algebra.IsSeparable k κ ∧ ∃ ι : N₁ →+* κ, RingHom.ker ι = 𝔫 ∧
        ∀ a : O, ι (algebraMap N N₁ (algebraMap O N a)) = algebraMap k κ (θ a) := by
  have h𝔫m : (𝔫.comap (algebraMap N N₁)).IsMaximal := by rw [h𝔫]; infer_instance
  haveI : 𝔫.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap 𝔫 h𝔫m
  letI := Ideal.Quotient.field 𝔫
  letI : Algebra (N ⧸ 𝔪) (N₁ ⧸ 𝔫) := Ideal.Quotient.algebraQuotientOfLEComap h𝔫.ge
  haveI : IsScalarTower N (N ⧸ 𝔪) (N₁ ⧸ 𝔫) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  haveI : Module.Finite N (N₁ ⧸ 𝔫) := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ N 𝔫).toLinearMap Ideal.Quotient.mk_surjective
  haveI : Module.Finite (N ⧸ 𝔪) (N₁ ⧸ 𝔫) := Module.Finite.of_restrictScalars_finite N _ _
  set e := resEquiv θ hθ 𝔪 hres hker
  letI : Algebra k (N₁ ⧸ 𝔫) := ((algebraMap (N ⧸ 𝔪) (N₁ ⧸ 𝔫)).comp e.toRingHom).toAlgebra
  have hcomp : (algebraMap k (N₁ ⧸ 𝔫)).comp (e.symm : N ⧸ 𝔪 →+* k) =
      algebraMap (N ⧸ 𝔪) (N₁ ⧸ 𝔫) := by
    refine RingHom.ext fun y ↦ ?_
    change algebraMap (N ⧸ 𝔪) (N₁ ⧸ 𝔫) (e (e.symm y)) = _
    rw [RingEquiv.apply_symm_apply]
  haveI hfin : FiniteDimensional k (N₁ ⧸ 𝔫) :=
    Module.Finite.of_equiv_equiv e.symm (RingEquiv.refl _) hcomp
  refine ⟨N₁ ⧸ 𝔫, inferInstance, inferInstance, hfin, inferInstance,
    Ideal.Quotient.mk 𝔫, Ideal.mk_ker, fun a ↦ ?_⟩
  change _ = algebraMap (N ⧸ 𝔪) (N₁ ⧸ 𝔫) (e (θ a))
  rw [resEquiv_apply]
  rfl


/-- An element of a domain that is a root of a polynomial splitting over the image of a field
lies in that image. -/
lemma mem_range_of_eval_map_eq_zero {k k' D : Type*} [Field k] [Field k'] [Algebra k k']
    [CommRing D] [IsDomain D] (φ : k' →+* D) {p : k[X]} (hp : p ≠ 0)
    (hs : (p.map (algebraMap k k')).Splits) {x : D}
    (hx : (p.map (φ.comp (algebraMap k k'))).eval x = 0) : x ∈ φ.range := by
  have hx' : ((p.map (algebraMap k k')).map φ).IsRoot x := by
    rw [Polynomial.map_map]
    exact hx
  exact hs.mem_range_of_isRoot (Polynomial.map_ne_zero hp) hx'

/-- **Residue fields of a base change `O' ⊗_O B` at points over split points** (S5.7 (c), the
étale points of the cusp chart): let `θ : O ↠ k`, `θ' : O' ↠ k'` be compatible surjections onto
fields, `g : O' ⊗_O B → D` a surjection onto a domain killing `ker θ'`. If every `b ∈ B` is
killed (through `g`) by a lift `p ∈ O[X]` of a nonzero polynomial over `k` that splits over `k'`,
then `O' → D` is surjective. -/
theorem surjective_of_tensor_splits {O O' B k k' D : Type*} [CommRing O] [CommRing O']
    [CommRing B] [Algebra O O'] [Algebra O B] [Field k] [Field k'] [Algebra k k'] [CommRing D]
    [IsDomain D] (θ : O →+* k) (θ' : O' →+* k') (hθ' : Function.Surjective θ')
    (hc : ∀ a : O, θ' (algebraMap O O' a) = algebraMap k k' (θ a))
    (g : O' ⊗[O] B →+* D) (hg : Function.Surjective g)
    (hker : ∀ a : O', θ' a = 0 → g (a ⊗ₜ 1) = 0)
    (hb : ∀ b : B, ∃ p : O[X], p.map θ ≠ 0 ∧ ((p.map θ).map (algebraMap k k')).Splits ∧
      g (1 ⊗ₜ aeval b p) = 0) :
    Function.Surjective (g.comp (algebraMap O' (O' ⊗[O] B))) := by
  set χ : O' →+* D := g.comp (algebraMap O' (O' ⊗[O] B)) with hχ
  have hχa : ∀ a : O', χ a = g (a ⊗ₜ 1) := fun _ ↦ rfl
  -- `χ` factors through `k'`
  have hk : RingHom.ker θ' ≤ RingHom.ker χ := fun a ha ↦ by
    rw [RingHom.mem_ker, hχa]
    exact hker a ha
  let χb : k' →+* D := (Ideal.Quotient.lift _ χ hk).comp
    (RingHom.quotientKerEquivOfSurjective hθ').symm.toRingHom
  have hχb : ∀ a : O', χb (θ' a) = χ a := fun a ↦ by
    simp only [χb, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [show (RingHom.quotientKerEquivOfSurjective hθ').symm (θ' a) =
      Ideal.Quotient.mk (RingHom.ker θ') a from
        (RingHom.quotientKerEquivOfSurjective hθ').symm_apply_eq.2 rfl]
    rfl
  have hrange : χb.range ≤ χ.range := by
    rintro _ ⟨c, rfl⟩
    obtain ⟨a, rfl⟩ := hθ' c
    exact ⟨a, (hχb a).symm⟩
  -- the images of `B` lie in the image of `O'`
  have hO : ∀ a : O, g (1 ⊗ₜ algebraMap O B a) = χb (algebraMap k k' (θ a)) := fun a ↦ by
    rw [← hc, hχb, hχa]
    congr 1
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']
  have hψc : (g.comp (Algebra.TensorProduct.includeRight : B →ₐ[O] O' ⊗[O] B).toRingHom).comp
      (algebraMap O B) = (χb.comp (algebraMap k k')).comp θ := RingHom.ext hO
  have hψ : ∀ b : B, g (1 ⊗ₜ b) ∈ χ.range := fun b ↦ by
    obtain ⟨p, hp, hs, hpb⟩ := hb b
    refine hrange (mem_range_of_eval_map_eq_zero χb hp hs ?_)
    rw [Polynomial.map_map, eval_map, ← hψc, ← hpb, aeval_def]
    exact (hom_eval₂ p (algebraMap O B)
      (g.comp (Algebra.TensorProduct.includeRight : B →ₐ[O] O' ⊗[O] B).toRingHom) b).symm
  intro d
  obtain ⟨x, rfl⟩ := hg d
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
  | tmul a b =>
    obtain ⟨a', ha'⟩ := hψ b
    refine ⟨a * a', ?_⟩
    rw [map_mul, ha', hχa, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩

/-- For a finite extension `κ/k` embedding into a normal `k'/k`, the minimal polynomial of each
element of `κ` splits over `k'`. -/
lemma splits_minpoly {k k' κ : Type*} [Field k] [Field k'] [Algebra k k'] [Normal k k'] [Field κ]
    [Algebra k κ] [FiniteDimensional k κ] (σ : κ →ₐ[k] k') (x : κ) :
    ((minpoly k x).map (algebraMap k k')).Splits := by
  rw [← minpoly.algHom_eq σ σ.injective x]
  exact Normal.splits inferInstance (σ x)

end EtaleResidue

namespace UnramifiedLift

/-- **Finitely many finite separable extensions embed into one finite Galois extension** (the
normal closure, in a separable closure, of the compositum of their images). -/
theorem exists_galois_embeddings {k : Type u} [Field k] {ι : Type*} [Finite ι] (κ : ι → Type v)
    [∀ i, Field (κ i)] [∀ i, Algebra k (κ i)] [∀ i, FiniteDimensional k (κ i)]
    [∀ i, Algebra.IsSeparable k (κ i)] :
    ∃ E : IntermediateField k (SeparableClosure k), FiniteDimensional k E ∧
      IsGalois k E ∧ ∀ i, Nonempty (κ i →ₐ[k] E) := by
  let e : ∀ i, κ i →ₐ[k] SeparableClosure k := fun i ↦ IsSepClosed.lift
  haveI : ∀ i, FiniteDimensional k (e i).fieldRange := fun i ↦
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField (e i)).toLinearEquiv
  set E₀ : IntermediateField k (SeparableClosure k) := ⨆ i, (e i).fieldRange
  haveI : FiniteDimensional k E₀ := inferInstance
  refine ⟨IntermediateField.normalClosure k E₀ (SeparableClosure k), inferInstance,
    IsGalois.normalClosure k E₀ (SeparableClosure k), fun i ↦ ⟨?_⟩⟩
  exact (IntermediateField.inclusion ((le_iSup (fun i ↦ (e i).fieldRange) i).trans
    (IntermediateField.le_normalClosure E₀))).comp (AlgEquiv.ofInjectiveField (e i)).toAlgHom

end UnramifiedLift

end SemistableReduction
