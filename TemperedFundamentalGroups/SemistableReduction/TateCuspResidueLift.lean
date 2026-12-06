/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import TemperedFundamentalGroups.SemistableReduction.TateCuspCovering
import TemperedFundamentalGroups.SemistableReduction.TateCuspChartBaseChange
import TemperedFundamentalGroups.SemistableReduction.KummerBaseChangeTransport
import TemperedFundamentalGroups.SemistableReduction.ResidueLift

/-!
# The residue facts on the cusp chart after an unramified base change (S5.7 (c), debt R1)

* `TateTwoChart.baseChangeT0'`, `TateTwoChart.baseChangeRc'`: the charts `T0`, `Rc = T0[1/(1 + h)]`
  commute with base change `O → O'`, with the parameter `π` sent to a given `π' = π` in `O'` (so
  that `π' = ε' ϖ'ᵐ` can be written in the form required by `TateS6.Cov` over `O'`);
  `TateTwoChart.mapRc : Rc → Rc'` and its values on `sC`, `z`, `O`.
* `TateCuspCov.Pts`: the points of `h̄ = 0` on the special fibre of the cusp chart; finitely many
  (`finite_pts`, since `R̄/(s̄)` is Artinian), all maximal among primes containing `J` and `s`
  (`isMaximal_of_pts`).
* **`TateCuspCov.exists_cuspNbhdRational_baseChange`**: if the normalisation `B` (finite over
  `Rc`) is tamely Kummer at the cusp points and `k` is perfect, there are finitely many finite
  separable `Fᵢ/k` (the residue fields of the chosen neighbourhoods at the cusp points and of `B`
  at the points over `h̄ = 0`) such that for every `O → O'` with `𝔪_O O'` the only prime above it
  and every surjection `θ' : O' → k'` over `θ` onto a normal `k'/k` receiving the `Fᵢ`,
  `O' ⊗_O B` satisfies `CuspNbhdRes θ'` (hence `CuspNbhdRational θ'`) over the cusp chart `Rc'`
  of `O'`.
-/

universe u

open Polynomial TensorProduct

namespace SemistableReduction

namespace TateTwoChart

noncomputable section

variable {O : Type u} [CommRing O] (π b₄ t κ : O) (O' : Type u) [CommRing O'] [Algebra O O']
  (π' : O') (hπ : algebraMap O O' π = π')

/-- **`T0` commutes with base change**, with the parameter `π` mapped to a given `π'`. -/
def baseChangeT0' : O' ⊗[O] T0 π b₄ t κ ≃ₐ[O']
    T0 π' (algebraMap O O' b₄) (algebraMap O O' t) (algebraMap O O' κ) :=
  (adjoinRootBaseChange O' (G0 π b₄ t κ)).trans
    (AdjoinRoot.mapAlgEquiv AlgEquiv.refl _ _
      ⟨1, by rw [Units.val_one, mul_one, ← hπ, ← map_G0_baseChange]; exact Polynomial.map_id⟩)

@[simp] lemma baseChangeT0'_root :
    baseChangeT0' π b₄ t κ O' π' hπ (1 ⊗ₜ AdjoinRoot.root _) = AdjoinRoot.root _ := by
  rw [baseChangeT0', AlgEquiv.trans_apply, adjoinRootBaseChange_root, AdjoinRoot.coe_mapAlgEquiv,
    AdjoinRoot.map_root]

@[simp] lemma baseChangeT0'_of (a : O[X]) :
    baseChangeT0' π b₄ t κ O' π' hπ (1 ⊗ₜ AdjoinRoot.of _ a) =
      AdjoinRoot.of _ (a.map (algebraMap O O')) := by
  rw [baseChangeT0', AlgEquiv.trans_apply, adjoinRootBaseChange_of, AdjoinRoot.coe_mapAlgEquiv,
    AdjoinRoot.map_of]
  rfl

/-- **The cusp chart `Rc = T0[1/(1 + h)]` commutes with base change**, with `π ↦ π'`. -/
def baseChangeRc' : O' ⊗[O] RcT π b₄ t κ ≃ₐ[O']
    RcT π' (algebraMap O O' b₄) (algebraMap O O' t) (algebraMap O O' κ) :=
  (IsLocalization.Away.tensorProductEquivTMulRight O O' (TateGlue0.c0 π b₄ t κ)
      (CuspTower.Rc (T0 π b₄ t κ) (TateGlue0.c0 π b₄ t κ))).trans
    (IsLocalization.algEquivOfAlgEquiv (M := Submonoid.powers ((1 : O') ⊗ₜ TateGlue0.c0 π b₄ t κ))
      (T := Submonoid.powers (TateGlue0.c0 π' (algebraMap O O' b₄)
        (algebraMap O O' t) (algebraMap O O' κ))) (Localization.Away _) (CuspTower.Rc _ _)
      (baseChangeT0' π b₄ t κ O' π' hπ)
      (by
        rw [Submonoid.map_powers]
        congr 1
        simp [TateGlue0.c0, h0, TensorProduct.tmul_add, Algebra.TensorProduct.one_def]))

/-- `Rc → Rc'`. -/
abbrev mapRc : RcT π b₄ t κ →+* RcT π' (algebraMap O O' b₄) (algebraMap O O' t)
    (algebraMap O O' κ) :=
  (baseChangeRc' π b₄ t κ O' π' hπ).toRingHom.comp
    (Algebra.TensorProduct.includeRight : RcT π b₄ t κ →ₐ[O] O' ⊗[O] RcT π b₄ t κ).toRingHom

lemma mapRc_apply (x : RcT π b₄ t κ) :
    mapRc π b₄ t κ O' π' hπ x = baseChangeRc' π b₄ t κ O' π' hπ (1 ⊗ₜ x) := rfl

lemma mapRc_algebraMap_T0 (x : T0 π b₄ t κ) :
    mapRc π b₄ t κ O' π' hπ (algebraMap _ _ x) =
      algebraMap _ _ (baseChangeT0' π b₄ t κ O' π' hπ (1 ⊗ₜ x)) := by
  change baseChangeRc' π b₄ t κ O' π' hπ (1 ⊗ₜ algebraMap _ _ x) = _
  rw [baseChangeRc', AlgEquiv.trans_apply, IsLocalization.Away.tensorProductEquivTMulRight_tmul,
    IsLocalization.algEquivOfAlgEquiv_eq]

lemma mapRc_sC : mapRc π b₄ t κ O' π' hπ
    (CuspTower.sC (T0 π b₄ t κ) (TateGlue0.c0 π b₄ t κ) (h0 π b₄ t κ)) =
      CuspTower.sC _ (TateGlue0.c0 π' (algebraMap O O' b₄) (algebraMap O O' t)
        (algebraMap O O' κ)) (h0 _ _ _ _) := by
  rw [CuspTower.sC, mapRc_algebraMap_T0, h0, baseChangeT0'_of, Polynomial.map_X]

lemma mapRc_z0 : mapRc π b₄ t κ O' π' hπ (algebraMap _ _ (z0 π b₄ t κ)) =
    algebraMap _ _ (z0 π' (algebraMap O O' b₄) (algebraMap O O' t) (algebraMap O O' κ)) := by
  rw [mapRc_algebraMap_T0, z0, baseChangeT0'_root]

lemma mapRc_algebraMap (a : O) :
    mapRc π b₄ t κ O' π' hπ (algebraMap O _ a) = algebraMap O' _ (algebraMap O O' a) := by
  change baseChangeRc' π b₄ t κ O' π' hπ (1 ⊗ₜ algebraMap O _ a) = _
  rw [KummerBaseChange.one_tmul_algebraMap]
  have h : (algebraMap O O' a) ⊗ₜ[O] (1 : RcT π b₄ t κ) =
      algebraMap O' (O' ⊗[O] RcT π b₄ t κ) (algebraMap O O' a) := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [h, AlgEquiv.commutes]

end

end TateTwoChart

/-- Rewriting the coordinate and the point of `Cusp.IsCuspNormAtRes` (a generic lemma, so that no
heavy types are unified at the use site). -/
lemma Cusp.IsCuspNormAtRes.congr {O N B : Type u} [CommRing O] [CommRing N] [CommRing B]
    [Algebra N B] [Algebra O N] {e : ℕ} {s s' : N} {𝔪 𝔪' : Ideal N}
    (h : Cusp.IsCuspNormAtRes O e s B 𝔪) (hs : s = s') (h𝔪 : 𝔪 = 𝔪') :
    Cusp.IsCuspNormAtRes O e s' B 𝔪' := by
  subst hs h𝔪
  exact h

/-- `Cusp.IsCuspNormAtRes` depends on the `N`-algebra structure of `B` only through its structure
map. -/
lemma Cusp.IsCuspNormAtRes.of_algebra_eq {O N B : Type u} [CommRing O] [CommRing N] [CommRing B]
    [Algebra O N] {e : ℕ} {s : N} {𝔪 : Ideal N} (i₁ i₂ : Algebra N B)
    (h : ∀ x, @algebraMap N B _ _ i₁ x = @algebraMap N B _ _ i₂ x)
    (hB : @Cusp.IsCuspNormAtRes O _ e N _ s B _ i₁ _ 𝔪) :
    @Cusp.IsCuspNormAtRes O _ e N _ s B _ i₂ _ 𝔪 := by
  obtain rfl := Algebra.algebra_ext i₁ i₂ h
  exact hB

/-- Residue fields of `B/IB` over `R/I` are reached from `R/I` once they are reached from a ring
`O'` mapping compatibly to `R` and `B`. -/
lemma surjective_quotient_of_surjective_comp {O' R B : Type*} [CommRing O'] [CommRing R]
    [CommRing B] [Algebra O' R] [Algebra R B] [Algebra O' B] (I : Ideal R)
    (P : Ideal (B ⧸ I.map (algebraMap R B)))
    (hA : ∀ a : O', algebraMap R B (algebraMap O' R a) = algebraMap O' B a)
    (h : Function.Surjective (((Ideal.Quotient.mk P).comp
      (Ideal.Quotient.mk (I.map (algebraMap R B)))).comp (algebraMap O' B))) :
    Function.Surjective ((Ideal.Quotient.mk P).comp (algebraMap (R ⧸ I)
      (B ⧸ I.map (algebraMap R B)))) := by
  intro w
  obtain ⟨a, rfl⟩ := h w
  refine ⟨Ideal.Quotient.mk I (algebraMap O' R a), ?_⟩
  rw [RingHom.comp_apply, Ideal.Quotient.algebraMap_quotient_map_quotient, hA]
  rfl

namespace TateCuspCov

open TateTwoChart KummerBaseChange
open AdmissibleLift (J)
open FormalKummer (Cs Rs sIdeal)

noncomputable section

variable {O : Type u} [CommRing O] {k : Type u} [Field k] {θ : O →+* k} {π b₄ t κ : O}

variable (θ π b₄ t κ) in
/-- `Rc → R̄/(s̄)`. -/
abbrev toSC : RcT π b₄ t κ →+* SC θ π b₄ t κ :=
  (Ideal.Quotient.mk _).comp (Ideal.Quotient.mk (J θ (R := RcT π b₄ t κ)))

lemma toSC_surjective : Function.Surjective (toSC θ π b₄ t κ) :=
  Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective

lemma ker_toSC_le {𝔪 : Ideal (RcT π b₄ t κ)} (hJ : J θ (R := RcT π b₄ t κ) ≤ 𝔪)
    (hs : CuspTower.sC (T0 π b₄ t κ) (TateGlue0.c0 π b₄ t κ) (h0 π b₄ t κ) ∈ 𝔪) :
    RingHom.ker (toSC θ π b₄ t κ) ≤ 𝔪 := by
  intro x hx
  rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton'] at hx
  obtain ⟨c, hc⟩ := hx
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  have h : x - c * CuspTower.sC (T0 π b₄ t κ) (TateGlue0.c0 π b₄ t κ) (h0 π b₄ t κ) ∈
      J θ (R := RcT π b₄ t κ) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, ← hc]
    exact sub_self _
  rw [show x = (x - c * CuspTower.sC (T0 π b₄ t κ) (TateGlue0.c0 π b₄ t κ) (h0 π b₄ t κ)) +
    c * CuspTower.sC (T0 π b₄ t κ) (TateGlue0.c0 π b₄ t κ) (h0 π b₄ t κ) by ring]
  exact add_mem (hJ h) (Ideal.mul_mem_left _ _ hs)

/-- **A prime of the cusp chart containing `J` and `s` is maximal** (`R̄/(s̄)` is Artinian). -/
lemma isMaximal_of_pts (hθ : Function.Surjective θ) {𝔪 : Ideal (RcT π b₄ t κ)} [𝔪.IsPrime]
    (hJ : J θ (R := RcT π b₄ t κ) ≤ 𝔪)
    (hs : CuspTower.sC (T0 π b₄ t κ) (TateGlue0.c0 π b₄ t κ) (h0 π b₄ t κ) ∈ 𝔪) :
    𝔪.IsMaximal := by
  haveI := isArtinianRing_cusp θ π b₄ t κ hθ
  haveI := Ideal.map_isPrime_of_surjective toSC_surjective (ker_toSC_le hJ hs)
  haveI := IsArtinianRing.isMaximal_of_isPrime (𝔪.map (toSC θ π b₄ t κ))
  rw [← sup_eq_left.2 (ker_toSC_le hJ hs), ← Ideal.comap_map_of_surjective' _ toSC_surjective]
  exact Ideal.comap_isMaximal_of_surjective _ toSC_surjective

variable (θ π b₄ t κ) in
/-- The points of `h̄ = 0` on the special fibre of the cusp chart. -/
def Pts : Type u :=
  {𝔪 : Ideal (RcT π b₄ t κ) // 𝔪.IsMaximal ∧ J θ (R := RcT π b₄ t κ) ≤ 𝔪 ∧
    CuspTower.sC (T0 π b₄ t κ) (TateGlue0.c0 π b₄ t κ) (h0 π b₄ t κ) ∈ 𝔪}

/-- **There are finitely many points of `h̄ = 0`.** -/
lemma finite_pts (hθ : Function.Surjective θ) : Finite (Pts θ π b₄ t κ) := by
  haveI := isArtinianRing_cusp θ π b₄ t κ hθ
  refine Finite.of_injective (fun x : Pts θ π b₄ t κ ↦ (⟨x.1.map (toSC θ π b₄ t κ),
    haveI := x.2.1.isPrime
    Ideal.map_isPrime_of_surjective toSC_surjective (ker_toSC_le x.2.2.1 x.2.2.2)⟩ :
      PrimeSpectrum (SC θ π b₄ t κ))) fun x y h ↦ Subtype.ext ?_
  have h' := congrArg (Ideal.comap (toSC θ π b₄ t κ)) (congrArg PrimeSpectrum.asIdeal h)
  simp only [Ideal.comap_map_of_surjective' _ toSC_surjective] at h'
  rwa [sup_eq_left.2 (ker_toSC_le x.2.2.1 x.2.2.2),
    sup_eq_left.2 (ker_toSC_le y.2.2.1 y.2.2.2)] at h'

/-- **The residue facts on the cusp chart, unconditionally**: at every point `𝔪` of `h̄ = 0`, if
`z ∈ 𝔪` then `B` is tamely Kummer over an étale neighbourhood with trivial residue field extension
(`IsCuspNormAtRes`), and if `z ∉ 𝔪` the residue fields of `C = B/JB` over `𝔪` are that of `𝔪`.
It implies `CuspNbhdRational` and passes to direct factors. -/
def CuspNbhdRes {O : Type u} [CommRing O] {k : Type u} [Field k] (θ : O →+* k)
    (π b₄ t κ : O) (e : ℕ) (B : Type u) [CommRing B] [Algebra (RcT π b₄ t κ) B] : Prop :=
  ∀ (𝔪 : Ideal (RcT π b₄ t κ)) [𝔪.IsMaximal], J θ (R := RcT π b₄ t κ) ≤ 𝔪 →
    CuspTower.sC (T0 π b₄ t κ) (TateGlue0.c0 π b₄ t κ) (h0 π b₄ t κ) ∈ 𝔪 →
    (algebraMap (T0 π b₄ t κ) (RcT π b₄ t κ) (z0 π b₄ t κ) ∈ 𝔪 →
        Cusp.IsCuspNormAtRes O e
          (CuspTower.sC (T0 π b₄ t κ) (TateGlue0.c0 π b₄ t κ) (h0 π b₄ t κ)) B 𝔪) ∧
      (algebraMap (T0 π b₄ t κ) (RcT π b₄ t κ) (z0 π b₄ t κ) ∉ 𝔪 →
        ∀ P : Ideal (Cs θ (RcT π b₄ t κ) B), P.IsPrime →
          P.comap (algebraMap (Rs θ (RcT π b₄ t κ)) (Cs θ (RcT π b₄ t κ) B)) =
              sIdeal (θ := θ) 𝔪 →
            Function.Surjective ((Ideal.Quotient.mk P).comp
              (algebraMap (Rs θ (RcT π b₄ t κ)) (Cs θ (RcT π b₄ t κ) B))))

lemma CuspNbhdRes.cuspNbhdRational {O : Type u} [CommRing O] {k : Type u} [Field k]
    {θ : O →+* k} {π b₄ t κ : O} {e : ℕ} {B : Type u} [CommRing B] [Algebra (RcT π b₄ t κ) B]
    (h : CuspNbhdRes θ π b₄ t κ e B) : CuspNbhdRational θ π b₄ t κ e B := fun 𝔪 _ hJ hs ↦
  ⟨fun hz _ ↦ (h 𝔪 hJ hs).1 hz, (h 𝔪 hJ hs).2⟩

/-- **The residue facts on the cusp chart after an unramified base change** (S5.7 (c), debt R1,
cusp half). -/
theorem exists_cuspNbhdRational_baseChange [PerfectField k] (hθ : Function.Surjective θ)
    (hπ0 : θ π = 0) {b₆ : O} (hκ : κ * (t ^ 2 - b₆) = 1) {r : O} (hr : θ r ^ 2 = θ b₆) (e : ℕ)
    (B : Type u) [CommRing B] [Algebra O B] [Algebra (RcT π b₄ t κ) B]
    [IsScalarTower O (RcT π b₄ t κ) B] [Module.Finite (RcT π b₄ t κ) B]
    (hC : ∀ (𝔪 : Ideal (RcT π b₄ t κ)) [𝔪.IsMaximal], J θ (R := RcT π b₄ t κ) ≤ 𝔪 →
      CuspTower.sC (T0 π b₄ t κ) (TateGlue0.c0 π b₄ t κ) (h0 π b₄ t κ) ∈ 𝔪 →
      algebraMap (T0 π b₄ t κ) (RcT π b₄ t κ) (z0 π b₄ t κ) ∈ 𝔪 →
      Cusp.IsCuspNormAt O e (CuspTower.sC (T0 π b₄ t κ) (TateGlue0.c0 π b₄ t κ) (h0 π b₄ t κ))
        B 𝔪) :
    ∃ (ι : Type u) (_ : Finite ι) (F : ι → Type u) (_ : ∀ i, Field (F i))
      (_ : ∀ i, Algebra k (F i)), (∀ i, FiniteDimensional k (F i)) ∧
      (∀ i, Algebra.IsSeparable k (F i)) ∧
      ∀ (O' : Type u) [CommRing O'] [Algebra O O'],
        (∀ Q : Ideal O', Q.IsPrime → (RingHom.ker θ).map (algebraMap O O') ≤ Q →
          Q = (RingHom.ker θ).map (algebraMap O O')) →
        ∀ {k' : Type u} [Field k'] [Algebra k k'] [Normal k k'] (θ' : O' →+* k'),
        Function.Surjective θ' → (∀ a : O, θ' (algebraMap O O' a) = algebraMap k k' (θ a)) →
        (∀ i, F i →ₐ[k] k') → ∀ (π' : O') (hπ : algebraMap O O' π = π')
        [Algebra (RcT π' (algebraMap O O' b₄) (algebraMap O O' t) (algebraMap O O' κ))
          (O' ⊗[O] B)],
        (∀ x, algebraMap (RcT π' (algebraMap O O' b₄) (algebraMap O O' t) (algebraMap O O' κ))
          (O' ⊗[O] B) x = baseChangeMap O O' (RcT π b₄ t κ) B
            ((baseChangeRc' π b₄ t κ O' π' hπ).symm x)) →
        CuspNbhdRes θ' π' (algebraMap O O' b₄) (algebraMap O O' t) (algebraMap O O' κ) e
          (O' ⊗[O] B) := by
  haveI : Finite (Pts θ π b₄ t κ) := finite_pts hθ
  have hres : ∀ x : Pts θ π b₄ t κ,
      Function.Surjective ((Ideal.Quotient.mk x.1).comp (algebraMap O (RcT π b₄ t κ))) :=
    fun x ↦ haveI := x.2.1; surjective_mk_comp_cusp hκ hπ0 hr x.1 x.2.2.1 x.2.2.2
  have hk : ∀ x : Pts θ π b₄ t κ, ∀ a : O, θ a = 0 → algebraMap O (RcT π b₄ t κ) a ∈ x.1 :=
    fun x a ha ↦ x.2.2.1 (Ideal.mem_map_of_mem _ (RingHom.mem_ker.2 ha))
  -- the cusp points: the chosen neighbourhoods
  let ιc := {x : Pts θ π b₄ t κ // algebraMap (T0 π b₄ t κ) (RcT π b₄ t κ) (z0 π b₄ t κ) ∈ x.1}
  have hC' : ∀ x : ιc, Cusp.IsCuspNormAt O e
      (CuspTower.sC (T0 π b₄ t κ) (TateGlue0.c0 π b₄ t κ) (h0 π b₄ t κ)) B x.1.1 :=
    fun x ↦ haveI := x.1.2.1; hC x.1.1 x.1.2.2.1 x.1.2.2.2 x.2
  choose N₁ i₁ i₂ i₃ 𝔫 i₄ h𝔫 hd using hC'
  have hκc := fun x : ιc ↦
    letI := i₁ x; letI := i₂ x; haveI := i₃ x; haveI := i₄ x; haveI := x.1.2.1
    EtaleResidue.exists_residueMap θ hθ x.1.1 (hres x.1) (hk x.1) (𝔫 x) (h𝔫 x)
  choose Fc fFc aFc hfinc hsepc ιcm hιc hcιc using hκc
  -- the points of `B` over `h̄ = 0`
  let ιe := Σ x : Pts θ π b₄ t κ, ↥(x.1.primesOver B)
  haveI : ∀ x : Pts θ π b₄ t κ, Finite ↥(x.1.primesOver B) := fun x ↦
    (Algebra.QuasiFinite.finite_primesOver (S := B) x.1).to_subtype
  have hκe := fun y : ιe ↦
    haveI := y.1.2.1; haveI := y.2.2.1
    EtaleResidue.exists_residueMap_of_finite θ hθ y.1.1 (hres y.1) (hk y.1) (N₁ := B) y.2.1
      y.2.2.2.over.symm
  choose Fe fFe aFe hfine hsepe ιem hιe hcιe using hκe
  refine ⟨ιc ⊕ ιe, inferInstance, Sum.elim Fc Fe,
    fun i ↦ Sum.rec (motive := fun i ↦ Field (Sum.elim Fc Fe i)) fFc fFe i,
    fun i ↦ Sum.rec (motive := fun i ↦ @Algebra k (Sum.elim Fc Fe i) _
      (Sum.rec (motive := fun i ↦ Field (Sum.elim Fc Fe i)) fFc fFe i).toSemiring) aFc aFe i,
    by rintro (x | y); exacts [hfinc x, hfine y],
    by rintro (x | y); exacts [hsepc x, hsepe y], ?_⟩
  intro O' _ _ hO' k' _ _ _ θ' hθ' hc σ π' hπ _ hinst 𝔪'' _ hJ'' hs''
  set eRc := baseChangeRc' π b₄ t κ O' π' hπ with heRc
  set 𝔪 := 𝔪''.comap (mapRc π b₄ t κ O' π' hπ) with h𝔪
  clear_value 𝔪
  have hJ : J θ (R := RcT π b₄ t κ) ≤ 𝔪 := by
    rw [AdmissibleLift.J, Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, h𝔪, Ideal.mem_comap, mapRc_algebraMap]
    exact hJ'' (Ideal.mem_map_of_mem _ (by rw [RingHom.mem_ker, hc, RingHom.mem_ker.1 ha,
      map_zero]))
  have hs : CuspTower.sC (T0 π b₄ t κ) (TateGlue0.c0 π b₄ t κ) (h0 π b₄ t κ) ∈ 𝔪 := by
    rw [h𝔪, Ideal.mem_comap, mapRc_sC]
    exact hs''
  haveI : 𝔪.IsPrime := by rw [h𝔪]; exact Ideal.comap_isPrime _ _
  haveI : 𝔪.IsMaximal := isMaximal_of_pts hθ hJ hs
  let x : Pts θ π b₄ t κ := ⟨𝔪, inferInstance, hJ, hs⟩
  -- the points of `O' ⊗ Rc` over `𝔪`
  have hk𝔪 : RingHom.ker θ ≤ 𝔪.comap (algebraMap O (RcT π b₄ t κ)) := fun a ha ↦
    Ideal.mem_comap.2 (hJ (Ideal.mem_map_of_mem _ ha))
  have hres𝔪 := surjective_mk_comp_cusp hκ hπ0 hr 𝔪 hJ hs
  have hP0 : (𝔪''.comap eRc.toRingHom).comap (Algebra.TensorProduct.includeRight :
      RcT π b₄ t κ →ₐ[O] O' ⊗[O] RcT π b₄ t κ).toRingHom = 𝔪 := h𝔪.symm
  haveI : (𝔪''.comap eRc.toRingHom).IsPrime := Ideal.comap_isPrime _ _
  have h2 := UnramifiedLift.eq_map_of_comap_eq (RingHom.ker θ) 𝔪 hk𝔪 hres𝔪 hO'
    (𝔪''.comap eRc.toRingHom) hP0
  have hpt : ∀ P : Ideal (O' ⊗[O] RcT π b₄ t κ), P.IsPrime →
      P.comap (Algebra.TensorProduct.includeRight :
        RcT π b₄ t κ →ₐ[O] O' ⊗[O] RcT π b₄ t κ).toRingHom = 𝔪 →
      P = 𝔪''.comap eRc.toRingHom := fun P _ hP ↦
    (UnramifiedLift.eq_map_of_comap_eq (RingHom.ker θ) 𝔪 hk𝔪 hres𝔪 hO' P hP).trans h2.symm
  refine ⟨fun hz'' ↦ ?_, fun _ P' _ hP'c ↦ ?_⟩
  · -- the cusp point
    have hzx : algebraMap (T0 π b₄ t κ) (RcT π b₄ t κ) (z0 π b₄ t κ) ∈ 𝔪 := by
      rw [h𝔪, Ideal.mem_comap, mapRc_z0]
      exact hz''
    let xc : ιc := ⟨x, hzx⟩
    letI := i₁ xc; letI := i₂ xc; haveI := i₃ xc; haveI := i₄ xc
    have σc : Fc xc →ₐ[k] k' := σ (.inl xc)
    letI := baseChangeAlgebra O O' (RcT π b₄ t κ) B
    obtain ⟨𝔪', h𝔪', hR⟩ := isCuspNormAtRes_baseChange (O' := O') (h𝔫 xc) (hd xc) θ' hθ'
      (σc.toRingHom.comp (ιcm xc))
      (by rw [← hιc xc]; exact RingHom.ker_comp_of_injective _ σc.injective)
      (fun a ↦ by
        rw [RingHom.comp_apply, hcιc xc a, hc a]
        exact σc.commutes (θ a))
    haveI : 𝔪'.IsPrime := by
      obtain ⟨_, _, _, _, 𝔫', _, h, -⟩ := hR
      rw [← h]
      exact Ideal.comap_isPrime _ _
    have hT := isCuspNormAtRes_of_baseEquiv eRc hR
    have h3 : 𝔪'.comap eRc.symm.toRingHom = 𝔪'' := by
      rw [hpt 𝔪' inferInstance h𝔪', Ideal.comap_comap]
      convert Ideal.comap_id 𝔪''
      exact RingHom.ext fun z ↦ eRc.apply_symm_apply z
    have hsC := (mapRc_apply π b₄ t κ O' π' hπ
      (CuspTower.sC (T0 π b₄ t κ) (TateGlue0.c0 π b₄ t κ) (h0 π b₄ t κ))).symm.trans
        (mapRc_sC π b₄ t κ O' π' hπ)
    exact (Cusp.IsCuspNormAtRes.of_algebra_eq _ _ (fun x ↦ (hinst x).symm) hT).congr hsC h3
  · -- the other points: residue fields of `O' ⊗ B`
    let g : O' ⊗[O] B →+* (Cs θ' (RcT π' (algebraMap O O' b₄) (algebraMap O O' t)
        (algebraMap O O' κ)) (O' ⊗[O] B)) ⧸ P' :=
      (Ideal.Quotient.mk P').comp (Ideal.Quotient.mk ((J θ' (R := RcT π' (algebraMap O O' b₄)
        (algebraMap O O' t) (algebraMap O O' κ))).map (algebraMap (RcT π' (algebraMap O O' b₄)
          (algebraMap O O' t) (algebraMap O O' κ)) (O' ⊗[O] B))))
    have hg : Function.Surjective g :=
      Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
    have hA : ∀ a : O', algebraMap (RcT π' (algebraMap O O' b₄) (algebraMap O O' t)
        (algebraMap O O' κ)) (O' ⊗[O] B) (algebraMap O' _ a) = a ⊗ₜ 1 := fun a ↦ by
      rw [hinst, AlgEquiv.commutes, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
    have hA' : ∀ a : O', algebraMap (RcT π' (algebraMap O O' b₄) (algebraMap O O' t)
        (algebraMap O O' κ)) (O' ⊗[O] B) (algebraMap O' _ a) = algebraMap O' (O' ⊗[O] B) a :=
      fun a ↦ (hA a).trans (by rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply])
    have hgdef : ∀ z, g z = Ideal.Quotient.mk P' (Ideal.Quotient.mk ((J θ' (R := RcT π'
        (algebraMap O O' b₄) (algebraMap O O' t) (algebraMap O O' κ))).map
          (algebraMap (RcT π' (algebraMap O O' b₄) (algebraMap O O' t) (algebraMap O O' κ))
            (O' ⊗[O] B))) z) := fun _ ↦ RingHom.comp_apply _ _ _
    have hker : ∀ a : O', θ' a = 0 → g (a ⊗ₜ 1) = 0 := fun a ha ↦ by
      have hJa : algebraMap O' (RcT π' (algebraMap O O' b₄) (algebraMap O O' t)
          (algebraMap O O' κ)) a ∈ J θ' (R := RcT π' (algebraMap O O' b₄) (algebraMap O O' t)
            (algebraMap O O' κ)) :=
        Ideal.mem_map_of_mem (algebraMap O' _) (RingHom.mem_ker.2 ha)
      have hm := Ideal.mem_map_of_mem (algebraMap (RcT π' (algebraMap O O' b₄)
        (algebraMap O O' t) (algebraMap O O' κ)) (O' ⊗[O] B)) hJa
      rw [← hA, hgdef, Ideal.Quotient.eq_zero_iff_mem.2 hm, map_zero]
    haveI : (RingHom.ker g).IsPrime := RingHom.ker_isPrime g
    set P₀ := (RingHom.ker g).comap
      (Algebra.TensorProduct.includeRight : B →ₐ[O] O' ⊗[O] B).toRingHom with hP₀def
    have hP₀ : P₀.comap (algebraMap (RcT π b₄ t κ) B) = 𝔪 := by
      ext w
      have h1 : (1 : O') ⊗ₜ[O] algebraMap (RcT π b₄ t κ) B w =
          algebraMap (RcT π' (algebraMap O O' b₄) (algebraMap O O' t) (algebraMap O O' κ))
            (O' ⊗[O] B) (mapRc π b₄ t κ O' π' hπ w) := by
        rw [hinst, mapRc_apply, ← heRc, AlgEquiv.symm_apply_apply, Algebra.TensorProduct.map_tmul]
        rfl
      rw [Ideal.mem_comap, hP₀def, Ideal.mem_comap, RingHom.mem_ker, h𝔪, Ideal.mem_comap]
      change g ((1 : O') ⊗ₜ[O] algebraMap (RcT π b₄ t κ) B w) = 0 ↔ _
      rw [h1]
      change Ideal.Quotient.mk P' (algebraMap (Rs θ' _) (Cs θ' _ (O' ⊗[O] B))
        (Ideal.Quotient.mk _ (mapRc π b₄ t κ O' π' hπ w))) = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hP'c, sIdeal,
        Ideal.mem_quotient_iff_mem hJ'']
    haveI : P₀.IsPrime := Ideal.comap_isPrime _ _
    let y : ιe := ⟨x, P₀, inferInstance, ⟨hP₀.symm⟩⟩
    have σe : Fe y →ₐ[k] k' := σ (.inr y)
    have hsurj := EtaleResidue.surjective_of_tensor_splits θ θ' hθ' hc g hg hker fun b ↦ by
      obtain ⟨p, hp⟩ := Polynomial.map_surjective θ hθ (minpoly k (ιem y b))
      refine ⟨p, hp ▸ minpoly.ne_zero (Algebra.IsIntegral.isIntegral _),
        hp ▸ EtaleResidue.splits_minpoly σe _, ?_⟩
      have hmem : ιem y (aeval b p) = 0 := by
        have hcomp : (ιem y).comp (algebraMap O B) = (algebraMap k (Fe y)).comp θ :=
          RingHom.ext fun a ↦ by
            rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply O (RcT π b₄ t κ) B, hcιe y a,
              RingHom.comp_apply]
        rw [aeval_def, hom_eval₂, hcomp, ← eval₂_map, hp, ← aeval_def]
        exact minpoly.aeval k _
      have h2 : aeval b p ∈ RingHom.ker (ιem y) := hmem
      rw [hιe y] at h2
      exact h2
    exact surjective_quotient_of_surjective_comp _ P' hA' hsurj

end

end TateCuspCov

end SemistableReduction
