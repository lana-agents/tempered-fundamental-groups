/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import TemperedFundamentalGroups.SemistableReduction.TateNodeChartBaseChange
import TemperedFundamentalGroups.SemistableReduction.TateNodeKummer
import TemperedFundamentalGroups.SemistableReduction.KummerBaseChangeTransport
import TemperedFundamentalGroups.SemistableReduction.ResidueLift

/-!
# The residue facts at the nodes after an unramified base change (S5.7 (c), debt R1)

* `TateTwoChartNode.mapNR : NR → NR'` (`O' ⊗_O NR ≅ NR'`, `baseChangeNR`) and its values on
  `u`, `v`, `S`, `O` (`mapNR_uR`, …); `baseChangeQ_root`, `baseChangeNR_algebraMap`;
* **`TateTwoChartNode.comap_nodeIdeal_mapNR`**: the node `j` over `O'` lies over the node `j` over
  `O` (for `θ' : O' → k'` compatible with `θ`);
* **`TateTwoChartNode.exists_nodeNbhdRational_baseChange`**: if the normalisation `B` of the node
  chart is tamely Kummer at both nodes, there are finite separable `κⱼ/k` (the residue fields of
  the chosen étale neighbourhoods) such that for every `O → O'` with `𝔪_O O'` the only prime above
  it and every surjection `θ' : O' → k'` over `θ` into a field receiving the `κⱼ`, `O' ⊗_O B` (over
  `NR'` through `baseChangeNR`) satisfies `NodeNbhdRes θ'` (hence `NodeNbhdRational θ'`).
-/

universe u

open Polynomial TensorProduct

namespace SemistableReduction

/-- Rewriting the coordinates and the point of `IsKummerNormAtRes` (a generic lemma, so that no
heavy types are unified at the use site). -/
lemma IsKummerNormAtRes.congr {O N B : Type u} [CommRing O] [CommRing N] [CommRing B]
    [Algebra N B] [Algebra O N] {ϖ : O} {n M' : ℕ} {u v u' v' : N} {𝔪 𝔪' : Ideal N}
    (h : IsKummerNormAtRes ϖ n M' u v B 𝔪) (hu : u = u') (hv : v = v') (h𝔪 : 𝔪 = 𝔪') :
    IsKummerNormAtRes ϖ n M' u' v' B 𝔪' := by
  subst hu hv h𝔪
  exact h

namespace TateTwoChartNode

open KummerEtale AdmissibleLift

noncomputable section

variable {O : Type u} [CommRing O] (b₄ b₆ ϖ : O) (m : ℕ) (ε : O) (O' : Type u) [CommRing O']
  [Algebra O O']

/-- `NR → NR'` (the base change map composed with `baseChangeNR`). -/
abbrev mapNR : NR b₄ b₆ ϖ m ε →+*
    NR (algebraMap O O' b₄) (algebraMap O O' b₆) (algebraMap O O' ϖ) m (algebraMap O O' ε) :=
  (baseChangeNR b₄ b₆ ϖ m ε O').toRingHom.comp
    (Algebra.TensorProduct.includeRight : NR b₄ b₆ ϖ m ε →ₐ[O] O' ⊗[O] NR b₄ b₆ ϖ m ε).toRingHom

lemma mapNR_apply (x : NR b₄ b₆ ϖ m ε) :
    mapNR b₄ b₆ ϖ m ε O' x = baseChangeNR b₄ b₆ ϖ m ε O' (1 ⊗ₜ x) := rfl

lemma baseChangeQ_root :
    baseChangeQ b₄ b₆ ϖ m ε O' (1 ⊗ₜ AdjoinRoot.root _) = AdjoinRoot.root _ := by
  rw [baseChangeQ, AlgEquiv.trans_apply, AdjoinRoot.tensorAlgEquiv_root,
    AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_root]

lemma baseChangeNR_algebraMap (q : QuadNode.Q ϖ m (cN b₄ b₆ ϖ m ε)) :
    baseChangeNR b₄ b₆ ϖ m ε O' (1 ⊗ₜ algebraMap _ (NR b₄ b₆ ϖ m ε) q) =
      algebraMap _ _ (baseChangeQ b₄ b₆ ϖ m ε O' (1 ⊗ₜ q)) := by
  rw [baseChangeNR, AlgEquiv.trans_apply, IsLocalization.Away.tensorProductEquivTMulRight_tmul,
    IsLocalization.algEquivOfAlgEquiv_eq]

lemma mapNR_algebraMap_Q (q : QuadNode.Q ϖ m (cN b₄ b₆ ϖ m ε)) :
    mapNR b₄ b₆ ϖ m ε O' (algebraMap _ _ q) =
      algebraMap _ _ (baseChangeQ b₄ b₆ ϖ m ε O' (1 ⊗ₜ q)) :=
  baseChangeNR_algebraMap b₄ b₆ ϖ m ε O' q

lemma mapNR_algebraMap_A (a : A ϖ m) :
    mapNR b₄ b₆ ϖ m ε O' (algebraMap (A ϖ m) _ a) = algebraMap (A _ m) _ (mapA ϖ m O' a) := by
  rw [IsScalarTower.algebraMap_apply (A ϖ m) (QuadNode.Q ϖ m (cN b₄ b₆ ϖ m ε)),
    mapNR_algebraMap_Q, AdjoinRoot.algebraMap_eq, baseChangeQ_of]
  rfl

@[simp] lemma mapNR_uR : mapNR b₄ b₆ ϖ m ε O' (uR b₄ b₆ ϖ m ε) = uR _ _ _ m _ := by
  rw [uR, mapNR_algebraMap_A, mapA_u]

@[simp] lemma mapNR_vR : mapNR b₄ b₆ ϖ m ε O' (vR b₄ b₆ ϖ m ε) = vR _ _ _ m _ := by
  rw [vR, mapNR_algebraMap_A, mapA_v]

@[simp] lemma mapNR_SR : mapNR b₄ b₆ ϖ m ε O' (SR b₄ b₆ ϖ m ε) = SR _ _ _ m _ := by
  rw [SR, mapNR_algebraMap_Q, baseChangeQ_root]

lemma mapNR_algebraMap (o : O) :
    mapNR b₄ b₆ ϖ m ε O' (algebraMap O _ o) = algebraMap O' _ (algebraMap O O' o) := by
  change baseChangeNR b₄ b₆ ϖ m ε O' (1 ⊗ₜ algebraMap O _ o) = _
  rw [KummerBaseChange.one_tmul_algebraMap]
  have h : (algebraMap O O' o) ⊗ₜ[O] (1 : NR b₄ b₆ ϖ m ε) =
      algebraMap O' (O' ⊗[O] NR b₄ b₆ ϖ m ε) (algebraMap O O' o) := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [h, AlgEquiv.commutes]

variable {b₄ b₆ ϖ m ε O'} in
/-- **The nodes over `O'` lie over the nodes over `O`**: for `θ' : O' → k'` compatible with
`θ : O → k` through `ι : k → k'`, the node ideal `j` of `NR'` pulls back to the node ideal `j` of
`NR` along `mapNR`. -/
theorem comap_nodeIdeal_mapNR {k k' : Type u} [Field k] [Field k'] {θ : O →+* k}
    (hθ : Function.Surjective θ) (θ' : O' →+* k')
    (ι : k →+* k') (hc : ∀ a : O, θ' (algebraMap O O' a) = ι (θ a)) (hϖ : θ ϖ = 0)
    (hϖ' : θ' (algebraMap O O' ϖ) = 0) (hm : 1 ≤ m) (j : Fin 2) :
    (nodeIdeal (θ := θ') _ _ _ m _ hϖ' hm j).comap (mapNR b₄ b₆ ϖ m ε O') =
      nodeIdeal (θ := θ) b₄ b₆ ϖ m ε hϖ hm j := by
  haveI : (nodeIdeal (θ := θ') (algebraMap O O' b₄) (algebraMap O O' b₆) (algebraMap O O' ϖ) m
    (algebraMap O O' ε) hϖ' hm j).IsPrime := RingHom.ker_isPrime _
  refine ((isMaximal_nodeIdeal (b₄ := b₄) (b₆ := b₆) (ε := ε) hθ hϖ hm j).eq_of_le
    (Ideal.IsPrime.ne_top (Ideal.comap_isPrime _ _)) ?_).symm
  refine (nodeIdeal_le hϖ hm j).trans (sup_le ?_ ?_)
  · rw [Ideal.span_le]
    rintro x (rfl | rfl | rfl) <;>
      simp only [SetLike.mem_coe, Ideal.mem_comap, nodeIdeal, RingHom.mem_ker, map_sub,
        mapNR_uR, mapNR_vR, mapNR_SR, evNode_uR, evNode_vR, evNode_SR, sRoot', mapNR_algebraMap,
        evNode_algebraMap]
    fin_cases j <;> simp [sRoot, sO]
  · rw [J, Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_comap, nodeIdeal, RingHom.mem_ker, mapNR_algebraMap,
      evNode_algebraMap, hc, RingHom.mem_ker.1 ha, map_zero]

/-- **The residue facts at the nodes, unconditionally**: at both nodes, `B` is tamely Kummer over
an étale neighbourhood with trivial residue field extension (`IsKummerNormAtRes`). This is what the
unramified base change produces; it implies `NodeNbhdRational` and passes to direct factors
(`IsKummerNormAtRes.of_isLocalization_away`). -/
def NodeNbhdRes {k : Type u} [Field k] (θ : O →+* k) (b₄ b₆ ϖ : O) (m : ℕ) (ε : O) (M' : ℕ)
    (B : Type u) [CommRing B] [Algebra (NR b₄ b₆ ϖ m ε) B] : Prop :=
  ∀ (hϖ : θ ϖ = 0) (hm : 1 ≤ m) (j : Fin 2),
    IsKummerNormAtRes ϖ m M' (uR b₄ b₆ ϖ m ε) (vR b₄ b₆ ϖ m ε) B
      (nodeIdeal (θ := θ) b₄ b₆ ϖ m ε hϖ hm j)

variable {b₄ b₆ ϖ m ε} in
lemma NodeNbhdRes.nodeNbhdRational {k : Type u} [Field k] {θ : O →+* k} {M' : ℕ} {B : Type u}
    [CommRing B] [Algebra (NR b₄ b₆ ϖ m ε) B] (h : NodeNbhdRes θ b₄ b₆ ϖ m ε M' B) :
    NodeNbhdRational θ b₄ b₆ ϖ m ε M' B :=
  fun hϖ hm j _ ↦ h hϖ hm j

variable {b₄ b₆ ϖ m ε} in
open KummerBaseChange in
/-- **The residue facts at the nodes after an unramified base change** (S5.7 (c), debt R1, node
half): if the normalisation `B` of the node chart is tamely Kummer at both nodes, there are finite
separable extensions `κ j / k` (the residue fields of the chosen étale neighbourhoods) such that
for every `O → O'` with `𝔪_O O'` the only prime above it and every surjection `θ' : O' → k'` over
`θ` into a field receiving the `κ j`, the base change `O' ⊗_O B` (an algebra over the node chart
`NR'` of `O'` through `baseChangeNR`) satisfies `NodeNbhdRes θ'` (hence `NodeNbhdRational θ'`). -/
theorem exists_nodeNbhdRational_baseChange [IsDomain O] [IsDiscreteValuationRing O]
    {k : Type u} [Field k] {θ : O →+* k} (hθ : Function.Surjective θ)
    (hϖ : θ ϖ = 0) (hm : 1 ≤ m) (M' : ℕ) (B : Type u) [CommRing B] [Algebra O B]
    [Algebra (NR b₄ b₆ ϖ m ε) B] [IsScalarTower O (NR b₄ b₆ ϖ m ε) B]
    (hN : ∀ j, IsKummerNormAt ϖ m M' (uR b₄ b₆ ϖ m ε) (vR b₄ b₆ ϖ m ε) B
      (nodeIdeal (θ := θ) b₄ b₆ ϖ m ε hϖ hm j)) :
    ∃ (κ : Fin 2 → Type u) (_ : ∀ j, Field (κ j)) (_ : ∀ j, Algebra k (κ j)),
      (∀ j, FiniteDimensional k (κ j)) ∧ (∀ j, Algebra.IsSeparable k (κ j)) ∧
      ∀ (O' : Type u) [CommRing O'] [Algebra O O'],
        (∀ Q : Ideal O', Q.IsPrime → (RingHom.ker θ).map (algebraMap O O') ≤ Q →
          Q = (RingHom.ker θ).map (algebraMap O O')) →
        ∀ {k' : Type u} [Field k'] [Algebra k k'] (θ' : O' →+* k'), Function.Surjective θ' →
        (∀ a : O, θ' (algebraMap O O' a) = algebraMap k k' (θ a)) → (∀ j, κ j →ₐ[k] k') →
        letI := baseChangeAlgebra O O' (NR b₄ b₆ ϖ m ε) B
        letI : Algebra (NR (algebraMap O O' b₄) (algebraMap O O' b₆) (algebraMap O O' ϖ) m
            (algebraMap O O' ε)) (O' ⊗[O] B) :=
          ((algebraMap (O' ⊗[O] NR b₄ b₆ ϖ m ε) (O' ⊗[O] B)).comp
            (baseChangeNR b₄ b₆ ϖ m ε O').symm.toRingHom).toAlgebra
        NodeNbhdRes θ' (algebraMap O O' b₄) (algebraMap O O' b₆) (algebraMap O O' ϖ) m
          (algebraMap O O' ε) M' (O' ⊗[O] B) := by
  choose N₁ i₁ i₂ i₃ 𝔫 i₄ h𝔫 hd using hN
  have hres := fun j ↦ surjective_mk_comp_algebraMap (b₄ := b₄) (b₆ := b₆) (ε := ε) hθ hϖ hm j
  have hk : ∀ j (a : O), θ a = 0 → algebraMap O (NR b₄ b₆ ϖ m ε) a ∈
      nodeIdeal (θ := θ) b₄ b₆ ϖ m ε hϖ hm j := fun j a ha ↦ by
    rw [nodeIdeal, RingHom.mem_ker, evNode_algebraMap, ha]
  have hκ := fun j ↦
    letI := i₁ j; letI := i₂ j; haveI := i₃ j; haveI := i₄ j
    haveI := isMaximal_nodeIdeal (b₄ := b₄) (b₆ := b₆) (ε := ε) hθ hϖ hm j
    EtaleResidue.exists_residueMap θ hθ _ (hres j) (hk j) (𝔫 j) (h𝔫 j)
  choose κ fκ aκ hfin hsep ι hι hcι using hκ
  refine ⟨κ, fκ, aκ, hfin, hsep, fun O' _ _ hO' k' _ _ θ' hθ' hc σ ↦ ?_⟩
  intro hϖ' hm' j
  letI := baseChangeAlgebra O O' (NR b₄ b₆ ϖ m ε) B
  letI := i₁ j; letI := i₂ j; haveI := i₃ j; haveI := i₄ j
  haveI := isMaximal_nodeIdeal (b₄ := b₄) (b₆ := b₆) (ε := ε) hθ hϖ hm j
  set eN := baseChangeNR b₄ b₆ ϖ m ε O' with heN
  obtain ⟨𝔪', h𝔪', hR⟩ := isKummerNormAtRes_baseChange (O' := O') (h𝔫 j) (hd j) θ' hθ'
    ((σ j).toRingHom.comp (ι j))
    (by rw [← hι j]; exact RingHom.ker_comp_of_injective _ (σ j).injective)
    (fun a ↦ by
      rw [RingHom.comp_apply, hcι j a, hc a]
      exact (σ j).commutes (θ a))
  have hT := isKummerNormAtRes_of_baseEquiv eN hR
  -- the point: `𝔪'` is the base change of the node `j`
  haveI : 𝔪'.IsPrime := by
    obtain ⟨_, _, _, _, 𝔫', _, h, -⟩ := hR
    rw [← h]
    exact Ideal.comap_isPrime _ _
  have hP := comap_nodeIdeal_mapNR (b₄ := b₄) (b₆ := b₆) (ε := ε) hθ θ' (algebraMap k k') hc
    hϖ hϖ' hm' j
  have h1 := UnramifiedLift.eq_map_of_comap_eq (RingHom.ker θ)
    (nodeIdeal (θ := θ) b₄ b₆ ϖ m ε hϖ hm j) (fun a ha ↦ hk j a ha) (hres j) hO' 𝔪' h𝔪'
  haveI : ((nodeIdeal (θ := θ') (algebraMap O O' b₄) (algebraMap O O' b₆) (algebraMap O O' ϖ) m
    (algebraMap O O' ε) hϖ' hm' j).comap eN.toRingHom).IsPrime :=
    haveI : (nodeIdeal (θ := θ') (algebraMap O O' b₄) (algebraMap O O' b₆) (algebraMap O O' ϖ) m
      (algebraMap O O' ε) hϖ' hm' j).IsPrime := RingHom.ker_isPrime _
    Ideal.comap_isPrime _ _
  have h2 := UnramifiedLift.eq_map_of_comap_eq (RingHom.ker θ)
    (nodeIdeal (θ := θ) b₄ b₆ ϖ m ε hϖ hm j) (fun a ha ↦ hk j a ha) (hres j) hO'
    ((nodeIdeal (θ := θ') _ _ _ m _ hϖ' hm' j).comap eN.toRingHom) hP
  have h3 : 𝔪'.comap eN.symm.toRingHom = nodeIdeal (θ := θ') _ _ _ m _ hϖ' hm' j := by
    rw [h1, ← h2, Ideal.comap_comap]
    convert Ideal.comap_id _
    exact RingHom.ext fun x ↦ eN.apply_symm_apply x
  have hu := (mapNR_apply b₄ b₆ ϖ m ε O' (uR b₄ b₆ ϖ m ε)).symm.trans (mapNR_uR b₄ b₆ ϖ m ε O')
  have hv := (mapNR_apply b₄ b₆ ϖ m ε O' (vR b₄ b₆ ϖ m ε)).symm.trans (mapNR_vR b₄ b₆ ϖ m ε O')
  letI : Algebra (NR (algebraMap O O' b₄) (algebraMap O O' b₆) (algebraMap O O' ϖ) m
      (algebraMap O O' ε)) (O' ⊗[O] B) :=
    ((algebraMap (O' ⊗[O] NR b₄ b₆ ϖ m ε) (O' ⊗[O] B)).comp eN.symm.toRingHom).toAlgebra
  exact hT.congr hu hv h3

end

end TateTwoChartNode

end SemistableReduction
