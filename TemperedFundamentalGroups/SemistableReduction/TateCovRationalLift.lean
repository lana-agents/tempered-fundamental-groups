/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import TemperedFundamentalGroups.SemistableReduction.TateS6Datum
import TemperedFundamentalGroups.SemistableReduction.TateNodeResidueLift
import TemperedFundamentalGroups.SemistableReduction.TateCuspResidueLift

/-!
# The residue facts of a Tate cover after an unramified base change (S5.7 (c), debt R1)

* Transport of `IsKummerNormAt(Res)`, `Cusp.IsCuspNormAt(Res)`, `NodeNbhdRational`,
  `CuspNbhdRational` along isomorphisms of the normalisation
  (`TateTwoChartNode.nodeNbhdRational_of_algEquiv`, `TateCuspCov.cuspNbhdRational_of_algEquiv`),
  and **`TateS6.covRational_of_algEquiv`**: a cover whose node and cusp normalisations are
  isomorphic to algebras with the residue facts satisfies `CovRational`.
-/

universe u

open Polynomial TensorProduct

namespace SemistableReduction

section Transport

variable {O : Type u} [CommRing O] {N : Type u} [CommRing N] [Algebra O N] {B B' : Type u}
  [CommRing B] [CommRing B'] [Algebra N B] [Algebra N B'] (φ : B ≃ₐ[N] B')

include φ in
lemma IsKummerNormAt.of_algEquiv {ϖ : O} {n M' : ℕ} {u v : N} {𝔪 : Ideal N}
    (h : IsKummerNormAt ϖ n M' u v B 𝔪) : IsKummerNormAt ϖ n M' u v B' 𝔪 := by
  obtain ⟨N₁, i₁, i₂, i₃, 𝔫, i₄, h𝔫, hd⟩ := h
  exact ⟨N₁, i₁, i₂, i₃, 𝔫, i₄, h𝔫, hd.of_algEquiv φ⟩

include φ in
lemma IsKummerNormAtRes.of_algEquiv {ϖ : O} {n M' : ℕ} {u v : N} {𝔪 : Ideal N}
    (h : IsKummerNormAtRes ϖ n M' u v B 𝔪) : IsKummerNormAtRes ϖ n M' u v B' 𝔪 := by
  obtain ⟨N₁, i₁, i₂, i₃, 𝔫, i₄, h𝔫, hs, hd⟩ := h
  exact ⟨N₁, i₁, i₂, i₃, 𝔫, i₄, h𝔫, hs, hd.of_algEquiv φ⟩

include φ in
lemma Cusp.IsCuspNormAt.of_algEquiv {e : ℕ} {t : N} {𝔪 : Ideal N}
    (h : Cusp.IsCuspNormAt O e t B 𝔪) : Cusp.IsCuspNormAt O e t B' 𝔪 := by
  obtain ⟨N₁, i₁, i₂, i₃, 𝔫, i₄, h𝔫, hd⟩ := h
  exact ⟨N₁, i₁, i₂, i₃, 𝔫, i₄, h𝔫, hd.of_algEquiv φ⟩

include φ in
lemma Cusp.IsCuspNormAtRes.of_algEquiv {e : ℕ} {t : N} {𝔪 : Ideal N}
    (h : Cusp.IsCuspNormAtRes O e t B 𝔪) : Cusp.IsCuspNormAtRes O e t B' 𝔪 := by
  obtain ⟨N₁, i₁, i₂, i₃, 𝔫, i₄, h𝔫, hs, hd⟩ := h
  exact ⟨N₁, i₁, i₂, i₃, 𝔫, i₄, h𝔫, hs, hd.of_algEquiv φ⟩

end Transport

namespace TateTwoChartNode

variable {O : Type u} [CommRing O] {k : Type u} [Field k] {θ : O →+* k} {b₄ b₆ ϖ : O} {m : ℕ}
  {ε : O} {M' : ℕ} {B B' : Type u} [CommRing B] [CommRing B'] [Algebra (NR b₄ b₆ ϖ m ε) B]
  [Algebra (NR b₄ b₆ ϖ m ε) B']

/-- `NodeNbhdRational` passes to an isomorphic normalisation. -/
theorem nodeNbhdRational_of_algEquiv (φ : B ≃ₐ[NR b₄ b₆ ϖ m ε] B')
    (h : NodeNbhdRational θ b₄ b₆ ϖ m ε M' B) : NodeNbhdRational θ b₄ b₆ ϖ m ε M' B' :=
  fun hϖ hm j hK ↦ (h hϖ hm j (hK.of_algEquiv φ.symm)).of_algEquiv φ

end TateTwoChartNode

namespace TateCuspCov

open TateTwoChart
open AdmissibleLift (J)
open FormalKummer (Cs Rs sIdeal)

variable {O : Type u} [CommRing O] {k : Type u} [Field k] {θ : O →+* k} {π b₄ t κ : O} {e : ℕ}
  {B B' : Type u} [CommRing B] [CommRing B'] [Algebra (RcT π b₄ t κ) B]
  [Algebra (RcT π b₄ t κ) B']

/-- The residue condition at the étale points passes to an isomorphic `B` (generic in the chart
`R`). -/
lemma surjective_residue_of_algEquiv {R : Type u} [CommRing R] [Algebra O R] {B B' : Type u}
    [CommRing B] [CommRing B'] [Algebra R B] [Algebra R B'] (φ : B ≃ₐ[R] B')
    (𝔪s : Ideal (Rs θ R))
    (h : ∀ P : Ideal (Cs θ R B), P.IsPrime → P.comap (algebraMap (Rs θ R) (Cs θ R B)) = 𝔪s →
      Function.Surjective ((Ideal.Quotient.mk P).comp (algebraMap (Rs θ R) (Cs θ R B))))
    (P : Ideal (Cs θ R B')) (hP : P.IsPrime)
    (hPc : P.comap (algebraMap (Rs θ R) (Cs θ R B')) = 𝔪s) :
    Function.Surjective ((Ideal.Quotient.mk P).comp (algebraMap (Rs θ R) (Cs θ R B'))) := by
  have hφ : ((φ.toRingEquiv : B ≃+* B') : B →+* B').comp (algebraMap R B) = algebraMap R B' :=
    RingHom.ext fun x ↦ φ.commutes x
  have hI : (J θ (R := R)).map (algebraMap R B') =
      ((J θ (R := R)).map (algebraMap R B)).map ((φ.toRingEquiv : B ≃+* B') : B →+* B') := by
    rw [Ideal.map_map (algebraMap R B), hφ]
  let ψ : Cs θ R B ≃+* Cs θ R B' :=
    Ideal.quotientEquiv ((J θ (R := R)).map (algebraMap R B))
      ((J θ (R := R)).map (algebraMap R B')) φ.toRingEquiv hI
  have hψ : ∀ x : Rs θ R, ψ (algebraMap _ (Cs θ R B) x) = algebraMap _ (Cs θ R B') x := fun x ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.algebraMap_quotient_map_quotient,
      Ideal.Quotient.algebraMap_quotient_map_quotient]
    rw [Ideal.quotientEquiv_mk]
    exact congrArg _ (φ.commutes x)
  haveI : (P.comap ψ.toRingHom).IsPrime := Ideal.comap_isPrime _ _
  have hQc : (P.comap ψ.toRingHom).comap (algebraMap (Rs θ R) (Cs θ R B)) = 𝔪s := by
    rw [← hPc, Ideal.comap_comap]
    congr 1
    exact RingHom.ext hψ
  have hsurj := h _ inferInstance hQc
  intro y
  obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨c, rfl⟩ := ψ.surjective c'
  obtain ⟨x, hx⟩ := hsurj (Ideal.Quotient.mk _ c)
  refine ⟨x, ?_⟩
  rw [RingHom.comp_apply, Ideal.Quotient.eq] at hx ⊢
  rw [← hψ, ← map_sub]
  exact hx

/-- `CuspNbhdRational` passes to an isomorphic normalisation. -/
theorem cuspNbhdRational_of_algEquiv (φ : B ≃ₐ[RcT π b₄ t κ] B')
    (h : CuspNbhdRational θ π b₄ t κ e B) : CuspNbhdRational θ π b₄ t κ e B' := by
  intro 𝔪 _ hJ hs
  obtain ⟨h1, h2⟩ := h 𝔪 hJ hs
  exact ⟨fun hz hK ↦ (h1 hz (hK.of_algEquiv φ.symm)).of_algEquiv φ, fun hz ↦
    surjective_residue_of_algEquiv φ _ (h2 hz)⟩

end TateCuspCov

namespace TateS6

open TateTwoChart TateTwoChartNode

/-- **`CovRational` from isomorphic normalisations with the residue facts.** -/
theorem covRational_of_algEquiv {O : Type u} [CommRing O] {k : Type u} [Field k] {θ : O →+* k}
    {ϖ b₄ b₆ t κ ε : O} {m : ℕ} {hκ : κ * (t ^ 2 - b₆) = 1} {q e : ℕ} {K : Type u} [Field K]
    [Algebra (T1 (ε * ϖ ^ m) b₄ t κ) K] [Algebra (NR b₄ b₆ ϖ m ε) K]
    [Algebra (RcT (ε * ϖ ^ m) b₄ t κ) K] (M' : ℕ) (C : Cov ϖ b₄ b₆ t κ ε m hκ q e K)
    {B₁ B₂ : Type u} [CommRing B₁] [CommRing B₂] [Algebra (NR b₄ b₆ ϖ m ε) B₁]
    [Algebra (RcT (ε * ϖ ^ m) b₄ t κ) B₂] (hN : NodeNbhdRational θ b₄ b₆ ϖ m ε M' B₁)
    (hC : TateCuspCov.CuspNbhdRational θ (ε * ϖ ^ m) b₄ t κ e B₂)
    (φN : C.Bn ≃ₐ[NR b₄ b₆ ϖ m ε] B₁) (φC : C.Bc ≃ₐ[RcT (ε * ϖ ^ m) b₄ t κ] B₂) :
    CovRational θ M' C :=
  ⟨nodeNbhdRational_of_algEquiv φN.symm hN, TateCuspCov.cuspNbhdRational_of_algEquiv φC.symm hC⟩

end TateS6

namespace TateS6

open TateTwoChart TateTwoChartNode KummerBaseChange IsLocalRing
open AdmissibleLift (J)

/-- **The unramified lift receiving the residue fields of the chosen neighbourhoods** (S5.7 (c),
debt R1): for normalisations `Bn` of the node chart and `Bc` of the cusp chart which are tamely
Kummer at the nodes and at the cusp points, over a DVR `O` with perfect residue field `k`, there is
a monic `f ∈ O[X]` with irreducible separable reduction (so `O' = O[X]/(f)` is a finite unramified
extension, `UnramifiedLift`) and a surjection `θ' : O' ↠ k'` over `θ` such that `O' ⊗_O Bn` and
`O' ⊗_O Bc` satisfy the residue facts `NodeNbhdRational θ'` and `CuspNbhdRational θ'` over the
charts of `O'`. -/
theorem exists_unramifiedLift_residueFacts {O : Type u} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {k : Type u} [Field k] [PerfectField k] {θ : O →+* k}
    (hθ : Function.Surjective θ) (hker : RingHom.ker θ = maximalIdeal O)
    {ϖ b₄ b₆ ε π t κ : O} {m : ℕ} (hϖ : θ ϖ = 0) (hm : 1 ≤ m) (M' : ℕ)
    (Bn : Type u) [CommRing Bn] [Algebra O Bn] [Algebra (NR b₄ b₆ ϖ m ε) Bn]
    [IsScalarTower O (NR b₄ b₆ ϖ m ε) Bn]
    (hN : ∀ j, IsKummerNormAt ϖ m M' (uR b₄ b₆ ϖ m ε) (vR b₄ b₆ ϖ m ε) Bn
      (nodeIdeal (θ := θ) b₄ b₆ ϖ m ε hϖ hm j))
    (hπ0 : θ π = 0) (hκ : κ * (t ^ 2 - b₆) = 1) {r : O} (hr : θ r ^ 2 = θ b₆) (e : ℕ)
    (Bc : Type u) [CommRing Bc] [Algebra O Bc] [Algebra (RcT π b₄ t κ) Bc]
    [IsScalarTower O (RcT π b₄ t κ) Bc] [Module.Finite (RcT π b₄ t κ) Bc]
    (hC : ∀ (𝔪 : Ideal (RcT π b₄ t κ)) [𝔪.IsMaximal], J θ (R := RcT π b₄ t κ) ≤ 𝔪 →
      CuspTower.sC (T0 π b₄ t κ) (TateGlue0.c0 π b₄ t κ) (h0 π b₄ t κ) ∈ 𝔪 →
      algebraMap (T0 π b₄ t κ) (RcT π b₄ t κ) (z0 π b₄ t κ) ∈ 𝔪 →
      Cusp.IsCuspNormAt O e (CuspTower.sC (T0 π b₄ t κ) (TateGlue0.c0 π b₄ t κ) (h0 π b₄ t κ))
        Bc 𝔪) :
    ∃ (f : O[X]) (_ : f.Monic) (_ : Irreducible (f.map (Ideal.Quotient.mk (maximalIdeal O)))),
      (f.map (Ideal.Quotient.mk (maximalIdeal O))).Separable ∧
      ∃ (k' : Type u) (_ : Field k') (θ' : AdjoinRoot f →+* k'), Function.Surjective θ' ∧
        (letI := baseChangeAlgebra O (AdjoinRoot f) (NR b₄ b₆ ϖ m ε) Bn
        letI : Algebra (NR (algebraMap O (AdjoinRoot f) b₄) (algebraMap O (AdjoinRoot f) b₆)
            (algebraMap O (AdjoinRoot f) ϖ) m (algebraMap O (AdjoinRoot f) ε))
            (AdjoinRoot f ⊗[O] Bn) :=
          ((algebraMap (AdjoinRoot f ⊗[O] NR b₄ b₆ ϖ m ε) (AdjoinRoot f ⊗[O] Bn)).comp
            (baseChangeNR b₄ b₆ ϖ m ε (AdjoinRoot f)).symm.toRingHom).toAlgebra
        NodeNbhdRational θ' (algebraMap O (AdjoinRoot f) b₄) (algebraMap O (AdjoinRoot f) b₆)
          (algebraMap O (AdjoinRoot f) ϖ) m (algebraMap O (AdjoinRoot f) ε) M'
          (AdjoinRoot f ⊗[O] Bn)) ∧
        ∀ (π' : AdjoinRoot f) (hπ : algebraMap O (AdjoinRoot f) π = π')
          [Algebra (RcT π' (algebraMap O (AdjoinRoot f) b₄) (algebraMap O (AdjoinRoot f) t)
            (algebraMap O (AdjoinRoot f) κ)) (AdjoinRoot f ⊗[O] Bc)],
          (∀ x, algebraMap (RcT π' (algebraMap O (AdjoinRoot f) b₄)
            (algebraMap O (AdjoinRoot f) t) (algebraMap O (AdjoinRoot f) κ))
              (AdjoinRoot f ⊗[O] Bc) x = baseChangeMap O (AdjoinRoot f) (RcT π b₄ t κ) Bc
                ((baseChangeRc' π b₄ t κ (AdjoinRoot f) π' hπ).symm x)) →
          TateCuspCov.CuspNbhdRational θ' π' (algebraMap O (AdjoinRoot f) b₄)
            (algebraMap O (AdjoinRoot f) t) (algebraMap O (AdjoinRoot f) κ) e
            (AdjoinRoot f ⊗[O] Bc) := by
  obtain ⟨κN, fN, aN, hfN, hsN, hNode⟩ := exists_nodeNbhdRational_baseChange hθ hϖ hm M' Bn hN
  obtain ⟨ι, hι, F, fF, aF, hfF, hsF, hCusp⟩ :=
    TateCuspCov.exists_cuspNbhdRational_baseChange hθ hπ0 hκ hr e Bc hC
  let G : Fin 2 ⊕ ι → Type u := Sum.elim κN F
  letI fG : ∀ i, Field (G i) := fun i ↦ Sum.rec (motive := fun i ↦ Field (G i)) fN fF i
  letI aG : ∀ i, Algebra k (G i) := fun i ↦
    Sum.rec (motive := fun i ↦ Algebra k (G i)) aN aF i
  haveI : ∀ i, FiniteDimensional k (G i) := by
    rintro (j | i); exacts [hfN j, hfF i]
  haveI : ∀ i, Algebra.IsSeparable k (G i) := by
    rintro (j | i); exacts [hsN j, hsF i]
  obtain ⟨E, hEfin, hEgal, hemb⟩ := UnramifiedLift.exists_galois_embeddings (k := k) G
  obtain ⟨f, hf, hirr, hsep, θ', hθ', hc⟩ := UnramifiedLift.exists_monic_lift θ hθ hker E
  have hO' : ∀ Q : Ideal (AdjoinRoot f), Q.IsPrime →
      (RingHom.ker θ).map (algebraMap O (AdjoinRoot f)) ≤ Q →
        Q = (RingHom.ker θ).map (algebraMap O (AdjoinRoot f)) := by
    intro Q hQ hle
    letI := UnramifiedLift.isLocalRing hf hirr
    have hmax := UnramifiedLift.maximalIdeal_eq hf hirr
    rw [hker, AdjoinRoot.algebraMap_eq, ← hmax] at hle ⊢
    exact le_antisymm (le_maximalIdeal hQ.ne_top) hle
  haveI : Normal k E := hEgal.to_normal
  exact ⟨f, hf, hirr, hsep, E, inferInstance, θ', hθ',
    hNode _ hO' θ' hθ' hc fun j ↦ (hemb (.inl j)).some,
    fun π' hπ _ hinst ↦ hCusp _ hO' θ' hθ' hc (fun i ↦ (hemb (.inr i)).some) π' hπ hinst⟩

end TateS6

end SemistableReduction
