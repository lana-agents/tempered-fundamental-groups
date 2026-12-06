/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import TemperedFundamentalGroups.SemistableReduction.UnramifiedBot
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.RingHom.Etale

/-!
# The horizontal half of `hunr` from étaleness of the cover over principal opens (MR13)

`UnramifiedBot.isUnramifiedAt_of_split` splits the hypothesis `hunr` of the Tate S5/S6 chain into
the zero prime (discharged), the vertical primes (`ϖ ∈ Q ∩ R`, debt A1) and the **horizontal**
primes (`ϖ ∉ Q ∩ R`): unramifiedness of the cover at the points of the generic fibre of a
chart, an input of the cover. Here the horizontal case is derived from the cover being
unramified over principal opens `D(ϖ g)` of the chart that cover the relevant part of the generic
fibre:

* **`UnramifiedHorizontal.isUnramifiedAt_of_away`**: if `B[1/s]` is formally unramified over `R`
  (i.e. `D(s) ⊆` the unramified locus, `Algebra.basicOpen_subset_unramifiedLocus_iff`), then `B` is
  unramified over `R` at every prime `Q` with `s ∉ Q ∩ R`;
* **`formallyUnramified_away_of_etale`**: this holds if `R[1/s] → B[1/s]` is étale;
* **`horizontal_of_away`**: the horizontal hypothesis `hH` of `isUnramifiedAt_of_split` from a
  family of elements `g` such that `B[1/(ϖ g)]` is unramified over `R` and every prime `𝔮 ∌ ϖ` with
  `p 𝔮` avoids one of the `g`;
* **`isUnramifiedAt_of_away_of_vertical`**: `hunr` from the zero prime, this horizontal input and
  the vertical case.
-/

namespace SemistableReduction

namespace UnramifiedHorizontal

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

/-- **Unramifiedness over a principal open**: if `B[1/s]` is formally unramified over `R`, then
`B` is unramified over `R` at every prime `Q` with `s ∉ Q ∩ R`. -/
theorem isUnramifiedAt_of_away (s : R)
    (hs : Algebra.FormallyUnramified R (Localization.Away (algebraMap R B s)))
    (Q : Ideal B) [Q.IsPrime] (hsQ : s ∉ Q.comap (algebraMap R B)) :
    Algebra.IsUnramifiedAt R Q :=
  (Algebra.basicOpen_subset_unramifiedLocus_iff (R := R) (A := B)).mpr hs
    (show (⟨Q, inferInstance⟩ : PrimeSpectrum B) ∈ PrimeSpectrum.basicOpen (algebraMap R B s)
      from hsQ)

/-- **`B[1/s]` is formally unramified over `R`** if `R[1/s] → B[1/s]` is étale. -/
theorem formallyUnramified_away_of_etale (s : R)
    (h : (Localization.awayMap (algebraMap R B) s).Etale) :
    Algebra.FormallyUnramified R (Localization.Away (algebraMap R B s)) := by
  letI := (Localization.awayMap (algebraMap R B) s).toAlgebra
  haveI : Algebra.Etale (Localization.Away s) (Localization.Away (algebraMap R B s)) :=
    RingHom.etale_algebraMap.mp h
  haveI : IsScalarTower R (Localization.Away s) (Localization.Away (algebraMap R B s)) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      change algebraMap B _ (algebraMap R B r) =
        Localization.awayMap (algebraMap R B) s (algebraMap R (Localization.Away s) r)
      exact (IsLocalization.map_eq _ _).symm
  haveI : Algebra.FormallyUnramified R (Localization.Away s) :=
    .of_isLocalization (Submonoid.powers s)
  exact .comp R (Localization.Away s) _

/-- **The horizontal hypothesis of `UnramifiedBot.isUnramifiedAt_of_split`** from unramifiedness
over the principal opens `D(ϖ g)`, `g ∈ S`, covering the primes `𝔮 ∌ ϖ` with `p 𝔮`. -/
theorem horizontal_of_away (ϖ : R) (p : Ideal R → Prop) (S : Set R)
    (hS : ∀ g ∈ S, Algebra.FormallyUnramified R (Localization.Away (algebraMap R B (ϖ * g))))
    (hcov : ∀ 𝔮 : Ideal R, 𝔮.IsPrime → ϖ ∉ 𝔮 → p 𝔮 → ∃ g ∈ S, g ∉ 𝔮)
    (Q : Ideal B) [Q.IsPrime] (hp : p (Q.comap (algebraMap R B)))
    (hϖQ : ϖ ∉ Q.comap (algebraMap R B)) : Algebra.IsUnramifiedAt R Q := by
  obtain ⟨g, hg, hgQ⟩ := hcov _ (Ideal.comap_isPrime _ Q) hϖQ hp
  exact isUnramifiedAt_of_away (ϖ * g) (hS g hg) Q fun h ↦
    ((Ideal.comap_isPrime (algebraMap R B) Q).mem_or_mem h).elim hϖQ hgQ

/-- **`hunr` from the zero prime, the horizontal input and the vertical case**: unramifiedness at
every prime `Q` of the normalisation over a prime strictly inside a maximal ideal `P ∋ ϖ` with
`p (Q ∩ R)`, if `B[1/(ϖ g)]` is unramified over `R` for `g ∈ S` (`S` covering the primes `∌ ϖ`
with `p`) and the vertical primes (`ϖ ∈ Q ∩ R`) are unramified. -/
theorem isUnramifiedAt_of_away_of_vertical {K L : Type*} [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [Algebra R L] [IsScalarTower R K L] [Algebra B L]
    [IsScalarTower R B L] [IsIntegralClosure B R L] (ϖ : R) (p : Ideal R → Prop) (S : Set R)
    (hS : ∀ g ∈ S, Algebra.FormallyUnramified R (Localization.Away (algebraMap R B (ϖ * g))))
    (hcov : ∀ 𝔮 : Ideal R, 𝔮.IsPrime → ϖ ∉ 𝔮 → p 𝔮 → ∃ g ∈ S, g ∉ 𝔮)
    (hV : ∀ (P : Ideal R) [P.IsMaximal], ϖ ∈ P → ∀ (Q : Ideal B) [Q.IsPrime],
      Q.comap (algebraMap R B) < P → p (Q.comap (algebraMap R B)) →
        ϖ ∈ Q.comap (algebraMap R B) → Algebra.IsUnramifiedAt R Q)
    (P : Ideal R) [P.IsMaximal] (hϖ : ϖ ∈ P) (Q : Ideal B) [Q.IsPrime]
    (hQ : Q.comap (algebraMap R B) < P) (hp : p (Q.comap (algebraMap R B))) :
    Algebra.IsUnramifiedAt R Q :=
  UnramifiedBot.isUnramifiedAt_of_split R (K := K) (L := L) ϖ p
    (fun _ _ _ Q _ _ hp _ hϖQ ↦ horizontal_of_away ϖ p S hS hcov Q hp hϖQ) hV P hϖ Q hQ hp

section Hunr

variable (K L : Type*) [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K] [Field L]
  [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] [Algebra R L]
  [IsScalarTower R K L] [Algebra B L] [IsScalarTower R B L] [IsIntegralClosure B R L]

include K L

/-- **`hunr₁`-shaped statement** (no exceptional prime): from `B[1/ϖ]` unramified over `R` (the
cover is unramified over the generic fibre of the chart) and the vertical case. -/
theorem hunr_of_away (ϖ : R)
    (hs : Algebra.FormallyUnramified R (Localization.Away (algebraMap R B ϖ)))
    (hV : ∀ (P : Ideal R) [P.IsMaximal], ϖ ∈ P → ∀ (Q : Ideal B) [Q.IsPrime],
      Q.comap (algebraMap R B) < P → ϖ ∈ Q.comap (algebraMap R B) → Algebra.IsUnramifiedAt R Q) :
    ∀ (P : Ideal R) [P.IsMaximal], ϖ ∈ P → ∀ (Q : Ideal B) [Q.IsPrime],
      Q.comap (algebraMap R B) < P → Algebra.IsUnramifiedAt R Q :=
  fun P _ hϖ Q _ hQ ↦ UnramifiedBot.isUnramifiedAt_of_split R (K := K) (L := L) ϖ (fun _ ↦ True)
    (fun _ _ _ Q _ _ _ _ hϖQ ↦ isUnramifiedAt_of_away ϖ hs Q hϖQ)
    (fun P _ hϖ Q _ hQ _ h ↦ hV P hϖ Q hQ h) P hϖ Q hQ trivial

/-- **`hunr₀`-shaped statement** (exceptional prime `I0`, e.g. the origin section): from
`B[1/(ϖ g)]` unramified over `R` for `g ∈ S`, every prime `𝔮 ∌ ϖ`, `𝔮 ≠ I0` avoiding some `g ∈ S`,
and the vertical case. -/
theorem hunr_of_away_ne (ϖ : R) (I0 : Ideal R) (S : Set R)
    (hS : ∀ g ∈ S, Algebra.FormallyUnramified R (Localization.Away (algebraMap R B (ϖ * g))))
    (hcov : ∀ 𝔮 : Ideal R, 𝔮.IsPrime → ϖ ∉ 𝔮 → 𝔮 ≠ I0 → ∃ g ∈ S, g ∉ 𝔮)
    (hV : ∀ (P : Ideal R) [P.IsMaximal], ϖ ∈ P → ∀ (Q : Ideal B) [Q.IsPrime],
      Q.comap (algebraMap R B) < P → Q.comap (algebraMap R B) ≠ I0 →
        ϖ ∈ Q.comap (algebraMap R B) → Algebra.IsUnramifiedAt R Q) :
    ∀ (P : Ideal R) [P.IsMaximal], ϖ ∈ P → ∀ (Q : Ideal B) [Q.IsPrime],
      Q.comap (algebraMap R B) < P → Q.comap (algebraMap R B) ≠ I0 →
        Algebra.IsUnramifiedAt R Q :=
  fun P _ hϖ Q _ hQ hI ↦ isUnramifiedAt_of_away_of_vertical (K := K) (L := L) ϖ (· ≠ I0) S hS
    hcov hV P hϖ Q hQ hI

end Hunr

end UnramifiedHorizontal

end SemistableReduction
