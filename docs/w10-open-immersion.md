# W10 with an open-immersion model map (W10-OI)

iut PR #126/#128 showed that `galClassO` (`Andre/OrbGaloisClass.lean`) is too large: it only asks
the model map `j : Spec B → 𝒯` of a level to be scheme-theoretically dominant. The planned repair
restricts to levels whose `j` is an **open immersion**. This note records what tfg now provides
for that restricted class.

## Result

* `Statement.StrongComponentASOI` (`SemistableReduction/StrongComponentASOI.lean`): the copy of
  `Statement.StrongComponentAS` with the two extra clauses `IsOpenImmersion j` (top-level model
  map `Spec (K' ⊗_K B) ⟶ c`) and `IsOpenImmersion j₁` (component maps
  `Spec ((K' ⊗_K B) ⧸ (1 - ε)) ⟶ c₁`).
  `Statement.strongComponentAS_of_strongComponentASOI` drops them.
* `Statement.strongComponentASOI_of : ZariskiConnected → StrongComponentASOI`
  (`W10MainComponent.lean`). It uses the same inputs as `strongComponentAS_of`, which is now
  derived from it with an unchanged statement.
* `galClassOI` (`Andre/OrbGaloisOI.lean`): `galClassO` with `IsOpenImmersion Lv₁.j`.
  (gal) (`isGaloisClass_galClassOI`) and (rig) (`isRigid_galClassOI`) are inherited from
  `galClassO` (`galClassOI_le`). (dom) (`isDominating_galClassOI`) follows from
  `StrongComponentASOI`: the dominating objects of `dom_midO` are core levels of a component
  `Q` with model map `Spec Q ≅ Spec ((K' ⊗ B) ⧸ (1 - ε)) ⟶ 𝒯₁`, that is `j₁` up to an
  isomorphism, so they keep the open-immersion property (`dom_coreOI`, `dom_coreQOI`,
  `dom_midOI`).
* `galoisLimitData_galOI`: (gal), (dom) and (rig) for `galOI = galClassOI O R A Ω Unit₁`,
  unconditionally. This is the analogue of `galoisLimitData_galO`.
* `isOpenImmersion_j_of_galClassOI`: for every `X` in `galClassOI`, `IsOpenImmersion X.Lv.j`
  (`IndData.isOpenImmersion_j`: the induced model map is a coproduct of copies of `Lv₁.j`;
  `isOpenImmersion_j_of_iso` transports it along an isomorphism). Blueprint row G6.13.

No existing declaration changed its statement. `strongComponentA_body_of_tree` and
`strongComponentAS_of_W7_of_tree` are now projections of their new `_oi` versions.

## Why `j` is an open immersion in the W10 construction

In the W10 assembly, the model of the component `𝔪` of `E ⊗_K B` is `projModelCode O' (g 𝔪)`.
One of its charts is the *root chart* `C`: the normalisation in `Comp 𝔪` of the Segre chart
`A = O'[(X - a i)/c i : i]` of the tree of lines (`exists_component_model_root`, which records
what `exists_component_model` already used internally). Then:

* `C ⊆ D 𝔪`, where `D 𝔪` is the image of `E ⊗_K B`, integral over `E[X]`;
* `D 𝔪 = C[1/ϖ]` for a uniformiser `ϖ` of `O'`. Every polynomial lies in `A` after
  multiplication by a power of `ϖ` (`exists_pow_mul_mem_segreChart`), and a `scaleRoots`
  argument carries this to elements integral over `E[X]` (`exists_pow_mul_mem_normChart`).

Hence the generic point `homOfLocal : Spec (D 𝔪) ⟶ model` is
`Spec (C → C[1/ϖ]) ≫ chartι` (`homOfLocal_eq_of_root`), a composite of open immersions
(`isOpenImmersion_homOfLocal_of_root`, `W10OpenImmersion.lean`). `j` is, up to isomorphisms,
the coproduct of these maps (`isOpenImmersion_jC`, `isOpenImmersion_sigmaMap`). `j₁` is an open
immersion because `j₁ ≫ ι₁ = Spec (mk) ≫ j` with `ι₁` an open immersion, and the quotient by
`1 - ε` is a localisation (`isOpenImmersion_of_comp_quotient`).

## What remains (for iut)

The (gal) and (rig) results are restrictions of the old ones, and (dom) is proved for
`galClassOI`. Whether `galOI` satisfies `GalFibreSurj` (surjectivity on fibres) is iut's
question and is not addressed here.
