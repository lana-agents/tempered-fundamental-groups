# W10 with an open-immersion model map (W10-OI)

Work in progress (branch `w10-open-immersion`).

## Why `j` is an open immersion in the W10 construction

In the W10 assembly (`SemistableReduction/W10Assembly.lean`, `W10ComponentTree.lean`) the model of
the component `𝔪` of `E ⊗_K B` is `projModelCode O' (g 𝔪)`. One of its charts, the *root chart*,
is the normalisation `C` in `Comp 𝔪` of the Segre chart `A = O'[(X - a i)/c i : i]` of the tree of
lines (`exists_component_model`). The map `Spec (D 𝔪) ⟶ model` (`homOfLocal`, with `D 𝔪` the
image of `E ⊗_K B`, the integral closure of `E[X]`) factors as

    Spec (D 𝔪) ⟶ Spec C ⟶ model,

where the second map is the chart open immersion and the first is `Spec` of the localisation
`C ⟶ C[1/ϖ] = D 𝔪` (since `A[1/ϖ] = E[X]` and integral closure commutes with localisation).
Hence `j` and the component maps `j₁` are open immersions.
