# XT3_PERTURBATIONS refutation (formal, 2026-12-25)

`RefuteAll.lean` (scratch-checked with Lean 4.16.0, job `5de31b55-9a23-44d8-8bbd-36e8e8354bcb`,
only axioms `[propext, Classical.choice, Quot.sound]`) proves

```lean
RefutePert.not_comparePerturbations_of_polyhedral :
  ImplicitAtlas.Full.SA.PolyhedralComparisonStatement →
    ¬ ImplicitAtlas.Full.XP.comparePerturbations
```

`PolyhedralComparisonStatement` is the project's own `Specs/Full/SA/NeighborhoodShadow.lean`
statement of Pardon (5.0.1)–(5.0.2): on finite polyhedra the window comparison is the
normalized natural linear isomorphism.  The rest of the counterexample is fully proved:

* Point model `Pt = VFC.Rn 0`, trivial rank-zero bundle, orientation `o0`, section `s0 = 0`.
  All manifold/bundle instances, `orientedPair`, `zeros s0 = univ`, and `regular s0` are proved.
* `isSectionLift_two_smul`: if `z` is a section lift then `(2 : ℚ) • z` is one.  The witness is
  the same atlas with both `SectionModelComparison.κ` and `.κrel` composed with the explicit
  invertible map `twoMap` (`x ↦ 2 • x`), which is permitted because `SectionLiftAt` only
  existentially quantifies an arbitrary isomorphism `C.κ` and an arbitrary `C.κrel`.
* `comparePerturbations` gives `z` and `2 • z` as lifts; `SectionAgreement` uniqueness forces
  the same realizing class `v` for both.  Evaluating `IsWindowShadow` at the window and
  polyhedron `W = K = zeros s0 = univ` gives `v.val W = polyhedralImage _ z` and
  `= polyhedralImage _ (2 • z)`.  `PolyhedralComparisonStatement` supplies a ℚ-linear
  equivalence `e` with `e w = polyhedralImage _ w`, hence `e z = 2 • e z`, so `e z = 0` and
  `v.val W = 0`.
* On the other hand `VFC.regular_fundamental`, `VFC.regular_reduction`, and the machine-checked
  `point_fundamental_ne_zero` show `v.val W = c` for the fundamental class `c` of the point and
  `c ≠ 0` (`point_fundamental_ne_zero` uses `VFC`'s `d_one` plus
  `LocalExcision.homologyπ_eq_zero`).  Contradiction.

Suggested fix (unchanged from the earlier report): constrain the comparison `κ` in
`SectionLiftAt` to be the normalized comparison of (5.0.2) (or make `κrel` determined by `κ`
and compatible with the model), so that multiplying `κ`, `κrel` by 2 is no longer a valid
`SectionModelComparison`.  `SectionComparisonStatement` itself only asserts `∃ C`, so it is not
affected by this counterexample.
