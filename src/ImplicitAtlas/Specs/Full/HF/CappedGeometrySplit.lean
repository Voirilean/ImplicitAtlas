import ImplicitAtlas.Specs.Full.HF.HamiltonianFloerSplit

/-!
# Flat split specification for `XT3_HF_CAPPED_GEOMETRY`

Decomposes `ImplicitAtlas.Full.HF.HamiltonianFloerSplit.CappedGeometryStep`
(Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
pseudo-holomorphic curves*, arXiv:1309.2370v6, Defs. 10.1.1–10.1.2, 10.2.1,
10.2.3(i)–(iii), §10.5, pp. 101–103, 106) into six mutually independent flat `PROOF`
obligations with explicit hypothesis currying and zero shared-witness quantifier inversion:

1. `SphereTriangleStep` (`XT3_HF_CAP_SPHERE_TRIANGLE`): Pardon Defs. 10.1.1, 10.2.1 & App. C.1,
   `SphereImageStatement X ∧ TriangleStatement X` for any topological space `X`.
2. `FlowStep` (`XT3_HF_CAP_FLOW`): Pardon Def. 10.1.2, `FlowStatement M` for any closed
   symplectic manifold `M`.
3. `CoverStep` (`XT3_HF_CAP_COVER`): Pardon Def. 10.1.1, `CoverStatement M` under
   `ContinuationAll` and `SphereTriangleAll`.
4. `AreaActionStep` (`XT3_HF_CAP_AREA_ACTION`): Pardon Def. 10.2.3(iii), existence/uniqueness
   of `AreaPeriod` and `actionValue` and the action recapping formula `t - s = r a`.
5. `CZLinearStep` (`XT3_HF_CAP_CZ_LINEAR`): Pardon Def. 10.2.3(ii) & §10.5, linear symplectic
   Robbin–Salamon / Conley–Zehnder index theory on `CZ.V n = Fin n → ℂ` (existence/uniqueness,
   homotopy invariance with nondegenerate right endpoint, and unitary loop shift `ΔCZ = 2w`).
6. `CZGeomStep` (`XT3_HF_CAP_CZ_GEOM`): Pardon Def. 10.2.3(ii), geometric existence/uniqueness
   of `conleyZehnder` and the recapping shift `j - i = 2 c₁(a)` on closed symplectic manifolds.

The remaining two short obligations (`∃! c, ChernPeriod D M c` from
`GW.FirstChernPairing.Basic.proved` and `ContinuationAll`, and `CellsGiveSimplices M n` from
`FlowStatement M`) are proved directly in the parent reduction module
`Impl/Full/XP/Completion/HamiltonianFloer/CappedGeometry/Basic.lean`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff

namespace ImplicitAtlas.Full.HF.CappedGeometrySplit

open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.HamiltonianFloerSplit

/-- Uncurried spherical Hurewicz image and triangular cap comparison (Pardon Defs. 10.1.1,
10.2.1 & App. C.1). -/
noncomputable def SphereTriangleAll : Prop :=
  ∀ (X : Type) [TopologicalSpace X], SphereImageStatement X ∧ TriangleStatement X

/-- Uncurried time-dependent Hamiltonian flow existence, uniqueness, and periodic orbit
correspondence on closed symplectic manifolds (Pardon Def. 10.1.2). -/
noncomputable def FlowAll : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
    FlowStatement M

/-- Uncurried covering-space and deck-transformation geometry of `CappedLoop`
(Pardon Def. 10.1.1). -/
noncomputable def CoverAll : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
    CoverStatement M

/-- Symplectic area period, symplectic action existence/uniqueness, and action recapping
on a closed symplectic manifold (Pardon Def. 10.2.3(iii)). -/
noncomputable def AreaActionOn
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    (M : GW.ClosedSymplectic E X) : Prop :=
  ∀ (D : DiskChain) (x : X),
    (∃! r : sphereGroup D x →+ ℝ, AreaPeriod D M r) ∧
    (∀ (H : Hamiltonian M) (F : Flow H), Regular F → ∀ p : P_H D H x,
      ∃! a, actionValue D p a) ∧
    (∀ (r : sphereGroup D x →+ ℝ), AreaPeriod D M r →
      ∀ (H : Hamiltonian M) (F : Flow H), Regular F →
      ∀ (a : sphereGroup D x) (p q : P_H D H x), Recaps D a p.val q.val →
      ∀ s t, actionValue D p s → actionValue D q t → t - s = r a)

/-- Uncurried symplectic area period and action recapping across closed symplectic manifolds. -/
noncomputable def AreaActionAll : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
    AreaActionOn M

/-- Pure linear-algebraic Conley–Zehnder index theory on `CZ.V n = Fin n → ℂ`
(Robbin–Salamon crossing form, Pardon Def. 10.2.3(ii) & §10.5):
1. Existence and uniqueness of `CZ.index A k` for any continuous symplectic path with `A 0 = id`
   and nondegenerate right endpoint `¬ CZ.crossing A 1`.
2. Homotopy invariance across continuous families of symplectic paths fixing `id` at `0` and
   remaining nondegenerate at `1`.
3. Unitary loop shift: left-multiplying by a closed unitary loop `U : [0, 1] → U(n)` (and
   right-multiplying by `(U 0)⁻¹`) shifts `CZ.index` by `2 w`, where `w` is the winding number
   of `det_ℂ (U t)`. -/
noncomputable def CZLinearAll : Prop :=
  ∀ (n : ℕ),
    (∀ (A : ℝ → CZ.Mat n),
      (∀ v, ContinuousOn (fun t => A t v) (Set.Icc 0 1)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (A t)) →
      A 0 = LinearMap.id → ¬ CZ.crossing A 1 →
      ∃! k : ℤ, CZ.index A k) ∧
    (∀ (B : ℝ → ℝ → CZ.Mat n),
      (∀ v, ContinuousOn (fun p : ℝ × ℝ => B p.1 p.2 v) (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (B s t)) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, B s 0 = LinearMap.id ∧ ¬ CZ.crossing (B s) 1) →
      ∀ i j : ℤ, CZ.index (B 0) i → CZ.index (B 1) j → i = j) ∧
    (∀ (A : ℝ → CZ.Mat n) (U : ℝ → (CZ.V n ≃ₗ[ℂ] CZ.V n)) (θ : ℝ → ℝ) (w : ℤ),
      (∀ v, ContinuousOn (fun t => A t v) (Set.Icc 0 1)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (A t)) →
      A 0 = LinearMap.id → ¬ CZ.crossing A 1 →
      (∀ v, ContinuousOn (fun t => (U t v : CZ.V n)) (Set.Icc 0 1)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic ((U t).toLinearMap.restrictScalars ℝ)) →
      U 1 = U 0 →
      ContinuousOn θ (Set.Icc 0 1) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp ((θ t : ℂ) * Complex.I) = LinearMap.det (U t).toLinearMap) →
      θ 1 - θ 0 = 2 * Real.pi * (w : ℝ) →
      ∀ i j : ℤ, CZ.index A i →
        CZ.index (fun t =>
          (((U t).toLinearMap.restrictScalars ℝ).comp (A t)).comp
            ((U 0).symm.toLinearMap.restrictScalars ℝ)) j →
        j - i = 2 * w)

/-- Geometric Conley–Zehnder grading existence/uniqueness and recapping shift `j - i = 2 c₁(a)`
on a closed symplectic manifold (Pardon Def. 10.2.3(ii)). -/
noncomputable def CZGeomOn
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    (M : GW.ClosedSymplectic E X) : Prop :=
  ∀ (D : DiskChain) (x : X),
    (∀ (H : Hamiltonian M) (F : Flow H), Regular F → ∀ p : P_H D H x,
      ∃! k, conleyZehnder D F p k) ∧
    (∀ (c : sphereGroup D x →+ ℤ), ChernPeriod D M c →
      ∀ (H : Hamiltonian M) (F : Flow H), Regular F →
      ∀ (a : sphereGroup D x) (p q : P_H D H x), Recaps D a p.val q.val →
      ∀ i j, conleyZehnder D F p i → conleyZehnder D F q j → j - i = 2 * c a)

/-- Uncurried geometric Conley–Zehnder grading and Chern recapping shift. -/
noncomputable def CZGeomAll : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
    CZGeomOn M

/-! ### The six flat child obligations -/

/-- Child 1 (`XT3_HF_CAP_SPHERE_TRIANGLE`): Pardon Defs. 10.1.1, 10.2.1 & App. C.1. -/
noncomputable def SphereTriangleStep : Prop := SphereTriangleAll

/-- Child 2 (`XT3_HF_CAP_FLOW`): Pardon Def. 10.1.2. -/
noncomputable def FlowStep : Prop := FlowAll

/-- Child 3 (`XT3_HF_CAP_COVER`): Pardon Def. 10.1.1. -/
noncomputable def CoverStep : Prop := ContinuationAll → SphereTriangleAll → CoverAll

/-- Child 4 (`XT3_HF_CAP_AREA_ACTION`): Pardon Def. 10.2.3(iii). -/
noncomputable def AreaActionStep : Prop := ContinuationAll → SphereTriangleAll → AreaActionAll

/-- Child 5 (`XT3_HF_CAP_CZ_LINEAR`): Pardon Def. 10.2.3(ii) & §10.5. -/
noncomputable def CZLinearStep : Prop := CZLinearAll

/-- Child 6 (`XT3_HF_CAP_CZ_GEOM`): Pardon Def. 10.2.3(ii). -/
noncomputable def CZGeomStep : Prop :=
  ContinuationAll → SphereTriangleAll → FlowAll → CZLinearAll → CZGeomAll

end ImplicitAtlas.Full.HF.CappedGeometrySplit
end
