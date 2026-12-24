import ImplicitAtlas.Impl.Full.XP.ProjectStatement.Projections
import ImplicitAtlas.Impl.Full.FC.CalculationStatement.Matrix

/-! Actual application readouts of the single closed proposition.
These are deductions *from* its branches, not proofs of their unresolved
geometric existence hypotheses. All maps and classes retain the original
atlas, orientation, target, and MF counts. -/
noncomputable section
open scoped Classical Manifold ContDiff DirectSum TensorProduct Topology
open CategoryTheory Bundle
namespace ImplicitAtlas.Full.XP
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 400000

/-- The very same GW class has an actual atlas, one orientation system,
one virtual functional and its Steenrod lift, not two unrelated classes.
Both pushforwards are along the actual stabilization-evaluation map. -/
theorem ProjectTheorem.gw_represented (H : ProjectTheorem)
    (P : WT.Input) (J : WT.Tame P.X) :
    ∃! c : WT.Output P, ∃ (k : CompactSpace (WT.maps P J)) (t : T2Space (WT.maps P J)),
      @WT.represented P J k t c := (H.gwFull P).1 J

theorem represented_same_push_data (P : WT.Input) (J : WT.Tame P.X)
    [CompactSpace (WT.maps P J)] [T2Space (WT.maps P J)] (c : WT.Output P)
    (h : WT.represented P J c) :
    ∃ (A : WT.ChartAtlas P J) (O : GA.OrientationSystem (WT.maps P J) ℚ)
      (e : GA.ChartIdentification A ℚ O) (u : GA.UnitsAt A.lab ℚ)
      (v : WT.SourceCech P J A O →ₗ[ℚ] ℚ)
      (z : SA.SteenrodH ℚ (WT.maps P J) (WT.degree P)),
      A.boundary = ∅ ∧ WT.atlasRealization P J A O e ∧ VA.IsVFCWith A ℚ u O e v ∧
      WT.realizesLift P J A O e v z ∧
      (∀ η : WT.Output P →ₗ[ℚ] ℚ, η c = v (WT.pullTest P J A O e (WT.stEval P J) η)) ∧
      WT.SA.steenrodPush ℚ (WT.degree P) (WT.stEval P J) z = WT.singularImage P c := h

/-- Cobordism compares exactly the represented classes above. -/
theorem ProjectTheorem.gw_independence (H : ProjectTheorem) (P : WT.Input)
    (J K : WT.Tame P.X) (a b : WT.Output P) (ha : WT.IsClass P J a) (hb : WT.IsClass P K b) :
    WT.cobordism P J K ∧ a = b :=
  ⟨((H.gwFull P).2 J K).1, ((H.gwFull P).2 J K).2 a b ha hb⟩

/-- The final Floer branch supplies genuine lifts and finite orbits;
the same count matrix (FC02/EQ MF) has square-zero and a quotient
comparison (FC03/HF07), not an unrelated guessed differential. -/
theorem ProjectTheorem.floer_lifts (H : ProjectTheorem) (X : WT.ClosedTarget) :
    Nonempty (FC.Vertex X) ∧ ∀ v : FC.Vertex X,
      Nonempty (Fintype (FC.orbits X v)) ∧ Nonempty (FC.liftData X v) :=
  ⟨(H.calculation X).1, fun v => ⟨((H.calculation X).2 v).1, ((H.calculation X).2 v).2.1⟩⟩

theorem ProjectTheorem.floer_cycle_map (H : ProjectTheorem) (X : WT.ClosedTarget) (v : FC.Vertex X)
    [Fintype (FC.orbits X v)] (l : FC.liftData X v) :
    (∀ p r, FC.composedEntry X v l p r = 0) ∧
      ∃ q : LinearMap.ker (FC.differentialLinear X v l) →ₗ[FC.coeff X]
          TensorProduct ℤ (FC.coeff X) (FC.totalIntegral X),
        Function.Surjective q ∧ ∀ x, q x = 0 ↔ ∃ y, FC.differential X v l y = x.val := by
  obtain ⟨hd,hq⟩ := ((H.calculation X).2 v).2.2 l
  exact ⟨(FC.square_zero_iff_matrix X v l).mp hd,(FC.floerH_equiv_iff X v l hd).mp hq⟩

/-- The closed §10 family computation uses the original symplectic
target M; all the analytic and MF construction obligations remain outputs. -/
theorem ProjectTheorem.hf_on_target (H : ProjectTheorem)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X) :
    HF.HF08ClosedFloer M := H.hamiltonianFloer E X M

section Section
variable {B : Type} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
    {n r : ℕ} [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r))

/-- The roadmap bridge preserves the original section, its true zero
set, local Steenrod class and the actual upstream VFC.realizes witness.
The ambient agreement is part of the universal uniqueness readout. -/
theorem ProjectTheorem.section_shadow (H : ProjectTheorem) (ho : VFC.orientedPair oB oE)
    (s : VFC.Sec n r E) (d : ℕ) (hd : d + r = n) :
    ∃ z, isSectionLift oB oE s d hd z ∧
      ∃ v : VFC.LocalClass d (VFC.zeros s),
      SA.IsWindowShadow d (VFC.zeros s) z v ∧ VFC.realizes oB oE s v ∧
      ∀ w : VFC.LocalClass d (VFC.zeros s), VFC.realizes oB oE s w →
        v = w ∧ VFC.ambient s v = VFC.ambient s w := by
  obtain ⟨⟨z,hz⟩, h⟩ := H.perturbations oB oE ho s d hd
  exact ⟨z,hz,h z hz⟩

end Section
end ImplicitAtlas.Full.XP
end
