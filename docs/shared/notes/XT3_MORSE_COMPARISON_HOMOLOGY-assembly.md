# XT3_MORSE_COMPARISON_HOMOLOGY：父卡拼接代码

拆卡前已远程编译通过（四张子卡结论作为假设时推出父目标）。父卡接手时：
把 `hCELL/hCOMP/hFIN/hCELLS` 换成 `Impl/Full/MC/MorseHomologyTheorem/{CellAlgebra,Computation,RigidFinite,Cells}` 的 `proved`，
写进 `Impl/Full/MC/MorseHomologyTheorem/Proof.lean` 的 `ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.proved`。

```lean
import ImplicitAtlas.Specs.Full.MC.SmallHamiltonian
import ImplicitAtlas.Specs.Full.MC.MorseCellFiltration
import ImplicitAtlas.Specs.Full.EL.StabilizationCharts
import ImplicitAtlas.Impl.Full.MC.RationalCoefficients.Proof
import ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.Proof
import ImplicitAtlas.Impl.Full.HF.ArnoldFlow.Betti

noncomputable section
open CategoryTheory
open scoped Classical Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.MC

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

theorem glue
    (hCELL : ∀ (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (P : Type) [Fintype P] (ind : P → ℤ), (∀ p, 0 ≤ ind p) →
      ∀ (C : CellFiltration K ind) (D : RigidTrajectoryData P ind),
      (∀ (k : ℕ) (q : {p : P // ind p = ((k + 1 : ℕ) : ℤ)}),
        ∃ b ∈ C.F (k + 1) (k + 1), ∃ w ∈ C.F k k,
          (K.d (k + 1) k).hom (C.cell (k + 1) q) =
            (∑ p : {p : P // ind p = (k : ℤ)}, reverseCount D q.1 p.1 • C.cell k p) +
              (K.d (k + 1) k).hom b + w) →
      ∃ hc : CancellationStatement D, ∀ n : ℕ,
        Nonempty (↥((Comparison.down D hc).homology n) ≃+ ↥(K.homology n)))
    (hCOMP : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (P : Type) [Fintype P] (ind : P → ℤ),
      (∀ p, 0 ≤ ind p) → (∀ p, ind p ≤ (Module.finrank ℝ E : ℤ)) →
      ∀ (D : RigidTrajectoryData P ind) (hc : CancellationStatement D),
      (∀ n : ℕ, Nonempty (↥((Comparison.down D hc).homology n) ≃+ ↥(Comparison.HZ X n))) →
      Comparison.Computation M D)
    (hFIN : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (J : CompatibleJ M) (f : X → ℝ) (F : GradientFlow J f),
      IsMorseSmale F → ∀ (Λ : Type) (a b : X × Λ), a.1 ∈ criticalLocus E f → b.1 ∈ criticalLocus E f →
      morseIndex E f a.1 = morseIndex E f b.1 + 1 →
      CompactSpace (MorseSpace J f 0 Λ a b) ∧ DiscreteTopology (MorseSpace J f 0 Λ a b))
    (hCELLS : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (J : CompatibleJ M) (f : X → ℝ) (F : GradientFlow J f),
      IsMorseSmale F → ∀ (I A : Type) [Fintype I] (lab : I → X × A) (e : I ≃ ↥(criticalLocus E f)),
      (∀ i, (lab i).1 = (e i).val) → (∀ i j, (lab i).2 = (lab j).2) →
      ∃ C : CellFiltration (Comparison.chains X ℤ) (vertexIndex E f lab),
      ∃ ε : ∀ q p : I, vertexIndex E f lab q - vertexIndex E f lab p = 1 →
          MorseSpace J f 0 A (lab q) (lab p) → ℤ,
        (∀ q p h u, ε q p h u = 1 ∨ ε q p h u = -1) ∧
        ∀ (k : ℕ) (q : {i : I // vertexIndex E f lab i = ((k + 1 : ℕ) : ℤ)}),
          ∃ b ∈ C.F (k + 1) (k + 1), ∃ w ∈ C.F k k,
            ((Comparison.chains X ℤ).d (k + 1) k).hom (C.cell (k + 1) q) =
              (∑ p : {i : I // vertexIndex E f lab i = (k : ℤ)},
                (∑ᶠ u : MorseSpace J f 0 A (lab q.1) (lab p.1),
                  ε q.1 p.1 (by have h1 := q.2; have h2 := p.2; omega) u) • C.cell k p) +
              ((Comparison.chains X ℤ).d (k + 1) k).hom b + w) :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
      Comparison.StandardMorse M := by
  intro E _ _ X _ _ M
  haveI := M.symp.finite
  refine ⟨ImplicitAtlas.Impl.Full.MC.RationalCoefficients.proved, ?_⟩
  intro J f F hF
  have hfin : (criticalLocus E f).Finite :=
    ((ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.proved E X M).2.1) f hF.1
  refine ⟨hfin, ?_⟩
  intro I A _ lab e he hl
  obtain ⟨C, ε, hε, hb⟩ := hCELLS E X M J f F hF I A lab e he hl
  have hcrit : ∀ i, (lab i).1 ∈ criticalLocus E f := fun i => by
    rw [he]; exact (e i).2
  have hrig : ∀ q p : I, vertexIndex E f lab q - vertexIndex E f lab p = 1 →
      CompactSpace (MorseSpace J f 0 A (lab q) (lab p)) ∧
        DiscreteTopology (MorseSpace J f 0 A (lab q) (lab p)) := by
    intro q p h
    refine hFIN E X M J f F hF A (lab q) (lab p) (hcrit q) (hcrit p) ?_
    unfold vertexIndex at h
    omega
  have hline : ∀ i, Nonempty (negativeHessianLine J f (lab i).1 ≃ₗ[ℤ] ℤ) := by
    intro i
    have h1 : Module.finrank ℝ (Module.Dual ℝ (EL.topRealForms
        ↥(hessianDirections J f (lab i).1 (Set.Iio 0)))) = 1 := by
      haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) (lab i).1) :=
        inferInstanceAs (FiniteDimensional ℝ E)
      rw [Subspace.dual_finrank_eq]
      exact EL.DetFrame.forms_rank _
    have h0 : 0 < Module.finrank ℝ (Module.Dual ℝ (EL.topRealForms
        ↥(hessianDirections J f (lab i).1 (Set.Iio 0)))) := by rw [h1]; exact one_pos
    haveI := Module.nontrivial_of_finrank_pos h0
    obtain ⟨v, hv⟩ := exists_ne (0 : Module.Dual ℝ (EL.topRealForms
        ↥(hessianDirections J f (lab i).1 (Set.Iio 0))))
    haveI : FiniteDimensional ℝ (Module.Dual ℝ (EL.topRealForms
        ↥(hessianDirections J f (lab i).1 (Set.Iio 0)))) :=
      Module.finite_of_finrank_pos h0
    exact ⟨EL.orientationEvalEquiv h1 v hv⟩
  let basis := fun i => Classical.choice (hline i)
  let unit := fun q p h u => (Int.isUnit_iff.mpr (hε q p h u)).unit
  let T : Comparison.Descents J f lab :=
    { compact := fun q p h => (hrig q p h).1
      discrete := fun q p h => (hrig q p h).2
      basis := basis
      transport := fun q p h u =>
        (basis q).trans ((LinearEquiv.smulOfUnit (unit q p h u)).trans (basis p).symm) }
  have hsign : ∀ p q (h : vertexIndex E f lab q - vertexIndex E f lab p = 1)
      (u : MorseSpace J f 0 A (lab q) (lab p)), T.data.sign p q h u = ε q p h u := by
    intro p q h u
    show basis p ((basis p).symm ((unit q p h u) • (basis q) ((basis q).symm 1))) = ε q p h u
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, Units.smul_def,
      IsUnit.unit_spec, smul_eq_mul, mul_one]
  have hrev : ∀ q p : I, ∀ h : vertexIndex E f lab q - vertexIndex E f lab p = 1,
      reverseCount T.data q p = ∑ᶠ u : MorseSpace J f 0 A (lab q) (lab p), ε q p h u := by
    intro q p h
    haveI := (hrig q p h).1
    haveI := (hrig q p h).2
    rw [finsum_eq_sum_of_fintype]
    unfold reverseCount morseCoefficient
    rw [dif_pos h]
    exact Finset.sum_congr rfl fun u _ => hsign p q h u
  have h0 : ∀ i, 0 ≤ vertexIndex E f lab i := fun i => Int.natCast_nonneg _
  have hN : ∀ i, vertexIndex E f lab i ≤ (Module.finrank ℝ E : ℤ) := fun i => by
    unfold vertexIndex
    exact_mod_cast ImplicitAtlas.Full.HF.morseIndex_le_dim (E := E) f (lab i).1
  obtain ⟨hc, hiso⟩ := hCELL (Comparison.chains X ℤ) I (vertexIndex E f lab) h0 C T.data
    (fun k q => by
      obtain ⟨b, hbm, w, hw, heq⟩ := hb k q
      have hsum : (∑ p : {i : I // vertexIndex E f lab i = (k : ℤ)},
            (∑ᶠ u : MorseSpace J f 0 A (lab q.1) (lab p.1),
              ε q.1 p.1 (by have h1 := q.2; have h2 := p.2; omega) u) • C.cell k p) =
          ∑ p : {i : I // vertexIndex E f lab i = (k : ℤ)},
            reverseCount T.data q.1 p.1 • C.cell k p :=
        Finset.sum_congr rfl fun p _ => by
          rw [hrev q.1 p.1 (by have h1 := q.2; have h2 := p.2; omega)]
      exact ⟨b, hbm, w, hw, by rw [heq, hsum]⟩)
  exact ⟨T, hCOMP E X M I (vertexIndex E f lab) h0 hN T.data hc hiso⟩
```
