import ImplicitAtlas.Specs.Full.SA.SectionAtlas
import ImplicitAtlas.Impl.PhaseOne.Sections.FiniteCover.Result
import ImplicitAtlas.Impl.PhaseOne.Sections.Transversality.Result
import ImplicitAtlas.Impl.Full.GA.Restriction.Subatlas

/-!
# Finite section atlases (card SA06A)

* `exists_finite_sectionAtlas`: for a boundaryless base and compact `s⁻¹(0)`, finitely many
  thickening data already form an implicit atlas, by `PhaseOne.finiteRegularCover` and
  `PhaseOne.atlasOfRegularCover`.
* `finiteSubfamilyClaim`: finite subatlases of the section atlas exist, by the `GA` theorem.
-/

open Bundle
open scoped Manifold ContDiff Topology

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace ImplicitAtlas.Full.SA

section Finite

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} {k : ι → ℕ} (s : VFC.Sec n r E) (D : Thickening n r E k)

open Classical in
/-- The data of a mainline thickening, with the bundle maps extended by zero off `V_α`. -/
def thickeningData (a : ι) : ThickeningDatum 𝓘(ℝ, VFC.Rn n) r E where
  dim := k a
  V := D.V a
  isOpen_V := D.isOpen_V a
  L x := if x ∈ D.V a then D.L a x else 0
  eq_zero_of_not_mem _ hx := if_neg hx
  smooth := (D.smooth a).congr fun p hp => by
    have hp' : p.1 ∈ D.V a := hp
    simp only [if_pos hp']

/-- Normalising the bundle maps off `V_α` keeps a regular cover. -/
theorem regularCover_thickeningData (h : regularCover s D) :
    regularCover s (toThickening (thickeningData D)) := by
  intro x hx
  obtain ⟨I, hmem, hreg⟩ := h x hx
  have hV0 : ∀ a ∈ I, x ∈ D.V a := (mem_thickSpace_zero s D I x hx).1 hmem
  have hmem' : (x, (0 : Obs k I)) ∈ thickSpace s (toThickening (thickeningData D)) I :=
    (mem_thickSpace_zero s (toThickening (thickeningData D)) I x hx).2 hV0
  refine ⟨I, hmem', ?_⟩
  have heq : thickVertical s (toThickening (thickeningData D)) I (x, (0 : Obs k I)) =
      thickVertical s D I (x, 0) := by
    unfold thickVertical
    refine Filter.EventuallyEq.fderiv_eq ?_
    have hc : ContinuousAt (fun u : VFC.Rn n × Obs k I => (chartAt (VFC.Rn n) x).symm u.1)
        (chartAt (VFC.Rn n) x x, 0) :=
      ContinuousAt.comp (g := (chartAt (VFC.Rn n) x).symm)
        (f := fun u : VFC.Rn n × Obs k I => u.1)
        ((chartAt (VFC.Rn n) x).continuousAt_symm (mem_chart_target _ x)) continuousAt_fst
    have ho : IsOpen (⋂ a ∈ I, D.V a) := isOpen_biInter_finset fun a _ => D.isOpen_V a
    have hx0 : (chartAt (VFC.Rn n) x).symm (chartAt (VFC.Rn n) x x) ∈ ⋂ a ∈ I, D.V a := by
      rw [(chartAt (VFC.Rn n) x).left_inv (mem_chart_source _ x)]
      exact Set.mem_iInter₂.2 hV0
    filter_upwards [hc.preimage_mem_nhds (ho.mem_nhds hx0)] with u hu
    have hu' : ∀ a ∈ I, (chartAt (VFC.Rn n) x).symm u.1 ∈ D.V a := Set.mem_iInter₂.1 hu
    have he : thickEq s (toThickening (thickeningData D)) I ((chartAt (VFC.Rn n) x).symm u.1) u.2 =
        thickEq s D I ((chartAt (VFC.Rn n) x).symm u.1) u.2 := by
      unfold thickEq
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [toThickening, thickeningData, if_pos (hu' a.val a.property)]
    exact congrArg (fun w => (trivializationAt (VFC.Rn r) E x
      (TotalSpace.mk' (VFC.Rn r) ((chartAt (VFC.Rn n) x).symm u.1) w)).2) he
  show Function.Surjective (thickVertical s (toThickening (thickeningData D)) I (x, (0 : Obs k I)))
  rw [heq]
  exact hreg

/-- **Definition 5.3.1, finite form**: finitely many thickening data form an implicit atlas of
dimension `dim B - rank E` on the compact zero set. -/
theorem exists_finite_sectionAtlas (hc : IsCompact (VFC.zeros s)) :
    ∃ m : ℕ, Nonempty (SectionDataAtlas s (Fin m)) := by
  obtain ⟨m, k, D, h⟩ := PhaseOne.finiteRegularCover s hc
  exact ⟨m, ⟨⟨thickeningData D, PhaseOne.atlasOfRegularCover s hc _
    (regularCover_thickeningData s D h)⟩⟩⟩

end Finite

section Subfamily

variable {B : Type} [TopologicalSpace B] [T2Space B]
  {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [ChartedSpace HB B] [IsManifold IB ∞ B] {r : ℕ}
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E IB]
  {ι : Type} [DecidableEq ι]
  (s : ContMDiffSection IB (VFC.Rn r) ∞ E) (φ : ι → ThickeningDatum IB r E)

/-- The section atlas with boundary has a finite subatlas. -/
theorem finiteSubfamilyClaim [CompactSpace ↥(famZeros s)] : FiniteSubfamilyClaim s φ :=
  fun _ => GA.finiteSubatlasExists _

end Subfamily

end ImplicitAtlas.Full.SA
end
