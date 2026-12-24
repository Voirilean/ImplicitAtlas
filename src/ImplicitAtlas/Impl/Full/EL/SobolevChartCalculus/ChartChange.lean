import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev

namespace ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus

open MeasureTheory

/-- In addition to smoothness of the forward map on `U`, a chart change has
open image and a smooth inverse on that image. This is an actual geometric
condition on coordinates, not a Sobolev estimate. -/
def HasSmoothChartInverse (U : Set PlaneCoord) (Φ : PlaneCoord → PlaneCoord) : Prop :=
  IsOpen (Φ '' U) ∧
    ∃ Ψ : PlaneCoord → PlaneCoord,
      (∀ r : ℕ, ContDiffOn ℝ r Ψ (Φ '' U)) ∧ Set.LeftInvOn Ψ Φ U

/-- A left inverse on the domain is automatically a two-sided inverse
between the domain and the actual image. In particular the corrected
hypothesis cannot merely choose an unrelated smooth map. -/
theorem HasSmoothChartInverse.twoSided {U : Set PlaneCoord} {Φ : PlaneCoord → PlaneCoord}
    (h : HasSmoothChartInverse U Φ) :
    IsOpen (Φ '' U) ∧ ∃ Ψ : PlaneCoord → PlaneCoord,
      (∀ r : ℕ, ContDiffOn ℝ r Ψ (Φ '' U)) ∧ Set.LeftInvOn Ψ Φ U ∧
        Set.MapsTo Ψ (Φ '' U) U ∧
        (∀ y ∈ Φ '' U, Φ (Ψ y) = y) ∧ Set.InjOn Φ U := by
  obtain ⟨ho, Ψ, hsm, hinv⟩ := h
  refine ⟨ho, Ψ, hsm, hinv, ?_, ?_, ?_⟩
  · rintro y ⟨x, hx, rfl⟩
    rw [hinv hx]
    exact hx
  · rintro y ⟨x, hx, rfl⟩
    rw [hinv hx]
  · intro x hx y hy eq
    have hh := congrArg Ψ eq
    rw [hinv hx, hinv hy] at hh
    exact hh

theorem hasSmoothChartInverse_id (U : Set PlaneCoord) (hU : IsOpen U) :
    HasSmoothChartInverse U id := by
  refine ⟨?_, id, ?_, ?_⟩
  · simpa using hU
  · intro r
    exact contDiff_id.contDiffOn
  · intro x hx
    rfl

/-- A smooth constant map on the plane is not a chart change. In particular it
cannot be used to transport an almost-everywhere Sobolev representative. -/
theorem not_hasSmoothChartInverse_const (y : PlaneCoord) :
    ¬ HasSmoothChartInverse Set.univ (fun _ => y) := by
  rintro ⟨_, Ψ, _, h⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne PlaneCoord
  have ha : Ψ y = a := h (Set.mem_univ a)
  have hb : Ψ y = b := h (Set.mem_univ b)
  exact hab (ha.symm.trans hb)

/-- The precise measure-theoretic mechanism of the two independently
machine-verified old counterexamples: a point spike is zero a.e. before
pullback but constantly one after a constant pullback. -/
theorem constantPullback_losesAE :
    ∃ f : PlaneCoord → ℝ, f =ᵐ[MeasureTheory.volume] (fun _ => 0) ∧
      (∀ x : PlaneCoord, f ((fun _ : PlaneCoord => (0 : PlaneCoord)) x) = 1) := by
  classical
  let f : PlaneCoord → ℝ := fun x => if x = 0 then 1 else 0
  refine ⟨f, ?_, ?_⟩
  · have h : ∀ᵐ x : PlaneCoord ∂MeasureTheory.volume, x ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [h] with x hx
    simp [f, hx]
  · intro x
    simp [f]

/-- The genuine coordinate transitions of a smooth normalized atlas meet
the corrected hypothesis using the opposite chart transition as inverse. -/
theorem hasSmoothChartInverse_chartChange {Surf A ι : Type*}
    [TopologicalSpace Surf] [Fintype ι] [DecidableEq ι]
    (S : ChartSystem Surf A) (T : BundleCocycle S ι)
    (h : SmoothNormalizedAtlas S T) (a b : A) :
    HasSmoothChartInverse ((S.chart a).symm.trans (S.chart b)).source
      (fun y => S.chart b ((S.chart a).symm y)) := by
  let e := (S.chart a).symm.trans (S.chart b)
  have himage : (fun y => S.chart b ((S.chart a).symm y)) '' e.source = e.target := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact e.map_source hx
    · intro hy
      exact ⟨e.symm y, e.map_target hy, e.right_inv hy⟩
  have htarget : IsOpen e.target := by
    change IsOpen ((S.chart b).target ∩ (S.chart b).symm ⁻¹' (S.chart a).source)
    exact (h.1 b).2.2.isOpen_inter_preimage (S.isOpen_target b) (h.1 a).1
  change IsOpen ((fun y => S.chart b ((S.chart a).symm y)) '' e.source) ∧ _
  rw [himage]
  refine ⟨htarget, (fun y => S.chart a ((S.chart b).symm y)), ?_, ?_⟩
  · intro r
    exact (h.2 b a).1 r
  · intro y hy
    exact e.left_inv hy

end ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
