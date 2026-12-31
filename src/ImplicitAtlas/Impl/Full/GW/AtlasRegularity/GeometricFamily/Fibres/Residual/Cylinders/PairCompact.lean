import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders.BaseMap

/-!
# Compact Containment of `(flatPlane, neckField)` in `nodeDom`

Proves `pair_compact_in_nodeDom`: for `x ∈ S.dom R p`, the image of `{y | valid (p.1 j) (y 1)}`
under `y ↦ (flatPlane g p j b y, g.neckField p (S.fld p x) j b y)` lies in a compact subset of
the open domain `nodeDom g j`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders

set_option maxHeartbeats 2500000

/-- For `x ∈ S.dom R p`, the pair `(flatPlane g p j b y, g.neckField p (S.fld p x) j b y)` on
`{y | valid (p.1 j) (y 1)}` lies in a compact subset of `nodeDom g j`. -/
theorem pair_compact_in_nodeDom {I : Context} {g : G I} {S : FiberSpaces g}
    (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) {R : ℝ}
    {x : S.X p} (hx_dom : x ∈ S.dom R p)
    (j : Fin g.D.N) (b : Bool)
    (hper_u : ∀ y : PlaneCoord, valid (p.1 j) (y 1) →
      flatPlane g p j b (y + planeDir 0) = flatPlane g p j b y)
    (hper_ξ : ∀ y : PlaneCoord, valid (p.1 j) (y 1) →
      g.neckField p (S.fld p x) j b (y + planeDir 0) = g.neckField p (S.fld p x) j b y)
    (hcont_u : ContinuousOn (flatPlane g p j b) {y | valid (p.1 j) (y 1)})
    (hcont_ξ : ContinuousOn (g.neckField p (S.fld p x) j b) {y | valid (p.1 j) (y 1)})
    (hlim0 : p.1 j = 0 →
      (∀ ε > 0, ∃ M : ℝ, ∀ y : PlaneCoord, 0 ≤ y 1 → M ≤ y 1 →
        ‖flatPlane g p j b y‖ < ε) ∧
      ∃ c_node : I.R, (0, c_node) ∈ nodeDom g j ∧
        ∀ ε > 0, ∃ M : ℝ, ∀ y : PlaneCoord, 0 ≤ y 1 → M ≤ y 1 →
          ‖g.neckField p (S.fld p x) j b y - c_node‖ < ε) :
    ∃ K : Set (I.R × I.R), IsCompact K ∧ K ⊆ nodeDom g j ∧
      ∀ y : PlaneCoord, valid (p.1 j) (y 1) →
        (flatPlane g p j b y, g.neckField p (S.fld p x) j b y) ∈ K := by
  have htube := hg.2.2.2.1
  have hprep := hg.2.2.2.2.1.2.2 p hp
  have hmem_dom : ∀ y : PlaneCoord, valid (p.1 j) (y 1) →
      (flatPlane g p j b y, g.neckField p (S.fld p x) j b y) ∈ nodeDom g j := by
    intro y hy
    have hpr := (hprep.2.2.2 j).2 b y hy
    have hsymm : (g.nodeFrame j).symm (flatPlane g p j b y) = g.flat p j b (y 1, y 0) := by
      simp [flatPlane]
    have hpt_inv : g.tube.pt (g.node j) (g.u p (g.c.endPt p j b y))
        ((g.nodeFrame j).symm (g.neckField p (S.fld p x) j b y)) =
        S.fld p x (g.c.endPt p j b y) := by
      have htgt : (g.node j, g.u p (g.c.endPt p j b y)) ∈ g.tube.target := by
        rw [hpr.1]; exact (htube.2.2.2.2.2.2.1 _ hpr.2.1).1
      have htgt' := (htube.2.2.2.2.2.2.2 _ _ htgt).1
      change g.tube.pt (g.node j) (g.u p (g.c.endPt p j b y))
        ((g.nodeFrame j).symm (g.nodeFrame j
          (g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j)
            (S.fld p x (g.c.endPt p j b y))))) = _
      rw [LinearEquiv.symm_apply_apply]
      exact ((htube.2.2.2.2.2.2.2 _ _ htgt').2.2.2 _).1
    refine ⟨by rw [hsymm]; exact hpr.2.1, ?_⟩
    rw [hsymm, ← hpr.1, hpt_inv]
    exact hx_dom.2.2.1 (g.c.endPt p j b y)
  have hper_pair : ∀ (m : ℤ) (y : PlaneCoord), valid (p.1 j) (y 1) →
      (flatPlane g p j b (y + (m : ℝ) • planeDir 0),
       g.neckField p (S.fld p x) j b (y + (m : ℝ) • planeDir 0)) =
      (flatPlane g p j b y, g.neckField p (S.fld p x) j b y) :=
    periodic_int_shift (U := {y : PlaneCoord | valid (p.1 j) (y 1)})
      (f := fun y => (flatPlane g p j b y, g.neckField p (S.fld p x) j b y))
      (fun m y hy => by
        change valid (p.1 j) ((y + (m : ℝ) • planeDir 0) 1)
        simpa [planeDir, EuclideanSpace.single_apply] using hy)
      (fun y hy => Prod.ext (hper_u y hy) (hper_ξ y hy))
  by_cases ha : p.1 j = 0
  · obtain ⟨hlim_u, c_node, hc_dom, hlim_ξ⟩ := hlim0 ha
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
      Metric.isOpen_iff.mp (nodeDom_isOpen hg j) (0, c_node) hc_dom
    obtain ⟨M₁, hM₁⟩ := hlim_u (r₀ / 2) (half_pos hr₀_pos)
    obtain ⟨M₂, hM₂⟩ := hlim_ξ (r₀ / 2) (half_pos hr₀_pos)
    let M₀ : ℝ := max 0 (max M₁ M₂)
    let box0 : Set PlaneCoord := {y : PlaneCoord | y 0 ∈ Icc 0 1 ∧ y 1 ∈ Icc 0 M₀}
    let K : Set (I.R × I.R) :=
      ((fun y => (flatPlane g p j b y, g.neckField p (S.fld p x) j b y)) '' box0) ∪
        closedBall (0, c_node) (r₀ / 2)
    have hbox_sub : box0 ⊆ {y : PlaneCoord | valid (p.1 j) (y 1)} := fun y hy => ⟨hy.2.1, Or.inl ha⟩
    refine ⟨K, ((isCompact_planeBox 0 M₀).image_of_continuousOn
      ((hcont_u.prod hcont_ξ).mono hbox_sub)).union (isCompact_closedBall _ _), ?_, ?_⟩
    · rintro q (⟨y, hy, rfl⟩ | hq)
      · exact hmem_dom y (hbox_sub hy)
      · exact hr₀_sub (closedBall_subset_ball (half_lt_self hr₀_pos) hq)
    · intro y hy
      by_cases hyM : y 1 ≤ M₀
      · left
        let m : ℤ := ⌊y 0⌋
        let y' : PlaneCoord := y + ((-m : ℤ) : ℝ) • planeDir 0
        have hy'1 : y' 1 = y 1 := by simp [y', planeDir, EuclideanSpace.single_apply]
        have hy'0 : y' 0 ∈ Icc 0 1 := by
          have h : y' 0 = Int.fract (y 0) := by
            rw [Int.fract]; change (y + ((-m : ℤ) : ℝ) • planeDir 0) 0 = y 0 - (⌊y 0⌋ : ℝ)
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeDir,
              EuclideanSpace.single_apply, ↓reduceIte, mul_one, Int.cast_neg, m]; ring
          rw [h]; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
        exact ⟨y', ⟨hy'0, hy'1 ▸ ⟨hy.1, hyM⟩⟩, hper_pair (-m) y hy⟩
      · right
        rw [mem_closedBall, Prod.dist_eq, max_le_iff]
        have hgt : M₀ < y 1 := lt_of_not_ge hyM
        have h1 : ‖flatPlane g p j b y‖ < r₀ / 2 :=
          hM₁ y hy.1 ((le_max_left M₁ M₂).trans ((le_max_right 0 _).trans hgt.le))
        have h2 : ‖g.neckField p (S.fld p x) j b y - c_node‖ < r₀ / 2 :=
          hM₂ y hy.1 ((le_max_right M₁ M₂).trans ((le_max_right 0 _).trans hgt.le))
        exact ⟨by simpa [dist_zero_right] using h1.le, by simpa [dist_eq_norm] using h2.le⟩
  · set S_len : ℝ := length (p.1 j)
    let box0 : Set PlaneCoord := {y : PlaneCoord | y 0 ∈ Icc 0 1 ∧ y 1 ∈ Icc 0 (6 * S_len)}
    have hbox_sub : box0 ⊆ {y : PlaneCoord | valid (p.1 j) (y 1)} := fun y hy =>
      ⟨hy.2.1, Or.inr hy.2.2⟩
    refine ⟨(fun y => (flatPlane g p j b y, g.neckField p (S.fld p x) j b y)) '' box0,
      (isCompact_planeBox 0 (6 * S_len)).image_of_continuousOn
        ((hcont_u.prod hcont_ξ).mono hbox_sub), ?_, ?_⟩
    · rintro q ⟨y, hy, rfl⟩; exact hmem_dom y (hbox_sub hy)
    · intro y hy
      let m : ℤ := ⌊y 0⌋
      let y' : PlaneCoord := y + ((-m : ℤ) : ℝ) • planeDir 0
      have hy'1 : y' 1 = y 1 := by simp [y', planeDir, EuclideanSpace.single_apply]
      have hy'0 : y' 0 ∈ Icc 0 1 := by
        have h : y' 0 = Int.fract (y 0) := by
          rw [Int.fract]; change (y + ((-m : ℤ) : ℝ) • planeDir 0) 0 = y 0 - (⌊y 0⌋ : ℝ)
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeDir,
            EuclideanSpace.single_apply, ↓reduceIte, mul_one, Int.cast_neg, m]; ring
        rw [h]; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      exact ⟨y', ⟨hy'0, hy'1 ▸ ⟨hy.1, hy.2.resolve_left ha⟩⟩, hper_pair (-m) y hy⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders
