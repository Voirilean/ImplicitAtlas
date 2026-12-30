import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata.CellLike

/-! Shrink the first factor before pulling back a cell-like stratification.
The model is defined on the whole Euclidean space or half-space. -/

noncomputable section
open Set Topology
namespace ImplicitAtlas.Full.VA.OpenRestrict

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 600000

open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata

section Relabel
variable {S S₀ M : Type} [PartialOrder S] [PartialOrder S₀] [TopologicalSpace M]
    (φ : S₀ ↪o S) (τ : Stratification M S)

theorem upper_range (hu : IsUpperSet (range φ)) : IsOpen (τ.level ⁻¹' range φ) := by
  have e : τ.level ⁻¹' range φ = ⋃ s : S₀, {x | φ s ≤ τ.level x} := by
    ext x
    simp only [mem_iUnion, mem_setOf_eq, mem_preimage]
    exact ⟨fun ⟨s, hs⟩ => ⟨s, hs.le⟩, fun ⟨s, hs⟩ => hu hs ⟨s, rfl⟩⟩
  rw [e]
  exact isOpen_iUnion fun s => τ.upper_open (φ s)

variable (hr : ∀ x, τ.level x ∈ range φ)

def relabel : Stratification M S₀ where
  level x := (hr x).choose
  upper_open s := by
    have e : {x | s ≤ (hr x).choose} = {x | φ s ≤ τ.level x} := by
      ext x
      simp only [mem_setOf_eq]
      rw [← φ.le_iff_le, (hr x).choose_spec]
    rw [e]
    exact τ.upper_open _
  boundary := φ ⁻¹' τ.boundary
  boundary_downward _ _ h ht := τ.boundary_downward (φ.monotone h) ht
  dim s := τ.dim (φ s)

theorem relabel_eq (x : M) : φ ((relabel φ τ hr).level x) = τ.level x :=
  (hr x).choose_spec

private theorem manifold_eq {A B A' B' : Set M} (hA : A = A') (hB : B = B') (k : ℤ)
    (h : IsTopologicalManifoldWithBoundary (Subtype.val ⁻¹' B : Set ↥A) k) :
    IsTopologicalManifoldWithBoundary (Subtype.val ⁻¹' B' : Set ↥A') k := by
  subst A' B'
  exact h

theorem cell_relabel {n : ℤ} (h : IsCellLike τ n) : IsCellLike (relabel φ τ hr) n := by
  refine ⟨?_, fun s => ?_⟩
  · have e : boundarySet (relabel φ τ hr) = boundarySet τ := by
      ext x
      change φ ((relabel φ τ hr).level x) ∈ τ.boundary ↔ τ.level x ∈ τ.boundary
      rw [relabel_eq]
    rw [e]
    exact h.1
  · have hc : closedStratum τ (φ s) = closedStratum (relabel φ τ hr) s := by
      ext x
      change τ.level x ≤ φ s ↔ (relabel φ τ hr).level x ≤ s
      rw [← relabel_eq φ τ hr, φ.le_iff_le]
    have hl : lowerStrata τ (φ s) = lowerStrata (relabel φ τ hr) s := by
      ext x
      change τ.level x < φ s ↔ (relabel φ τ hr).level x < s
      rw [← relabel_eq φ τ hr, φ.lt_iff_lt]
    exact manifold_eq hc hl _ (h.2 (φ s))

end Relabel

/-- Rechart the first factor through an open embedding, and the second
through the change of obstruction coordinates. -/
theorem rechart {Y Y' M E E' : Type}
    [TopologicalSpace Y] [TopologicalSpace Y'] [TopologicalSpace M]
    [TopologicalSpace E] [TopologicalSpace E']
    (i : Y' → Y) (hi : IsOpenEmbedding i)
    (q : PartialHomeomorph Y (M × E)) (L : E ≃ₜ E')
    (b : M → M) (hb : IsOpenEmbedding b) (y : Y') (hy : i y ∈ q.source)
    (hp : (q (i y)).1 ∈ range b) :
    ∃ q' : PartialHomeomorph Y' (M × E'), y ∈ q'.source ∧
      ∀ z ∈ q'.source, i z ∈ q.source ∧
        b (q' z).1 = (q (i z)).1 ∧ (q' z).2 = L (q (i z)).2 := by
  letI : Nonempty Y' := ⟨y⟩
  letI : Nonempty M := ⟨(q (i y)).1⟩
  let u := hi.toPartialHomeomorph i
  let w := hb.toPartialHomeomorph b
  have hu : ∀ z, u z = i z := fun z => congrFun hi.toPartialHomeomorph_apply z
  have hw : ∀ x, w x = b x := fun x => congrFun hb.toPartialHomeomorph_apply x
  refine ⟨u.trans (q.trans (w.symm.prod L.toPartialHomeomorph)), ?_, fun z hz => ?_⟩
  · refine ⟨mem_univ _, ?_⟩
    change u y ∈ (q.trans (w.symm.prod L.toPartialHomeomorph)).source
    rw [hu]
    have hwt : w.target = range b := hb.toPartialHomeomorph_target
    have hm : (q (i y)).1 ∈ w.target := hwt.symm ▸ hp
    exact ⟨hy, hm, mem_univ _⟩
  · have hz' : u z ∈ (q.trans (w.symm.prod L.toPartialHomeomorph)).source := hz.2
    change i z ∈ q.source ∧ b (w.symm (q (u z)).1) = (q (i z)).1 ∧
      L (q (u z)).2 = L (q (i z)).2
    rw [← hu z, ← hw]
    exact ⟨hz'.1, w.right_inv hz'.2.1, rfl⟩

section Ball
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : E) {r : ℝ}

def shrink (r : ℝ) (x : E) := p + r • (Homeomorph.unitBall x).val

theorem shrink_open (hr : 0 < r) : IsOpenEmbedding (shrink p r) :=
  (Homeomorph.addLeft p).isOpenEmbedding.comp
    ((Homeomorph.smulOfNeZero (α := E) r hr.ne').isOpenEmbedding.comp
      (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding))

theorem shrink_range (r : ℝ) : p ∈ range (shrink p r) := by
  let z : ↥(Metric.ball (0 : E) 1) := ⟨0, Metric.mem_ball_self one_pos⟩
  refine ⟨Homeomorph.unitBall.symm z, ?_⟩
  rw [shrink, Homeomorph.apply_symm_apply]
  exact (congrArg (p + ·) (smul_zero r : r • (0 : E) = 0)).trans (add_zero _)

theorem shrink_dist (hr : 0 < r) (x : E) : dist (shrink p r x) p < r := by
  have hx := Metric.mem_ball.mp (Homeomorph.unitBall x).property
  rw [dist_zero_right] at hx
  rw [shrink, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  exact (mul_lt_mul_of_pos_left hx hr).trans_eq (mul_one _)

theorem halfShrink {r : ℝ} (hr : 0 < r) (p : Ici (0 : ℝ) × E) (hp : p.1.val = 0) :
    ∃ b : Ici (0 : ℝ) × E → Ici (0 : ℝ) × E, IsOpenEmbedding b ∧ p ∈ range b ∧
      (∀ x, dist (b x) p < r) ∧ (∀ x, (b x).1.val = 0 ↔ x.1.val = 0) := by
  let a := shrink (0 : ℝ) r
  have ha : IsOpenEmbedding a := shrink_open _ hr
  have ae : ∀ x : ℝ, a x = r * ((Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ * x) := by
    intro x
    change 0 + r * ((Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ * x) = _
    rw [zero_add]
  have az : a 0 = 0 := by rw [ae, mul_zero, mul_zero]
  have h : Ici (0 : ℝ) = a ⁻¹' Ici 0 := by
    ext x
    change 0 ≤ x ↔ 0 ≤ a x
    rw [ae, mul_nonneg_iff_of_pos_left hr, mul_nonneg_iff_of_pos_left (by positivity)]
  let b := ((Ici (0 : ℝ)).restrictPreimage a) ∘ (Homeomorph.setCongr h)
  have hb : IsOpenEmbedding b := (ha.restrictPreimage _).comp (Homeomorph.setCongr h).isOpenEmbedding
  obtain ⟨z, hz⟩ := shrink_range p.2 r
  refine ⟨Prod.map b (shrink p.2 r), hb.prodMap (shrink_open p.2 hr),
    ⟨(⟨0, Set.left_mem_Ici⟩, z), Prod.ext (Subtype.ext (az.trans hp.symm)) hz⟩, fun x => ?_, fun x => ?_⟩
  · rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, shrink_dist p.2 hr x.2⟩
    change dist (a x.1.val) p.1.val < r
    rw [hp]
    exact shrink_dist _ hr _
  · change a x.1.val = 0 ↔ x.1.val = 0
    exact ⟨fun hx => ha.injective (hx.trans az.symm), fun hx => (congrArg a hx).trans az⟩

end Ball

end ImplicitAtlas.Full.VA.OpenRestrict
end
