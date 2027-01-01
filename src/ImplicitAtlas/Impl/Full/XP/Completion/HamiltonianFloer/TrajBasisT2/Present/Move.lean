import ImplicitAtlas.Impl.Full.HF.JointGromov.Compatibility
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Marks

/-!
# Moving auxiliary marks along an isomorphism of Floer trajectories

An isomorphism of two Floer trajectories induces homeomorphisms of the normalizations and of the
glued curves. A presentation of the first domain composed with them is a presentation of the
second one with the same marked curve, so rigid auxiliary marks move to the other representative
without changing the compactified graph in the product with the universal curve.
-/

set_option linter.all false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

noncomputable section

open scoped Classical Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM ImplicitAtlas.Full.HF

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Move

/-- A holomorphic self-map of the Riemann sphere is analytic. -/
theorem analytic_of_holomorphic {f : AN.RiemannSphere → AN.RiemannSphere}
    (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f) : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨hf.continuous.continuousAt, ?_⟩
  simp only [mfld_simps]
  have hopen : IsOpen ((chartAt ℂ x).target ∩
      (chartAt ℂ x).symm ⁻¹' (f ⁻¹' (chartAt ℂ (f x)).source)) :=
    (chartAt ℂ x).isOpen_inter_preimage_symm
      ((chartAt ℂ (f x)).open_source.preimage hf.continuous)
  have hmem : chartAt ℂ x x ∈ (chartAt ℂ x).target ∩
      (chartAt ℂ x).symm ⁻¹' (f ⁻¹' (chartAt ℂ (f x)).source) := by
    refine ⟨(chartAt ℂ x).map_source (mem_chart_source ℂ x), ?_⟩
    show f ((chartAt ℂ x).symm (chartAt ℂ x x)) ∈ (chartAt ℂ (f x)).source
    rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
    exact mem_chart_source ℂ (f x)
  have hd : DifferentiableOn ℂ (chartAt ℂ (f x) ∘ f ∘ (chartAt ℂ x).symm)
      ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' (f ⁻¹' (chartAt ℂ (f x)).source)) := by
    intro z hz
    have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ x).symm z :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) hz.1
    have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ (f x)) (f ((chartAt ℂ x).symm z)) :=
      mdifferentiableAt_atlas (chart_mem_atlas ℂ (f x)) hz.2
    have h3 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ (f x) ∘ f ∘ (chartAt ℂ x).symm) z :=
      h2.comp z ((hf _).comp z h1)
    exact (mdifferentiableAt_iff_differentiableAt.1 h3).differentiableWithinAt
  exact (hd.analyticAt (hopen.mem_nhds hmem)).contDiffAt

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M] {symp : AN.SymplecticStructure I M}
  {n : ℕ} {σ : AN.FloerHamiltonianSimplex symp n} {γm : σ.Orbit 0}
  {γp : σ.Orbit (Fin.last n)} {k r : ℕ} {a b : FloerTrajectoryData σ γm γp k}

/-- The inverse of the map of normalizations. -/
def preInv (g : FloerTrajectoryData.Iso a b) (q : b.tree.Preimage) : a.tree.Preimage :=
  (g.branch.symm q.1, (g.mob (g.branch.symm q.1)).symm q.2)

theorem preInv_pre (g : FloerTrajectoryData.Iso a b) (q : a.tree.Preimage) :
    preInv g (preimageMap g.branch g.mob q) = q := by
  obtain ⟨c, x⟩ := q
  simp [preInv, preimageMap]

theorem pre_preInv (g : FloerTrajectoryData.Iso a b) (q : b.tree.Preimage) :
    preimageMap g.branch g.mob (preInv g q) = q := by
  obtain ⟨c, x⟩ := q
  simp [preInv, preimageMap]

theorem continuous_pre (g : FloerTrajectoryData.Iso a b) :
    Continuous (preimageMap (T := a.tree) (T' := b.tree) g.branch g.mob) :=
  continuous_prod_of_discrete_left.2 fun c =>
    (continuous_const (y := g.branch c)).prod_mk (g.mob_holomorphic c).continuous

theorem continuous_preInv (g : FloerTrajectoryData.Iso a b) : Continuous (preInv g) :=
  continuous_prod_of_discrete_left.2 fun c =>
    (continuous_const (y := g.branch.symm c)).prod_mk
      (g.mob_symm_holomorphic (g.branch.symm c)).continuous

/-- The homeomorphism of the normalizations. -/
def preHomeo (g : FloerTrajectoryData.Iso a b) : a.tree.Preimage ≃ₜ b.tree.Preimage where
  toFun := preimageMap g.branch g.mob
  invFun := preInv g
  left_inv := preInv_pre g
  right_inv := pre_preInv g
  continuous_toFun := continuous_pre g
  continuous_invFun := continuous_preInv g

theorem glue_fwd (g : FloerTrajectoryData.Iso a b) {x y : a.tree.Preimage}
    (h : Relation.EqvGen a.tree.GlueRel x y) :
    b.tree.curveMk (preimageMap g.branch g.mob x) =
      b.tree.curveMk (preimageMap g.branch g.mob y) := by
  induction h with
  | rel x y h =>
      first
      | exact Quotient.sound (Relation.EqvGen.rel _ _ (g.glue x y h))
      | (rcases g.glue x y (Or.inl h) with h' | h'
         · exact Quotient.sound (Relation.EqvGen.rel _ _ h')
         · exact (Quotient.sound (Relation.EqvGen.rel _ _ h')).symm)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem glue_bwd (g : FloerTrajectoryData.Iso a b) {x y : b.tree.Preimage}
    (h : Relation.EqvGen b.tree.GlueRel x y) :
    a.tree.curveMk (preInv g x) = a.tree.curveMk (preInv g y) := by
  induction h with
  | rel x y h =>
      first
      | (refine Quotient.sound (Relation.EqvGen.rel _ _ (g.glue_symm _ _ ?_))
         rw [pre_preInv, pre_preInv]
         exact h)
      | (have h' : b.tree.GlueRel (preimageMap g.branch g.mob (preInv g x))
            (preimageMap g.branch g.mob (preInv g y)) := by
           rw [pre_preInv, pre_preInv]; exact h
         rcases g.glue_symm (preInv g x) (preInv g y) (Or.inl h') with hg | hg
         · exact Quotient.sound (Relation.EqvGen.rel _ _ hg)
         · exact (Quotient.sound (Relation.EqvGen.rel _ _ hg)).symm)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- The homeomorphism of the glued curves. -/
def curveHomeo (g : FloerTrajectoryData.Iso a b) : a.tree.Curve ≃ₜ b.tree.Curve where
  toFun := Quotient.lift (s := a.tree.glueSetoid)
    (fun p => b.tree.curveMk (preimageMap g.branch g.mob p)) (fun _ _ h => glue_fwd g h)
  invFun := Quotient.lift (s := b.tree.glueSetoid)
    (fun p => a.tree.curveMk (preInv g p)) (fun _ _ h => glue_bwd g h)
  left_inv := fun z => by
    refine Quotient.inductionOn (s := a.tree.glueSetoid) z (fun p => ?_)
    exact congrArg a.tree.curveMk (preInv_pre g p)
  right_inv := fun z => by
    refine Quotient.inductionOn (s := b.tree.glueSetoid) z (fun p => ?_)
    exact congrArg b.tree.curveMk (pre_preInv g p)
  continuous_toFun := Continuous.quotient_lift
    ((continuous_quot_mk (r := b.tree.glueSetoid.r)).comp (continuous_pre g)) _
  continuous_invFun := Continuous.quotient_lift
    ((continuous_quot_mk (r := a.tree.glueSetoid.r)).comp (continuous_preInv g)) _

theorem curveHomeo_mk (g : FloerTrajectoryData.Iso a b) (p : a.tree.Preimage) :
    curveHomeo g (a.tree.curveMk p) = b.tree.curveMk (preimageMap g.branch g.mob p) := rfl

theorem curveHomeo_minus (g : FloerTrajectoryData.Iso a b) :
    curveHomeo g (a.tree.markPoint 0) = b.tree.markPoint 0 := by
  have hk : 0 < k := a.tree.one_le
  have h0 : (0 : Fin (k + 1)).val < k := hk
  have ha : a.tree.markPoint 0 = a.tree.curveMk (a.tree.negPoint ⟨0, hk⟩) := dif_pos h0
  have hb : b.tree.markPoint 0 = b.tree.curveMk (b.tree.negPoint ⟨0, hk⟩) := dif_pos h0
  rw [ha, hb, curveHomeo_mk]
  refine congrArg b.tree.curveMk ?_
  change (g.branch (a.tree.main ⟨0, hk⟩), g.mob (a.tree.main ⟨0, hk⟩) (a.tree.negEnd ⟨0, hk⟩)) =
    (b.tree.main ⟨0, hk⟩, b.tree.negEnd ⟨0, hk⟩)
  rw [g.negEnd_eq, g.main_eq]

theorem curveHomeo_plus (g : FloerTrajectoryData.Iso a b) :
    curveHomeo g (a.tree.markPoint (Fin.last k)) = b.tree.markPoint (Fin.last k) := by
  have hk : 0 < k := a.tree.one_le
  have h0 : ¬ (Fin.last k).val < k := by simp
  have hk' : k - 1 < k := by omega
  have ha : a.tree.markPoint (Fin.last k) = a.tree.curveMk (a.tree.posPoint ⟨k - 1, hk'⟩) :=
    dif_neg h0
  have hb : b.tree.markPoint (Fin.last k) = b.tree.curveMk (b.tree.posPoint ⟨k - 1, hk'⟩) :=
    dif_neg h0
  rw [ha, hb, curveHomeo_mk]
  refine congrArg b.tree.curveMk ?_
  change (g.branch (a.tree.main ⟨k - 1, hk'⟩),
      g.mob (a.tree.main ⟨k - 1, hk'⟩) (a.tree.posEnd ⟨k - 1, hk'⟩)) =
    (b.tree.main ⟨k - 1, hk'⟩, b.tree.posEnd ⟨k - 1, hk'⟩)
  rw [g.posEnd_eq, g.main_eq]

/-- A presentation of the first domain presents the second one. -/
def movePresentation (g : FloerTrajectoryData.Iso a b) (P : FloerCurvePresentation a.tree) :
    FloerCurvePresentation b.tree where
  marked := P.marked
  normal := P.normal.trans (preHomeo g)
  curve := P.curve.trans (curveHomeo g)
  commute := fun x => by
    change curveHomeo g (P.curve (P.marked.curve.ν x)) = b.tree.curveMk (preHomeo g (P.normal x))
    rw [P.commute]
    rfl
  minus := by
    change curveHomeo g (P.curve (P.marked.mark 0)) = b.tree.markPoint 0
    rw [P.minus]
    exact curveHomeo_minus g
  plus := by
    change curveHomeo g (P.curve (P.marked.mark 1)) = b.tree.markPoint (Fin.last k)
    rw [P.plus]
    exact curveHomeo_plus g
  inverseHolomorphic := fun c => by
    have h := (P.inverseHolomorphic (g.branch.symm c)).comp
      (analytic_of_holomorphic (g.mob_symm_holomorphic (g.branch.symm c)))
    exact h
  forwardHolomorphic := fun c => by
    have h := (analytic_of_holomorphic (g.mob_holomorphic (g.branch.symm c))).comp_contMDiffOn
      (P.forwardHolomorphic (g.branch.symm c))
    have hset : {x : P.marked.curve.N | ((P.normal.trans (preHomeo g)) x).1 = c} =
        {x | (P.normal x).1 = g.branch.symm c} := by
      ext x
      simp only [Set.mem_setOf_eq]
      change g.branch (P.normal x).1 = c ↔ (P.normal x).1 = g.branch.symm c
      exact ⟨fun h => by rw [← h, Equiv.symm_apply_apply],
        fun h => by rw [h, Equiv.apply_symm_apply]⟩
    rw [hset]
    refine h.congr fun x hx => ?_
    have hx' : (P.normal x).1 = g.branch.symm c := hx
    change g.mob (P.normal x).1 (P.normal x).2 = g.mob (g.branch.symm c) (P.normal x).2
    rw [hx']

/-- The auxiliary marks of the first domain, read on the second one. -/
def move (g : FloerTrajectoryData.Iso a b) (L : FloerAuxMarks a.tree r) :
    FloerAuxMarks b.tree r where
  positive := L.positive
  presentation := movePresentation g L.presentation
  y := L.y
  legal := L.legal
  stable := L.stable

theorem move_rigid (g : FloerTrajectoryData.Iso a b) (L : FloerAuxMarks a.tree r)
    (hL : L.Rigid) : (move g L).Rigid := hL

theorem move_wholeGraph (D : GraphMetric (GraphSpace M n)) (g : FloerTrajectoryData.Iso a b)
    (L : FloerAuxMarks a.tree r) : a.wholeGraph D L = b.wholeGraph D (move g L) := by
  refine FloerTrajectoryData.Iso.wholeGraph_eq D g L (move g L)
    (MarkedCurve.Iso.refl L.markedCurve.val) (fun q => ?_)
  change L.presentation.curve.symm (a.tree.curveMk q) =
    L.presentation.curve.symm ((curveHomeo g).symm
      (b.tree.curveMk (preimageMap g.branch g.mob q)))
  rw [← curveHomeo_mk g q, Homeomorph.symm_apply_apply]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Move
