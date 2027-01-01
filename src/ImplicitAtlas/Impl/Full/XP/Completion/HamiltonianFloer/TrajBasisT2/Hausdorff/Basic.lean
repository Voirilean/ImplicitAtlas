import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff.Caps
import ImplicitAtlas.Specs.Full.HF.TrajBasisT2Split
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajAction.MetricIndependence

/-! Assembly of the Hausdorff step.  Trajectories whose rigid balls always meet have presented
curves related by an isomorphism which preserves the observations.  It respects the chain of
pieces, so it is an isomorphism of trajectories and the two classes are equal. -/

noncomputable section

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

open scoped Manifold ContDiff Topology Classical
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff

open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.HF ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.HF.TrajectoriesSplit (Genus0DMData)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] {symp : SymplecticStructure I M}
  {n : ℕ} {σ : FloerHamiltonianSimplex symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

/-- A holomorphic isomorphism of normalizations which respects the gluing, the ends and the
observations is an isomorphism of trajectories. -/
theorem nonempty_iso {k : ℕ} (a b : FloerTrajectory σ γm γp k)
    (Φ : a.tree.Preimage ≃ₜ b.tree.Preimage)
    (hΦ : Respects a.tree b.tree Φ) (he : EndsFixed a.tree b.tree Φ)
    (H : ∀ q, Dom a q → Dom b (Φ q) → obs a q = obs b (Φ q))
    (hhol : ∀ c, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => (Φ (c, x)).2))
    (hhol' : ∀ d, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y => (Φ.symm (d, y)).2)) :
    Nonempty (FloerTrajectory.Iso a b) := by
  obtain ⟨τ, h1, h2, h3, h4, h5⟩ := match_data_caps a b Φ hΦ he hhol hhol' H
  have hmob : ∀ q : a.tree.Preimage,
      preimageMap (branchEquiv a.tree b.tree Φ) (mobOf a b Φ) q = Φ q :=
    fun q => (apply_mob a b Φ q.1 q.2).symm
  refine ⟨{ branch := branchEquiv a.tree b.tree Φ
            mob := mobOf a b Φ
            shift := τ
            piece_eq := fun c => pieceOf_branch a.tree b.tree Φ hΦ he c
            main_eq := fun i => branch_main a.tree b.tree Φ hΦ he i
            mob_holomorphic := fun c => (hhol c).mdifferentiable le_top
            mob_symm_holomorphic := fun c =>
              (hhol' (branchEquiv a.tree b.tree Φ c)).mdifferentiable le_top
            negEnd_eq := fun i => congrArg Prod.snd (map_negPoint a.tree b.tree Φ hΦ he i)
            posEnd_eq := fun i => congrArg Prod.snd (map_posPoint a.tree b.tree Φ hΦ he i)
            glue := fun x y h => ?_
            glue_symm := fun x y h => ?_
            cylinder_eq := h1
            line_rel := h2
            vertex_rel := h3
            map_eq := h4
            orbit_rel := h5 }⟩
  · rw [hmob x, hmob y]
    exact (linked_map_iff a.tree b.tree Φ hΦ x y).1 h
  · rw [hmob x, hmob y] at h
    exact (linked_map_iff a.tree b.tree Φ hΦ x y).2 h

variable [CompactSpace (GraphSpace M n)] [T2Space (GraphSpace M n)]

/-- The Gromov topology is Hausdorff when rigid balls present its neighbourhoods. -/
theorem t2Space_gromov (D : GraphMetric (GraphSpace M n)) {A : DM.CurveCharts}
    (hData : Genus0DMData D.curves A) (hcf : GW.ContinuousFibres D.curves)
    (h : BallsPresentGromov (σ := σ) (γm := γm) (γp := γp) D) :
    @T2Space _ (gromovTopology (σ := σ) (γm := γm) (γp := γp) D) := by
  refine t2Space_of_balls D h fun a b => ?_
  obtain ⟨⟨ka, ta⟩, sa⟩ := a
  obtain ⟨⟨kb, tb⟩, sb⟩ := b
  obtain ⟨ra, rb, La, Lb, hLa, hLb, hab⟩ :=
    exists_domain_map D hData hcf h.rigid ⟨⟨ka, ta⟩, sa⟩ ⟨⟨kb, tb⟩, sb⟩
  refine ⟨ra, rb, La, Lb, hLa, hLb, fun hmeet => ?_⟩
  obtain ⟨e, hobs⟩ := hab hmeet
  have hΦ : Respects ta.tree tb.tree (domMap La.presentation Lb.presentation e) :=
    respects_domMap La.presentation Lb.presentation e
  have hend : EndsFixed ta.tree tb.tree (domMap La.presentation Lb.presentation e) :=
    endsFixed_domMap La.presentation Lb.presentation e
  have hk : ka = kb := length_eq ta.tree tb.tree _ hΦ hend
  subst hk
  obtain ⟨iso⟩ := nonempty_iso ta tb _ hΦ hend hobs
    (contMDiff_domMap La.presentation Lb.presentation e)
    (contMDiff_domMap_symm La.presentation Lb.presentation e)
  exact Quot.sound ⟨rfl, ⟨iso⟩⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajAction.MetricIndependence
  (compactSpace_graphSpace)

/-- Separation from a metric, given explicitly: instance search is slow for these factors. -/
private theorem t2Space_of_metric (Y : Type) [MetricSpace Y] : T2Space Y := by
  refine ⟨fun x y hxy => ?_⟩
  have hd : 0 < dist x y / 2 := half_pos (dist_pos.2 hxy)
  exact ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2), Metric.isOpen_ball,
    Metric.isOpen_ball, Metric.mem_ball_self hd, Metric.mem_ball_self hd,
    Metric.ball_disjoint_ball (le_of_eq (add_halves _))⟩

theorem proved : TrajBasisT2Split.GromovHausdorffStep := by
  intro _ _ _ _ C A hData hcf E _ _ _ X _ _ M n σ γm γp D hD h
  haveI := M.hausdorff
  haveI := M.compact
  haveI : CompactSpace (GraphSpace X n) := compactSpace_graphSpace M n
  haveI : T2Space (GraphSpace X n) := by
    haveI : T2Space (AN.FloerSimplex n) := t2Space_of_metric _
    haveI : T2Space AN.AngleCircle := t2Space_of_metric _
    haveI : T2Space (AN.AngleCircle × AN.FloerSimplex n) := Prod.t2Space
    exact Prod.t2Space
  subst hD
  exact Hausdorff.t2Space_gromov D hData hcf h

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff.Basic
end
