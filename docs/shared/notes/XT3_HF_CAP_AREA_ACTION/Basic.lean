import ImplicitAtlas.Specs.Full.HF.CappedGeometrySplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.AreaPeriod
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.SmoothApprox

/-!
# Pardon Def. 10.2.3(iii): Symplectic area period, symplectic action, and recapping formula

Proves `ImplicitAtlas.Full.HF.CappedGeometrySplit.AreaActionStep`:
under `ContinuationAll` and `SphereTriangleAll`, on every closed symplectic manifold `M`
(for every `DiskChain` `D` and basepoint `x : X`):
1. There exists a unique additive homomorphism `r : sphereGroup D x →+ ℝ` satisfying
   `AreaPeriod D M r`.
2. For every regular Hamiltonian flow `(H, F)` and every capped orbit `p : P_H D H x`,
   there exists a unique symplectic action value `a : ℝ` with `actionValue D p a`.
3. Recapping `Recaps D a p.val q.val` shifts the symplectic action by `t - s = r a`.
-/

set_option maxSynthPendingDepth 3

noncomputable section

open scoped Classical Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.CappedGeometrySplit
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.Homotopy
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.AreaPeriod
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.SmoothApprox

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.Basic

private def constNullLoop {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (x : X) :
    NullLoop M x where
  loop := fun _ => x
  smooth := by
    haveI := M.symp.manifold
    exact contMDiff_const
  bounds := ⟨constantCap x⟩
  component := Joined.refl x

private theorem areaActionOn_of_sphereTriangle
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    (M : GW.ClosedSymplectic E X) (hST : SphereImageStatement X ∧ TriangleStatement X) :
    AreaActionOn M := by
  haveI := M.symp.manifold
  haveI := M.hausdorff
  haveI := M.compact
  haveI : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨gX, _⟩ := Mesh.exists_good E X 1 one_pos
  set Φ : GW.H₂ X →+ ℝ := omegaHomWith M gX
  intro D x
  set r0 : sphereGroup D x →+ ℝ := Φ.comp (sphereGroup D x).subtype
  have hr0 : AreaPeriod D M r0 := by
    intro l u v f g hf hg a ha
    change Φ a.val = diskArea M g - diskArea M f
    rw [← ha]
    exact omegaHomWith_gluedClass M gX D l u v f g hf hg
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Existence and uniqueness of `AreaPeriod D M r`
    refine ⟨r0, hr0, fun r' hr' => ?_⟩
    ext a
    have ha_sph : a.val ∈ spherical D x := by
      have hset : (sphereGroup D x : Set (GW.H₂ X)) = spherical D x := (hST.1.2 D x).2.1
      rw [← hset]
      exact a.property
    obtain ⟨s, v0, _, hv0_glued⟩ := ha_sph
    set l0 : NullLoop M x := constNullLoop M x
    set u0 : Cap l0.loop := constantCap x
    obtain ⟨v, g, hg_sm, hv_cap⟩ := exists_smoothDisk_sameCap D M l0 v0
    have hf0_sm : SmoothDisk M u0 (fun _ => x) := ⟨fun _ => rfl, fun _ => contMDiffAt_const⟩
    have hglued : gluedClass D v u0 = a.val := by
      rw [gluedClass_congr D rfl hv_cap]
      exact hv0_glued
    rw [hr' l0 u0 v (fun _ => x) g hf0_sm hg_sm a hglued,
      hr0 l0 u0 v (fun _ => x) g hf0_sm hg_sm a hglued]
  · -- 2. Existence and uniqueness of `actionValue D p a`
    intro H F _ p
    obtain ⟨u0, hu0⟩ := Quotient.exists_rep p.val.cap
    obtain ⟨u, f, hf_sm, hu_cap⟩ := exists_smoothDisk_sameCap D M p.val.base u0
    have hu_eq : capClass D u = p.val.cap := hu_cap.trans hu0
    set intH : ℝ := ∫ t in (0 : ℝ)..1,
      H.value (p.val.base.loop (turn (t : AN.FloerTime))) (t : AN.FloerTime)
    refine ⟨diskArea M f + intH, ⟨u, f, hu_eq, hf_sm, rfl⟩, ?_⟩
    rintro a' ⟨u', f', hu'_eq, hf'_sm, ha'⟩
    have hcap_eq : capClass D u' = capClass D u := hu'_eq.trans hu_eq.symm
    have hgl0 : gluedClass D u' u = 0 := (sameCap_iff D u' u).mp hcap_eq
    have hdiff := omegaHomWith_gluedClass M gX D p.val.base u u' f f' hf_sm hf'_sm
    rw [hgl0, map_zero] at hdiff
    have harea_eq : diskArea M f' = diskArea M f := by linarith
    rw [ha', harea_eq]
  · -- 3. Action recapping formula `t - s = r a`
    intro r hr H F _ a p q hrec s t hs ht
    rcases p with ⟨⟨lp, cp⟩, hp_ode⟩
    rcases q with ⟨⟨lq, cq⟩, hq_ode⟩
    rcases hrec with ⟨l, u0, v0, hp_eq, hq_eq, hgl_0⟩
    cases hp_eq
    cases hq_eq
    rcases hs with ⟨u, f, hu_cap, hf_sm, hs_eq⟩
    rcases ht with ⟨v, g, hv_cap, hg_sm, ht_eq⟩
    have hgl : gluedClass D v u = a.val := by
      rw [gluedClass_congr D hu_cap hv_cap]
      exact hgl_0
    have hra : r a = diskArea M g - diskArea M f := hr lp u v f g hf_sm hg_sm a hgl
    rw [hs_eq, ht_eq, hra]
    ring

theorem proved : ImplicitAtlas.Full.HF.CappedGeometrySplit.AreaActionStep := by
  intro _ hST E _ _ _ X _ _ M
  exact areaActionOn_of_sphereTriangle M (hST X)

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.Basic
end
