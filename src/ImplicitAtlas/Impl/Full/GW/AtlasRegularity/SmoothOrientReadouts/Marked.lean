import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Labels
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Chart
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.StableSmooth
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Evaluation

/-! Replacing labels at a smooth central point, with no restriction on
collisions with the disposable labels. -/
noncomputable section
open scoped Manifold Topology ContDiff
open Filter Set ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.Vertical ImplicitAtlas.Full.GW.SmoothOrient
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Label
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts

section
variable {E H M F Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Y] [ChartedSpace F Y]
  (U : TopologicalSpace.Opens Y) (p : U)

open Classical in
def intoOpen (y : Y) : U := if h : y ∈ U then ⟨y,h⟩ else p

theorem intoOpen_val {y : Y} (hy : y ∈ U) : (intoOpen U p y).val = y := by
  unfold intoOpen
  rw [dif_pos hy]

theorem intoOpen_smooth {f : M → Y} {x : M} (hf : ContMDiffAt I 𝓘(ℝ,F) 1 f x)
    (hx : f x ∈ U) : ContMDiffAt I 𝓘(ℝ,F) 1 (fun z => intoOpen U p (f z)) x := by
  apply contMDiffWithinAt_univ.mp
  apply (ImplicitAtlas.Full.DM.Impl.Deformation.contMDiffWithinAt_opens_iff U _ univ x).2
  apply ContMDiffAt.contMDiffWithinAt
  apply hf.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.eventually (U.isOpen.eventually_mem hx)] with y hy
  exact intoOpen_val U p hy
end

namespace Gauge
variable {g n m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  [TopologicalSpace ↥(locus J β α)]
  {e d : PartialHomeomorph ↥(locus J β α) (Par m)} {z : ↥(locus J β α)}
  (A : Gauge e z)
  (B : Gauge d z)

theorem valid_center (y : PatchLabels B.P A.ℓ) (he : y.1 = B.b (d z))
    (hi : Function.Injective y.2)
    (hh : ∀ l, (B.P.realise y.1 (y.2 l)).val ∈ A.intersections B (d z)) :
    valid (n := n) (ℓ := B.ℓ) y := by
  obtain ⟨b,Y⟩ := y
  change b = B.b (d z) at he
  subst b
  refine SliceTrivialAut.Chart.legal_new _ Y hi ?_ ?_
  · obtain ⟨r,_,hr,_,htr,_⟩ := A.center_rep
    obtain ⟨j,hj⟩ := B.center_on r hr
    intro i l h
    have h' : j.hom (r.val.domain.mark i) = Y l := (j.hom_mark i).trans h
    have hu := hj (r.val.domain.mark i)
    rw [h'] at hu
    exact (htr.2.2 _ (hu.symm ▸ (hh l).1)).1 (Or.inr ⟨i,rfl⟩)
  · intro l
    simp [B.no_nodes]

end Gauge
end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts
