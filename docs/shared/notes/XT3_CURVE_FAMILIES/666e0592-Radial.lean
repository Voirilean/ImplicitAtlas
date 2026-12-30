import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.PartialLine

/-! Calculus of line restrictions of a jointly analytic germ. -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
open Majorant
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin
variable {V E F : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

def radial (u : V → ℂ → E) (z : E) :=
  ∃ f : V → E, AnalyticAt ℂ f 0 ∧ f 0 = z ∧ ∀ v, ∀ᶠ t in 𝓝 (0 : ℂ), u v t = f (t • v)

namespace radial
variable {u v : V → ℂ → E} {x y : E}

theorem const (x : E) : radial (fun (_ : V) _ => x) x :=
  ⟨fun _ => x,analyticAt_const,rfl,fun _ => Eventually.of_forall fun _ => rfl⟩

theorem id (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] :
    radial (fun (v : V) (t : ℂ) => t • v) 0 :=
  ⟨fun x => x,analyticAt_id,rfl,fun _ => Eventually.of_forall fun _ => rfl⟩

theorem input (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (r : ℝ) :
    radial (line r : V → ℂ → V) 0 := by
  refine ⟨fun v => (r : ℂ)^2 • v,analyticAt_const.smul analyticAt_id,smul_zero _,?_⟩
  exact fun v => Eventually.of_forall fun t => mul_smul _ _ _

theorem pair {w : V → ℂ → F} {z : F} (hu : radial u x) (hw : radial w z) :
    radial (fun p t => (u p t,w p t)) (x,z) := by
  obtain ⟨f,hf,h0,h⟩ := hu
  obtain ⟨g,hg,h1,h'⟩ := hw
  refine ⟨fun p => (f p,g p),hf.prod hg,Prod.ext h0 h1,fun p => ?_⟩
  filter_upwards [h p,h' p] with t ht ht'
  exact Prod.ext ht ht'

theorem comp {f : E → F} (hu : radial u x) (hf : AnalyticAt ℂ f x) :
    radial (fun p t => f (u p t)) (f x) := by
  obtain ⟨g,hg,h0,h⟩ := hu
  subst x
  exact ⟨f ∘ g,hf.comp hg,rfl,fun p => (h p).mono fun _ he => congrArg f he⟩

theorem sub (hu : radial u x) (hv : radial v y) :
    radial (fun p t => u p t - v p t) (x-y) :=
  (hu.pair hv).comp (f := fun p => p.1 - p.2) (analyticAt_fst.sub analyticAt_snd)

theorem hol {u : V → ℂ → ℂ} {z : ℂ} (hu : radial u z) (d : ℕ) :
    homogeneous d (fun p => cf d (u p)) := by
  obtain ⟨f,hf,_,h⟩ := hu
  exact recover_line hf h

theorem field {a : V → ℕ → ℂ → ℂ} {m : ℕ} {r : ℝ}
    (ha : ∀ k < m, regularField (k+1) r (fun v => a v k))
    {w : V → ℂ → ℂ} {z : ℂ} (hw : radial w z) (hz : z ∈ ball (0 : ℂ) r) :
    radial (fun p t => poly m (fun k => a p k (w p t)) t) 0 := by
  obtain ⟨f,hf,h0,h⟩ := hw
  obtain ⟨hA,hA0,_⟩ := partial_spec ha z hz
  subst z
  refine ⟨fun p => partialField m a (f p,p),
    hA.comp (f := fun p => (f p,p)) (hf.prod analyticAt_id),hA0,fun p => ?_⟩
  have hs : ContinuousAt (fun t : ℂ => f (t • p)) 0 :=
    (show AnalyticAt ℂ f ((0 : ℂ) • p) by rw [zero_smul];exact hf).continuousAt.comp
      (f := fun t : ℂ => t • p) (by fun_prop)
  have ht : ∀ᶠ t in 𝓝 (0 : ℂ), f (t • p) ∈ ball (0 : ℂ) r :=
    hs (isOpen_ball.mem_nhds (by simpa using hz))
  filter_upwards [h p,ht] with t he ht'
  rw [he]
  exact ((partial_spec ha _ ht').2.2 p t).symm

end radial
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
