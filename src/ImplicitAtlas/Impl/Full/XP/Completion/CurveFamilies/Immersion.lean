import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.JointMarks
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BlowManifold

/-! Holomorphic immersions on the two components of the normalization. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Immerse

variable {E D M N T X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [TopologicalSpace M] [ChartedSpace ℂ M]
  [TopologicalSpace N] [ChartedSpace ℂ N] [TopologicalSpace T] [ChartedSpace E T]
  [TopologicalSpace X] [ChartedSpace D X]

def inj (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E T] (f : M → T) :=
  ∀ x, Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) f x)

theorem through {f : M → T} {π : T → X}
    (hf : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,E) ω f)
    (hπ : ∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,D) ω π (f x))
    (h : inj D (π ∘ f)) : inj E f := by
  intro x u v e
  apply h x
  rw [mfderiv_comp x ((contMDiffAt_real (hπ x)).mdifferentiableAt (by simp))
    ((contMDiff_real hf x).mdifferentiableAt (by simp))]
  exact congrArg (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) π (f x)) e

theorem chart_inj {f : M → N} {g : N → M}
    (hf : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f)
    (hg : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω g)
    (h : Function.LeftInverse g f) : inj ℂ f := by
  apply through hf (fun x => hg (f x))
  rw [h.id]
  intro x u v e
  rw [mfderiv_id] at e
  exact e

theorem on_part {u : N → T} {x : N} {f : N → M} {g : M → N}
    (hf : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f)
    (hg : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω g) (he : g ∘ f =ᶠ[𝓝 x] id)
    (hu : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,E) ω (u ∘ g)) (hi : inj E (u ∘ g)) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,E) ω u x ∧
    Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) u x) := by
  have h : u =ᶠ[𝓝 x] ((u ∘ g) ∘ f) := he.symm.fun_comp u
  refine ⟨((hu.comp hf) x).congr_of_eventuallyEq h,?_⟩
  have hd := he.mfderiv_eq (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,ℂ))
  have hm := (contMDiff_real hf x).mdifferentiableAt (by simp)
  rw [mfderiv_comp x ((contMDiff_real hg _).mdifferentiableAt (by simp)) hm,mfderiv_id] at hd
  rw [h.mfderiv_eq,mfderiv_comp x ((contMDiff_real hu _).mdifferentiableAt (by simp)) hm]
  intro v w hvw
  have e : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f x v = mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f x w :=
    hi _ hvw
  exact (DFunLike.congr_fun hd v).symm.trans
    ((congrArg (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) g (f x)) e).trans (DFunLike.congr_fun hd w))

open Attach
theorem on_sum {u : M ⊕ N → T}
    (hl : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,E) ω (u ∘ Sum.inl)) (il : inj E (u ∘ Sum.inl))
    (hr : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,E) ω (u ∘ Sum.inr)) (ir : inj E (u ∘ Sum.inr)) :
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,E) ω u ∧ inj E u := by
  have h (x : M ⊕ N) : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,E) ω u x ∧
      Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) u x) := by
    cases x with
    | inl x =>
      refine on_part (f := Sum.elim id (fun _ => x))
        (contMDiff_sum_elim contMDiff_id contMDiff_const) contMDiff_inl' ?_ hl il
      filter_upwards [isOpen_range_inl.mem_nhds (mem_range_self x)] with y hy
      obtain ⟨z,rfl⟩ := hy
      rfl
    | inr x =>
      refine on_part (f := Sum.elim (fun _ => x) id)
        (contMDiff_sum_elim contMDiff_const contMDiff_id) contMDiff_inr' ?_ hr ir
      filter_upwards [isOpen_range_inr.mem_nhds (mem_range_self x)] with y hy
      obtain ⟨z,rfl⟩ := hy
      rfl
  exact ⟨fun x => (h x).1,fun x => (h x).2⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Immerse
