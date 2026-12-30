import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Box

/-! Real product maps in the recharted model, for the node charts. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad

variable {E H W M : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ω M]
  (Λ : (E × W) ≃L[ℂ] H) (U : Opens W)

variable {D N : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace N] [ChartedSpace D N]

theorem join_real {f : N → M} {u : N → U} {s : Set N}
    (hf : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ f s) (hu : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,W) ∞ u s) :
    ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,H) ∞ (fun x => join Λ U (f x) (u x)) s := by
  have h : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,E × W) ∞ (fun x => (f x,u x)) s := by
    rw [modelWithCornersSelf_prod]
    exact hf.prod_mk hu
  exact (contMDiff_real (toRe_hol Λ (M × U))).comp_contMDiffOn h

variable {K L : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup L] [NormedSpace ℝ L]

theorem pair_real {f : N → K} {u : N → L} {s : Set N}
    (hf : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,K) ∞ f s) (hu : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,L) ∞ u s) :
    ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,K × L) ∞ (fun x => (f x,u x)) s := by
  intro x hx
  have hf' := contMDiffWithinAt_iff.mp (hf x hx)
  have hu' := contMDiffWithinAt_iff.mp (hu x hx)
  exact contMDiffWithinAt_iff.mpr ⟨hf'.1.prod_mk_nhds hu'.1,hf'.2.prod hu'.2⟩

def offset (w : U) : PartialHomeomorph U W :=
  (chartAt W w).transHomeomorph (Homeomorph.addRight (-(w : W)))

omit [NormedSpace ℂ W] in
theorem offset_self (w : U) : offset U w w = 0 :=
  add_neg_cancel (w : W)

theorem offset_smooth (w : U) :
    ContMDiffOn 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ (offset U w) (offset U w).source :=
  (contMDiff_subtype_val.add contMDiff_const).contMDiffOn

theorem offset_inv (w : U) :
    ContMDiffOn 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ (offset U w).symm (offset U w).target := by
  have h : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ (Homeomorph.addRight (-(w : W))).symm :=
    contMDiff_id.add contMDiff_const
  exact (contMDiffOn_chart_symm (I := 𝓘(ℝ,W)) (x := w)).comp h.contMDiffOn (fun _ h' => h')

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad
