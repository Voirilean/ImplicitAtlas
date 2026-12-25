import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionMoving.Evaluation
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionMoving.LinearParameter
import ImplicitAtlas.Impl.Full.EL.MovingIntersectionIFT.Basic

noncomputable section
open ImplicitAtlas.Full.EL
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology ContDiff

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionMoving

theorem sectionMovingAnalysis : SectionMovingAnalysis := by
  refine ⟨ImplicitAtlas.Full.EL.Impl.MovingIntersectionIFT.parametricImplicitIntersection, ?_⟩
  intro Surf A ι _ _ _ S T k q _ _ hr l heo a
  let W := NormalizedClasses S T k (ENNReal.ofReal q)
  letI : CompleteSpace W := hr.1
  let g : W × PlaneCoord → (ι → ℝ) := fun t =>
    sectionValueAt S T k (ENNReal.ofReal q) a t.2 t.1
  have hU : IsOpen (S.core a) := S.isOpen_core a
  obtain ⟨rep, hrep, hval, hbound⟩ := Evaluation.ckValueData S T k q l hr heo a
  have hEq (ξ : W) {y : PlaneCoord} (hy : y ∈ S.core a) :
      (fun z => g (ξ,z)) =ᶠ[𝓝 y] rep ξ :=
    Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => hval ξ z hz
  have hjoint : ContDiffOn ℝ (max 1 l : ℕ) g (Set.univ ×ˢ S.core a) := by
    apply LinearParameter.contDiffOn_of_linear_first (S.core a) hU (max 1 l) g
    · exact Evaluation.sectionValueAt_add S T k q l hr heo a
    · exact Evaluation.sectionValueAt_smul S T k q l hr heo a
    · intro ξ
      exact (hrep ξ).congr fun y hy => hval ξ y hy
    · intro y₀ hy₀
      obtain ⟨ε,hε,C,hC,hsub,hB⟩ := hbound y₀ hy₀
      refine ⟨ε,hε,C,hC,hsub,fun ξ j hj y hy => ?_⟩
      have he : iteratedFDeriv ℝ j (fun z => g (ξ,z)) y = iteratedFDeriv ℝ j (rep ξ) y := by
        have heq : Set.EqOn (fun z => g (ξ,z)) (rep ξ) (S.core a) := hval ξ
        rw [← iteratedFDerivWithin_of_isOpen j hU (hsub hy), ← iteratedFDerivWithin_of_isOpen j hU (hsub hy)]
        exact iteratedFDerivWithin_congr (𝕜 := ℝ) heq (hsub hy) j
      rw [he]
      exact hB ξ j hj y hy
  refine ⟨Evaluation.coreEvaluationExists S T k q l hr heo a,hjoint,?_⟩
  intro E u₀ hu hreg D y₀ V hy₀ hV hyV hsub hu₀ ht
  have hzero (y : PlaneCoord) (hy : y ∈ S.core a) : g ((0 : W), y) = 0 := by
    have h := Evaluation.sectionValueAt_smul S T k q l hr heo a y hy (0 : ℝ) (0 : W)
    simpa only [zero_smul] using h
  let u := sectionLocalMap S T k (ENNReal.ofReal q) E u₀ a
  have hbase (y : PlaneCoord) (hy : y ∈ S.core a) : u 0 y = u₀ a y := by
    change E.exp (u₀ a y) (g ((0 : W),y)) = u₀ a y
    rw [hzero y hy,E.exp_zero]
  have hbaseEq : u 0 =ᶠ[𝓝 y₀] u₀ a :=
    Filter.eventually_of_mem (hU.mem_nhds hy₀) fun y hy => hbase y hy
  have hpoint : u (0 : W) y₀ = u₀ a y₀ := hbase y₀ hy₀
  have hpg : ContDiffAt ℝ (max 1 l : ℕ) g ((0 : W),y₀) :=
    hjoint.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨trivial,hy₀⟩)
  have hfirst : ContDiffAt ℝ (max 1 l : ℕ)
      (fun p : W × PlaneCoord => u₀ a p.2) ((0 : W),y₀) :=
    hu₀.comp ((0 : W),y₀) contDiffAt_snd
  have hpair : ContDiffAt ℝ (max 1 l : ℕ)
      (fun p : W × PlaneCoord => (u₀ a p.2,g p)) ((0 : W),y₀) := hfirst.prod hpg
  have hexp : ContDiffAt ℝ (max 1 l : ℕ)
      (fun p : (ι → ℝ) × (ι → ℝ) => E.exp p.1 p.2) (u₀ a y₀,g ((0 : W),y₀)) := by
    rw [hzero y₀ hy₀]
    exact (E.contDiffOn_exp.of_le (by exact_mod_cast hreg)).contDiffAt
      (E.isOpen_expDom.mem_nhds (E.zero_mem _))
  have hfull : ContDiffAt ℝ (max 1 l : ℕ)
      (fun p : W × PlaneCoord => u p.1 p.2) ((0 : W),y₀) :=
    by
      have hh := hexp.comp ((0 : W),y₀) hpair
      exact hh
  have htrans : TransverseInterior (u 0) D y₀ (max 1 l) := by
    rcases ht with ⟨hmem,hemb,hd,htr⟩
    refine ⟨?_,?_,?_,?_⟩
    · rwa [hpoint]
    · rwa [hpoint]
    · exact hd.congr_of_eventuallyEq hbaseEq
    · rw [hpoint,hbaseEq.fderiv_eq]
      exact htr
  exact ImplicitAtlas.Full.EL.Impl.MovingIntersectionIFT.parametricImplicitIntersection
    ι W l u D 0 y₀ V hV hyV hfull htrans

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionMoving
