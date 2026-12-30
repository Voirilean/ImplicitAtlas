import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shear
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.MarkDiscs

/-! A fibre chart centred on the whole moving section rather than just the central point. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tail
open Pad Move Blowup
variable {g n : ℕ} (F : CurveFamilyData g n)

variable (a : F.B) (i : Fin n) (φ : PartialHomeomorph F.T (BaseModel g n × ℂ))

def centred := disc F a (F.F.mark i a) φ ∧ ∀ y ∈ φ.source,
  (φ y).2 = 0 ↔ y = F.F.mark i (F.F.proj y)

def scope : Opens (BaseModel g n) :=
  ⟨(chartAt (BaseModel g n) a).target ∩ (chartAt (BaseModel g n) a).symm ⁻¹' (F.F.mark i ⁻¹' φ.source),
   (chartAt (BaseModel g n) a).continuousOn_symm.isOpen_inter_preimage
     (chartAt (BaseModel g n) a).open_target (φ.open_source.preimage (F.sections i).continuous)⟩

def shift (v : BaseModel g n) := (φ (F.F.mark i ((chartAt (BaseModel g n) a).symm v))).2

theorem shift_hol (h : disc F a (F.F.mark i a) φ) :
    ContDiffOn ℂ ω (shift F a i φ) (scope F a i φ) := by
  intro v hv
  have hc : ContMDiffAt 𝓘(ℂ,BaseModel g n) 𝓘(ℂ,BaseModel g n) ω
      (chartAt (BaseModel g n) a).symm v :=
    (contMDiffOn_chart_symm (I := 𝓘(ℂ,BaseModel g n)) (x := a)).contMDiffAt
      ((chartAt (BaseModel g n) a).open_target.mem_nhds hv.1)
  have hs := (F.sections i _).comp v hc
  have he := (h.2.2.1.contMDiffAt (φ.open_source.mem_nhds hv.2)).comp v hs
  exact (contMDiffAt_iff_contDiffAt.mp he).snd.contDiffWithinAt

theorem get_centred : ∃ φ, centred F a i φ := by
  obtain ⟨e,h⟩ := get_disc F a (F.F.mark i a) (F.F.mark_section i a) (F.geom.marked_smooth i a)
  let c := chartAt (BaseModel g n) a
  let L := shear (scope F a i e) (shift F a i e) (shift_hol F a i e h)
  have h0 : shift F a i e (c a) = 0 := by
    change (e (F.F.mark i (c.symm (c a)))).2 = 0
    rw [c.left_inv (mem_chart_source _ _),h.2.1]
  have hx : c a ∈ scope F a i e := by
    refine ⟨c.map_source (mem_chart_source _ _),?_⟩
    change F.F.mark i (c.symm (c a)) ∈ e.source
    rw [c.left_inv (mem_chart_source _ _)]
    exact h.1
  refine ⟨e.trans L,⟨⟨h.1,?_⟩,?_,?_,?_,?_⟩,?_⟩
  · change e (F.F.mark i a) ∈ L.source
    rw [h.2.1]
    exact hx
  · change ((e (F.F.mark i a)).1,(e (F.F.mark i a)).2 -
      shift F a i e (e (F.F.mark i a)).1) = (c a,0)
    rw [h.2.1]
    exact Prod.ext rfl (sub_eq_zero.mpr h0.symm)
  · exact (shear_hol _ _ (shift_hol F a i e h)).contMDiffOn.comp
      (h.2.2.1.mono inter_subset_left) (fun _ hy => hy.2)
  · exact h.2.2.2.1.comp ((shear_inv _ _ (shift_hol F a i e h)).contMDiffOn.mono inter_subset_left)
      (fun _ hy => hy.2)
  · intro y hy
    exact h.2.2.2.2 y hy.1
  intro y hy
  obtain ⟨hp,he⟩ := h.2.2.2.2 y hy.1
  have hf : c.symm (e y).1 = F.F.proj y := by rw [he];exact c.left_inv hp
  have hm : F.F.mark i (F.F.proj y) ∈ e.source := by
    rw [← hf]
    exact hy.2.2
  change (e y).2 - (e (F.F.mark i (c.symm (e y).1))).2 = 0 ↔ _
  rw [hf,sub_eq_zero]
  refine ⟨fun hh => e.injOn hy.1 hm (Prod.ext ?_ hh), fun hh => congrArg (fun t => (e t).2) hh⟩
  rw [he,(h.2.2.2.2 _ hm).2,F.F.mark_section]

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tail
