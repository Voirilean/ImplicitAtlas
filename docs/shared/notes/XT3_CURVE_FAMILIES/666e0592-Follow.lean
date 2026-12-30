import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.SmoothComponent

/-! Move an old mark inside a common smooth disc on each nearby fibre. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
open Pad
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly
variable {g n r : ℕ} (F : CurveFamilyData g n)

open Metric
variable {a : F.B} {i : Fin n} {φ : PartialHomeomorph F.T (BaseModel g n × ℂ)}

def follows (i : Fin n) (s : F.B → F.T) (b : F.B) :=
  ContMDiffAt 𝓘(ℂ,BaseModel g n) 𝓘(ℂ,TotalModel g n) ω s b ∧
    F.F.proj (s b) = b ∧ ∀ z w, atFibre F b z = F.F.mark i b →
      atFibre F b w = s b → ConnectedComponents.mk z = ConnectedComponents.mk w

theorem original_follows (i : Fin n) (b : F.B) : follows F i (F.F.mark i) b := by
  refine ⟨F.sections i b,F.F.mark_section i b,?_⟩
  intro z w hz hw
  exact congrArg ConnectedComponents.mk (single_lift F b z w
    (by rw [hz]; exact F.geom.marked_smooth i b) (hz.trans hw.symm))

theorem constant_hol {x : F.T} (h : disc F a x φ) {t : ℂ} {b : F.B} (ho : ok F a φ b t) :
    ContMDiffAt 𝓘(ℂ,BaseModel g n) 𝓘(ℂ,TotalModel g n) ω (fun y => point F a φ y t) b := by
  have hc : ContMDiffAt 𝓘(ℂ,BaseModel g n) 𝓘(ℂ,BaseModel g n) ω
      (chartAt (BaseModel g n) a) b :=
    (contMDiffOn_chart (I := 𝓘(ℂ,BaseModel g n)) (x := a)).contMDiffAt
      ((chartAt (BaseModel g n) a).open_source.mem_nhds ho.1)
  have ht : ContDiff ℂ ω (fun u : BaseModel g n => (u,t)) := contDiff_id.prod contDiff_const
  exact (h.2.2.2.1.contMDiffAt (φ.open_target.mem_nhds ho.2)).comp b
    (ht.contMDiff.contMDiffAt.comp b hc)

theorem in_disc (h : disc F a (F.F.mark i a) φ)
    (b : F.B) {ε : ℝ} (hx : F.F.mark i b ∈ φ.source)
    (hz : (φ (F.F.mark i b)).2 ∈ ball (0 : ℂ) ε)
    (hd : ∀ u ∈ ball (0 : ℂ) ε, ok F a φ b u ∧ point F a φ b u ∈ Sm F)
    (t : ℂ) (ht : t ∈ ball (0 : ℂ) ε) :
    follows F i (fun y => point F a φ y t) b := by
  refine ⟨constant_hol F h (hd _ ht).1,point_proj F h (hd _ ht).1,?_⟩
  intro z w hzz hww
  have hc : ContinuousOn (point F a φ b) (ball (0 : ℂ) ε) :=
    φ.continuousOn_symm.comp
      (show ContinuousOn (fun u : ℂ => (chartAt (BaseModel g n) a b,u)) (ball (0 : ℂ) ε) from
        (continuous_const.prod_mk continuous_id).continuousOn)
      (fun _ hu => (hd _ hu).1.2)
  refine same_component F b (point F a φ b '' ball (0 : ℂ) ε)
    ((convex_ball (0 : ℂ) ε).isPreconnected.image _ hc) ?_ ?_ z w ?_ ?_
  · rintro _ ⟨u,hu,rfl⟩
    exact point_proj F h (hd _ hu).1
  · rintro _ ⟨u,hu,rfl⟩
    exact (hd _ hu).2
  · rw [hzz]
    have hy := at_source F h hx
    rw [F.F.mark_section] at hy
    exact ⟨_,hz,hy⟩
  · exact ⟨_,ht,hww.symm⟩

theorem rectangle {X : Type} [TopologicalSpace X] (x : X)
    (P : X → ℂ → Prop) (h : ∀ᶠ p in 𝓝 (x,(0 : ℂ)), P p.1 p.2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ b in 𝓝 x, ∀ u ∈ ball (0 : ℂ) ε, P b u := by
  have hm : {p : X × ℂ | P p.1 p.2} ∈ 𝓝 (x,(0 : ℂ)) := h
  obtain ⟨V,hV,W,hW,hw⟩ := mem_nhds_prod_iff.mp hm
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hW
  refine ⟨ε,hε,?_⟩
  filter_upwards [hV] with b hb
  intro u hu
  exact hw (show (b,u) ∈ V ×ˢ W from ⟨hb,hball hu⟩)

theorem uniform_disc (h : disc F a (F.F.mark i a) φ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ b in 𝓝 a, ∀ u ∈ ball (0 : ℂ) ε,
      ok F a φ b u ∧ point F a φ b u ∈ Sm F := by
  apply rectangle a (fun b u => ok F a φ b u ∧ point F a φ b u ∈ Sm F)
  refine (ok_near F h).and ?_
  have hh : Sm F ∈ 𝓝 (F.F.mark i a) := F.geom.open_smooth.mem_nhds (F.geom.marked_smooth i a)
  exact (point_cont F h).eventually (show ∀ᶠ y in 𝓝 (F.F.mark i a), y ∈ Sm F from hh)

theorem old_position (h : disc F a (F.F.mark i a) φ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ b in 𝓝 a, F.F.mark i b ∈ φ.source ∧ (φ (F.F.mark i b)).2 ∈ ball (0 : ℂ) ε := by
  have hi := (F.F.mark_continuous i).tendsto a
  have hs := (φ.continuousAt h.1).tendsto.comp hi
  have h0 : (φ (F.F.mark i a)).2 ∈ ball (0 : ℂ) ε := by rw [h.2.1]; exact mem_ball_self hε
  exact Filter.Eventually.and (hi (φ.open_source.mem_nhds h.1))
    (((continuous_snd.tendsto _).comp hs) (isOpen_ball.mem_nhds h0))

theorem shift_near (h : disc F a (F.F.mark i a) φ) :
    ∀ᶠ t : ℂ in 𝓝 0, ∀ᶠ b in 𝓝 a, follows F i (fun y => point F a φ y t) b := by
  obtain ⟨ε,hε,hd⟩ := uniform_disc F h
  refine mem_of_superset (ball_mem_nhds (0 : ℂ) hε) ?_
  intro t ht
  exact ((old_position F h ε hε).and hd).mono fun b hb =>
    in_disc F h b hb.1.1 hb.1.2 hb.2 t ht

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
