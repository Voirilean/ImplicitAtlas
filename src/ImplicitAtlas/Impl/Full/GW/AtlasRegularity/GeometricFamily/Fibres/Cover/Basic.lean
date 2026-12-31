import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover.Frames

/-! Main assembly for `ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces.Cover`. -/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover.Basic

open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover

set_option maxHeartbeats 1200000

private lemma patch_domain_data {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a : Patch g) {z : PlaneCoord} (hz : InDom g p a z) :
    ∃ U : Set PlaneCoord, IsOpen U ∧ z ∈ U ∧
      ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (lift g p a) U ∧
      Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (lift g p a) z) := by
  cases a with
  | inl i =>
    have hcore := (hg.2.1.2 p hp).2.2.2.1 i
    exact ⟨disk 2, Metric.isOpen_ball, hz, hcore.1, (hcore.2 z hz).2⟩
  | inr jb =>
    rcases jb with ⟨j, side⟩
    have hnode := ((hg.2.2.1.2 p hp).2.2 j).2.2.2 side
    have hzw : z ∈ wide (p.1 j) := valid_mem_wide hz
    exact ⟨wide (p.1 j), wide_isOpen (p.1 j), hzw, hnode.1, (hnode.2 z hzw).2.2.1⟩

private lemma inner_smooth_data {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (b : Patch g) {y : PlaneCoord} (hy : y ∈ AtlasFamilyFibresPieces.inner g p b) :
    ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (lift g p b) (AtlasFamilyFibresPieces.inner g p b) ∧
    Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (lift g p b) y) := by
  cases b with
  | inl i =>
    have hcore := (hg.2.1.2 p hp).2.2.2.1 i
    have hsub : disk 1 ⊆ disk 2 := Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2)
    exact ⟨hcore.1.mono hsub, (hcore.2 y (hsub hy)).2⟩
  | inr jb =>
    rcases jb with ⟨j, side⟩
    have hnode := ((hg.2.2.1.2 p hp).2.2 j).2.2.2 side
    have hsub := inner_subset_wide g p j side
    exact ⟨hnode.1.mono hsub, (hnode.2 y (hsub hy)).2.2.1⟩

private lemma inner_mem_dom {I : Context} {g : G I} {p : g.D.P}
    (b : Patch g) {y : PlaneCoord} (hy : y ∈ AtlasFamilyFibresPieces.inner g p b) :
    InDom g p b y := by
  cases b with
  | inl i => exact Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) hy
  | inr jb => exact inner_subset_valid g p jb.1 jb.2 hy

private lemma changes_of_buffer {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a : Patch g) {z : PlaneCoord} (hz : z ∈ buffer g p a) :
    ∃ b, Changes g p a b z := by
  have hreg : ((g.D.norm p).ν (lift g p a z)).val ∈ g.D.reg := buffer_mem_reg hg hp a hz
  obtain ⟨b, y₀, hy₀, hlift0⟩ := covers hg hp (lift g p a z) hreg
  have ha_dom : InDom g p a z := by
    cases a <;> exact hz
  obtain ⟨Ua, hUa_open, hza, hfa, hbija⟩ := patch_domain_data hg hp a ha_dom
  have ⟨hfb, hbijb⟩ := inner_smooth_data hg hp b hy₀
  obtain ⟨W, V, Φ, Ψ, hzW, _, hVsub, hΦz, hT, hlift, hchain⟩ :=
    build_transition hUa_open hza hfa hbija (inner_isOpen g p b) hy₀ hfb hbijb hlift0.symm
  have hb_dom : InDom g p b (Φ z) := by
    rw [hΦz]
    exact inner_mem_dom b hy₀
  obtain ⟨W', M, hW'_open, hzW', hW'W, hMs, hMmul⟩ :=
    frame_change_smooth hg hp hzW hT hlift ha_dom hb_dom
  have hT' := shrink_transition hT hW'_open hW'W
  have hForm : ContDiffOn ℝ ∞ (fun y i j => formMatrix (I := I) Φ M y i j) W' :=
    formMatrix_contDiffOn hW'_open hT'.2.2.2.2.2.2.1 hMs
  refine ⟨b, W', V ∩ Ψ ⁻¹' W', Φ, Ψ, M, hzW', inter_subset_left.trans hVsub, hT', hMs, hForm, ?_⟩
  intro y hy
  exact ⟨hlift y (hW'W hy), hMmul y hy, hchain y (hW'W hy)⟩

theorem proved : ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces.Cover := by
  intro I g hg
  have hΩ : g.D.Ω ∈ 𝓝 (0 : g.D.P) := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1.mem_nhds
    hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  filter_upwards [hΩ] with p hp
  exact ⟨hp, fun x hx => covers hg hp x hx, fun a z hz => changes_of_buffer hg hp a hz⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover.Basic
