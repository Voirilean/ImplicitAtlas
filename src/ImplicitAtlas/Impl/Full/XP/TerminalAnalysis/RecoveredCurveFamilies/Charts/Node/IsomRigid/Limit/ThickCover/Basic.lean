import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness.Cover
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomRigid.Kill.Basic

/-!
# Finitely many product charts around a compact part of the smooth locus of a fibre

Deligne–Mumford 1969, §1.  At a smooth point the projection is a holomorphic submersion, so it has
a product chart; finitely many of them cover a compact subset of the smooth part of a fibre and
their fibre discs of radius `3` persist over one neighbourhood of the base point.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid.Limit.ThickCover

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomRigid.Kill.Basic

theorem exists_thick_product_cover :
    ∀ (g n : ℕ) (F : CurveFamilyData g n) (b : F.B) (K : Set F.T), IsCompact K →
    (∀ z ∈ K, F.F.proj z = b ∧ z ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) →
    ∃ (U : Set F.B) (O : Set F.T) (m : ℕ)
      (chart : Fin m → PartialHomeomorph F.T (BaseModel g n × ℂ)),
      IsOpen U ∧ b ∈ U ∧ U ⊆ (chartAt (BaseModel g n) b).source ∧ IsOpen O ∧ K ⊆ O ∧
      (∀ i, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) ω (chart i)
        (chart i).source) ∧
      (∀ i, ContMDiffOn 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) ω (chart i).symm
        (chart i).target) ∧
      (∀ i, ∀ x ∈ (chart i).source, F.F.proj x ∈ (chartAt (BaseModel g n) b).source ∧
        (chart i x).1 = chartAt (BaseModel g n) b (F.F.proj x)) ∧
      (∀ i, ∀ a ∈ U, ∀ w ∈ ball (0 : ℂ) 3,
        (chartAt (BaseModel g n) b a, w) ∈ (chart i).target) ∧
      (∀ x ∈ O, F.F.proj x ∈ U → ∃ i, x ∈ (chart i).source ∧ ‖(chart i x).2‖ < 1) := by
  intro g n F b K hK hreg
  set e := chartAt (BaseModel g n) b with he
  have hsurj : ∀ y : K, Function.Surjective
      (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y.1) := by
    intro y u
    obtain ⟨v, hv⟩ := (hreg y.1 y.2).2 u
    have hpd : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y.1 :=
      (F.hol y.1).mdifferentiableAt le_top
    exact ⟨v, (mfderiv_real_apply hpd v).symm.trans hv⟩
  have hloc := fun y : K => exists_point_chart F b y.1 (hreg y.1 y.2).1 (hsurj y)
  choose Φ δ hδ hmem hzero hh hhs hbase htgt using hloc
  let V : K → Set F.T := fun y => (Φ y).source ∩ (fun x => ‖(Φ y x).2‖) ⁻¹' Iio 1
  have hV : ∀ y, IsOpen (V y) := fun y =>
    ((Φ y).continuousOn.snd.norm).isOpen_inter_preimage (Φ y).open_source isOpen_Iio
  have hcov : K ⊆ ⋃ y, V y := by
    intro x hx
    refine mem_iUnion.2 ⟨⟨x, hx⟩, hmem _, ?_⟩
    show ‖(Φ ⟨x, hx⟩ x).2‖ < 1
    rw [hzero ⟨x, hx⟩, norm_zero]
    exact zero_lt_one
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V hV hcov
  set U : Set F.B := e.source ∩ ⋂ y ∈ t, (e.source ∩ e ⁻¹' ball (e b) (δ y)) with hUdef
  have hU : IsOpen U :=
    e.open_source.inter (isOpen_biInter_finset fun y _ => e.isOpen_inter_preimage isOpen_ball)
  have hbU : b ∈ U :=
    ⟨mem_chart_source _ b,
      mem_iInter₂.2 fun y _ => ⟨mem_chart_source _ b, mem_ball_self (hδ y)⟩⟩
  refine ⟨U, ⋃ y ∈ t, V y, t.card, fun i => Φ (t.equivFin.symm i).1, hU, hbU,
    fun a ha => ha.1, isOpen_biUnion fun y _ => hV y, ht, fun i => hh _, fun i => hhs _,
    fun i => hbase _, ?_, ?_⟩
  · intro i a ha w hw
    exact htgt _ ⟨(mem_iInter₂.1 ha.2 _ (t.equivFin.symm i).2).2, hw⟩
  · intro x hx _
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hx
    refine ⟨t.equivFin ⟨y, hy⟩, ?_⟩
    have h : t.equivFin.symm (t.equivFin ⟨y, hy⟩) = ⟨y, hy⟩ := t.equivFin.symm_apply_apply _
    show x ∈ (Φ (t.equivFin.symm (t.equivFin ⟨y, hy⟩)).1).source ∧
      ‖(Φ (t.equivFin.symm (t.equivFin ⟨y, hy⟩)).1 x).2‖ < 1
    rw [h]
    exact ⟨hxy.1, hxy.2⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid.Limit.ThickCover
