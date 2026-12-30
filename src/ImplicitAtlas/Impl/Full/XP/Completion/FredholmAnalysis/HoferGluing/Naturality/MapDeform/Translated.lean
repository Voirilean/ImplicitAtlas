import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Short

/-!
# Core tests for maps locally given by fixed translations

The finite cover argument follows ChoiceIndep.Tube.Geom.StageCont.
The inputs on different pieces may have different asymptotic orbits.
-/
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topo
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
open scoped Manifold ContDiff ENNReal

variable {T : FloerTarget} {p r : FloerEnd T} {k : ℕ} {δ : ℝ}

def Translates (k : ℕ) (δ : ℝ) (w : unitInterval → FloerCylinderMap T p r) : Prop :=
  ∀ y : PlaneCoord, ∃ (p' q' : FloerEnd T) (R : ℕ)
    (γ : unitInterval → FloerStage T p' q' k δ R) (c : PlaneCoord),
    @Continuous unitInterval _ inferInstance (FloerStage.standard T p' q' k δ R) γ ∧
      ∀ᶠ z in 𝓝 y, ∀ t, (w t).outward true z = (γ t).map.outward true (z+c)

variable {w : unitInterval → FloerCylinderMap T p r}

theorem Translates.joint (hw : Translates k δ w) :
    Continuous (fun z : unitInterval × PlaneCoord => (w z.1).outward true z.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t,y⟩
  obtain ⟨p',q',R,γ,c,hγ,h⟩ := hw y
  refine ((stage_eval hγ).comp (continuous_fst.prod_mk
    (continuous_snd.add (continuous_const (y := c))))).continuousAt.congr ?_
  filter_upwards [(continuous_snd.tendsto (t,y)).eventually h] with z hz
  exact (hz z.1).symm

theorem Translates.ball_limit (hw : Translates k δ w)
    (x : T.M) {n : ℕ} (e : T.E ≃L[ℝ] (Fin n → ℝ)) (t₀ : unitInterval)
    {y : PlaneCoord} (hy : (w t₀).outward true y ∈ (extChartAt T.I x).source) :
    ∃ rad : ℝ, 0 < rad ∧ ∀ i : Fin n,
      Tendsto (fun t : unitInterval => chartSobolevENorm (ball y rad) k 2
        (fun z => (w t).coord x e z i - (w t₀).coord x e z i)) (𝓝 t₀) (𝓝 0) := by
  obtain ⟨p',q',R,γ,c,hγ,h⟩ := hw y
  letI := FloerStage.standard T p' q' k δ R
  letI := Open.tau T p' q' k δ
  have hc : Continuous (fun t => (γ t).view) := continuous_induced_dom.comp hγ
  have hv : ∀ᶠ z in 𝓝 y, (w t₀).outward true z ∈ (extChartAt T.I x).source :=
    (outward_cont (w t₀) true).continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source x).mem_nhds hy)
  obtain ⟨r,hr,hhh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h.and hv)
  let U := ball (y+c) r
  have ho : IsOpen U := isOpen_ball
  have hcu : IsCompact (closure U) := by
    rw [show U = ball (y+c) r from rfl,closure_ball _ hr.ne']
    exact isCompact_closedBall _ _
  have hpu : (γ t₀).map.inPatch x U := by
    intro z hz
    have hdz : z-c ∈ closedBall y r := by
      rw [mem_closedBall,← dist_add_right _ _ c, sub_add_cancel]
      exact mem_closedBall.mp (closure_ball_subset_closedBall hz)
    have hn := hhh hdz
    have hh := hn.1 t₀
    rw [sub_add_cancel] at hh
    rw [← hh]
    exact hn.2
  have hpre : (fun z => z + c) ⁻¹' U = ball y r := by
    ext z
    exact (show dist (z+c) (y+c) < r ↔ dist z y < r by rw [dist_add_right])
  refine ⟨r,hr,fun i => ?_⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  let b := if ε = ⊤ then (1 : ℝ) else ε.toReal
  have hb : 0 < b := by dsimp [b]; split_ifs with ht; exact zero_lt_one; exact ENNReal.toReal_pos hε.ne' ht
  have hbe : ENNReal.ofReal b ≤ ε := by dsimp [b]; split_ifs with ht; rw [ht]; exact le_top; rw [ENNReal.ofReal_toReal ht]
  have hm := Open.basic_mem_nb (P := (γ t₀).view)
    (FloerBasic.core (γ t₀).map (γ t₀).weighted x U ho hcu hpu n e b hb)
  have hmem : (γ t₀).view ∈ {z : FloerPair T p' q' | z.2.inPatch x U ∧
      ∀ j, chartSobolevENorm U k 2 (fun z' => z.2.coord x e z' j -
        (γ t₀).map.coord x e z' j) < ENNReal.ofReal b} := by
    refine ⟨hpu,fun j => ?_⟩
    simp only [FloerStage.view,sub_self,enorm_zero]
    exact ENNReal.ofReal_pos.mpr hb
  filter_upwards [(hc.tendsto t₀).eventually (hm hmem)] with t ht
  have hsob := isChartSobolev_sub_neck ho
    ((γ t).weighted.1 x U ho hcu ht.1 n e i) ((γ t₀).weighted.1 x U ho hcu hpu n e i)
  have hbd := (chartSobolev_translate ho c hsob).2
  rw [hpre] at hbd
  refine le_trans ?_ (hbd.trans ((ht.2 i).le.trans hbe))
  apply le_of_eq
  apply enorm_congr
  filter_upwards [ae_restrict_mem (show IsOpen (ball y r) from isOpen_ball).measurableSet] with z hz
  have hh := (hhh (ball_subset_closedBall hz)).1
  simp only [FloerCylinderMap.coord, hh]

theorem Translates.open_core (hw : Translates k δ w) (hwe : ∀ t, (w t).weighted k δ)
    (a : FloerCylinderMap T p r) (ha : a.weighted k δ) (x : T.M)
    (V : Set PlaneCoord) (hV : IsOpen V) (hVc : IsCompact (closure V)) (haV : a.inPatch x V)
    (n : ℕ) (e : T.E ≃L[ℝ] (Fin n → ℝ)) (ε : ℝ) (_hε : 0 < ε) :
    IsOpen {τ : unitInterval | (w τ).inPatch x V ∧
      ∀ i, chartSobolevENorm V k 2
        (fun y => (w τ).coord x e y i - a.coord x e y i) < ENNReal.ofReal ε} := by
  rw [isOpen_iff_mem_nhds]
  intro τ₀ ⟨hpatch₀, hnorm₀⟩
  have hev_patch : ∀ᶠ τ : unitInterval in 𝓝 τ₀, (w τ).inPatch x V := by
    refine hVc.eventually_forall_of_forall_eventually fun y hy => ?_
    exact ((isOpen_extChartAt_source x).preimage (hw.joint)).mem_nhds
      (hpatch₀ hy)
  have hball_ex : ∀ y ∈ closure V, ∃ rad : ℝ, 0 < rad ∧ ∀ i : Fin n,
      Tendsto (fun τ : unitInterval =>
        chartSobolevENorm (ball y rad) k 2
          (fun z => (w τ).coord x e z i - (w τ₀).coord x e z i))
        (𝓝 τ₀) (𝓝 0) :=
    fun y hy => hw.ball_limit x e τ₀ (hpatch₀ hy)
  choose rad hrad hrad_tend using hball_ex
  have hcov : closure V ⊆ ⋃ y : closure V, ball y.1 (rad y.1 y.2) := fun y hy =>
    Set.mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hrad y hy)⟩
  obtain ⟨s, hs⟩ := hVc.elim_finite_subcover (fun y : closure V => ball y.1 (rad y.1 y.2))
    (fun _ => isOpen_ball) hcov
  have hV_cov : V ⊆ ⋃ j ∈ s, ball j.1 (rad j.1 j.2) := subset_closure.trans hs
  letI : Fintype s := Finset.fintypeCoeSort s
  have hV_cov' : V ⊆ ⋃ j : s, ball j.1.1 (rad j.1.1 j.1.2) := by
    intro y hy
    obtain ⟨j, hj, hmem⟩ := Set.mem_iUnion₂.1 (hV_cov hy)
    exact Set.mem_iUnion.2 ⟨⟨j, hj⟩, hmem⟩
  have hdiff_tend : ∀ i : Fin n,
      Tendsto (fun τ : unitInterval =>
        chartSobolevENorm V k 2
          (fun z => (w τ).coord x e z i - (w τ₀).coord x e z i))
        (𝓝 τ₀) (𝓝 0) := by
    intro i
    have hsum_tend : Tendsto (fun τ : unitInterval =>
        ((chartMultiIndices k).card : ℝ≥0∞) *
          ∑ j : s, chartSobolevENorm (ball j.1.1 (rad j.1.1 j.1.2)) k 2
            (fun z => (w τ).coord x e z i - (w τ₀).coord x e z i))
        (𝓝 τ₀) (𝓝 0) := by
      have h1 : Tendsto (fun τ : unitInterval =>
          ∑ j : s, chartSobolevENorm (ball j.1.1 (rad j.1.1 j.1.2)) k 2
            (fun z => (w τ).coord x e z i - (w τ₀).coord x e z i))
          (𝓝 τ₀) (𝓝 0) := by
        simpa only [Finset.sum_const_zero] using
          tendsto_finset_sum Finset.univ fun (j : s) _ => hrad_tend j.1.1 j.1.2 i
      simpa only [mul_zero] using (ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.natCast_ne_top _)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
      (Eventually.of_forall fun _ => zero_le _) ?_
    filter_upwards [hev_patch] with τ hτp
    have hsobτ := (hwe τ).1 x V hV hVc hτp n e i
    have hsob0 := (hwe τ₀).1 x V hV hVc hpatch₀ n e i
    exact enorm_le_sum_cover hV (fun _ => isOpen_ball) hV_cov' (isChartSobolev_sub_neck hV hsobτ hsob0)
  have hev_all : ∀ᶠ τ : unitInterval in 𝓝 τ₀,
      ∀ i : Fin n, chartSobolevENorm V k 2
        (fun z => (w τ).coord x e z i - a.coord x e z i) < ENNReal.ofReal ε := by
    rw [Filter.eventually_all]
    intro i
    have hgap_pos : 0 < ENNReal.ofReal ε - chartSobolevENorm V k 2
        (fun z => (w τ₀).coord x e z i - a.coord x e z i) :=
      tsub_pos_of_lt (hnorm₀ i)
    have hev_i := (hdiff_tend i).eventually (isOpen_Iio.mem_nhds hgap_pos)
    filter_upwards [hev_patch, hev_i] with τ hτp hτi
    have hsobτ := (hwe τ).1 x V hV hVc hτp n e i
    have hsob0 := (hwe τ₀).1 x V hV hVc hpatch₀ n e i
    have hsoba := ha.1 x V hV hVc haV n e i
    have htri := enorm_add_le_neck hV (isChartSobolev_sub_neck hV hsobτ hsob0)
      (isChartSobolev_sub_neck hV hsob0 hsoba)
    have heq_f : (fun z => ((w τ).coord x e z i - (w τ₀).coord x e z i) +
        ((w τ₀).coord x e z i - a.coord x e z i)) =
        fun z => (w τ).coord x e z i - a.coord x e z i := by
      funext z; ring
    rw [heq_f] at htri
    exact lt_of_le_of_lt htri (lt_tsub_iff_right.1 hτi)
  filter_upwards [hev_patch, hev_all] with τ hτp hτa
  exact ⟨hτp, hτa⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
