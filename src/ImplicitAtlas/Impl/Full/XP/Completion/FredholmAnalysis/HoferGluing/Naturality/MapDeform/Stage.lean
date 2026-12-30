import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Translated
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Join
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.ShiftedTail

/-! # Continuity of the actual preglued maps at each sufficiently large length -/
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
variable {T : FloerTarget} {p q r : FloerEnd T} {k R R₁ R₂ : ℕ} {δ L : ℝ}
  {γ₁ : unitInterval → FloerStage T p q k δ R₁}
  {γ₂ : unitInterval → FloerStage T q r k δ R₂}
  {w : unitInterval → FloerCylinderMap T p r} {A : FloerTube q}

def mapStage (a : FloerStage T p r k δ R) (u : FloerCylinderMap T p r)
    (hu : u.weighted k δ) : FloerStage T p r k δ R :=
  ⟨a.path,a.small,u,hu,a.left,a.right⟩

theorem translated_of_pre
    (h₁ : @Continuous unitInterval _ inferInstance (FloerStage.standard T p q k δ R₁) γ₁)
    (h₂ : @Continuous unitInterval _ inferInstance (FloerStage.standard T q r k δ R₂) γ₂)
    (hw : ∀ t, PreMap A L (γ₁ t).map (γ₂ t).map (w t))
    (z : unitInterval → FloerStage T q q k δ 0)
    (hz : @Continuous unitInterval _ inferInstance (FloerStage.standard T q q k δ 0) z)
    (he : ∀ t, ∀ y : PlaneCoord, |y 1| ≤ 3/2 → (z t).map.outward true y = (w t).outward true y) :
    Translates k δ w := by
  intro y
  by_cases hp : 1 < y 1
  · refine ⟨p,q,R₁,γ₁,!₂[0,-L],h₁,?_⟩
    filter_upwards [(isOpen_lt continuous_const cont1).mem_nhds hp] with y hy t
    change (w t).u ((y 0 : FloerTime),y 1) = (γ₁ t).map.u (((y 0+0 : ℝ) : FloerTime),y 1 + -L)
    rw [add_zero,← sub_eq_add_neg,(hw t).pos _ _ hy.le]
  by_cases hn : y 1 < -1
  · refine ⟨q,r,R₂,γ₂,!₂[0,L],h₂,?_⟩
    filter_upwards [(isOpen_lt cont1 continuous_const).mem_nhds hn] with y hy t
    change (w t).u ((y 0 : FloerTime),y 1) = (γ₂ t).map.u (((y 0+0 : ℝ) : FloerTime),y 1 + L)
    rw [add_zero,(hw t).neg _ _ hy.le]
  have h : |y 1| < 3/2 := abs_lt.mpr ⟨by linarith,by linarith⟩
  refine ⟨q,q,0,z,0,hz,?_⟩
  filter_upwards [(isOpen_lt cont1.abs continuous_const).mem_nhds h] with y hy t
  rw [add_zero,he t y hy.le]

theorem continuous_map_stage
    (h₁ : @Continuous unitInterval _ inferInstance (FloerStage.standard T p q k δ R₁) γ₁)
    (h₂ : @Continuous unitInterval _ inferInstance (FloerStage.standard T q r k δ R₂) γ₂)
    (hw : ∀ t, PreMap A L (γ₁ t).map (γ₂ t).map (w t))
    (hc : Translates k δ w) (he : ∀ t, (w t).weighted k δ)
    (a : FloerStage T p r k δ R) :
    @Continuous unitInterval _ inferInstance (FloerStage.standard T p r k δ R)
      (fun t => mapStage a (w t) (he t)) := by
  obtain ⟨Bp,-,-,-⟩ := (γ₁ 0).weighted.2 true
  obtain ⟨Br,-,-,-⟩ := (γ₂ 0).weighted.2 false
  obtain ⟨M,hM,hp,hr⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((uniform_tails h₁ true Bp 1 zero_lt_one).and (uniform_tails h₂ false Br 1 zero_lt_one))).exists
  let B : ∀ b : Bool, FloerTube (floerOrbitAt p r b) := fun b =>
    match b with | true => Bp | false => Br
  let C := max (M + L) 1
  have hC : 0 ≤ C := zero_le_one.trans (le_max_right _ _)
  rw [← (floerTopologyAnalysis T p r k δ).2 R B C hC, FloerStage.topology,
    continuous_induced_rng, continuous_generateFrom_iff]
  rintro _ hb
  cases hb with
  | h f x j K _ _ ε _ =>
    rcases Classical.em (∀ y ∈ K,
        ‖iteratedFDeriv ℝ j (a.path.hCoord x) y -
          iteratedFDeriv ℝ j (f.hCoord x) y‖ < ε) with ht | ht
    · convert isOpen_univ; ext _; exact iff_true_intro ht
    · convert isOpen_empty; ext _; exact iff_false_intro ht
  | j f x v j K _ _ ε _ =>
    rcases Classical.em (∀ y ∈ K,
        ‖iteratedFDeriv ℝ j (a.path.jCoord x v) y -
          iteratedFDeriv ℝ j (f.jCoord x v) y‖ < ε) with ht | ht
    · convert isOpen_univ; ext _; exact iff_true_intro ht
    · convert isOpen_empty; ext _; exact iff_false_intro ht
  | core f hf x V hV hVc hfV n e ε hε =>
    exact hc.open_core he f hf x V hV hVc hfV n e ε hε
  | tail f _ b B' hB N hN _ ε hε =>
    have hMN : M ≤ N-L := by linarith [(le_max_left _ _).trans hN]
    have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
    have hNN := hM.trans hMN
    cases b with
    | true =>
      have hB' : B' = Bp := Set.mem_singleton_iff.mp hB
      subst B'
      have hi : ∀ t, (γ₁ t).map.inTube true Bp (N-L) :=
        fun t y hy => (hp t).1.1 y (hMN.trans hy)
      have hwi : ∀ t, (w t).inTube true Bp N := by
        intro t y hy
        change (w t).u ((y 0 : FloerTime),y 1) ∈ Bp.image (y 0 : FloerTime)
        rw [(hw t).pos _ _ (hN1.trans hy)]
        exact hi t !₂[y 0,y 1-L] (sub_le_sub_right hy _)
      have ht := translate_open h₁ true Bp hNN hi (fun t => (w t).logAt true Bp)
        (fun t y hy => by
          change Bp.log (y 0 : FloerTime) ((w t).u ((y 0 : FloerTime),y 1)) =
            Bp.log ((y 0+0 : ℝ) : FloerTime) ((γ₁ t).map.u (((y 0+0 : ℝ) : FloerTime),y 1 + -L))
          rw [add_zero,← sub_eq_add_neg,(hw t).pos _ _ (hN1.trans (le_of_lt hy))])
        (f.logAt true Bp) ε hε
      convert ht using 1
      ext t
      exact and_iff_right (hwi t)
    | false =>
      have hB' : B' = Br := Set.mem_singleton_iff.mp hB
      subst B'
      have hi : ∀ t, (γ₂ t).map.inTube false Br (N-L) :=
        fun t y hy => (hr t).1.1 y (hMN.trans hy)
      have hwi : ∀ t, (w t).inTube false Br N := by
        intro t y hy
        change (w t).u ((y 0 : FloerTime),-y 1) ∈ Br.image (y 0 : FloerTime)
        rw [(hw t).neg _ _ (neg_le_neg (hN1.trans hy)),show -y 1+L = -(y 1-L) by ring]
        exact hi t !₂[y 0,y 1-L] (sub_le_sub_right hy _)
      have ht := translate_open h₂ false Br hNN hi (fun t => (w t).logAt false Br)
        (fun t y hy => by
          change Br.log (y 0 : FloerTime) ((w t).u ((y 0 : FloerTime),-y 1)) =
            Br.log ((y 0+0 : ℝ) : FloerTime) ((γ₂ t).map.u (((y 0+0 : ℝ) : FloerTime),-(y 1 + -L)))
          rw [add_zero,(hw t).neg _ _ (neg_le_neg (hN1.trans (le_of_lt hy))),
            show -y 1+L = -(y 1 + -L) by ring])
        (f.logAt false Br) ε hε
      convert ht using 1
      ext t
      exact and_iff_right (hwi t)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
