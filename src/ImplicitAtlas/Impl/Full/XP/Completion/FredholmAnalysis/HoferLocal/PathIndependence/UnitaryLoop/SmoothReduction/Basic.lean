import ImplicitAtlas.Specs.Full.EL.FloerPathIndependenceSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Basic

noncomputable section

open scoped Manifold ContDiff
open Set Filter
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.SmoothReduction

private theorem exists_modelledDatum {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    (s : FloerStage T p q k δ R) :
    ∃ m : FloerModelledDatum T p q k δ, m.stage.path = s.path ∧ m.stage.map = s.map := by
  obtain ⟨W, Y, hW1, hW2, hY1, hY2, op, hW, hY, src, tgt, hop⟩ :=
    FloerDerivative.existence s.includeData.1
  letI := hW1
  letI := hW2
  letI := hY1
  letI := hY2
  letI := hW
  letI := hY
  exact ⟨⟨R, s, W, Y, hW, hY, op, src, tgt, hop,
    FloerOperatorFredholm.proved s.includeData.1 W Y src tgt op hop⟩, rfl, rfl⟩

private theorem discrete_of_subsingleton {T : FloerTarget} (hsub : Subsingleton T.E) :
    DiscreteTopology T.M := by
  have hsing : ∀ x : T.M, IsOpen ({x} : Set T.M) := by
    intro x
    have heq : ({x} : Set T.M) = (extChartAt T.I x).source := by
      ext y
      constructor
      · rintro rfl
        exact mem_extChartAt_source y
      · intro hy
        have h1 : extChartAt T.I x y = extChartAt T.I x x := Subsingleton.elim _ _
        exact (extChartAt T.I x).injOn hy (mem_extChartAt_source x) h1
    rw [heq]
    exact isOpen_extChartAt_source x
  refine ⟨TopologicalSpace.ext_iff.2 fun s => iff_true_intro ?_⟩
  rw [← Set.biUnion_of_singleton s]
  exact isOpen_biUnion fun x _ => hsing x

private theorem const_of_continuous_real_discrete {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] {f : ℝ → X} (hf : Continuous f) (a b : ℝ) : f a = f b := by
  have hcl : IsClopen {r : ℝ | f r = f b} :=
    ⟨(isClosed_discrete ({f b} : Set X)).preimage hf,
      (isOpen_discrete ({f b} : Set X)).preimage hf⟩
  rcases isClopen_iff.1 hcl with h0 | h1
  · exfalso
    have hb : b ∈ ({r : ℝ | f r = f b} : Set ℝ) := rfl
    rw [h0] at hb
    exact hb
  · have ha : a ∈ ({r : ℝ | f r = f b} : Set ℝ) := by rw [h1]; trivial
    exact ha

private theorem smoothEndConstant_of_subsingleton {T : FloerTarget} {p q : FloerEnd T}
    {k : ℕ} {δ : ℝ} {R : ℕ} (s : FloerStage T p q k δ R)
    (hsub : Subsingleton T.E) : FloerMapSmoothEndConstant s.map := by
  haveI : DiscreteTopology T.M := discrete_of_subsingleton (T := T) hsub
  have hp_loop : ∀ t : FloerTime, p.loop t = p.loop 0 := by
    intro t
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective t
    exact const_of_continuous_real_discrete p.smooth.continuous θ 0
  have hmaps : ∀ (w : FloerCylinderMap T p q) (z : FloerTime × ℝ), w.u z = p.loop 0 := by
    intro w z
    have hO : IsOpen (({p.loop 0} : Set T.M) ×ˢ (Set.univ : Set AngleCircle)) :=
      (isOpen_discrete _).prod isOpen_univ
    have hmem : ∀ t : AngleCircle, (p.loop (unitCircleToAngle.symm t), t) ∈
        ({p.loop 0} : Set T.M) ×ˢ (Set.univ : Set AngleCircle) := by
      intro t
      refine ⟨?_, mem_univ _⟩
      change p.loop (unitCircleToAngle.symm t) = p.loop 0
      exact hp_loop _
    obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.1 (w.positive _ hO hmem)
    have hs₀' : w.u (z.1, s₀) = p.loop 0 := by
      have h1 := (hs₀ s₀ le_rfl (unitCircleToAngle z.1)).1
      simpa using h1
    have hcont_s : Continuous (fun s : ℝ => w.u (z.1, s)) :=
      w.u.continuous.comp (continuous_const.prod_mk continuous_id)
    exact (const_of_continuous_real_discrete hcont_s z.2 s₀).trans hs₀'
  have hq_loop_const : ∀ t : FloerTime, q.loop t = q.loop 0 := by
    intro t
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective t
    exact const_of_continuous_real_discrete q.smooth.continuous θ 0
  have hq0 : q.loop 0 = p.loop 0 := by
    let O : Set (T.M × AngleCircle) :=
      ({q.loop 0} : Set T.M) ×ˢ (Set.univ : Set AngleCircle)
    have hO : IsOpen O := (isOpen_discrete _).prod isOpen_univ
    have hmem : ∀ t : AngleCircle, (q.loop (unitCircleToAngle.symm t), t) ∈ O := by
      intro t
      refine ⟨?_, mem_univ _⟩
      change q.loop (unitCircleToAngle.symm t) = q.loop 0
      exact hq_loop_const _
    obtain ⟨s₀, hs₀⟩ := Filter.eventually_atBot.1 (s.map.negative _ hO hmem)
    have h1 := (hs₀ s₀ le_rfl (unitCircleToAngle (0 : FloerTime))).1
    have hu1 : s.map.u (unitCircleToAngle.symm (unitCircleToAngle (0 : FloerTime)), s₀) =
        p.loop 0 := by
      simpa using hmaps s.map
        ((unitCircleToAngle.symm (unitCircleToAngle (0 : FloerTime)) : FloerTime), s₀)
    exact h1.symm.trans hu1
  have hq_loop : ∀ t : FloerTime, q.loop t = p.loop 0 := by
    intro t
    exact (hq_loop_const t).trans hq0
  have hcont : Continuous (s.map.outward true) :=
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.outward_cont
      s.map true
  have hloc : IsLocallyConstant (s.map.outward true) :=
    (IsLocallyConstant.iff_continuous (s.map.outward true)).2 hcont
  have hconst : s.map.outward true = Function.const PlaneCoord (s.map.outward true 0) :=
    hloc.eq_const 0
  have hsmooth :
      (letI := T.σ.manifold; ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (s.map.outward true)) := by
    rw [hconst]
    exact contMDiff_const
  refine ⟨hsmooth, 0, ?_⟩
  intro y _
  have hu : s.map.outward true y = p.loop 0 := by
    simpa [FloerCylinderMap.outward] using hmaps s.map ((y 0 : FloerTime), y 1)
  rw [hu]
  split_ifs with hy
  · rw [hp_loop (y 0 : FloerTime)]
  · rw [hq_loop (y 0 : FloerTime)]

private theorem smooth_datum_of_nontrivial {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) (hnt : Nontrivial T.E) :
    ∃ m₀ : FloerModelledDatum T p q k δ,
      FloerMapSmoothEndConstant m₀.stage.map ∧
      floerRelativeClass m₀.stage.map = floerRelativeClass m.stage.map := by
  obtain ⟨U, hUw, γ, hγcont, hγ0p, hγ0m, hγ1p, hγ1m, hUrel, hUsm, hUconst⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth.proved
      T p q k δ m.R m.stage hnt
  obtain ⟨m₀, hm₀p, hm₀m⟩ := exists_modelledDatum (γ 1)
  refine ⟨m₀, ?_, ?_⟩
  · rw [hm₀m, hγ1m]
    exact ⟨hUsm, hUconst⟩
  · rw [hm₀m, hγ1m]
    exact hUrel

theorem proved :
    ∀ (h : FamilyDet.PathLifting) (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
    (m : FloerModelledDatum T p q k δ) (t : FloerTransport m m),
    ∃ (δ₀ : ℝ) (m₀ : FloerModelledDatum T p q k δ₀),
      FloerMapSmoothEndConstant m₀.stage.map ∧
      ∃ (t₀ : FloerTransport m₀ m₀) (e : m.orientation ≃ₗ[ℤ] m₀.orientation),
        t.orientation h = e.trans ((t₀.orientation h).trans e.symm) := by
  intro h T p q k δ m t
  have hsm : ∃ m₀ : FloerModelledDatum T p q k δ,
      FloerMapSmoothEndConstant m₀.stage.map ∧
      floerRelativeClass m₀.stage.map = floerRelativeClass m.stage.map := by
    rcases subsingleton_or_nontrivial T.E with hsub | hnt
    · exact ⟨m, smoothEndConstant_of_subsingleton m.stage hsub, rfl⟩
    · exact smooth_datum_of_nontrivial m hnt
  obtain ⟨m₀, hm₀smooth, hm₀class⟩ := hsm
  have hcoh := ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.proved.1 h
  let hConcat : ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
      (m₁ m₂ m₃ : FloerModelledDatum T p q k δ),
      FloerTransport m₁ m₂ → FloerTransport m₂ m₃ → Nonempty (FloerTransport m₁ m₃) :=
    fun T p q k δ m₁ m₂ m₃ t₁ t₂ =>
      match hcoh T p q k δ m₁ m₂ m₃ t₁ t₂ with
      | ⟨t₃, _⟩ => ⟨t₃⟩
  obtain ⟨a⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.proved
      hConcat T p q k δ m₀ m hm₀class.symm
  let ar := ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.transportRev a
  let ta := ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.transportConcat t a
  let t₀ := ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.transportConcat ar ta
  refine ⟨δ, m₀, hm₀smooth, t₀, a.orientation h, ?_⟩
  have har : ar.orientation h = (a.orientation h).symm :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.rev_orientation h a
  have hta : ta.orientation h = (t.orientation h).trans (a.orientation h) :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.concat_orientation h t a
  have ht₀ : t₀.orientation h =
      (ar.orientation h).trans (ta.orientation h) :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.concat_orientation h ar ta
  rw [ht₀, har, hta]
  ext v
  simp [LinearEquiv.trans_apply]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.SmoothReduction
end
