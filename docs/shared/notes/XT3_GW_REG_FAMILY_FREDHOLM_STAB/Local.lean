import ImplicitAtlas.Specs.Full.GW.AtlasFamily

/-! The exponential of a tube read in one chart of the tangent bundle, and the resulting local
representation of the one parameter family of maps of the tuples along a line. -/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Bundle
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.Local

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

variable {I : Context}

lemma mfderiv_chartAt_tcc (x0 x : I.X) (v : I.V) :
    letI := I.J.ac.manifold
    x ∈ (chartAt I.V x0).source →
    (mfderiv 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) (chartAt I.V x0) x v : I.V) =
      tangentCoordChange 𝓘(ℝ,I.V) x x0 x v := by
  letI := I.J.ac.manifold
  intro hx
  have hd : MDifferentiableAt 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) (chartAt I.V x0) x :=
    (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ,I.V)) (H := I.V) (x := x0)).mdifferentiableOn
      (mod_cast le_top) |>.mdifferentiableAt ((chartAt I.V x0).open_source.mem_nhds hx)
  rw [hd.mfderiv]
  rfl

lemma extChart_tangent (x0 x : I.X) (v : I.V) :
    letI := I.J.ac.manifold
    x ∈ (chartAt I.V x0).source →
    (⟨x, v⟩ : I.TX) ∈ (extChartAt 𝓘(ℝ,I.V).tangent (⟨x0, 0⟩ : I.TX)).source ∧
    extChartAt 𝓘(ℝ,I.V).tangent (⟨x0, 0⟩ : I.TX) ⟨x, v⟩ =
      (chartAt I.V x0 x, (mfderiv 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) (chartAt I.V x0) x v : I.V)) := by
  letI := I.J.ac.manifold
  intro hx
  constructor
  · rw [extChartAt_source, TangentBundle.mem_chart_source_iff]
    exact hx
  · rw [mfderiv_chartAt_tcc x0 x v hx]
    rfl

lemma expChart (g : G I) (hg : g.Good) (x0 : I.X) :
    letI := I.J.ac.manifold
    ∃ (Gx : I.V × I.V → I.X) (O : Set (I.V × I.V)), IsOpen O ∧
      ContMDiffOn 𝓘(ℝ,I.V × I.V) 𝓘(ℝ,I.V) ∞ Gx O ∧
      ∀ x ∈ (chartAt I.V x0).source, ∀ v : I.V, (⟨x, v⟩ : I.TX) ∈ g.tube.source →
        (chartAt I.V x0 x, (mfderiv 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) (chartAt I.V x0) x v : I.V)) ∈ O ∧
        Gx (chartAt I.V x0 x, (mfderiv 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) (chartAt I.V x0) x v : I.V)) =
          g.tube.exp x v := by
  letI := I.J.ac.manifold
  letI := I.J.ac.finite
  have hT := hg.2.2.2.1
  set r0 : I.TX := ⟨x0, 0⟩ with hr0
  set e0 := extChartAt 𝓘(ℝ,I.V).tangent r0 with he0
  have htgt : IsOpen e0.target := isOpen_extChartAt_target (I := 𝓘(ℝ,I.V).tangent) r0
  have hsymm : ContMDiffOn 𝓘(ℝ,I.V × I.V) 𝓘(ℝ,I.V).tangent ∞ e0.symm e0.target :=
    contMDiffOn_extChartAt_symm r0
  refine ⟨fun q => g.tube.exp (e0.symm q).1 (e0.symm q).2, e0.target ∩ e0.symm ⁻¹' g.tube.source,
    hsymm.continuousOn.isOpen_inter_preimage htgt hT.1, ?_, ?_⟩
  · exact hT.2.2.1.comp (hsymm.mono inter_subset_left) (fun _ h => h.2)
  · intro x hx v hv
    obtain ⟨hs, he⟩ := extChart_tangent x0 x v hx
    have hl : e0.symm (e0 ⟨x, v⟩) = ⟨x, v⟩ := e0.left_inv hs
    rw [← he]
    refine ⟨⟨e0.map_source hs, ?_⟩, ?_⟩
    · change e0.symm (e0 ⟨x, v⟩) ∈ g.tube.source
      rw [hl]; exact hv
    · change g.tube.exp (e0.symm (e0 ⟨x, v⟩)).1 (e0.symm (e0 ⟨x, v⟩)).2 = g.tube.exp x v
      rw [hl]

/-- Near every point of the normalization the maps of the tuples at `ξ + s ζ`, read in a chart
of the target, are a fixed smooth function of `P z + s Q z`. -/
theorem local_rep (g : G I) (hg : g.Good) {p : g.D.P} (w : W g) {ξ ζ : (w.f p).X}
    (hξ : ξ ∈ w.dom p) (hev : ∀ᶠ s : ℝ in 𝓝 0, ξ + s • ζ ∈ w.dom p)
    (x : g.D.Riem p) (c : I.X)
    (hc : letI := I.J.ac.manifold;
      (w.tuple p ξ).map ((g.D.norm p).ν x) ∈ (chartAt I.V c).source)
    (hcont : ∀ η : (w.f p).X, letI := I.J.ac.manifold; Continuous (fun z : g.D.Riem p =>
      (⟨g.u p ((g.D.norm p).ν z), w.fld p η ((g.D.norm p).ν z)⟩ : I.TX))) :
    letI := I.J.ac.manifold
    ∃ (F : I.V × I.V → I.V) (O : Set (I.V × I.V)) (P Q : g.D.Riem p → I.V × I.V),
      IsOpen O ∧ ContDiffOn ℝ ∞ F O ∧ P x ∈ O ∧ ContinuousAt P x ∧ ContinuousAt Q x ∧
      ((∀ η : (w.f p).X, ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V).tangent 2 (fun z : g.D.Riem p =>
          (⟨g.u p ((g.D.norm p).ν z), w.fld p η ((g.D.norm p).ν z)⟩ : I.TX)) x) →
        ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V × I.V) 2 P x ∧
        ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V × I.V) 2 Q x) ∧
      ∀ᶠ q : ℝ × g.D.Riem p in 𝓝 (0, x),
        (w.tuple p (ξ + q.1 • ζ)).map ((g.D.norm p).ν q.2) ∈ (chartAt I.V c).source ∧
        P q.2 + q.1 • Q q.2 ∈ O ∧
        F (P q.2 + q.1 • Q q.2) =
          chartAt I.V c ((w.tuple p (ξ + q.1 • ζ)).map ((g.D.norm p).ν q.2)) := by
  letI := I.J.ac.manifold
  letI := I.J.ac.finite
  set u0 := g.u p ((g.D.norm p).ν x) with hu0
  obtain ⟨Gx, O0, hO0, hGx, hGeq⟩ := expChart g hg u0
  set r0 : I.TX := ⟨u0, 0⟩ with hr0
  set e0 := extChartAt 𝓘(ℝ,I.V).tangent r0 with he0
  set σ : (w.f p).X → g.D.Riem p → I.TX := fun η z =>
    ⟨g.u p ((g.D.norm p).ν z), w.fld p η ((g.D.norm p).ν z)⟩ with hσ
  set L : I.V × I.V →L[ℝ] I.V × I.V :=
    (ContinuousLinearMap.inr ℝ I.V I.V).comp (ContinuousLinearMap.snd ℝ I.V I.V) with hL
  set P : g.D.Riem p → I.V × I.V := fun z => e0 (σ ξ z) with hP
  set Q : g.D.Riem p → I.V × I.V := fun z => L (e0 (σ ζ z)) with hQ
  have hu : Continuous fun z : g.D.Riem p => g.u p ((g.D.norm p).ν z) :=
    (FiberBundle.continuous_proj I.V (TangentSpace 𝓘(ℝ,I.V) : I.X → Type _)).comp (hcont ξ)
  have hnear : ∀ᶠ z in 𝓝 x, g.u p ((g.D.norm p).ν z) ∈ (chartAt I.V u0).source :=
    hu.continuousAt.preimage_mem_nhds
      ((chartAt I.V u0).open_source.mem_nhds (mem_chart_source _ _))
  have hsrc : ∀ η z, g.u p ((g.D.norm p).ν z) ∈ (chartAt I.V u0).source → σ η z ∈ e0.source :=
    fun η z hz => (extChart_tangent u0 _ _ hz).1
  have hPc : ∀ η, ContinuousAt (fun z => e0 (σ η z)) x := fun η =>
    (continuousAt_extChartAt' (I := 𝓘(ℝ,I.V).tangent)
      (hsrc η x (mem_chart_source _ _))).comp (hcont η).continuousAt
  have hP2 : ∀ η, ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V).tangent 2 (σ η) x →
      ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V × I.V) 2 (fun z => e0 (σ η z)) x := by
    intro η h
    have hm : σ η x ∈ (chartAt (ModelProd I.V I.V) r0).source := by
      have := hsrc η x (mem_chart_source _ _)
      rwa [he0, extChartAt_source] at this
    exact (contMDiffAt_extChartAt' (I := 𝓘(ℝ,I.V).tangent) (x := r0) hm).comp x h
  have hval : ∀ (s : ℝ) (z : g.D.Riem p),
      g.u p ((g.D.norm p).ν z) ∈ (chartAt I.V u0).source → ξ + s • ζ ∈ w.dom p →
      P z + s • Q z ∈ O0 ∧
      Gx (P z + s • Q z) = (w.tuple p (ξ + s • ζ)).map ((g.D.norm p).ν z) := by
    intro s z hz hs
    set q := (g.D.norm p).ν z with hq
    set u := g.u p q with hu'
    let D : I.V →L[ℝ] I.V := mfderiv 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) (chartAt I.V u0) u
    have h1 : P z = (chartAt I.V u0 u, D (w.fld p ξ q)) := (extChart_tangent u0 _ _ hz).2
    have h2 : Q z = (0, D (w.fld p ζ q)) := by
      have h : e0 (σ ζ z) = (chartAt I.V u0 u, D (w.fld p ζ q)) :=
        (extChart_tangent u0 _ _ hz).2
      change L (e0 (σ ζ z)) = _
      rw [h]
      rfl
    have h3 : w.fld p (ξ + s • ζ) q = w.fld p ξ q + s • w.fld p ζ q := by
      simp only [map_add, _root_.map_smul, Pi.add_apply, Pi.smul_apply]
    have h4 : D (w.fld p (ξ + s • ζ) q) = D (w.fld p ξ q) + s • D (w.fld p ζ q) := by
      rw [h3, map_add, _root_.map_smul]
    have h5 : P z + s • Q z = (chartAt I.V u0 u, D (w.fld p (ξ + s • ζ) q)) := by
      rw [h1, h2, h4]
      simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
    rw [h5]
    exact hGeq u hz _ (hs.2.2.1 q)
  have h0 : ξ + (0:ℝ) • ζ = ξ := by rw [zero_smul, add_zero]
  have hx0 := hval 0 x (mem_chart_source _ _) (by rw [h0]; exact hξ)
  rw [zero_smul, add_zero, h0] at hx0
  set O := O0 ∩ Gx ⁻¹' (chartAt I.V c).source with hOdef
  have hO : IsOpen O :=
    hGx.continuousOn.isOpen_inter_preimage hO0 (chartAt I.V c).open_source
  have hPx : P x ∈ O := ⟨hx0.1, by change Gx (P x) ∈ (chartAt I.V c).source; rw [hx0.2]; exact hc⟩
  have hQc : ContinuousAt Q x := L.continuous.continuousAt.comp (hPc ζ)
  refine ⟨fun q => chartAt I.V c (Gx q), O, P, Q, hO, ?_, hPx, hPc ξ, hQc, ?_, ?_⟩
  · exact contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ,I.V))
      (H := I.V) (x := c)).comp (hGx.mono inter_subset_left) (fun q hq => hq.2))
  · intro h
    exact ⟨hP2 ξ (h ξ), L.contDiff.contMDiff.contMDiffAt.comp x (hP2 ζ (h ζ))⟩
  · have hjoint : ContinuousAt (fun q : ℝ × g.D.Riem p => P q.2 + q.1 • Q q.2) (0, x) :=
      (ContinuousAt.comp (x := ((0:ℝ), x)) (g := P) (f := Prod.snd) (hPc ξ)
        continuousAt_snd).add (continuousAt_fst.smul
        (ContinuousAt.comp (x := ((0:ℝ), x)) (g := Q) (f := Prod.snd) hQc continuousAt_snd))
    have hmem : ∀ᶠ q : ℝ × g.D.Riem p in 𝓝 (0, x), P q.2 + q.1 • Q q.2 ∈ O := by
      apply hjoint.preimage_mem_nhds
      apply hO.mem_nhds
      simpa only [zero_smul, add_zero] using hPx
    have hd : ∀ᶠ q : ℝ × g.D.Riem p in 𝓝 (0, x), ξ + q.1 • ζ ∈ w.dom p :=
      (continuousAt_fst (p := ((0:ℝ), x))).eventually hev
    have hn : ∀ᶠ q : ℝ × g.D.Riem p in 𝓝 (0, x),
        g.u p ((g.D.norm p).ν q.2) ∈ (chartAt I.V u0).source :=
      (continuousAt_snd (p := ((0:ℝ), x))).eventually hnear
    filter_upwards [hmem, hd, hn] with q hq1 hq2 hq3
    have h := hval q.1 q.2 hq3 hq2
    refine ⟨?_, hq1, ?_⟩
    · rw [← h.2]; exact hq1.2
    · change chartAt I.V c (Gx _) = _
      rw [h.2]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.Local
