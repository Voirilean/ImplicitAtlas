import ImplicitAtlas.Specs.Full.EL.FloerEnds
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Frame.Glue
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Frame.Variation

/-! The Hamiltonian flow germ around the whole periodic orbit of a nondegenerate endpoint,
obtained from the local flow on one period by iterating the return map and its local inverse. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL Set Filter
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport
open scoped ContDiff Manifold Topology

/-- The period-one Hamiltonian of an endpoint. -/
abbrev ham {T : FloerTarget} (p : FloerEnd T) : ℝ → T.M → ℝ :=
  fun t x => p.H x (t : FloerTime)

/-- A flow germ of the Hamiltonian vector field around the whole orbit. -/
structure Germ (T : FloerTarget) (p : FloerEnd T) where
  flow : ℝ → T.M → T.M
  region : Set (ℝ × T.M)
  opened : IsOpen region
  along : ∀ t : ℝ, (t, p.loop 0) ∈ region
  smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod T.I) T.I ∞ (Function.uncurry flow) region
  start : ∀ x, (0, x) ∈ region → flow 0 x = x
  trajectory : ∀ t : ℝ, flow t (p.loop 0) = p.loop (t : FloerTime)
  ode : ∀ t x, (t, x) ∈ region → MDifferentiableAt 𝓘(ℝ, ℝ) T.I (fun r => flow r x) t ∧
    mfderiv 𝓘(ℝ, ℝ) T.I (fun r => flow r x) t (1 : ℝ) =
      hamiltonianField T.σ (ham p t) (flow t x)
  segment : ∀ t x, (t, x) ∈ region → ∀ r ∈ Set.uIcc 0 t, (r, x) ∈ region
  period : ∀ t : ℝ, ∀ᶠ x in 𝓝 (p.loop 0), flow (t + 1) x = flow t (flow 1 x)
  nondeg : ∀ v : T.E, (mfderiv T.I T.I (flow 1) (p.loop 0) v : T.E) = v → v = 0
  injective : ∀ t : ℝ, ∀ v : T.E, (mfderiv T.I T.I (flow t) (p.loop 0) v : T.E) = 0 → v = 0

theorem eventually_iterate {X : Type*} [TopologicalSpace X] {f : X → X} {x0 : X}
    {P : (X → X) → X → Prop} (hfix : f x0 = x0) (hc : ∀ᶠ x in 𝓝 x0, ContinuousAt f x)
    (hid : ∀ᶠ x in 𝓝 x0, P id x)
    (hstep : ∀ g : X → X, ∀ᶠ x in 𝓝 x0, P g (f x) → P (g ∘ f) x) (n : ℕ) :
    ∀ᶠ x in 𝓝 x0, P (f^[n]) x := by
  have ht : Tendsto f (𝓝 x0) (𝓝 x0) := by
    have h := hc.self_of_nhds.tendsto
    rwa [hfix] at h
  induction n with
  | zero => exact hid
  | succ n ih =>
    filter_upwards [hstep (f^[n]), ht.eventually ih] with x h1 h2
    exact h1 h2

set_option maxHeartbeats 1600000 in
theorem exists_germ (T : FloerTarget) (p : FloerEnd T) : Nonempty (Germ T p) := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI := T.σ.finite
  haveI : CompleteSpace T.E := FiniteDimensional.complete ℝ T.E
  obtain ⟨U, φ, hU, hγU, hsm, hsol, htraj, hper, hnd⟩ := p.nondegenerate
  set x0 := p.loop 0 with hx0
  have hH : ContMDiff (𝓘(ℝ, ℝ).prod T.I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (ham p)) := p.smoothH
  have hHs : ∀ s, ContMDiff T.I 𝓘(ℝ, ℝ) ∞ (ham p s) := fun s =>
    hH.comp ((contMDiff_const (c := s)).prod_mk contMDiff_id)
  have hP : Function.Periodic (ham p) 1 := fun s => by
    funext x
    simp only [ham, AddCircle.coe_add_period]
  have hHint : ∀ (s s' : ℝ) (k : ℤ), s' = s + k → ham p s' = ham p s := by
    intro s s' k h
    have := (hP.int_mul k) s
    rw [mul_one] at this
    rw [h, this]
  have hfield : ∀ (q : T.M) (s s' : ℝ) (z : T.E), ham p s' = ham p s →
      fieldCoord T.σ (ham p) q s' z = fieldCoord T.σ (ham p) q s z := by
    intro q s s' z h
    unfold fieldCoord
    rw [h]
  set e := extChartAt T.I x0 with he
  set y0 := e x0 with hy0
  have hx0s : x0 ∈ e.source := mem_extChartAt_source x0
  have hy0t : y0 ∈ e.target := mem_extChartAt_target x0
  have hl0 : e.symm y0 = x0 := e.left_inv hx0s
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  have hφ0 : ∀ x ∈ U, φ 0 x = x := fun x hx => (hsol x hx).1
  have hφ1x0 : φ 1 x0 = x0 := hper
  have hφs : ∀ s ∈ Icc (0 : ℝ) 1, ContMDiffOn T.I T.I ∞ (φ s) U := fun s hs =>
    hsm.comp ((contMDiffOn_const (c := s)).prod_mk contMDiffOn_id) (fun x hx => ⟨hs, hx⟩)
  have hφ1at : ∀ x ∈ U, ContMDiffAt T.I T.I ∞ (φ 1) x := fun x hx =>
    (hφs 1 h11).contMDiffAt (hU.mem_nhds hx)
  set W1 := e.target ∩ e.symm ⁻¹' U with hW1def
  have hW1 : IsOpen W1 :=
    (continuousOn_extChartAt_symm x0).isOpen_inter_preimage (isOpen_extChartAt_target x0) hU
  have hy0W1 : y0 ∈ W1 := ⟨hy0t, by rw [mem_preimage, hl0]; exact hγU⟩
  set S := Icc (0 : ℝ) 1 ×ˢ W1 with hSdef
  set m : ℝ × T.E → T.M := fun z => φ z.1 (e.symm z.2) with hmdef
  have hm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, T.E)) T.I ∞ m S := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, T.E)) (𝓘(ℝ, ℝ).prod T.I) ∞
        (fun z : ℝ × T.E => (z.1, e.symm z.2)) S :=
      contMDiffOn_fst.prod_mk ((contMDiffOn_extChartAt_symm (I := T.I) x0).comp contMDiffOn_snd
        fun z hz => hz.2.1)
    exact hsm.comp h1 fun z hz => ⟨hz.1, hz.2.2⟩
  set S' := S ∩ m ⁻¹' e.source with hS'def
  set f0 : ℝ × T.E → T.E := fun z => e (m z) with hf0def
  have hf0 : ContDiffOn ℝ ∞ f0 S' := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, T.E)) 𝓘(ℝ, T.E) ∞ f0 S' :=
      (contMDiffOn_extChartAt (I := T.I) (x := x0) (n := ∞)).comp (hm.mono inter_subset_left)
        fun z hz => by
          have h : m z ∈ e.source := hz.2
          rwa [he, extChartAt_source] at h
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffOn_iff_contDiffOn] at h1
    exact h1
  have hmsource : ∀ s ∈ Icc (0 : ℝ) 1, m (s, y0) = x0 →
      ∃ ε > 0, ∀ z ∈ S, dist z (s, y0) < ε → m z ∈ e.source := by
    intro s hs h
    have h1 : ContinuousWithinAt m S (s, y0) := hm.continuousOn (s, y0) ⟨hs, hy0W1⟩
    have h2 : m ⁻¹' e.source ∈ 𝓝[S] (s, y0) :=
      h1.preimage_mem_nhdsWithin (by
        rw [h]; exact (isOpen_extChartAt_source x0).mem_nhds hx0s)
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 h2
    exact ⟨ε, hε, fun z hz hd => hb ⟨Metric.mem_ball.2 hd, hz⟩⟩
  have hm1 : m (1, y0) = x0 := by simp only [hmdef, hl0, hφ1x0]
  have hm0 : m (0, y0) = x0 := by simp only [hmdef, hl0, hφ0 x0 hγU]
  obtain ⟨ε1, hε1, hb1⟩ := hmsource 1 h11 hm1
  obtain ⟨ε0, hε0, hb0⟩ := hmsource 0 h01 hm0
  set k : T.E → T.E := fun y => e (φ 1 (e.symm y)) with hkdef
  have hky0 : k y0 = y0 := by
    change e (φ 1 (e.symm y0)) = y0
    rw [hl0, hφ1x0]
  have hsymmc : ContinuousAt e.symm y0 := (contMDiffAt_chart_symm x0 hy0t).continuousAt
  have hφ1c : ContinuousAt (fun y => φ 1 (e.symm y)) y0 := by
    have h : ContinuousAt (φ 1) (e.symm y0) := by
      rw [hl0]; exact (hφ1at x0 hγU).continuousAt
    exact ContinuousAt.comp (f := e.symm) h hsymmc
  have hφ1y0 : φ 1 (e.symm y0) = x0 := by rw [hl0, hφ1x0]
  have hkc : ContinuousAt k y0 := by
    have h : ContinuousAt e (φ 1 (e.symm y0)) := by
      rw [hφ1y0]; exact continuousAt_extChartAt x0
    exact ContinuousAt.comp (f := fun y => φ 1 (e.symm y)) h hφ1c
  have hWev : ∀ᶠ y in 𝓝 y0, y ∈ W1 ∧ φ 1 (e.symm y) ∈ U ∧ φ 1 (e.symm y) ∈ e.source ∧
      dist (k y) y0 < ε0 ∧ dist y y0 < min ε1 ε0 := by
    have h1 : ∀ᶠ y in 𝓝 y0, φ 1 (e.symm y) ∈ U :=
      hφ1c.preimage_mem_nhds (hU.mem_nhds (by rw [hφ1y0]; exact hγU))
    have h2 : ∀ᶠ y in 𝓝 y0, φ 1 (e.symm y) ∈ e.source :=
      hφ1c.preimage_mem_nhds ((isOpen_extChartAt_source x0).mem_nhds (by rw [hφ1y0]; exact hx0s))
    have h3 : ∀ᶠ y in 𝓝 y0, dist (k y) y0 < ε0 :=
      hkc.preimage_mem_nhds (t := Metric.ball y0 ε0)
        (by rw [hky0]; exact Metric.ball_mem_nhds _ hε0)
    have h4 : ∀ᶠ y in 𝓝 y0, dist y y0 < min ε1 ε0 := Metric.ball_mem_nhds _ (lt_min hε1 hε0)
    filter_upwards [hW1.mem_nhds hy0W1, h1, h2, h3, h4] with y a1 a2 a3 a4 a5
    exact ⟨a1, a2, a3, a4, a5⟩
  obtain ⟨W, hWP, hW, hy0W⟩ := eventually_nhds_iff.1 hWev
  set δ := min (min ε1 ε0) 1 / 2 with hδdef
  have hδ : 0 < δ := by
    have : 0 < min (min ε1 ε0) 1 := lt_min (lt_min hε1 hε0) one_pos
    positivity
  have hδ1 : δ < ε1 := by
    have h1 : min (min ε1 ε0) 1 ≤ ε1 := (min_le_left _ _).trans (min_le_left _ _)
    rw [hδdef]; linarith
  have hδ0 : δ < ε0 := by
    have h1 : min (min ε1 ε0) 1 ≤ ε0 := (min_le_left _ _).trans (min_le_right _ _)
    rw [hδdef]; linarith
  have hδh : δ ≤ 1 / 2 := by
    have h1 : min (min ε1 ε0) 1 ≤ 1 := min_le_right _ _
    rw [hδdef]; linarith
  set a := 1 - δ with hadef
  set b := 1 + δ with hbdef
  have ha1 : a < 1 := by rw [hadef]; linarith
  have h1b : 1 < b := by rw [hbdef]; linarith
  have hleft : ∀ s ∈ Icc a 1, ∀ y ∈ W, (s, y) ∈ S' := by
    intro s hs y hy
    have hP' := hWP y hy
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨by have := hs.1; rw [hadef] at this; linarith, hs.2⟩
    refine ⟨⟨hsI, hP'.1⟩, hb1 (s, y) ⟨hsI, hP'.1⟩ ?_⟩
    rw [Prod.dist_eq]
    refine max_lt ?_ (lt_of_lt_of_le hP'.2.2.2.2 (min_le_left _ _))
    change dist s 1 < ε1
    rw [Real.dist_eq, abs_lt]
    have := hs.1
    rw [hadef] at this
    exact ⟨by linarith, by linarith [hs.2]⟩
  have hsymmk : ∀ y ∈ W, e.symm (k y) = φ 1 (e.symm y) := fun y hy =>
    e.left_inv (hWP y hy).2.2.1
  have hright : ∀ s ∈ Icc 1 b, ∀ y ∈ W, (s - 1, k y) ∈ S' := by
    intro s hs y hy
    have hP' := hWP y hy
    have hsI : s - 1 ∈ Icc (0 : ℝ) 1 := by
      have h := hs.2
      rw [hbdef] at h
      exact ⟨by linarith [hs.1], by linarith⟩
    have hkW : k y ∈ W1 :=
      ⟨e.map_source hP'.2.2.1, by rw [mem_preimage, hsymmk y hy]; exact hP'.2.1⟩
    refine ⟨⟨hsI, hkW⟩, hb0 (s - 1, k y) ⟨hsI, hkW⟩ ?_⟩
    rw [Prod.dist_eq]
    refine max_lt ?_ hP'.2.2.2.1
    change dist (s - 1) 0 < ε0
    rw [Real.dist_eq, abs_lt]
    have h := hs.2
    rw [hbdef] at h
    exact ⟨by linarith [hs.1], by linarith⟩
  have hkW : ContDiffOn ℝ ∞ k W :=
    hf0.comp ((contDiff_const (c := (1 : ℝ))).prod contDiff_id).contDiffOn
      fun y hy => hleft 1 ⟨le_of_lt ha1, le_refl _⟩ y hy
  set f : ℝ × T.E → T.E := f0 with hfdef
  set g : ℝ × T.E → T.E := fun z => f0 (z.1 - 1, k z.2) with hgdef
  set V : ℝ × T.E → T.E := fun z => fieldCoord T.σ (ham p) x0 z.1 z.2 with hVdef
  set O : Set (ℝ × T.E) := univ ×ˢ e.target with hOdef
  have hO : IsOpen O := isOpen_univ.prod (isOpen_extChartAt_target x0)
  have hV : ContDiffOn ℝ ∞ V O := fun z hz =>
    (contDiffAt_fieldCoord T.σ (ham p) x0 hH z.1 hz.2).contDiffWithinAt
  have hf : ContDiffOn ℝ ∞ f (Icc a 1 ×ˢ W) := hf0.mono fun z hz => hleft z.1 hz.1 z.2 hz.2
  have hg : ContDiffOn ℝ ∞ g (Icc 1 b ×ˢ W) := by
    refine hf0.comp ((contDiffOn_fst.sub contDiffOn_const).prod
      (hkW.comp contDiffOn_snd fun z hz => hz.2)) fun z hz => hright z.1 hz.1 z.2 hz.2
  have hsolc : ∀ z ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q : T.M, φ s z ∈ (extChartAt T.I q).source →
      HasDerivAt (extChartAt T.I q ∘ fun r => φ r z)
        (fieldCoord T.σ (ham p) q s (extChartAt T.I q (φ s z))) s := by
    intro z hz s hs q hq
    have h := (hsol z hz).2 s hs
    exact chart_hasDerivAt T.σ (ham p) hHs q h.1 h.2 hq
  have hfo : ∀ t ∈ Icc a 1, ∀ y ∈ W, (t, f (t, y)) ∈ O ∧
      HasDerivWithinAt (fun r => f (r, y)) (V (t, f (t, y))) (Icc a 1) t := by
    intro t ht y hy
    have h := hleft t ht y hy
    have hsrc : φ t (e.symm y) ∈ e.source := h.2
    refine ⟨⟨mem_univ _, e.map_source hsrc⟩, ?_⟩
    exact (hsolc (e.symm y) h.1.2.2 t h.1.1 x0 hsrc).hasDerivWithinAt
  have hgo : ∀ t ∈ Icc 1 b, ∀ y ∈ W, (t, g (t, y)) ∈ O ∧
      HasDerivWithinAt (fun r => g (r, y)) (V (t, g (t, y))) (Icc 1 b) t := by
    intro t ht y hy
    have h := hright t ht y hy
    have hsrc : φ (t - 1) (e.symm (k y)) ∈ e.source := h.2
    refine ⟨⟨mem_univ _, e.map_source hsrc⟩, ?_⟩
    have h1 := (hsolc (e.symm (k y)) h.1.2.2 (t - 1) h.1.1 x0 hsrc).comp_sub_const t 1
    have h2 := hfield x0 t (t - 1) (g (t, y)) (hHint t (t - 1) (-1) (by push_cast; ring))
    have h3 : V (t, g (t, y)) = fieldCoord T.σ (ham p) x0 (t - 1) (g (t, y)) := h2.symm
    rw [h3]
    exact h1.hasDerivWithinAt
  have hfg : ∀ y ∈ W, f (1, y) = g (1, y) := by
    intro y hy
    change k y = e (φ (1 - 1) (e.symm (k y)))
    rw [sub_self, hsymmk y hy, hφ0 _ (hWP y hy).2.1]
  set Fc : ℝ × T.E → T.E := fun z => if z.1 ≤ 1 then f z else g z with hFdef
  have hF : ContDiffOn ℝ ∞ Fc (Ioo a b ×ˢ W) :=
    glue_contDiffOn V O hO hV a 1 b ha1 h1b W hW f g hf hg hfo hgo hfg
  have hFf : ∀ s ≤ (1 : ℝ), ∀ y, Fc (s, y) = f (s, y) := fun s hs y => if_pos hs
  have hFg : ∀ s, 1 ≤ s → ∀ y ∈ W, Fc (s, y) = g (s, y) := by
    intro s hs y hy
    rcases eq_or_lt_of_le hs with h | h
    · rw [← h, hFf 1 (le_refl _), hfg y hy]
    · exact if_neg (not_le.2 h)
  have hFo : ∀ s ∈ Ioo a b, ∀ y ∈ W, Fc (s, y) ∈ e.target ∧
      HasDerivAt (fun r => Fc (r, y)) (V (s, Fc (s, y))) s := by
    intro s hs y hy
    rcases lt_trichotomy s 1 with h | h | h
    · have hsI : s ∈ Icc a 1 := ⟨le_of_lt hs.1, le_of_lt h⟩
      have h1 := hfo s hsI y hy
      rw [hFf s (le_of_lt h)]
      refine ⟨h1.1.2, (h1.2.hasDerivAt (Icc_mem_nhds hs.1 h)).congr_of_eventuallyEq ?_⟩
      filter_upwards [Iio_mem_nhds h] with r hr
      exact hFf r (le_of_lt hr) y
    · subst h
      have hsI : (1 : ℝ) ∈ Icc a 1 := ⟨le_of_lt ha1, le_refl _⟩
      have hsI' : (1 : ℝ) ∈ Icc 1 b := ⟨le_refl _, le_of_lt h1b⟩
      have h1 := hfo 1 hsI y hy
      have h2 := hgo 1 hsI' y hy
      have hF1 : Fc (1, y) = f (1, y) := hFf 1 (le_refl _) y
      refine ⟨by rw [hF1]; exact h1.1.2, ?_⟩
      have k1 : HasDerivWithinAt (fun r => Fc (r, y)) (V (1, Fc (1, y))) (Icc a 1) 1 := by
        rw [hF1]
        exact h1.2.congr (fun r hr => hFf r hr.2 y) hF1
      have k2 : HasDerivWithinAt (fun r => Fc (r, y)) (V (1, Fc (1, y))) (Icc 1 b) 1 := by
        have h3 : V (1, Fc (1, y)) = V (1, g (1, y)) := by rw [hF1, hfg y hy]
        rw [h3]
        exact h2.2.congr (fun r hr => hFg r hr.1 y hy) (hFg 1 (le_refl _) y hy)
      have k3 := k1.union k2
      rw [Icc_union_Icc_eq_Icc (le_of_lt ha1) (le_of_lt h1b)] at k3
      exact k3.hasDerivAt (Icc_mem_nhds ha1 h1b)
    · have hsI : s ∈ Icc 1 b := ⟨le_of_lt h, le_of_lt hs.2⟩
      have h1 := hgo s hsI y hy
      rw [hFg s (le_of_lt h) y hy]
      refine ⟨h1.1.2, (h1.2.hasDerivAt (Icc_mem_nhds h hs.2)).congr_of_eventuallyEq ?_⟩
      filter_upwards [Ioi_mem_nhds h] with r hr
      exact hFg r (le_of_lt hr) y hy
  have hFat : ∀ s ∈ Ioo a b, ∀ y ∈ W,
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, T.E)) 𝓘(ℝ, T.E) ∞ Fc (s, y) := by
    intro s hs y hy
    have h := hF.contDiffAt ((isOpen_Ioo.prod hW).mem_nhds (show (s, y) ∈ Ioo a b ×ˢ W from
      ⟨hs, hy⟩))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h.contMDiffAt
  have heat : ∀ x ∈ e.source, ContMDiffAt T.I 𝓘(ℝ, T.E) ∞ e x := by
    intro x hx
    have h : x ∈ (chartAt T.B x0).source := by rwa [he, extChartAt_source] at hx
    exact (contMDiffOn_extChartAt (I := T.I) (n := ∞) (x := x0)).contMDiffAt
      ((chartAt T.B x0).open_source.mem_nhds h)
  have hyW : ∀ y ∈ W, y ∈ e.target := fun y hy => (hWP y hy).1.1
  -- the germ on a neighbourhood of time one
  set G2 : ℝ → T.M → T.M := fun s x => e.symm (Fc (s, e x)) with hG2def
  set N1 := e.source ∩ e ⁻¹' W with hN1def
  have hN1 : IsOpen N1 := by
    have h := isOpen_extChartAt_preimage (I := T.I) x0 hW
    rwa [← extChartAt_source T.I] at h
  have hx0N1 : x0 ∈ N1 := ⟨hx0s, hy0W⟩
  set R2 := Ioo a b ×ˢ N1 with hR2def
  have hR2 : IsOpen R2 := isOpen_Ioo.prod hN1
  have hG2sm : ContMDiffOn (𝓘(ℝ, ℝ).prod T.I) T.I ∞ (Function.uncurry G2) R2 := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod T.I) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, T.E)) ∞
        (fun z : ℝ × T.M => (z.1, e z.2)) (s, x) :=
      contMDiffAt_fst.prod_mk (ContMDiffAt.comp (f := Prod.snd) (s, x) (heat x hx.1)
        contMDiffAt_snd)
    have h2 := ContMDiffAt.comp (f := fun z : ℝ × T.M => (z.1, e z.2)) (s, x)
      (hFat s hs (e x) hx.2) h1
    exact ContMDiffAt.comp (f := fun z : ℝ × T.M => Fc (z.1, e z.2)) (s, x)
      (contMDiffAt_chart_symm x0 (hFo s hs (e x) hx.2).1) h2
  have hG2ode : ∀ s x, (s, x) ∈ R2 → MDifferentiableAt 𝓘(ℝ, ℝ) T.I (fun r => G2 r x) s ∧
      mfderiv 𝓘(ℝ, ℝ) T.I (fun r => G2 r x) s (1 : ℝ) =
        hamiltonianField T.σ (ham p s) (G2 s x) := by
    rintro s x ⟨hs, hx⟩
    have h1 := hFo s hs (e x) hx.2
    have hc : ContinuousAt (fun r => G2 r x) s := by
      have h := (hG2sm.contMDiffAt (hR2.mem_nhds (show (s, x) ∈ R2 from ⟨hs, hx⟩))).continuousAt
      exact ContinuousAt.comp (f := fun r : ℝ => (r, x)) h
        (continuous_id.prod_mk continuous_const).continuousAt
    have hsrc : G2 s x ∈ e.source := e.map_target h1.1
    refine mfderiv_of_chart T.σ (ham p) hHs x0 (c := fun r => G2 r x) hc hsrc ?_
    have h2 : extChartAt T.I x0 (G2 s x) = Fc (s, e x) := e.right_inv h1.1
    rw [h2]
    refine h1.2.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact e.right_inv (hFo r hr (e x) hx.2).1
  -- the return map has injective derivative
  have hinjk : ∀ v : T.E, fderiv ℝ k y0 v = 0 → v = 0 := by
    intro v hv
    set s1 := (a + 1) / 2 with hs1def
    have hs1a : s1 ∈ Ioo a b := ⟨by rw [hs1def]; linarith, by rw [hs1def]; linarith⟩
    have hs11 : s1 < 1 := by rw [hs1def]; linarith
    have hs10 : 0 < s1 := by rw [hs1def, hadef]; linarith
    have hG1 : ∀ y ∈ W, G2 1 (e.symm y) = e.symm (k y) := by
      intro y hy
      change e.symm (Fc (1, e (e.symm y))) = e.symm (k y)
      rw [e.right_inv (hyW y hy), hFf 1 (le_refl _)]
    have hG1x0 : G2 1 x0 = x0 := by
      have h := hG1 y0 hy0W
      rwa [hl0, hky0, hl0] at h
    have hGs : ∀ y ∈ W, G2 s1 (e.symm y) = φ s1 (e.symm y) := by
      intro y hy
      change e.symm (Fc (s1, e (e.symm y))) = φ s1 (e.symm y)
      rw [e.right_inv (hyW y hy), hFf s1 (le_of_lt hs11)]
      exact e.left_inv (hleft s1 ⟨le_of_lt hs1a.1, le_of_lt hs11⟩ y hy).2
    have hGsx0 : G2 s1 x0 = φ s1 x0 := by
      have h := hGs y0 hy0W
      rwa [hl0] at h
    have v1 := variation T.σ (ham p) hH G2 R2 hR2 hG2sm x0 a b
      (fun s hs => ⟨hs, hx0N1⟩) hG2ode v 1 ⟨ha1, h1b⟩ (by
        rw [hG1x0]
        have h : (fun y => e (G2 1 (e.symm y))) =ᶠ[𝓝 y0] k := by
          filter_upwards [hW.mem_nhds hy0W] with y hy
          rw [hG1 y hy]
          exact e.right_inv (e.map_source (hWP y hy).2.2.1)
        change fderiv ℝ (fun y => e (G2 1 (e.symm y))) y0 v = 0
        rw [h.fderiv_eq]
        exact hv)
    have v2 := v1 s1 hs1a (φ s1 x0) (by rw [hGsx0]; exact mem_extChartAt_source _)
    have hφode : ∀ s x, (s, x) ∈ Ioo (0 : ℝ) 1 ×ˢ U →
        MDifferentiableAt 𝓘(ℝ, ℝ) T.I (fun r => φ r x) s ∧
        mfderiv 𝓘(ℝ, ℝ) T.I (fun r => φ r x) s (1 : ℝ) =
          hamiltonianField T.σ (ham p s) (φ s x) := fun s x h =>
      (hsol x h.2).2 s (Ioo_subset_Icc_self h.1)
    have v3 := variation T.σ (ham p) hH φ (Ioo (0 : ℝ) 1 ×ˢ U) (isOpen_Ioo.prod hU)
      (hsm.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)) x0 0 1
      (fun s hs => ⟨hs, hγU⟩) hφode v s1 ⟨hs10, hs11⟩ (by
        have h : (fun y => extChartAt T.I (φ s1 x0) (φ s1 (e.symm y))) =ᶠ[𝓝 y0]
            fun y => extChartAt T.I (φ s1 x0) (G2 s1 (e.symm y)) := by
          filter_upwards [hW.mem_nhds hy0W] with y hy
          rw [hGs y hy]
        change fderiv ℝ (fun y => extChartAt T.I (φ s1 x0) (φ s1 (e.symm y))) y0 v = 0
        rw [h.fderiv_eq]
        exact v2)
    -- let the time tend to zero
    set r := min ε0 1 / 2 with hrdef
    have hr : 0 < r := by
      have : 0 < min ε0 1 := lt_min hε0 one_pos
      positivity
    have hr1 : r ≤ 1 / 2 := by
      have h := min_le_right ε0 (1 : ℝ)
      rw [hrdef]; linarith
    have hr0 : r < ε0 := by
      have h := min_le_left ε0 (1 : ℝ)
      rw [hrdef]; linarith
    obtain ⟨r', hr', hbr⟩ := Metric.isOpen_iff.1 hW1 y0 hy0W1
    set ρ := min r r' with hρdef
    have hρ : 0 < ρ := lt_min hr hr'
    set T0 := Icc (0 : ℝ) r ×ˢ Metric.ball y0 ρ with hT0def
    have hT0 : T0 ⊆ S' := by
      rintro ⟨s, y⟩ ⟨hs, hy⟩
      have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
      have hyW1 : y ∈ W1 := hbr (Metric.ball_subset_ball (min_le_right _ _) hy)
      refine ⟨⟨hsI, hyW1⟩, hb0 (s, y) ⟨hsI, hyW1⟩ ?_⟩
      rw [Prod.dist_eq]
      refine max_lt ?_ (lt_of_lt_of_le (Metric.mem_ball.1 hy) ((min_le_left _ _).trans
        (le_of_lt hr0)))
      change dist s 0 < ε0
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact lt_of_le_of_lt hs.2 hr0
    have hT0u : UniqueDiffOn ℝ T0 := (uniqueDiffOn_Icc hr).prod Metric.isOpen_ball.uniqueDiffOn
    have hf0T : ContDiffOn ℝ ∞ f0 T0 := hf0.mono hT0
    have hcont : ContinuousOn (fun s => fderivWithin ℝ f0 T0 (s, y0) (0, v)) (Icc 0 r) := by
      have h1 := hf0T.continuousOn_fderivWithin hT0u (by exact_mod_cast le_top)
      have h2 : ContinuousOn (fun s => fderivWithin ℝ f0 T0 (s, y0)) (Icc 0 r) :=
        h1.comp (continuous_id.prod_mk continuous_const).continuousOn
          fun s hs => ⟨hs, Metric.mem_ball_self hρ⟩
      exact h2.clm_apply continuousOn_const
    have hslice : ∀ s ∈ Icc (0 : ℝ) r, HasFDerivAt (fun y => f0 (s, y))
        ((fderivWithin ℝ f0 T0 (s, y0)).comp (ContinuousLinearMap.inr ℝ ℝ T.E)) y0 := by
      intro s hs
      have h1 := ((hf0T (s, y0) ⟨hs, Metric.mem_ball_self hρ⟩).differentiableWithinAt
        (by exact_mod_cast le_top)).hasFDerivWithinAt
      have h2 := h1.comp y0 (hasFDerivAt_prod_mk_right s y0).hasFDerivWithinAt
        (s := Metric.ball y0 ρ) (fun y hy => ⟨hs, hy⟩)
      exact h2.hasFDerivAt (Metric.ball_mem_nhds _ hρ)
    have h0 : fderivWithin ℝ f0 T0 (0, y0) (0, v) = v := by
      have h1 := hslice 0 ⟨le_refl _, le_of_lt hr⟩
      have h2 : (fun y => f0 (0, y)) =ᶠ[𝓝 y0] id := by
        filter_upwards [Metric.ball_mem_nhds y0 hρ] with y hy
        have hyW1 : y ∈ W1 := hbr (Metric.ball_subset_ball (min_le_right _ _) hy)
        change e (φ 0 (e.symm y)) = y
        rw [hφ0 _ hyW1.2]
        exact e.right_inv hyW1.1
      have h3 := h1.unique ((hasFDerivAt_id y0).congr_of_eventuallyEq h2)
      have h4 := DFunLike.congr_fun h3 v
      exact h4
    have hz : ∀ s ∈ Ioo (0 : ℝ) r, fderivWithin ℝ f0 T0 (s, y0) (0, v) = 0 := by
      intro s hs
      have hsI : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
      have hsrc : φ s x0 ∈ e.source := by
        have h := (hT0 (show (s, y0) ∈ T0 from ⟨Ioo_subset_Icc_self hs,
          Metric.mem_ball_self hρ⟩)).2
        have h' : φ s (e.symm y0) ∈ e.source := h
        rwa [hl0] at h'
      have h1 := v3 s hsI x0 hsrc
      have h2 := (hslice s (Ioo_subset_Icc_self hs)).fderiv
      have h3 : fderiv ℝ (fun y => f0 (s, y)) y0 v = 0 := h1
      rw [h2] at h3
      exact h3
    have hlim : Tendsto (fun s => fderivWithin ℝ f0 T0 (s, y0) (0, v)) (𝓝[Ioo 0 r] 0)
        (𝓝 v) := by
      have h := (hcont 0 ⟨le_refl _, le_of_lt hr⟩).mono Ioo_subset_Icc_self
      have h' := h.tendsto
      rwa [h0] at h'
    have hlim0 : Tendsto (fun s => fderivWithin ℝ f0 T0 (s, y0) (0, v)) (𝓝[Ioo 0 r] 0)
        (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hz s hs).symm
    haveI : (𝓝[Ioo 0 r] (0 : ℝ)).NeBot := left_nhdsWithin_Ioo_neBot hr
    exact tendsto_nhds_unique hlim hlim0
  -- local inverse of the return map
  have hkat : ∀ y ∈ W, ContDiffAt ℝ ∞ k y := fun y hy => hkW.contDiffAt (hW.mem_nhds hy)
  set A := fderiv ℝ k y0 with hAdef
  have hAinj : Function.Injective (A : T.E →ₗ[ℝ] T.E) := by
    rw [injective_iff_map_eq_zero]
    exact fun v hv => hinjk v hv
  set Ae : T.E ≃L[ℝ] T.E :=
    (LinearEquiv.ofInjectiveEndo (A : T.E →ₗ[ℝ] T.E) hAinj).toContinuousLinearEquiv with hAedef
  have hAe : (Ae : T.E →L[ℝ] T.E) = A := ContinuousLinearMap.ext fun v => rfl
  have hkd : HasFDerivAt k (Ae : T.E →L[ℝ] T.E) y0 := by
    rw [hAe]
    exact ((hkat y0 hy0W).differentiableAt (by exact_mod_cast le_top)).hasFDerivAt
  have hks : HasStrictFDerivAt k (Ae : T.E →L[ℝ] T.E) y0 :=
    (hkat y0 hy0W).hasStrictFDerivAt' hkd (by exact_mod_cast le_top)
  set Q := hks.toPartialHomeomorph k with hQdef
  have hQk : (Q : T.E → T.E) = k := hks.toPartialHomeomorph_coe
  have hy0Q : y0 ∈ Q.source := hks.mem_toPartialHomeomorph_source
  set W4 := W ∩ (fun y => (fderiv ℝ k y).det) ⁻¹' {0}ᶜ with hW4def
  have hW4 : IsOpen W4 := by
    have h : ContinuousOn (fun y => (fderiv ℝ k y).det) W :=
      ContinuousLinearMap.continuous_det.comp_continuousOn
        (hkW.continuousOn_fderiv_of_isOpen hW (by exact_mod_cast le_top))
    exact h.isOpen_inter_preimage hW isOpen_compl_singleton
  have hy0W4 : y0 ∈ W4 := by
    refine ⟨hy0W, fun h => ?_⟩
    have h' : A.det = 0 := h
    have h2 : A.det = LinearMap.det
        ((LinearEquiv.ofInjectiveEndo (A : T.E →ₗ[ℝ] T.E) hAinj : T.E ≃ₗ[ℝ] T.E) :
          T.E →ₗ[ℝ] T.E) := rfl
    rw [h2] at h'
    exact (LinearEquiv.isUnit_det' _).ne_zero h'
  set N := Q.source ∩ W4 with hNdef
  have hNo : IsOpen N := Q.open_source.inter hW4
  set T1 := Q.target ∩ Q.symm ⁻¹' N with hT1def
  have hT1 : IsOpen T1 := Q.continuousOn_symm.isOpen_inter_preimage Q.open_target hNo
  have hQy0 : Q y0 = y0 := by rw [hQk, hky0]
  have hQs : Q.symm y0 = y0 := by
    have h := Q.left_inv hy0Q
    rwa [hQy0] at h
  have hy0T1 : y0 ∈ T1 := by
    refine ⟨?_, ?_⟩
    · have h := Q.map_source hy0Q
      rwa [hQy0] at h
    · rw [mem_preimage, hQs]; exact ⟨hy0Q, hy0W4⟩
  have hinv : ∀ y ∈ T1, k (Q.symm y) = y ∧ Q.symm y ∈ W ∧ ContDiffAt ℝ ∞ Q.symm y := by
    intro y hy
    have h1 : k (Q.symm y) = y := by
      have h := Q.right_inv hy.1
      rwa [hQk] at h
    have h2 : Q.symm y ∈ W4 := hy.2.2
    have h3 : (fderiv ℝ k (Q.symm y)).det ≠ 0 := h2.2
    refine ⟨h1, h2.1, ?_⟩
    have h4 : HasFDerivAt Q
        ((ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero _ h3 : T.E ≃L[ℝ] T.E) :
          T.E →L[ℝ] T.E) (Q.symm y) := by
      rw [hQk]
      exact ((hkat _ h2.1).differentiableAt (by exact_mod_cast le_top)).hasFDerivAt
    exact Q.contDiffAt_symm hy.1 h4 (by rw [hQk]; exact hkat _ h2.1)
  set ψ : T.M → T.M := fun x => e.symm (Q.symm (e x)) with hψdef
  set N0 := (e.source ∩ e ⁻¹' (W ∩ T1 ∩ Q.source)) ∩ U with hN0def
  have hN0 : IsOpen N0 := by
    have h := isOpen_extChartAt_preimage (I := T.I) x0 ((hW.inter hT1).inter Q.open_source)
    rw [← extChartAt_source T.I] at h
    exact h.inter hU
  have hx0N0 : x0 ∈ N0 := ⟨⟨hx0s, ⟨hy0W, hy0T1⟩, hy0Q⟩, hγU⟩
  have hN0x0 : N0 ∈ 𝓝 x0 := hN0.mem_nhds hx0N0
  have hφψ : ∀ x ∈ N0, φ 1 (ψ x) = x := by
    intro x hx
    have h := hinv (e x) hx.1.2.1.2
    have h1 : φ 1 (ψ x) ∈ e.source := (hWP _ h.2.1).2.2.1
    refine e.injOn h1 hx.1.1 ?_
    exact h.1
  have hψx0 : ψ x0 = x0 := by
    change e.symm (Q.symm y0) = x0
    rw [hQs, hl0]
  have hψat : ∀ x ∈ N0, ContMDiffAt T.I T.I ∞ ψ x := by
    intro x hx
    have h := hinv (e x) hx.1.2.1.2
    have h1 : ContMDiffAt 𝓘(ℝ, T.E) 𝓘(ℝ, T.E) ∞ Q.symm (e x) := h.2.2.contMDiffAt
    have h2 := ContMDiffAt.comp (f := e) x h1 (heat x hx.1.1)
    exact ContMDiffAt.comp (f := fun x => Q.symm (e x)) x
      (contMDiffAt_chart_symm x0 (hyW _ h.2.1)) h2
  have hψφ : ∀ᶠ x in 𝓝 x0, ψ (φ 1 x) = x := by
    filter_upwards [hN0x0] with x hx
    have h1 : k (e x) = e (φ 1 x) := by
      change e (φ 1 (e.symm (e x))) = e (φ 1 x)
      rw [e.left_inv hx.1.1]
    have h2 : Q.symm (e (φ 1 x)) = e x := by
      have h := Q.left_inv hx.1.2.2
      rwa [hQk, h1] at h
    change e.symm (Q.symm (e (φ 1 x))) = x
    rw [h2, e.left_inv hx.1.1]
  -- iterates of the return map
  set Ψ : ℤ → T.M → T.M := fun j => match j with
    | Int.ofNat n => (φ 1)^[n]
    | Int.negSucc n => ψ^[n + 1] with hΨdef
  have hΨ0 : ∀ x, Ψ 0 x = x := fun x => rfl
  have hΨnat : ∀ n : ℕ, Ψ n = (φ 1)^[n] := fun n => rfl
  have hΨneg : ∀ n : ℕ, Ψ (-(n : ℤ)) = ψ^[n] := by
    intro n
    cases n with
    | zero => rfl
    | succ n => rfl
  have hcases : ∀ j : ℤ, (∃ n : ℕ, j = n) ∨ ∃ n : ℕ, j = -(n : ℤ) := by
    intro j
    rcases le_or_lt 0 j with h | h
    · exact Or.inl ⟨j.toNat, (Int.toNat_of_nonneg h).symm⟩
    · exact Or.inr ⟨(-j).toNat, by rw [Int.toNat_of_nonneg (by omega)]; ring⟩
  have hΨx0 : ∀ j, Ψ j x0 = x0 := by
    intro j
    rcases hcases j with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · rw [hΨnat]; exact Function.iterate_fixed hφ1x0 n
    · rw [hΨneg]; exact Function.iterate_fixed hψx0 n
  have hiter : ∀ h : T.M → T.M, h x0 = x0 → (∀ᶠ x in 𝓝 x0, ContMDiffAt T.I T.I ∞ h x) →
      ∀ n : ℕ, ∀ᶠ x in 𝓝 x0, ContMDiffAt T.I T.I ∞ (h^[n]) x := by
    intro h hfix hsmh n
    refine eventually_iterate (P := fun g x => ContMDiffAt T.I T.I ∞ g x) hfix
      (hsmh.mono fun x hx => hx.continuousAt) (Eventually.of_forall fun x => contMDiffAt_id)
      (fun g => ?_) n
    filter_upwards [hsmh] with x hx hg
    exact ContMDiffAt.comp (f := h) x hg hx
  have hφ1ev : ∀ᶠ x in 𝓝 x0, ContMDiffAt T.I T.I ∞ (φ 1) x := by
    filter_upwards [hU.mem_nhds hγU] with x hx using hφ1at x hx
  have hψev : ∀ᶠ x in 𝓝 x0, ContMDiffAt T.I T.I ∞ ψ x := by
    filter_upwards [hN0x0] with x hx using hψat x hx
  have hΨsm : ∀ j : ℤ, ∀ᶠ x in 𝓝 x0, ContMDiffAt T.I T.I ∞ (Ψ j) x := by
    intro j
    rcases hcases j with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · rw [hΨnat]; exact hiter _ hφ1x0 hφ1ev n
    · rw [hΨneg]; exact hiter _ hψx0 hψev n
  have hΨt : ∀ j : ℤ, Tendsto (Ψ j) (𝓝 x0) (𝓝 x0) := by
    intro j
    have h := (hΨsm j).self_of_nhds.continuousAt.tendsto
    rwa [hΨx0] at h
  have hΨrec : ∀ j : ℤ, ∀ᶠ x in 𝓝 x0, φ 1 (Ψ (j - 1) x) = Ψ j x := by
    intro j
    rcases hcases (j - 1) with ⟨n, hn⟩ | ⟨n, hn⟩
    · have hj : j = ((n + 1 : ℕ) : ℤ) := by push_cast; omega
      refine Eventually.of_forall fun x => ?_
      rw [hn, hj, hΨnat, hΨnat, Function.iterate_succ_apply']
    · cases n with
      | zero =>
        have hj : j = ((1 : ℕ) : ℤ) := by push_cast; omega
        have hj1 : j - 1 = ((0 : ℕ) : ℤ) := by omega
        refine Eventually.of_forall fun x => ?_
        rw [hj1, hj, hΨnat, hΨnat]
        rfl
      | succ n =>
        have hj : j = -(n : ℤ) := by push_cast at hn ⊢; omega
        have h := (hΨt (-(n : ℤ))).eventually hN0x0
        filter_upwards [h] with x hx
        rw [hn, hj, hΨneg, hΨneg, Function.iterate_succ_apply']
        rw [hΨneg] at hx
        exact hφψ _ hx
  have hΨshift : ∀ j : ℤ, ∀ᶠ x in 𝓝 x0, Ψ (j + 1) x = Ψ j (φ 1 x) := by
    intro j
    rcases hcases j with ⟨n, rfl⟩ | ⟨n, hn⟩
    · refine Eventually.of_forall fun x => ?_
      have h : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
      rw [h, hΨnat, hΨnat, Function.iterate_succ_apply]
    · cases n with
      | zero =>
        have hj : j = ((0 : ℕ) : ℤ) := by simpa using hn
        have hj1 : j + 1 = ((1 : ℕ) : ℤ) := by rw [hj]; rfl
        refine Eventually.of_forall fun x => ?_
        rw [hj1, hj, hΨnat, hΨnat]
        rfl
      | succ n =>
        have hj1 : j + 1 = -(n : ℤ) := by rw [hn]; push_cast; ring
        filter_upwards [hψφ] with x hx
        rw [hj1, hn, hΨneg, hΨneg, Function.iterate_succ_apply, hx]
  set SN : ℕ → Set T.M := fun N => {x | ∀ j ∈ Finset.Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1),
    Ψ j x ∈ N0 ∧ ContMDiffAt T.I T.I ∞ (Ψ j) x ∧ φ 1 (Ψ (j - 1) x) = Ψ j x} with hSNdef
  set WN : ℕ → Set T.M := fun N => interior (SN N) with hWNdef
  have hx0WN : ∀ N, x0 ∈ WN N := by
    intro N
    refine mem_interior_iff_mem_nhds.2 ?_
    refine (Finset.eventually_all _).2 fun j _ => ?_
    exact ((hΨt j).eventually hN0x0).and ((hΨsm j).and (hΨrec j))
  have hWNo : ∀ N, IsOpen (WN N) := fun N => isOpen_interior
  have hWNj : ∀ N x, x ∈ WN N → ∀ j : ℤ, -((N : ℤ) + 1) ≤ j → j ≤ (N : ℤ) + 1 →
      Ψ j x ∈ N0 ∧ ContMDiffAt T.I T.I ∞ (Ψ j) x ∧ φ 1 (Ψ (j - 1) x) = Ψ j x :=
    fun N x hx j h1 h2 => interior_subset hx j (Finset.mem_Icc.2 ⟨h1, h2⟩)
  set region : Set (ℝ × T.M) := {z | ∃ N : ℕ, |z.1| < N ∧ z.2 ∈ WN N} with hregion
  set flow : ℝ → T.M → T.M := fun t x => φ (Int.fract t) (Ψ ⌊t⌋ x) with hflow
  have hopen : IsOpen region := by
    have h : region = ⋃ N : ℕ, {t : ℝ | |t| < N} ×ˢ WN N := by
      ext z
      simp only [hregion, mem_setOf_eq, mem_iUnion, mem_prod]
    rw [h]
    exact isOpen_iUnion fun N => (isOpen_lt continuous_abs continuous_const).prod (hWNo N)
  have hfloor : ∀ (N : ℕ) (t : ℝ), |t| < N → -(N : ℤ) ≤ ⌊t⌋ ∧ ⌊t⌋ < (N : ℤ) := by
    intro N t ht
    rw [abs_lt] at ht
    refine ⟨Int.le_floor.2 ?_, Int.floor_lt.2 ?_⟩
    · push_cast; linarith [ht.1]
    · push_cast; exact ht.2
  -- the representation through the glued solution near integer times
  have hrep : ∀ (N : ℕ) (x : T.M) (j : ℤ), x ∈ WN N → -(N : ℤ) ≤ j → j ≤ (N : ℤ) →
      ∀ t ∈ Ioo ((j : ℝ) - δ) ((j : ℝ) + δ),
        flow t x = G2 (t - j + 1) (Ψ (j - 1) x) := by
    intro N x j hx hj1 hj2 t ht
    have hprev := hWNj N x hx (j - 1) (by omega) (by omega)
    have hcur := hWNj N x hx j (by omega) (by omega)
    set z := Ψ (j - 1) x with hz
    have hzs : z ∈ e.source := hprev.1.1.1
    have hzW : e z ∈ W := hprev.1.1.2.1.1
    have hzl : e.symm (e z) = z := e.left_inv hzs
    set s := t - j + 1 with hs
    change φ (Int.fract t) (Ψ ⌊t⌋ x) = e.symm (Fc (s, e z))
    rcases lt_or_le t j with h | h
    · have hsI : s ∈ Icc a 1 :=
        ⟨by rw [hs, hadef]; linarith [ht.1], by rw [hs]; linarith⟩
      have hfl : ⌊t⌋ = j - 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        exact ⟨by linarith [ht.1], by linarith⟩
      have hfr : Int.fract t = s := by
        rw [Int.fract, hfl, hs]; push_cast; ring
      rw [hfr, hfl, hFf s hsI.2]
      have hsrc := (hleft s hsI (e z) hzW).2
      have h1 : φ s (e.symm (e z)) ∈ e.source := hsrc
      rw [hzl] at h1
      change φ s z = e.symm (e (φ s (e.symm (e z))))
      rw [hzl, e.left_inv h1]
    · have hsI : s ∈ Icc 1 b :=
        ⟨by rw [hs]; linarith, by rw [hs, hbdef]; linarith [ht.2]⟩
      have hfl : ⌊t⌋ = j := by
        rw [Int.floor_eq_iff]
        exact ⟨h, by linarith [ht.2]⟩
      have hfr : Int.fract t = s - 1 := by
        rw [Int.fract, hfl, hs]; ring
      rw [hfr, hfl, hFg s hsI.1 (e z) hzW]
      have hsrc := (hright s hsI (e z) hzW).2
      have h1 : φ (s - 1) (e.symm (k (e z))) ∈ e.source := hsrc
      have h2 : e.symm (k (e z)) = φ 1 z := by rw [hsymmk _ hzW, hzl]
      rw [h2] at h1
      change φ (s - 1) (Ψ j x) = e.symm (e (φ (s - 1) (e.symm (k (e z)))))
      rw [h2, e.left_inv h1, ← hcur.2.2]
  have hsmooth_at : ∀ (N : ℕ) (t : ℝ) (x : T.M), |t| < N → x ∈ WN N →
      ContMDiffAt (𝓘(ℝ, ℝ).prod T.I) T.I ∞ (Function.uncurry flow) (t, x) := by
    intro N t x ht hx
    have hj := hfloor N t ht
    by_cases hint : (⌊t⌋ : ℝ) = t
    · set j := ⌊t⌋ with hjdef
      have hprev := hWNj N x hx (j - 1) (by omega) (by omega)
      have hxW : e (Ψ (j - 1) x) ∈ W := hprev.1.1.2.1.1
      have h1 : (1 : ℝ) ∈ Ioo a b := ⟨ha1, h1b⟩
      have hG := hG2sm.contMDiffAt (hR2.mem_nhds (show (t - j + 1, Ψ (j - 1) x) ∈ R2 from
        ⟨by rw [hint]; simpa using h1, hprev.1.1.1, hxW⟩))
      have hinner : ContMDiffAt (𝓘(ℝ, ℝ).prod T.I) (𝓘(ℝ, ℝ).prod T.I) ∞
          (fun z : ℝ × T.M => (z.1 - j + 1, Ψ (j - 1) z.2)) (t, x) := by
        refine ContMDiffAt.prod_mk ?_ (ContMDiffAt.comp (f := Prod.snd) (t, x) hprev.2.1
          contMDiffAt_snd)
        have h2 : ContDiff ℝ ∞ (fun r : ℝ => r - j + 1) :=
          (contDiff_id.sub contDiff_const).add contDiff_const
        exact ContMDiffAt.comp (f := Prod.fst) (t, x) h2.contMDiff.contMDiffAt contMDiffAt_fst
      have h3 := ContMDiffAt.comp
        (f := fun z : ℝ × T.M => (z.1 - j + 1, Ψ (j - 1) z.2)) (t, x) hG hinner
      refine h3.congr_of_eventuallyEq ?_
      have hn : Ioo ((j : ℝ) - δ) ((j : ℝ) + δ) ×ˢ WN N ∈ 𝓝 (t, x) :=
        prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) ((hWNo N).mem_nhds hx)
      filter_upwards [hn] with z hz
      exact hrep N z.2 j hz.2 (by omega) (by omega) z.1 hz.1
    · set j := ⌊t⌋ with hjdef
      have hjt : (j : ℝ) < t := lt_of_le_of_ne (Int.floor_le t) hint
      have htj : t < (j : ℝ) + 1 := Int.lt_floor_add_one t
      have hcur := hWNj N x hx j (by omega) (by omega)
      have hφat : ContMDiffAt (𝓘(ℝ, ℝ).prod T.I) T.I ∞ (Function.uncurry φ)
          (t - j, Ψ j x) :=
        hsm.contMDiffAt (prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
          (hU.mem_nhds hcur.1.2))
      have hinner : ContMDiffAt (𝓘(ℝ, ℝ).prod T.I) (𝓘(ℝ, ℝ).prod T.I) ∞
          (fun z : ℝ × T.M => (z.1 - j, Ψ j z.2)) (t, x) := by
        refine ContMDiffAt.prod_mk ?_ (ContMDiffAt.comp (f := Prod.snd) (t, x) hcur.2.1
          contMDiffAt_snd)
        have h2 : ContDiff ℝ ∞ (fun r : ℝ => r - j) := contDiff_id.sub contDiff_const
        exact ContMDiffAt.comp (f := Prod.fst) (t, x) h2.contMDiff.contMDiffAt contMDiffAt_fst
      have h3 := ContMDiffAt.comp (f := fun z : ℝ × T.M => (z.1 - j, Ψ j z.2)) (t, x)
        hφat hinner
      refine h3.congr_of_eventuallyEq ?_
      have hn : Ioo (j : ℝ) ((j : ℝ) + 1) ×ˢ (univ : Set T.M) ∈ 𝓝 (t, x) :=
        prod_mem_nhds (Ioo_mem_nhds hjt htj) univ_mem
      filter_upwards [hn] with z hz
      have hfl : ⌊z.1⌋ = j := by
        rw [Int.floor_eq_iff]
        exact ⟨le_of_lt hz.1.1, hz.1.2⟩
      change φ (Int.fract z.1) (Ψ ⌊z.1⌋ z.2) = φ (z.1 - j) (Ψ j z.2)
      rw [Int.fract, hfl]
  have hsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod T.I) T.I ∞ (Function.uncurry flow) region := by
    rintro ⟨t, x⟩ ⟨N, ht, hx⟩
    exact (hsmooth_at N t x ht hx).contMDiffWithinAt
  have hode : ∀ t x, (t, x) ∈ region →
      MDifferentiableAt 𝓘(ℝ, ℝ) T.I (fun r => flow r x) t ∧
      mfderiv 𝓘(ℝ, ℝ) T.I (fun r => flow r x) t (1 : ℝ) =
        hamiltonianField T.σ (ham p t) (flow t x) := by
    rintro t x ⟨N, ht, hx⟩
    have hj := hfloor N t ht
    have hc : ContinuousAt (fun r => flow r x) t :=
      ContinuousAt.comp (f := fun r : ℝ => (r, x)) (hsmooth_at N t x ht hx).continuousAt
        (continuous_id.prod_mk continuous_const).continuousAt
    by_cases hint : (⌊t⌋ : ℝ) = t
    · set j := ⌊t⌋ with hjdef
      have hprev := hWNj N x hx (j - 1) (by omega) (by omega)
      set z := Ψ (j - 1) x with hz
      have hzs : z ∈ e.source := hprev.1.1.1
      have hzW : e z ∈ W := hprev.1.1.2.1.1
      have h1 : (1 : ℝ) ∈ Ioo a b := ⟨ha1, h1b⟩
      have hFd := hFo 1 h1 (e z) hzW
      have hev : (fun r => flow r x) =ᶠ[𝓝 t] fun r => G2 (r - j + 1) z := by
        have hn : Ioo ((j : ℝ) - δ) ((j : ℝ) + δ) ∈ 𝓝 t :=
          Ioo_mem_nhds (by linarith) (by linarith)
        filter_upwards [hn] with r hr
        exact hrep N x j hx (by omega) (by omega) r hr
      have hval : flow t x = e.symm (Fc (1, e z)) := by
        have h : flow t x = G2 (t - j + 1) z := hev.self_of_nhds
        have h2 : t - j + 1 = 1 := by rw [hint]; ring
        rw [h2] at h
        exact h
      have hsrc : flow t x ∈ e.source := by rw [hval]; exact e.map_target hFd.1
      refine mfderiv_of_chart T.σ (ham p) hHs x0 (c := fun r => flow r x) hc hsrc ?_
      change HasDerivAt (extChartAt T.I x0 ∘ fun r => flow r x)
        (fieldCoord T.σ (ham p) x0 t (extChartAt T.I x0 (flow t x))) t
      have h2 : extChartAt T.I x0 (flow t x) = Fc (1, e z) := by
        rw [hval]; exact e.right_inv hFd.1
      rw [h2]
      have h3 : fieldCoord T.σ (ham p) x0 t (Fc (1, e z)) = V (1, Fc (1, e z)) :=
        hfield x0 1 t _ (hHint 1 t (j - 1) (by push_cast; linarith))
      rw [h3]
      have h4 : HasDerivAt (fun r => Fc (r - j + 1, e z)) (V (1, Fc (1, e z))) t := by
        have h5 : HasDerivAt (fun r : ℝ => r - j + 1) 1 t :=
          ((hasDerivAt_id t).sub_const (j : ℝ)).add_const 1
        have h6 : t - j + 1 = 1 := by rw [hint]; ring
        have h7 := hFd.2
        rw [← h6] at h7
        have h8 := h7.scomp t h5
        rw [one_smul, h6] at h8
        exact h8
      refine h4.congr_of_eventuallyEq ?_
      have hn : Ioo ((j : ℝ) - δ) ((j : ℝ) + δ) ∈ 𝓝 t :=
        Ioo_mem_nhds (by linarith) (by linarith)
      filter_upwards [hev, hn] with r hr hr'
      have hrI : r - j + 1 ∈ Ioo a b :=
        ⟨by rw [hadef]; linarith [hr'.1], by rw [hbdef]; linarith [hr'.2]⟩
      change e (flow r x) = Fc (r - j + 1, e z)
      rw [hr]
      exact e.right_inv (hFo _ hrI (e z) hzW).1
    · set j := ⌊t⌋ with hjdef
      have hjt : (j : ℝ) < t := lt_of_le_of_ne (Int.floor_le t) hint
      have htj : t < (j : ℝ) + 1 := Int.lt_floor_add_one t
      have hcur := hWNj N x hx j (by omega) (by omega)
      set z := Ψ j x with hz
      have hsI : t - j ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hev : (fun r => flow r x) =ᶠ[𝓝 t] fun r => φ (r - j) z := by
        filter_upwards [Ioo_mem_nhds hjt htj] with r hr
        have hfl : ⌊r⌋ = j := by
          rw [Int.floor_eq_iff]
          exact ⟨le_of_lt hr.1, hr.2⟩
        change φ (Int.fract r) (Ψ ⌊r⌋ x) = φ (r - j) z
        rw [Int.fract, hfl]
      have hval : flow t x = φ (t - j) z := hev.self_of_nhds
      set q := φ (t - j) z with hq
      have hsrc : flow t x ∈ (extChartAt T.I q).source := by
        rw [hval]; exact mem_extChartAt_source q
      refine mfderiv_of_chart T.σ (ham p) hHs q (c := fun r => flow r x) hc hsrc ?_
      change HasDerivAt (extChartAt T.I q ∘ fun r => flow r x)
        (fieldCoord T.σ (ham p) q t (extChartAt T.I q (flow t x))) t
      rw [hval]
      have h1 := (hsolc z hcur.1.2 (t - j) hsI q (mem_extChartAt_source q)).comp_sub_const t j
      have h2 : fieldCoord T.σ (ham p) q (t - j) (extChartAt T.I q q) =
          fieldCoord T.σ (ham p) q t (extChartAt T.I q q) :=
        hfield q t (t - j) _ (hHint t (t - j) (-j) (by push_cast; ring))
      rw [← h2]
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hev] with r hr
      change extChartAt T.I q (flow r x) = extChartAt T.I q (φ (r - j) z)
      rw [hr]
  have hstart : ∀ x ∈ U, flow 0 x = x := by
    intro x hx
    change φ (Int.fract 0) (Ψ ⌊(0 : ℝ)⌋ x) = x
    rw [Int.fract_zero, Int.floor_zero, hΨ0, hφ0 x hx]
  have htrajectory : ∀ t : ℝ, flow t x0 = p.loop (t : FloerTime) := by
    intro t
    change φ (Int.fract t) (Ψ ⌊t⌋ x0) = p.loop (t : FloerTime)
    rw [hΨx0, htraj (Int.fract t) ⟨Int.fract_nonneg t, le_of_lt (Int.fract_lt_one t)⟩]
    congr 1
    have h : (((⌊t⌋ : ℤ) : ℝ) : FloerTime) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨⌊t⌋, by simp⟩
    rw [Int.fract, AddCircle.coe_sub, h, sub_zero]
  have hone : ∀ᶠ x in 𝓝 x0, flow 1 x = φ 1 x := by
    have h : ∀ᶠ x in 𝓝 x0, φ 1 x ∈ U :=
      (hφ1at x0 hγU).continuousAt.preimage_mem_nhds (by rw [hφ1x0]; exact hU.mem_nhds hγU)
    filter_upwards [h] with x hx
    change φ (Int.fract 1) (Ψ ⌊(1 : ℝ)⌋ x) = φ 1 x
    rw [Int.fract_one, Int.floor_one]
    exact hφ0 _ hx
  have halong : ∀ t : ℝ, (t, x0) ∈ region := by
    intro t
    obtain ⟨N, hN⟩ := exists_nat_gt |t|
    exact ⟨N, hN, hx0WN N⟩
  refine ⟨⟨flow, region, hopen, halong, hsmooth, ?_, htrajectory, hode, ?_, ?_, ?_, ?_⟩⟩
  · rintro x ⟨N, _, hx⟩
    have h := hWNj N x hx 0 (by omega) (by omega)
    exact hstart x h.1.2
  · rintro t x ⟨N, ht, hx⟩ r hr
    refine ⟨N, lt_of_le_of_lt ?_ ht, hx⟩
    have h := Set.abs_sub_left_of_mem_uIcc hr
    simpa only [sub_zero] using h
  · intro t
    filter_upwards [hΨshift ⌊t⌋, hone] with x h1 h2
    change φ (Int.fract (t + 1)) (Ψ ⌊t + 1⌋ x) = φ (Int.fract t) (Ψ ⌊t⌋ (flow 1 x))
    rw [Int.fract_add_one, Int.floor_add_one, h1, h2]
  · intro v hv
    have h : mfderiv T.I T.I (flow 1) x0 = mfderiv T.I T.I (φ 1) x0 :=
      Filter.EventuallyEq.mfderiv_eq hone
    rw [h] at hv
    obtain hnd' := hnd v
    refine hnd' ?_
    have key : ∀ (z : T.M) (h' : z = x0) (w : T.E),
        (h' ▸ (w : TangentSpace T.I z) : TangentSpace T.I x0) = w := by
      intro z h' w
      subst h'
      rfl
    exact (key _ hper _).trans hv
  · intro t v hv
    obtain ⟨N, hN⟩ := exists_nat_gt |t|
    have hNt := abs_lt.1 hN
    have hN0' : (0 : ℝ) < N := lt_of_le_of_lt (abs_nonneg t) hN
    have hmd : MDifferentiableAt T.I T.I (flow t) x0 := by
      have h := hsmooth_at N t x0 hN (hx0WN N)
      have h2 := ContMDiffAt.comp (f := fun x : T.M => (t, x)) x0 h
        (contMDiffAt_const.prod_mk contMDiffAt_id)
      exact h2.mdifferentiableAt (by exact_mod_cast le_top)
    rw [hmd.mfderiv, T.boundaryless, fderivWithin_univ] at hv
    have hv' : fderiv ℝ (fun y => extChartAt T.I (flow t x0) (flow t (e.symm y))) y0 v = 0 := hv
    have h1 := variation T.σ (ham p) hH flow region hopen hsmooth x0 (-(N : ℝ)) N
      (fun s _ => halong s) hode v t hNt hv' 0 ⟨by linarith, hN0'⟩ x0 (by
        rw [hstart x0 hγU]; exact hx0s)
    have h2 : (fun y => extChartAt T.I x0 (flow 0 (e.symm y))) =ᶠ[𝓝 y0] id := by
      filter_upwards [hW1.mem_nhds hy0W1] with y hy
      rw [hstart _ hy.2]
      exact e.right_inv hy.1
    have h3 : fderiv ℝ (fun y => extChartAt T.I x0 (flow 0 (e.symm y))) y0 v = 0 := h1
    rw [h2.fderiv_eq, fderiv_id] at h3
    exact h3

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
