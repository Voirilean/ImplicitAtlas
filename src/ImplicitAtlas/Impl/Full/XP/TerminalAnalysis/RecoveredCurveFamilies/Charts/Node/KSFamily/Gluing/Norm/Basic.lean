import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Glue.Basic

/-!
# The normalized fibre of a plumbing family

For a compact Riemann surface `X` with pairwise disjoint coordinate discs `u (e, ±)` and small
parameters `s e ≠ 0`, remove the closed discs of radius `ρ/2` and glue the annuli
`‖s e‖/ρ < ‖x‖ < ρ` along `x = u (e, +)` and `s e / x = u (e, -)`.  The result is a compact
Riemann surface (Deligne–Mumford 1969 §1; plumbing `x y = t` as in Gupta, arXiv:1311.4933 §2;
Arbarello–Cornalba–Griffiths, Ch. XI).
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily

/-- A map into an open submanifold is analytic when its composite with the inclusion is. -/
theorem plumbNorm_contMDiffAt_codomain {M N : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    [TopologicalSpace N] [ChartedSpace ℂ N] (V : Opens N) (f : M → V) (x : M)
    (hf : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => (f x : N)) x) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f x := by
  rw [contMDiffAt_iff] at hf ⊢
  exact ⟨tendsto_subtype_rng.2 hf.1, hf.2⟩

/-- The inclusion of a nonempty open set as a partial homeomorphism, with its analyticity. -/
theorem plumbNorm_incl {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) ω N] (V : Opens N) [Nonempty V] :
    ∃ i : PartialHomeomorph V N, i.source = univ ∧ i.target = (V : Set N) ∧
      (∀ v : V, i v = (v : N)) ∧ (∀ v : V, i.symm (v : N) = v) ∧
      ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω i i.source ∧
      ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω i.symm i.target := by
  let i : PartialHomeomorph V N := plumbGlueEmb (Subtype.val : V → N) continuous_subtype_val
    Subtype.val_injective V.2.isOpenMap_subtype_val
  have ht : i.target = (V : Set N) := Subtype.range_coe
  have hl : ∀ v : V, i.symm (v : N) = v := fun v => i.left_inv (mem_univ v)
  refine ⟨i, rfl, ht, fun _ => rfl, hl, contMDiff_subtype_val.contMDiffOn, fun x hx => ?_⟩
  refine (plumbNorm_contMDiffAt_codomain V _ x ?_).contMDiffWithinAt
  refine (contMDiffAt_id (I := 𝓘(ℂ, ℂ))).congr_of_eventuallyEq ?_
  filter_upwards [i.open_target.mem_nhds hx] with y hy
  exact i.right_inv hy

set_option maxHeartbeats 1600000 in
/-- The plumbed surface of a compact Riemann surface with disjoint coordinate discs. -/
theorem plumbingNormalization :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace ℂ X]
      [IsManifold 𝓘(ℂ, ℂ) ω X] (E : Type) [Finite E] (u : E × Bool → PartialHomeomorph X ℂ)
      (ρ : ℝ) (s : E → ℂ),
      0 < ρ →
      (∀ k, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (u k) (u k).source) →
      (∀ k, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (u k).symm (u k).target) →
      (∀ k, Metric.closedBall 0 ρ ⊆ (u k).target) →
      Pairwise (fun k k' => Disjoint ((u k).symm '' Metric.closedBall 0 ρ)
        ((u k').symm '' Metric.closedBall 0 ρ)) →
      (∀ e, s e ≠ 0) → (∀ e, ‖s e‖ < ρ ^ 2 / 4) →
      ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
        (_ : ChartedSpace ℂ Y) (_ : IsManifold 𝓘(ℂ, ℂ) ω Y)
        (f : PartialHomeomorph X Y) (h : E → PartialHomeomorph ℂ Y),
        f.source = (⋃ k, (u k).symm '' Metric.closedBall 0 (ρ / 2))ᶜ ∧
        (∀ e, (h e).source = {x : ℂ | ‖s e‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ}) ∧
        ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f f.source ∧
        ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f.symm f.target ∧
        (∀ e, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (h e) (h e).source ∧
          ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (h e).symm (h e).target) ∧
        (∀ e x, ρ / 2 < ‖x‖ → ‖x‖ < ρ → h e x = f ((u (e, true)).symm x)) ∧
        (∀ e x, ρ / 2 < ‖x‖ → ‖x‖ < ρ → h e (s e / x) = f ((u (e, false)).symm x)) ∧
        f.target ∪ (⋃ e, (h e).target) = univ ∧
        (∀ e x, ‖s e‖ / ρ < ‖x‖ → ‖x‖ ≤ ρ / 2 → ‖s e / x‖ ≤ ρ / 2 → h e x ∉ f.target) ∧
        Pairwise (fun e e' => Disjoint (h e).target (h e').target) := by
  intro X _ _ _ _ _ E _ u ρ s hρ hu hu' hball hdisj hs hsm
  classical
  by_cases hX : Nonempty X
  swap
  · have : IsEmpty E := ⟨fun e => hX ⟨(u (e, true)).symm 0⟩⟩
    refine ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      PartialHomeomorph.refl X, fun e => isEmptyElim e, ?_, fun e => isEmptyElim e,
      contMDiffOn_id, contMDiffOn_id, fun e => isEmptyElim e, fun e => isEmptyElim e,
      fun e => isEmptyElim e, ?_, fun e => isEmptyElim e, fun e => isEmptyElim e⟩
    · rw [iUnion_of_empty, compl_empty]
      rfl
    · exact eq_univ_of_forall fun x => Or.inl (mem_univ x)
  -- elementary facts on the radii
  have hsdiv : ∀ e, ‖s e‖ / ρ < ρ / 4 := fun e => by
    rw [div_lt_iff₀ hρ]
    have := hsm e
    nlinarith
  have hs0 : ∀ e, 0 < ‖s e‖ := fun e => norm_pos_iff.2 (hs e)
  have hinv : ∀ (e : E) (y : ℂ), s e / (s e / y) = y := fun e y => by
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (hs e)]
  -- a point of norm above `‖s‖/ρ` is inverted into the disc of radius `ρ`, and conversely
  have hflip : ∀ (e : E) (x : ℂ), ‖s e‖ / ρ < ‖x‖ → x ≠ 0 ∧ ‖s e / x‖ < ρ := by
    intro e x hx
    have h0 : 0 < ‖x‖ := lt_trans (div_pos (hs0 e) hρ) hx
    refine ⟨norm_pos_iff.1 h0, ?_⟩
    rw [norm_div, div_lt_iff₀ h0]
    rw [div_lt_iff₀ hρ] at hx
    linarith [mul_comm ‖x‖ ρ]
  have hsmall : ∀ (e : E) (x : ℂ), x ≠ 0 → ρ / 2 < ‖s e / x‖ → ‖x‖ < ρ / 2 := by
    intro e x hx h
    have h0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [norm_div, lt_div_iff₀ h0] at h
    have h1 := hsm e
    by_contra hc
    have h2 := mul_le_mul_of_nonneg_left (not_lt.1 hc) (half_pos hρ).le
    nlinarith
  have hbig : ∀ (e : E) (x : ℂ), x ∈ {x : ℂ | ‖s e‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ} →
      ρ / 2 < ‖x‖ → ¬ ρ / 2 < ‖s e / x‖ := fun e x hx h1 h2 =>
    absurd (hsmall e x (hflip e x hx.1).1 h2) (not_lt.2 h1.le)
  -- the discs
  have htar : ∀ (k) (x : ℂ), ‖x‖ ≤ ρ → x ∈ (u k).target := fun k x hx =>
    hball k (mem_closedBall_zero_iff.2 hx)
  obtain ⟨C, hC⟩ : ∃ C : Set X, C = ⋃ k, (u k).symm '' Metric.closedBall 0 (ρ / 2) := ⟨_, rfl⟩
  have hCc : IsClosed C := by
    rw [hC]
    refine isClosed_iUnion_of_finite fun k => ?_
    refine ((isCompact_closedBall _ _).image_of_continuousOn
      ((u k).continuousOn_symm.mono fun x hx => ?_)).isClosed
    exact htar k x ((mem_closedBall_zero_iff.1 hx).trans (by linarith))
  let W : Opens X := ⟨Cᶜ, hCc.isOpen_compl⟩
  have hmemW : ∀ (k) (x : ℂ), ρ / 2 < ‖x‖ → ‖x‖ < ρ → (u k).symm x ∈ W := by
    intro k x h1 h2 hmem
    rw [hC] at hmem
    obtain ⟨k', y, hy, hyx⟩ := mem_iUnion.1 hmem
    have hy' : ‖y‖ ≤ ρ / 2 := mem_closedBall_zero_iff.1 hy
    by_cases hk : k' = k
    · subst hk
      have := (u k').symm.injOn (htar k' y (by linarith)) (htar k' x h2.le) hyx
      rw [this] at hy'
      linarith
    · exact Set.disjoint_left.1 (hdisj hk)
        ⟨y, mem_closedBall_zero_iff.2 (by linarith), hyx⟩
        ⟨x, mem_closedBall_zero_iff.2 h2.le, rfl⟩
  have hnotW : ∀ (k) (x : ℂ), ‖x‖ ≤ ρ / 2 → (u k).symm x ∉ W := by
    intro k x hx h
    apply h
    rw [hC]
    exact mem_iUnion.2 ⟨k, x, mem_closedBall_zero_iff.2 hx, rfl⟩
  have hWne : Nonempty W := by
    by_cases hE : Nonempty E
    · obtain ⟨e⟩ := hE
      have hn : ‖((3 * ρ / 4 : ℝ) : ℂ)‖ = 3 * ρ / 4 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact ⟨⟨_, hmemW (e, true) ((3 * ρ / 4 : ℝ) : ℂ) (by rw [hn]; linarith)
        (by rw [hn]; linarith)⟩⟩
    · obtain ⟨x⟩ := hX
      refine ⟨⟨x, fun h => ?_⟩⟩
      rw [hC] at h
      obtain ⟨k, _⟩ := mem_iUnion.1 h
      exact hE ⟨k.1⟩
  -- the annuli
  let V : E → Opens ℂ := fun e => ⟨{x : ℂ | ‖s e‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ},
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)⟩
  have hVne : ∀ e, Nonempty (V e) := by
    intro e
    have hn : ‖((ρ / 2 : ℝ) : ℂ)‖ = ρ / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have h := hsdiv e
    refine ⟨⟨((ρ / 2 : ℝ) : ℂ), ?_, ?_⟩⟩ <;> rw [hn] <;> linarith
  -- the collars in `X`
  let A : E × Bool → Set X := fun k => (u k).source ∩ (u k) ⁻¹' {x | ρ / 2 < ‖x‖ ∧ ‖x‖ < ρ}
  have hAo : ∀ k, IsOpen (A k) := fun k =>
    (u k).isOpen_inter_preimage ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
  have hAsub : ∀ k, A k ⊆ (u k).symm '' Metric.closedBall 0 ρ := fun k w hw =>
    ⟨u k w, mem_closedBall_zero_iff.2 hw.2.2.le, (u k).left_inv hw.1⟩
  have hAdisj : ∀ k k', k ≠ k' → ∀ w, w ∈ A k → w ∉ A k' := fun k k' h w h1 h2 =>
    Set.disjoint_left.1 (hdisj h) (hAsub k h1) (hAsub k' h2)
  have hAsymm : ∀ (k) (x : ℂ), ρ / 2 < ‖x‖ → ‖x‖ < ρ → (u k).symm x ∈ A k := by
    intro k x h1 h2
    have hx := htar k x h2.le
    refine ⟨(u k).map_target hx, ?_⟩
    rw [mem_preimage, (u k).right_inv hx]
    exact ⟨h1, h2⟩
  have hus : ∀ (k) (w : X), w ∈ A k → ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (u k) w := fun k w hw =>
    (hu k).contMDiffAt ((u k).open_source.mem_nhds hw.1)
  have hus' : ∀ (k) (x : ℂ), ‖x‖ < ρ → ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (u k).symm x :=
    fun k x hx => (hu' k).contMDiffAt ((u k).open_target.mem_nhds (htar k x hx.le))
  have hdivs : ∀ (e : E) (x : ℂ), x ≠ 0 →
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y : ℂ => s e / y) x := fun e x hx =>
    ((contDiffAt_const (c := s e)).div contDiffAt_id hx).contMDiffAt
  -- the gluing maps
  have hgl : ∀ e, ∃ φ : PartialHomeomorph W (V e),
      (∀ w : W, w ∈ φ.source ↔ (w : X) ∈ A (e, true) ∨ (w : X) ∈ A (e, false)) ∧
      (∀ w : W, (w : X) ∈ A (e, true) → (φ w : ℂ) = u (e, true) w) ∧
      (∀ w : W, (w : X) ∈ A (e, false) → (φ w : ℂ) = s e / u (e, false) w) ∧
      ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω φ φ.source ∧
      ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω φ.symm φ.target ∧
      IsClosed {q : W × V e | q.1 ∈ φ.source ∧ φ q.1 = q.2} := by
    intro e
    obtain ⟨w0⟩ := hWne
    obtain ⟨v0⟩ := hVne e
    have hne : (e, true) ≠ (e, false) := by simp
    have hplus : ∀ w : X, w ∈ A (e, true) → u (e, true) w ∈ V e := fun w hw =>
      ⟨by linarith [hw.2.1, hsdiv e], hw.2.2⟩
    have hminus0 : ∀ w : X, w ∈ A (e, false) → u (e, false) w ≠ 0 := fun w hw h => by
      have h1 := hw.2.1
      rw [h, norm_zero] at h1
      linarith
    have hminus : ∀ w : X, w ∈ A (e, false) → s e / u (e, false) w ∈ V e := by
      intro w hw
      have hy0 : 0 < ‖u (e, false) w‖ := norm_pos_iff.2 (hminus0 w hw)
      have hsx : s e / u (e, false) w ≠ 0 := div_ne_zero (hs e) (hminus0 w hw)
      refine ⟨?_, ?_⟩
      · rw [norm_div]
        exact div_lt_div_of_pos_left (hs0 e) hy0 hw.2.2
      · have h := hsmall e _ hsx (by rw [hinv]; exact hw.2.1)
        linarith
    let toV : W → V e := fun w =>
      if h : (w : X) ∈ A (e, true) then ⟨u (e, true) w, hplus _ h⟩
      else if h' : (w : X) ∈ A (e, false) then ⟨s e / u (e, false) w, hminus _ h'⟩ else v0
    let inv : V e → W := fun v =>
      if h : ρ / 2 < ‖(v : ℂ)‖ then ⟨(u (e, true)).symm v, hmemW _ _ h v.2.2⟩
      else if h' : ρ / 2 < ‖s e / (v : ℂ)‖ then
        ⟨(u (e, false)).symm (s e / v), hmemW _ _ h' (hflip e v v.2.1).2⟩ else w0
    have toV1 : ∀ w : W, (w : X) ∈ A (e, true) → (toV w : ℂ) = u (e, true) w := fun w h => by
      simp only [toV, dif_pos h]
    have toV2 : ∀ w : W, (w : X) ∈ A (e, false) → (toV w : ℂ) = s e / u (e, false) w := by
      intro w h
      have h1 : (w : X) ∉ A (e, true) := hAdisj _ _ hne.symm _ h
      simp only [toV, dif_neg h1, dif_pos h]
    have inv1 : ∀ v : V e, ρ / 2 < ‖(v : ℂ)‖ → (inv v : X) = (u (e, true)).symm v := by
      intro v h
      simp only [inv, dif_pos h]
    have inv2 : ∀ v : V e, ρ / 2 < ‖s e / (v : ℂ)‖ →
        (inv v : X) = (u (e, false)).symm (s e / v) := by
      intro v h
      have h1 : ¬ ρ / 2 < ‖(v : ℂ)‖ := fun h1 => hbig e v v.2 h1 h
      simp only [inv, dif_neg h1, dif_pos h]
    let S : Set W := {w | (w : X) ∈ A (e, true) ∨ (w : X) ∈ A (e, false)}
    let T : Set (V e) := {v | ρ / 2 < ‖(v : ℂ)‖ ∨ ρ / 2 < ‖s e / (v : ℂ)‖}
    have hSo : IsOpen S :=
      ((hAo (e, true)).preimage continuous_subtype_val).union
        ((hAo (e, false)).preimage continuous_subtype_val)
    have hdivc : Continuous fun v : V e => s e / (v : ℂ) :=
      continuous_const.div continuous_subtype_val fun v => (hflip e v v.2.1).1
    have hTo : IsOpen T :=
      (isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)).union
        (isOpen_lt continuous_const (continuous_norm.comp hdivc))
    have hap : ∀ w : W, (w : X) ∈ A (e, true) → (fun w : W => (toV w : ℂ)) =ᶠ[𝓝 w]
        fun w => u (e, true) (w : X) := fun w h => by
      filter_upwards [((hAo (e, true)).preimage continuous_subtype_val).mem_nhds h] with z hz
      exact toV1 z hz
    have ham : ∀ w : W, (w : X) ∈ A (e, false) → (fun w : W => (toV w : ℂ)) =ᶠ[𝓝 w]
        fun w => s e / u (e, false) (w : X) := fun w h => by
      filter_upwards [((hAo (e, false)).preimage continuous_subtype_val).mem_nhds h] with z hz
      exact toV2 z hz
    have hbp : ∀ v : V e, ρ / 2 < ‖(v : ℂ)‖ → (fun v : V e => (inv v : X)) =ᶠ[𝓝 v]
        fun v => (u (e, true)).symm (v : ℂ) := fun v h => by
      filter_upwards [(isOpen_lt continuous_const
        (continuous_norm.comp continuous_subtype_val)).mem_nhds h] with z hz
      exact inv1 z hz
    have hbm : ∀ v : V e, ρ / 2 < ‖s e / (v : ℂ)‖ → (fun v : V e => (inv v : X)) =ᶠ[𝓝 v]
        fun v => (u (e, false)).symm (s e / (v : ℂ)) := fun v h => by
      filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp hdivc)).mem_nhds h]
        with z hz
      exact inv2 z hz
    have smto : ∀ w ∈ S, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω toV w := by
      intro w hw
      refine plumbNorm_contMDiffAt_codomain (V e) toV w ?_
      rcases hw with h | h
      · exact (contMDiffAt_subtype_iff.2 (hus _ _ h)).congr_of_eventuallyEq (hap w h)
      · refine (contMDiffAt_subtype_iff (f := fun x => s e / u (e, false) x).2
          ?_).congr_of_eventuallyEq (ham w h)
        exact (hdivs e _ (hminus0 _ h)).comp (w : X) (hus _ _ h)
    have sminv : ∀ v ∈ T, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω inv v := by
      intro v hv
      refine plumbNorm_contMDiffAt_codomain W inv v ?_
      rcases hv with h | h
      · exact (contMDiffAt_subtype_iff.2 (hus' (e, true) (v : ℂ) v.2.2)).congr_of_eventuallyEq
          (hbp v h)
      · refine (contMDiffAt_subtype_iff (f := fun x => (u (e, false)).symm (s e / x)).2
          ?_).congr_of_eventuallyEq (hbm v h)
        exact (hus' (e, false) _ (hflip e v v.2.1).2).comp (v : ℂ)
          (hdivs e _ (hflip e v v.2.1).1)
    let φ : PartialHomeomorph W (V e) :=
      { toFun := toV
        invFun := inv
        source := S
        target := T
        map_source' := by
          rintro w (h | h)
          · exact Or.inl (by rw [toV1 w h]; exact h.2.1)
          · exact Or.inr (by rw [toV2 w h, hinv]; exact h.2.1)
        map_target' := by
          rintro v (h | h)
          · left
            rw [inv1 v h]
            exact hAsymm _ _ h v.2.2
          · right
            rw [inv2 v h]
            exact hAsymm _ _ h (hflip e v v.2.1).2
        left_inv' := by
          rintro w (h | h)
          · have h1 : ρ / 2 < ‖(toV w : ℂ)‖ := by rw [toV1 w h]; exact h.2.1
            refine Subtype.ext ?_
            rw [inv1 _ h1, toV1 w h]
            exact (u (e, true)).left_inv h.1
          · have h1 : ρ / 2 < ‖s e / (toV w : ℂ)‖ := by rw [toV2 w h, hinv]; exact h.2.1
            refine Subtype.ext ?_
            rw [inv2 _ h1, toV2 w h, hinv]
            exact (u (e, false)).left_inv h.1
        right_inv' := by
          rintro v (h | h)
          · have h1 : (inv v : X) ∈ A (e, true) := by
              rw [inv1 v h]
              exact hAsymm _ _ h v.2.2
            refine Subtype.ext ?_
            rw [toV1 _ h1, inv1 v h]
            exact (u (e, true)).right_inv (htar _ _ v.2.2.le)
          · have h1 : (inv v : X) ∈ A (e, false) := by
              rw [inv2 v h]
              exact hAsymm _ _ h (hflip e v v.2.1).2
            refine Subtype.ext ?_
            rw [toV2 _ h1, inv2 v h,
              (u (e, false)).right_inv (htar _ _ (hflip e v v.2.1).2.le), hinv]
        open_source := hSo
        open_target := hTo
        continuousOn_toFun := fun w hw => (smto w hw).continuousAt.continuousWithinAt
        continuousOn_invFun := fun v hv => (sminv v hv).continuousAt.continuousWithinAt }
    refine ⟨φ, fun w => Iff.rfl, toV1, toV2, fun w hw => (smto w hw).contMDiffWithinAt,
      fun v hv => (sminv v hv).contMDiffWithinAt, ?_⟩
    have hgraph : {q : W × V e | q.1 ∈ φ.source ∧ φ q.1 = q.2} =
        {q : W × V e | (q.1 : X) = (u (e, true)).symm (q.2 : ℂ)} ∪
          {q : W × V e | (q.1 : X) = (u (e, false)).symm (s e / (q.2 : ℂ))} := by
      ext ⟨w, v⟩
      constructor
      · rintro ⟨h | h, hv⟩
        · left
          have hv' : (v : ℂ) = u (e, true) w := by
            rw [← toV1 w h]
            exact congrArg Subtype.val hv.symm
          change (w : X) = (u (e, true)).symm (v : ℂ)
          rw [hv', (u (e, true)).left_inv h.1]
        · right
          have hv' : (v : ℂ) = s e / u (e, false) w := by
            rw [← toV2 w h]
            exact congrArg Subtype.val hv.symm
          change (w : X) = (u (e, false)).symm (s e / (v : ℂ))
          rw [hv', hinv, (u (e, false)).left_inv h.1]
      · rintro (h | h)
        · change (w : X) = (u (e, true)).symm (v : ℂ) at h
          have h1 : ρ / 2 < ‖(v : ℂ)‖ := by
            by_contra hc
            exact hnotW (e, true) v (not_lt.1 hc) (h ▸ w.2)
          have hw : (w : X) ∈ A (e, true) := h ▸ hAsymm _ _ h1 v.2.2
          refine ⟨Or.inl hw, Subtype.ext ?_⟩
          change (toV w : ℂ) = v
          rw [toV1 w hw, h]
          exact (u (e, true)).right_inv (htar _ _ v.2.2.le)
        · change (w : X) = (u (e, false)).symm (s e / (v : ℂ)) at h
          have h1 : ρ / 2 < ‖s e / (v : ℂ)‖ := by
            by_contra hc
            exact hnotW (e, false) _ (not_lt.1 hc) (h ▸ w.2)
          have hw : (w : X) ∈ A (e, false) := h ▸ hAsymm _ _ h1 (hflip e v v.2.1).2
          refine ⟨Or.inr hw, Subtype.ext ?_⟩
          change (toV w : ℂ) = v
          rw [toV2 w hw, h, (u (e, false)).right_inv (htar _ _ (hflip e v v.2.1).2.le), hinv]
    have hc1 : ∀ (k) (g : V e → ℂ), Continuous g → (∀ v, ‖g v‖ < ρ) →
        IsClosed {q : W × V e | (q.1 : X) = (u k).symm (g q.2)} := by
      intro k g hg hgb
      refine isClosed_eq (continuous_subtype_val.comp continuous_fst) ?_
      exact ((u k).continuousOn_symm.comp_continuous hg
        fun v => htar k _ (hgb v).le).comp continuous_snd
    rw [hgraph]
    exact (hc1 (e, true) _ continuous_subtype_val fun v => v.2.2).union
      (hc1 (e, false) _ hdivc fun v => (hflip e v v.2.1).2)
  choose φ hφS hφ1 hφ2 hφs hφs' hφcl using hgl
  have hdφ : Pairwise (fun e e' => Disjoint (φ e).source (φ e').source) := by
    intro e e' h
    refine Set.disjoint_left.2 fun w hw hw' => ?_
    rcases (hφS e w).1 hw with h1 | h1 <;> rcases (hφS e' w).1 hw' with h2 | h2 <;>
      exact hAdisj _ _ (fun he => h (Prod.ext_iff.1 he).1) _ h1 h2
  haveI := hWne
  haveI := hVne
  obtain ⟨Y, i1, i2, i3, i4, a, b, hasrc, hbsrc, ha, ha', hb, hab, hbdisj, hcover⟩ :=
    plumbingGlue ℂ W E (fun e => V e) φ hφs hφs' hdφ hφcl
  -- compactness
  have hac : Continuous a := by
    rw [continuous_iff_continuousOn_univ, ← hasrc]
    exact a.continuousOn
  have hbc : ∀ e, Continuous (b e) := fun e => by
    rw [continuous_iff_continuousOn_univ, ← hbsrc e]
    exact (b e).continuousOn
  have hcomp : CompactSpace Y := by
    obtain ⟨K, hK⟩ : ∃ K : Set X,
        K = (⋃ k, (u k).symm '' Metric.ball 0 (3 * ρ / 4))ᶜ := ⟨_, rfl⟩
    have hKc : IsCompact K := by
      rw [hK]
      refine (isOpen_iUnion fun k => ?_).isClosed_compl.isCompact
      exact (u k).symm.isOpen_image_of_subset_source isOpen_ball fun x hx =>
        htar k x (by linarith [mem_ball_zero_iff.1 hx])
    have hKW : K ⊆ (W : Set X) := by
      intro x hx hxC
      rw [hC] at hxC
      obtain ⟨k, y, hy, rfl⟩ := mem_iUnion.1 hxC
      rw [hK] at hx
      exact hx (mem_iUnion.2 ⟨k, y, mem_ball_zero_iff.2
        (by linarith [mem_closedBall_zero_iff.1 hy]), rfl⟩)
    have hK' : IsCompact (Subtype.val ⁻¹' K : Set W) := by
      rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
      · exact hKc
      · rwa [Subtype.range_coe]
    let L : E → Set ℂ := fun e => {x | ‖s e‖ * 4 / (3 * ρ) ≤ ‖x‖ ∧ ‖x‖ ≤ 3 * ρ / 4}
    have hlow : ∀ e, ‖s e‖ / ρ < ‖s e‖ * 4 / (3 * ρ) := fun e => by
      have h : ‖s e‖ * 4 / (3 * ρ) = ‖s e‖ / ρ * (4 / 3) := by
        ring
      rw [h]
      linarith [div_pos (hs0 e) hρ]
    have hLV : ∀ e, L e ⊆ (V e : Set ℂ) := fun e x hx =>
      ⟨lt_of_lt_of_le (hlow e) hx.1, lt_of_le_of_lt hx.2 (by linarith)⟩
    have hLc : ∀ e, IsCompact (Subtype.val ⁻¹' L e : Set (V e)) := by
      intro e
      rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
      · refine (isCompact_closedBall (0 : ℂ) (3 * ρ / 4)).of_isClosed_subset ?_ fun x hx => ?_
        · exact (isClosed_le continuous_const continuous_norm).inter
            (isClosed_le continuous_norm continuous_const)
        · exact mem_closedBall_zero_iff.2 hx.2
      · rw [Subtype.range_coe]
        exact hLV e
    have huniv : (univ : Set Y) = a '' (Subtype.val ⁻¹' K) ∪ ⋃ e, b e '' (Subtype.val ⁻¹' L e) := by
      symm
      refine eq_univ_of_forall fun t => ?_
      have ht : t ∈ a.target ∪ ⋃ e, (b e).target := by rw [hcover]; trivial
      have hsmallL : ∀ e, ‖s e‖ * 4 / (3 * ρ) < ρ / 2 := fun e => by
        rw [div_lt_iff₀ (by linarith)]
        have := hsm e
        nlinarith
      have hA34 : ∀ (k) (w : W), (w : X) ∈ (u k).symm '' Metric.ball 0 (3 * ρ / 4) →
          (w : X) ∈ A k ∧ ‖u k w‖ < 3 * ρ / 4 := by
        rintro k w ⟨y, hy, hyw⟩
        have hy' : ‖y‖ < 3 * ρ / 4 := mem_ball_zero_iff.1 hy
        have h1 : ρ / 2 < ‖y‖ := by
          by_contra hc
          exact hnotW k y (not_lt.1 hc) (hyw ▸ w.2)
        have huw : u k w = y := by
          rw [← hyw, (u k).right_inv (htar k y (by linarith))]
        refine ⟨?_, huw ▸ hy'⟩
        rw [← hyw]
        exact hAsymm k y h1 (by linarith)
      have hKmem : ∀ (k) (x : ℂ), 3 * ρ / 4 ≤ ‖x‖ → ‖x‖ < ρ → (u k).symm x ∈ K := by
        intro k x h1 h2
        rw [hK]
        intro hmem
        obtain ⟨k', y, hy, hyx⟩ := mem_iUnion.1 hmem
        have hy' : ‖y‖ < 3 * ρ / 4 := mem_ball_zero_iff.1 hy
        by_cases hk : k' = k
        · subst hk
          have := (u k').symm.injOn (htar k' y (by linarith)) (htar k' x h2.le) hyx
          rw [this] at hy'
          linarith
        · exact Set.disjoint_left.1 (hdisj hk)
            ⟨y, mem_closedBall_zero_iff.2 (by linarith), hyx⟩
            ⟨x, mem_closedBall_zero_iff.2 h2.le, rfl⟩
      rcases ht with ht | ht
      · obtain ⟨w, rfl⟩ : ∃ w, a w = t := ⟨a.symm t, a.right_inv ht⟩
        by_cases hwK : (w : X) ∈ K
        · exact Or.inl ⟨w, hwK, rfl⟩
        right
        rw [hK, not_mem_compl_iff] at hwK
        obtain ⟨⟨e, c⟩, hw⟩ := mem_iUnion.1 hwK
        obtain ⟨hwA, hw34⟩ := hA34 _ w hw
        have hwS : w ∈ (φ e).source := by
          cases c
          · exact (hφS e w).2 (Or.inr hwA)
          · exact (hφS e w).2 (Or.inl hwA)
        refine mem_iUnion.2 ⟨e, (φ e) w, ?_, ((hab w e _).2 ⟨hwS, rfl⟩).symm⟩
        change ‖s e‖ * 4 / (3 * ρ) ≤ ‖((φ e) w : ℂ)‖ ∧ ‖((φ e) w : ℂ)‖ ≤ 3 * ρ / 4
        cases c
        · have hy0 : 0 < ‖u (e, false) w‖ := by linarith [hwA.2.1]
          have h2 : ρ / 2 < ‖u (e, false) w‖ := hwA.2.1
          rw [hφ2 e w hwA]
          constructor
          · rw [norm_div]
            have h : ‖s e‖ * 4 / (3 * ρ) = ‖s e‖ / (3 * ρ / 4) := by
              field_simp
            rw [h]
            exact (div_lt_div_of_pos_left (hs0 e) hy0 hw34).le
          · have hsx : s e / u (e, false) w ≠ 0 :=
              div_ne_zero (hs e) (norm_pos_iff.1 hy0)
            have h := hsmall e _ hsx (by rw [hinv]; exact h2)
            linarith
        · have h2 : ρ / 2 < ‖u (e, true) w‖ := hwA.2.1
          rw [hφ1 e w hwA]
          exact ⟨le_of_lt (lt_trans (hsmallL e) h2), hw34.le⟩
      · obtain ⟨e, ht⟩ := mem_iUnion.1 ht
        obtain ⟨v, rfl⟩ : ∃ v, b e v = t := ⟨(b e).symm t, (b e).right_inv ht⟩
        by_cases hvL : (v : ℂ) ∈ L e
        · exact Or.inr (mem_iUnion.2 ⟨e, v, hvL, rfl⟩)
        left
        have hvL' : ‖s e‖ * 4 / (3 * ρ) ≤ ‖(v : ℂ)‖ → ¬ ‖(v : ℂ)‖ ≤ 3 * ρ / 4 :=
          fun h1 h2 => hvL ⟨h1, h2⟩
        by_cases h1 : ‖s e‖ * 4 / (3 * ρ) ≤ ‖(v : ℂ)‖
        · have h2 : 3 * ρ / 4 < ‖(v : ℂ)‖ := not_le.1 (hvL' h1)
          have h3 : ρ / 2 < ‖(v : ℂ)‖ := by linarith
          have hw : (u (e, true)).symm (v : ℂ) ∈ W := hmemW _ _ h3 v.2.2
          have hwA : (u (e, true)).symm (v : ℂ) ∈ A (e, true) := hAsymm _ _ h3 v.2.2
          refine ⟨⟨_, hw⟩, hKmem _ _ h2.le v.2.2, (hab _ e v).2
            ⟨(hφS e _).2 (Or.inl hwA), Subtype.ext ?_⟩⟩
          rw [hφ1 e _ hwA]
          exact (u (e, true)).right_inv (htar _ _ v.2.2.le)
        · have h2 : ‖(v : ℂ)‖ < ‖s e‖ * 4 / (3 * ρ) := not_le.1 h1
          have hv0 := hflip e v v.2.1
          have h3 : 3 * ρ / 4 < ‖s e / (v : ℂ)‖ := by
            rw [norm_div, lt_div_iff₀ (norm_pos_iff.2 hv0.1)]
            rw [lt_div_iff₀ (by linarith)] at h2
            nlinarith
          have h4 : ρ / 2 < ‖s e / (v : ℂ)‖ := by linarith
          have hw : (u (e, false)).symm (s e / (v : ℂ)) ∈ W := hmemW _ _ h4 hv0.2
          have hwA : (u (e, false)).symm (s e / (v : ℂ)) ∈ A (e, false) := hAsymm _ _ h4 hv0.2
          refine ⟨⟨_, hw⟩, hKmem _ _ h3.le hv0.2, (hab _ e v).2
            ⟨(hφS e _).2 (Or.inr hwA), Subtype.ext ?_⟩⟩
          rw [hφ2 e _ hwA]
          change s e / u (e, false) ((u (e, false)).symm (s e / (v : ℂ))) = v
          rw [(u (e, false)).right_inv (htar _ _ hv0.2.le), hinv]
    refine ⟨?_⟩
    rw [huniv]
    exact (hK'.image hac).union (isCompact_iUnion fun e => (hLc e).image (hbc e))
  -- the two families of maps into the glued surface
  obtain ⟨iW, hiWs, hiWt, hiW, hiWl, hiWm, hiWm'⟩ := plumbNorm_incl W
  choose iV hiVs hiVt hiV hiVl hiVm hiVm' using fun e => plumbNorm_incl (V e)
  let f : PartialHomeomorph X Y := iW.symm.trans a
  let h : E → PartialHomeomorph ℂ Y := fun e => (iV e).symm.trans (b e)
  have hfs : f.source = (W : Set X) := by
    simp only [f, PartialHomeomorph.trans_source, PartialHomeomorph.symm_source, hiWt, hasrc,
      preimage_univ, inter_univ]
  have hft : f.target = a.target := by
    simp only [f, PartialHomeomorph.trans_target, PartialHomeomorph.symm_target, hiWs,
      preimage_univ, inter_univ]
  have hhs : ∀ e, (h e).source = (V e : Set ℂ) := fun e => by
    simp only [h, PartialHomeomorph.trans_source, PartialHomeomorph.symm_source, hiVt, hbsrc,
      preimage_univ, inter_univ]
  have hht : ∀ e, (h e).target = (b e).target := fun e => by
    simp only [h, PartialHomeomorph.trans_target, PartialHomeomorph.symm_target, hiVs,
      preimage_univ, inter_univ]
  have hfapp : ∀ w : W, f (w : X) = a w := fun w => by
    change a (iW.symm (w : X)) = a w
    rw [hiWl]
  have hhapp : ∀ e (v : V e), h e (v : ℂ) = b e v := fun e v => by
    change b e ((iV e).symm (v : ℂ)) = b e v
    rw [hiVl]
  refine ⟨Y, i1, i2, hcomp, i3, i4, f, h, ?_, hhs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfs, ← hC]
    rfl
  · refine ha.comp (hiWm'.mono ?_) ?_
    · rw [hfs, hiWt]
    · intro x _
      simp [hasrc]
  · refine hiWm.comp (ha'.mono ?_) ?_
    · rw [hft]
    · intro x _
      simp [hiWs]
  · intro e
    constructor
    · refine (hb e).1.comp ((hiVm' e).mono ?_) ?_
      · rw [hhs, hiVt]
      · intro x _
        simp [hbsrc]
    · refine (hiVm e).comp ((hb e).2.mono ?_) ?_
      · rw [hht]
      · intro x _
        simp [hiVs]
  · intro e x h1 h2
    have hxV : x ∈ V e := ⟨by linarith [hsdiv e], h2⟩
    have hwA := hAsymm (e, true) x h1 h2
    have hw : (u (e, true)).symm x ∈ W := hmemW _ _ h1 h2
    refine (hhapp e ⟨x, hxV⟩).trans (Eq.trans ?_ (hfapp ⟨_, hw⟩).symm)
    refine ((hab _ e _).2 ⟨(hφS e _).2 (Or.inl hwA), Subtype.ext ?_⟩).symm
    rw [hφ1 e _ hwA]
    exact (u (e, true)).right_inv (htar _ _ h2.le)
  · intro e x h1 h2
    have hwA := hAsymm (e, false) x h1 h2
    have hw : (u (e, false)).symm x ∈ W := hmemW _ _ h1 h2
    have hx0 : x ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at h1
      linarith
    have hxV : s e / x ∈ V e := by
      refine ⟨?_, ?_⟩
      · rw [norm_div]
        exact div_lt_div_of_pos_left (hs0 e) (norm_pos_iff.2 hx0) h2
      · have h3 := hsmall e _ (div_ne_zero (hs e) hx0) (by rw [hinv]; exact h1)
        linarith
    refine (hhapp e ⟨_, hxV⟩).trans (Eq.trans ?_ (hfapp ⟨_, hw⟩).symm)
    refine ((hab _ e _).2 ⟨(hφS e _).2 (Or.inr hwA), Subtype.ext ?_⟩).symm
    rw [hφ2 e _ hwA]
    change s e / u (e, false) ((u (e, false)).symm x) = s e / x
    rw [(u (e, false)).right_inv (htar _ _ h2.le)]
  · rw [hft, ← hcover]
    congr 1
    exact iUnion_congr hht
  · intro e x h1 h2 h3 hmem
    have hxV : x ∈ V e := ⟨h1, lt_of_le_of_lt h2 (by linarith)⟩
    rw [hhapp e ⟨x, hxV⟩, hft] at hmem
    obtain ⟨w, hw⟩ : ∃ w, a w = b e ⟨x, hxV⟩ := ⟨a.symm _, a.right_inv hmem⟩
    obtain ⟨hwS, hwv⟩ := (hab w e _).1 hw
    have hx : ((φ e) w : ℂ) = x := congrArg Subtype.val hwv
    rcases (hφS e w).1 hwS with hwA | hwA
    · have h4 : ρ / 2 < ‖u (e, true) w‖ := hwA.2.1
      rw [← hφ1 e w hwA, hx] at h4
      exact absurd h4 (not_lt.2 h2)
    · have h4 : ρ / 2 < ‖u (e, false) w‖ := hwA.2.1
      have h5 : s e / x = u (e, false) w := by
        rw [← hx, hφ2 e w hwA, hinv]
      rw [← h5] at h4
      exact absurd h4 (not_lt.2 h3)
  · intro e e' hee
    change Disjoint (h e).target (h e').target
    rw [hht, hht]
    exact hbdisj hee

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily

end
