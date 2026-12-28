import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.BubbleCore
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck.Coordinates
import Batteries.Tactic.OpenPrivate

open private stableRange_of_isStable from
  ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Rigid.Basic

/-!
# Single-Chart Bubbling Step (Smooth Points and Smoothing Nodes)

Proves the bubbling concentration-drop theorem in the two single-chart regimes:
1. `exists_bubble_single_chart`: abstract single-chart bubbling theorem (handling both a smooth
   disc `c_hole = 0` and a smoothing-node annulus `c_hole k = ‖t_k‖ > 0`).
2. `exists_bubble_smooth`: instantiation when `y0 ∈ NodalSmooth P`.
3. `exists_bubble_smoothing_node`: instantiation when `y0 ∉ NodalSmooth P` and `∃ᶠ k, t_k ≠ 0`.
-/

noncomputable section
open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Filter Metric MeasureTheory

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.BubbleSingle

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck.Basic
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Quantum.Basic
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.Maximizer
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.Forget
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.PatchLoc
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.CourantLebesgue
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.AddMarks
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.MinRadius
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.ChartHelpers
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.BubbleCore

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} {D : GraphMetrics X} {J : TameJ M}
  {β : H₂ X} {g n : ℕ}

/-! ### Section 1: Node singularity and open-neighborhood energy helpers -/

/-- At `(0, 0, s) ∈ A.target` in a node chart, `A.symm (0, 0, s)` is a node (`∉ NodalSmooth P`). -/
theorem not_mem_smooth_of_node {m md : ℕ} {P : CurvePatch g m}
    (A : PartialHomeomorph P.T (ℂ × ℂ × (Fin md → ℂ)))
    (B : PartialHomeomorph P.B (ℂ × (Fin md → ℂ)))
    (hAB : Set.MapsTo P.F.proj A.source B.source)
    (hid : ∀ y ∈ A.source, B (P.F.proj y) = ((A y).1 * (A y).2.1, (A y).2.2))
    {s : Fin md → ℂ} (hv : ((0 : ℂ), (0 : ℂ), s) ∈ A.target) :
    A.symm (0, 0, s) ∉ NodalSmooth P := by
  intro hsm
  set c : P.T := A.symm (0, 0, s)
  have hca : c ∈ A.source := A.map_target hv
  have hAc : A c = (0, 0, s) := A.right_inv hv
  have hcb : P.F.proj c ∈ B.source := hAB hca
  obtain ⟨Φ, τ, W, B0, r, hr, hW, hcW, _, hb0B0, hτc, hτ0, hΦc, hΦ0, hΦinv, hΦprop⟩ :=
    exists_smooth_coords P c hsm
  have hWA : IsOpen (W ∩ A.source) := hW.inter A.open_source
  have hΦ_cont0 : ContinuousAt (Φ (P.F.proj c)) 0 :=
    hΦc.comp (continuousAt_const.prod continuousAt_id)
  have hΦ_pre : Φ (P.F.proj c) ⁻¹' (W ∩ A.source) ∈ 𝓝 (0 : ℂ) :=
    hΦ_cont0 (hWA.mem_nhds (by show Φ (P.F.proj c) 0 ∈ W ∩ A.source; rw [hΦ0]; exact ⟨hcW, hca⟩))
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hΦ_pre
  let δ : ℝ := min r r₁
  have hδ : 0 < δ := lt_min hr hr₁
  -- Connectedness of `annulus 0 δ` maps into `{y | (A y).1 ≠ 0} ⊔ {y | (A y).2.1 ≠ 0}`.
  let S : Set P.T := Φ (P.F.proj c) '' annulus 0 δ
  have hann_ne : (annulus 0 δ).Nonempty :=
    ⟨((δ / 2 : ℝ) : ℂ), by
      have hhalf : 0 < δ / 2 := half_pos hδ
      refine ⟨?_, ?_⟩
      · rw [zero_div, Complex.norm_real, Real.norm_of_nonneg hhalf.le]; exact hhalf
      · rw [Complex.norm_real, Real.norm_of_nonneg hhalf.le]; linarith⟩
  have hS_conn : IsPreconnected S :=
    (isConnected_annulus (le_refl 0) hδ hann_ne).isPreconnected.image (Φ (P.F.proj c))
      ((hΦprop (P.F.proj c) hb0B0).2.1.continuousOn.mono (fun z hz => by
        rw [Metric.mem_ball, dist_zero_right]; exact hz.2.trans_le (min_le_left r r₁)))
  let U₁ : Set P.T := A.source ∩ A ⁻¹' {w | w.1 ≠ 0}
  let U₂ : Set P.T := A.source ∩ A ⁻¹' {w | w.2.1 ≠ 0}
  have hU₁ : IsOpen U₁ :=
    A.continuousOn.isOpen_inter_preimage A.open_source (isOpen_ne.preimage continuous_fst)
  have hU₂ : IsOpen U₂ :=
    A.continuousOn.isOpen_inter_preimage A.open_source
      (isOpen_ne.preimage (continuous_fst.comp continuous_snd))
  have hS_sub : S ⊆ U₁ ∪ U₂ := by
    rintro _ ⟨z, hz, rfl⟩
    have hz_ball : z ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right]; exact hz.2.trans_le (min_le_left r r₁)
    have hz_r₁ : z ∈ Metric.ball (0 : ℂ) r₁ := by
      rw [Metric.mem_ball, dist_zero_right]; exact hz.2.trans_le (min_le_right r r₁)
    have hyA : Φ (P.F.proj c) z ∈ A.source := (hr₁_sub hz_r₁).2
    have hy_ne : Φ (P.F.proj c) z ≠ c := by
      intro heq
      have h0 : z = 0 := (hΦprop (P.F.proj c) hb0B0).2.2 hz_ball (Metric.mem_ball_self hr)
        (heq.trans hΦ0.symm)
      have hz_pos : 0 < ‖z‖ := by simpa [zero_div] using hz.1
      rw [h0, norm_zero] at hz_pos
      exact lt_irrefl 0 hz_pos
    by_cases h1 : (A (Φ (P.F.proj c) z)).1 ≠ 0
    · exact Or.inl ⟨hyA, h1⟩
    · push_neg at h1
      refine Or.inr ⟨hyA, fun h2 => hy_ne ?_⟩
      apply A.injOn hyA hca
      have hproj : P.F.proj (Φ (P.F.proj c) z) = P.F.proj c :=
        ((hΦprop (P.F.proj c) hb0B0).1 z hz_ball).1
      have hB_eq : B (P.F.proj (Φ (P.F.proj c) z)) = B (P.F.proj c) := congrArg B hproj
      rw [hid _ hyA, hid _ hca, hAc] at hB_eq
      have hs_eq : (A (Φ (P.F.proj c) z)).2.2 = s := congrArg Prod.snd hB_eq
      rw [hAc]
      exact Prod.ext h1 (Prod.ext h2 hs_eq)
  have hS_disj : S ∩ (U₁ ∩ U₂) = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨z, hz, rfl⟩ ⟨hyA, h1⟩ ⟨_, h2⟩
    have hz_ball : z ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right]; exact hz.2.trans_le (min_le_left r r₁)
    have hproj : P.F.proj (Φ (P.F.proj c) z) = P.F.proj c :=
      ((hΦprop (P.F.proj c) hb0B0).1 z hz_ball).1
    have hB_eq : B (P.F.proj (Φ (P.F.proj c) z)) = B (P.F.proj c) := congrArg B hproj
    rw [hid _ hyA, hid _ hca, hAc] at hB_eq
    have hmul : (A (Φ (P.F.proj c) z)).1 * (A (Φ (P.F.proj c) z)).2.1 = 0 := by
      simpa using congrArg Prod.fst hB_eq
    exact mul_ne_zero h1 h2 hmul
  -- Construct points `y₁ ∈ S ∩ U₁` and `y₂ ∈ S ∩ U₂` from `(ε, 0, s)` and `(0, ε, s)`.
  have hτ_pre : τ ⁻¹' Metric.ball (0 : ℂ) δ ∈ 𝓝 c :=
    hτc (Metric.isOpen_ball.mem_nhds (by rw [hτ0]; exact Metric.mem_ball_self hδ))
  have hnhds_v : A.target ∩ A.symm ⁻¹' (W ∩ τ ⁻¹' Metric.ball (0 : ℂ) δ) ∈ 𝓝 ((0 : ℂ), (0 : ℂ), s) := by
    have hAs_cont : ContinuousAt A.symm (0, 0, s) :=
      A.continuousOn_symm.continuousAt (A.open_target.mem_nhds hv)
    exact Filter.inter_mem (A.open_target.mem_nhds hv)
      (hAs_cont (Filter.inter_mem (hW.mem_nhds hcW) hτ_pre))
  obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp hnhds_v
  have hmk : ∀ (a₁ a₂ : ℂ), ‖a₁‖ < ε → ‖a₂‖ < ε → a₁ * a₂ = 0 → (a₁ ≠ 0 ∨ a₂ ≠ 0) →
      A.symm (a₁, a₂, s) ∈ S ∧ A.symm (a₁, a₂, s) ∈ A.source ∧ A (A.symm (a₁, a₂, s)) = (a₁, a₂, s) := by
    intro a₁ a₂ ha₁ ha₂ hmul hne
    have hdist : dist (a₁, a₂, s) ((0 : ℂ), (0 : ℂ), s) < ε := by
      show max (dist a₁ 0) (max (dist a₂ 0) (dist s s)) < ε
      simp only [dist_zero_right, dist_self]
      exact max_lt ha₁ (max_lt ha₂ hε)
    have hmem := hε_sub hdist
    set y : P.T := A.symm (a₁, a₂, s)
    have hyA : y ∈ A.source := A.map_target hmem.1
    have hAy : A y = (a₁, a₂, s) := A.right_inv hmem.1
    have hy_ne : y ≠ c := by
      intro heq
      have h1 := congrArg A heq
      rw [hAy, hAc] at h1
      rcases hne with h | h
      · exact h (congrArg Prod.fst h1)
      · exact h (congrArg (fun w => w.2.1) h1)
    have hproj : P.F.proj y = P.F.proj c := by
      apply B.injOn (hAB hyA) hcb
      rw [hid y hyA, hid c hca, hAy, hAc]
      exact Prod.ext (by simp [hmul]) rfl
    have hΦτ : Φ (P.F.proj c) (τ y) = y := by
      rw [← hproj]; exact hΦinv y hmem.2.1
    have hτ_ne : τ y ≠ 0 := by
      intro h0
      rw [h0, hΦ0] at hΦτ
      exact hy_ne hΦτ.symm
    have hτ_mem : τ y ∈ annulus 0 δ := by
      refine ⟨by rw [zero_div]; exact norm_pos_iff.mpr hτ_ne, ?_⟩
      have h1 : τ y ∈ Metric.ball (0 : ℂ) δ := hmem.2.2
      rwa [Metric.mem_ball, dist_zero_right] at h1
    exact ⟨⟨τ y, hτ_mem, hΦτ⟩, hyA, hAy⟩
  have hhalf_pos : (0 : ℝ) < ε / 2 := half_pos hε
  have hhalf_lt : ‖((ε / 2 : ℝ) : ℂ)‖ < ε := by
    rw [Complex.norm_real, Real.norm_of_nonneg hhalf_pos.le]; linarith
  have hhalf_ne : ((ε / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhalf_pos.ne'
  have hy₁ := hmk ((ε / 2 : ℝ) : ℂ) 0 hhalf_lt (by simpa using hε) (mul_zero _) (Or.inl hhalf_ne)
  have hy₂ := hmk 0 ((ε / 2 : ℝ) : ℂ) (by simpa using hε) hhalf_lt (zero_mul _) (Or.inr hhalf_ne)
  have hne1 : (S ∩ U₁).Nonempty := ⟨A.symm (((ε / 2 : ℝ) : ℂ), 0, s), hy₁.1, hy₁.2.1, by
    show (A (A.symm (((ε / 2 : ℝ) : ℂ), 0, s))).1 ≠ 0; rw [hy₁.2.2]; exact hhalf_ne⟩
  have hne2 : (S ∩ U₂).Nonempty := ⟨A.symm (0, ((ε / 2 : ℝ) : ℂ), s), hy₂.1, hy₂.2.1, by
    show (A (A.symm (0, ((ε / 2 : ℝ) : ℂ), s))).2.1 ≠ 0; rw [hy₂.2.2]; exact hhalf_ne⟩
  have hne12 := hS_conn U₁ U₂ hU₁ hU₂ hS_sub hne1 hne2
  rw [hS_disj] at hne12
  exact hne12.ne_empty rfl

/-- Marked points in a `CurvePatch` always lie in `NodalSmooth P`. -/
lemma mark_mem_nodalSmooth {m : ℕ} (P : CurvePatch g m) (b : P.B) (i : Fin m) :
    P.F.mark i b ∈ NodalSmooth P := by
  by_contra hnot
  have hproj : P.F.proj (P.F.mark i b) = b := P.F.mark_section i b
  obtain ⟨z₁, z₂, hne, hiff⟩ := (P.geom.norm b).two_lifts ⟨P.F.mark i b, hproj⟩ hnot
  have h1 : (P.obj b).val.curve.ν ((P.norm b).symm z₁) = (P.obj b).val.mark i := by
    apply (P.realise b).injective
    rw [P.descent, (P.norm b).apply_symm_apply, (hiff z₁).mpr (Or.inl rfl)]
    exact Subtype.ext (P.mark b i).symm
  have h2 : (P.obj b).val.curve.ν ((P.norm b).symm z₂) = (P.obj b).val.mark i := by
    apply (P.realise b).injective
    rw [P.descent, (P.norm b).apply_symm_apply, (hiff z₂).mpr (Or.inr rfl)]
    exact Subtype.ext (P.mark b i).symm
  exact (P.obj b).val.legal.2 i ⟨(P.norm b).symm z₁, (P.norm b).symm z₂,
    fun h => hne ((P.norm b).symm.injective h), h1, h2⟩

/-- Any open neighborhood `U` of `y0` (with `P.total y0 = q₀`) eventually captures at least
`ENNReal.ofReal (m₀ - ε)` energy along any concentration-stabilized subsequence `φ`. -/
lemma eventually_energy_ge_of_open_nhds
    {a : ℕ → StableMap J β g n} (S₀ : Bubbling.Marked D a)
    {q₀ : PointedClasses g (n + S₀.ℓ)}
    (hstab_q₀ : ∀ (ψ : ℕ → ℕ) (hψ : StrictMono ψ),
      (S₀.sub ψ hψ).concentration q₀ = S₀.concentration q₀)
    (hq₀_lt_top : S₀.concentration q₀ ≠ ⊤)
    {P : CurvePatch g (n + S₀.ℓ)}
    (hto : letI := D.curves.points g (n + S₀.ℓ); IsOpenMap P.total)
    {y0 : P.T} (hy0_tot : P.total y0 = q₀)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {U : Set P.T} (hU : IsOpen U) (hy0U : y0 ∈ U)
    {ε : ℝ} (hε : 0 < ε) (hm₀_pos : 0 < (S₀.concentration q₀).toReal) :
    ∀ᶠ k in atTop,
      ENNReal.ofReal ((S₀.concentration q₀).toReal - ε) ≤
        surfaceEnergy J (a (S₀.idx (φ k))).domain.curve.surface
          ((a (S₀.idx (φ k))).u ∘ (a (S₀.idx (φ k))).domain.curve.ν)
          {w | intoUniversal (S₀.L (φ k)).curve ((a (S₀.idx (φ k))).domain.curve.ν w) ∈
            P.total '' U} := by
  letI : MetricSpace (PointedClasses g (n + S₀.ℓ)) := D.curves.points g (n + S₀.ℓ)
  have hopen : IsOpen (P.total '' U) := hto U hU
  have hmem : q₀ ∈ P.total '' U := ⟨y0, hy0U, hy0_tot⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen q₀ hmem
  have hlt : ENNReal.ofReal ((S₀.concentration q₀).toReal - ε) < (S₀.sub φ hφ).concentration q₀ := by
    rw [hstab_q₀ φ hφ]
    calc ENNReal.ofReal ((S₀.concentration q₀).toReal - ε)
        < ENNReal.ofReal (S₀.concentration q₀).toReal :=
          (ENNReal.ofReal_lt_ofReal_iff hm₀_pos).mpr (by linarith)
      _ = S₀.concentration q₀ := ENNReal.ofReal_toReal hq₀_lt_top
  have hlt_li : ENNReal.ofReal ((S₀.concentration q₀).toReal - ε) <
      liminf ((S₀.sub φ hφ).ballEnergy q₀ δ) atTop :=
    lt_of_lt_of_le hlt (iInf₂_le δ hδ)
  have hev := Filter.eventually_lt_of_lt_liminf hlt_li
  filter_upwards [hev] with k hk
  exact hk.le.trans (surfaceEnergy_mono J _ _ fun w hw => hball hw)

/-- Given `S₀`, `q₀`, and `ε > 0`, there exist `δ > 0` and a subsequence `φ'` such that
`ballEnergy q₀ δ (φ' k) ≤ ENNReal.ofReal ((S₀.concentration q₀).toReal + ε)` for all `k`. -/
lemma exists_ballEnergy_upper_subseq
    {a : ℕ → StableMap J β g n} (S₀ : Bubbling.Marked D a)
    {q₀ : PointedClasses g (n + S₀.ℓ)} (hq₀_lt_top : S₀.concentration q₀ ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (φ : ℕ → ℕ), 0 < δ ∧ StrictMono φ ∧
      ∀ k, S₀.ballEnergy q₀ δ (φ k) ≤
        ENNReal.ofReal ((S₀.concentration q₀).toReal + ε) := by
  have hlt : S₀.concentration q₀ < ENNReal.ofReal ((S₀.concentration q₀).toReal + ε) := by
    calc S₀.concentration q₀
        = ENNReal.ofReal (S₀.concentration q₀).toReal := (ENNReal.ofReal_toReal hq₀_lt_top).symm
      _ < ENNReal.ofReal ((S₀.concentration q₀).toReal + ε) :=
          (ENNReal.ofReal_lt_ofReal_iff
            (by linarith [ENNReal.toReal_nonneg (a := S₀.concentration q₀)])).mpr (by linarith)
  have hex : ∃ δ : ℝ, 0 < δ ∧ liminf (S₀.ballEnergy q₀ δ) atTop <
      ENNReal.ofReal ((S₀.concentration q₀).toReal + ε) := by
    by_contra hall
    push_neg at hall
    have hge : ENNReal.ofReal ((S₀.concentration q₀).toReal + ε) ≤ S₀.concentration q₀ :=
      le_iInf fun δ => le_iInf fun hδ => hall δ hδ
    exact not_lt.mpr hge hlt
  obtain ⟨δ, hδ, hli⟩ := hex
  have hfreq : ∃ᶠ k in atTop, S₀.ballEnergy q₀ δ k <
      ENNReal.ofReal ((S₀.concentration q₀).toReal + ε) :=
    Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hli
  obtain ⟨φ, hφ, hφ_lt⟩ := Filter.extraction_of_frequently_atTop hfreq
  exact ⟨δ, φ, hδ, hφ, fun k => (hφ_lt k).le⟩

/-- At a base point `b0` with trivial stabilizer in `P.G`, there is an open neighborhood `B_disj`
of `b0` meeting each `P.G`-orbit at most once: `b₁ ∈ B_disj → b₂ ∈ B_disj → γ • b₁ = b₂ → γ = 1`. -/
lemma exists_disjoint_orbit_nhds {m : ℕ} (P : CurvePatch g m) {b0 : P.B}
    (hstab0 : ∀ γ : P.G, γ • b0 = b0 → γ = 1) :
    ∃ B_disj : Set P.B, IsOpen B_disj ∧ b0 ∈ B_disj ∧
      ∀ b₁ ∈ B_disj, ∀ b₂ ∈ B_disj, ∀ γ : P.G, γ • b₁ = b₂ → γ = 1 := by
  classical
  haveI : T2Space P.B := P.geom.base_hausdorff
  have hsep : ∀ γ : P.G, γ ≠ 1 → ∃ W : Set P.B, IsOpen W ∧ b0 ∈ W ∧
      ∀ b₁ ∈ W, γ • b₁ ∉ W := by
    intro γ hγ
    have hne : b0 ≠ γ • b0 := fun h => hγ (hstab0 γ h.symm)
    obtain ⟨U, V, hU, hV, hb0U, hγV, hUV⟩ := t2_separation hne
    refine ⟨U ∩ (fun b : P.B => γ • b) ⁻¹' V, hU.inter (hV.preimage (P.actB γ).continuous), ⟨hb0U, hγV⟩, ?_⟩
    intro b₁ hb₁ hmem
    exact Set.disjoint_left.mp hUV hmem.1 hb₁.2
  let W_fn : P.G → Set P.B := fun γ =>
    if hγ : γ ≠ 1 then (hsep γ hγ).choose else Set.univ
  have hW_open : ∀ γ, IsOpen (W_fn γ) := fun γ => by
    by_cases hγ : γ ≠ 1
    · simp only [W_fn, dif_pos hγ]; exact (hsep γ hγ).choose_spec.1
    · simp only [W_fn, dif_neg hγ]; exact isOpen_univ
  have hW_mem : ∀ γ, b0 ∈ W_fn γ := fun γ => by
    by_cases hγ : γ ≠ 1
    · simp only [W_fn, dif_pos hγ]; exact (hsep γ hγ).choose_spec.2.1
    · simp only [W_fn, dif_neg hγ]; trivial
  refine ⟨⋂ γ : P.G, W_fn γ, isOpen_iInter_of_finite hW_open, Set.mem_iInter.mpr hW_mem, ?_⟩
  intro b₁ hb₁ b₂ hb₂ γ hγb
  by_contra hne
  have h1 : b₁ ∈ W_fn γ := Set.mem_iInter.mp hb₁ γ
  have h2 : γ • b₁ ∈ W_fn γ := hγb ▸ Set.mem_iInter.mp hb₂ γ
  simp only [W_fn, dif_pos hne] at h1 h2
  exact (hsep γ hne).choose_spec.2.2 b₁ h1 h2

/-- If `y` lies over `B_disj` and `b ∈ B_disj` with `P.total y = intoUniversal L.curve x`,
then `P.F.proj y = b`. -/
lemma proj_eq_of_total_eq_intoUniversal {ℓ : ℕ} {a₀ : StableMap J β g n}
    (L : ExtraMarks a₀ ℓ) (P : CurvePatch g (n + ℓ))
    (hP_top : patchTopology D.curves P)
    {B_disj : Set P.B}
    (hdisj : ∀ b₁ ∈ B_disj, ∀ b₂ ∈ B_disj, ∀ γ : P.G, γ • b₁ = b₂ → γ = 1)
    {b : P.B} (hb : b ∈ B_disj)
    (e : MarkedCurve.Iso (P.obj b).val L.curve.val)
    {y : P.T} (hy : P.F.proj y ∈ B_disj)
    {x : a₀.domain.curve.C} (htot : P.total y = intoUniversal L.curve x) :
    P.F.proj y = b := by
  have hbase_eq : P.base (P.F.proj y) = P.base b := by
    have h1 : UniversalCurve.coarseProjQuot (markedRelation g (n + ℓ)) (P.total y) =
        P.base (P.F.proj y) := by
      rw [total_eq P y (P.F.proj y) rfl]
      rfl
    have h2 : UniversalCurve.coarseProjQuot (markedRelation g (n + ℓ)) (intoUniversal L.curve x) =
        DMcoarsePoint (markedRelation g (n + ℓ)) L.curve := rfl
    have h3 : P.base b = DMcoarsePoint (markedRelation g (n + ℓ)) L.curve :=
      Quotient.sound ⟨e.hom, iso_mem_iff.mpr ⟨e, rfl⟩, e.hom_mark⟩
    rw [← h1, htot, h2, h3]
  obtain ⟨γ, hγ⟩ := hP_top.2.2.2.2.1 (P.F.proj y) b |>.mp hbase_eq
  have hγ1 := hdisj (P.F.proj y) hy b hb γ hγ
  rwa [hγ1, one_smul] at hγ

/-! ### Section 2: Unified single-chart bubbling theorem -/

set_option maxHeartbeats 800000 in
/-- **Unified single-chart bubbling theorem**: given a rigid marked sequence `S₀` with a rigid
patch `P` around `y0` (over `q₀`) and a sequence of injective holomorphic single-chart
parametrizations `Ψ k : D_k k → W ∩ NodalSmooth P ∩ fibre (b k)` (either smooth discs with
`c_hole = 0` or smoothing-node annuli with `c_hole k = ‖t_k‖ → 0`), adding 3 well-separated marks
at the minimal energy-capturing scale and rigidifying yields `S'` whose concentration over every
`p` with `π p = q₀` is at most `ENNReal.ofReal (m₀ / 2 + h / 8)` along every subsequence. -/
theorem exists_bubble_single_chart
    (hDM : D.DMCompatible)
    (hReord : ∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n + r)
      Continuous (DM.reorderClass (g := g) (n := n) σ))
    {h : ℝ} (hh : 0 < h)
    {a : ℕ → StableMap J β g n}
    (S₀ : Bubbling.Marked D a)
    {q₀ : PointedClasses g (n + S₀.ℓ)}
    (hq₀ : ENNReal.ofReal h ≤ S₀.concentration q₀)
    (hq₀_lt_top : S₀.concentration q₀ ≠ ⊤)
    (P : CurvePatch g (n + S₀.ℓ)) (hP : CurvePatchHolomorphic P)
    (hP_top : patchTopology D.curves P)
    {b0 : P.B} {y0 : P.T} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {b : ℕ → P.B}
    (hy0_fib : P.F.proj y0 = b0) (hy0_tot : P.total y0 = q₀)
    (hstab0 : ∀ γ : P.G, γ • b0 = b0 → γ = 1)
    (hb : Tendsto b atTop (𝓝 b0))
    (hstab_b : ∀ k, ∀ γ : P.G, γ • b k = b k → γ = 1)
    (e : ∀ k, MarkedCurve.Iso (P.obj (b k)).val (S₀.L (φ k)).curve.val)
    {W : Set P.T} (hW : IsOpen W) (hy0W : y0 ∈ W)
    {τ : P.T → ℂ}
    (hτ_hol : ContMDiffOn 𝓘(ℂ, TotalModel g (n + S₀.ℓ)) 𝓘(ℂ, ℂ) ω τ W)
    {R₀ : ℝ} (hR₀_pos : 0 < R₀)
    {c_hole : ℕ → ℝ} (hc_hole_nn : ∀ k, 0 ≤ c_hole k)
    {D_k : ℕ → Set ℂ} (hD_k_open : ∀ k, IsOpen (D_k k))
    (hD_k_ann : ∀ k, annulus (c_hole k) R₀ ⊆ D_k k)
    {Ψ : ℕ → ℂ → P.T}
    (hΨ_hol : ∀ k, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g (n + S₀.ℓ)) ω (Ψ k) (D_k k))
    (hΨ_inj : ∀ k, Set.InjOn (Ψ k) (D_k k))
    (hΨ_prop : ∀ k, ∀ z ∈ D_k k,
      P.F.proj (Ψ k z) = b k ∧ Ψ k z ∈ NodalSmooth P ∧ Ψ k z ∈ W ∧ τ (Ψ k z) = z)
    (hΨ_surj : ∀ k, ∀ y ∈ W, P.F.proj y = b k → y ∈ Ψ k '' D_k k)
    {v : ℕ → ℂ → X}
    (hv : ∀ k, ∀ z ∈ D_k k, ∀ h : P.F.proj (Ψ k z) = b k,
      v k z = (a (S₀.idx (φ k))).u ((e k).hom ((P.realise (b k)).symm ⟨Ψ k z, h⟩)))
    (h_tot : ∀ᶠ k in atTop,
      localEnergyMeasure (J := J) (v k) (D_k k) Set.univ ≤
        ENNReal.ofReal ((S₀.concentration q₀).toReal + h / 8))
    (h_near0 : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ k in atTop,
      ENNReal.ofReal ((S₀.concentration q₀).toReal - h / 8) ≤
        localEnergyMeasure (J := J) (v k) (D_k k) (Metric.ball 0 ρ))
    (h_avoid_hole : ∀ᶠ k in atTop,
      localEnergyMeasure (J := J) (v k) (D_k k)
        (Metric.closedBall 0 (40 * (c_hole k / R₀))) ≤ ENNReal.ofReal (h / 4)) :
    ∃ (S' : Bubbling.Marked D a)
      (π : PointedClasses g (n + S'.ℓ) → PointedClasses g (n + S₀.ℓ))
      (φ_sub : ℕ → ℕ) (_ : StrictMono φ_sub),
      ∃ (hidx : S'.idx = S₀.idx ∘ φ_sub),
      (letI := D.curves.points g (n + S'.ℓ); letI := D.curves.points g (n + S₀.ℓ);
        Continuous π) ∧
      (∀ k (x : (a (S'.idx k)).domain.curve.C),
        π (intoUniversal (S'.L k).curve x) =
          intoUniversal (S₀.L (φ_sub k)).curve
            (congrArg (fun i => (a i).domain.curve.C) (congrFun hidx k) ▸ x)) ∧
      (∀ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (p : PointedClasses g (n + S'.ℓ)),
        π p = q₀ →
        (S'.sub ψ hψ).concentration p ≤
          ENNReal.ofReal ((S₀.concentration q₀).toReal / 2 + h / 8)) := by
  classical
  set m₀ : ℝ := (S₀.concentration q₀).toReal with hm₀_def
  have hm₀_ge : h ≤ m₀ := by
    have h1 := ENNReal.toReal_mono hq₀_lt_top hq₀
    rwa [ENNReal.toReal_ofReal hh.le] at h1
  have hm₀_pos : 0 < m₀ := lt_of_lt_of_le hh hm₀_ge
  let μ : ℕ → Measure ℂ := fun k => localEnergyMeasure (J := J) (v k) (D_k k)
  -- Step 1: Extract minimal-radius energy-capturing discs for `k ≥ N₀`.
  have hbase_ev : ∀ᶠ k in atTop,
      μ k Set.univ ≤ ENNReal.ofReal (m₀ + h / 8) ∧
      ENNReal.ofReal (m₀ / 2) ≤ μ k (Metric.ball 0 (R₀ / 4)) ∧
      μ k (Metric.closedBall 0 (40 * (c_hole k / R₀))) ≤ ENNReal.ofReal (h / 4) := by
    filter_upwards [h_tot, h_near0 (R₀ / 4) (by positivity), h_avoid_hole] with k h1 h2 h3
    refine ⟨h1, (ENNReal.ofReal_le_ofReal (by linarith)).trans h2, h3⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hbase_ev
  have hdisc_ex : ∀ k : ℕ, ∃ (c_ctr : ℂ) (r_k : ℝ),
      k ≥ N₀ →
        c_ctr ∈ Metric.closedBall (0 : ℂ) (R₀ / 4) ∧
        0 < r_k ∧ r_k < R₀ / 2 ∧
        ENNReal.ofReal (m₀ / 2) ≤ μ k (Metric.ball c_ctr r_k) ∧
        (∀ c' ∈ Metric.closedBall (0 : ℂ) (R₀ / 4),
          μ k (Metric.ball c' ((7 / 8 : ℝ) * r_k)) < ENNReal.ofReal (m₀ / 2)) ∧
        (∀ ρ : ℝ, 0 < ρ → ENNReal.ofReal (m₀ / 2) ≤ μ k (Metric.ball 0 ρ) →
          r_k < (9 / 8 : ℝ) * ρ) := by
    intro k
    by_cases hk : k ≥ N₀
    · obtain ⟨htot_k, hcap_k, _⟩ := hN₀ k hk
      have hfin_k : μ k Set.univ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top htot_k
      obtain ⟨c_ctr, r_k, hc, hr1, hr2, hcap, hmin, hsmall⟩ :=
        exists_min_radius_disc hfin_k (localEnergyMeasure_singleton (J := J) (v k) (D_k k))
          hR₀_pos (by positivity) hcap_k
      exact ⟨c_ctr, r_k, fun _ => ⟨hc, hr1, hr2, hcap, hmin, hsmall⟩⟩
    · exact ⟨0, 1, fun h => absurd h hk⟩
  choose c_ctr r_k hdisc using hdisc_ex
  -- Step 2: Show `r_k → 0` and `c_ctr → 0`, hence eventually `‖c_ctr k‖ ≤ R₀ / 8`, `r_k k ≤ R₀ / 40`,
  -- and `20 * (c_hole k / R₀) < ‖c_ctr k‖ + r_k k`.
  have hr_small_ev : ∀ᶠ k in atTop, r_k k ≤ R₀ / 40 := by
    set ρ : ℝ := R₀ / 50 with hρ_def
    have hρ : 0 < ρ := by positivity
    filter_upwards [eventually_ge_atTop N₀, h_near0 ρ hρ] with k hk hcap_ρ
    have hcap_half : ENNReal.ofReal (m₀ / 2) ≤ μ k (Metric.ball 0 ρ) :=
      (ENNReal.ofReal_le_ofReal (by linarith)).trans hcap_ρ
    have hlt := (hdisc k hk).2.2.2.2.2 ρ hρ hcap_half
    linarith [hρ_def]
  have hc_small_ev : ∀ᶠ k in atTop, ‖c_ctr k‖ ≤ R₀ / 8 := by
    set ρ : ℝ := R₀ / 16 with hρ_def
    have hρ : 0 < ρ := by positivity
    filter_upwards [eventually_ge_atTop N₀, hr_small_ev, h_near0 ρ hρ] with k hk hr_le hcap_ρ
    obtain ⟨htot_k, _, _⟩ := hN₀ k hk
    have hcap_k := (hdisc k hk).2.2.2.1
    have hne_disj : ¬ Disjoint (Metric.ball (c_ctr k) (r_k k)) (Metric.ball (0 : ℂ) ρ) := by
      intro hdisj
      have hsum : μ k (Metric.ball (c_ctr k) (r_k k)) + μ k (Metric.ball (0 : ℂ) ρ) ≤
          ENNReal.ofReal (m₀ + h / 8) := by
        rw [← measure_union hdisj Metric.isOpen_ball.measurableSet]
        exact (measure_mono (Set.subset_univ _)).trans htot_k
      have hge : ENNReal.ofReal (m₀ / 2) + ENNReal.ofReal (m₀ - h / 8) ≤
          ENNReal.ofReal (m₀ + h / 8) :=
        (add_le_add hcap_k hcap_ρ).trans hsum
      rw [← ENNReal.ofReal_add (by positivity) (by linarith)] at hge
      have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hge
      linarith
    rw [Set.not_disjoint_iff] at hne_disj
    obtain ⟨z, hz1, hz2⟩ := hne_disj
    rw [Metric.mem_ball, dist_eq_norm] at hz1 hz2
    rw [sub_zero] at hz2
    have htri : ‖c_ctr k‖ ≤ ‖z - c_ctr k‖ + ‖z‖ := by
      have h1 : c_ctr k = -(z - c_ctr k) + z := by ring
      calc ‖c_ctr k‖ = ‖-(z - c_ctr k) + z‖ := by conv_lhs => rw [h1]
        _ ≤ ‖-(z - c_ctr k)‖ + ‖z‖ := norm_add_le _ _
        _ = ‖z - c_ctr k‖ + ‖z‖ := by rw [norm_neg]
    linarith [hρ_def]
  have hgap_ev : ∀ᶠ k in atTop, 20 * (c_hole k / R₀) < ‖c_ctr k‖ + r_k k := by
    filter_upwards [eventually_ge_atTop N₀] with k hk
    obtain ⟨_, _, havoid_k⟩ := hN₀ k hk
    have hcap_k := (hdisc k hk).2.2.2.1
    have hnot_sub : ¬ (Metric.ball (c_ctr k) (r_k k) ⊆
        Metric.closedBall (0 : ℂ) (40 * (c_hole k / R₀))) := by
      intro hsub
      have hle : ENNReal.ofReal (m₀ / 2) ≤ ENNReal.ofReal (h / 4) :=
        hcap_k.trans ((measure_mono hsub).trans havoid_k)
      have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
      linarith
    rw [Set.not_subset] at hnot_sub
    obtain ⟨z, hz1, hz2⟩ := hnot_sub
    rw [Metric.mem_ball, dist_eq_norm] at hz1
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz2
    have htri : ‖z‖ ≤ ‖z - c_ctr k‖ + ‖c_ctr k‖ := by
      simpa using norm_add_le (z - c_ctr k) (c_ctr k)
    have hnn : 0 ≤ c_hole k / R₀ := div_nonneg (hc_hole_nn k) hR₀_pos.le
    linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (eventually_ge_atTop N₀ |>.and (hr_small_ev.and (hc_small_ev.and hgap_ev)))
  -- Step 3: Shift by `N₁` and select 3 well-separated marks avoiding existing marks and the hole.
  let sh : ℕ → ℕ := fun k => k + N₁
  have hsh_ge : ∀ k, N₁ ≤ sh k := fun k => Nat.le_add_left N₁ k
  let φ₁ : ℕ → ℕ := fun k => φ (sh k)
  have hφ₁ : StrictMono φ₁ := hφ.comp (strictMono_id.add_const N₁)
  have hα_ex : ∀ k, ∃ α : Fin 3 → ℂ,
      (∀ j, ‖α j‖ < 3 / 5) ∧
      (∀ j, c_hole (sh k) / R₀ < ‖c_ctr (sh k) + (r_k (sh k) : ℂ) * α j‖) ∧
      (∀ j, c_ctr (sh k) + (r_k (sh k) : ℂ) * α j ∉
        Finset.univ.image (fun i : Fin (n + S₀.ℓ) => τ (P.F.mark i (b (sh k))))) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → (1 / 2 : ℝ) < ‖st (α j₁) - st (α j₂)‖) := by
    intro k
    have hk := hN₁ (sh k) (hsh_ge k)
    have hr_pos := (hdisc (sh k) hk.1).2.1
    exact exists_three_marks_avoiding (c_ctr (sh k)) hr_pos
      (div_nonneg (hc_hole_nn (sh k)) hR₀_pos.le) hk.2.2.2
      (Finset.univ.image (fun i : Fin (n + S₀.ℓ) => τ (P.F.mark i (b (sh k)))))
  choose α hα_norm hα_hole hα_notF hα_sep using hα_ex
  let z_m : ℕ → Fin 3 → ℂ := fun k j => c_ctr (sh k) + (r_k (sh k) : ℂ) * α k j
  have hz_m_mem : ∀ k j, z_m k j ∈ D_k (sh k) := by
    intro k j
    apply hD_k_ann (sh k)
    refine ⟨hα_hole k j, ?_⟩
    have hk := hN₁ (sh k) (hsh_ge k)
    have hr_pos := (hdisc (sh k) hk.1).2.1
    have htri : ‖z_m k j‖ ≤ ‖c_ctr (sh k)‖ + ‖(r_k (sh k) : ℂ) * α k j‖ := norm_add_le _ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at htri
    nlinarith [hk.2.1, hk.2.2.1, hα_norm k j]
  let z_pt : ∀ k, Fin 3 → (a (S₀.idx (φ₁ k))).domain.curve.C := fun k j =>
    (e (sh k)).hom ((P.realise (b (sh k))).symm
      ⟨Ψ (sh k) (z_m k j), (hΨ_prop (sh k) (z_m k j) (hz_m_mem k j)).1⟩)
  have hz_legal : ∀ k, legalMarks (a (S₀.idx (φ₁ k))).domain.curve.ν
      (Sum.elim (S₀.L (φ₁ k)).curve.val.mark (z_pt k) ∘ finSumFinEquiv.symm) := by
    intro k
    have hα_inj : Function.Injective (α k) := by
      intro j₁ j₂ heq
      by_contra hne
      have hsep := hα_sep k j₁ j₂ hne
      rw [heq, sub_self, norm_zero] at hsep
      linarith
    have hz_m_inj : Function.Injective (z_m k) := by
      intro j₁ j₂ heq
      have hk := hN₁ (sh k) (hsh_ge k)
      have hr_ne : (r_k (sh k) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hdisc (sh k) hk.1).2.1.ne'
      have h1 : (r_k (sh k) : ℂ) * α k j₁ = (r_k (sh k) : ℂ) * α k j₂ := add_left_cancel heq
      exact hα_inj (mul_left_cancel₀ hr_ne h1)
    refine ⟨?_, ?_⟩
    · intro i₁ i₂ heq
      obtain ⟨u₁, rfl⟩ := (finSumFinEquiv (m := n + S₀.ℓ) (n := 3)).surjective i₁
      obtain ⟨u₂, rfl⟩ := (finSumFinEquiv (m := n + S₀.ℓ) (n := 3)).surjective i₂
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at heq
      rcases u₁ with p₁ | q₁ <;> rcases u₂ with p₂ | q₂
      · simp only [Sum.elim_inl] at heq
        exact congrArg (fun x => finSumFinEquiv (Sum.inl x))
          ((S₀.L (φ₁ k)).curve.val.legal.1 heq)
      · simp only [Sum.elim_inl, Sum.elim_inr] at heq
        exfalso
        have hmark_eq : P.F.mark p₁ (b (sh k)) = Ψ (sh k) (z_m k q₂) := by
          have h1 : (P.obj (b (sh k))).val.mark p₁ =
              (P.realise (b (sh k))).symm ⟨Ψ (sh k) (z_m k q₂), (hΨ_prop (sh k) _ (hz_m_mem k q₂)).1⟩ := by
            apply (e (sh k)).hom.injective
            rw [(e (sh k)).hom_mark p₁]
            exact heq
          have h2 := congrArg (fun x => (P.realise (b (sh k)) x).val) h1
          dsimp only at h2
          rw [(P.realise (b (sh k))).apply_symm_apply] at h2
          exact (P.mark (b (sh k)) p₁).symm.trans h2
        have hτ_eq : τ (P.F.mark p₁ (b (sh k))) = z_m k q₂ := by
          rw [hmark_eq]
          exact (hΨ_prop (sh k) (z_m k q₂) (hz_m_mem k q₂)).2.2.2
        exact hα_notF k q₂ (Finset.mem_image.mpr ⟨p₁, Finset.mem_univ p₁, hτ_eq⟩)
      · simp only [Sum.elim_inl, Sum.elim_inr] at heq
        exfalso
        have hmark_eq : P.F.mark p₂ (b (sh k)) = Ψ (sh k) (z_m k q₁) := by
          have h1 : (P.obj (b (sh k))).val.mark p₂ =
              (P.realise (b (sh k))).symm ⟨Ψ (sh k) (z_m k q₁), (hΨ_prop (sh k) _ (hz_m_mem k q₁)).1⟩ := by
            apply (e (sh k)).hom.injective
            rw [(e (sh k)).hom_mark p₂]
            exact heq.symm
          have h2 := congrArg (fun x => (P.realise (b (sh k)) x).val) h1
          dsimp only at h2
          rw [(P.realise (b (sh k))).apply_symm_apply] at h2
          exact (P.mark (b (sh k)) p₂).symm.trans h2
        have hτ_eq : τ (P.F.mark p₂ (b (sh k))) = z_m k q₁ := by
          rw [hmark_eq]
          exact (hΨ_prop (sh k) (z_m k q₁) (hz_m_mem k q₁)).2.2.2
        exact hα_notF k q₁ (Finset.mem_image.mpr ⟨p₂, Finset.mem_univ p₂, hτ_eq⟩)
      · simp only [Sum.elim_inr] at heq
        have h1 := (P.realise (b (sh k))).symm.injective ((e (sh k)).hom.injective heq)
        have h2 := congrArg Subtype.val h1
        have h3 := hΨ_inj (sh k) (hz_m_mem k q₁) (hz_m_mem k q₂) h2
        exact congrArg (fun x => finSumFinEquiv (Sum.inr x)) (hz_m_inj h3)
    · intro i
      obtain ⟨u, rfl⟩ := (finSumFinEquiv (m := n + S₀.ℓ) (n := 3)).surjective i
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rcases u with p | q
      · simpa using (S₀.L (φ₁ k)).curve.val.legal.2 p
      · simp only [Sum.elim_inr]
        rintro ⟨w₁, w₂, hne, hw₁, hw₂⟩
        have hlift : ∀ w, (a (S₀.idx (φ₁ k))).domain.curve.ν w = z_pt k q →
            (P.geom.norm (b (sh k))).ν (P.norm (b (sh k)) ((e (sh k)).lift.symm w)) =
              ⟨Ψ (sh k) (z_m k q), (hΨ_prop (sh k) _ (hz_m_mem k q)).1⟩ := by
          intro w hw
          rw [← P.descent]
          have h1 : (P.obj (b (sh k))).val.curve.ν ((e (sh k)).lift.symm w) =
              (P.realise (b (sh k))).symm
                ⟨Ψ (sh k) (z_m k q), (hΨ_prop (sh k) _ (hz_m_mem k q)).1⟩ := by
            apply (e (sh k)).hom.injective
            rw [(e (sh k)).hom_ν, Diffeomorph.apply_symm_apply]
            exact hw
          rw [h1, (P.realise (b (sh k))).apply_symm_apply]
        have h1 := hlift w₁ hw₁
        have h2 := hlift w₂ hw₂
        have hsm : ((P.geom.norm (b (sh k))).ν (P.norm (b (sh k)) ((e (sh k)).lift.symm w₁))).val ∈
            NodalSmooth P := by
          rw [h1]; exact (hΨ_prop (sh k) (z_m k q) (hz_m_mem k q)).2.1
        have heq_n := (P.geom.norm (b (sh k))).unique_lift _ _ hsm (h1.trans h2.symm)
        exact hne ((e (sh k)).lift.symm.injective ((P.norm (b (sh k))).injective heq_n))
  -- Step 4: Extract convergent marked subsequence and rigidify.
  obtain ⟨θ, hθ, L₁, C₁, hconv₁, π₁, hπ₁_cont, hπ₁_eq, hmark₁⟩ :=
    exists_marked_of_extraMarks hDM hReord S₀ 3 φ₁ hφ₁ z_pt hz_legal
  let S₁ : Bubbling.Marked D a :=
    { ℓ := S₀.ℓ + 3
      idx := fun k => S₀.idx (φ₁ (θ k))
      mono := S₀.mono.comp (hφ₁.comp hθ)
      L := L₁
      C := C₁
      conv := hconv₁ }
  obtain ⟨η, hη, r_rig, L₂, C₂, hconv₂, π₂, hrig₂, hπ₂_cont, hπ₂_eq, hmark₂⟩ :=
    exists_rigid_extension hDM hReord S₁
  let S' : Bubbling.Marked D a :=
    { ℓ := S₁.ℓ + r_rig
      idx := fun k => S₁.idx (η k)
      mono := S₁.mono.comp hη
      L := L₂
      C := C₂
      conv := hconv₂ }
  let π : PointedClasses g (n + S'.ℓ) → PointedClasses g (n + S₀.ℓ) := π₁ ∘ π₂
  let φ_sub : ℕ → ℕ := fun k => φ₁ (θ (η k))
  have hφ_sub : StrictMono φ_sub := (hφ₁.comp hθ).comp hη
  have hπ_cont : letI := D.curves.points g (n + S'.ℓ); letI := D.curves.points g (n + S₀.ℓ);
      Continuous π := by
    letI := D.curves.points g (n + S'.ℓ)
    letI := D.curves.points g (n + S₁.ℓ)
    letI := D.curves.points g (n + S₀.ℓ)
    exact hπ₁_cont.comp hπ₂_cont
  have hπ_eq : ∀ k (x : (a (S'.idx k)).domain.curve.C),
      π (intoUniversal (S'.L k).curve x) = intoUniversal (S₀.L (φ_sub k)).curve x := by
    intro k x
    show π₁ (π₂ (intoUniversal (L₂ k).curve x)) = _
    rw [hπ₂_eq k x, hπ₁_eq (η k) x]
  -- Track the 3 new marks in `S'`.
  let idx_m : Fin 3 → Fin (n + S'.ℓ) := fun j =>
    Fin.cast (Nat.add_assoc n S₁.ℓ r_rig)
      (Fin.castAdd r_rig (Fin.cast (Nat.add_assoc n S₀.ℓ 3) (finSumFinEquiv (Sum.inr j))))
  have hmark_new : ∀ k (j : Fin 3),
      (S'.L k).curve.val.mark (idx_m j) = z_pt (θ (η k)) j := by
    intro k j
    change (L₂ k).curve.val.mark _ = _
    rw [hmark₂ k (Fin.cast (Nat.add_assoc n S₀.ℓ 3) (finSumFinEquiv (Sum.inr j)))]
    exact hmark₁ (η k) j
  refine ⟨S', π, φ_sub, hφ_sub, rfl, hπ_cont, hπ_eq, ?_⟩
  -- Step 5: Bound `(S'.sub ψ hψ).concentration p` for every subsequence `ψ` and `p` with `π p = q₀`.
  intro ψ hψ p hp_π
  let S'' : Bubbling.Marked D a := S'.sub ψ hψ
  by_cases hp0 : S''.concentration p = 0
  · rw [hp0]; exact zero_le _
  have hp_pos : 0 < S''.concentration p := pos_iff_ne_zero.mpr hp0
  obtain ⟨P', hP', hP'_top, b'0, y'_0, φ', hφ', b', _, hy'_fib, hy'_tot, hstab'0, hb', hstab'_b, ⟨e'⟩⟩ :=
    exists_rigid_patch_lift hDM S'' hrig₂ hp_pos
  -- Index `seq k` into the shifted sequence `φ₁`; `sh (seq k)` indexes into `φ, b, e, Ψ, D_k`.
  let seq : ℕ → ℕ := fun k => θ (η (ψ (φ' k)))
  have hseq : StrictMono seq := ((hθ.comp hη).comp hψ).comp hφ'
  have hb_seq : Tendsto (fun k => b (sh (seq k))) atTop (𝓝 b0) :=
    hb.comp ((strictMono_id.add_const N₁).comp hseq).tendsto_atTop
  have hπ_p : π (P'.total y'_0) = P.total y0 := by
    rw [hy'_tot, hy0_tot, hp_π]
  obtain ⟨O'_W, N_W, hO'_W_open, hy'_OW, hO'_W_maps⟩ :=
    eventually_maps_into_source_open (D := D) (a := a)
      (idx := fun k => S₀.idx (φ (sh (seq k))))
      (L := fun k => S₀.L (φ (sh (seq k))))
      (L' := fun k => S''.L (φ' k))
      hP_top hP'_top hy0_fib hstab0 hb_seq
      (fun k => e (sh (seq k))) e' π hπ_cont
      (fun k x => hπ_eq (ψ (φ' k)) x) hπ_p hW hy0W
  -- Helper: `P.realise (b (sh (seq k))) ((e (sh (seq k))).symm.hom ((S''.L (φ' k)).curve.val.mark (idx_m j))) = Ψ (sh (seq k)) (z_m (seq k) j)`.
  have hmark_pos : ∀ k (j : Fin 3),
      (P.realise (b (sh (seq k)))
        ((e (sh (seq k))).symm.hom ((S''.L (φ' k)).curve.val.mark (idx_m j)))).val =
      Ψ (sh (seq k)) (z_m (seq k) j) := by
    intro k j
    change (P.realise (b (sh (seq k)))
      ((e (sh (seq k))).symm.hom ((S'.L (ψ (φ' k))).curve.val.mark (idx_m j)))).val = _
    rw [hmark_new (ψ (φ' k)) j]
    simp only [seq, z_pt, MarkedCurve.Iso.symm, Equiv.symm_apply_apply,
      (P.realise (b (sh (seq k)))).apply_symm_apply]
  -- Orbit-disjoint base neighborhood of `b'0` so `P'.total y' = intoUniversal ...` forces `P'.F.proj y' = b' k`.
  obtain ⟨B'_disj, hB'_disj_open, hb'0_disj, hB'_disj⟩ :=
    exists_disjoint_orbit_nhds P' hstab'0
  -- Case split on whether `y'_0` is smooth or nodal in `P'`.
  by_cases hy'_sm : y'_0 ∈ NodalSmooth P'
  · -- Case A: `y'_0 ∈ NodalSmooth P'`.
    obtain ⟨Φ', τ', W', B'0, r', hr'_pos, hW'_open, hy'_W', hB'0_open, hb'0_B'0,
      hτ'_hol, hτ'_0, hΦ'_cont, hΦ'_0, hΦ'_inv, hΦ'_prop⟩ :=
      exists_smooth_coords_holo P' y'_0 hy'_sm
    -- At least 2 of the 3 new marks at `b'0` are distinct from `y'_0`.
    have hex_two : ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧
        P'.F.mark (idx_m j₁) b'0 ≠ y'_0 ∧ P'.F.mark (idx_m j₂) b'0 ≠ y'_0 := by
      have hinj_m : Function.Injective (fun j : Fin 3 => P'.F.mark (idx_m j) b'0) := by
        intro j₁ j₂ h
        have h1 := P'.F.distinct b'0 h
        have h2 : Fin.castAdd r_rig (Fin.cast (Nat.add_assoc n S₀.ℓ 3) (finSumFinEquiv (Sum.inr j₁))) =
            Fin.castAdd r_rig (Fin.cast (Nat.add_assoc n S₀.ℓ 3) (finSumFinEquiv (Sum.inr j₂))) :=
          Fin.cast_injective _ h1
        have h3 : finSumFinEquiv (m := n + S₀.ℓ) (n := 3) (Sum.inr j₁) =
            finSumFinEquiv (m := n + S₀.ℓ) (n := 3) (Sum.inr j₂) :=
          Fin.cast_injective _ (Fin.castAdd_injective _ _ h2)
        exact Sum.inr.inj ((finSumFinEquiv (m := n + S₀.ℓ) (n := 3)).injective h3)
      by_cases h0 : P'.F.mark (idx_m 0) b'0 = y'_0
      · exact ⟨1, 2, by decide, fun h => by have := hinj_m (h.trans h0.symm); exact absurd this (by decide),
          fun h => by have := hinj_m (h.trans h0.symm); exact absurd this (by decide)⟩
      · by_cases h1 : P'.F.mark (idx_m 1) b'0 = y'_0
        · exact ⟨0, 2, by decide, h0,
            fun h => by have := hinj_m (h.trans h1.symm); exact absurd this (by decide)⟩
        · exact ⟨0, 1, by decide, h0, h1⟩
    obtain ⟨j₁, j₂, hj_ne, hj₁_ne, hj₂_ne⟩ := hex_two
    -- Separate `y'_0` from `P'.F.mark (idx_m j₁) b'0` and `P'.F.mark (idx_m j₂) b'0`.
    haveI : T2Space P'.T := P'.geom.total_hausdorff
    obtain ⟨U₁, V₁, hU₁, hV₁, hy'_U₁, hm₁_V₁, hUV₁⟩ := t2_separation hj₁_ne.symm
    obtain ⟨U₂, V₂, hU₂, hV₂, hy'_U₂, hm₂_V₂, hUV₂⟩ := t2_separation hj₂_ne.symm
    let U_good : Set P'.T := O'_W ∩ W' ∩ U₁ ∩ U₂
    have hU_good_open : IsOpen U_good := ((hO'_W_open.inter hW'_open).inter hU₁).inter hU₂
    have hy'_U_good : y'_0 ∈ U_good := ⟨⟨⟨hy'_OW, hy'_W'⟩, hy'_U₁⟩, hy'_U₂⟩
    have hpre_nhds : (fun q : P'.B × ℂ => Φ' q.1 q.2) ⁻¹' U_good ∈ 𝓝 (b'0, (0 : ℂ)) := by
      have hΦ'_cont' : ContinuousAt (fun q : P'.B × ℂ => Φ' q.1 q.2) (b'0, 0) := by
        rwa [hy'_fib] at hΦ'_cont
      have hΦ'_0' : Φ' b'0 0 = y'_0 := by rwa [hy'_fib] at hΦ'_0
      exact hΦ'_cont' (hU_good_open.mem_nhds (by show Φ' b'0 0 ∈ U_good; rwa [hΦ'_0']))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre_nhds
    obtain ⟨B_sub, hB_sub_nhds, D_sub, hD_sub_nhds, hBD_sub⟩ := hpre_nhds
    obtain ⟨B_open, hB_open_sub, hB_open, hb'0_B⟩ := mem_nhds_iff.mp hB_sub_nhds
    obtain ⟨r₁', hr₁'_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp hD_sub_nhds
    let r₁ : ℝ := min r' r₁'
    have hr₁ : 0 < r₁ := lt_min hr'_pos hr₁'_pos
    let B₁ : Set P'.B := B'_disj ∩ B'0 ∩ B_open ∩
      (P'.F.mark (idx_m j₁) ⁻¹' V₁) ∩ (P'.F.mark (idx_m j₂) ⁻¹' V₂)
    have hB₁_open : IsOpen B₁ :=
      (((hB'_disj_open.inter hB'0_open).inter hB_open).inter
        (hV₁.preimage (P'.F.mark_continuous _))).inter
        (hV₂.preimage (P'.F.mark_continuous _))
    have hb'0_B₁ : b'0 ∈ B₁ := ⟨⟨⟨⟨hb'0_disj, hy'_fib ▸ hb'0_B'0⟩, hb'0_B⟩, hm₁_V₁⟩, hm₂_V₂⟩
    obtain ⟨δ, hδ_pos, hδ_lt, hη_small⟩ := exists_delta_of_r_pos hr₁
    let O'_small : Set P'.T := {y' ∈ W' | P'.F.proj y' ∈ B₁ ∧ τ' y' ∈ Metric.ball (0 : ℂ) δ}
    have hO'_small_open : IsOpen O'_small := by
      have hτ'_cont : ContinuousOn τ' W' := hτ'_hol.continuousOn
      have h1 : IsOpen (W' ∩ τ' ⁻¹' Metric.ball (0 : ℂ) δ) :=
        hτ'_cont.isOpen_inter_preimage hW'_open Metric.isOpen_ball
      have h2 : IsOpen ((W' ∩ τ' ⁻¹' Metric.ball (0 : ℂ) δ) ∩ P'.F.proj ⁻¹' B₁) :=
        h1.inter (hB₁_open.preimage P'.F.proj_continuous)
      convert h2 using 1
      ext y'; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h1, h2, h3⟩⟩
    have hy'_small : y'_0 ∈ O'_small := ⟨hy'_W', hy'_fib ▸ hb'0_B₁, by
      rw [hτ'_0]; exact Metric.mem_ball_self hδ_pos⟩
    refine concentration_le_of_open_bound S'' hP'_top.2.2.2.1 hy'_tot hO'_small_open hy'_small
      hφ' ?_
    filter_upwards [eventually_ge_atTop N_W, hb' (hB₁_open.mem_nhds hb'0_B₁)] with k hk_NW hk_B₁
    have hk_N₁ := hN₁ (sh (seq k)) (hsh_ge (seq k))
    obtain ⟨htot_k, _, _⟩ := hN₀ (sh (seq k)) hk_N₁.1
    have hdisc_k := hdisc (sh (seq k)) hk_N₁.1
    have hΦ'_k := hΦ'_prop (b' k) hk_B₁.1.1.1.2
    have hr₁_sub_r' : Metric.ball (0 : ℂ) r₁ ⊆ Metric.ball (0 : ℂ) r' :=
      Metric.ball_subset_ball (min_le_left r' r₁')
    have hr₁_sub_r₁' : Metric.ball (0 : ℂ) r₁ ⊆ Metric.ball (0 : ℂ) r₁' :=
      Metric.ball_subset_ball (min_le_right r' r₁')
    have hmaps_U : ∀ w ∈ Metric.ball (0 : ℂ) r₁, Φ' (b' k) w ∈ U_good := fun w hw =>
      hBD_sub (Set.mk_mem_prod (hB_open_sub hk_B₁.1.1.2) (hball_sub (hr₁_sub_r₁' hw)))
    have hmaps_src : ∀ w (hw : w ∈ Metric.ball (0 : ℂ) r₁),
        fibreTransfer (e (sh (seq k))) (e' k) (Φ' (b' k) w) (hΦ'_k.1 w (hr₁_sub_r' hw)).1 ∈
          Ψ (sh (seq k)) '' D_k (sh (seq k)) := fun w hw =>
      hΨ_surj (sh (seq k)) _ (hO'_W_maps k hk_NW (Φ' (b' k) w) (hmaps_U w hw).1.1.1 (hΦ'_k.1 w (hr₁_sub_r' hw)).1)
        (fibreTransfer_proj (e (sh (seq k))) (e' k) (Φ' (b' k) w) (hΦ'_k.1 w (hr₁_sub_r' hw)).1)
    obtain ⟨f_k, hf_diff, hf_inj, _, _, hf_omit, hf_energy⟩ :=
      transfer_chart_to_source (J := J) hP hP' (hstab_b (sh (seq k))) (hstab'_b k)
        (e (sh (seq k))) (e' k) (hD_k_open (sh (seq k))) hτ_hol
        (hΨ_hol (sh (seq k))) (hΨ_inj (sh (seq k))) (hΨ_prop (sh (seq k)))
        Metric.isOpen_ball (hΦ'_k.2.1.mono hr₁_sub_r') (hΦ'_k.2.2.mono hr₁_sub_r')
        (fun w hw => ⟨(hΦ'_k.1 w (hr₁_sub_r' hw)).1, (hΦ'_k.1 w (hr₁_sub_r' hw)).2.1⟩)
        hmaps_src (hv (sh (seq k)))
    have homit₁ : z_m (seq k) j₁ ∉ f_k '' Metric.ball (0 : ℂ) r₁ :=
      hf_omit (idx_m j₁) (z_m (seq k) j₁) (hz_m_mem (seq k) j₁)
        (by rintro ⟨w, hw, heq⟩
            exact Set.disjoint_left.mp hUV₁ (hmaps_U w hw).1.2 (heq ▸ hk_B₁.1.2))
        (hmark_pos k j₁)
    have homit₂ : z_m (seq k) j₂ ∉ f_k '' Metric.ball (0 : ℂ) r₁ :=
      hf_omit (idx_m j₂) (z_m (seq k) j₂) (hz_m_mem (seq k) j₂)
        (by rintro ⟨w, hw, heq⟩
            exact Set.disjoint_left.mp hUV₂ (hmaps_U w hw).2 (heq ▸ hk_B₁.2))
        (hmark_pos k j₂)
    have hmu_le : μ (sh (seq k)) (f_k '' Metric.ball (0 : ℂ) δ) ≤
        ENNReal.ofReal (m₀ / 2 + h / 8) := by
      have h1 := mu_image_le_of_min_radius_disc hR₀_pos (by positivity : (0 : ℝ) < m₀ / 2)
        (by linarith : m₀ / 2 ≤ m₀ + h / 8) htot_k hk_N₁.2.2.1 hdisc_k.2.1 hk_N₁.2.1
        hdisc_k.2.2.2.1 hdisc_k.2.2.2.2.1 (hα_sep (seq k) j₁ j₂ hj_ne)
        hδ_pos hδ_lt hη_small hf_diff hf_inj homit₁ homit₂
      refine h1.trans (max_le (ENNReal.ofReal_le_ofReal (by linarith))
        (ENNReal.ofReal_le_ofReal (by linarith)))
    have hsub_set :
        {w | intoUniversal (S''.L (φ' k)).curve ((a (S''.idx (φ' k))).domain.curve.ν w) ∈
          P'.total '' O'_small} ⊆
        {w | ∃ t ∈ Metric.ball (0 : ℂ) δ,
          intoUniversal (S''.L (φ' k)).curve ((a (S''.idx (φ' k))).domain.curve.ν w) =
            P'.total (Φ' (b' k) t)} := by
      rintro w ⟨y', hy'_s, htot_eq⟩
      have hproj_eq : P'.F.proj y' = b' k :=
        proj_eq_of_total_eq_intoUniversal (D := D) (S''.L (φ' k)) P' hP'_top hB'_disj
          hk_B₁.1.1.1.1 (e' k) hy'_s.2.1.1.1.1.1 htot_eq
      refine ⟨τ' y', hy'_s.2.2, ?_⟩
      rw [← htot_eq, ← hproj_eq, hΦ'_inv y' hy'_s.1]
    exact (surfaceEnergy_mono J _ _ hsub_set).trans ((hf_energy _ Metric.isOpen_ball
      (Metric.ball_subset_ball hδ_lt.le)).le.trans hmu_le)
  · -- Case B: `y'_0 ∉ NodalSmooth P'`.
    have hsr' : stableRange g (n + S'.ℓ) := stableRange_of_isStable S''.C.val S''.C.property
    obtain ⟨md', A', B', R'₀, hR'₀_pos, hy'_A', hA'_0, hA'B', hA'_hol, hA's_hol,
      hB'_hol, hB's_hol, hA'id, hA'ball, hB'ball⟩ :=
      node_chart_setup hsr' P' hP' y'_0 hy'_sm
    -- Every mark `P'.F.mark (idx_m j) b'0` is smooth, hence `≠ y'_0`.
    haveI : T2Space P'.T := P'.geom.total_hausdorff
    have hsep_m : ∀ j : Fin 3, ∃ (U V : Set P'.T), IsOpen U ∧ IsOpen V ∧
        y'_0 ∈ U ∧ P'.F.mark (idx_m j) b'0 ∈ V ∧ Disjoint U V := fun j =>
      t2_separation (fun h => hy'_sm (h ▸ mark_mem_nodalSmooth P' b'0 (idx_m j)))
    choose U_m V_m hUm hVm hy'_Um hm_Vm hUVm using hsep_m
    let U_good : Set P'.T := O'_W ∩ A'.source ∩ (⋂ j : Fin 3, U_m j)
    have hU_good_open : IsOpen U_good :=
      (hO'_W_open.inter A'.open_source).inter (isOpen_iInter_of_finite hUm)
    have hy'_U_good : y'_0 ∈ U_good := ⟨⟨hy'_OW, hy'_A'⟩, Set.mem_iInter.mpr hy'_Um⟩
    have hpre_A' : IsOpen (A'.target ∩ A'.symm ⁻¹' U_good) :=
      A'.continuousOn_symm.isOpen_inter_preimage A'.open_target hU_good_open
    have h0_mem : (0 : ℂ × ℂ × (Fin md' → ℂ)) ∈ A'.target ∩ A'.symm ⁻¹' U_good := by
      refine ⟨hA'_0 ▸ A'.map_source hy'_A', ?_⟩
      show A'.symm 0 ∈ U_good
      rw [← hA'_0, A'.left_inv hy'_A']
      exact hy'_U_good
    obtain ⟨r_u, hr_u_pos, hr_u_sub⟩ := Metric.isOpen_iff.mp hpre_A' 0 h0_mem
    let r' : ℝ := min R'₀ (r_u / 2)
    have hr' : 0 < r' := lt_min hR'₀_pos (half_pos hr_u_pos)
    obtain ⟨δ, hδ_pos, hδ_lt, hη_small⟩ := exists_delta_of_r_pos hr'
    -- Base neighborhood `B₁` around `b'0`: inside `B'_disj`, `B'.source`, marks in `V_m j`,
    -- and `‖(B' b).1‖ < δ * δ`, `‖(B' b).2‖ < r'`.
    have hb'0_B' : b'0 ∈ B'.source := hy'_fib ▸ hA'B' hy'_A'
    have hB'0_eq : B' b'0 = 0 := by
      have h1 := hA'id y'_0 hy'_A'
      rw [hy'_fib, hA'_0] at h1
      simpa using h1
    let B₁ : Set P'.B := B'_disj ∩ (B'.source ∩
      B' ⁻¹' {p : ℂ × (Fin md' → ℂ) | ‖p.1‖ < δ * δ ∧ ‖p.2‖ < r'}) ∩
      (⋂ j : Fin 3, P'.F.mark (idx_m j) ⁻¹' V_m j)
    have hB₁_open : IsOpen B₁ := by
      have hopen_p : IsOpen {p : ℂ × (Fin md' → ℂ) | ‖p.1‖ < δ * δ ∧ ‖p.2‖ < r'} :=
        (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
          (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
      exact (hB'_disj_open.inter (B'.continuousOn.isOpen_inter_preimage B'.open_source hopen_p)).inter
        (isOpen_iInter_of_finite fun j => (hVm j).preimage (P'.F.mark_continuous _))
    have hb'0_B₁ : b'0 ∈ B₁ := ⟨⟨hb'0_disj, hb'0_B', by
      show ‖(B' b'0).1‖ < δ * δ ∧ ‖(B' b'0).2‖ < r'
      rw [hB'0_eq]; exact ⟨by simp [mul_pos hδ_pos hδ_pos], by simp [hr']⟩⟩,
      Set.mem_iInter.mpr hm_Vm⟩
    let O'_small : Set P'.T := {y' ∈ A'.source |
      ‖(A' y').1‖ < δ ∧ ‖(A' y').2.1‖ < δ ∧ P'.F.proj y' ∈ B₁}
    have hO'_small_open : IsOpen O'_small := by
      have hopen_a : IsOpen {v : ℂ × ℂ × (Fin md' → ℂ) | ‖v.1‖ < δ ∧ ‖v.2.1‖ < δ} :=
        (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
          (isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const)
      have h1 : IsOpen (A'.source ∩ A' ⁻¹' {v | ‖v.1‖ < δ ∧ ‖v.2.1‖ < δ}) :=
        A'.continuousOn.isOpen_inter_preimage A'.open_source hopen_a
      convert h1.inter (hB₁_open.preimage P'.F.proj_continuous) using 1
      ext y'; simp [O'_small, and_assoc, and_comm, and_left_comm]
    have hy'_small : y'_0 ∈ O'_small := ⟨hy'_A', by rw [hA'_0]; simpa using hδ_pos,
      by rw [hA'_0]; simpa using hδ_pos, hy'_fib ▸ hb'0_B₁⟩
    refine concentration_le_of_open_bound S'' hP'_top.2.2.2.1 hy'_tot hO'_small_open hy'_small
      hφ' ?_
    filter_upwards [eventually_ge_atTop N_W, hb' (hB₁_open.mem_nhds hb'0_B₁)] with k hk_NW hk_B₁
    have hk_N₁ := hN₁ (sh (seq k)) (hsh_ge (seq k))
    obtain ⟨htot_k, _, _⟩ := hN₀ (sh (seq k)) hk_N₁.1
    have hdisc_k := hdisc (sh (seq k)) hk_N₁.1
    set t'_k : ℂ := (B' (b' k)).1
    set s'_k : Fin md' → ℂ := (B' (b' k)).2
    have ht'_small : ‖t'_k‖ < δ * δ := hk_B₁.1.2.2.1
    have hs'_small : ‖s'_k‖ < r' := hk_B₁.1.2.2.2
    have hs'_R'₀ : ‖s'_k‖ < R'₀ := hs'_small.trans_le (min_le_left _ _)
    have hA'_in_good : ∀ v : ℂ × ℂ × (Fin md' → ℂ),
        ‖v.1‖ < r' → ‖v.2.1‖ < r' → ‖v.2.2‖ < r' → v ∈ A'.target ∧ A'.symm v ∈ U_good := by
      intro v hv1 hv2 hv3
      have hv_ru : v ∈ Metric.ball (0 : ℂ × ℂ × (Fin md' → ℂ)) r_u := by
        rw [Metric.mem_ball, dist_zero_right]
        have hnorm : ‖v‖ = max ‖v.1‖ (max ‖v.2.1‖ ‖v.2.2‖) := by simp [Prod.norm_def]
        rw [hnorm]
        have hr_le : r' ≤ r_u / 2 := min_le_right _ _
        exact max_lt (hv1.trans_le (by linarith)) (max_lt (hv2.trans_le (by linarith)) (hv3.trans_le (by linarith)))
      exact hr_u_sub hv_ru
    -- Step B1: `t'_k ≠ 0` (otherwise `A'.symm (0, 0, s'_k)` is a node in `O'_W`, impossible since `W ∩ fibre (b k) ⊆ NodalSmooth P`).
    have ht'_ne : t'_k ≠ 0 := by
      intro ht0
      have hv0 := hA'_in_good (0, 0, s'_k) (by simpa using hr') (by simpa using hr') hs'_small
      set y'_nd : P'.T := A'.symm (0, 0, s'_k)
      have hnd_not_sm : y'_nd ∉ NodalSmooth P' :=
        not_mem_smooth_of_node A' B' hA'B' hA'id hv0.1
      have hnd_proj : P'.F.proj y'_nd = b' k := by
        apply B'.injOn (hA'B' (A'.map_target hv0.1)) hk_B₁.1.2.1
        rw [hA'id y'_nd (A'.map_target hv0.1), A'.right_inv hv0.1]
        exact Prod.ext (by simp only [mul_zero]; exact ht0.symm) rfl
      have hft_W : fibreTransfer (e (sh (seq k))) (e' k) y'_nd hnd_proj ∈ W :=
        hO'_W_maps k hk_NW y'_nd hv0.2.1.1 hnd_proj
      obtain ⟨z, hz, hΨz⟩ := hΨ_surj (sh (seq k)) _ hft_W (fibreTransfer_proj _ _ _ _)
      have hft_sm : fibreTransfer (e (sh (seq k))) (e' k) y'_nd hnd_proj ∈ NodalSmooth P := by
        rw [← hΨz]; exact (hΨ_prop (sh (seq k)) z hz).2.1
      exact hnd_not_sm ((fibreTransfer_mem_nodalSmooth_iff _ _ y'_nd hnd_proj).mp hft_sm)
    -- Step B2: Parametrize the smoothing annulus `annulus ‖t'_k‖ r'` via `Φ'_k w = A'.symm (w, t'_k / w, s'_k)`.
    let Φ'_k : ℂ → P'.T := fun w => A'.symm (w, t'_k / w, s'_k)
    have hΦ'_in_good : ∀ w ∈ annulus ‖t'_k‖ r',
        (w, t'_k / w, s'_k) ∈ A'.target ∧ Φ'_k w ∈ U_good := by
      intro w hw
      have hw_pos : 0 < ‖w‖ := lt_of_le_of_lt (div_nonneg (norm_nonneg _) hr'.le) hw.1
      have hdiv_lt : ‖t'_k / w‖ < r' := by
        rw [norm_div, div_lt_iff₀ hw_pos]
        have h1 := (div_lt_iff₀ hr').mp hw.1
        linarith
      exact hA'_in_good (w, t'_k / w, s'_k) hw.2 hdiv_lt hs'_small
    have hΦ'_prop : ∀ w ∈ annulus ‖t'_k‖ r',
        P'.F.proj (Φ'_k w) = b' k ∧ Φ'_k w ∈ NodalSmooth P' := by
      intro w hw
      have hgood := hΦ'_in_good w hw
      have hw_ne : w ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (div_nonneg (norm_nonneg _) hr'.le) hw.1)
      refine ⟨?_, ?_⟩
      · apply B'.injOn (hA'B' (A'.map_target hgood.1)) hk_B₁.1.2.1
        rw [hA'id (Φ'_k w) (A'.map_target hgood.1), A'.right_inv hgood.1]
        exact Prod.ext (mul_div_cancel₀ t'_k hw_ne) rfl
      · exact mem_smooth_of_node P' A' B' hA'B' hA's_hol hB'_hol hB's_hol hA'id hgood.1 (Or.inl hw_ne)
    have hΦ'_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g (n + S'.ℓ)) ω Φ'_k (annulus ‖t'_k‖ r') := by
      intro w hw
      have hw_ne : w ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (div_nonneg (norm_nonneg _) hr'.le) hw.1)
      have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ × (Fin md' → ℂ)) ω
          (fun z : ℂ => (z, t'_k / z, s'_k)) w := by
        have hdiv : AnalyticAt ℂ (fun z : ℂ => t'_k / z) w :=
          analyticAt_const.div analyticAt_id hw_ne
        exact (analyticAt_id.prod (hdiv.prod analyticAt_const)).contDiffAt.contMDiffAt
      have h2 : ContMDiffAt 𝓘(ℂ, ℂ × ℂ × (Fin md' → ℂ)) 𝓘(ℂ, TotalModel g (n + S'.ℓ)) ω A'.symm
          (w, t'_k / w, s'_k) :=
        hA's_hol.contMDiffAt (A'.open_target.mem_nhds (hΦ'_in_good w hw).1)
      exact (h2.comp w h1).contMDiffWithinAt
    have hΦ'_inj : Set.InjOn Φ'_k (annulus ‖t'_k‖ r') := by
      intro w₁ hw₁ w₂ hw₂ heq
      have h1 := A'.symm.injOn (hΦ'_in_good w₁ hw₁).1 (hΦ'_in_good w₂ hw₂).1 heq
      exact congrArg Prod.fst h1
    have hmaps_src : ∀ w (hw : w ∈ annulus ‖t'_k‖ r'),
        fibreTransfer (e (sh (seq k))) (e' k) (Φ'_k w) (hΦ'_prop w hw).1 ∈
          Ψ (sh (seq k)) '' D_k (sh (seq k)) := fun w hw =>
      hΨ_surj (sh (seq k)) _ (hO'_W_maps k hk_NW _ (hΦ'_in_good w hw).2.1.1 _) (fibreTransfer_proj _ _ _ _)
    obtain ⟨f_k, hf_diff, hf_inj, _, _, hf_omit, hf_energy⟩ :=
      transfer_chart_to_source (J := J) hP hP' (hstab_b (sh (seq k))) (hstab'_b k)
        (e (sh (seq k))) (e' k) (hD_k_open (sh (seq k))) hτ_hol
        (hΨ_hol (sh (seq k))) (hΨ_inj (sh (seq k))) (hΨ_prop (sh (seq k)))
        (isOpen_annulus ‖t'_k‖ r') hΦ'_hol hΦ'_inj hΦ'_prop hmaps_src (hv (sh (seq k)))
    have homit_all : ∀ j : Fin 3, z_m (seq k) j ∉ f_k '' annulus ‖t'_k‖ r' := fun j =>
      hf_omit (idx_m j) (z_m (seq k) j) (hz_m_mem (seq k) j)
        (by rintro ⟨w, hw, heq⟩
            have hU := Set.mem_iInter.mp (hΦ'_in_good w hw).2.2 j
            have hV := Set.mem_iInter.mp hk_B₁.2 j
            exact Set.disjoint_left.mp (hUVm j) hU (heq ▸ hV))
        (hmark_pos k j)
    have hmu_le : μ (sh (seq k)) (f_k '' annulus ‖t'_k‖ δ) ≤
        ENNReal.ofReal (m₀ / 2 + h / 8) := by
      have h1 := mu_image_le_of_min_radius hR₀_pos (by positivity : (0 : ℝ) < m₀ / 2)
        (by linarith : m₀ / 2 ≤ m₀ + h / 8) htot_k hk_N₁.2.2.1 hdisc_k.2.1 hk_N₁.2.1
        hdisc_k.2.2.2.1 hdisc_k.2.2.2.2.1 (hα_sep (seq k))
        (norm_nonneg t'_k) hδ_pos hδ_lt hη_small hf_diff hf_inj homit_all
      refine h1.trans (max_le (ENNReal.ofReal_le_ofReal (by linarith))
        (ENNReal.ofReal_le_ofReal (by linarith)))
    have hsub_set :
        {w | intoUniversal (S''.L (φ' k)).curve ((a (S''.idx (φ' k))).domain.curve.ν w) ∈
          P'.total '' O'_small} ⊆
        {w | ∃ t ∈ annulus ‖t'_k‖ δ,
          intoUniversal (S''.L (φ' k)).curve ((a (S''.idx (φ' k))).domain.curve.ν w) =
            P'.total (Φ'_k t)} := by
      rintro w ⟨y', hy'_s, htot_eq⟩
      have hproj_eq : P'.F.proj y' = b' k :=
        proj_eq_of_total_eq_intoUniversal (D := D) (S''.L (φ' k)) P' hP'_top hB'_disj
          hk_B₁.1.1 (e' k) hy'_s.2.2.2.1.1 htot_eq
      have hid_y' := hA'id y' hy'_s.1
      rw [hproj_eq] at hid_y'
      have hprod : (A' y').1 * (A' y').2.1 = t'_k := (congrArg Prod.fst hid_y').symm
      have hs_eq : (A' y').2.2 = s'_k := (congrArg Prod.snd hid_y').symm
      have ha_ne : (A' y').1 ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hprod; exact ht'_ne hprod.symm
      have ha_ann : (A' y').1 ∈ annulus ‖t'_k‖ δ := by
        refine ⟨?_, hy'_s.2.1⟩
        rw [div_lt_iff₀ hδ_pos]
        have hnorm_prod : ‖t'_k‖ = ‖(A' y').1‖ * ‖(A' y').2.1‖ := by
          rw [← hprod, norm_mul]
        rw [hnorm_prod]
        have ha_pos : 0 < ‖(A' y').1‖ := norm_pos_iff.mpr ha_ne
        nlinarith [hy'_s.2.2.1]
      refine ⟨(A' y').1, ha_ann, ?_⟩
      have hb_eq : (A' y').2.1 = t'_k / (A' y').1 := by
        rw [← hprod, mul_div_cancel_left₀ _ ha_ne]
      have hΦ_eq : Φ'_k (A' y').1 = y' := by
        show A'.symm ((A' y').1, t'_k / (A' y').1, s'_k) = y'
        rw [← hb_eq, ← hs_eq]
        exact A'.left_inv hy'_s.1
      rw [hΦ_eq, htot_eq]
    exact (surfaceEnergy_mono J _ _ hsub_set).trans ((hf_energy _ (isOpen_annulus ‖t'_k‖ δ)
      (annulus_mono (norm_nonneg t'_k) hδ_pos hδ_lt.le)).le.trans hmu_le)

/-! ### Section 3: Instantiations for smooth points and smoothing nodes -/

set_option maxHeartbeats 800000 in
/-- **Smooth-point bubbling**: if `y0 ∈ NodalSmooth P`, then there exists `S'` with forgetful map
`π` such that every subsequence has concentration `≤ m₀ / 2 + h / 8` at every `p` with `π p = q₀`. -/
theorem exists_bubble_smooth
    (hDM : D.DMCompatible)
    (hReord : ∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n + r)
      Continuous (DM.reorderClass (g := g) (n := n) σ))
    {h : ℝ} (hh : 0 < h)
    {a : ℕ → StableMap J β g n}
    (S₀ : Bubbling.Marked D a)
    {q₀ : PointedClasses g (n + S₀.ℓ)}
    (hq₀ : ENNReal.ofReal h ≤ S₀.concentration q₀)
    (hq₀_lt_top : S₀.concentration q₀ ≠ ⊤)
    (hstab_q₀ : ∀ (ψ : ℕ → ℕ) (hψ : StrictMono ψ),
      (S₀.sub ψ hψ).concentration q₀ = S₀.concentration q₀)
    (P : CurvePatch g (n + S₀.ℓ)) (hP : CurvePatchHolomorphic P)
    (hP_top : patchTopology D.curves P)
    {b0 : P.B} {y0 : P.T} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {b : ℕ → P.B}
    (hy0_fib : P.F.proj y0 = b0) (hy0_tot : P.total y0 = q₀)
    (hstab0 : ∀ γ : P.G, γ • b0 = b0 → γ = 1)
    (hb : Tendsto b atTop (𝓝 b0))
    (hstab_b : ∀ k, ∀ γ : P.G, γ • b k = b k → γ = 1)
    (e : ∀ k, MarkedCurve.Iso (P.obj (b k)).val (S₀.L (φ k)).curve.val)
    (hy0_sm : y0 ∈ NodalSmooth P) :
    ∃ (S' : Bubbling.Marked D a)
      (π : PointedClasses g (n + S'.ℓ) → PointedClasses g (n + S₀.ℓ))
      (φ_sub : ℕ → ℕ) (_ : StrictMono φ_sub),
      ∃ (hidx : S'.idx = S₀.idx ∘ φ_sub),
      (letI := D.curves.points g (n + S'.ℓ); letI := D.curves.points g (n + S₀.ℓ);
        Continuous π) ∧
      (∀ k (x : (a (S'.idx k)).domain.curve.C),
        π (intoUniversal (S'.L k).curve x) =
          intoUniversal (S₀.L (φ_sub k)).curve
            (congrArg (fun i => (a i).domain.curve.C) (congrFun hidx k) ▸ x)) ∧
      (∀ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (p : PointedClasses g (n + S'.ℓ)),
        π p = q₀ →
        (S'.sub ψ hψ).concentration p ≤
          ENNReal.ofReal ((S₀.concentration q₀).toReal / 2 + h / 8)) := by
  classical
  letI : MetricSpace (PointedClasses g (n + S₀.ℓ)) := D.curves.points g (n + S₀.ℓ)
  have hm₀_pos : 0 < (S₀.concentration q₀).toReal := by
    have h1 := ENNReal.toReal_mono hq₀_lt_top hq₀
    rw [ENNReal.toReal_ofReal hh.le] at h1
    exact lt_of_lt_of_le hh h1
  -- Extract a subsequence `φ_u` of `S₀.sub φ hφ` where `ballEnergy q₀ δ_W ≤ m₀ + h / 8`.
  obtain ⟨δ_W, φ_u, hδ_W, hφ_u, hball_upper⟩ :=
    exists_ballEnergy_upper_subseq (S₀.sub φ hφ) (by rwa [hstab_q₀ φ hφ]) (by positivity : (0 : ℝ) < h / 8)
  rw [hstab_q₀ φ hφ] at hball_upper
  -- Orbit-disjoint base neighborhood and smooth coordinates around `y0`.
  obtain ⟨B_disj, hB_disj_open, hb0_disj, hB_disj⟩ := exists_disjoint_orbit_nhds P hstab0
  obtain ⟨Φ, τ, W₀, B0, r_sm, hr_sm, hW₀_open, hy0_W₀, hB0_open, hb0_B0,
    hτ_hol, hτ0, hΦ_cont, hΦ0, hΦ_inv, hΦ_prop⟩ := exists_smooth_coords_holo P y0 hy0_sm
  let U_δ : Set P.T := P.total ⁻¹' Metric.ball q₀ δ_W
  have hU_δ_open : IsOpen U_δ := Metric.isOpen_ball.preimage hP_top.2.2.1
  have hy0_U_δ : y0 ∈ U_δ := by show P.total y0 ∈ Metric.ball q₀ δ_W; rw [hy0_tot]; exact Metric.mem_ball_self hδ_W
  have hpre_nhds : (fun q : P.B × ℂ => Φ q.1 q.2) ⁻¹' U_δ ∈ 𝓝 (b0, (0 : ℂ)) := by
    have hΦ_cont' : ContinuousAt (fun q : P.B × ℂ => Φ q.1 q.2) (b0, 0) := by rwa [hy0_fib] at hΦ_cont
    have hΦ0' : Φ b0 0 = y0 := by rwa [hy0_fib] at hΦ0
    exact hΦ_cont' (hU_δ_open.mem_nhds (by show Φ b0 0 ∈ U_δ; rwa [hΦ0']))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre_nhds
  obtain ⟨B_sub, hB_sub_nhds, D_sub, hD_sub_nhds, hBD_sub⟩ := hpre_nhds
  obtain ⟨B_open, hB_open_sub, hB_open, hb0_B⟩ := mem_nhds_iff.mp hB_sub_nhds
  obtain ⟨R_sub, hR_sub_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp hD_sub_nhds
  let R₀ : ℝ := min r_sm R_sub
  have hR₀_pos : 0 < R₀ := lt_min hr_sm hR_sub_pos
  let B₁ : Set P.B := B_disj ∩ B0 ∩ B_open
  have hB₁_open : IsOpen B₁ := (hB_disj_open.inter hB0_open).inter hB_open
  have hb0_B₁ : b0 ∈ B₁ := ⟨⟨hb0_disj, hy0_fib ▸ hb0_B0⟩, hb0_B⟩
  let W : Set P.T := {y ∈ W₀ | P.F.proj y ∈ B₁ ∧ τ y ∈ Metric.ball (0 : ℂ) R₀}
  have hW_open : IsOpen W := by
    have h1 := hτ_hol.continuousOn.isOpen_inter_preimage hW₀_open
      (Metric.isOpen_ball (x := (0 : ℂ)) (ε := R₀))
    convert h1.inter (hB₁_open.preimage P.F.proj_continuous) using 1
    ext y; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h1, h2, h3⟩⟩
  have hy0_W : y0 ∈ W := ⟨hy0_W₀, hy0_fib ▸ hb0_B₁, by rw [hτ0]; exact Metric.mem_ball_self hR₀_pos⟩
  have hb_u : Tendsto (fun k => b (φ_u k)) atTop (𝓝 b0) := hb.comp hφ_u.tendsto_atTop
  obtain ⟨N_B, hN_B⟩ := eventually_atTop.mp (hb_u (hB₁_open.mem_nhds hb0_B₁))
  let idx_k : ℕ → ℕ := fun k => φ_u (k + N_B)
  have hidx_k : StrictMono idx_k := hφ_u.comp (strictMono_id.add_const N_B)
  have hb_in_B₁ : ∀ k, b (idx_k k) ∈ B₁ := fun k => hN_B (k + N_B) (Nat.le_add_left N_B k)
  let Ψ : ℕ → ℂ → P.T := fun k z => Φ (b (idx_k k)) z
  let x_def : X := (a (S₀.idx (φ (idx_k 0)))).u
    ((e (idx_k 0)).hom ((P.realise (b (idx_k 0))).symm
      ⟨Ψ 0 0, ((hΦ_prop (b (idx_k 0)) (hb_in_B₁ 0).1.2).1 0 (Metric.mem_ball_self hr_sm)).1⟩))
  let v : ℕ → ℂ → X := fun k z =>
    if hz : z ∈ Metric.ball (0 : ℂ) R₀ then
      (a (S₀.idx (φ (idx_k k)))).u
        ((e (idx_k k)).hom ((P.realise (b (idx_k k))).symm
          ⟨Ψ k z, ((hΦ_prop (b (idx_k k)) (hb_in_B₁ k).1.2).1 z
            (Metric.ball_subset_ball (min_le_left _ _) hz)).1⟩))
    else x_def
  have hΨ_prop : ∀ k, ∀ z ∈ Metric.ball (0 : ℂ) R₀,
      P.F.proj (Ψ k z) = b (idx_k k) ∧ Ψ k z ∈ NodalSmooth P ∧ Ψ k z ∈ W ∧ τ (Ψ k z) = z := by
    intro k z hz
    have h1 := (hΦ_prop (b (idx_k k)) (hb_in_B₁ k).1.2).1 z
      (Metric.ball_subset_ball (min_le_left _ _) hz)
    refine ⟨h1.1, h1.2.1, ⟨h1.2.2.1, h1.1.symm ▸ hb_in_B₁ k, h1.2.2.2.symm ▸ hz⟩, h1.2.2.2⟩
  have hΨ_surj : ∀ k, ∀ y ∈ W, P.F.proj y = b (idx_k k) → y ∈ Ψ k '' Metric.ball (0 : ℂ) R₀ := by
    intro k y hyW hyproj
    refine ⟨τ y, hyW.2.2, ?_⟩
    show Φ (b (idx_k k)) (τ y) = y
    rw [← hyproj]
    exact hΦ_inv y hyW.1
  have hv_eq : ∀ k, ∀ z ∈ Metric.ball (0 : ℂ) R₀, ∀ h : P.F.proj (Ψ k z) = b (idx_k k),
      v k z = (a (S₀.idx (φ (idx_k k)))).u
        ((e (idx_k k)).hom ((P.realise (b (idx_k k))).symm ⟨Ψ k z, h⟩)) := by
    intro k z hz h
    simp only [v, dif_pos hz]
  have h_tot : ∀ᶠ k in atTop,
      localEnergyMeasure (J := J) (v k) (Metric.ball (0 : ℂ) R₀) Set.univ ≤
        ENNReal.ofReal ((S₀.concentration q₀).toReal + h / 8) := by
    refine Eventually.of_forall fun k => ?_
    rw [localEnergyMeasure_univ (v k) Metric.isOpen_ball.measurableSet]
    have hdeq := disc_energy_eq (J := J) (S₀.L (φ (idx_k k))) P hP (b (idx_k k))
      (hstab_b (idx_k k)) (e (idx_k k)) (Ψ k) (Metric.ball 0 R₀) Metric.isOpen_ball
      ((hΦ_prop (b (idx_k k)) (hb_in_B₁ k).1.2).2.1.mono (Metric.ball_subset_ball (min_le_left _ _)))
      ((hΦ_prop (b (idx_k k)) (hb_in_B₁ k).1.2).2.2.mono (Metric.ball_subset_ball (min_le_left _ _)))
      (fun z hz => ⟨(hΨ_prop k z hz).1, (hΨ_prop k z hz).2.1⟩) (v k) (hv_eq k)
    rw [hdeq.2]
    refine (surfaceEnergy_mono J _ _ ?_).trans (hball_upper (k + N_B))
    rintro w ⟨z, hz, hwt⟩
    have hR₀_sub_Rsub : Metric.ball (0 : ℂ) R₀ ⊆ Metric.ball (0 : ℂ) R_sub :=
      Metric.ball_subset_ball (min_le_right r_sm R_sub)
    have hmemU : P.total (Ψ k z) ∈ Metric.ball q₀ δ_W :=
      hBD_sub (Set.mk_mem_prod (hB_open_sub (hb_in_B₁ k).2) (hball_sub (hR₀_sub_Rsub hz)))
    show dist (intoUniversal (S₀.L (φ (idx_k k))).curve
      ((a (S₀.idx (φ (idx_k k)))).domain.curve.ν w)) q₀ < δ_W
    rw [hwt]
    exact hmemU
  have h_near0 : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ k in atTop,
      ENNReal.ofReal ((S₀.concentration q₀).toReal - h / 8) ≤
        localEnergyMeasure (J := J) (v k) (Metric.ball (0 : ℂ) R₀) (Metric.ball 0 ρ) := by
    intro ρ hρ
    let U_ρ : Set P.T := {y ∈ W | τ y ∈ Metric.ball (0 : ℂ) ρ}
    have hU_ρ_open : IsOpen U_ρ :=
      (hτ_hol.mono (fun y hy => hy.1)).continuousOn.isOpen_inter_preimage hW_open Metric.isOpen_ball
    have hy0_U_ρ : y0 ∈ U_ρ := ⟨hy0_W, by rw [hτ0]; exact Metric.mem_ball_self hρ⟩
    have hev := eventually_energy_ge_of_open_nhds S₀ hstab_q₀ hq₀_lt_top hP_top.2.2.2.1 hy0_tot
      (hφ.comp hidx_k) hU_ρ_open hy0_U_ρ (by positivity : (0 : ℝ) < h / 8) hm₀_pos
    filter_upwards [hev] with k hk
    rw [localEnergyMeasure_apply (v k) Metric.isOpen_ball.measurableSet]
    have hU_open_c : IsOpen (Metric.ball (0 : ℂ) ρ ∩ Metric.ball (0 : ℂ) R₀) :=
      Metric.isOpen_ball.inter Metric.isOpen_ball
    have hdeq := disc_energy_eq (J := J) (S₀.L (φ (idx_k k))) P hP (b (idx_k k))
      (hstab_b (idx_k k)) (e (idx_k k)) (Ψ k) (Metric.ball 0 ρ ∩ Metric.ball 0 R₀) hU_open_c
      (((hΦ_prop (b (idx_k k)) (hb_in_B₁ k).1.2).2.1.mono (Metric.ball_subset_ball (min_le_left _ _))).mono Set.inter_subset_right)
      (((hΦ_prop (b (idx_k k)) (hb_in_B₁ k).1.2).2.2.mono (Metric.ball_subset_ball (min_le_left _ _))).mono Set.inter_subset_right)
      (fun z hz => ⟨(hΨ_prop k z hz.2).1, (hΨ_prop k z hz.2).2.1⟩)
      (v k) (fun z hz h => hv_eq k z hz.2 h)
    rw [hdeq.2]
    refine hk.trans (surfaceEnergy_mono J _ _ ?_)
    rintro w ⟨y, hyU, htot_eq⟩
    have hproj_eq : P.F.proj y = b (idx_k k) :=
      proj_eq_of_total_eq_intoUniversal (D := D) (S₀.L (φ (idx_k k))) P hP_top hB_disj
        (hb_in_B₁ k).1.1 (e (idx_k k)) hyU.1.2.1.1.1 htot_eq
    refine ⟨τ y, ⟨hyU.2, hyU.1.2.2⟩, ?_⟩
    dsimp only [Function.comp_apply] at htot_eq
    rw [← htot_eq]
    show P.total y = P.total (Φ (b (idx_k k)) (τ y))
    rw [← hproj_eq, hΦ_inv y hyU.1.1]
  have h_avoid : ∀ᶠ k in atTop,
      localEnergyMeasure (J := J) (v k) (Metric.ball (0 : ℂ) R₀)
        (Metric.closedBall 0 (40 * ((0 : ℝ) / R₀))) ≤ ENNReal.ofReal (h / 4) := by
    refine Eventually.of_forall fun k => ?_
    have hcb : Metric.closedBall (0 : ℂ) (40 * ((0 : ℝ) / R₀)) = {0} := by
      simp [Metric.closedBall_zero]
    rw [hcb, localEnergyMeasure_singleton]
    exact zero_le _
  exact exists_bubble_single_chart hDM hReord hh S₀ hq₀ hq₀_lt_top P hP hP_top
    (hφ.comp hidx_k) hy0_fib hy0_tot hstab0 (hb.comp hidx_k.tendsto_atTop)
    (fun k => hstab_b (idx_k k)) (fun k => e (idx_k k))
    hW_open hy0_W (hτ_hol.mono fun y hy => hy.1) hR₀_pos (fun _ => le_rfl)
    (fun _ => Metric.isOpen_ball)
    (fun _ z hz => Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hz.2))
    (fun k => (hΦ_prop (b (idx_k k)) (hb_in_B₁ k).1.2).2.1.mono (Metric.ball_subset_ball (min_le_left _ _)))
    (fun k => (hΦ_prop (b (idx_k k)) (hb_in_B₁ k).1.2).2.2.mono (Metric.ball_subset_ball (min_le_left _ _)))
    hΨ_prop hΨ_surj hv_eq h_tot h_near0 h_avoid

set_option maxHeartbeats 800000 in
/-- **Smoothing-node bubbling**: if `y0 ∉ NodalSmooth P` and `∃ᶠ k, (B (b k)).1 ≠ 0` in a node
chart `(md, A, B, R₀_init)`, then there exists `S'` with forgetful map `π` such that every
subsequence has concentration `≤ m₀ / 2 + h / 8` at every `p` with `π p = q₀`. -/
theorem exists_bubble_smoothing_node
    (hDM : D.DMCompatible)
    (hReord : ∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n + r)
      Continuous (DM.reorderClass (g := g) (n := n) σ))
    {h : ℝ} (hh : 0 < h)
    {a : ℕ → StableMap J β g n}
    (S₀ : Bubbling.Marked D a)
    {q₀ : PointedClasses g (n + S₀.ℓ)}
    (hq₀ : ENNReal.ofReal h ≤ S₀.concentration q₀)
    (hq₀_lt_top : S₀.concentration q₀ ≠ ⊤)
    (hstab_q₀ : ∀ (ψ : ℕ → ℕ) (hψ : StrictMono ψ),
      (S₀.sub ψ hψ).concentration q₀ = S₀.concentration q₀)
    (P : CurvePatch g (n + S₀.ℓ)) (hP : CurvePatchHolomorphic P)
    (hP_top : patchTopology D.curves P)
    {b0 : P.B} {y0 : P.T} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {b : ℕ → P.B}
    (hy0_fib : P.F.proj y0 = b0) (hy0_tot : P.total y0 = q₀)
    (hstab0 : ∀ γ : P.G, γ • b0 = b0 → γ = 1)
    (hb : Tendsto b atTop (𝓝 b0))
    (hstab_b : ∀ k, ∀ γ : P.G, γ • b k = b k → γ = 1)
    (e : ∀ k, MarkedCurve.Iso (P.obj (b k)).val (S₀.L (φ k)).curve.val)
    {md : ℕ}
    (A : PartialHomeomorph P.T (ℂ × ℂ × (Fin md → ℂ)))
    (B : PartialHomeomorph P.B (ℂ × (Fin md → ℂ)))
    {R₀_init : ℝ} (hR₀_init : 0 < R₀_init)
    (hy0_A : y0 ∈ A.source) (hA0 : A y0 = 0)
    (hAB : Set.MapsTo P.F.proj A.source B.source)
    (hA_hol : ContMDiffOn 𝓘(ℂ, TotalModel g (n + S₀.ℓ)) 𝓘(ℂ, ℂ × ℂ × (Fin md → ℂ)) ω A A.source)
    (hAs_hol : ContMDiffOn 𝓘(ℂ, ℂ × ℂ × (Fin md → ℂ)) 𝓘(ℂ, TotalModel g (n + S₀.ℓ)) ω A.symm A.target)
    (hB_hol : ContMDiffOn 𝓘(ℂ, BaseModel g (n + S₀.ℓ)) 𝓘(ℂ, ℂ × (Fin md → ℂ)) ω B B.source)
    (hBs_hol : ContMDiffOn 𝓘(ℂ, ℂ × (Fin md → ℂ)) 𝓘(ℂ, BaseModel g (n + S₀.ℓ)) ω B.symm B.target)
    (hAid : ∀ y ∈ A.source, B (P.F.proj y) = ((A y).1 * (A y).2.1, (A y).2.2))
    (hAball : ∀ v : ℂ × ℂ × (Fin md → ℂ), ‖v.1‖ < R₀_init → ‖v.2.1‖ < R₀_init → ‖v.2.2‖ < R₀_init → v ∈ A.target)
    (hfreq_nz : ∃ᶠ k in atTop, (B (b k)).1 ≠ 0) :
    ∃ (S' : Bubbling.Marked D a)
      (π : PointedClasses g (n + S'.ℓ) → PointedClasses g (n + S₀.ℓ))
      (φ_sub : ℕ → ℕ) (_ : StrictMono φ_sub),
      ∃ (hidx : S'.idx = S₀.idx ∘ φ_sub),
      (letI := D.curves.points g (n + S'.ℓ); letI := D.curves.points g (n + S₀.ℓ);
        Continuous π) ∧
      (∀ k (x : (a (S'.idx k)).domain.curve.C),
        π (intoUniversal (S'.L k).curve x) =
          intoUniversal (S₀.L (φ_sub k)).curve
            (congrArg (fun i => (a i).domain.curve.C) (congrFun hidx k) ▸ x)) ∧
      (∀ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (p : PointedClasses g (n + S'.ℓ)),
        π p = q₀ →
        (S'.sub ψ hψ).concentration p ≤
          ENNReal.ofReal ((S₀.concentration q₀).toReal / 2 + h / 8)) := by
  classical
  letI : MetricSpace (PointedClasses g (n + S₀.ℓ)) := D.curves.points g (n + S₀.ℓ)
  have hm₀_pos : 0 < (S₀.concentration q₀).toReal := by
    have h1 := ENNReal.toReal_mono hq₀_lt_top hq₀
    rw [ENNReal.toReal_ofReal hh.le] at h1
    exact lt_of_lt_of_le hh h1
  obtain ⟨φ_nz, hφ_nz, hnz⟩ := Filter.extraction_of_frequently_atTop hfreq_nz
  obtain ⟨δ_W, φ_u, hδ_W, hφ_u, hball_upper⟩ :=
    exists_ballEnergy_upper_subseq (S₀.sub (φ ∘ φ_nz) (hφ.comp hφ_nz))
      (by rwa [hstab_q₀ (φ ∘ φ_nz) (hφ.comp hφ_nz)]) (by positivity : (0 : ℝ) < h / 8)
  rw [hstab_q₀ (φ ∘ φ_nz) (hφ.comp hφ_nz)] at hball_upper
  obtain ⟨B_disj, hB_disj_open, hb0_disj, hB_disj⟩ := exists_disjoint_orbit_nhds P hstab0
  let U_δ : Set P.T := P.total ⁻¹' Metric.ball q₀ δ_W
  have hU_δ_open : IsOpen U_δ := Metric.isOpen_ball.preimage hP_top.2.2.1
  have hy0_U_δ : y0 ∈ U_δ := by show P.total y0 ∈ Metric.ball q₀ δ_W; rw [hy0_tot]; exact Metric.mem_ball_self hδ_W
  have hpre_A : IsOpen (A.target ∩ A.symm ⁻¹' U_δ) :=
    A.continuousOn_symm.isOpen_inter_preimage A.open_target hU_δ_open
  have h0_mem : (0 : ℂ × ℂ × (Fin md → ℂ)) ∈ A.target ∩ A.symm ⁻¹' U_δ := by
    refine ⟨hA0 ▸ A.map_source hy0_A, ?_⟩
    show A.symm 0 ∈ U_δ
    rw [← hA0, A.left_inv hy0_A]
    exact hy0_U_δ
  obtain ⟨r_u, hr_u_pos, hr_u_sub⟩ := Metric.isOpen_iff.mp hpre_A 0 h0_mem
  let R₀ : ℝ := min R₀_init (r_u / 2)
  have hR₀_pos : 0 < R₀ := lt_min hR₀_init (half_pos hr_u_pos)
  have hb0_B : b0 ∈ B.source := hy0_fib ▸ hAB hy0_A
  have hB0_eq : B b0 = 0 := by
    have h1 := hAid y0 hy0_A
    rw [hy0_fib, hA0] at h1
    simpa using h1
  let B₁ : Set P.B := B_disj ∩ (B.source ∩
    B ⁻¹' {p : ℂ × (Fin md → ℂ) | ‖p.1‖ < R₀ * R₀ ∧ ‖p.2‖ < R₀})
  have hB₁_open : IsOpen B₁ := by
    have hopen_p : IsOpen {p : ℂ × (Fin md → ℂ) | ‖p.1‖ < R₀ * R₀ ∧ ‖p.2‖ < R₀} :=
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
    exact hB_disj_open.inter (B.continuousOn.isOpen_inter_preimage B.open_source hopen_p)
  have hb0_B₁ : b0 ∈ B₁ := ⟨hb0_disj, hb0_B, by
    show ‖(B b0).1‖ < R₀ * R₀ ∧ ‖(B b0).2‖ < R₀
    rw [hB0_eq]; exact ⟨by simp [mul_pos hR₀_pos hR₀_pos], by simp [hR₀_pos]⟩⟩
  let W : Set P.T := {y ∈ A.source | ‖(A y).1‖ < R₀ ∧ ‖(A y).2.1‖ < R₀ ∧ P.F.proj y ∈ B₁}
  have hW_open : IsOpen W := by
    have hopen_a : IsOpen {v : ℂ × ℂ × (Fin md → ℂ) | ‖v.1‖ < R₀ ∧ ‖v.2.1‖ < R₀} :=
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const)
    have h1 := A.continuousOn.isOpen_inter_preimage A.open_source hopen_a
    convert h1.inter (hB₁_open.preimage P.F.proj_continuous) using 1
    ext y; exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
  have hy0_W : y0 ∈ W := ⟨hy0_A, by rw [hA0]; simpa using hR₀_pos,
    by rw [hA0]; simpa using hR₀_pos, hy0_fib ▸ hb0_B₁⟩
  have hb_u : Tendsto (fun k => b (φ_nz (φ_u k))) atTop (𝓝 b0) :=
    hb.comp (hφ_nz.comp hφ_u).tendsto_atTop
  obtain ⟨N_B, hN_B⟩ := eventually_atTop.mp (hb_u (hB₁_open.mem_nhds hb0_B₁))
  let idx_k : ℕ → ℕ := fun k => φ_nz (φ_u (k + N_B))
  have hidx_k : StrictMono idx_k := (hφ_nz.comp hφ_u).comp (strictMono_id.add_const N_B)
  have hb_in_B₁ : ∀ k, b (idx_k k) ∈ B₁ := fun k => hN_B (k + N_B) (Nat.le_add_left N_B k)
  have ht_ne : ∀ k, (B (b (idx_k k))).1 ≠ 0 := fun k => hnz (φ_u (k + N_B))
  let c_hole : ℕ → ℝ := fun k => ‖(B (b (idx_k k))).1‖
  let D_k : ℕ → Set ℂ := fun k => annulus (c_hole k) R₀
  let Ψ : ℕ → ℂ → P.T := fun k z =>
    A.symm (z, (B (b (idx_k k))).1 / z, (B (b (idx_k k))).2)
  have hA_in_Uδ : ∀ v : ℂ × ℂ × (Fin md → ℂ),
      ‖v.1‖ < R₀ → ‖v.2.1‖ < R₀ → ‖v.2.2‖ < R₀ → v ∈ A.target ∧ A.symm v ∈ U_δ := by
    intro v hv1 hv2 hv3
    have hv_ru : v ∈ Metric.ball (0 : ℂ × ℂ × (Fin md → ℂ)) r_u := by
      rw [Metric.mem_ball, dist_zero_right]
      have hnorm : ‖v‖ = max ‖v.1‖ (max ‖v.2.1‖ ‖v.2.2‖) := by simp [Prod.norm_def]
      rw [hnorm]
      have hRle : R₀ ≤ r_u / 2 := min_le_right _ _
      exact max_lt (hv1.trans_le (by linarith)) (max_lt (hv2.trans_le (by linarith)) (hv3.trans_le (by linarith)))
    exact hr_u_sub hv_ru
  have hΨ_targ : ∀ k, ∀ z ∈ D_k k,
      (z, (B (b (idx_k k))).1 / z, (B (b (idx_k k))).2) ∈ A.target ∧ Ψ k z ∈ U_δ := by
    intro k z hz
    have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt (div_nonneg (norm_nonneg _) hR₀_pos.le) hz.1
    have hdiv_lt : ‖(B (b (idx_k k))).1 / z‖ < R₀ := by
      rw [norm_div, div_lt_iff₀ hz_pos]
      have h1 := (div_lt_iff₀ hR₀_pos).mp hz.1
      linarith
    exact hA_in_Uδ _ hz.2 hdiv_lt (hb_in_B₁ k).2.2.2
  have hΨ_prop : ∀ k, ∀ z ∈ D_k k,
      P.F.proj (Ψ k z) = b (idx_k k) ∧ Ψ k z ∈ NodalSmooth P ∧ Ψ k z ∈ W ∧ (A (Ψ k z)).1 = z := by
    intro k z hz
    have htg := hΨ_targ k z hz
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (div_nonneg (norm_nonneg _) hR₀_pos.le) hz.1)
    have hproj : P.F.proj (Ψ k z) = b (idx_k k) := by
      apply B.injOn (hAB (A.map_target htg.1)) (hb_in_B₁ k).2.1
      rw [hAid (Ψ k z) (A.map_target htg.1), A.right_inv htg.1]
      exact Prod.ext (mul_div_cancel₀ _ hz_ne) rfl
    have hsm : Ψ k z ∈ NodalSmooth P :=
      mem_smooth_of_node P A B hAB hAs_hol hB_hol hBs_hol hAid htg.1 (Or.inl hz_ne)
    have hdiv_lt : ‖(B (b (idx_k k))).1 / z‖ < R₀ := by
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
      rw [norm_div, div_lt_iff₀ hz_pos]
      have h1 := (div_lt_iff₀ hR₀_pos).mp hz.1
      linarith
    have hmemW : Ψ k z ∈ W := by
      refine ⟨A.map_target htg.1, ?_, ?_, hproj.symm ▸ hb_in_B₁ k⟩
      · rw [A.right_inv htg.1]; exact hz.2
      · rw [A.right_inv htg.1]; exact hdiv_lt
    have hτ : (A (Ψ k z)).1 = z := by rw [A.right_inv htg.1]
    exact ⟨hproj, hsm, hmemW, hτ⟩
  have hΨ_hol : ∀ k, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g (n + S₀.ℓ)) ω (Ψ k) (D_k k) := by
    intro k z hz
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (div_nonneg (norm_nonneg _) hR₀_pos.le) hz.1)
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ × (Fin md → ℂ)) ω
        (fun w : ℂ => (w, (B (b (idx_k k))).1 / w, (B (b (idx_k k))).2)) z :=
      (analyticAt_id.prod ((analyticAt_const.div analyticAt_id hz_ne).prod analyticAt_const)).contDiffAt.contMDiffAt
    have h2 := hAs_hol.contMDiffAt (A.open_target.mem_nhds (hΨ_targ k z hz).1)
    exact (h2.comp z h1).contMDiffWithinAt
  have hΨ_inj : ∀ k, Set.InjOn (Ψ k) (D_k k) := by
    intro k z₁ hz₁ z₂ hz₂ heq
    exact congrArg Prod.fst (A.symm.injOn (hΨ_targ k z₁ hz₁).1 (hΨ_targ k z₂ hz₂).1 heq)
  have hΨ_surj : ∀ k, ∀ y ∈ W, P.F.proj y = b (idx_k k) → y ∈ Ψ k '' D_k k := by
    intro k y hyW hyproj
    have hid_y := hAid y hyW.1
    rw [hyproj] at hid_y
    have hprod : (A y).1 * (A y).2.1 = (B (b (idx_k k))).1 := (congrArg Prod.fst hid_y).symm
    have hs_eq : (A y).2.2 = (B (b (idx_k k))).2 := (congrArg Prod.snd hid_y).symm
    have ha_ne : (A y).1 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hprod; exact ht_ne k hprod.symm
    have ha_mem : (A y).1 ∈ D_k k := by
      refine ⟨?_, hyW.2.1⟩
      rw [div_lt_iff₀ hR₀_pos]
      have hnp : c_hole k = ‖(A y).1‖ * ‖(A y).2.1‖ := by
        show ‖(B (b (idx_k k))).1‖ = _; rw [← hprod, norm_mul]
      rw [hnp]
      have ha_pos : 0 < ‖(A y).1‖ := norm_pos_iff.mpr ha_ne
      nlinarith [hyW.2.2.1]
    refine ⟨(A y).1, ha_mem, ?_⟩
    have hb_eq : (A y).2.1 = (B (b (idx_k k))).1 / (A y).1 := by
      rw [← hprod, mul_div_cancel_left₀ _ ha_ne]
    show A.symm ((A y).1, (B (b (idx_k k))).1 / (A y).1, (B (b (idx_k k))).2) = y
    rw [← hb_eq, ← hs_eq]
    exact A.left_inv hyW.1
  have hz0_mem : (((c_hole 0 / R₀ + R₀) / 2 : ℝ) : ℂ) ∈ D_k 0 := by
    have hc_lt : c_hole 0 / R₀ < R₀ := by
      rw [div_lt_iff₀ hR₀_pos]
      exact (hb_in_B₁ 0).2.2.1
    have hnn : 0 ≤ (c_hole 0 / R₀ + R₀) / 2 := by positivity
    refine ⟨?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_of_nonneg hnn]; linarith
    · rw [Complex.norm_real, Real.norm_of_nonneg hnn]; linarith
  let x_def : X := (a (S₀.idx (φ (idx_k 0)))).u
    ((e (idx_k 0)).hom ((P.realise (b (idx_k 0))).symm
      ⟨Ψ 0 (((c_hole 0 / R₀ + R₀) / 2 : ℝ) : ℂ), (hΨ_prop 0 _ hz0_mem).1⟩))
  let v : ℕ → ℂ → X := fun k z =>
    if hz : z ∈ D_k k then
      (a (S₀.idx (φ (idx_k k)))).u
        ((e (idx_k k)).hom ((P.realise (b (idx_k k))).symm ⟨Ψ k z, (hΨ_prop k z hz).1⟩))
    else x_def
  have hv_eq : ∀ k, ∀ z ∈ D_k k, ∀ h : P.F.proj (Ψ k z) = b (idx_k k),
      v k z = (a (S₀.idx (φ (idx_k k)))).u
        ((e (idx_k k)).hom ((P.realise (b (idx_k k))).symm ⟨Ψ k z, h⟩)) := by
    intro k z hz h; simp only [v, dif_pos hz]
  have h_tot : ∀ᶠ k in atTop,
      localEnergyMeasure (J := J) (v k) (D_k k) Set.univ ≤
        ENNReal.ofReal ((S₀.concentration q₀).toReal + h / 8) := by
    refine Eventually.of_forall fun k => ?_
    rw [localEnergyMeasure_univ (v k) (isOpen_annulus (c_hole k) R₀).measurableSet]
    have hdeq := disc_energy_eq (J := J) (S₀.L (φ (idx_k k))) P hP (b (idx_k k))
      (hstab_b (idx_k k)) (e (idx_k k)) (Ψ k) (D_k k) (isOpen_annulus (c_hole k) R₀)
      (hΨ_hol k) (hΨ_inj k) (fun z hz => ⟨(hΨ_prop k z hz).1, (hΨ_prop k z hz).2.1⟩)
      (v k) (hv_eq k)
    rw [hdeq.2]
    refine (surfaceEnergy_mono J _ _ ?_).trans (hball_upper (k + N_B))
    rintro w ⟨z, hz, hwt⟩
    show dist (intoUniversal (S₀.L (φ (idx_k k))).curve
      ((a (S₀.idx (φ (idx_k k)))).domain.curve.ν w)) q₀ < δ_W
    rw [hwt]
    exact (hΨ_targ k z hz).2
  have h_near0 : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ k in atTop,
      ENNReal.ofReal ((S₀.concentration q₀).toReal - h / 8) ≤
        localEnergyMeasure (J := J) (v k) (D_k k) (Metric.ball 0 ρ) := by
    intro ρ hρ
    let U_ρ : Set P.T := {y ∈ W | ‖(A y).1‖ < ρ}
    have hU_ρ_open : IsOpen U_ρ := by
      have h1 := A.continuousOn.isOpen_inter_preimage A.open_source
        (isOpen_lt (continuous_norm.comp continuous_fst) (continuous_const (y := ρ)))
      convert hW_open.inter h1 using 1
      ext y; exact ⟨fun h => ⟨h.1, h.1.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    have hy0_U_ρ : y0 ∈ U_ρ := ⟨hy0_W, by rw [hA0]; simpa using hρ⟩
    have hev := eventually_energy_ge_of_open_nhds S₀ hstab_q₀ hq₀_lt_top hP_top.2.2.2.1 hy0_tot
      (hφ.comp hidx_k) hU_ρ_open hy0_U_ρ (by positivity : (0 : ℝ) < h / 8) hm₀_pos
    filter_upwards [hev] with k hk
    rw [localEnergyMeasure_apply (v k) (isOpen_annulus (c_hole k) R₀).measurableSet]
    have hU_open_c : IsOpen (Metric.ball (0 : ℂ) ρ ∩ D_k k) :=
      Metric.isOpen_ball.inter (isOpen_annulus (c_hole k) R₀)
    have hdeq := disc_energy_eq (J := J) (S₀.L (φ (idx_k k))) P hP (b (idx_k k))
      (hstab_b (idx_k k)) (e (idx_k k)) (Ψ k) (Metric.ball 0 ρ ∩ D_k k) hU_open_c
      ((hΨ_hol k).mono Set.inter_subset_right) ((hΨ_inj k).mono Set.inter_subset_right)
      (fun z hz => ⟨(hΨ_prop k z hz.2).1, (hΨ_prop k z hz.2).2.1⟩)
      (v k) (fun z hz h => hv_eq k z hz.2 h)
    rw [hdeq.2]
    refine hk.trans (surfaceEnergy_mono J _ _ ?_)
    rintro w ⟨y, hyU, htot_eq⟩
    have hproj_eq : P.F.proj y = b (idx_k k) :=
      proj_eq_of_total_eq_intoUniversal (D := D) (S₀.L (φ (idx_k k))) P hP_top hB_disj
        (hb_in_B₁ k).1 (e (idx_k k)) hyU.1.2.2.2.1 htot_eq
    obtain ⟨z, hzD, hΨz⟩ := hΨ_surj k y hyU.1 hproj_eq
    have hz_eq : z = (A y).1 := by rw [← hΨz, (hΨ_prop k z hzD).2.2.2]
    refine ⟨z, ⟨?_, hzD⟩, by rw [hΨz, htot_eq]; rfl⟩
    rw [Metric.mem_ball, dist_zero_right, hz_eq]
    exact hyU.2
  have h_avoid : ∀ᶠ k in atTop,
      localEnergyMeasure (J := J) (v k) (D_k k)
        (Metric.closedBall 0 (40 * (c_hole k / R₀))) ≤ ENNReal.ofReal (h / 4) := by
    have hm₀_ge : h ≤ (S₀.concentration q₀).toReal := by
      have h1 := ENNReal.toReal_mono hq₀_lt_top hq₀
      rwa [ENNReal.toReal_ofReal hh.le] at h1
    let U_in : Set P.T := {y ∈ W | ‖(A y).2.1‖ < R₀ / 40}
    have hU_in_open : IsOpen U_in := by
      have h1 := A.continuousOn.isOpen_inter_preimage A.open_source
        (isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd))
          (continuous_const (y := R₀ / 40)))
      convert hW_open.inter h1 using 1
      ext y; exact ⟨fun h => ⟨h.1, h.1.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    have hy0_U_in : y0 ∈ U_in := ⟨hy0_W, by rw [hA0]; simpa using (by positivity : (0 : ℝ) < R₀ / 40)⟩
    have hev_in := eventually_energy_ge_of_open_nhds S₀ hstab_q₀ hq₀_lt_top hP_top.2.2.2.1 hy0_tot
      (hφ.comp hidx_k) hU_in_open hy0_U_in (by positivity : (0 : ℝ) < h / 8) hm₀_pos
    filter_upwards [hev_in, h_tot] with k hk_in hk_tot
    set cb : Set ℂ := Metric.closedBall (0 : ℂ) (40 * (c_hole k / R₀))
    have hcompl_open : IsOpen (cbᶜ ∩ D_k k) :=
      Metric.isClosed_ball.isOpen_compl.inter (isOpen_annulus (c_hole k) R₀)
    have hdeq := disc_energy_eq (J := J) (S₀.L (φ (idx_k k))) P hP (b (idx_k k))
      (hstab_b (idx_k k)) (e (idx_k k)) (Ψ k) (cbᶜ ∩ D_k k) hcompl_open
      ((hΨ_hol k).mono Set.inter_subset_right) ((hΨ_inj k).mono Set.inter_subset_right)
      (fun z hz => ⟨(hΨ_prop k z hz.2).1, (hΨ_prop k z hz.2).2.1⟩)
      (v k) (fun z hz h => hv_eq k z hz.2 h)
    have hcompl_ge : ENNReal.ofReal ((S₀.concentration q₀).toReal - h / 8) ≤
        localEnergyMeasure (J := J) (v k) (D_k k) cbᶜ := by
      rw [localEnergyMeasure_apply (v k) (isOpen_annulus (c_hole k) R₀).measurableSet, hdeq.2]
      refine hk_in.trans (surfaceEnergy_mono J _ _ ?_)
      rintro w ⟨y, hyU, htot_eq⟩
      have hproj_eq : P.F.proj y = b (idx_k k) :=
        proj_eq_of_total_eq_intoUniversal (D := D) (S₀.L (φ (idx_k k))) P hP_top hB_disj
          (hb_in_B₁ k).1 (e (idx_k k)) hyU.1.2.2.2.1 htot_eq
      obtain ⟨z, hzD, hΨz⟩ := hΨ_surj k y hyU.1 hproj_eq
      refine ⟨z, ⟨?_, hzD⟩, by rw [hΨz, htot_eq]; rfl⟩
      show z ∉ Metric.closedBall (0 : ℂ) (40 * (c_hole k / R₀))
      rw [Metric.mem_closedBall, dist_zero_right, not_le]
      have hAy2 : (A y).2.1 = (B (b (idx_k k))).1 / z := by
        rw [← hΨz, A.right_inv (hΨ_targ k z hzD).1]
      have hdiv_lt : c_hole k / ‖z‖ < R₀ / 40 := by
        have h1 : ‖(B (b (idx_k k))).1 / z‖ < R₀ / 40 := hAy2 ▸ hyU.2
        rwa [norm_div] at h1
      have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt (div_nonneg (norm_nonneg _) hR₀_pos.le) hzD.1
      rw [div_lt_iff₀ hz_pos] at hdiv_lt
      have h40 : 40 * c_hole k < R₀ * ‖z‖ := by linarith
      rw [mul_div_assoc', div_lt_iff₀ hR₀_pos]
      linarith
    have hsum : localEnergyMeasure (J := J) (v k) (D_k k) cb +
        localEnergyMeasure (J := J) (v k) (D_k k) cbᶜ ≤
        ENNReal.ofReal ((S₀.concentration q₀).toReal + h / 8) := by
      rw [← measure_union disjoint_compl_right Metric.isClosed_ball.measurableSet.compl,
        Set.union_compl_self]
      exact hk_tot
    have hsum' : localEnergyMeasure (J := J) (v k) (D_k k) cb +
        ENNReal.ofReal ((S₀.concentration q₀).toReal - h / 8) ≤
        ENNReal.ofReal ((S₀.concentration q₀).toReal + h / 8) :=
      (add_le_add_left hcompl_ge _).trans hsum
    have heq : ENNReal.ofReal ((S₀.concentration q₀).toReal + h / 8) =
        ENNReal.ofReal (h / 4) + ENNReal.ofReal ((S₀.concentration q₀).toReal - h / 8) := by
      rw [← ENNReal.ofReal_add (by positivity) (by linarith)]
      congr 1; ring
    rw [heq] at hsum'
    exact WithTop.le_of_add_le_add_right ENNReal.ofReal_ne_top hsum'
  have hτ_hol : ContMDiffOn 𝓘(ℂ, TotalModel g (n + S₀.ℓ)) 𝓘(ℂ, ℂ) ω (fun y => (A y).1) W := by
    have hfst : ContMDiff 𝓘(ℂ, ℂ × ℂ × (Fin md → ℂ)) 𝓘(ℂ, ℂ) ω Prod.fst :=
      contDiff_fst.contMDiff
    exact hfst.comp_contMDiffOn (hA_hol.mono fun y hy => hy.1)
  exact exists_bubble_single_chart hDM hReord hh S₀ hq₀ hq₀_lt_top P hP hP_top
    (hφ.comp hidx_k) hy0_fib hy0_tot hstab0 (hb.comp hidx_k.tendsto_atTop)
    (fun k => hstab_b (idx_k k)) (fun k => e (idx_k k))
    hW_open hy0_W hτ_hol hR₀_pos (fun k => norm_nonneg _)
    (fun k => isOpen_annulus (c_hole k) R₀) (fun _ => Subset.rfl)
    hΨ_hol hΨ_inj hΨ_prop hΨ_surj hv_eq h_tot h_near0 h_avoid

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.BubbleSingle
end
