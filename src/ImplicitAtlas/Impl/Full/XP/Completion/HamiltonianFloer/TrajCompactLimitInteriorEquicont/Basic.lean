import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquicont.LocalLimit

/-!
# Extraction of the continuous interior limit map `FloerInteriorC0Limit`

Uses Cantor diagonalization on a countable dense subset of `⋃ i, Dom.tree.puncturedNorm i`
together with `interior_equicont` to extract a strictly monotone subsequence `ψ₃` and a
continuous limit map `map` on `Dom.tree` satisfying `map_cont`, `map_node`, and `value_tendsto`,
proving `TrajCompactLimitInteriorEquicontStep`.
-/

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1200000

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquicont.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitInteriorSplit
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquicont

section TopologyHelpers

private lemma firstCountable_of_normed (H : Type*) [NormedAddCommGroup H] :
    FirstCountableTopology H := inferInstance

private lemma exists_open_closure_subset {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {x : X} {U : Set X} (hUo : IsOpen U) (hxU : x ∈ U) :
    ∃ A : Set X, x ∈ A ∧ IsOpen A ∧ closure A ⊆ U := by
  obtain ⟨A, B, hAo, hBo, hxA, hUcB, hAB⟩ :=
    normal_separation isClosed_singleton hUo.isClosed_compl
      (Set.disjoint_singleton_left.2 (fun h => h hxU))
  refine ⟨A, hxA rfl, hAo, ?_⟩
  intro y hy
  by_contra hyU
  obtain ⟨z, hzB, hzA⟩ := mem_closure_iff.1 hy B hBo (hUcB hyU)
  exact Set.disjoint_left.1 hAB hzA hzB

/-- In a compact Hausdorff space, if two points `P₁, P₂` can both be paired with some `y` in the
closure of every open neighborhood of the diagonal, then `P₁ = P₂`. -/
private theorem eq_of_mem_closure_sep {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {P₁ P₂ : X}
    (h : ∀ U : Set (X × X), IsOpen U → Set.diagonal X ⊆ U →
      ∃ y : X, (P₁, y) ∈ closure U ∧ (P₂, y) ∈ closure U) :
    P₁ = P₂ := by
  by_contra hne
  obtain ⟨U₀, V₀, hU₀, hV₀, hP₁U₀, hP₂V₀, hUV₀⟩ := t2_separation hne
  obtain ⟨A, hA_mem, hAo, hAcl⟩ := exists_open_closure_subset hU₀ hP₁U₀
  obtain ⟨B, hB_mem, hBo, hBcl⟩ := exists_open_closure_subset hV₀ hP₂V₀
  obtain ⟨A', hA'_mem, hA'o, hA'cl⟩ := exists_open_closure_subset hAo hA_mem
  obtain ⟨B', hB'_mem, hB'o, hB'cl⟩ := exists_open_closure_subset hBo hB_mem
  set U₁ : Set (X × X) := (A ×ˢ A) ∪ ((closure A')ᶜ ×ˢ (closure A')ᶜ)
  set U₂ : Set (X × X) := (B ×ˢ B) ∪ ((closure B')ᶜ ×ˢ (closure B')ᶜ)
  set U : Set (X × X) := U₁ ∩ U₂
  have hUo : IsOpen U :=
    ((hAo.prod hAo).union (isClosed_closure.isOpen_compl.prod isClosed_closure.isOpen_compl)).inter
      ((hBo.prod hBo).union (isClosed_closure.isOpen_compl.prod isClosed_closure.isOpen_compl))
  have hUdiag : Set.diagonal X ⊆ U := by
    rintro ⟨x, y⟩ (hxy : x = y)
    subst hxy
    refine ⟨?_, ?_⟩
    · by_cases hx : x ∈ closure A'
      · exact Or.inl ⟨hA'cl hx, hA'cl hx⟩
      · exact Or.inr ⟨hx, hx⟩
    · by_cases hx : x ∈ closure B'
      · exact Or.inl ⟨hB'cl hx, hB'cl hx⟩
      · exact Or.inr ⟨hx, hx⟩
  obtain ⟨y, hy1, hy2⟩ := h U hUo hUdiag
  have hyA : y ∈ closure A := by
    rw [mem_closure_iff]
    intro W hWo hyW
    obtain ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, hUmem⟩ :=
      mem_closure_iff.1 hy1 (A' ×ˢ W) (hA'o.prod hWo) ⟨hA'_mem, hyW⟩
    rcases hUmem.1 with ⟨_, hx₂A⟩ | ⟨hx₁c, _⟩
    · exact ⟨x₂, hx₂, hx₂A⟩
    · exact absurd (subset_closure hx₁) hx₁c
  have hyB : y ∈ closure B := by
    rw [mem_closure_iff]
    intro W hWo hyW
    obtain ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, hUmem⟩ :=
      mem_closure_iff.1 hy2 (B' ×ˢ W) (hB'o.prod hWo) ⟨hB'_mem, hyW⟩
    rcases hUmem.2 with ⟨_, hx₂B⟩ | ⟨hx₁c, _⟩
    · exact ⟨x₂, hx₂, hx₂B⟩
    · exact absurd (subset_closure hx₁) hx₁c
  exact Set.disjoint_left.1 hUV₀ (hAcl hyA) (hBcl hyB)

/-- Cantor diagonalization in a compact first-countable space. -/
private theorem cantor_diagonal {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [FirstCountableTopology X] (f : ℕ → ℕ → X) :
    ∃ (ψ : ℕ → ℕ) (y : ℕ → X), StrictMono ψ ∧
      ∀ n, Tendsto (fun m => f n (ψ m)) atTop (𝓝 (y n)) := by
  classical
  -- Build a nested family of strictly monotone subsequences `seq n` converging at row `n`
  have step_ex : ∀ (n : ℕ) (φ : ℕ → ℕ), StrictMono φ →
      ∃ (sub : ℕ → ℕ) (yn : X), StrictMono sub ∧
        Tendsto (fun m => f n (φ (sub m))) atTop (𝓝 yn) := by
    intro n φ _
    obtain ⟨yn, -, sub, hsub, hlim⟩ :=
      (isCompact_univ (X := X)).tendsto_subseq (x := fun m => f n (φ m)) (fun _ => Set.mem_univ _)
    exact ⟨sub, yn, hsub, hlim⟩
  let build : ℕ → {p : (ℕ → ℕ) × X // StrictMono p.1} :=
    Nat.rec
      (let h := step_ex 0 id strictMono_id
       ⟨(h.choose, h.choose_spec.choose), h.choose_spec.choose_spec.1⟩)
      (fun n prev =>
        let h := step_ex (n + 1) prev.1.1 prev.2
        ⟨(prev.1.1 ∘ h.choose, h.choose_spec.choose), prev.2.comp h.choose_spec.choose_spec.1⟩)
  let seq : ℕ → ℕ → ℕ := fun n => (build n).1.1
  let y : ℕ → X := fun n => (build n).1.2
  have hseq_mono : ∀ n, StrictMono (seq n) := fun n => (build n).2
  have hseq_conv : ∀ n, Tendsto (fun m => f n (seq n m)) atTop (𝓝 (y n)) := by
    intro n
    cases n with
    | zero => exact (step_ex 0 id strictMono_id).choose_spec.choose_spec.2
    | succ n =>
      exact (step_ex (n + 1) (build n).1.1 (build n).2).choose_spec.choose_spec.2
  have hseq_step : ∀ n, ∃ sub : ℕ → ℕ, StrictMono sub ∧ seq (n + 1) = seq n ∘ sub := by
    intro n
    let h := step_ex (n + 1) (build n).1.1 (build n).2
    exact ⟨h.choose, h.choose_spec.choose_spec.1, rfl⟩
  have hseq_factor : ∀ n d, ∃ sub : ℕ → ℕ, StrictMono sub ∧ seq (n + d) = seq n ∘ sub := by
    intro n d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨sub1, hsub1, heq1⟩ := ih
      obtain ⟨sub2, hsub2, heq2⟩ := hseq_step (n + d)
      refine ⟨sub1 ∘ sub2, hsub1.comp hsub2, ?_⟩
      rw [show n + (d + 1) = (n + d) + 1 from rfl, heq2, heq1]
      rfl
  let ψ : ℕ → ℕ := fun m => seq m m
  have hψ_mono : StrictMono ψ := by
    refine strictMono_nat_of_lt_succ fun m => ?_
    obtain ⟨sub, hsub, heq⟩ := hseq_step m
    change seq m m < seq (m + 1) (m + 1)
    rw [heq, Function.comp_apply]
    exact hseq_mono m (lt_of_le_of_lt (hsub.id_le m) (hsub (Nat.lt_succ_self m)))
  refine ⟨ψ, y, hψ_mono, fun n => ?_⟩
  -- For every `m ≥ n`, `ψ m = seq n (tail m)` with `tail m ≥ m`
  have htail : ∀ m, n ≤ m → ∃ k, m ≤ k ∧ ψ m = seq n k := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨sub, hsub, heq⟩ := hseq_factor n d
    refine ⟨sub (n + d), hsub.id_le (n + d), ?_⟩
    change seq (n + d) (n + d) = seq n (sub (n + d))
    rw [heq, Function.comp_apply]
  let tail : ℕ → ℕ := fun m => if h : n ≤ m then (htail m h).choose else 0
  have htail_top : Tendsto tail atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨max n b, fun m hm => ?_⟩
    have hn : n ≤ m := le_trans (le_max_left _ _) hm
    have hb : b ≤ m := le_trans (le_max_right _ _) hm
    change b ≤ (if h : n ≤ m then (htail m h).choose else 0)
    rw [dif_pos hn]
    exact hb.trans (htail m hn).choose_spec.1
  refine ((hseq_conv n).comp htail_top).congr' ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  simp only [Function.comp_apply, tail, dif_pos hm]
  exact congrArg (f n) (htail m hm).choose_spec.2.symm

/-- Existence of a countable dense subset of `AN.RiemannSphere`. -/
private theorem exists_countable_dense_riemannSphere :
    ∃ s : Set AN.RiemannSphere, s.Countable ∧ Dense s := by
  set s₀ : Set ℂ := Set.range (fun p : ℚ × ℚ => ((p.1 : ℝ) : ℂ) + ((p.2 : ℝ) : ℂ) * Complex.I)
  have hs₀c : s₀.Countable := Set.countable_range _
  have hs₀d : Dense s₀ := by
    rw [dense_iff_inter_open]
    intro U hUo ⟨z, hzU⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUo z hzU
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show z.re - ε / 2 < z.re + ε / 2 by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show z.im - ε / 2 < z.im + ε / 2 by linarith)
    set w : ℂ := ((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I
    refine ⟨w, hball ?_, ⟨(a, b), rfl⟩⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : w - z = (((a : ℝ) - z.re : ℝ) : ℂ) + (((b : ℝ) - z.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [w]
    rw [hdiff]
    calc ‖(((a : ℝ) - z.re : ℝ) : ℂ) + (((b : ℝ) - z.im : ℝ) : ℂ) * Complex.I‖
        ≤ ‖(((a : ℝ) - z.re : ℝ) : ℂ)‖ + ‖(((b : ℝ) - z.im : ℝ) : ℂ) * Complex.I‖ :=
          norm_add_le _ _
      _ = |(a : ℝ) - z.re| + |(b : ℝ) - z.im| := by
          rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ < ε / 2 + ε / 2 := add_lt_add (abs_lt.2 ⟨by linarith, by linarith⟩)
          (abs_lt.2 ⟨by linarith, by linarith⟩)
      _ = ε := add_halves ε
  refine ⟨(OnePoint.some : ℂ → AN.RiemannSphere) '' s₀, hs₀c.image _, ?_⟩
  have hopen : DenseRange (OnePoint.some : ℂ → AN.RiemannSphere) := by
    intro x
    induction x using OnePoint.rec with
    | coe z => exact subset_closure ⟨z, rfl⟩
    | infty =>
      rw [mem_closure_iff]
      intro U hUo hinf
      set e := chartAt ℂ (OnePoint.infty : AN.RiemannSphere)
      have hV : IsOpen (e.target ∩ e.symm ⁻¹' U) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target hUo
      have h0 : e OnePoint.infty ∈ e.target ∩ e.symm ⁻¹' U :=
        ⟨e.map_source (mem_chart_source ℂ _), by simp [e.left_inv (mem_chart_source ℂ _), hinf]⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV _ h0
      set w : ℂ := e OnePoint.infty + ((ε / 2 : ℝ) : ℂ)
      have hw : w ∈ e.target ∩ e.symm ⁻¹' U := hball (by
        rw [Metric.mem_ball, dist_eq_norm]
        simp [w, abs_of_pos hε, half_lt_self hε])
      have hne : e.symm w ≠ OnePoint.infty := by
        intro heq
        have hw0 : w = e OnePoint.infty := by
          have := congrArg e heq
          rwa [e.right_inv hw.1] at this
        have : ((ε / 2 : ℝ) : ℂ) = 0 := by
          have := sub_eq_zero.mpr hw0
          simpa [w] using this
        have : (ε / 2 : ℝ) = 0 := by exact_mod_cast this
        linarith
      cases hval : e.symm w with
      | infty => exact absurd hval hne
      | coe z => exact ⟨OnePoint.some z, hval ▸ hw.2, z, rfl⟩
  exact hopen.dense_image OnePoint.continuous_coe hs₀d

end TopologyHelpers

theorem proved : TrajCompactLimitInteriorEquicontStep := by
  intro C A dm hcf E _ _ _ X _ _ M n σ γm γp D hDC _ _ x S hNC Dom ML GT
  haveI : FirstCountableTopology E := firstCountable_of_normed E
  haveI : FirstCountableTopology ℂ := firstCountable_of_normed ℂ
  haveI : FirstCountableTopology X := firstCountable_of_charts E
  haveI : FirstCountableTopology AN.RiemannSphere := firstCountable_of_charts ℂ
  classical
  letI := D.curves.points 0 (2 + S.r)
  haveI := M.compact
  haveI := M.hausdorff
  have hcfD : GW.ContinuousFibres D.curves := hDC ▸ hcf
  -- Step 1: Construct a countable dense sequence `d : ℕ → Dom.tree.Preimage` in `⋃ i, puncturedNorm i`
  obtain ⟨s_sph, hs_cnt, hs_dense⟩ := exists_countable_dense_riemannSphere
  set D_set : Set Dom.tree.Preimage :=
    {q | q.2 ∈ AN.cylinderDomain Dom.tree.main Dom.tree.negEnd Dom.tree.posEnd
          (Dom.tree.pieceOf q.1) q.1 ∧ q.2 ∈ s_sph} with hDset
  have hD_cnt : D_set.Countable := by
    have hsub : D_set ⊆ (Set.univ : Set Dom.tree.Branch) ×ˢ s_sph := fun q hq => ⟨trivial, hq.2⟩
    exact ((Set.to_countable _).prod hs_cnt).mono hsub
  have hdom_open : ∀ (i : Fin Dom.k) (c : Dom.tree.Branch),
      IsOpen (AN.cylinderDomain Dom.tree.main Dom.tree.negEnd Dom.tree.posEnd i c) := by
    intro i c
    unfold AN.cylinderDomain
    split_ifs
    · exact (isClosed_singleton.union isClosed_singleton).isOpen_compl
    · exact isOpen_univ
  have hD_dense : ∀ (i : Fin Dom.k) (q₀ : Dom.tree.Preimage), q₀ ∈ Dom.tree.puncturedNorm i →
      ∀ δ : ℝ, 0 < δ → ∃ q ∈ D_set, dist (Dom.L_lim.point q) (Dom.L_lim.point q₀) < δ := by
    intro i q₀ hq₀ δ hδ
    have hpiece : Dom.tree.pieceOf q₀.1 = i := hq₀.1
    have hq₀_dom : q₀.2 ∈ AN.cylinderDomain Dom.tree.main Dom.tree.negEnd Dom.tree.posEnd i q₀.1 :=
      (Dom.tree.mem_cylinderDomain_iff i q₀.1 hpiece q₀.2).mpr hq₀
    have hcont : Continuous (fun y : AN.RiemannSphere => Dom.L_lim.point (q₀.1, y)) :=
      (continuous_floerAuxMarks_point hcfD Dom.L_lim).comp (continuous_const.prod_mk continuous_id)
    set W : Set AN.RiemannSphere :=
      AN.cylinderDomain Dom.tree.main Dom.tree.negEnd Dom.tree.posEnd i q₀.1 ∩
        (fun y => Dom.L_lim.point (q₀.1, y)) ⁻¹' Metric.ball (Dom.L_lim.point q₀) δ
    have hWo : IsOpen W :=
      (hdom_open i q₀.1).inter (Metric.isOpen_ball.preimage hcont)
    have hWmem : q₀.2 ∈ W := ⟨hq₀_dom, Metric.mem_ball_self hδ⟩
    obtain ⟨y, hyW, hys⟩ := hs_dense.inter_open_nonempty W hWo ⟨q₀.2, hWmem⟩
    exact ⟨(q₀.1, y), ⟨by simpa [hpiece] using hyW.1, hys⟩, hyW.2⟩
  have hD_ne : D_set.Nonempty := by
    let i₀ : Fin Dom.k := ⟨0, by have := Dom.tree.one_le; omega⟩
    have hne : (AN.cylinderDomain Dom.tree.main Dom.tree.negEnd Dom.tree.posEnd
        i₀ (Dom.tree.main i₀)).Nonempty := by
      unfold AN.cylinderDomain
      rw [if_pos rfl]
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
      have hfin : (Set.univ : Set AN.RiemannSphere).Finite := by
        rw [← hemp]
        exact (Set.finite_singleton _).union (Set.finite_singleton _)
      have hfinC : (Set.univ : Set ℂ).Finite := by
        have hinj : Function.Injective (OnePoint.some : ℂ → AN.RiemannSphere) :=
          OnePoint.coe_injective
        exact hfin.preimage hinj.injOn
      exact Set.infinite_univ hfinC
    obtain ⟨y₀, hy₀⟩ := hne
    have hq₀ : (Dom.tree.main i₀, y₀) ∈ Dom.tree.puncturedNorm i₀ :=
      (Dom.tree.mem_cylinderDomain_iff i₀ (Dom.tree.main i₀) (Dom.tree.main_piece i₀) y₀).mp hy₀
    obtain ⟨q, hqD, -⟩ := hD_dense i₀ (Dom.tree.main i₀, y₀) hq₀ 1 one_pos
    exact ⟨q, hqD⟩
  obtain ⟨d, hd_range⟩ := hD_cnt.exists_eq_range hD_ne
  have hd_mem : ∀ r : ℕ, d r ∈ D_set := fun r => hd_range ▸ Set.mem_range_self r
  have hd_punc : ∀ r : ℕ, d r ∈ Dom.tree.puncturedNorm (Dom.tree.pieceOf (d r).1) := fun r =>
    (Dom.tree.mem_cylinderDomain_iff (Dom.tree.pieceOf (d r).1) (d r).1 rfl (d r).2).mp (hd_mem r).1
  -- Step 2: For each `r`, pick an approximating sequence `q_d r` along `ML.seq`, and diagonalize
  have hqd_ex : ∀ r : ℕ,
      ∃ q : ∀ m : ℕ, (S.rep (ML.seq m)).1.2.tree.Preimage,
        (∀ m, (q m).2 ∈ AN.cylinderDomain (S.rep (ML.seq m)).1.2.tree.main
          (S.rep (ML.seq m)).1.2.tree.negEnd (S.rep (ML.seq m)).1.2.tree.posEnd
          ((S.rep (ML.seq m)).1.2.tree.pieceOf (q m).1) (q m).1) ∧
        Tendsto (fun m => (S.L (ML.seq m)).point (q m)) atTop (𝓝 (Dom.L_lim.point (d r))) :=
    fun r => Dom.exists_approx_of_subseq ML.ψ₂_mono.tendsto_atTop
      (Dom.tree.pieceOf (d r).1) (d r) (hd_punc r)
  choose q_d hqd_dom hqd_tend using hqd_ex
  obtain ⟨ψ₃, y_d, hψ₃_mono, hy_d_conv⟩ :=
    cantor_diagonal (fun r m => (S.rep (ML.seq m)).1.2.building.value (q_d r m))
  -- Step 3: For every punctured point `q₀`, prove unique limit convergence along `ψ₃`
  have hex_lim : ∀ (i : Fin Dom.k) (q₀ : Dom.tree.Preimage), q₀ ∈ Dom.tree.puncturedNorm i →
      ∃ y₀ : X,
        ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
        ∀ (q : ∀ m : ℕ, (S.rep (ML.seq (ψ₃ (φ m)))).1.2.tree.Preimage),
          (∀ m, (q m).2 ∈ AN.cylinderDomain (S.rep (ML.seq (ψ₃ (φ m)))).1.2.tree.main
            (S.rep (ML.seq (ψ₃ (φ m)))).1.2.tree.negEnd
            (S.rep (ML.seq (ψ₃ (φ m)))).1.2.tree.posEnd
            ((S.rep (ML.seq (ψ₃ (φ m)))).1.2.tree.pieceOf (q m).1) (q m).1) →
          Tendsto (fun m => (S.L (ML.seq (ψ₃ (φ m)))).point (q m)) atTop
            (𝓝 (Dom.L_lim.point q₀)) →
          Tendsto (fun m => (S.rep (ML.seq (ψ₃ (φ m)))).1.2.building.value (q m))
            atTop (𝓝 y₀) := by
    intro i q₀ hq₀
    obtain ⟨q_ref, hqref_dom, hqref_tend⟩ :=
      Dom.exists_approx_of_subseq (ML.ψ₂_mono.comp hψ₃_mono).tendsto_atTop i q₀ hq₀
    obtain ⟨y₀, -, α, hα_mono, hy₀_lim⟩ := (isCompact_univ (X := X)).tendsto_subseq
      (x := fun m => (S.rep (ML.seq (ψ₃ m))).1.2.building.value (q_ref m)) (fun _ => Set.mem_univ _)
    refine ⟨y₀, fun φ hφ q hq_dom hq_tend => ?_⟩
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨P, -, β, hβ_mono, hP_lim⟩ := (isCompact_univ (X := X)).tendsto_subseq
      (x := fun m => (S.rep (ML.seq (ψ₃ (φ (ns m))))).1.2.building.value (q (ns m)))
      (fun _ => Set.mem_univ _)
    refine ⟨β, ?_⟩
    suffices hPy : P = y₀ by rwa [← hPy]
    refine eq_of_mem_closure_sep fun U hUo hUdiag => ?_
    obtain ⟨δ, hδ, hEq⟩ := interior_equicont dm hcf hDC hNC Dom ML GT i q₀ hq₀ hUo hUdiag
    obtain ⟨q_near, hq_near_D, hq_near_dist⟩ := hD_dense i q₀ hq₀ (δ / 2) (half_pos hδ)
    rw [hd_range] at hq_near_D
    obtain ⟨r, rfl⟩ := hq_near_D
    refine ⟨y_d r, ?_, ?_⟩
    · -- `(P, y_d r) ∈ closure U`
      have hidx : Tendsto (fun k => φ (ns (β k))) atTop atTop :=
        hφ.comp (hns.comp hβ_mono.tendsto_atTop)
      have h1 : Tendsto (fun k =>
          ((S.rep (ML.seq (ψ₃ (φ (ns (β k)))))).1.2.building.value (q (ns (β k))),
            (S.rep (ML.seq (ψ₃ (φ (ns (β k)))))).1.2.building.value (q_d r (ψ₃ (φ (ns (β k)))))))
          atTop (𝓝 (P, y_d r)) :=
        hP_lim.prod_mk_nhds ((hy_d_conv r).comp hidx)
      refine mem_closure_of_tendsto h1 ?_
      have hq1 : ∀ᶠ k in atTop,
          dist ((S.L (ML.seq (ψ₃ (φ (ns (β k)))))).point (q (ns (β k))))
            (Dom.L_lim.point q₀) < δ :=
        (hq_tend.comp (hns.comp hβ_mono.tendsto_atTop)).eventually (Metric.ball_mem_nhds _ hδ)
      have hq2 : ∀ᶠ k in atTop,
          dist ((S.L (ML.seq (ψ₃ (φ (ns (β k)))))).point (q_d r (ψ₃ (φ (ns (β k))))))
            (Dom.L_lim.point (d r)) < δ / 2 :=
        ((hqd_tend r).comp (hψ₃_mono.tendsto_atTop.comp hidx)).eventually
          (Metric.ball_mem_nhds _ (half_pos hδ))
      have hev := (hψ₃_mono.tendsto_atTop.comp hidx).eventually hEq
      filter_upwards [hev, hq1, hq2] with k hk hk1 hk2
      exact hk _ _ (hq_dom _) (hqd_dom r _) hk1 (by
        calc dist _ (Dom.L_lim.point q₀)
            ≤ dist _ (Dom.L_lim.point (d r)) + dist (Dom.L_lim.point (d r)) (Dom.L_lim.point q₀) :=
              dist_triangle _ _ _
          _ < δ / 2 + δ / 2 := add_lt_add hk2 hq_near_dist
          _ = δ := add_halves δ)
    · -- `(y₀, y_d r) ∈ closure U`
      have h1 : Tendsto (fun k =>
          ((S.rep (ML.seq (ψ₃ (α k)))).1.2.building.value (q_ref (α k)),
            (S.rep (ML.seq (ψ₃ (α k)))).1.2.building.value (q_d r (ψ₃ (α k)))))
          atTop (𝓝 (y₀, y_d r)) :=
        hy₀_lim.prod_mk_nhds ((hy_d_conv r).comp hα_mono.tendsto_atTop)
      refine mem_closure_of_tendsto h1 ?_
      have hq1 : ∀ᶠ k in atTop,
          dist ((S.L (ML.seq (ψ₃ (α k)))).point (q_ref (α k)))
            (Dom.L_lim.point q₀) < δ :=
        (hqref_tend.comp hα_mono.tendsto_atTop).eventually (Metric.ball_mem_nhds _ hδ)
      have hq2 : ∀ᶠ k in atTop,
          dist ((S.L (ML.seq (ψ₃ (α k)))).point (q_d r (ψ₃ (α k))))
            (Dom.L_lim.point (d r)) < δ / 2 :=
        ((hqd_tend r).comp (hψ₃_mono.comp hα_mono).tendsto_atTop).eventually
          (Metric.ball_mem_nhds _ (half_pos hδ))
      have hev := (hψ₃_mono.comp hα_mono).tendsto_atTop.eventually hEq
      filter_upwards [hev, hq1, hq2] with k hk hk1 hk2
      exact hk _ _ (hqref_dom _) (hqd_dom r _) hk1 (by
        calc dist _ (Dom.L_lim.point q₀)
            ≤ dist _ (Dom.L_lim.point (d r)) + dist (Dom.L_lim.point (d r)) (Dom.L_lim.point q₀) :=
              dist_triangle _ _ _
          _ < δ / 2 + δ / 2 := add_lt_add hk2 hq_near_dist
          _ = δ := add_halves δ)
  -- Step 4: Define `map` and verify `value_tendsto`, `map_node`, and `map_cont`
  haveI : Nonempty X := ⟨y_d 0⟩
  let map : Fin Dom.k → Dom.tree.Branch → AN.RiemannSphere → X := fun i c z =>
    if h : (c, z) ∈ Dom.tree.puncturedNorm i then (hex_lim i (c, z) h).choose
    else Classical.arbitrary X
  have hval_tendsto : ∀ (i : Fin Dom.k) (q₀ : Dom.tree.Preimage), q₀ ∈ Dom.tree.puncturedNorm i →
      ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∀ (q : ∀ m : ℕ, (S.rep (ML.seq (ψ₃ (φ m)))).1.2.tree.Preimage),
        (∀ m, (q m).2 ∈ AN.cylinderDomain (S.rep (ML.seq (ψ₃ (φ m)))).1.2.tree.main
          (S.rep (ML.seq (ψ₃ (φ m)))).1.2.tree.negEnd
          (S.rep (ML.seq (ψ₃ (φ m)))).1.2.tree.posEnd
          ((S.rep (ML.seq (ψ₃ (φ m)))).1.2.tree.pieceOf (q m).1) (q m).1) →
        Tendsto (fun m => (S.L (ML.seq (ψ₃ (φ m)))).point (q m)) atTop
          (𝓝 (Dom.L_lim.point q₀)) →
        Tendsto (fun m => (S.rep (ML.seq (ψ₃ (φ m)))).1.2.building.value (q m))
          atTop (𝓝 (map i q₀.1 q₀.2)) := by
    intro i q₀ hq₀ φ hφ q hq_dom hq_tend
    change Tendsto _ atTop (𝓝 (if h : (q₀.1, q₀.2) ∈ Dom.tree.puncturedNorm i then
      (hex_lim i (q₀.1, q₀.2) h).choose else Classical.arbitrary X))
    rw [dif_pos hq₀]
    exact (hex_lim i q₀ hq₀).choose_spec φ hφ q hq_dom hq_tend
  refine ⟨{
    ψ₃ := ψ₃
    ψ₃_mono := hψ₃_mono
    map := map
    map_cont := ?_
    map_node := ?_
    value_tendsto := hval_tendsto
  }⟩
  · -- `map_cont`
    intro i c hc
    rw [continuousOn_iff_continuous_restrict]
    refine SeqContinuous.continuous fun xs x₀ hxs => ?_
    have hx₀_punc : (c, x₀.1) ∈ Dom.tree.puncturedNorm i :=
      (Dom.tree.mem_cylinderDomain_iff i c hc x₀.1).mp x₀.2
    have hxs_punc : ∀ k, (c, (xs k).1) ∈ Dom.tree.puncturedNorm i := fun k =>
      (Dom.tree.mem_cylinderDomain_iff i c hc (xs k).1).mp (xs k).2
    have hxs_tend : Tendsto (fun k => (xs k).1) atTop (𝓝 x₀.1) :=
      continuous_subtype_val.continuousAt.tendsto.comp hxs
    have hpt_tend : Tendsto (fun k => Dom.L_lim.point (c, (xs k).1)) atTop
        (𝓝 (Dom.L_lim.point (c, x₀.1))) :=
      ((continuous_floerAuxMarks_point hcfD Dom.L_lim).comp
        (continuous_const.prod_mk continuous_id)).continuousAt.tendsto.comp hxs_tend
    rw [tendsto_nhds]
    intro V hVo hVmem
    obtain ⟨A, hA_mem, hAo, hAcl⟩ := exists_open_closure_subset hVo hVmem
    obtain ⟨A', hA'_mem, hA'o, hA'cl⟩ := exists_open_closure_subset hAo hA_mem
    set U : Set (X × X) := (A ×ˢ A) ∪ ((closure A')ᶜ ×ˢ (closure A')ᶜ)
    have hUo : IsOpen U :=
      (hAo.prod hAo).union (isClosed_closure.isOpen_compl.prod isClosed_closure.isOpen_compl)
    have hUdiag : Set.diagonal X ⊆ U := by
      rintro ⟨a, b⟩ (hab : a = b)
      subst hab
      by_cases ha : a ∈ closure A'
      · exact Or.inl ⟨hA'cl ha, hA'cl ha⟩
      · exact Or.inr ⟨ha, ha⟩
    obtain ⟨δ, hδ, hEq⟩ :=
      interior_equicont dm hcf hDC hNC Dom ML GT i (c, x₀.1) hx₀_punc hUo hUdiag
    obtain ⟨q₀_seq, hq₀_dom, hq₀_tend⟩ :=
      Dom.exists_approx_of_subseq (ML.ψ₂_mono.comp hψ₃_mono).tendsto_atTop i (c, x₀.1) hx₀_punc
    have hval₀ : Tendsto (fun m => (S.rep (ML.seq (ψ₃ m))).1.2.building.value (q₀_seq m))
        atTop (𝓝 (map i c x₀.1)) :=
      hval_tendsto i (c, x₀.1) hx₀_punc id tendsto_id q₀_seq hq₀_dom hq₀_tend
    filter_upwards [hpt_tend.eventually (Metric.ball_mem_nhds _ (half_pos hδ))] with k hk
    obtain ⟨qk_seq, hqk_dom, hqk_tend⟩ :=
      Dom.exists_approx_of_subseq (ML.ψ₂_mono.comp hψ₃_mono).tendsto_atTop i (c, (xs k).1)
        (hxs_punc k)
    have hvalk : Tendsto (fun m => (S.rep (ML.seq (ψ₃ m))).1.2.building.value (qk_seq m))
        atTop (𝓝 (map i c (xs k).1)) :=
      hval_tendsto i (c, (xs k).1) (hxs_punc k) id tendsto_id qk_seq hqk_dom hqk_tend
    have hpair_cl : (map i c x₀.1, map i c (xs k).1) ∈ closure U := by
      refine mem_closure_of_tendsto (hval₀.prod_mk_nhds hvalk) ?_
      have h1 : ∀ᶠ m in atTop,
          dist ((S.L (ML.seq (ψ₃ m))).point (q₀_seq m)) (Dom.L_lim.point (c, x₀.1)) < δ :=
        hq₀_tend.eventually (Metric.ball_mem_nhds _ hδ)
      have h2 : ∀ᶠ m in atTop,
          dist ((S.L (ML.seq (ψ₃ m))).point (qk_seq m)) (Dom.L_lim.point (c, (xs k).1)) < δ / 2 :=
        hqk_tend.eventually (Metric.ball_mem_nhds _ (half_pos hδ))
      filter_upwards [hψ₃_mono.tendsto_atTop.eventually hEq, h1, h2] with m hm hm1 hm2
      exact hm _ _ (hq₀_dom m) (hqk_dom m) hm1 (by
        calc dist _ (Dom.L_lim.point (c, x₀.1))
            ≤ dist _ (Dom.L_lim.point (c, (xs k).1)) +
              dist (Dom.L_lim.point (c, (xs k).1)) (Dom.L_lim.point (c, x₀.1)) :=
              dist_triangle _ _ _
          _ < δ / 2 + δ / 2 := add_lt_add hm2 hk
          _ = δ := add_halves δ)
    have hmemA : map i c (xs k).1 ∈ closure A := by
      rw [mem_closure_iff]
      intro W hWo hyW
      obtain ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, hUmem⟩ :=
        mem_closure_iff.1 hpair_cl (A' ×ˢ W) (hA'o.prod hWo) ⟨hA'_mem, hyW⟩
      rcases hUmem with ⟨_, hx₂A⟩ | ⟨hx₁c, _⟩
      · exact ⟨x₂, hx₂, hx₂A⟩
      · exact absurd (subset_closure hx₁) hx₁c
    exact hAcl hmemA
  · -- `map_node`
    intro nd
    set i := Dom.tree.pieceOf (Dom.tree.bubbleNode nd 0).1
    have h0_punc : Dom.tree.bubbleNode nd 0 ∈ Dom.tree.puncturedNorm i := by
      refine ⟨rfl, ?_⟩
      rintro (h | h)
      · exact (Dom.tree.ends_ne_bubbleNode i nd 0).1 h.symm
      · exact (Dom.tree.ends_ne_bubbleNode i nd 0).2 h.symm
    have h1_punc : Dom.tree.bubbleNode nd 1 ∈ Dom.tree.puncturedNorm i := by
      refine ⟨(Dom.tree.bubbleNode_piece nd).symm, ?_⟩
      rintro (h | h)
      · exact (Dom.tree.ends_ne_bubbleNode i nd 1).1 h.symm
      · exact (Dom.tree.ends_ne_bubbleNode i nd 1).2 h.symm
    have hpt_eq : Dom.L_lim.point (Dom.tree.bubbleNode nd 1) =
        Dom.L_lim.point (Dom.tree.bubbleNode nd 0) := by
      unfold FloerAuxMarks.point
      rw [Dom.tree.curveMk_bubbleNode nd 1]
    obtain ⟨q, hq_dom, hq_tend⟩ :=
      Dom.exists_approx_of_subseq (ML.ψ₂_mono.comp hψ₃_mono).tendsto_atTop i
        (Dom.tree.bubbleNode nd 0) h0_punc
    have h0 := hval_tendsto i (Dom.tree.bubbleNode nd 0) h0_punc id tendsto_id q hq_dom hq_tend
    have h1 := hval_tendsto i (Dom.tree.bubbleNode nd 1) h1_punc id tendsto_id q hq_dom
      (hpt_eq ▸ hq_tend)
    exact tendsto_nhds_unique h0 h1

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquicont.Basic
end
