import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Core.Limit

/-!
# A smooth point of the central fibre is not sent to a node

If it were, the normalised limit of the branch through it would force a second component to
collapse into the node, then a third, and so on. The central fibre has finitely many components.
-/

noncomputable section
open scoped Manifold ContDiff Topology ComplexConjugate
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Core

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Dichotomy
  (Rm_smooth eqOn_zero_of_mul collapse_constant)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Equicontinuity.Exclusion
  (isOpenMap_of_injective)

variable {g n : ℕ} {F : CurveFamilyData g n}

theorem NChart.eq_P {b : F.B} {q : F.T} (C : NChart F b q) {y : F.T} (hy : y ∈ C.O) :
    C.P (C.X y) (C.Y y) (F.F.proj y) = y := by
  have hm := C.mem y hy
  have h1 := C.surj _ hm.1 (C.X y) (C.Y y) hm.2.1 hm.2.2.1 hm.2.2.2
  exact C.inj _ h1.1 y hy h1.2.1 h1.2.2.1 h1.2.2.2

theorem NChart.eq_of_X {b : F.B} {q : F.T} (C : NChart F b q) {y y' : F.T} (hy : y ∈ C.O)
    (hy' : y' ∈ C.O) (hp : F.F.proj y = F.F.proj y') (hX : C.X y = C.X y') (h0 : C.X y ≠ 0) :
    y = y' := by
  have m := (C.mem y hy).2.2.2
  have m' := (C.mem y' hy').2.2.2
  rw [← hp, ← hX, ← m] at m'
  exact C.inj y hy y' hy' hp hX (mul_left_cancel₀ h0 m').symm

/-- The inverse coordinates shrink to the node. -/
theorem NChart.small {b : F.B} {q : F.T} (C : NChart F b q) {W : Set F.T} (hW : W ∈ 𝓝 q) :
    ∃ ε > (0:ℝ), ∃ V ∈ 𝓝 b, ∀ x y : ℂ, ∀ s ∈ V, ‖x‖ < ε → ‖y‖ < ε → C.P x y s ∈ W := by
  have hτ : C.τ b = 0 := by
    have := (C.mem q C.qO).2.2.2
    rw [C.qX, zero_mul, C.qproj] at this
    exact this.symm
  have h0 : ‖(0:ℂ)‖ < C.δ := by rw [norm_zero]; exact C.δpos
  have hP0 : C.P 0 0 b = q := by
    have h1 := C.surj b C.bV 0 0 h0 h0 (by rw [zero_mul, hτ])
    exact C.inj _ h1.1 q C.qO (h1.2.1.trans C.qproj.symm) (h1.2.2.1.trans C.qX.symm)
      (h1.2.2.2.trans C.qY.symm)
  have hD : IsOpen {w : ℂ × ℂ × F.B | ‖w.1‖ < C.δ ∧ ‖w.2.1‖ < C.δ ∧ w.2.2 ∈ C.V} :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      ((isOpen_lt continuous_snd.fst.norm continuous_const).inter
        (C.hV.preimage continuous_snd.snd))
  have hc : ContinuousAt (fun w : ℂ × ℂ × F.B => C.P w.1 w.2.1 w.2.2) ((0:ℂ), (0:ℂ), b) :=
    C.cont.continuousAt (hD.mem_nhds ⟨h0, h0, C.bV⟩)
  have h1 : (fun w : ℂ × ℂ × F.B => C.P w.1 w.2.1 w.2.2) ⁻¹' W ∈ 𝓝 ((0:ℂ), (0:ℂ), b) :=
    hc.preimage_mem_nhds (by show W ∈ 𝓝 (C.P 0 0 b); rw [hP0]; exact hW)
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 h1
  obtain ⟨u', hu', v', hv', huv'⟩ := mem_nhds_prod_iff.1 hv
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem hu hu')
  refine ⟨ε, hε, v', hv', fun x y s hs hx hy => ?_⟩
  exact huv (show (x, (y, s)) ∈ u ×ˢ v from
    ⟨(hb (mem_ball_zero_iff.2 hx)).1, huv' ⟨(hb (mem_ball_zero_iff.2 hy)).2, hs⟩⟩)

/-- Pass to a further subsequence of a normalised limit. -/
def Norm.sub {b : F.B} {q : F.T} {a c : ℕ → F.B}
    {e : ∀ k, MarkedCurve.Iso (F.obj (a k)).val (F.obj (c k)).val} {C : NChart F b q}
    {z₀ : (F.obj b).val.curve.N} (N : Norm a c e C z₀) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
    Norm a c e C z₀ where
  φ := fun k => N.φ (ψ k)
  hφ := N.hφ.comp hψ
  α := fun k => N.α (ψ k)
  lam := fun k => N.lam (ψ k)
  G := N.G
  lam_ne := hψ.tendsto_atTop.eventually N.lam_ne
  α0 := N.α0.comp hψ.tendsto_atTop
  lam0 := N.lam0.comp hψ.tendsto_atTop
  good := fun z hz => (lf_sub (fun k => a (N.φ k)) hψ.tendsto_atTop _).eventually (N.good z hz)
  conv := fun z hz => by
    have h := (N.conv z hz).comp (lf_sub (fun k => a (N.φ k)) hψ.tendsto_atTop (mu F b z))
    simp only [Function.comp_def] at h
    exact h
  hol := N.hol
  inj := N.inj
  base := N.base
  cover := fun z hz W hW => by
    obtain ⟨ε, hε, h⟩ := N.cover z hz W hW
    exact ⟨ε, hε, hψ.tendsto_atTop.eventually h⟩

theorem finite_components (b : F.B) :
    Finite (ConnectedComponents (F.obj b).val.curve.N) := by
  haveI : LocallyConnectedSpace (F.obj b).val.curve.N := ChartedSpace.locallyConnectedSpace ℂ _
  have hopen : ∀ v : ConnectedComponents (F.obj b).val.curve.N,
      IsOpen (ConnectedComponents.mk ⁻¹' {v}) := by
    intro v
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe v
    rw [connectedComponents_preimage_singleton]
    exact isOpen_connectedComponent
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun v : ConnectedComponents (F.obj b).val.curve.N => ConnectedComponents.mk ⁻¹' {v}) hopen
    (fun x _ => mem_iUnion.2 ⟨ConnectedComponents.mk x, rfl⟩)
  have h : (univ : Set (ConnectedComponents (F.obj b).val.curve.N)) ⊆ t := by
    intro v _
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe v
    obtain ⟨w, hw, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    rw [mem_preimage, mem_singleton_iff] at hx
    rw [hx]; exact hw
  exact Set.finite_univ_iff.1 (t.finite_toSet.subset h)

/-- A branch collapsing into a node carries no marked point. -/
theorem no_mark {b : F.B} {q : F.T} (C : NChart F b q) (a c : ℕ → F.B)
    (ha : Tendsto a atTop (𝓝 b)) (hc : Tendsto c atTop (𝓝 b))
    (e : ∀ k, MarkedCurve.Iso (F.obj (a k)).val (F.obj (c k)).val)
    (y : (F.obj b).val.curve.N)
    (hTo : y ∉ (F.obj b).val.curve.branchPoints →
      Tendsto (fun t : ℕ × F.T => Rm F a c e t.1 t.2) (Lf F a (mu F b y)) (𝓝 q))
    (i : Fin n) : (F.obj b).val.curve.ν y ≠ (F.obj b).val.mark i := by
  letI := F.geom.total_hausdorff
  intro hm
  have hy : y ∉ (F.obj b).val.curve.branchPoints := by
    rintro ⟨w, hne, h⟩
    exact (F.obj b).val.mark_not_mem_nodes i ⟨y, w, hne, hm, h ▸ hm⟩
  have hmu : mu F b y = F.F.mark i b := by
    rw [mu, hm]; exact F.mark b i
  have hmk : ∀ s : ℕ → F.B, Tendsto s atTop (𝓝 b) →
      Tendsto (fun k => F.F.mark i (s k)) atTop (𝓝 (F.F.mark i b)) :=
    fun s hs => ((F.sections i).continuous.tendsto b).comp hs
  have h1 : Tendsto (fun k => (k, F.F.mark i (a k))) atTop (Lf F a (mu F b y)) := by
    refine tendsto_Lf F (fun k => k) _ tendsto_id (by rw [hmu]; exact hmk a ha)
      (Eventually.of_forall fun k => ?_)
    rw [← F.mark (a k) i]; exact (F.realise (a k) _).property
  have h2 := (hTo hy).comp h1
  have h3 : Tendsto (fun k => F.F.mark i (c k)) atTop (𝓝 q) := by
    refine h2.congr fun k => ?_
    show Rm F a c e k (F.F.mark i (a k)) = F.F.mark i (c k)
    rw [← F.mark (a k) i, Rm_realise, (e k).hom_mark, F.mark (c k) i]
  have h4 : q = F.F.mark i b := tendsto_nhds_unique h3 (hmk c hc)
  refine (C.node q C.qO).2 ⟨C.qX, C.qY⟩ ?_
  rw [h4, ← hmu]
  exact smooth_of_not_branch hy

set_option maxHeartbeats 1600000 in
/-- One step of the descent: a further component collapses into a smaller disc of the node. -/
theorem step (hg : stableRange g n) {b : F.B} {q : F.T} (C : NChart F b q) (a c : ℕ → F.B)
    (e : ∀ k, MarkedCurve.Iso (F.obj (a k)).val (F.obj (c k)).val)
    (ha : Tendsto a atTop (𝓝 b)) (hc : Tendsto c atTop (𝓝 b))
    (z₀ : (F.obj b).val.curve.N) (h₀ : z₀ ∉ (F.obj b).val.curve.branchPoints)
    (s : ℕ → ℂ) (R : ℕ → ℝ)
    (hTo : ∀ z ∈ connectedComponent z₀ \ (F.obj b).val.curve.branchPoints,
      Tendsto (fun t : ℕ × F.T => Rm F a c e t.1 t.2) (Lf F a (mu F b z)) (𝓝 q))
    (hdisc : ∀ z ∈ connectedComponent z₀ \ (F.obj b).val.curve.branchPoints,
      ∀ᶠ t in Lf F a (mu F b z),
        Rm F a c e t.1 t.2 ∈ C.O ∧ ‖C.X (Rm F a c e t.1 t.2) - s t.1‖ < R t.1)
    (N : Norm a c e C z₀) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (z₂ : (F.obj b).val.curve.N) (s' : ℕ → ℂ) (R' : ℕ → ℝ),
      z₂ ∉ (F.obj b).val.curve.branchPoints ∧
      (∀ z ∈ connectedComponent z₂ \ (F.obj b).val.curve.branchPoints,
        Tendsto (fun t : ℕ × F.T => Rm F a c e (ψ t.1) t.2)
          (Lf F (fun k => a (ψ k)) (mu F b z)) (𝓝 q)) ∧
      (∀ᶠ t in Lf F (fun k => a (ψ k)) (mu F b z₂), C.X (Rm F a c e (ψ t.1) t.2) ≠ 0) ∧
      (∀ z ∈ connectedComponent z₂ \ (F.obj b).val.curve.branchPoints,
        ∀ᶠ t in Lf F (fun k => a (ψ k)) (mu F b z),
          Rm F a c e (ψ t.1) t.2 ∈ C.O ∧ ‖C.X (Rm F a c e (ψ t.1) t.2) - s' t.1‖ < R' t.1) ∧
      (∀ᶠ k in atTop, ball (s' k) (R' k) ⊆ ball (s (ψ k)) (R (ψ k))) ∧
      (∀ᶠ t in Lf F (fun k => a (ψ k)) (mu F b z₀),
        ¬ (Rm F a c e (ψ t.1) t.2 ∈ C.O ∧
          ‖C.X (Rm F a c e (ψ t.1) t.2) - s' t.1‖ < R' t.1)) := by
  classical
  letI := F.geom.total_hausdorff
  set B := (F.obj b).val.curve.branchPoints with hBd
  have hBfin : B.Finite := finite_branch F b
  haveI : LocallyConnectedSpace (F.obj b).val.curve.N := ChartedSpace.locallyConnectedSpace ℂ _
  obtain ⟨h, b₀, hh, hinj, hK, hinv, hb₀, hKsub, hlim⟩ :=
    exists_inverse_entire hBfin h₀ N.G N.hol N.inj
  have h0 : h 0 = z₀ := by
    have := hinv z₀ ⟨mem_connectedComponent, h₀⟩
    rwa [N.base] at this
  have hGh : ∀ w, h w ∉ B → N.G (h w) = w := fun w hw => hinj (hinv _ ⟨hK w, hw⟩)
  have hmk : ∀ w i, (F.obj b).val.curve.ν (h w) ≠ (F.obj b).val.mark i := fun w i =>
    no_mark C a c ha hc e (h w) (fun hw => hTo _ ⟨hK w, hw⟩) i
  have hmuh : Continuous fun w => mu F b (h w) := (contMDiff_mu F b).continuous.comp hh.continuous
  -- the parametrised component has two special points
  have htwo : ∃ wx wy : ℂ, wx ≠ wy ∧ h wx ∈ B ∧ h wy ∈ B := by
    by_contra hcon
    have h1 : ∃ z1 : ℂ, ∀ z, h z ∈ B → z = z1 := by
      by_cases hex : ∃ z, h z ∈ B
      · obtain ⟨z1, hz1⟩ := hex
        exact ⟨z1, fun z hz => by_contra fun hne => hcon ⟨z, z1, hne, hz, hz1⟩⟩
      · exact ⟨0, fun z hz => absurd ⟨z, hz⟩ hex⟩
    obtain ⟨z1, hz1⟩ := h1
    have hKeq : insert b₀ (range h) = connectedComponent z₀ := by
      refine Subset.antisymm (insert_subset ?_ (range_subset_iff.2 hK)) hKsub
      exact isClosed_connectedComponent.mem_of_tendsto hlim (Eventually.of_forall hK)
    exact no_two_special (F.obj b) h hh hinj b₀ hb₀ (hKeq ▸ isOpen_connectedComponent)
      (hKeq ▸ isClosed_connectedComponent) hlim (isOpenMap_of_injective hh hinj) z1 hz1 hmk
  obtain ⟨wx, wy, hxy, hxB, hyB⟩ := htwo
  have hSfin : (h ⁻¹' B).Finite := hBfin.preimage hinj.injOn
  have hiso : ∀ w : ℂ, ∃ r0 > (0:ℝ), ∀ u, ‖u - w‖ < r0 → (h u ∈ B ∨ u = 0) → u = w := by
    intro w
    have hfin : (insert 0 (h ⁻¹' B) \ {w}).Finite := (hSfin.insert 0).subset diff_subset
    have hw' : w ∈ (insert 0 (h ⁻¹' B) \ {w})ᶜ := fun h => h.2 rfl
    obtain ⟨r0, hr0, hb⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl w hw'
    refine ⟨r0, hr0, fun u hu hu' => by_contra fun hne => ?_⟩
    refine hb (mem_ball_iff_norm.2 hu) ⟨?_, hne⟩
    rcases hu' with h1 | h1
    · exact Or.inr h1
    · exact Or.inl h1
  obtain ⟨r1, hr1, hi1⟩ := hiso wx
  obtain ⟨r2, hr2, hi2⟩ := hiso wy
  set r : ℝ := min (min r1 r2) ‖wx - wy‖ / 4 with hr
  have hr0 : 0 < r := by
    rw [hr]
    exact div_pos (lt_min (lt_min hr1 hr2) (norm_pos_iff.2 (sub_ne_zero.2 hxy))) (by norm_num)
  have hr1' : r < r1 := by
    have h1 := (min_le_left (min r1 r2) ‖wx - wy‖).trans (min_le_left r1 r2)
    rw [hr]; linarith
  have hr2' : r < r2 := by
    have h1 := (min_le_left (min r1 r2) ‖wx - wy‖).trans (min_le_right r1 r2)
    rw [hr]; linarith
  have h3r : 3 * r < ‖wx - wy‖ := by
    have h1 := min_le_right (min r1 r2) ‖wx - wy‖
    have h2 : 0 < ‖wx - wy‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    rw [hr]; linarith
  have hgoodw : ∀ (w : ℂ) (r0 : ℝ), r < r0 →
      (∀ u, ‖u - w‖ < r0 → (h u ∈ B ∨ u = 0) → u = w) → h w ∈ B →
      (∀ u ∈ closedBall w r, h u ∈ B → u = w) ∧ r < ‖w‖ := by
    intro w r0 hrr hi hwB
    refine ⟨fun u hu hu' => hi u (lt_of_le_of_lt (mem_closedBall_iff_norm.1 hu) hrr) (Or.inl hu'),
      ?_⟩
    by_contra hcon
    have h1 : (0:ℂ) = w := hi 0 (by rw [zero_sub, norm_neg]; exact lt_of_le_of_lt (not_lt.1 hcon) hrr)
      (Or.inr rfl)
    rw [← h1, h0] at hwB
    exact h₀ hwB
  have hpick : ∃ w1 : ℂ, h w1 ∈ B ∧ (∀ u ∈ closedBall w1 r, h u ∈ B → u = w1) ∧ r < ‖w1‖ ∧
      ∃ ψ₀ : ℕ → ℕ, StrictMono ψ₀ ∧ ∀ k, r < ‖-N.α (ψ₀ k) / N.lam (ψ₀ k) - w1‖ := by
    by_cases hfr : ∃ᶠ k in atTop, r < ‖-N.α k / N.lam k - wx‖
    · have h1 := hgoodw wx r1 hr1' hi1 hxB
      exact ⟨wx, hxB, h1.1, h1.2, extraction_of_frequently_atTop hfr⟩
    · have h1 := hgoodw wy r2 hr2' hi2 hyB
      have h2 : ∀ᶠ k in atTop, r < ‖-N.α k / N.lam k - wy‖ := by
        filter_upwards [not_frequently.1 hfr] with k hk
        by_contra hcon
        have h2 := norm_sub_le_norm_sub_add_norm_sub wx (-N.α k / N.lam k) wy
        rw [norm_sub_rev wx (-N.α k / N.lam k)] at h2
        linarith [not_lt.1 hk, not_lt.1 hcon]
      exact ⟨wy, hyB, h1.1, h1.2, extraction_of_frequently_atTop h2.frequently⟩
  obtain ⟨w1, hw1B, huniq, hw1n, ψ₀, hψ₀, hsep₀⟩ := hpick
  obtain ⟨N', hN'⟩ : ∃ N' : Norm a c e C z₀, N' = N.sub ψ₀ hψ₀ := ⟨_, rfl⟩
  have hsep : ∀ k, r < ‖-N'.α k / N'.lam k - w1‖ := fun k => by rw [hN']; exact hsep₀ k
  have hGh' : ∀ w, h w ∉ B → N'.G (h w) = w := fun w hw => by rw [hN']; exact hGh w hw
  have hinv' : ∀ z ∈ connectedComponent z₀ \ B, h (N'.G z) = z := fun z hz => by
    rw [hN']; exact hinv z hz
  have hφt : Tendsto N'.φ atTop atTop := N'.hφ.tendsto_atTop
  have haφ : Tendsto (fun k => a (N'.φ k)) atTop (𝓝 b) := ha.comp hφt
  obtain ⟨s', hs'⟩ : ∃ s' : ℕ → ℂ, ∀ k, s' k = N'.α k + N'.lam k * w1 := ⟨_, fun _ => rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R' : ℕ → ℝ, ∀ k, R' k = ‖N'.lam k‖ * r := ⟨_, fun _ => rfl⟩
  have hnx : ∀ k x, N'.lam k ≠ 0 →
      ‖x - s' k‖ = ‖N'.lam k‖ * ‖(x - N'.α k) / N'.lam k - w1‖ := by
    intro k x hl
    rw [← norm_mul, mul_sub, mul_div_cancel₀ _ hl, hs']
    congr 1; ring
  have hsn : ∀ k x, N'.lam k ≠ 0 → ‖x - s' k‖ ≤ R' k →
      ∃ v : ℂ, ‖v - w1‖ ≤ r ∧ x = N'.α k + N'.lam k * v := by
    intro k x hl hx
    refine ⟨(x - N'.α k) / N'.lam k, ?_, by rw [mul_div_cancel₀ _ hl]; ring⟩
    rw [hnx k x hl, hR'] at hx
    exact le_of_mul_le_mul_left hx (norm_pos_iff.2 hl)
  have hxne : ∀ k x, N'.lam k ≠ 0 → ‖x - s' k‖ ≤ R' k → x ≠ 0 := by
    intro k x hl hx h00
    rw [hnx k x hl, hR', h00, zero_sub] at hx
    exact absurd (hsep k) (not_lt.2 (le_of_mul_le_mul_left hx (norm_pos_iff.2 hl)))
  have hbdry : ∀ k x v, N'.lam k ≠ 0 → x = N'.α k + N'.lam k * v → ‖x - s' k‖ = R' k →
      v ∈ sphere w1 r := by
    intro k x v hl hxv hx
    have h1 : x - s' k = N'.lam k * (v - w1) := by rw [hxv, hs']; ring
    rw [h1, norm_mul, hR'] at hx
    rw [mem_sphere_iff_norm]
    exact mul_left_cancel₀ (norm_ne_zero_iff.2 hl) hx
  -- the new disc lies in the old one
  have hincl : ∀ᶠ k in atTop, ∀ v : ℂ, ‖v - w1‖ ≤ r →
      ‖N'.α k + N'.lam k * v - s (N'.φ k)‖ < R (N'.φ k) := by
    set L : ℝ := ‖w1‖ + r with hL
    set M : ℝ := 2 * (L + 1) + ∑ u ∈ hSfin.toFinset, ‖u‖ with hM
    have hL0 : 0 ≤ L := add_nonneg (norm_nonneg _) hr0.le
    have hsum : 0 ≤ ∑ u ∈ hSfin.toFinset, ‖u‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hM0 : 0 ≤ M := by rw [hM]; linarith
    set Dir : Finset ℂ := {1, -1, Complex.I, -Complex.I} with hDir
    have hfar : ∀ u ∈ Dir, ∀ᶠ k in atTop, ∃ wk : ℂ, ‖wk - (M:ℂ) * u‖ < 1 ∧
        ‖N'.α k + N'.lam k * wk - s (N'.φ k)‖ < R (N'.φ k) := by
      intro u hu
      have hu1 : ‖u‖ = 1 := by
        rw [hDir] at hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl <;> simp
      have hnorm : ‖(M:ℂ) * u‖ = M := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hM0, hu1, mul_one]
      have hB' : h ((M:ℂ) * u) ∉ B := by
        intro hc'
        have h1 : ‖(M:ℂ) * u‖ ≤ ∑ u ∈ hSfin.toFinset, ‖u‖ :=
          Finset.single_le_sum (f := fun u : ℂ => ‖u‖) (fun _ _ => norm_nonneg _)
            (hSfin.mem_toFinset.2 hc')
        rw [hnorm, hM] at h1
        linarith
      have hzU : h ((M:ℂ) * u) ∈ connectedComponent z₀ \ B := ⟨hK _, hB'⟩
      obtain ⟨y, hy, hyf⟩ := exists_approx F b (fun k => a (N'.φ k)) haφ
        (proj_mu F b (h ((M:ℂ) * u)))
      have ht : Tendsto (fun k => (k, y k)) atTop
          (Lf F (fun k => a (N'.φ k)) (mu F b (h ((M:ℂ) * u)))) :=
        tendsto_Lf F (fun k => k) y tendsto_id hy hyf
      have h1 := (N'.conv _ hzU).comp ht
      rw [hGh' _ hB'] at h1
      have h2 := ht.eventually ((lf_sub a hφt _).eventually (hdisc _ hzU))
      filter_upwards [h1.eventually (ball_mem_nhds _ one_pos), h2, N'.lam_ne] with k hk1 hk2 hk3
      refine ⟨(C.X (Rm F a c e (N'.φ k) (y k)) - N'.α k) / N'.lam k, mem_ball_iff_norm.1 hk1, ?_⟩
      rw [mul_div_cancel₀ _ hk3, add_sub_cancel]
      exact hk2.2
    filter_upwards [(eventually_all_finset Dir).2 hfar, N'.lam_ne] with k hk hlk v hv
    set c' : ℂ := (s (N'.φ k) - N'.α k) / N'.lam k with hc'
    set d : ℂ := v - c' with hd
    obtain ⟨u, hu, hud⟩ : ∃ u ∈ Dir, ‖d‖ / 2 ≤ (u * conj d).re := by
      have h1 : ‖d‖ ≤ |d.re| + |d.im| := by
        rw [Complex.norm_eq_abs]; exact Complex.abs_le_abs_re_add_abs_im d
      rcases le_total |d.im| |d.re| with h2 | h2
      · rcases le_total 0 d.re with h3 | h3
        · refine ⟨1, by simp [hDir], ?_⟩
          have h4 : (1 * conj d).re = d.re := by simp
          rw [abs_of_nonneg h3] at h1 h2
          linarith
        · refine ⟨-1, by simp [hDir], ?_⟩
          have h4 : (-1 * conj d).re = -d.re := by simp
          rw [abs_of_nonpos h3] at h1 h2
          linarith
      · rcases le_total 0 d.im with h3 | h3
        · refine ⟨Complex.I, by simp [hDir], ?_⟩
          have h4 : (Complex.I * conj d).re = d.im := by simp [Complex.mul_re]
          rw [abs_of_nonneg h3] at h1 h2
          linarith
        · refine ⟨-Complex.I, by simp [hDir], ?_⟩
          have h4 : (-Complex.I * conj d).re = -d.im := by simp [Complex.mul_re]
          rw [abs_of_nonpos h3] at h1 h2
          linarith
    obtain ⟨wk, hw1, hw2⟩ := hk u hu
    have hre : 0 ≤ ((wk - v) * conj d).re := by
      have h1 : (wk - v) * conj d =
          (M:ℂ) * (u * conj d) + (wk - (M:ℂ) * u) * conj d - v * conj d := by ring
      rw [h1, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul]
      have h2 : -(‖d‖) ≤ ((wk - (M:ℂ) * u) * conj d).re := by
        have h3 : |((wk - (M:ℂ) * u) * conj d).re| ≤ ‖wk - (M:ℂ) * u‖ * ‖d‖ := by
          refine (Complex.abs_re_le_abs _).trans (le_of_eq ?_)
          rw [← Complex.norm_eq_abs, norm_mul, RCLike.norm_conj]
        have h4 : ‖wk - (M:ℂ) * u‖ * ‖d‖ ≤ 1 * ‖d‖ :=
          mul_le_mul_of_nonneg_right hw1.le (norm_nonneg _)
        have := neg_abs_le ((wk - (M:ℂ) * u) * conj d).re
        linarith
      have h5 : (v * conj d).re ≤ L * ‖d‖ := by
        refine (Complex.re_le_abs _).trans ?_
        rw [← Complex.norm_eq_abs, norm_mul, RCLike.norm_conj]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have := norm_le_norm_add_norm_sub' v w1
        rw [hL]; linarith
      have h6 : (L + 1) * ‖d‖ ≤ M * (u * conj d).re := by
        have hM2 : 2 * (L + 1) ≤ M := by rw [hM]; linarith
        calc (L + 1) * ‖d‖ = 2 * (L + 1) * (‖d‖ / 2) := by ring
          _ ≤ M * (u * conj d).re :=
            mul_le_mul hM2 hud (div_nonneg (norm_nonneg _) (by norm_num)) hM0
      linarith
    have hsq : ‖d‖ ≤ ‖wk - c'‖ := by
      have h1 : wk - c' = (wk - v) + d := by rw [hd]; ring
      have h2 : ∀ z : ℂ, ‖z‖ ^ 2 = Complex.normSq z := fun z => by
        rw [Complex.norm_eq_abs, Complex.sq_abs]
      have h3 : ‖d‖ ^ 2 ≤ ‖wk - c'‖ ^ 2 := by
        rw [h2, h2, h1, Complex.normSq_add]
        have := Complex.normSq_nonneg (wk - v)
        linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3
    have h1 : ∀ z : ℂ, N'.α k + N'.lam k * z - s (N'.φ k) = N'.lam k * (z - c') := fun z => by
      rw [hc', mul_sub, mul_div_cancel₀ _ hlk]; ring
    rw [h1, norm_mul]
    rw [h1, norm_mul] at hw2
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsq (norm_nonneg _)) hw2
  have hsphB : ∀ w ∈ sphere w1 r, h w ∉ B := by
    intro w hw hc'
    have := huniq w (sphere_subset_closedBall hw) hc'
    rw [this, mem_sphere_iff_norm, sub_self, norm_zero] at hw
    exact hr0.ne hw
  -- the image of the circle is reached by nearby fibres
  have hsph : ∀ T : Set F.T, IsOpen T → (∀ w ∈ sphere w1 r, mu F b (h w) ∈ T) → ∀ W ∈ 𝓝 q,
      ∀ᶠ k in atTop, ∀ w ∈ sphere w1 r, ∃ y ∈ T, F.F.proj y = a (N'.φ k) ∧
        Rm F a c e (N'.φ k) y ∈ W ∧ Rm F a c e (N'.φ k) y ∈ C.O ∧
        C.X (Rm F a c e (N'.φ k) y) = N'.α k + N'.lam k * w := by
    intro T hT hγ W hW
    refine eventually_compact (isCompact_sphere w1 r) _ fun w hw => ?_
    have hzU : h w ∈ connectedComponent z₀ \ B := ⟨hK w, hsphB w hw⟩
    have h1 : ∀ᶠ t in Lf F (fun k => a (N'.φ k)) (mu F b (h w)),
        Rm F a c e (N'.φ t.1) t.2 ∈ W ∧ Rm F a c e (N'.φ t.1) t.2 ∈ C.O :=
      (lf_sub a hφt _).eventually ((hTo _ hzU).eventually (inter_mem hW (C.hO.mem_nhds C.qO)))
    obtain ⟨U, hU, hev⟩ := eventually_Lf_iff F h1
    obtain ⟨ε, hε, hc'⟩ := N'.cover _ hzU (U ∩ T) (inter_mem hU (hT.mem_nhds (hγ w hw)))
    rw [hGh' w (hsphB w hw)] at hc'
    filter_upwards [(hev.and (hc'.and N'.lam_ne)).prod_inl (𝓝 w),
      Eventually.prod_inr (ball_mem_nhds w hε) atTop] with z hz hz2
    obtain ⟨y, hy, hyp, hyv⟩ := hz.2.1 z.2 hz2
    have h2 := hz.1 y hy.1 hyp
    refine ⟨y, hy.2, hyp, h2.1, h2.2, ?_⟩
    rw [← hyv, mul_div_cancel₀ _ hz.2.2, add_sub_cancel]
  obtain ⟨Pk, hPk⟩ : ∃ Pk : ℕ → ℂ → F.T, ∀ k x,
      Pk k x = C.P x (C.τ (c (N'.φ k)) / x) (c (N'.φ k)) := ⟨_, fun _ _ => rfl⟩
  have hP : ∀ W ∈ 𝓝 q, ∀ᶠ k in atTop, ∀ x : ℂ, ‖x - s' k‖ ≤ R' k →
      x ≠ 0 ∧ c (N'.φ k) ∈ C.V ∧ ‖x‖ < C.δ ∧ ‖C.τ (c (N'.φ k)) / x‖ < C.δ ∧ Pk k x ∈ C.O ∧
        F.F.proj (Pk k x) = c (N'.φ k) ∧ C.X (Pk k x) = x ∧ Pk k x ∈ W := by
    intro W hW
    obtain ⟨ε₀, hε₀, Vn, hVn, hsm⟩ := C.small hW
    set ε : ℝ := min ε₀ C.δ with hε
    have hε0 : 0 < ε := lt_min hε₀ C.δpos
    have hεδ : ε ≤ C.δ := min_le_right _ _
    have hεε : ε ≤ ε₀ := min_le_left _ _
    have hY : C.O ∩ C.Y ⁻¹' ball 0 ε ∈ 𝓝 q := by
      refine (C.hY.continuousOn.isOpen_inter_preimage C.hO isOpen_ball).mem_nhds ⟨C.qO, ?_⟩
      show C.Y q ∈ ball (0:ℂ) ε
      rw [C.qY]; exact mem_ball_self hε0
    have hcn : ∀ᶠ k in atTop, c (N'.φ k) ∈ C.V ∩ Vn :=
      (hc.comp hφt).eventually (inter_mem (C.hV.mem_nhds C.bV) hVn)
    have hsx : ∀ᶠ k in atTop, ‖N'.α k‖ + ‖N'.lam k‖ * (‖w1‖ + r) < ε := by
      have h1 : Tendsto (fun k => ‖N'.α k‖ + ‖N'.lam k‖ * (‖w1‖ + r)) atTop
          (𝓝 (‖(0:ℂ)‖ + ‖(0:ℂ)‖ * (‖w1‖ + r))) := N'.α0.norm.add (N'.lam0.norm.mul_const _)
      rw [norm_zero, zero_mul, add_zero] at h1
      exact h1.eventually (gt_mem_nhds hε0)
    filter_upwards [hsph univ isOpen_univ (fun _ _ => mem_univ _) _ hY, hcn, hsx, N'.lam_ne]
      with k hk hkc hkx hkl x hx
    have hx0 : x ≠ 0 := hxne k x hkl hx
    have hbig : R' k < ‖s' k‖ := by
      by_contra hcon
      exact hxne k 0 hkl (by rw [zero_sub, norm_neg]; exact not_lt.1 hcon) rfl
    have hxs : ‖x‖ < ε := by
      obtain ⟨v, hv1, hxv⟩ := hsn k x hkl hx
      rw [hxv]
      refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add_left ?_ _)) hkx
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have := norm_le_norm_add_norm_sub' v w1
      linarith
    -- the boundary point nearest to the origin
    set x0 : ℂ := s' k * ((1 - R' k / ‖s' k‖ : ℝ) : ℂ) with hx0d
    have hR0 : 0 ≤ R' k := by rw [hR']; exact mul_nonneg (norm_nonneg _) hr0.le
    have hs0 : 0 < ‖s' k‖ := lt_of_le_of_lt hR0 hbig
    have ht0 : 0 ≤ 1 - R' k / ‖s' k‖ := by
      rw [sub_nonneg, div_le_one hs0]; exact hbig.le
    have hx0n : ‖x0‖ = ‖s' k‖ - R' k := by
      rw [hx0d, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0, mul_sub, mul_one,
        mul_div_cancel₀ _ hs0.ne']
    have hx0s : ‖x0 - s' k‖ = R' k := by
      have h1 : x0 - s' k = -(s' k * ((R' k / ‖s' k‖ : ℝ) : ℂ)) := by
        rw [hx0d, Complex.ofReal_sub, Complex.ofReal_one]; ring
      rw [h1, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hR0 hs0.le), mul_div_cancel₀ _ hs0.ne']
    obtain ⟨v0, -, hx0v⟩ := hsn k x0 hkl hx0s.le
    obtain ⟨y, -, hyp, hyW, hyO, hyX⟩ := hk v0 (hbdry k x0 v0 hkl hx0v hx0s)
    have hτ : C.τ (c (N'.φ k)) = x0 * C.Y (Rm F a c e (N'.φ k) y) := by
      have h1 := (C.mem _ hyO).2.2.2
      rw [(fam_Rm F a c e).proj _ y hyp, hyX, ← hx0v] at h1
      exact h1.symm
    have hτx : ‖C.τ (c (N'.φ k)) / x‖ < ε := by
      have hY0 : ‖C.Y (Rm F a c e (N'.φ k) y)‖ < ε := mem_ball_zero_iff.1 hyW.2
      have hge : ‖x0‖ ≤ ‖x‖ := by
        rw [hx0n]
        have := norm_le_norm_add_norm_sub' (s' k) x
        rw [norm_sub_rev (s' k) x] at this
        linarith
      have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
      rw [norm_div, hτ, norm_mul, div_lt_iff₀ hpos]
      calc ‖x0‖ * ‖C.Y (Rm F a c e (N'.φ k) y)‖ ≤ ‖x‖ * ‖C.Y (Rm F a c e (N'.φ k) y)‖ :=
            mul_le_mul_of_nonneg_right hge (norm_nonneg _)
        _ < ‖x‖ * ε := mul_lt_mul_of_pos_left hY0 hpos
        _ = ε * ‖x‖ := mul_comm _ _
    have h1 := C.surj (c (N'.φ k)) hkc.1 x (C.τ (c (N'.φ k)) / x) (hxs.trans_le hεδ)
      (hτx.trans_le hεδ) (mul_div_cancel₀ _ hx0)
    refine ⟨hx0, hkc.1, hxs.trans_le hεδ, hτx.trans_le hεδ, ?_, ?_, ?_, ?_⟩
    · rw [hPk]; exact h1.1
    · rw [hPk]; exact h1.2.1
    · rw [hPk]; exact h1.2.2.1
    · rw [hPk]; exact hsm _ _ _ hkc.2 (hxs.trans_le hεε) (hτx.trans_le hεε)
  -- preconnected sets avoiding the circle are not cut by the boundary of the new disc
  have hspread : ∀ T : Set F.T, IsOpen T → (∀ w ∈ sphere w1 r, mu F b (h w) ∈ T) →
      ∀ᶠ k in atTop, ∀ S : Set F.T, (∀ u ∈ S, F.F.proj u = a (N'.φ k)) → IsPreconnected S →
        Disjoint S T → ∀ u₀ ∈ S, (Rm F a c e (N'.φ k) u₀ ∈ C.O ∧
          ‖C.X (Rm F a c e (N'.φ k) u₀) - s' k‖ < R' k) →
        ∀ u ∈ S, Rm F a c e (N'.φ k) u ∈ C.O ∧
          ‖C.X (Rm F a c e (N'.φ k) u) - s' k‖ < R' k := by
    intro T hT hγ
    filter_upwards [hsph T hT hγ univ univ_mem, hP univ univ_mem, N'.lam_ne]
      with k hk hkP hkl S hSf hSc hSd u₀ hu₀ hE u hu
    have hfib : ∀ u ∈ S, F.F.proj (Rm F a c e (N'.φ k) u) = c (N'.φ k) := fun u hu =>
      (fam_Rm F a c e).proj _ u (hSf u hu)
    set Oo : Set F.T := C.O ∩ C.X ⁻¹' ball (s' k) (R' k) with hOo
    set Kk : Set F.T := Pk k '' closedBall (s' k) (R' k) with hKk
    have hOo' : IsOpen Oo := C.hX.continuousOn.isOpen_inter_preimage C.hO isOpen_ball
    have hKc : IsCompact Kk := by
      refine (isCompact_closedBall _ _).image_of_continuousOn ?_
      have h1 : ContinuousOn (fun x => C.P x (C.τ (c (N'.φ k)) / x) (c (N'.φ k)))
          (closedBall (s' k) (R' k)) := by
        refine C.cont.comp (f := fun x : ℂ => (x, C.τ (c (N'.φ k)) / x, c (N'.φ k))) ?_ ?_
        · refine continuousOn_id.prod (ContinuousOn.prod ?_ continuousOn_const)
          exact continuousOn_const.div continuousOn_id fun x hx =>
            (hkP x (mem_closedBall_iff_norm.1 hx)).1
        · intro x hx
          have h2 := hkP x (mem_closedBall_iff_norm.1 hx)
          exact ⟨h2.2.2.1, h2.2.2.2.1, h2.2.1⟩
      exact h1.congr fun x _ => hPk k x
    have huq : ∀ y ∈ C.O, F.F.proj y = c (N'.φ k) → ‖C.X y - s' k‖ ≤ R' k →
        y = Pk k (C.X y) := by
      intro y hy hyp hyx
      have h2 := hkP _ hyx
      exact C.eq_of_X hy h2.2.2.2.2.1 (hyp.trans h2.2.2.2.2.2.1.symm)
        h2.2.2.2.2.2.2.1.symm h2.1
    have hsub : Rm F a c e (N'.φ k) '' S ⊆ Oo ∪ Kkᶜ := by
      rintro _ ⟨u, hu, rfl⟩
      by_cases hK' : Rm F a c e (N'.φ k) u ∈ Kk
      swap
      · exact Or.inr hK'
      obtain ⟨x, hx, hxu⟩ := hK'
      have hx' := mem_closedBall_iff_norm.1 hx
      have h2 := hkP x hx'
      rcases lt_or_eq_of_le hx' with h3 | h3
      · refine Or.inl ⟨hxu ▸ h2.2.2.2.2.1, ?_⟩
        rw [mem_preimage, ← hxu, h2.2.2.2.2.2.2.1]
        exact mem_ball_iff_norm.2 h3
      · exfalso
        obtain ⟨v, -, hxv⟩ := hsn k x hkl hx'
        obtain ⟨y, hyT, hyp, -, hyO, hyX⟩ := hk v (hbdry k x v hkl hxv h3)
        have h4 : Rm F a c e (N'.φ k) y = Pk k x := by
          refine C.eq_of_X hyO h2.2.2.2.2.1
            (((fam_Rm F a c e).proj _ y hyp).trans h2.2.2.2.2.2.1.symm) ?_ ?_
          · rw [h2.2.2.2.2.2.2.1, hyX, ← hxv]
          · rw [hyX, ← hxv]; exact h2.1
        have h5 : y = u := by
          rw [← Rm_symm F a c e (N'.φ k) y hyp, ← Rm_symm F a c e (N'.φ k) u (hSf u hu), h4, hxu]
        exact Set.disjoint_left.1 hSd hu (h5 ▸ hyT)
    have hS' : IsPreconnected (Rm F a c e (N'.φ k) '' S) :=
      hSc.image _ (((fam_Rm F a c e).cont _).mono hSf)
    have hOoK : Oo ∩ (Rm F a c e (N'.φ k) '' S) ⊆ Kk := by
      rintro y ⟨hy, u, hu, rfl⟩
      have h2 := huq _ hy.1 (hfib u hu) (mem_ball_iff_norm.1 hy.2).le
      exact ⟨_, mem_closedBall_iff_norm.2 (mem_ball_iff_norm.1 hy.2).le, h2.symm⟩
    have hall : Rm F a c e (N'.φ k) '' S ⊆ Oo := by
      intro y hy
      by_contra hyO
      have hyK : y ∈ Kkᶜ := (hsub hy).resolve_left hyO
      obtain ⟨z, hz, hzO, hzK⟩ := hS' Oo Kkᶜ hOo' hKc.isClosed.isOpen_compl hsub
        ⟨_, mem_image_of_mem _ hu₀, hE.1, mem_ball_iff_norm.2 hE.2⟩ ⟨y, hy, hyK⟩
      exact hzK (hOoK ⟨hzO, hz⟩)
    have h2 := hall (mem_image_of_mem _ hu)
    exact ⟨h2.1, mem_ball_iff_norm.1 h2.2⟩
  -- the neck at the chosen special point
  have hw1B' := hw1B
  obtain ⟨m, hm1, hm2⟩ := hw1B'
  have hmB : m ∈ B := ⟨h w1, hm1.symm, hm2.symm⟩
  have hp1 : mu F b (h w1) ∉ Sm F := (mem_branch_iff F b _).1 hw1B
  have hmp : mu F b m = mu F b (h w1) := (mu_eq_iff F b _ _).2 hm2.symm
  obtain ⟨C'⟩ := exists_nchart hg (proj_mu F b (h w1)) hp1
  set γ : Set F.T := (fun w => mu F b (h w)) '' sphere w1 r with hγ
  have hγc : IsCompact γ := (isCompact_sphere _ _).image hmuh
  have hpγ : mu F b (h w1) ∉ γ := by
    rintro ⟨w, hw, hwp⟩
    have hν := (mu_eq_iff F b _ _).1 hwp
    refine hsphB w hw ⟨h w1, fun h2 => ?_, hν⟩
    have := hinj h2
    rw [this, mem_sphere_iff_norm, sub_self, norm_zero] at hw
    exact hr0.ne hw
  obtain ⟨T0, W1, hT0, hW1, hγT, hpW, hdis⟩ := SeparatedNhds.of_isCompact_isCompact hγc
    isCompact_singleton (disjoint_singleton_right.2 hpγ)
  obtain ⟨ε1, hε1, Vn, hVn, hsm⟩ := C'.small (hW1.mem_nhds (hpW rfl))
  set ρ : ℝ := min ε1 C'.δ with hρ
  have hρ0 : 0 < ρ := lt_min hε1 C'.δpos
  have hρδ : ρ ≤ C'.δ := min_le_right _ _
  have hρε : ρ ≤ ε1 := min_le_left _ _
  set Wρ : Set F.T := (C'.O ∩ C'.X ⁻¹' ball 0 ρ) ∩ (C'.O ∩ C'.Y ⁻¹' ball 0 ρ) with hWρ
  have hWρo : IsOpen Wρ := (C'.hX.continuousOn.isOpen_inter_preimage C'.hO isOpen_ball).inter
    (C'.hY.continuousOn.isOpen_inter_preimage C'.hO isOpen_ball)
  have hpρ : mu F b (h w1) ∈ Wρ := by
    refine ⟨⟨C'.qO, ?_⟩, C'.qO, ?_⟩
    · show C'.X (mu F b (h w1)) ∈ ball (0:ℂ) ρ
      rw [C'.qX]; exact mem_ball_self hρ0
    · show C'.Y (mu F b (h w1)) ∈ ball (0:ℂ) ρ
      rw [C'.qY]; exact mem_ball_self hρ0
  obtain ⟨A, hA⟩ : ∃ A : ℕ → Set F.T, ∀ k, A k = {y | y ∈ C'.O ∧ F.F.proj y = a (N'.φ k) ∧
      ‖C'.X y‖ < ρ ∧ ‖C'.Y y‖ < ρ} := ⟨_, fun _ => rfl⟩
  have hWA : ∀ (k : ℕ) (y : F.T), y ∈ Wρ → F.F.proj y = a (N'.φ k) → y ∈ A k := by
    intro k y hy hp
    rw [hA]
    exact ⟨hy.1.1, hp, mem_ball_zero_iff.1 hy.1.2, mem_ball_zero_iff.1 hy.2.2⟩
  have hAS : ∀ᶠ k in atTop, (∀ u ∈ A k, F.F.proj u = a (N'.φ k)) ∧ IsPreconnected (A k) ∧
      Disjoint (A k) T0 := by
    filter_upwards [haφ.eventually (inter_mem (C'.hV.mem_nhds C'.bV) hVn)] with k hk
    rw [hA]
    refine ⟨fun u hu => hu.2.1, C'.neck_preconnected hk.1 hρ0 hρδ, Set.disjoint_left.2 ?_⟩
    intro y hy hyT
    have h1 := hsm (C'.X y) (C'.Y y) (F.F.proj y) (hy.2.1.symm ▸ hk.2) (hy.2.2.1.trans_le hρε)
      (hy.2.2.2.trans_le hρε)
    rw [C'.eq_P hy.1] at h1
    exact Set.disjoint_left.1 hdis hyT h1
  have hpunct : ∀ {M : Type} [TopologicalSpace M] [T1Space M] (S : Set M), S.Finite → ∀ z : M,
      ∀ᶠ y in 𝓝[≠] z, y ∉ S := by
    intro M _ _ S hS z
    have h3 : (S \ {z})ᶜ ∈ 𝓝 z :=
      (hS.subset diff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with y hy hne hyS
    exact hy ⟨hyS, hne⟩
  -- the side of the chosen point lands in the new disc
  have hA1 : ∀ᶠ k in atTop, ∃ u₀ ∈ A k, Rm F a c e (N'.φ k) u₀ ∈ C.O ∧
      ‖C.X (Rm F a c e (N'.φ k) u₀) - s' k‖ < R' k := by
    have h1 : ∀ᶠ w in 𝓝 w1, mu F b (h w) ∈ Wρ :=
      hmuh.continuousAt.preimage_mem_nhds (hWρo.mem_nhds hpρ)
    obtain ⟨w2, hw2B, hw2ρ, hw2r⟩ := ((hpunct _ hSfin w1).and
      (nhdsWithin_le_nhds (h1.and (ball_mem_nhds w1 hr0)))).exists
    have hzU : h w2 ∈ connectedComponent z₀ \ B := ⟨hK w2, hw2B⟩
    obtain ⟨y, hy, hyf⟩ := exists_approx F b (fun k => a (N'.φ k)) haφ (proj_mu F b (h w2))
    have ht : Tendsto (fun k => (k, y k)) atTop
        (Lf F (fun k => a (N'.φ k)) (mu F b (h w2))) :=
      tendsto_Lf F (fun k => k) y tendsto_id hy hyf
    have hcv := (N'.conv _ hzU).comp ht
    rw [hGh' w2 hw2B] at hcv
    filter_upwards [hy.eventually (hWρo.mem_nhds hw2ρ), hyf,
      hcv.eventually (isOpen_ball.mem_nhds hw2r), ht.eventually (N'.good _ hzU), N'.lam_ne]
      with k k1 k2 k3 k4 k5
    refine ⟨y k, hWA k _ k1 k2, k4.1, ?_⟩
    rw [hnx k _ k5, hR']
    exact mul_lt_mul_of_pos_left (mem_ball_iff_norm.1 k3) (norm_pos_iff.2 k5)
  have hAE : ∀ᶠ k in atTop, ∀ u ∈ A k, Rm F a c e (N'.φ k) u ∈ C.O ∧
      ‖C.X (Rm F a c e (N'.φ k) u) - s' k‖ < R' k := by
    filter_upwards [hspread T0 hT0 (fun w hw => hγT (mem_image_of_mem _ hw)), hAS, hA1]
      with k k1 k2 k3 u hu
    obtain ⟨u₀, hu₀, hE⟩ := k3
    exact k1 (A k) k2.1 k2.2.1 k2.2.2 u₀ hu₀ hE u hu
  -- the other side of the node
  have hmK : (h '' closedBall w1 r)ᶜ ∈ 𝓝 m := by
    refine ((isCompact_closedBall _ _).image hh.continuous).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨w, hw, hwm⟩
    have := huniq w hw (hwm.symm ▸ hmB)
    rw [this] at hwm
    exact hm1 hwm
  have hmρ : ∀ᶠ z in 𝓝 m, mu F b z ∈ Wρ :=
    (contMDiff_mu F b).continuous.continuousAt.preimage_mem_nhds
      (hWρo.mem_nhds (by rw [hmp]; exact hpρ))
  haveI := neBot_punctured m
  have hmC : ∀ᶠ z in 𝓝 m, z ∈ connectedComponent m :=
    isOpen_connectedComponent.mem_nhds mem_connectedComponent
  obtain ⟨z₂, hz2B, -, hz2ρ, hz2h⟩ := ((hpunct _ hBfin m).and (nhdsWithin_le_nhds
    (hmC.and (hmρ.and hmK)))).exists
  have hz2E : ∀ᶠ t in Lf F (fun k => a (N'.φ k)) (mu F b z₂),
      Rm F a c e (N'.φ t.1) t.2 ∈ C.O ∧
        ‖C.X (Rm F a c e (N'.φ t.1) t.2) - s' t.1‖ < R' t.1 := by
    filter_upwards [(tendsto_fst_Lf F _ _).eventually hAE,
      (tendsto_snd_Lf F _ _).eventually (hWρo.mem_nhds hz2ρ),
      eventually_Lf F (fun k => a (N'.φ k)) (mu F b z₂)] with t t1 t2 t3
    exact t1 t.2 (hWA _ _ t2 t3)
  have hz2K : z₂ ∉ connectedComponent z₀ := by
    intro hz2
    have hzU : z₂ ∈ connectedComponent z₀ \ B := ⟨hz2, hz2B⟩
    have hne := neBot_Lf F b _ haφ (proj_mu F b z₂)
    have h2 : N'.G z₂ ∈ closedBall w1 r := by
      refine isClosed_ball.mem_of_tendsto (N'.conv z₂ hzU) ?_
      filter_upwards [hz2E, (tendsto_fst_Lf F _ _).eventually N'.lam_ne] with t ht hl
      rw [mem_closedBall_iff_norm]
      have := ht.2
      rw [hnx _ _ hl, hR'] at this
      exact (lt_of_mul_lt_mul_left this (norm_nonneg _)).le
    exact hz2h ⟨_, h2, hinv' _ hzU⟩
  have hK' : ∀ z ∈ connectedComponent z₂ \ B, ∀ᶠ t in Lf F (fun k => a (N'.φ k)) (mu F b z),
      Rm F a c e (N'.φ t.1) t.2 ∈ C.O ∧
        ‖C.X (Rm F a c e (N'.φ t.1) t.2) - s' t.1‖ < R' t.1 := by
    intro z hz
    refine compl_finite_induction hBfin hz2B (fun z => ∀ᶠ t in Lf F (fun k => a (N'.φ k)) (mu F b z),
      Rm F a c e (N'.φ t.1) t.2 ∈ C.O ∧
        ‖C.X (Rm F a c e (N'.φ t.1) t.2) - s' t.1‖ < R' t.1) ?_ ?_ hz2E z hz.1 hz.2
    · intro z _ _ hz
      obtain ⟨U, hU, hev⟩ := eventually_Lf_iff F hz
      filter_upwards [(contMDiff_mu F b).continuous.continuousAt.eventually
        (eventually_mem_nhds_iff.2 hU)] with y hy
      exact lf_of_nhds hy hev
    · intro z hzc hzB hfreq
      have hzs := smooth_of_not_branch hzB
      have hzγ : mu F b z ∉ γ := by
        rintro ⟨w, hw, hwz⟩
        have h1 : h w = z := mu_smooth_unique F b (smooth_of_not_branch (hsphB w hw)) hwz
        have h2 : z ∈ connectedComponent z₀ := h1 ▸ hK w
        refine hz2K ?_
        rw [connectedComponent_eq h2, ← connectedComponent_eq hzc]
        exact mem_connectedComponent
      obtain ⟨T1, Wz, hT1, hWz, hγ1, hzW, hd1⟩ := SeparatedNhds.of_isCompact_isCompact hγc
        isCompact_singleton (disjoint_singleton_right.2 hzγ)
      obtain ⟨d, hd⟩ := exists_sdisc (proj_mu F b z) hzs (hWz.mem_nhds (hzW rfl))
      have hnear : ∀ᶠ y in 𝓝 z, y ∉ B ∧ mu F b y ∈ d.D :=
        Filter.Eventually.and (hBfin.isClosed.isOpen_compl.mem_nhds hzB)
          ((contMDiff_mu F b).continuous.continuousAt.preimage_mem_nhds (d.hD.mem_nhds d.pD))
      obtain ⟨y, hPy, -, hyD⟩ := (hfreq.and_eventually hnear).exists
      obtain ⟨yk, hyk, hykf⟩ := exists_approx F b (fun k => a (N'.φ k)) haφ (proj_mu F b y)
      have htk : Tendsto (fun k => (k, yk k)) atTop (Lf F (fun k => a (N'.φ k)) (mu F b y)) :=
        tendsto_Lf F (fun k => k) yk tendsto_id hyk hykf
      have hsp : ∀ (k : ℕ), ∀ y' ∈ d.D, F.F.proj y' = a (N'.φ k) →
          y' ∈ (fun w => d.ψ w (a (N'.φ k))) '' ball (0:ℂ) 1 := by
        intro k y' hy' hp'
        have h1 := d.right y' hy'
        rw [hp'] at h1
        exact ⟨d.κ y', ball_subset_ball (by norm_num) h1.2.1, h1.2.2⟩
      have hall : ∀ᶠ k in atTop, ∀ u ∈ (fun w => d.ψ w (a (N'.φ k))) '' ball (0:ℂ) 1,
          Rm F a c e (N'.φ k) u ∈ C.O ∧ ‖C.X (Rm F a c e (N'.φ k) u) - s' k‖ < R' k := by
        filter_upwards [hspread T1 hT1 (fun w hw => hγ1 (mem_image_of_mem _ hw)),
          haφ.eventually (d.hW.mem_nhds d.bW), hyk.eventually (d.hD.mem_nhds hyD), hykf,
          htk.eventually hPy] with k hsk hkW hkD hkf hkE u hu
        refine hsk _ ?_ ?_ ?_ (yk k) (hsp k _ hkD hkf) hkE u hu
        · rintro _ ⟨w, hw, rfl⟩
          exact (d.mem _ hkW w hw).1
        · exact (convex_ball (0:ℂ) 1).isPreconnected.image _ fun w hw =>
            (d.holo _ hkW w hw).continuousAt.continuousWithinAt
        · refine Set.disjoint_left.2 ?_
          rintro _ ⟨w, hw, rfl⟩ hT
          exact Set.disjoint_left.1 hd1 hT (hd _ hkW w hw)
      refine lf_of_nhds (d.hD.mem_nhds d.pD) ?_
      filter_upwards [hall] with k hk y' hy' hp'
      exact hk _ (hsp k y' hy' hp')
  refine ⟨N'.φ, N'.hφ, z₂, s', R', hz2B, ?_, ?_, hK', ?_, ?_⟩
  · intro z hz
    refine tendsto_def.2 fun W hW => ?_
    filter_upwards [hK' z hz, (tendsto_fst_Lf F _ _).eventually (hP W hW),
      eventually_Lf F (fun k => a (N'.φ k)) (mu F b z)] with t tE tP tp
    have h1 := tP _ tE.2.le
    have hfib : F.F.proj (Rm F a c e (N'.φ t.1) t.2) = c (N'.φ t.1) :=
      (fam_Rm F a c e).proj _ _ tp
    have h2 := C.eq_of_X tE.1 h1.2.2.2.2.1 (hfib.trans h1.2.2.2.2.2.1.symm)
      h1.2.2.2.2.2.2.1.symm h1.1
    show Rm F a c e (N'.φ t.1) t.2 ∈ W
    exact Set.mem_of_eq_of_mem h2 h1.2.2.2.2.2.2.2
  · filter_upwards [hz2E, (tendsto_fst_Lf F _ _).eventually N'.lam_ne] with t tE tl
    exact hxne _ _ tl tE.2.le
  · filter_upwards [hincl, N'.lam_ne] with k hk hl x hx
    obtain ⟨v, hv1, hxv⟩ := hsn k x hl (mem_ball_iff_norm.1 hx).le
    rw [hxv]
    exact mem_ball_iff_norm.2 (hk v hv1)
  · have h1 := N'.conv z₀ ⟨mem_connectedComponent, h₀⟩
    rw [N'.base] at h1
    have h2 : (closedBall w1 r)ᶜ ∈ 𝓝 (0:ℂ) := by
      refine isClosed_ball.isOpen_compl.mem_nhds fun hc' => ?_
      rw [mem_closedBall_iff_norm, zero_sub, norm_neg] at hc'
      exact absurd hw1n (not_lt.2 hc')
    filter_upwards [h1.eventually h2, (tendsto_fst_Lf F _ _).eventually N'.lam_ne] with t t1 tl tE
    have := tE.2
    rw [hnx _ _ tl, hR'] at this
    exact t1 (mem_closedBall_iff_norm.2 (lt_of_mul_lt_mul_left this (norm_nonneg _)).le)

/-- The descent cannot go on, as the central fibre has finitely many components. -/
theorem descent (hg : stableRange g n) {b : F.B} {q : F.T} (C : NChart F b q) (m : ℕ) :
    ∀ (a c : ℕ → F.B) (e : ∀ k, MarkedCurve.Iso (F.obj (a k)).val (F.obj (c k)).val)
      (z₀ : (F.obj b).val.curve.N) (s : ℕ → ℂ) (R : ℕ → ℝ)
      (V : Finset (ConnectedComponents (F.obj b).val.curve.N)),
      Tendsto a atTop (𝓝 b) → Tendsto c atTop (𝓝 b) →
      Nat.card (ConnectedComponents (F.obj b).val.curve.N) - V.card = m →
      z₀ ∉ (F.obj b).val.curve.branchPoints →
      (∀ z ∈ connectedComponent z₀ \ (F.obj b).val.curve.branchPoints,
        Tendsto (fun t : ℕ × F.T => Rm F a c e t.1 t.2) (Lf F a (mu F b z)) (𝓝 q)) →
      (∀ᶠ t in Lf F a (mu F b z₀), C.X (Rm F a c e t.1 t.2) ≠ 0) →
      (∀ z ∈ connectedComponent z₀ \ (F.obj b).val.curve.branchPoints,
        ∀ᶠ t in Lf F a (mu F b z),
          Rm F a c e t.1 t.2 ∈ C.O ∧ ‖C.X (Rm F a c e t.1 t.2) - s t.1‖ < R t.1) →
      (∀ v ∈ V, ∃ z, ConnectedComponents.mk z = v ∧ z ∉ (F.obj b).val.curve.branchPoints ∧
        ∀ᶠ t in Lf F a (mu F b z),
          ¬ (Rm F a c e t.1 t.2 ∈ C.O ∧ ‖C.X (Rm F a c e t.1 t.2) - s t.1‖ < R t.1)) →
      False := by
  refine Nat.strong_induction_on m fun m ih => ?_
  intro a c e z₀ s R V ha hc hm h₀ hTo hX hdisc hV
  classical
  haveI := finite_components (F := F) b
  obtain ⟨N⟩ := exists_norm a c e ha C h₀ hTo hX
  obtain ⟨ψ, hψ, z₂, s', R', h₂, hTo', hX', hdisc', hincl, hout⟩ :=
    step hg C a c e ha hc z₀ h₀ s R hTo hdisc N
  have hψt := hψ.tendsto_atTop
  have hmem : ConnectedComponents.mk z₀ ∉ V := by
    intro hc'
    obtain ⟨z, hz, hzB, hev⟩ := hV _ hc'
    have hzc : z ∈ connectedComponent z₀ := ConnectedComponents.coe_eq_coe'.1 hz
    have := neBot_Lf F b a ha (proj_mu F b z)
    obtain ⟨t, h1, h2⟩ := (hev.and (hdisc z ⟨hzc, hzB⟩)).exists
    exact h1 h2
  have hcard : (insert (ConnectedComponents.mk z₀) V).card = V.card + 1 :=
    Finset.card_insert_of_not_mem hmem
  have hle : (insert (ConnectedComponents.mk z₀) V).card ≤
      Nat.card (ConnectedComponents (F.obj b).val.curve.N) := by
    haveI := Fintype.ofFinite (ConnectedComponents (F.obj b).val.curve.N)
    rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ _
  refine ih (Nat.card (ConnectedComponents (F.obj b).val.curve.N) -
      (insert (ConnectedComponents.mk z₀) V).card) (by omega) (fun k => a (ψ k))
    (fun k => c (ψ k)) (fun k => e (ψ k)) z₂ s' R' (insert (ConnectedComponents.mk z₀) V)
    (ha.comp hψt) (hc.comp hψt) rfl h₂ hTo' hX' hdisc' ?_
  intro v hv
  rcases Finset.mem_insert.1 hv with rfl | hv
  · exact ⟨z₀, rfl, h₀, hout⟩
  · obtain ⟨z, hz, hzB, hev⟩ := hV v hv
    refine ⟨z, hz, hzB, ?_⟩
    filter_upwards [(lf_sub a hψt _).eventually hev, (tendsto_fst_Lf F _ _).eventually hincl]
      with t t1 t2 t3
    exact t1 ⟨t3.1, mem_ball_iff_norm.1 (t2 (mem_ball_iff_norm.2 t3.2))⟩

/-- The limit of the isomorphisms does not send a smooth point of the central fibre to a node. -/
theorem limit_smooth : ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B)
    (a c : ℕ → F.B), Tendsto a atTop (𝓝 b) → Tendsto c atTop (𝓝 b) →
    ∀ e : ∀ k, MarkedCurve.Iso (F.obj (a k)).val (F.obj (c k)).val,
    ∀ f : F.T → F.T,
    (∀ p : F.T, F.F.proj p = b → p ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
      F.F.proj (f p) = b ∧
      ∀ x : ∀ k, (F.obj (a k)).val.curve.C,
        Tendsto (fun k => (F.realise (a k) (x k)).val) atTop (𝓝 p) →
        Tendsto (fun k => (F.realise (c k) ((e k).hom (x k))).val) atTop (𝓝 (f p))) →
    ∀ h : F.T → F.T,
    (∀ q : F.T, F.F.proj q = b → q ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
      F.F.proj (h q) = b ∧
      ∀ y : ∀ k, (F.obj (c k)).val.curve.C,
        Tendsto (fun k => (F.realise (c k) (y k)).val) atTop (𝓝 q) →
        Tendsto (fun k => (F.realise (a k) ((e k).hom.symm (y k))).val) atTop (𝓝 (h q))) →
    ∀ p : F.T, F.F.proj p = b → p ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
      f p ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) := by
  intro g n hg F b a c ha hc e f hf _ _ p hp hs
  letI := F.geom.total_hausdorff
  by_contra hn
  change p ∈ Sm F at hs
  change f p ∉ Sm F at hn
  have hTo : ∀ p, F.F.proj p = b → p ∈ Sm F → F.F.proj (f p) = b ∧
      Tendsto (fun z : ℕ × F.T => Rm F a c e z.1 z.2) (Lf F a p) (𝓝 (f p)) := by
    intro p hp hs
    refine ⟨(hf p hp hs).1, tendsto_of_full F b a ha (Rm F a c e) hp fun y hy hyp => ?_⟩
    set x : ∀ k, (F.obj (a k)).val.curve.C := fun k => (F.realise (a k)).symm ⟨y k, hy k⟩ with hx
    have hxy : ∀ k, (F.realise (a k) (x k)).val = y k := fun k => by
      simp only [hx, Homeomorph.apply_symm_apply]
    have h1 := (hf p hp hs).2 x (hyp.congr fun k => (hxy k).symm)
    refine h1.congr fun k => ?_
    rw [← hxy k, Rm_realise]
  obtain ⟨z₀, hz₀⟩ := mu_surj F b hp
  have hz₀s : mu F b z₀ ∈ Sm F := hz₀.symm ▸ hs
  have h₀ : z₀ ∉ (F.obj b).val.curve.branchPoints := fun h => (mem_branch_iff F b z₀).1 h hz₀s
  have hq := (hTo p hp hs).1
  obtain ⟨C⟩ := exists_nchart hg hq hn
  have hKq : ∀ z ∈ connectedComponent z₀ \ (F.obj b).val.curve.branchPoints,
      Tendsto (fun t : ℕ × F.T => Rm F a c e t.1 t.2) (Lf F a (mu F b z)) (𝓝 (f p)) := by
    intro z hz
    have hsz := smooth_of_not_branch hz.2
    have h1 := (hTo _ (proj_mu F b z) hsz).2
    have h2 : f (mu F b z) = f (mu F b z₀) :=
      collapse_constant g n hg F b a c ha hc e f hf z₀ z hz.1 hz₀s hsz
        (show f (mu F b z₀) ∉ Sm F by rw [hz₀]; exact hn)
    rw [h2, hz₀] at h1
    exact h1
  obtain ⟨W₀, hW₀, hW₀ev⟩ := eventually_Lf_iff F
    ((hKq z₀ ⟨mem_connectedComponent, h₀⟩).eventually (C.hO.mem_nhds C.qO))
  obtain ⟨d, hd⟩ := exists_sdisc (proj_mu F b z₀) hz₀s hW₀
  have hdO : ∀ᶠ k in atTop, a k ∈ d.W ∧ ∀ w ∈ ball (0:ℂ) 1,
      Rm F a c e k (d.ψ w (a k)) ∈ C.O := by
    filter_upwards [ha.eventually (d.hW.mem_nhds d.bW), hW₀ev] with k hk hk'
    exact ⟨hk, fun w hw => hk' _ (hd _ hk w hw) (d.mem _ hk w hw).1⟩
  -- one of the two node coordinates has no zero on the disc
  have hdich : ∀ᶠ k in atTop,
      (∀ w ∈ ball (0:ℂ) 1, C.X (Rm F a c e k (d.ψ w (a k))) ≠ 0) ∨
      (∀ w ∈ ball (0:ℂ) 1, C.Y (Rm F a c e k (d.ψ w (a k))) ≠ 0) := by
    filter_upwards [hdO] with k hk
    have hXd := differentiableOn_along F e d C.hO C.hX hk.1 hk.2
    have hYd := differentiableOn_along F e d C.hO C.hY hk.1 hk.2
    have hprod : ∀ w ∈ ball (0:ℂ) 1, C.X (Rm F a c e k (d.ψ w (a k))) *
        C.Y (Rm F a c e k (d.ψ w (a k))) = C.τ (c k) := by
      intro w hw
      have h2 := (C.mem _ (hk.2 w hw)).2.2.2
      rwa [(fam_Rm F a c e).proj k _ (d.mem _ hk.1 w hw).1] at h2
    have hnn : ∀ w ∈ ball (0:ℂ) 1, C.X (Rm F a c e k (d.ψ w (a k))) = 0 →
        C.Y (Rm F a c e k (d.ψ w (a k))) = 0 → False := fun w hw hx hy =>
      (C.node _ (hk.2 w hw)).2 ⟨hx, hy⟩
        (Rm_smooth F a c e k _ (d.mem _ hk.1 w hw).1 (d.mem _ hk.1 w hw).2)
    by_cases hτ : C.τ (c k) = 0
    · by_cases hXz : EqOn (fun w => C.X (Rm F a c e k (d.ψ w (a k)))) 0 (ball (0:ℂ) 1)
      · exact Or.inr fun w hw hy => hnn w hw (hXz hw) hy
      · have hYz := eqOn_zero_of_mul hYd hXd (fun w hw => (hprod w hw).trans hτ) hXz
        exact Or.inl fun w hw hx => hnn w hw hx (hYz hw)
    · exact Or.inl fun w hw hx => hτ (by rw [← hprod w hw, hx, zero_mul])
  have hfin : ∀ C₁ : NChart F b (f p), (∃ᶠ k in atTop, a k ∈ d.W ∧
      ∀ w ∈ ball (0:ℂ) 1, C₁.X (Rm F a c e k (d.ψ w (a k))) ≠ 0) → False := by
    intro C₁ hfr
    obtain ⟨ψ, hψ, hψX⟩ := extraction_of_frequently_atTop hfr
    have hψt := hψ.tendsto_atTop
    refine descent hg C₁ _ (fun k => a (ψ k)) (fun k => c (ψ k)) (fun k => e (ψ k)) z₀
      (fun _ => 0) (fun _ => C₁.δ) ∅ (ha.comp hψt) (hc.comp hψt) rfl h₀ ?_ ?_ ?_ (by simp)
    · intro z hz
      exact (hKq z hz).comp (lf_sub a hψt _)
    · refine lf_of_nhds (d.hD.mem_nhds d.pD) (Eventually.of_forall fun k y hy hp' => ?_)
      have hp'' : F.F.proj y = a (ψ k) := hp'
      have h1 := d.right y hy
      rw [hp''] at h1
      have h2 := (hψX k).2 _ (ball_subset_ball (by norm_num) h1.2.1)
      rw [h1.2.2] at h2
      exact h2
    · intro z hz
      have h1 := (lf_sub a hψt _).eventually ((hKq z hz).eventually (C₁.hO.mem_nhds C₁.qO))
      refine h1.mono fun t ht => ⟨ht, ?_⟩
      rw [sub_zero]; exact (C₁.mem _ ht).2.1
  have h3 : (∃ᶠ k in atTop, a k ∈ d.W ∧
        ∀ w ∈ ball (0:ℂ) 1, C.X (Rm F a c e k (d.ψ w (a k))) ≠ 0) ∨
      (∃ᶠ k in atTop, a k ∈ d.W ∧
        ∀ w ∈ ball (0:ℂ) 1, C.Y (Rm F a c e k (d.ψ w (a k))) ≠ 0) := by
    rw [← frequently_or_distrib]
    refine Eventually.frequently ?_
    filter_upwards [hdich, hdO] with k hk hk'
    exact hk.imp (fun h => ⟨hk'.1, h⟩) (fun h => ⟨hk'.1, h⟩)
  rcases h3 with h3 | h3
  · exact hfin C h3
  · exact hfin C.swap h3

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Core
