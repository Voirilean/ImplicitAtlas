import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck.Energy

/-! Limit arguments on discs and on long annuli, and lifting of sequences along open maps. -/
noncomputable section
open scoped Manifold ContDiff ENNReal NNReal Topology
open MeasureTheory Filter

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck

open ImplicitAtlas.Full ImplicitAtlas.Full.GW

theorem eq_of_mem_closure_diagonal {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {P Q : X} (h : ∀ N : Set (X × X), IsOpen N → Set.diagonal X ⊆ N → (P, Q) ∈ closure N) :
    P = Q := by
  by_contra hne
  have hd : Disjoint (Set.diagonal X) ({(P, Q)} : Set (X × X)) :=
    Set.disjoint_singleton_right.2 hne
  obtain ⟨U, V, hU, hV, hdU, hPV, hUV⟩ := normal_separation isClosed_diagonal
    isClosed_singleton hd
  have h1 := h U hU hdU
  obtain ⟨x, hxV, hxU⟩ := mem_closure_iff.1 h1 V hV (hPV rfl)
  exact Set.disjoint_left.1 hUV hxU hxV

/-- A space charted on a first countable space is first countable. -/
theorem firstCountable_of_charts (H : Type*) {M : Type*} [TopologicalSpace H]
    [FirstCountableTopology H] [TopologicalSpace M] [ChartedSpace H M] :
    FirstCountableTopology M := by
  constructor
  intro x
  rw [← (chartAt H x).symm_map_nhds_eq (mem_chart_source H x)]
  infer_instance

/-- Sequences converging to the image of a point lift along open maps, on a subsequence. -/
theorem exists_lift_seq {T Y : Type*} [TopologicalSpace T] [FirstCountableTopology T]
    [TopologicalSpace Y] {f : T → Y} (hf : IsOpenMap f) {t0 : T} {y : ℕ → Y}
    (hy : Tendsto y atTop (𝓝 (f t0))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ t : ℕ → T, Tendsto t atTop (𝓝 t0) ∧ ∀ j, f (t j) = y (φ j) := by
  set F : Filter (T × ℕ) := (𝓝 t0 ×ˢ atTop) ⊓ 𝓟 {p | f p.1 = y p.2} with hF
  haveI : NeBot F := by
    rw [hF, inf_principal_neBot_iff]
    intro U hU
    obtain ⟨V, hV, I, hI, hVI⟩ := mem_prod_iff.1 hU
    have h1 : ∀ᶠ m in atTop, y m ∈ f '' V := hy (hf.image_mem_nhds hV)
    obtain ⟨m, ⟨t, ht, hty⟩, hm⟩ := (h1.and (eventually_iff.2 hI)).exists
    exact ⟨(t, m), hVI ⟨ht, hm⟩, hty⟩
  obtain ⟨s, hs⟩ := exists_seq_tendsto F
  have hs1 : Tendsto (fun j => (s j).1) atTop (𝓝 t0) :=
    tendsto_fst.comp (hs.mono_right inf_le_left)
  have hs2 : Tendsto (fun j => (s j).2) atTop atTop :=
    tendsto_snd.comp (hs.mono_right inf_le_left)
  have hs3 : ∀ᶠ j in atTop, f (s j).1 = y (s j).2 :=
    hs (mem_inf_of_right (mem_principal_self _))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hs3
  have hs4 : Tendsto (fun j => (s (j + N)).2) atTop atTop :=
    hs2.comp (tendsto_add_atTop_nat N)
  obtain ⟨ψ, hψ, hψ2⟩ := strictMono_subseq_of_tendsto_atTop hs4
  refine ⟨fun j => (s (ψ j + N)).2, hψ2, fun j => (s (ψ j + N)).1,
    hs1.comp ((tendsto_add_atTop_nat N).comp hψ.tendsto_atTop),
    fun j => hN _ (Nat.le_add_left _ _)⟩

/-- Infinitely many terms of a sequence in a finite type agree. -/
theorem exists_constant_subseq {G : Type*} [Finite G] (γ : ℕ → G) :
    ∃ (g : G) (ψ : ℕ → ℕ), StrictMono ψ ∧ ∀ j, γ (ψ j) = g := by
  have h : ∃ g, ∃ᶠ j in atTop, γ j = g := by
    by_contra h
    have h1 : ∀ g, ∀ᶠ j in atTop, γ j ≠ g := fun g =>
      not_frequently.1 (not_exists.1 h g)
    obtain ⟨j, hj⟩ := (eventually_all.2 h1).exists
    exact hj (γ j) rfl
  obtain ⟨g, hg⟩ := h
  obtain ⟨ψ, hψ, hψg⟩ := extraction_of_frequently_atTop hg
  exact ⟨g, ψ, hψ, hψg⟩

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} (J : TameJ M)

theorem localEnergy_set_mono (u : ℂ → X) {V W : Set ℂ} (h : V ⊆ W) :
    localEnergy J u V ≤ localEnergy J u W :=
  lintegral_mono_set h

theorem holomorphicOn_subset {u : ℂ → X} {U V : Set ℂ} (h : HolomorphicOn J u U) (hV : V ⊆ U) :
    HolomorphicOn J u V :=
  ⟨h.1.mono hV, fun w hw => h.2 w (hV hw)⟩

theorem energyDensity_congr {u v : ℂ → X} {D : Set ℂ} (hD : IsOpen D) (h : Set.EqOn u v D)
    {w : ℂ} (hw : w ∈ D) : energyDensity J u w = energyDensity J v w := by
  have hev : u =ᶠ[𝓝 w] v := by
    filter_upwards [hD.mem_nhds hw] with t ht using h ht
  have hd := hev.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, E))
  have hv := hev.eq_of_nhds
  unfold energyDensity
  rw [hd, hv]

theorem localEnergy_congr {u v : ℂ → X} {D : Set ℂ} (hD : IsOpen D) (h : Set.EqOn u v D) :
    localEnergy J u D = localEnergy J v D := by
  unfold localEnergy
  refine setLIntegral_congr_fun hD.measurableSet (Eventually.of_forall fun w hw => ?_)
  rw [energyDensity_congr J hD h hw]

theorem holomorphicOn_congr {u v : ℂ → X} {D : Set ℂ} (hD : IsOpen D) (h : Set.EqOn v u D)
    (hu : HolomorphicOn J u D) : HolomorphicOn J v D := by
  refine ⟨hu.1.congr h, fun w hw => ?_⟩
  have hev : v =ᶠ[𝓝 w] u := by
    filter_upwards [hD.mem_nhds hw] with t ht using h ht
  have hd := hev.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, E))
  have hv := hev.eq_of_nhds
  rw [hd, hv]
  exact hu.2 w hw

/-- Removal of the singularity of a map which is already continuous there. -/
theorem holomorphicOn_of_punctured (hL : LocalFacts J) {u : ℂ → X}
    (hc : ContinuousOn u (Metric.ball 0 1))
    (hu : HolomorphicOn J u (Metric.ball 0 1 \ {0})) {η : ℝ≥0∞} (hη : η < ⊤)
    (he : localEnergy J u (Metric.ball 0 1 \ {0}) ≤ η) :
    HolomorphicOn J u (Metric.ball 0 1) ∧ localEnergy J u (Metric.ball 0 1) ≤ η := by
  haveI := M.hausdorff
  obtain ⟨v, hv, hvu⟩ := hL.removable u hu (lt_of_le_of_lt he hη)
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hv0 : v 0 = u 0 := by
    have h1 : Tendsto v (𝓝[≠] 0) (𝓝 (v 0)) :=
      ((hv.1.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds h0)).tendsto).mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto u (𝓝[≠] 0) (𝓝 (u 0)) :=
      ((hc.continuousAt (Metric.isOpen_ball.mem_nhds h0)).tendsto).mono_left nhdsWithin_le_nhds
    have h3 : v =ᶠ[𝓝[≠] 0] u := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds h0),
        self_mem_nhdsWithin] with t ht ht0 using hvu ⟨ht, ht0⟩
    exact tendsto_nhds_unique (h1.congr' h3) h2
  have huv : Set.EqOn u v (Metric.ball 0 1) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      exact hv0.symm
    · exact (hvu ⟨ht, ht0⟩).symm
  refine ⟨holomorphicOn_congr J Metric.isOpen_ball huv hv, le_trans (le_of_eq ?_) he⟩
  unfold localEnergy
  refine setLIntegral_congr ?_
  exact (diff_null_ae_eq_self (measure_singleton (0 : ℂ))).symm

/-- Small energy discs: points tending to the centre have the same limit values. -/
theorem disc_limit (hL : LocalFacts J) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (hmv : ∀ (u : ℂ → X) (z : ℂ) (r : ℝ), 0 < r → HolomorphicOn J u (Metric.ball z r) →
      localEnergy J u (Metric.ball z r) ≤ ENNReal.ofReal δ →
      energyDensity J u z ≤ C * (localEnergy J u (Metric.ball z r)).toReal / r ^ 2)
    {v : ℕ → ℂ → X} {x x' : ℕ → ℂ} {P Q : X}
    (hv : ∀ᶠ m in atTop, HolomorphicOn J (v m) (Metric.ball 0 1) ∧
      localEnergy J (v m) (Metric.ball 0 1) ≤ ENNReal.ofReal δ)
    (hx : Tendsto x atTop (𝓝 0)) (hx' : Tendsto x' atTop (𝓝 0))
    (hP : Tendsto (fun m => v m (x m)) atTop (𝓝 P))
    (hQ : Tendsto (fun m => v m (x' m)) atTop (𝓝 Q)) : P = Q := by
  haveI := M.compact
  haveI := M.hausdorff
  obtain ⟨N, hN⟩ := eventually_atTop.1 hv
  have hsh := tendsto_add_atTop_nat N
  have hsub : ∀ t ∈ Metric.ball (0 : ℂ) (1 / 2), Metric.ball t (1 / 2) ⊆ Metric.ball 0 1 := by
    intro t ht s hs
    rw [Metric.mem_ball] at ht hs ⊢
    calc dist s 0 ≤ dist s t + dist t 0 := dist_triangle _ _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add hs ht
      _ = 1 := by norm_num
  have hB : ∀ m, ∀ t ∈ Metric.ball (0 : ℂ) (1 / 2),
      energyDensity J (v (m + N)) t ≤ C * δ / (1 / 2) ^ 2 := by
    intro m t ht
    have h := hN (m + N) (Nat.le_add_left _ _)
    have he : localEnergy J (v (m + N)) (Metric.ball t (1 / 2)) ≤ ENNReal.ofReal δ :=
      (localEnergy_set_mono J _ (hsub t ht)).trans h.2
    refine (hmv _ t (1 / 2) (by norm_num) (holomorphicOn_subset J h.1 (hsub t ht)) he).trans ?_
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC.le) (by positivity)
    exact ENNReal.toReal_le_of_le_ofReal hδ.le he
  have hhalf : Metric.ball (0 : ℂ) (1 / 2) ⊆ Metric.ball 0 1 :=
    Metric.ball_subset_ball (by norm_num)
  obtain ⟨φ, w, hφ, hw, hconv, -⟩ := hL.compactness (Metric.ball 0 (1 / 2)) Metric.isOpen_ball
    (fun m => v (m + N)) _ (fun m => holomorphicOn_subset J (hN _ (Nat.le_add_left _ _)).1 hhalf)
    hB
  have hK : Metric.closedBall (0 : ℂ) (1 / 4) ⊆ Metric.ball 0 (1 / 2) :=
    Metric.closedBall_subset_ball (by norm_num)
  have hw0 : ContinuousAt w 0 :=
    hw.1.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
  have key : ∀ (y : ℕ → ℂ) (R : X), Tendsto y atTop (𝓝 0) →
      Tendsto (fun m => v m (y m)) atTop (𝓝 R) → R = w 0 := by
    intro y R hy hR
    refine eq_of_mem_closure_diagonal fun U hU hdU => ?_
    have hy' : Tendsto (fun k => y (φ k + N)) atTop (𝓝 0) :=
      hy.comp (hsh.comp hφ.tendsto_atTop)
    have h1 : Tendsto (fun k => (v (φ k + N) (y (φ k + N)), w (y (φ k + N)))) atTop
        (𝓝 (R, w 0)) :=
      (hR.comp (hsh.comp hφ.tendsto_atTop)).prod_mk_nhds (hw0.tendsto.comp hy')
    refine mem_closure_of_tendsto h1 ?_
    have h2 := hconv _ (isCompact_closedBall 0 (1 / 4)) hK U hU hdU
    have h3 : ∀ᶠ k in atTop, y (φ k + N) ∈ Metric.closedBall (0 : ℂ) (1 / 4) :=
      hy' (Metric.closedBall_mem_nhds 0 (by norm_num))
    filter_upwards [h2, h3] with k hk hk3 using hk _ hk3
  exact (key x P hx hP).trans (key x' Q hx' hQ).symm

/-- Long annuli of small energy: points deep in the neck have the same limit values. -/
theorem neck_limit {δ : ℝ}
    (hneck : ∀ N : Set (X × X), IsOpen N → Set.diagonal X ⊆ N →
      ∃ T : ℝ, 0 < T ∧ ∀ (u : ℂ → X) (r R : ℝ), 0 < r →
        HolomorphicOn J u {z | r < ‖z‖ ∧ ‖z‖ < R} →
        localEnergy J u {z | r < ‖z‖ ∧ ‖z‖ < R} ≤ ENNReal.ofReal δ →
        ∀ z w : ℂ, Real.exp T * r < ‖z‖ → ‖z‖ < Real.exp (-T) * R →
          Real.exp T * r < ‖w‖ → ‖w‖ < Real.exp (-T) * R → (u z, u w) ∈ N)
    {v : ℕ → ℂ → X} {ρ : ℕ → ℝ} {r : ℝ} (hr : 0 < r) {x x' : ℕ → ℂ} {P Q : X}
    (hv : ∀ᶠ m in atTop, 0 < ρ m ∧ HolomorphicOn J (v m) {z | ρ m < ‖z‖ ∧ ‖z‖ < r} ∧
      localEnergy J (v m) {z | ρ m < ‖z‖ ∧ ‖z‖ < r} ≤ ENNReal.ofReal δ)
    (hx : Tendsto x atTop (𝓝 0)) (hx' : Tendsto x' atTop (𝓝 0))
    (hx0 : ∀ᶠ m in atTop, x m ≠ 0) (hx0' : ∀ᶠ m in atTop, x' m ≠ 0)
    (hρ : Tendsto (fun m => ρ m / ‖x m‖) atTop (𝓝 0))
    (hρ' : Tendsto (fun m => ρ m / ‖x' m‖) atTop (𝓝 0))
    (hP : Tendsto (fun m => v m (x m)) atTop (𝓝 P))
    (hQ : Tendsto (fun m => v m (x' m)) atTop (𝓝 Q)) : P = Q := by
  haveI := M.compact
  haveI := M.hausdorff
  refine eq_of_mem_closure_diagonal fun N hN hdN => ?_
  obtain ⟨T, hT, h⟩ := hneck N hN hdN
  refine mem_closure_of_tendsto (hP.prod_mk_nhds hQ) ?_
  have deep : ∀ y : ℕ → ℂ, Tendsto y atTop (𝓝 0) → (∀ᶠ m in atTop, y m ≠ 0) →
      Tendsto (fun m => ρ m / ‖y m‖) atTop (𝓝 0) →
      ∀ᶠ m in atTop, Real.exp T * ρ m < ‖y m‖ ∧ ‖y m‖ < Real.exp (-T) * r := by
    intro y hy hy0 hyρ
    have h1 : ∀ᶠ m in atTop, ρ m / ‖y m‖ < Real.exp (-T) :=
      hyρ (Iio_mem_nhds (Real.exp_pos _))
    have h2 : ∀ᶠ m in atTop, ‖y m‖ < Real.exp (-T) * r := by
      have h3 : Tendsto (fun m => ‖y m‖) atTop (𝓝 0) := by simpa using hy.norm
      exact h3 (Iio_mem_nhds (mul_pos (Real.exp_pos _) hr))
    filter_upwards [h1, h2, hy0] with m m1 m2 m3
    refine ⟨?_, m2⟩
    rw [div_lt_iff₀ (norm_pos_iff.2 m3), Real.exp_neg] at m1
    have h4 := mul_lt_mul_of_pos_left m1 (Real.exp_pos T)
    rwa [← mul_assoc, mul_inv_cancel₀ (Real.exp_pos T).ne', one_mul] at h4
  filter_upwards [hv, deep x hx hx0 hρ, deep x' hx' hx0' hρ'] with m hm h1 h2
  exact h _ _ _ hm.1 hm.2.1 hm.2.2 _ _ h1.1 h1.2 h2.1 h2.2

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck
end
