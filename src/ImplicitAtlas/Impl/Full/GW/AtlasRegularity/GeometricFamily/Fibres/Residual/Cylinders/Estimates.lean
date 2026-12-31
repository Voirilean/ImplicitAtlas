import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders.EstimatesVar

/-!
# Single-Side Remainder Estimate and Unified Cylinder Side Theorem

Proves:
- `side_rem_bound`: `∀ ε > 0, ∀ᶠ x in 𝓝 0, ∃ s, SidePiece g p j b (raw - raw 0 - variation) s ∧ s ≤ ε * ‖x‖ ^ 2`,
  using `hadamard_second` on `matA1`, `hadamard_first` on `matA2`, and a single uniform
  `goodReg_comp_smooth` on `K_u ×ˢ closedBall 0 (ρ / 2)`.
- `side_estimates`: bundles all four assertions for one valid cylinder side `(j, b)`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.GW.AtlasFamilyFibresResidual
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Assemble

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders

set_option maxHeartbeats 2500000

/-- Second-order remainder estimate on a single valid cylinder side `(j, b)`:
`s ≤ C_rem * ‖x‖ ^ 4 = o(‖x‖ ^ 2)` as `x → 0`. -/
theorem side_rem_bound {I : Context} {g : G I} {S : FiberSpaces g}
    {p : g.D.P} {t : Picks S p} {R : ℝ}
    (hg : g.Good) (hp : p ∈ g.D.Ω) (hR : 0 < R) (hW : Window S p t R)
    (hCh : ∀ a, ∀ z ∈ buffer g p a, ∃ c, Changes g p a c z)
    (hSp : S.SpacesAt p) {C_sob : ℝ} (hC_sob : 0 < C_sob)
    (hSob : ∀ ξ : S.X p, ∀ j : Fin g.D.N,
      let a := p.1 j
      let f := g.neckField p (S.fld p ξ) j
      let kind := if a = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length a)
      ∃ c, kind.IsConstant (f true) c ∧ ‖c‖ ≤ C_sob * ‖ξ‖ ∧
        ∀ b (y : PlaneCoord), valid a (y 1) → ∀ l : ℕ, l + 2 ≤ g.D.k →
          ‖iteratedFDeriv ℝ l (fun z => f b z - c) y‖ ≤
            C_sob * Real.exp (-g.D.δ * kind.region.distance y) * ‖ξ‖)
    (j : Fin g.D.N) (b : Bool) (hb : p.1 j = 0 ∨ b = true) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝 (0 : S.X p),
      ∃ s : ℝ, SidePiece g p j b (raw S p t x - raw S p t 0 - variation S p t x) s ∧
        s ≤ ε * ‖x‖ ^ 2 := by
  have hk : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  set r := sideRegion g p j
  set u₀ : PlaneCoord → I.R := flatPlane g p j b
  obtain ⟨U_base, K_u, M_u, L_u, hU_open, hU_sub, hU_sm, hU_u, hU_per, hK_u_cpt, hK_u_dom,
    hK_u_mem, hM_u_nn, hL_u_nn, hu_reg, hu_dec⟩ := flatPlane_data hg hp j b
  have hξ_all := neckField_data hg hp hCh hSp hC_sob hSob j b hb
  have hu_diff : ∀ y : PlaneCoord, valid (p.1 j) (y 1) → DifferentiableAt ℝ u₀ y := fun y hy =>
    (hU_sm.contDiffAt (hU_open.mem_nhds (hU_sub hy))).differentiableAt (by simp)
  have hξ_diff : ∀ (x : S.X p) (y : PlaneCoord), valid (p.1 j) (y 1) →
      DifferentiableAt ℝ (g.neckField p (S.fld p x) j b) y := fun x y hy =>
    ((hξ_all x).1 y hy).differentiableAt (by norm_cast; omega)
  -- Product neighborhood `U₁ ×ˢ ball 0 ρ ⊆ nodeDom g j` around `K_u ×ˢ {0}`
  have hK0_cpt : IsCompact (K_u ×ˢ ({(0 : I.R)} : Set I.R)) := hK_u_cpt.prod isCompact_singleton
  have hK0_sub : K_u ×ˢ ({(0 : I.R)} : Set I.R) ⊆ nodeDom g j := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    rcases mem_singleton_iff.mp hv with rfl
    exact hK_u_dom u hu
  obtain ⟨ρ, hρ_pos, hthick⟩ := hK0_cpt.exists_thickening_subset_open (nodeDom_isOpen hg j) hK0_sub
  let U₁ : Set I.R := Metric.thickening ρ K_u
  have hU₁_open : IsOpen U₁ := Metric.isOpen_thickening
  have hK_u_U₁ : K_u ⊆ U₁ := Metric.self_subset_thickening hρ_pos K_u
  have hprod_sub : U₁ ×ˢ ball (0 : I.R) ρ ⊆ nodeDom g j := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    rw [Metric.mem_thickening_iff] at hu
    obtain ⟨u', hu', hdu⟩ := hu
    apply hthick
    rw [Metric.mem_thickening_iff]
    refine ⟨(u', 0), ⟨hu', mem_singleton 0⟩, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hdu, by simpa [mem_ball, dist_zero_right] using hv⟩
  -- Smooth Hadamard quotients `Q1` (2nd order for `matA1`) and `P2` (1st order for `matA2`)
  choose Q1 hQ1_sm hQ1_eq using fun r_c c : Component I =>
    hadamard_second hU₁_open hρ_pos ((matA1_contDiffOn hg j r_c c).mono hprod_sub)
  choose P2 hP2_sm hP2_eq _ using fun r_c c : Component I =>
    hadamard_first hU₁_open hρ_pos ((matA2_contDiffOn hg j r_c c).mono hprod_sub)
  -- Uniform `goodReg_comp_smooth` on `K_rem = K_u ×ˢ closedBall 0 (ρ / 2)`
  let dI := Module.finrank ℝ I.V
  let K_rem : Set (I.R × I.R) := K_u ×ˢ closedBall (0 : I.R) (ρ / 2)
  let K_fin : Set (Fin (dI + dI) → ℝ) := pairToFin '' K_rem
  let W_fin : Set (Fin (dI + dI) → ℝ) := finToPair ⁻¹' (U₁ ×ˢ ball (0 : I.R) ρ)
  have hK_fin_cpt : IsCompact K_fin :=
    (hK_u_cpt.prod (isCompact_closedBall 0 (ρ / 2))).image (pairToFin_contDiff dI).continuous
  have hW_fin_open : IsOpen W_fin :=
    (hU₁_open.prod isOpen_ball).preimage (finToPair_contDiff dI).continuous
  have hK_fin_sub : K_fin ⊆ W_fin := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    simp only [W_fin, mem_preimage, finToPair_pairToFin, mem_prod]
    exact ⟨hK_u_U₁ hu, closedBall_subset_ball (half_lt_self hρ_pos) hv⟩
  let M_unif : ℝ := max M_u (2 * C_sob)
  let L_unif : ℝ := max L_u 1
  have hM_unif_nn : 0 ≤ M_unif := le_trans hM_u_nn (le_max_left _ _)
  have hL_unif_nn : 0 ≤ L_unif := le_trans hL_u_nn (le_max_left _ _)
  have hQ1_comp := fun r_c c m₁ m₂ : Component I =>
    goodReg_comp_smooth (r := r) (δ := g.D.δ) hk
      hK_fin_cpt hW_fin_open hK_fin_sub hM_unif_nn hL_unif_nn (g.D.k - 1) le_rfl
      ((hQ1_sm r_c c m₁ m₂).comp (finToPair_contDiff dI).contDiffOn fun _ hw => hw)
  have hP2_comp := fun r_c c m₁ : Component I =>
    goodReg_comp_smooth (r := r) (δ := g.D.δ) hk
      hK_fin_cpt hW_fin_open hK_fin_sub hM_unif_nn hL_unif_nn (g.D.k - 1) le_rfl
      ((hP2_sm r_c c m₁).comp (finToPair_contDiff dI).contDiffOn fun _ hw => hw)
  choose MQ1 LQ1 hMQ1_nn hLQ1_nn hQ1_reg using hQ1_comp
  choose MP2 LP2 hMP2_nn hLP2_nn hP2_reg using hP2_comp
  let MQ : ℝ :=
    (∑ q : Component I × Component I × Component I × Component I, MQ1 q.1 q.2.1 q.2.2.1 q.2.2.2) +
    (∑ q : Component I × Component I × Component I, MP2 q.1 q.2.1 q.2.2)
  let LQ : ℝ :=
    (∑ q : Component I × Component I × Component I × Component I, LQ1 q.1 q.2.1 q.2.2.1 q.2.2.2) +
    (∑ q : Component I × Component I × Component I, LP2 q.1 q.2.1 q.2.2)
  have hMQ_nn : 0 ≤ MQ := add_nonneg
    (Finset.sum_nonneg fun q _ => hMQ1_nn q.1 q.2.1 q.2.2.1 q.2.2.2)
    (Finset.sum_nonneg fun q _ => hMP2_nn q.1 q.2.1 q.2.2)
  have hLQ_nn : 0 ≤ LQ := add_nonneg
    (Finset.sum_nonneg fun q _ => hLQ1_nn q.1 q.2.1 q.2.2.1 q.2.2.2)
    (Finset.sum_nonneg fun q _ => hLP2_nn q.1 q.2.1 q.2.2)
  have hMQ1_le : ∀ r_c c m₁ m₂, MQ1 r_c c m₁ m₂ ≤ MQ := fun r_c c m₁ m₂ =>
    (Finset.single_le_sum (f := fun q : Component I × Component I × Component I × Component I =>
      MQ1 q.1 q.2.1 q.2.2.1 q.2.2.2) (fun q _ => hMQ1_nn q.1 q.2.1 q.2.2.1 q.2.2.2)
      (Finset.mem_univ (r_c, c, m₁, m₂))).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun q _ => hMP2_nn q.1 q.2.1 q.2.2))
  have hLQ1_le : ∀ r_c c m₁ m₂, LQ1 r_c c m₁ m₂ ≤ LQ := fun r_c c m₁ m₂ =>
    (Finset.single_le_sum (f := fun q : Component I × Component I × Component I × Component I =>
      LQ1 q.1 q.2.1 q.2.2.1 q.2.2.2) (fun q _ => hLQ1_nn q.1 q.2.1 q.2.2.1 q.2.2.2)
      (Finset.mem_univ (r_c, c, m₁, m₂))).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun q _ => hLP2_nn q.1 q.2.1 q.2.2))
  have hMP2_le : ∀ r_c c m₁, MP2 r_c c m₁ ≤ MQ := fun r_c c m₁ =>
    (Finset.single_le_sum (f := fun q : Component I × Component I × Component I =>
      MP2 q.1 q.2.1 q.2.2) (fun q _ => hMP2_nn q.1 q.2.1 q.2.2)
      (Finset.mem_univ (r_c, c, m₁))).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun q _ => hMQ1_nn q.1 q.2.1 q.2.2.1 q.2.2.2))
  have hLP2_le : ∀ r_c c m₁, LP2 r_c c m₁ ≤ LQ := fun r_c c m₁ =>
    (Finset.single_le_sum (f := fun q : Component I × Component I × Component I =>
      LP2 q.1 q.2.1 q.2.2) (fun q _ => hLP2_nn q.1 q.2.1 q.2.2)
      (Finset.mem_univ (r_c, c, m₁))).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun q _ => hLQ1_nn q.1 q.2.1 q.2.2.1 q.2.2.2))
  obtain ⟨C_vec, hC_vec_nn, hvec⟩ := combine_dirs_to_hasPieceNormSq g j (r := r) hk (δ := g.D.δ)
  -- Explicit quartic constant `C_rem` independent of `x` and `ε`
  let N_c : ℝ := Fintype.card (Component I)
  let S2 : ℝ := (Real.sqrt 2) ^ Fintype.card (Component I)
  let M_Qξ : ℝ := (2 : ℝ) ^ g.D.k * (MQ * (2 * C_sob))
  let L_Qξ : ℝ := (4 : ℝ) ^ g.D.k * (MQ + 2 * C_sob * LQ)
  let M_Qξξ : ℝ := (2 : ℝ) ^ g.D.k * (M_Qξ * (2 * C_sob))
  let L_Qξξ : ℝ := (4 : ℝ) ^ g.D.k * (M_Qξ + 2 * C_sob * L_Qξ)
  let K_M1 : ℝ := (2 : ℝ) ^ g.D.k * (M_Qξξ * M_u)
  let K_L1 : ℝ := (4 : ℝ) ^ g.D.k * (M_Qξξ * L_u + M_u * L_Qξξ)
  let K_M2 : ℝ := (2 : ℝ) ^ g.D.k * (M_Qξ * C_sob)
  let K_L2 : ℝ := (4 : ℝ) ^ g.D.k * (M_Qξ + C_sob * L_Qξ)
  let C_M : ℝ := N_c * (N_c * (N_c * K_M1)) + N_c * (N_c * K_M2)
  let C_L : ℝ := Real.sqrt 2 *
    (S2 * (N_c * (S2 * (N_c * (S2 * (N_c * K_L1))))) + S2 * (N_c * (S2 * (N_c * K_L2))))
  have hC_M_nn : 0 ≤ C_M := by dsimp [C_M, K_M1, K_M2, M_Qξξ, M_Qξ, N_c]; positivity
  have hC_L_nn : 0 ≤ C_L := by dsimp [C_L, K_L1, K_L2, L_Qξξ, M_Qξξ, L_Qξ, M_Qξ, N_c, S2]; positivity
  let C_rem : ℝ := C_vec * C_L ^ 2
  have hC_rem_nn : 0 ≤ C_rem := by positivity
  let r_small : ℝ := min R (min 1 (ρ / (4 * C_sob + 1)))
  have hr_small_pos : 0 < r_small := lt_min hR (lt_min one_pos (by positivity))
  -- Exact value of `raw S p t 0` and `variation S p t x` on `{valid}`
  have hξ0_zero : g.neckField p (S.fld p 0) j b = 0 := by
    ext y i; simp [G.neckField, G.anchored]
  have hraw0_eval : ∀ y : PlaneCoord, valid (p.1 j) (y 1) →
      g.neckForm p (raw S p t 0) j b y =
        evalNeckExpr g j (u₀ y) (fderiv ℝ u₀ y (planeDir 0)) (fderiv ℝ u₀ y (planeDir 1)) 0 0 0 := by
    intro y hy
    have h0 := neckForm_raw_eq_evalNeckExpr hg hp hW (x := 0) (by simpa using hR) j b hy (hu_diff y hy)
      (Filter.eventually_iff_exists_mem.mpr ⟨U_base, hU_open.mem_nhds (hU_sub hy), hU_u⟩)
      (hξ_diff 0 y hy)
    have hf0 : fderiv ℝ (0 : PlaneCoord → I.R) y = 0 := by
      change fderiv ℝ (fun _ : PlaneCoord => (0 : I.R)) y = 0
      exact fderiv_const_apply (0 : I.R)
    rw [h0, hξ0_zero, hf0]
    simp
  have hvar_eval : ∀ (x : S.X p) (y : PlaneCoord), valid (p.1 j) (y 1) →
      g.neckForm p (variation S p t x) j b y =
        linNeckExpr g j (u₀ y) (fderiv ℝ u₀ y (planeDir 0)) (fderiv ℝ u₀ y (planeDir 1))
          (g.neckField p (S.fld p x) j b y)
          (fderiv ℝ (g.neckField p (S.fld p x) j b) y (planeDir 0))
          (fderiv ℝ (g.neckField p (S.fld p x) j b) y (planeDir 1)) := fun x y hy =>
    (hasFDerivAt_neckForm_raw_and_pointwise hg hp hR hW j b hy (hu_diff y hy)
      (Filter.eventually_iff_exists_mem.mpr ⟨U_base, hU_open.mem_nhds (hU_sub hy), hU_u⟩)
      (fun z => hξ_diff z y hy) (by positivity : (0 : ℝ) ≤ 2 * C_sob)
      (fun z => ⟨((hξ_all z).2.2.1 y hy).1, fun d =>
        (((hξ_all z).2.2.1 y hy).2 d).trans (by linarith [mul_nonneg hC_sob.le (norm_nonneg z)])⟩)).2 x
  intro ε hε
  let r_ε : ℝ := min r_small (Real.sqrt (ε / (C_rem + 1)))
  have hr_ε_pos : 0 < r_ε := lt_min hr_small_pos (Real.sqrt_pos.mpr (by positivity))
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : S.X p) hr_ε_pos) fun x hx_ball => ?_
  rw [mem_ball_zero_iff] at hx_ball
  have hx_sm : ‖x‖ < r_small := lt_of_lt_of_le hx_ball (min_le_left _ _)
  have hx_R : ‖x‖ < R := lt_of_lt_of_le hx_sm (min_le_left _ _)
  have hx_1 : ‖x‖ ≤ 1 := (lt_of_lt_of_le hx_sm ((min_le_right _ _).trans (min_le_left _ _))).le
  have hx_ρ : 2 * C_sob * ‖x‖ ≤ ρ / 2 := by
    have h1 : ‖x‖ < ρ / (4 * C_sob + 1) :=
      lt_of_lt_of_le hx_sm ((min_le_right _ _).trans (min_le_right _ _))
    have hden : (0 : ℝ) < 4 * C_sob + 1 := by positivity
    have h2 : ‖x‖ * (4 * C_sob + 1) < ρ := (lt_div_iff₀ hden).mp h1
    nlinarith [norm_nonneg x]
  set ξ : PlaneCoord → I.R := g.neckField p (S.fld p x) j b
  have hξ_ball : ∀ y : PlaneCoord, valid (p.1 j) (y 1) → ξ y ∈ closedBall (0 : I.R) (ρ / 2) := by
    intro y hy
    rw [mem_closedBall, dist_zero_right]
    exact ((hξ_all x).2.2.1 y hy).1.trans hx_ρ
  let F_pair : PlaneCoord → Fin (dI + dI) → ℝ := fun y => pairToFin (u₀ y, ξ y)
  have hF_K : ∀ y ∈ r.strip, F_pair y ∈ K_fin := fun y hy =>
    ⟨(u₀ y, ξ y), ⟨hK_u_mem y (sideRegion_strip_valid g p j hy),
      hξ_ball y (sideRegion_strip_valid g p j hy)⟩, rfl⟩
  have hF_cd : ∀ l : Fin (dI + dI),
      ContDiffOn ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞) (fun y => F_pair y l) r.strip := fun l => by
    by_cases h : l.1 < dI
    · have heq : (fun y => F_pair y l) = fun y => u₀ y ⟨l.1, h⟩ := funext fun y => by
        simp [F_pair, pairToFin, h]
      rw [heq]
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Component I => ℝ) ⟨l.1, h⟩).contDiff.comp_contDiffOn
        (hU_sm.mono fun y hy => hU_sub (sideRegion_strip_valid g p j hy))).of_le
          (WithTop.coe_le_coe.mpr le_top)
    · have heq : (fun y => F_pair y l) = fun y => ξ y ⟨l.1 - dI, by omega⟩ := funext fun y => by
        simp [F_pair, pairToFin, h]
      rw [heq]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Component I => ℝ)
        ⟨l.1 - dI, by omega⟩).contDiff.comp_contDiffOn
          (fun y hy => ((hξ_all x).1 y (sideRegion_strip_valid g p j hy)).contDiffWithinAt)
  have hF_dec : ∀ (l : Fin (dI + dI)) (d : Fin 2),
      GoodDecay r g.D.k g.D.δ (g.D.k - 1)
        (fun y => fderiv ℝ (fun z => F_pair z l) y (planeDir d)) M_unif L_unif := fun l d => by
    by_cases h : l.1 < dI
    · have heq : (fun z => F_pair z l) = fun z => u₀ z ⟨l.1, h⟩ := funext fun z => by
        simp [F_pair, pairToFin, h]
      rw [heq]
      exact (hu_dec ⟨l.1, h⟩ d).mono_bound (le_max_left _ _) (le_max_left _ _)
    · have heq : (fun z => F_pair z l) = fun z => ξ z ⟨l.1 - dI, by omega⟩ := funext fun z => by
        simp [F_pair, pairToFin, h]
      rw [heq]
      exact ((hξ_all x).2.2.2.2 ⟨l.1 - dI, by omega⟩ d).mono_bound
        (le_trans (by nlinarith [hC_sob, norm_nonneg x]) (le_max_right _ _))
        (hx_1.trans (le_max_right _ _))
  have hQ1_x : ∀ r_c c m₁ m₂, GoodReg r g.D.k g.D.δ (g.D.k - 1)
      (fun y => Q1 r_c c m₁ m₂ (u₀ y, ξ y)) MQ LQ := fun r_c c m₁ m₂ =>
    (((hQ1_reg r_c c m₁ m₂ F_pair hF_K hF_cd hF_dec).congr fun y _ => by
      simp [F_pair, finToPair_pairToFin]).mono_bound (hMQ1_le r_c c m₁ m₂) (hLQ1_le r_c c m₁ m₂))
  have hP2_x : ∀ r_c c m₁, GoodReg r g.D.k g.D.δ (g.D.k - 1)
      (fun y => P2 r_c c m₁ (u₀ y, ξ y)) MQ LQ := fun r_c c m₁ =>
    (((hP2_reg r_c c m₁ F_pair hF_K hF_cd hF_dec).congr fun y _ => by
      simp [F_pair, finToPair_pairToFin]).mono_bound (hMP2_le r_c c m₁) (hLP2_le r_c c m₁))
  -- Exact algebraic remainder expression on `{valid}`
  let D : Fin 2 → Component I → PlaneCoord → ℝ := fun e r_c y =>
    (∑ c : Component I, ∑ m₁ : Component I, ∑ m₂ : Component I,
      Q1 r_c c m₁ m₂ (u₀ y, ξ y) * ξ y m₂ * ξ y m₁ * fderiv ℝ u₀ y (planeDir e) c) +
    (∑ c : Component I, ∑ m₁ : Component I,
      P2 r_c c m₁ (u₀ y, ξ y) * ξ y m₁ * fderiv ℝ ξ y (planeDir e) c)
  let F_rem : PlaneCoord → Vec I := fun y l =>
    match l.1 with
    | ⟨0, _⟩ => (1 / 2 : ℝ) * (D 0 l.2 y -
        (2 * Real.pi) * ∑ c : Component I, J0Mat g j l.2 c * D 1 c y)
    | ⟨1, _⟩ => (1 / 2 : ℝ) * (D 1 l.2 y +
        (2 * Real.pi)⁻¹ * ∑ c : Component I, J0Mat g j l.2 c * D 0 c y)
  have hrem_eq : ∀ y : PlaneCoord, valid (p.1 j) (y 1) →
      g.neckForm p (raw S p t x - raw S p t 0 - variation S p t x) j b y = F_rem y := by
    intro y hy
    rw [neckForm_sub, neckForm_sub,
      neckForm_raw_eq_evalNeckExpr hg hp hW hx_R j b hy (hu_diff y hy)
        (Filter.eventually_iff_exists_mem.mpr ⟨U_base, hU_open.mem_nhds (hU_sub hy), hU_u⟩)
        (hξ_diff x y hy),
      hraw0_eval y hy, hvar_eval x y hy]
    have hD_eq : ∀ e r_c,
        evalDir g j (u₀ y, ξ y) (fderiv ℝ u₀ y (planeDir e)) (fderiv ℝ ξ y (planeDir e)) r_c -
        evalDir g j (u₀ y, 0) (fderiv ℝ u₀ y (planeDir e)) 0 r_c -
        linDir g j (u₀ y) (fderiv ℝ u₀ y (planeDir e)) (ξ y) (fderiv ℝ ξ y (planeDir e)) r_c =
        D e r_c y := by
      intro e r_c
      have huU₁ : u₀ y ∈ U₁ := hK_u_U₁ (hK_u_mem y hy)
      have hξB : ξ y ∈ ball (0 : I.R) ρ := closedBall_subset_ball (half_lt_self hρ_pos) (hξ_ball y hy)
      simp only [evalDir, linDir, D, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      have h1 : (∑ c : Component I, matA1 g j (u₀ y, ξ y) r_c c * fderiv ℝ u₀ y (planeDir e) c) -
          (∑ c : Component I, matA1 g j (u₀ y, 0) r_c c * fderiv ℝ u₀ y (planeDir e) c) -
          (∑ c : Component I, ∑ m₁ : Component I,
            fderiv ℝ (fun v => matA1 g j (u₀ y, v) r_c c) 0 (Pi.single m₁ 1) * ξ y m₁ *
              fderiv ℝ u₀ y (planeDir e) c) =
          ∑ c : Component I, ∑ m₁ : Component I, ∑ m₂ : Component I,
            Q1 r_c c m₁ m₂ (u₀ y, ξ y) * ξ y m₂ * ξ y m₁ * fderiv ℝ u₀ y (planeDir e) c := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hq := hQ1_eq r_c c (u₀ y) huU₁ (ξ y) hξB
        have hmul := congrArg (· * fderiv ℝ u₀ y (planeDir e) c) hq
        simp only [sub_mul, Finset.sum_mul] at hmul
        exact hmul
      have h2 : (∑ c : Component I, matA2 g j (u₀ y, ξ y) r_c c * fderiv ℝ ξ y (planeDir e) c) -
          (∑ c : Component I, matA2 g j (u₀ y, 0) r_c c * fderiv ℝ ξ y (planeDir e) c) =
          ∑ c : Component I, ∑ m₁ : Component I,
            P2 r_c c m₁ (u₀ y, ξ y) * ξ y m₁ * fderiv ℝ ξ y (planeDir e) c := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hp2 := hP2_eq r_c c (u₀ y) huU₁ (ξ y) hξB
        have hmul := congrArg (· * fderiv ℝ ξ y (planeDir e) c) hp2
        simp only [sub_mul, Finset.sum_mul] at hmul
        exact hmul
      linarith
    ext ⟨d, r_c⟩
    fin_cases d
    · simp only [Fin.zero_eta, Fin.isValue, Pi.sub_apply, evalNeckExpr, linNeckExpr, F_rem]
      have h0 := hD_eq 0 r_c
      have h1 : ∀ c, evalDir g j (u₀ y, ξ y) (fderiv ℝ u₀ y (planeDir 1)) (fderiv ℝ ξ y (planeDir 1)) c -
          evalDir g j (u₀ y, 0) (fderiv ℝ u₀ y (planeDir 1)) 0 c -
          linDir g j (u₀ y) (fderiv ℝ u₀ y (planeDir 1)) (ξ y) (fderiv ℝ ξ y (planeDir 1)) c =
          D 1 c y := fun c => hD_eq 1 c
      have hsum : (∑ c, J0Mat g j r_c c * evalDir g j (u₀ y, ξ y) (fderiv ℝ u₀ y (planeDir 1)) (fderiv ℝ ξ y (planeDir 1)) c) -
          (∑ c, J0Mat g j r_c c * evalDir g j (u₀ y, 0) (fderiv ℝ u₀ y (planeDir 1)) 0 c) -
          (∑ c, J0Mat g j r_c c * linDir g j (u₀ y) (fderiv ℝ u₀ y (planeDir 1)) (ξ y) (fderiv ℝ ξ y (planeDir 1)) c) =
          ∑ c, J0Mat g j r_c c * D 1 c y := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_; rw [← mul_sub, ← mul_sub, h1 c]
      have halg : ∀ a₁ a₂ a₃ b₁ b₂ b₃ c : ℝ,
          (1 / 2 : ℝ) * (a₁ - c * b₁) - (1 / 2 : ℝ) * (a₂ - c * b₂) - (1 / 2 : ℝ) * (a₃ - c * b₃) =
            (1 / 2 : ℝ) * ((a₁ - a₂ - a₃) - c * (b₁ - b₂ - b₃)) := by intros; ring
      dsimp only [ξ] at h0 hsum
      rw [halg, h0, hsum]
    · simp only [Fin.mk_one, Fin.isValue, Pi.sub_apply, evalNeckExpr, linNeckExpr, F_rem]
      have h1 := hD_eq 1 r_c
      have h0 : ∀ c, evalDir g j (u₀ y, ξ y) (fderiv ℝ u₀ y (planeDir 0)) (fderiv ℝ ξ y (planeDir 0)) c -
          evalDir g j (u₀ y, 0) (fderiv ℝ u₀ y (planeDir 0)) 0 c -
          linDir g j (u₀ y) (fderiv ℝ u₀ y (planeDir 0)) (ξ y) (fderiv ℝ ξ y (planeDir 0)) c =
          D 0 c y := fun c => hD_eq 0 c
      have hsum : (∑ c, J0Mat g j r_c c * evalDir g j (u₀ y, ξ y) (fderiv ℝ u₀ y (planeDir 0)) (fderiv ℝ ξ y (planeDir 0)) c) -
          (∑ c, J0Mat g j r_c c * evalDir g j (u₀ y, 0) (fderiv ℝ u₀ y (planeDir 0)) 0 c) -
          (∑ c, J0Mat g j r_c c * linDir g j (u₀ y) (fderiv ℝ u₀ y (planeDir 0)) (ξ y) (fderiv ℝ ξ y (planeDir 0)) c) =
          ∑ c, J0Mat g j r_c c * D 0 c y := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_; rw [← mul_sub, ← mul_sub, h0 c]
      have halg : ∀ a₁ a₂ a₃ b₁ b₂ b₃ c : ℝ,
          (1 / 2 : ℝ) * (a₁ + c * b₁) - (1 / 2 : ℝ) * (a₂ + c * b₂) - (1 / 2 : ℝ) * (a₃ + c * b₃) =
            (1 / 2 : ℝ) * ((a₁ - a₂ - a₃) + c * (b₁ - b₂ - b₃)) := by intros; ring
      dsimp only [ξ] at h1 hsum
      rw [halg, h1, hsum]
  -- Continuity and periodicity of remainder
  have hcont_u : ContinuousOn u₀ {y | valid (p.1 j) (y 1)} := hU_sm.continuousOn.mono hU_sub
  have hcont_du : ContinuousOn (fun y => fderiv ℝ u₀ y) {y | valid (p.1 j) (y 1)} :=
    continuousOn_fderiv_of_contDiffAt (m := 1) le_rfl fun y hy =>
      (hU_sm.contDiffAt (hU_open.mem_nhds (hU_sub hy))).of_le (WithTop.coe_le_coe.mpr le_top)
  have hcont_ξ : ContinuousOn ξ {y | valid (p.1 j) (y 1)} := fun y hy =>
    ((hξ_all x).1 y hy).continuousAt.continuousWithinAt
  have hcont_dξ : ContinuousOn (fun y => fderiv ℝ ξ y) {y | valid (p.1 j) (y 1)} :=
    continuousOn_fderiv_of_contDiffAt (m := g.D.k - 2) (by omega) (hξ_all x).1
  have hcont_rem : ContinuousOn
      (g.neckForm p (raw S p t x - raw S p t 0 - variation S p t x) j b) {y | valid (p.1 j) (y 1)} := by
    refine ContinuousOn.congr ?_ (fun y hy => hrem_eq y hy)
    refine continuousOn_pi.mpr fun ⟨d, r_c⟩ => ?_
    have hD_cont : ∀ e c', ContinuousOn (D e c') {y | valid (p.1 j) (y 1)} := by
      intro e c'
      refine ContinuousOn.add
        (continuousOn_finset_sum _ fun c _ => continuousOn_finset_sum _ fun m₁ _ =>
          continuousOn_finset_sum _ fun m₂ _ => ?_)
        (continuousOn_finset_sum _ fun c _ => continuousOn_finset_sum _ fun m₁ _ => ?_)
      · exact ((((hQ1_sm c' c m₁ m₂).continuousOn.comp (hcont_u.prod hcont_ξ)
            fun y hy => ⟨hK_u_U₁ (hK_u_mem y hy),
              closedBall_subset_ball (half_lt_self hρ_pos) (hξ_ball y hy)⟩).mul
          ((continuous_apply m₂).comp_continuousOn hcont_ξ)).mul
          ((continuous_apply m₁).comp_continuousOn hcont_ξ)).mul
          ((continuous_apply c).comp_continuousOn (hcont_du.clm_apply continuousOn_const))
      · exact (((hP2_sm c' c m₁).continuousOn.comp (hcont_u.prod hcont_ξ)
            fun y hy => ⟨hK_u_U₁ (hK_u_mem y hy),
              closedBall_subset_ball (half_lt_self hρ_pos) (hξ_ball y hy)⟩).mul
          ((continuous_apply m₁).comp_continuousOn hcont_ξ)).mul
          ((continuous_apply c).comp_continuousOn (hcont_dξ.clm_apply continuousOn_const))
    fin_cases d
    · exact continuousOn_const.mul ((hD_cont 0 r_c).sub
        (continuousOn_const.mul (continuousOn_finset_sum _ fun c _ =>
          continuousOn_const.mul (hD_cont 1 c))))
    · exact continuousOn_const.mul ((hD_cont 1 r_c).add
        (continuousOn_const.mul (continuousOn_finset_sum _ fun c _ =>
          continuousOn_const.mul (hD_cont 0 c))))
  have hper_rem : IsPeriodicIn r
      (g.neckForm p (raw S p t x - raw S p t 0 - variation S p t x) j b) := by
    have hU_per' : ∀ y ∈ r.strip, u₀ (y + planeDir 0) = u₀ y := hU_per
    have hξ_per' : ∀ y ∈ r.strip, ξ (y + planeDir 0) = ξ y := (hξ_all x).2.1
    refine ae_restrict_of_forall_mem r.isOpen_strip.measurableSet fun y hy => ?_
    have hy_sh : y + planeDir 0 ∈ r.strip := sideRegion_strip_shift g p j hy
    rw [hrem_eq _ (sideRegion_strip_valid g p j hy_sh),
      hrem_eq _ (sideRegion_strip_valid g p j hy)]
    have hD_per : ∀ e c', D e c' (y + planeDir 0) = D e c' y := fun e c' => by
      simp only [D, hU_per' y hy, hξ_per' y hy,
        fderiv_periodic_of_strip hU_per' y hy, fderiv_periodic_of_strip hξ_per' y hy]
    ext ⟨d, r_c⟩; fin_cases d <;> simp [F_rem, hD_per]
  -- Quadratic `GoodDecay` bound `O(‖x‖ ^ 2)` for `D e r_c`
  have hD_dec : ∀ e r_c, GoodDecay r g.D.k g.D.δ (g.D.k - 1) (D e r_c)
      (C_M * ‖x‖ ^ 2) (C_L * ‖x‖ ^ 2) := by
    intro e r_c
    have hterm1 : ∀ c m₁ m₂ : Component I, GoodDecay r g.D.k g.D.δ (g.D.k - 1)
        (fun y => Q1 r_c c m₁ m₂ (u₀ y, ξ y) * ξ y m₂ * ξ y m₁ *
          fderiv ℝ (fun z => u₀ z c) y (planeDir e))
        (K_M1 * ‖x‖ ^ 2) (K_L1 * ‖x‖ ^ 2) := fun c m₁ m₂ => by
      have h1 : GoodReg r g.D.k g.D.δ (g.D.k - 1)
          (fun y => Q1 r_c c m₁ m₂ (u₀ y, ξ y) * ξ y m₂) (M_Qξ * ‖x‖) (L_Qξ * ‖x‖) :=
        ((hQ1_x r_c c m₁ m₂).mul hk le_rfl ((hξ_all x).2.2.2.1 m₂)).mono_bound
          (le_of_eq (by dsimp [M_Qξ]; ring)) (le_of_eq (by dsimp [L_Qξ]; ring))
      have h2 : GoodReg r g.D.k g.D.δ (g.D.k - 1)
          (fun y => Q1 r_c c m₁ m₂ (u₀ y, ξ y) * ξ y m₂ * ξ y m₁) (M_Qξξ * ‖x‖ ^ 2) (L_Qξξ * ‖x‖ ^ 2) :=
        (h1.mul hk le_rfl ((hξ_all x).2.2.2.1 m₁)).mono_bound
          (le_of_eq (by dsimp [M_Qξξ]; ring)) (le_of_eq (by dsimp [L_Qξξ]; ring))
      exact (h2.mul_decay hk le_rfl (hu_dec c e)).mono_bound
        (le_of_eq (by dsimp [K_M1]; ring)) (le_of_eq (by dsimp [K_L1]; ring))
    have hsum1_m1 : ∀ c m₁ : Component I, GoodDecay r g.D.k g.D.δ (g.D.k - 1)
        (fun y => ∑ m₂ : Component I,
          Q1 r_c c m₁ m₂ (u₀ y, ξ y) * ξ y m₂ * ξ y m₁ *
            fderiv ℝ (fun z => u₀ z c) y (planeDir e))
        (N_c * K_M1 * ‖x‖ ^ 2) (S2 * (N_c * K_L1) * ‖x‖ ^ 2) := fun c m₁ => by
      obtain ⟨_, _, rfl, rfl, hs⟩ := GoodDecay.finset_sum fun m₂ => hterm1 c m₁ m₂
      exact hs.mono_bound
        (le_of_eq (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N_c]; ring))
        (le_of_eq (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N_c, S2]; ring))
    have hsum1_c : ∀ c : Component I, GoodDecay r g.D.k g.D.δ (g.D.k - 1)
        (fun y => ∑ m₁ : Component I, ∑ m₂ : Component I,
          Q1 r_c c m₁ m₂ (u₀ y, ξ y) * ξ y m₂ * ξ y m₁ *
            fderiv ℝ (fun z => u₀ z c) y (planeDir e))
        (N_c * (N_c * K_M1) * ‖x‖ ^ 2) (S2 * (N_c * (S2 * (N_c * K_L1))) * ‖x‖ ^ 2) := fun c => by
      obtain ⟨_, _, rfl, rfl, hs⟩ := GoodDecay.finset_sum fun m₁ => hsum1_m1 c m₁
      exact hs.mono_bound
        (le_of_eq (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N_c]; ring))
        (le_of_eq (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N_c, S2]; ring))
    obtain ⟨_, _, rfl, rfl, hsum1⟩ := GoodDecay.finset_sum hsum1_c
    have hterm2 : ∀ c m₁ : Component I, GoodDecay r g.D.k g.D.δ (g.D.k - 1)
        (fun y => P2 r_c c m₁ (u₀ y, ξ y) * ξ y m₁ * fderiv ℝ (fun z => ξ z c) y (planeDir e))
        (K_M2 * ‖x‖ ^ 2) (K_L2 * ‖x‖ ^ 2) := fun c m₁ => by
      have h1 : GoodReg r g.D.k g.D.δ (g.D.k - 1)
          (fun y => P2 r_c c m₁ (u₀ y, ξ y) * ξ y m₁) (M_Qξ * ‖x‖) (L_Qξ * ‖x‖) :=
        ((hP2_x r_c c m₁).mul hk le_rfl ((hξ_all x).2.2.2.1 m₁)).mono_bound
          (le_of_eq (by dsimp [M_Qξ]; ring)) (le_of_eq (by dsimp [L_Qξ]; ring))
      exact (h1.mul_decay hk le_rfl ((hξ_all x).2.2.2.2 c e)).mono_bound
        (le_of_eq (by dsimp [K_M2]; ring)) (le_of_eq (by dsimp [K_L2]; ring))
    have hsum2_c : ∀ c : Component I, GoodDecay r g.D.k g.D.δ (g.D.k - 1)
        (fun y => ∑ m₁ : Component I,
          P2 r_c c m₁ (u₀ y, ξ y) * ξ y m₁ * fderiv ℝ (fun z => ξ z c) y (planeDir e))
        (N_c * K_M2 * ‖x‖ ^ 2) (S2 * (N_c * K_L2) * ‖x‖ ^ 2) := fun c => by
      obtain ⟨_, _, rfl, rfl, hs⟩ := GoodDecay.finset_sum fun m₁ => hterm2 c m₁
      exact hs.mono_bound
        (le_of_eq (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N_c]; ring))
        (le_of_eq (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N_c, S2]; ring))
    obtain ⟨_, _, rfl, rfl, hsum2⟩ := GoodDecay.finset_sum hsum2_c
    have hadd := hsum1.add hsum2
    have hMeq : (∑ _c : Component I, N_c * (N_c * K_M1) * ‖x‖ ^ 2) +
        (∑ _c : Component I, N_c * K_M2 * ‖x‖ ^ 2) = C_M * ‖x‖ ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N_c, C_M]; ring
    have hLeq : Real.sqrt 2 *
        (S2 * (∑ _c : Component I, S2 * (N_c * (S2 * (N_c * K_L1))) * ‖x‖ ^ 2) +
         S2 * (∑ _c : Component I, S2 * (N_c * K_L2) * ‖x‖ ^ 2)) = C_L * ‖x‖ ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N_c, S2, C_L]; ring
    rw [hMeq, hLeq] at hadd
    refine hadd.congr fun y hy => ?_
    have hval := sideRegion_strip_valid g p j hy
    simp only [D]
    congr 1
    · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun m₁ _ =>
        Finset.sum_congr rfl fun m₂ _ => ?_
      rw [fderiv_proj_apply (hu_diff y hval) c (planeDir e)]
    · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun m₁ _ => ?_
      rw [fderiv_proj_apply (hξ_diff x y hval) c (planeDir e)]
  obtain ⟨s, hs, hs_le⟩ := hvec D (C_M * ‖x‖ ^ 2) (C_L * ‖x‖ ^ 2)
    (mul_nonneg hC_M_nn (sq_nonneg _)) (mul_nonneg hC_L_nn (sq_nonneg _)) hD_dec
  have hx_sq : ‖x‖ ^ 2 ≤ ε / (C_rem + 1) := by
    have h1 : ‖x‖ ≤ Real.sqrt (ε / (C_rem + 1)) := (lt_of_lt_of_le hx_ball (min_le_right _ _)).le
    have h2 := (sq_le_sq₀ (norm_nonneg x) (Real.sqrt_nonneg _)).mpr h1
    rwa [Real.sq_sqrt (by positivity)] at h2
  refine ⟨s, ⟨hcont_rem, hper_rem,
    hasPieceNormSq_congr_strip (fun y hy => (hrem_eq y (sideRegion_strip_valid g p j hy)).symm) hs⟩, ?_⟩
  calc s ≤ C_vec * (C_L * ‖x‖ ^ 2) ^ 2 := hs_le
    _ = (C_rem * ‖x‖ ^ 2) * ‖x‖ ^ 2 := by dsimp [C_rem]; ring
    _ ≤ ((C_rem + 1) * (ε / (C_rem + 1))) * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (by linarith) hx_sq (sq_nonneg _) (by positivity)) (sq_nonneg _)
    _ = ε * ‖x‖ ^ 2 := by rw [mul_div_cancel₀ _ (by positivity)]

/-- Unified single-side calculus assertions on any valid cylinder side `(j, b)`. -/
theorem side_estimates {I : Context} {g : G I} {S : FiberSpaces g}
    {p : g.D.P} {t : Picks S p} {R : ℝ}
    (hg : g.Good) (hp : p ∈ g.D.Ω) (hR : 0 < R) (hW : Window S p t R)
    (hCh : ∀ a, ∀ z ∈ buffer g p a, ∃ c, Changes g p a c z)
    (hSp : S.SpacesAt p) {C_sob : ℝ} (hC_sob : 0 < C_sob)
    (hSob : ∀ ξ : S.X p, ∀ j : Fin g.D.N,
      let a := p.1 j
      let f := g.neckField p (S.fld p ξ) j
      let kind := if a = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length a)
      ∃ c, kind.IsConstant (f true) c ∧ ‖c‖ ≤ C_sob * ‖ξ‖ ∧
        ∀ b (y : PlaneCoord), valid a (y 1) → ∀ l : ℕ, l + 2 ≤ g.D.k →
          ‖iteratedFDeriv ℝ l (fun z => f b z - c) y‖ ≤
            C_sob * Real.exp (-g.D.δ * kind.region.distance y) * ‖ξ‖)
    (j : Fin g.D.N) (b : Bool) (hb : p.1 j = 0 ∨ b = true) :
    (∀ y : PlaneCoord, valid (p.1 j) (y 1) →
      ∀ v : ℂ, DifferentiableAt ℝ (fun x => raw S p t x (g.c.cyl p j b y) v) 0) ∧
    (∀ x : S.X p, ‖x‖ < R → ∃ s : ℝ, SidePiece g p j b (raw S p t x) s) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x : S.X p,
      ∃ s : ℝ, SidePiece g p j b (variation S p t x) s ∧ s ≤ C * ‖x‖ ^ 2) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝 (0 : S.X p),
      ∃ s : ℝ, SidePiece g p j b (raw S p t x - raw S p t 0 - variation S p t x) s ∧
        s ≤ ε * ‖x‖ ^ 2) := by
  obtain ⟨hdiff, hvar⟩ := side_var_bound hg hp hR hW hCh hSp hC_sob hSob j b hb
  exact ⟨hdiff,
    fun x hx => side_raw_mem hg hp hW hCh hSp hC_sob hSob j b hb hx,
    hvar,
    side_rem_bound hg hp hR hW hCh hSp hC_sob hSob j b hb⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders
