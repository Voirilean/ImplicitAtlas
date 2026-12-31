import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders.EstimatesRaw

/-!
# Single-Side Estimates for `variation`

Proves `side_var_bound`: on any valid cylinder side `(j, b)` (`p.1 j = 0 ∨ b = true`),
1. `raw S p t · (cyl p j b y) v` is differentiable at `0` for every `valid y` and `v : ℂ`,
2. `∃ C ≥ 0, ∀ x : S.X p, ∃ s, SidePiece g p j b (variation S p t x) s ∧ s ≤ C * ‖x‖ ^ 2`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.GW.AtlasFamilyFibresResidual
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders

set_option maxHeartbeats 2500000

lemma matA1_deriv2_contDiffOn {I : Context} {g : G I} (hg : g.Good) (j : Fin g.D.N)
    (r_c c m : Component I) :
    ContDiffOn ℝ ∞ (fun u : I.R => fderiv ℝ (fun v => matA1 g j (u, v) r_c c) 0 (Pi.single m 1))
      {u : I.R | (u, (0 : I.R)) ∈ nodeDom g j} := by
  have hopen := nodeDom_isOpen hg j
  have hsm := matA1_contDiffOn hg j r_c c
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (fun q => matA1 g j q r_c c)) (nodeDom g j) :=
    hsm.fderiv_of_isOpen hopen (by simp)
  have hcomp : ContDiffOn ℝ ∞
      (fun u : I.R => fderiv ℝ (fun q => matA1 g j q r_c c) (u, (0 : I.R)) (0, Pi.single m 1))
      {u : I.R | (u, (0 : I.R)) ∈ nodeDom g j} :=
    (hfd.comp (contDiff_id.prod contDiff_const).contDiffOn fun _ hu => hu).clm_apply contDiffOn_const
  refine hcomp.congr fun u hu => ?_
  have hda : DifferentiableAt ℝ (fun q => matA1 g j q r_c c) (u, (0 : I.R)) :=
    (hsm.contDiffAt (hopen.mem_nhds hu)).differentiableAt (by simp)
  have hinr : HasFDerivAt (fun v : I.R => (u, v))
      (ContinuousLinearMap.inr ℝ I.R I.R) (0 : I.R) :=
    (hasFDerivAt_const u (0 : I.R)).prod (hasFDerivAt_id (0 : I.R))
  have hc := (hda.hasFDerivAt.comp (0 : I.R) hinr).fderiv
  change (fderiv ℝ ((fun q => matA1 g j q r_c c) ∘ Prod.mk u) 0) (Pi.single m 1) = _
  rw [hc]; rfl

/-- Pointwise differentiability on `{valid}` and uniform quadratic bound for `variation`. -/
theorem side_var_bound {I : Context} {g : G I} {S : FiberSpaces g}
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
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : S.X p,
      ∃ s : ℝ, SidePiece g p j b (variation S p t x) s ∧ s ≤ C * ‖x‖ ^ 2 := by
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
  have hpt_all : ∀ y : PlaneCoord, valid (p.1 j) (y 1) →
      (∀ v : ℂ, DifferentiableAt ℝ (fun x => raw S p t x (g.c.cyl p j b y) v) 0) ∧
      ∀ x : S.X p, g.neckForm p (variation S p t x) j b y =
        linNeckExpr g j (u₀ y) (fderiv ℝ u₀ y (planeDir 0)) (fderiv ℝ u₀ y (planeDir 1))
          (g.neckField p (S.fld p x) j b y)
          (fderiv ℝ (g.neckField p (S.fld p x) j b) y (planeDir 0))
          (fderiv ℝ (g.neckField p (S.fld p x) j b) y (planeDir 1)) := fun y hy =>
    hasFDerivAt_neckForm_raw_and_pointwise hg hp hR hW j b hy (hu_diff y hy)
      (Filter.eventually_iff_exists_mem.mpr ⟨U_base, hU_open.mem_nhds (hU_sub hy), hU_u⟩)
      (fun x => hξ_diff x y hy) (by positivity : (0 : ℝ) ≤ 2 * C_sob)
      (fun x => ⟨((hξ_all x).2.2.1 y hy).1, fun d =>
        (((hξ_all x).2.2.1 y hy).2 d).trans (by linarith [mul_nonneg hC_sob.le (norm_nonneg x)])⟩)
  refine ⟨fun y hy => (hpt_all y hy).1, ?_⟩
  -- Apply `goodReg_comp_smooth` ONCE to `D₂ matA1(u, 0)` and `matA2(u, 0)` on `K_u`
  let W_u : Set I.R := {u : I.R | (u, (0 : I.R)) ∈ nodeDom g j}
  have hW_u_open : IsOpen W_u :=
    (nodeDom_isOpen hg j).preimage (continuous_id.prod_mk continuous_const)
  have hu_K : ∀ y ∈ r.strip, u₀ y ∈ K_u := fun y hy => hK_u_mem y (sideRegion_strip_valid g p j hy)
  have hu_cd : ∀ i : Component I,
      ContDiffOn ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞) (fun y => u₀ y i) r.strip := fun i =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Component I => ℝ) i).contDiff.comp_contDiffOn
      (hU_sm.mono fun y hy => hU_sub (sideRegion_strip_valid g p j hy))).of_le
        (WithTop.coe_le_coe.mpr le_top)
  have hB1_each : ∀ r_c c m : Component I, ∃ M L, 0 ≤ M ∧ 0 ≤ L ∧
      GoodReg r g.D.k g.D.δ (g.D.k - 1)
        (fun y => fderiv ℝ (fun v => matA1 g j (u₀ y, v) r_c c) 0 (Pi.single m 1)) M L := by
    intro r_c c m
    obtain ⟨M, L, hM, hL, hreg⟩ := goodReg_comp_smooth hk
      hK_u_cpt hW_u_open hK_u_dom hM_u_nn hL_u_nn (g.D.k - 1) le_rfl
      (matA1_deriv2_contDiffOn hg j r_c c m)
    exact ⟨M, L, hM, hL, hreg u₀ hu_K hu_cd hu_dec⟩
  have hB2_each : ∀ r_c c : Component I, ∃ M L, 0 ≤ M ∧ 0 ≤ L ∧
      GoodReg r g.D.k g.D.δ (g.D.k - 1) (fun y => matA2 g j (u₀ y, (0 : I.R)) r_c c) M L := by
    intro r_c c
    have hsm2 : ContDiffOn ℝ ∞ (fun u : I.R => matA2 g j (u, (0 : I.R)) r_c c) W_u :=
      (matA2_contDiffOn hg j r_c c).comp (contDiff_id.prod contDiff_const).contDiffOn fun _ hu => hu
    obtain ⟨M, L, hM, hL, hreg⟩ := goodReg_comp_smooth hk
      hK_u_cpt hW_u_open hK_u_dom hM_u_nn hL_u_nn (g.D.k - 1) le_rfl hsm2
    exact ⟨M, L, hM, hL, hreg u₀ hu_K hu_cd hu_dec⟩
  choose MB1 LB1 hMB1_nn hLB1_nn hB1 using hB1_each
  choose MB2 LB2 hMB2_nn hLB2_nn hB2 using hB2_each
  let MB : ℝ := (∑ r_c : Component I, ∑ c : Component I, ∑ m : Component I, MB1 r_c c m) +
    (∑ r_c : Component I, ∑ c : Component I, MB2 r_c c)
  let LB : ℝ := (∑ r_c : Component I, ∑ c : Component I, ∑ m : Component I, LB1 r_c c m) +
    (∑ r_c : Component I, ∑ c : Component I, LB2 r_c c)
  have hMB_nn : 0 ≤ MB := add_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hMB1_nn _ _ _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hMB2_nn _ _)
  have hLB_nn : 0 ≤ LB := add_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hLB1_nn _ _ _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hLB2_nn _ _)
  have hB1_u : ∀ r_c c m, GoodReg r g.D.k g.D.δ (g.D.k - 1)
      (fun y => fderiv ℝ (fun v => matA1 g j (u₀ y, v) r_c c) 0 (Pi.single m 1)) MB LB := fun r_c c m =>
    (hB1 r_c c m).mono_bound
      ((Finset.single_le_sum (fun m' _ => hMB1_nn r_c c m') (Finset.mem_univ m)).trans
        ((Finset.single_le_sum (f := fun c' : Component I => ∑ m' : Component I, MB1 r_c c' m')
          (fun c' _ => Finset.sum_nonneg fun m' _ => hMB1_nn r_c c' m') (Finset.mem_univ c)).trans
          ((Finset.single_le_sum
            (f := fun r' : Component I => ∑ c' : Component I, ∑ m' : Component I, MB1 r' c' m')
            (fun r' _ => Finset.sum_nonneg fun c' _ => Finset.sum_nonneg fun m' _ => hMB1_nn r' c' m')
            (Finset.mem_univ r_c)).trans (le_add_of_nonneg_right
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hMB2_nn _ _)))))
      ((Finset.single_le_sum (fun m' _ => hLB1_nn r_c c m') (Finset.mem_univ m)).trans
        ((Finset.single_le_sum (f := fun c' : Component I => ∑ m' : Component I, LB1 r_c c' m')
          (fun c' _ => Finset.sum_nonneg fun m' _ => hLB1_nn r_c c' m') (Finset.mem_univ c)).trans
          ((Finset.single_le_sum
            (f := fun r' : Component I => ∑ c' : Component I, ∑ m' : Component I, LB1 r' c' m')
            (fun r' _ => Finset.sum_nonneg fun c' _ => Finset.sum_nonneg fun m' _ => hLB1_nn r' c' m')
            (Finset.mem_univ r_c)).trans (le_add_of_nonneg_right
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hLB2_nn _ _)))))
  have hB2_u : ∀ r_c c, GoodReg r g.D.k g.D.δ (g.D.k - 1)
      (fun y => matA2 g j (u₀ y, (0 : I.R)) r_c c) MB LB := fun r_c c =>
    (hB2 r_c c).mono_bound
      ((Finset.single_le_sum (fun c' _ => hMB2_nn r_c c') (Finset.mem_univ c)).trans
        ((Finset.single_le_sum (f := fun r' : Component I => ∑ c' : Component I, MB2 r' c')
          (fun r' _ => Finset.sum_nonneg fun c' _ => hMB2_nn r' c') (Finset.mem_univ r_c)).trans
          (le_add_of_nonneg_left
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hMB1_nn _ _ _))))
      ((Finset.single_le_sum (fun c' _ => hLB2_nn r_c c') (Finset.mem_univ c)).trans
        ((Finset.single_le_sum (f := fun r' : Component I => ∑ c' : Component I, LB2 r' c')
          (fun r' _ => Finset.sum_nonneg fun c' _ => hLB2_nn r' c') (Finset.mem_univ r_c)).trans
          (le_add_of_nonneg_left
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hLB1_nn _ _ _))))
  obtain ⟨C_vec, hC_vec_nn, hvec⟩ := combine_dirs_to_hasPieceNormSq g j (r := r) hk (δ := g.D.δ)
  let N_c : ℝ := Fintype.card (Component I)
  let S2 : ℝ := (Real.sqrt 2) ^ Fintype.card (Component I)
  let K_M1 : ℝ := (2 : ℝ) ^ g.D.k * ((2 : ℝ) ^ g.D.k * (MB * (2 * C_sob)) * M_u)
  let K_L1 : ℝ := (4 : ℝ) ^ g.D.k *
    (((2 : ℝ) ^ g.D.k * (MB * (2 * C_sob))) * L_u +
     M_u * ((4 : ℝ) ^ g.D.k * (MB + 2 * C_sob * LB)))
  let K_M2 : ℝ := (2 : ℝ) ^ g.D.k * (MB * C_sob)
  let K_L2 : ℝ := (4 : ℝ) ^ g.D.k * (MB + C_sob * LB)
  let C_M : ℝ := N_c * (N_c * K_M1) + N_c * K_M2
  let C_L : ℝ := Real.sqrt 2 * (S2 * (N_c * (S2 * (N_c * K_L1))) + S2 * (N_c * K_L2))
  have hC_M_nn : 0 ≤ C_M := by dsimp [C_M, K_M1, K_M2, N_c]; positivity
  have hC_L_nn : 0 ≤ C_L := by dsimp [C_L, K_L1, K_L2, N_c, S2]; positivity
  refine ⟨C_vec * C_L ^ 2, by positivity, fun x => ?_⟩
  set ξ : PlaneCoord → I.R := g.neckField p (S.fld p x) j b
  have hcont_u : ContinuousOn u₀ {y | valid (p.1 j) (y 1)} := hU_sm.continuousOn.mono hU_sub
  have hcont_du : ContinuousOn (fun y => fderiv ℝ u₀ y) {y | valid (p.1 j) (y 1)} :=
    continuousOn_fderiv_of_contDiffAt (m := 1) le_rfl fun y hy =>
      (hU_sm.contDiffAt (hU_open.mem_nhds (hU_sub hy))).of_le (WithTop.coe_le_coe.mpr le_top)
  have hcont_ξ : ContinuousOn ξ {y | valid (p.1 j) (y 1)} := fun y hy =>
    ((hξ_all x).1 y hy).continuousAt.continuousWithinAt
  have hcont_dξ : ContinuousOn (fun y => fderiv ℝ ξ y) {y | valid (p.1 j) (y 1)} :=
    continuousOn_fderiv_of_contDiffAt (m := g.D.k - 2) (by omega) (hξ_all x).1
  have hcont_var : ContinuousOn (g.neckForm p (variation S p t x) j b) {y | valid (p.1 j) (y 1)} := by
    refine ContinuousOn.congr ?_ (fun y hy => (hpt_all y hy).2 x)
    refine continuousOn_pi.mpr fun ⟨d, r_c⟩ => ?_
    have hcont_dir : ∀ e : Fin 2, ∀ c' : Component I, ContinuousOn
        (fun y => linDir g j (u₀ y) (fderiv ℝ u₀ y (planeDir e)) (ξ y)
          (fderiv ℝ ξ y (planeDir e)) c') {y | valid (p.1 j) (y 1)} := by
      intro e c'
      refine ContinuousOn.add
        (continuousOn_finset_sum _ fun c _ => continuousOn_finset_sum _ fun m _ => ?_)
        (continuousOn_finset_sum _ fun c _ => ?_)
      · exact (((matA1_deriv2_contDiffOn hg j c' c m).continuousOn.comp hcont_u
            fun y hy => hK_u_dom _ (hK_u_mem y hy)).mul
          ((continuous_apply m).comp_continuousOn hcont_ξ)).mul
          ((continuous_apply c).comp_continuousOn (hcont_du.clm_apply continuousOn_const))
      · exact (((matA2_contDiffOn hg j c' c).continuousOn.comp (hcont_u.prod continuousOn_const)
            fun y hy => hK_u_dom _ (hK_u_mem y hy))).mul
          ((continuous_apply c).comp_continuousOn (hcont_dξ.clm_apply continuousOn_const))
    fin_cases d
    · exact continuousOn_const.mul ((hcont_dir 0 r_c).sub
        (continuousOn_const.mul (continuousOn_finset_sum _ fun c _ =>
          continuousOn_const.mul (hcont_dir 1 c))))
    · exact continuousOn_const.mul ((hcont_dir 1 r_c).add
        (continuousOn_const.mul (continuousOn_finset_sum _ fun c _ =>
          continuousOn_const.mul (hcont_dir 0 c))))
  have hper_var : IsPeriodicIn r (g.neckForm p (variation S p t x) j b) := by
    have hU_per' : ∀ y ∈ r.strip, u₀ (y + planeDir 0) = u₀ y := hU_per
    refine ae_restrict_of_forall_mem r.isOpen_strip.measurableSet fun y hy => ?_
    have hy_sh : y + planeDir 0 ∈ r.strip := sideRegion_strip_shift g p j hy
    rw [(hpt_all _ (sideRegion_strip_valid g p j hy_sh)).2 x,
      (hpt_all _ (sideRegion_strip_valid g p j hy)).2 x,
      hU_per' y hy, (hξ_all x).2.1 y hy,
      fderiv_periodic_of_strip hU_per' y hy, fderiv_periodic_of_strip (hξ_all x).2.1 y hy]
  let D : Fin 2 → Component I → PlaneCoord → ℝ := fun e r_c y =>
    linDir g j (u₀ y) (fderiv ℝ u₀ y (planeDir e)) (ξ y) (fderiv ℝ ξ y (planeDir e)) r_c
  have hD_dec : ∀ e r_c, GoodDecay r g.D.k g.D.δ (g.D.k - 1) (D e r_c) (C_M * ‖x‖) (C_L * ‖x‖) := by
    intro e r_c
    have hterm1 : ∀ c m : Component I, GoodDecay r g.D.k g.D.δ (g.D.k - 1)
        (fun y => fderiv ℝ (fun v => matA1 g j (u₀ y, v) r_c c) 0 (Pi.single m 1) *
          ξ y m * fderiv ℝ (fun z => u₀ z c) y (planeDir e))
        (K_M1 * ‖x‖) (K_L1 * ‖x‖) := fun c m => by
      have h1 := (hB1_u r_c c m).mul hk le_rfl ((hξ_all x).2.2.2.1 m)
      have h2 := h1.mul_decay hk le_rfl (hu_dec c e)
      refine h2.mono_bound (le_of_eq ?_) (le_of_eq ?_)
      · dsimp [K_M1]; ring
      · dsimp [K_L1]; ring
    have hsum1_c : ∀ c : Component I, GoodDecay r g.D.k g.D.δ (g.D.k - 1)
        (fun y => ∑ m : Component I,
          fderiv ℝ (fun v => matA1 g j (u₀ y, v) r_c c) 0 (Pi.single m 1) *
            ξ y m * fderiv ℝ (fun z => u₀ z c) y (planeDir e))
        (N_c * K_M1 * ‖x‖) (S2 * (N_c * K_L1) * ‖x‖) := fun c => by
      obtain ⟨M1, L1, rfl, rfl, hs⟩ := GoodDecay.finset_sum fun m => hterm1 c m
      refine hs.mono_bound (le_of_eq ?_) (le_of_eq ?_)
      · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N_c]; ring
      · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N_c, S2]; ring
    obtain ⟨M1', L1', rfl, rfl, hsum1⟩ := GoodDecay.finset_sum hsum1_c
    have hterm2 : ∀ c : Component I, GoodDecay r g.D.k g.D.δ (g.D.k - 1)
        (fun y => matA2 g j (u₀ y, (0 : I.R)) r_c c * fderiv ℝ (fun z => ξ z c) y (planeDir e))
        (K_M2 * ‖x‖) (K_L2 * ‖x‖) := fun c => by
      have h2 := (hB2_u r_c c).mul_decay hk le_rfl ((hξ_all x).2.2.2.2 c e)
      refine h2.mono_bound (le_of_eq ?_) (le_of_eq ?_)
      · dsimp [K_M2]; ring
      · dsimp [K_L2]; ring
    obtain ⟨M2', L2', rfl, rfl, hsum2⟩ := GoodDecay.finset_sum hterm2
    have hadd := hsum1.add hsum2
    have hMeq : (∑ _c : Component I, N_c * K_M1 * ‖x‖) + (∑ _c : Component I, K_M2 * ‖x‖) =
        C_M * ‖x‖ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N_c, C_M]; ring
    have hLeq : Real.sqrt 2 *
        (S2 * (∑ _c : Component I, S2 * (N_c * K_L1) * ‖x‖) +
         S2 * (∑ _c : Component I, K_L2 * ‖x‖)) = C_L * ‖x‖ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N_c, S2, C_L]; ring
    rw [hMeq, hLeq] at hadd
    refine hadd.congr fun y hy => ?_
    have hval := sideRegion_strip_valid g p j hy
    simp only [D, linDir]
    congr 1
    · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun m _ => ?_
      rw [fderiv_proj_apply (hu_diff y hval) c (planeDir e)]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [fderiv_proj_apply (hξ_diff x y hval) c (planeDir e)]
  obtain ⟨s, hs, hs_le⟩ := hvec D (C_M * ‖x‖) (C_L * ‖x‖)
    (mul_nonneg hC_M_nn (norm_nonneg x)) (mul_nonneg hC_L_nn (norm_nonneg x)) hD_dec
  have hFeq : EqOn (fun y l => match l.1 with
      | ⟨0, _⟩ => (1 / 2 : ℝ) * (D 0 l.2 y -
          (2 * Real.pi) * ∑ c : Component I, J0Mat g j l.2 c * D 1 c y)
      | ⟨1, _⟩ => (1 / 2 : ℝ) * (D 1 l.2 y +
          (2 * Real.pi)⁻¹ * ∑ c : Component I, J0Mat g j l.2 c * D 0 c y))
      (g.neckForm p (variation S p t x) j b) r.strip := fun y hy =>
    ((hpt_all y (sideRegion_strip_valid g p j hy)).2 x).symm
  refine ⟨s, ⟨hcont_var, hper_var, hasPieceNormSq_congr_strip hFeq hs⟩, ?_⟩
  calc s ≤ C_vec * (C_L * ‖x‖) ^ 2 := hs_le
    _ = C_vec * C_L ^ 2 * ‖x‖ ^ 2 := by ring

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders
