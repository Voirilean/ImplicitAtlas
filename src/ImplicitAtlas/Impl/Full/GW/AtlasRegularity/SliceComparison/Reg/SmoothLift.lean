import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg.FlowSection
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg.JetEstimate

/-!
# Lifting an Automorphism Flow into `M.U` with `HasDerivAt` (`SmoothLift`)

Lifts the smooth family of sections `v : ℝ → Directions a` and its initial velocity `vdot` from
`flow_section_of_aut` into the Sobolev Banach space `M.U` as `γ : ℝ → M.U` and `u_aut : M.U`,
and proves `HasDerivAt γ u_aut 0`.
-/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal
open Filter Set Topology MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- Lift a smooth 1-parameter family of curve automorphisms `Φ` with `Φ 0 = refl` into a curve
`γ : ℝ → M.U` with `γ 0 = 0`, `HasDerivAt γ u_aut 0`, `c.exp (a.u z) (M.ξ (γ t) z) = a.u ((Φ t).hom z)`
for `|t| < ε`, and `M.ξ u_aut (ν z) = mfderiv (a.u ∘ ν) z (∂_t|_0 (Φ t).lift z)`. -/
theorem smooth_lift_of_aut {a : ThickenedMap J β α} {k : ℕ} {p : ℝ} {M : Model a k p}
    (c : Coordinates M) (Φ : ℝ → MarkedCurve.Iso a.domain a.domain)
    (hΦ0 : Φ 0 = MarkedCurve.Iso.refl a.domain)
    (hΦsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × a.domain.curve.N => (Φ q.1).lift q.2)) :
    ∃ (ε : ℝ) (γ : ℝ → M.U) (u_aut : M.U),
      0 < ε ∧
      γ 0 = 0 ∧
      HasDerivAt γ u_aut 0 ∧
      (∀ t, |t| < ε → ∀ z : a.domain.curve.C, c.exp (a.u z) (M.ξ (γ t) z) = a.u ((Φ t).hom z)) ∧
      (∀ z : a.domain.curve.N,
        M.ξ u_aut (a.domain.curve.ν z) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (a.u ∘ a.domain.curve.ν) z
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => (Φ t).lift z) 0 (1 : ℝ))) := by
  classical
  obtain ⟨ε, v, vdot, O, hε, hv0, hv_exp, hvdot_eq, hO, hsrc_cd, hsrc_deriv⟩ :=
    flow_section_of_aut c Φ hΦ0 hΦsm
  have hp : 1 < p := M.order.1
  have hcd_vdot : ∀ i j, ContDiffOn ℝ k (M.H.source vdot i j) (O i) := fun i j => by
    have hfd := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EL.PlaneCoord))).contDiff.comp_contDiffOn
      ((hsrc_cd i j).fderiv_of_isOpen (m := (k : ℕ)) (Metric.isOpen_ball.prod (hO i).1)
        (by exact_mod_cast (by omega : k + 1 ≤ k + 2)))
    refine (hfd.comp (contDiffOn_const.prod contDiffOn_id)
      (fun y hy => ⟨Metric.mem_ball_self hε, hy⟩)).congr (fun y hy => ?_)
    have hd : DifferentiableAt ℝ (fun q : ℝ × EL.PlaneCoord => M.H.source (v q.1) i j q.2) (0, y) :=
      ((hsrc_cd i j (0, y) ⟨Metric.mem_ball_self hε, hy⟩).contDiffAt
        ((Metric.isOpen_ball.prod (hO i).1).mem_nhds ⟨Metric.mem_ball_self hε, hy⟩)).differentiableAt
          (by exact_mod_cast (show 1 ≤ k + 2 by omega))
    have hcomp : HasDerivAt (fun t : ℝ => M.H.source (v t) i j y)
        (fderiv ℝ (fun q : ℝ × EL.PlaneCoord => M.H.source (v q.1) i j q.2) (0, y) (1, 0)) 0 := by
      have h1 := (hd.hasFDerivAt.comp (0 : ℝ)
        ((hasFDerivAt_id (0 : ℝ)).prod (hasFDerivAt_const (𝕜 := ℝ) y 0))).hasDerivAt
      simpa [Function.comp] using h1
    exact (hsrc_deriv i j y hy).unique hcomp
  have hv_mem : ∀ t : ℝ, |t| < ε → v t ∈ Set.range M.ξ := fun t ht => by
    rw [M.source]
    intro i j
    have hcd : ContDiffOn ℝ k (M.H.source (v t) i j) (O i) :=
      ((hsrc_cd i j).comp (contDiffOn_const.prod contDiffOn_id)
        (fun y hy => ⟨by simpa [Metric.mem_ball, Real.dist_eq] using ht, hy⟩)).of_le
          (by exact_mod_cast (by omega : k ≤ k + 2))
    exact ⟨⟨_, hasChartWeakJet_of_contDiffOn (M.H.isOpen i) (hO i).1 (M.H.compact i).1 (hO i).2.1 hcd⟩,
      hcd.continuousOn.mono (subset_closure.trans (hO i).2.1)⟩
  have hvdot_mem : vdot ∈ Set.range M.ξ := by
    rw [M.source]
    intro i j
    exact ⟨⟨_, hasChartWeakJet_of_contDiffOn (M.H.isOpen i) (hO i).1 (M.H.compact i).1 (hO i).2.1 (hcd_vdot i j)⟩,
      (hcd_vdot i j).continuousOn.mono (subset_closure.trans (hO i).2.1)⟩
  let γ : ℝ → M.U := fun t =>
    if ht : |t| < ε then if t = 0 then 0 else Classical.choose (hv_mem t ht) else 0
  obtain ⟨u_aut, hu_aut⟩ := hvdot_mem
  have hγ0 : γ 0 = 0 := by simp [γ, hε]
  have hγ_ξ : ∀ t : ℝ, |t| < ε → M.ξ (γ t) = v t := fun t ht => by
    by_cases h0 : t = 0
    · subst h0; simp [hγ0, hv0]
    · simp only [γ, dif_pos ht, if_neg h0]; exact Classical.choose_spec (hv_mem t ht)
  have hderiv : HasDerivAt γ u_aut 0 := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c₀ hc₀
    let Csum : ℝ := ∑ i : Fin M.H.count, ∑ _j : Fin M.H.dim,
      (((EL.chartMultiIndices k).card : ℝ) * (volume (M.H.core i)).toReal) ^ (1 / p)
    have hCsum_nonneg : 0 ≤ Csum := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg) _
    let η : ℝ := c₀ / (Csum + 1)
    have hη : 0 < η := div_pos hc₀ (by linarith)
    have hδ_each : ∀ (i : Fin M.H.count) (j : Fin M.H.dim) (ab : ℕ × ℕ),
        ab ∈ EL.chartMultiIndices k →
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ t : ℝ, |t| < δ → ∀ y ∈ closure (M.H.core i),
          |iterDirDeriv (EL.chartDirectionWord ab) (M.H.source (v t) i j) y -
            t * iterDirDeriv (EL.chartDirectionWord ab) (M.H.source vdot i j) y| ≤ η * |t| := by
      intro i j ab hab
      have hlen : (EL.chartDirectionWord ab).length ≤ k := by
        simp only [EL.chartDirectionWord, List.length_append, List.length_replicate]
        exact (Finset.mem_filter.mp hab).2
      let f_ij : ℝ × EL.PlaneCoord → ℝ := fun q => M.H.source (v q.1) i j q.2
      let h_ab : ℝ × EL.PlaneCoord → ℝ := fun q =>
        iterDirDeriv (EL.chartDirectionWord ab) (fun y => f_ij (q.1, y)) q.2
      have hh_cd : ContDiffOn ℝ 2 h_ab (Metric.ball 0 ε ×ˢ O i) :=
        iterDirDeriv_joint_contDiffOn _ Metric.isOpen_ball (hO i).1
          ((hsrc_cd i j).of_le (by exact_mod_cast (by omega : 2 + (EL.chartDirectionWord ab).length ≤ k + 2)))
      have hh0 : ∀ y ∈ O i, h_ab (0, y) = 0 := fun y _ => by
        have hzero : (fun y' => f_ij (0, y')) = fun _ => (0 : ℝ) := funext fun y' => by
          simp [f_ij, hv0, Cover.source, Cover.components]
        change iterDirDeriv (EL.chartDirectionWord ab) (fun y' => f_ij (0, y')) y = 0
        rw [hzero]
        have : ∀ w : List EL.PlaneCoord, ∀ y', iterDirDeriv w (fun _ => (0 : ℝ)) y' = 0 := fun w => by
          induction w with
          | nil => intro _; rfl
          | cons u w ihw => intro y'; change fderiv ℝ (iterDirDeriv w (fun _ => 0)) y' u = 0; simp [funext ihw]
        exact this _ y
      obtain ⟨δ, hδ, hδε, hbd⟩ := uniform_taylor_bound hε (hO i).1 (M.H.compact i).1 (hO i).2.1 hh_cd hh0 hη
      refine ⟨δ, hδ, hδε, fun t ht y hy => ?_⟩
      have hcomm := iterDirDeriv_deriv_comm (EL.chartDirectionWord ab) Metric.isOpen_ball
        (Metric.mem_ball_self hε) (hO i).1
        ((hsrc_cd i j).of_le (by exact_mod_cast (by omega : (EL.chartDirectionWord ab).length + 2 ≤ k + 2)))
        y ((hO i).2.1 hy)
      have hev_vd : ∀ w : List EL.PlaneCoord, ∀ y' ∈ O i,
          iterDirDeriv w (M.H.source vdot i j) y' = iterDirDeriv w (fun y'' => deriv (fun s => f_ij (s, y'')) 0) y' := by
        intro w; induction w with
        | nil => exact fun y' hy' => (hsrc_deriv i j y' hy').deriv.symm
        | cons u w ihw =>
          intro y' hy'
          have hev : iterDirDeriv w (M.H.source vdot i j) =ᶠ[𝓝 y']
              iterDirDeriv w (fun y'' => deriv (fun s => f_ij (s, y'')) 0) :=
            Filter.eventually_of_mem ((hO i).1.mem_nhds hy') (fun y'' hy'' => ihw y'' hy'')
          change fderiv ℝ _ y' u = fderiv ℝ _ y' u
          rw [hev.fderiv_eq]
      rw [hev_vd _ y ((hO i).2.1 hy), hcomm]
      exact hbd t ht y hy
    have hδ_all : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ i j, ∀ ab ∈ EL.chartMultiIndices k,
        ∀ t : ℝ, |t| < δ → ∀ y ∈ closure (M.H.core i),
          |iterDirDeriv (EL.chartDirectionWord ab) (M.H.source (v t) i j) y -
            t * iterDirDeriv (EL.chartDirectionWord ab) (M.H.source vdot i j) y| ≤ η * |t| := by
      let idx := (Finset.univ : Finset (Fin M.H.count)) ×ˢ
        ((Finset.univ : Finset (Fin M.H.dim)) ×ˢ EL.chartMultiIndices k)
      choose δf hδf using fun q : Fin M.H.count × (Fin M.H.dim × (ℕ × ℕ)) =>
        show ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ (q ∈ idx → ∀ t : ℝ, |t| < δ → ∀ y ∈ closure (M.H.core q.1),
          |iterDirDeriv (EL.chartDirectionWord q.2.2) (M.H.source (v t) q.1 q.2.1) y -
            t * iterDirDeriv (EL.chartDirectionWord q.2.2) (M.H.source vdot q.1 q.2.1) y| ≤ η * |t|) from
        if hq : q ∈ idx then
          let ⟨δ, h1, h2, h3⟩ := hδ_each q.1 q.2.1 q.2.2 (Finset.mem_product.mp (Finset.mem_product.mp hq).2).2
          ⟨δ, h1, h2, fun _ => h3⟩
        else ⟨ε, hε, le_rfl, fun hq' => absurd hq' hq⟩
      let δ : ℝ := idx.fold min ε δf
      have hδp : 0 < δ := by
        have : ∀ s : Finset _, 0 < s.fold min ε δf := fun s => by
          induction s using Finset.induction_on with
          | empty => exact hε
          | @insert a s _ ih =>
            rw [Finset.fold_insert_idem]; exact lt_min (hδf a).1 ih
        exact this idx
      have hδle : δ ≤ ε := by
        have : ∀ s : Finset _, s.fold min ε δf ≤ ε := fun s => by
          induction s using Finset.induction_on with
          | empty => exact le_rfl
          | @insert a s _ ih => rw [Finset.fold_insert_idem]; exact le_trans (min_le_right _ _) ih
        exact this idx
      have hδq : ∀ q ∈ idx, δ ≤ δf q := fun q hq => by
        have : ∀ s : Finset _, q ∈ s → s.fold min ε δf ≤ δf q := fun s => by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s _ ih =>
            intro hm; rw [Finset.fold_insert_idem]
            rcases Finset.mem_insert.mp hm with rfl | hs
            · exact min_le_left _ _
            · exact le_trans (min_le_right _ _) (ih hs)
        exact this idx hq
      refine ⟨δ, hδp, hδle, fun i j ab hab t ht y hy => ?_⟩
      have hq : (i, (j, ab)) ∈ idx := Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, hab⟩⟩
      exact (hδf (i, (j, ab))).2.2 hq t (lt_of_lt_of_le ht (hδq _ hq)) y hy
    obtain ⟨δ, hδ, hδε, hbound⟩ := hδ_all
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with t ht
    have ht_abs : |t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    have ht_ε : |t| < ε := lt_of_lt_of_le ht_abs hδε
    rw [hγ0, sub_zero, sub_zero, M.snorm]
    have hsum_le : M.H.norm k p (M.H.source (M.ξ (γ t - t • u_aut))) ≤ η * |t| * Csum := by
      unfold Cover.norm
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hfun : M.H.source (M.ξ (γ t - t • u_aut)) i j =
          fun y => M.H.source (v t) i j y - t * M.H.source vdot i j y := funext fun y => by
        simp [Cover.source, Cover.components, map_sub, _root_.map_smul, hγ_ξ t ht_ε, hu_aut]
      rw [hfun]
      have hcd_vt : ContDiffOn ℝ k (M.H.source (v t) i j) (O i) :=
        ((hsrc_cd i j).comp (contDiffOn_const.prod contDiffOn_id)
          (fun y hy => ⟨by simpa [Metric.mem_ball, Real.dist_eq] using ht_ε, hy⟩)).of_le
            (by exact_mod_cast (by omega : k ≤ k + 2))
      have hcd_tvdot : ContDiffOn ℝ k (fun y => t * M.H.source vdot i j y) (O i) :=
        contDiffOn_const.mul (hcd_vdot i j)
      have hcd_sub : ContDiffOn ℝ k (fun y => M.H.source (v t) i j y - t * M.H.source vdot i j y) (O i) :=
        hcd_vt.sub hcd_tvdot
      have hjet := hasChartWeakJet_of_contDiffOn (p := p) (M.H.isOpen i) (hO i).1 (M.H.compact i).1 (hO i).2.1 hcd_sub
      refine chartSobolevNorm_le_of_jet_bound (M.H.isOpen i) (M.H.compact i).1 hp
        (mul_nonneg hη.le (abs_nonneg t)) hjet ?_
      intro ab hab y hy
      have hlen : (EL.chartDirectionWord ab).length ≤ k := by
        simp only [EL.chartDirectionWord, List.length_append, List.length_replicate]
        exact (Finset.mem_filter.mp hab).2
      rw [iterDirDeriv_sub _ (hO i).1 (hcd_vt.of_le (by exact_mod_cast hlen))
            (hcd_tvdot.of_le (by exact_mod_cast hlen)) y ((hO i).2.1 (subset_closure hy)),
          iterDirDeriv_smul _ (hO i).1 t ((hcd_vdot i j).of_le (by exact_mod_cast hlen)) y ((hO i).2.1 (subset_closure hy))]
      exact hbound i j ab hab t ht_abs y (subset_closure hy)
    have hstep1 : η * |t| * Csum ≤ η * |t| * (Csum + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (mul_nonneg hη.le (abs_nonneg t))
    have hstep2 : η * |t| * (Csum + 1) = c₀ * ‖t‖ := by
      rw [Real.norm_eq_abs, mul_right_comm]
      exact congrArg (· * |t|) (div_mul_cancel₀ c₀ (ne_of_gt (add_pos_of_nonneg_of_pos hCsum_nonneg zero_lt_one)))
    exact (hsum_le.trans hstep1).trans_eq hstep2
  exact ⟨ε, γ, u_aut, hε, hγ0, hderiv, fun t ht z => by rw [hγ_ξ t ht]; exact hv_exp t ht z,
    fun z => by rw [hu_aut]; exact hvdot_eq z⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg
