import ImplicitAtlas.Specs.Full.GW.AtlasFamilyResidualNeck
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Lip.PieceSetup

/-!
# Pardon B.8.2 · Uniform Neck Directional Derivative Lipschitz Bound (`Basic`)

Assembles `ImplicitAtlas.Full.GW.AtlasFamilyResidualNeck.UniformNeckDiffLip` by combining
the parameter-uniform composition/product jet bounds (`NodeBound`) on the fixed compact box
`K_x ×ˢ Metric.closedBall 0 r_v` with `dnform2SubZero` (`PointwiseDiff`).
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyResidualDiff ImplicitAtlas.Full.GW.AtlasFamilyResidualNeck
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Lip
open Set MeasureTheory Filter
open scoped Topology ContDiff BigOperators Classical

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Lip.Basic

set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

variable {I : Context}

private abbrev State2Idx (I : Context) :=
  G.UnitFrame (I := I) ⊕ G.UnitFrame (I := I)

private def state2Equiv (g : G I) (j : Fin g.D.N) :
    (State2Idx I → ℝ) ≃L[ℝ] (I.V × I.R) :=
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  haveI : T2Space I.V := t2Space_of_metric_ps
  haveI : T2Space I.R := t2Space_of_metric_ps
  haveI : T2Space (State2Idx I → ℝ) := t2Space_of_metric_ps
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => ((g.nodeFrame j).symm (fun α => q (Sum.inl α)), fun β => q (Sum.inr β))
      invFun := fun p a => match a with
        | Sum.inl α => g.nodeFrame j p.1 α
        | Sum.inr β => p.2 β
      map_add' := fun q₁ q₂ => Prod.ext (_root_.map_add (g.nodeFrame j).symm _ _) rfl
      map_smul' := fun c q => Prod.ext (_root_.map_smul (g.nodeFrame j).symm c _) rfl
      left_inv := fun q => by funext a; rcases a with α | β <;> simp
      right_inv := fun ⟨x, v⟩ => Prod.ext (by simp) rfl }

private lemma ae_period_of_ae_strip {r : CylinderRegion} {P : PlaneCoord → Prop}
    (hae : ∀ᵐ y ∂(volume.restrict r.period), y ∈ r.strip)
    (h : ∀ᵐ y ∂(volume.restrict r.strip), P y) :
    ∀ᵐ y ∂(volume.restrict r.period), P y := by
  rw [ae_restrict_iff' r.isOpen_strip.measurableSet] at h
  filter_upwards [hae, ae_restrict_of_ae h] with y hy hp using hp hy

private lemma neckDiffLip_node {g : G I} {w : W g} (hg : g.Good) (hw : w.Good) (j : Fin g.D.N) :
    ∃ R_j C_j : ℝ, 0 < R_j ∧ 0 < C_j ∧
      ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X, ‖ξ‖ ≤ R_j → ∀ ζ : (w.f p).X,
        ∃ bj : ℝ, CylSq false (g.D.k - 1) g.D.δ (p.1 j)
          (g.neckForm p (fun z v => diffForm w p ξ ζ z v - w.form p ((w.f p).D ζ) z v) j) 0 bj ∧
          bj ≤ C_j * ‖ξ‖ ^ 2 * ‖ζ‖ ^ 2 := by
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  haveI : T2Space I.V := t2Space_of_metric_ps
  haveI : T2Space I.R := t2Space_of_metric_ps
  haveI : T2Space (State2Idx I → ℝ) := t2Space_of_metric_ps
  have hk6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hδ0 : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  have hδ1 : g.D.δ < 1 := hg.1.2.2.2.2.2.2.2.2.2.2.1
  let m : ℕ := g.D.k - 2
  have hm2 : 2 ≤ m := by omega
  have hm_succ : m + 1 = g.D.k - 1 := by omega
  have hm_succ2 : m + 2 = g.D.k := by omega
  rcases hw.2.2.2.2.1 with ⟨_, r₀, _, hr₀_pos, hemb⟩
  obtain ⟨C_neck, _, hneck_raw⟩ := neck_sobolev_bound hg
  let C_n : ℝ := max C_neck 1
  have hCn_pos : 0 < C_n := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hCn1 : 1 ≤ C_n := le_max_right _ _
  have hCneck_le : C_neck ≤ C_n := le_max_left _ _
  obtain ⟨C_fp, hCfp0, hfp_unif⟩ := flatPlane_uniform_decay hg j
  obtain ⟨K_x, r_v, hKx_cpt, hrv_pos, hK_sub, hfp_K_nhds⟩ := flatPlane_uniform_compact_ball hg j
  let R_j : ℝ := min (r₀ / 2) (r_v / (2 * C_n))
  have hRj_pos : 0 < R_j := lt_min (half_pos hr₀_pos) (div_pos hrv_pos (by positivity))
  -- Fixed compact state set `K₂ ⊆ Ω₂` for `(fp, v_ξ)`
  let e := state2Equiv g j
  let Ω_raw : Set (I.V × I.R) := exp2Dom g j ∩ {q : I.V × I.R | (q.1, (0 : I.R)) ∈ exp2Dom g j}
  have hΩ_raw : IsOpen Ω_raw := (exp2Dom_open hg j).inter
    ((exp2Dom_open hg j).preimage (continuous_fst.prod_mk continuous_const))
  let Ω₂ : Set (State2Idx I → ℝ) := e ⁻¹' Ω_raw
  let K₂ : Set (State2Idx I → ℝ) := e ⁻¹' (K_x ×ˢ Metric.closedBall (0 : I.R) r_v)
  have hΩ₂ : IsOpen Ω₂ := hΩ_raw.preimage e.continuous
  have hK₂ : IsCompact K₂ := by
    have h := (hKx_cpt.prod (isCompact_closedBall (0 : I.R) r_v)).image e.symm.continuous
    convert h using 1; ext q; constructor
    · intro hq; exact ⟨e q, hq, e.symm_apply_apply q⟩
    · rintro ⟨x, hx, rfl⟩; simp only [K₂, mem_preimage, e.apply_symm_apply]; exact hx
  have hK₂Ω₂ : K₂ ⊆ Ω₂ := fun q hq => by
    refine ⟨hK_sub hq, hK_sub ⟨hq.1, ?_⟩⟩
    rw [Metric.mem_closedBall, dist_self]; exact hrv_pos.le
  have hK₂_seg : ∀ q ∈ K₂, ∀ t ∈ Icc (0 : ℝ) 1, projInl q + t • (q - projInl q) ∈ K₂ := by
    intro q hq t ht
    have h1 : (e (projInl q + t • (q - projInl q))).1 = (e q).1 := by
      change (g.nodeFrame j).symm _ = (g.nodeFrame j).symm _
      congr 1; funext α; simp [projInl]
    have h2 : (e (projInl q + t • (q - projInl q))).2 = t • (e q).2 := by
      dsimp only [e, state2Equiv]; funext β; simp [projInl]
    refine ⟨h1.symm ▸ hq.1, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, h2, norm_smul, Real.norm_of_nonneg ht.1]
    have hqv : ‖(e q).2‖ ≤ r_v := by simpa [Metric.mem_closedBall, dist_zero_right] using hq.2
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans (by simpa using hqv)
  -- Uniform constants independent of `(p, b, ξ, ζ)`
  let M_x : ℝ := ‖(g.nodeFrame j).toLinearMap.toContinuousLinearMap‖ * C_fp
  have hMx0 : 0 ≤ M_x := by positivity
  let M_v : ℝ := 1
  have hMv0 : 0 ≤ M_v := zero_le_one
  let R_max : ℝ := r_v
  have hRmax0 : 0 ≤ R_max := hrv_pos.le
  let M_z : ℝ := max M_x (M_v * R_max)
  have hMz0 : 0 ≤ M_z := le_trans hMx0 (le_max_left _ _)
  let E_exp : ℝ := 2 / (2 * g.D.δ)
  have hE0 : 0 ≤ E_exp := by positivity
  let E_fp : ℝ := 2 / (2 * (1 - g.D.δ))
  have hEfp0 : 0 ≤ E_fp := div_nonneg (by norm_num) (by linarith)
  let S_x : ℝ := M_x ^ 2 * E_fp
  have hSx0 : 0 ≤ S_x := by positivity
  let S_v : ℝ := 1
  have hSv0 : 0 ≤ S_v := zero_le_one
  let S_z : ℝ := max S_x (R_j ^ 2)
  have hSz0 : 0 ≤ S_z := le_trans hSx0 (le_max_left _ _)
  -- Smoothness helpers on `Ω₂`
  have hF_plain : ∀ {H : I.V × I.R → ℝ}, ContDiffOn ℝ ∞ H (exp2Dom g j) →
      ContDiffOn ℝ ∞ (fun q : State2Idx I → ℝ => H (e q)) Ω₂ := fun hH =>
    hH.comp e.contDiff.contDiffOn fun q hq => hq.1
  have hF_diff : ∀ {H : I.V × I.R → ℝ}, ContDiffOn ℝ ∞ H (exp2Dom g j) →
      ContDiffOn ℝ ∞ (fun q : State2Idx I → ℝ => H (e q) - H ((e q).1, (0 : I.R))) Ω₂ := fun hH =>
    (hH.comp e.contDiff.contDiffOn fun q hq => hq.1).sub
      (hH.comp ((contDiff_fst.comp e.contDiff).prod contDiff_const).contDiffOn fun q hq => hq.2)
  have hF_eq0 : ∀ (q : State2Idx I → ℝ),
      (∀ β : G.UnitFrame (I := I), q (Sum.inr β) = 0) →
      e q = ((e q).1, (0 : I.R)) := fun q hq0 => Prod.ext rfl (by funext β; exact hq0 β)
  -- Choose uniform term constants BEFORE `p, ξ, ζ`
  choose C1 hC10 hC1 using fun t : Fin 2 × G.UnitFrame (I := I) × G.UnitFrame (I := I) × G.UnitFrame (I := I) =>
    unif_comp_vanish_mul_term hΩ₂ hK₂ hK₂Ω₂ hK₂_seg
      (hF_diff (d2_smooth hg j (coeffU_smooth hg j t.2.1 t.2.2.1) t.2.2.2))
      (fun q _ hq0 => by rw [hF_eq0 q hq0, sub_self]) hMx0 hMv0 hRmax0 hm2
  choose C2 hC20 hC2 using fun t : Fin 2 × G.UnitFrame (I := I) × G.UnitFrame (I := I) × G.UnitFrame (I := I) =>
    unif_comp_mul_term hΩ₂ hK₂ hK₂Ω₂
      (hF_plain (d2_smooth hg j (coeffV_smooth hg j t.2.1 t.2.2.1) t.2.2.2)) hMz0 hm2
  choose C3 hC30 hC3 using fun t : Fin 2 × G.UnitFrame (I := I) × G.UnitFrame (I := I) × G.UnitFrame (I := I) =>
    unif_comp_vanish_mul_term hΩ₂ hK₂ hK₂Ω₂ hK₂_seg
      (hF_diff (d2_smooth hg j (coeffU'_smooth hg j (cst t.1) t.2.1 t.2.2.1) t.2.2.2))
      (fun q _ hq0 => by rw [hF_eq0 q hq0, sub_self]) hMx0 hMv0 hRmax0 hm2
  choose C4 hC40 hC4 using fun t : Fin 2 × G.UnitFrame (I := I) × G.UnitFrame (I := I) × G.UnitFrame (I := I) =>
    unif_comp_mul_term hΩ₂ hK₂ hK₂Ω₂
      (hF_plain (d2_smooth hg j (coeffV'_smooth hg j (cst t.1) t.2.1 t.2.2.1) t.2.2.2)) hMz0 hm2
  choose C5 hC50 hC5 using fun t : Fin 2 × G.UnitFrame (I := I) × G.UnitFrame (I := I) =>
    unif_comp_vanish_mul_term hΩ₂ hK₂ hK₂Ω₂ hK₂_seg
      (hF_diff (coeffV_smooth hg j t.2.1 t.2.2))
      (fun q _ hq0 => by rw [hF_eq0 q hq0, sub_self]) hMx0 hMv0 hRmax0 hm2
  choose C6 hC60 hC6 using fun t : Fin 2 × G.UnitFrame (I := I) × G.UnitFrame (I := I) =>
    unif_comp_vanish_mul_term hΩ₂ hK₂ hK₂Ω₂ hK₂_seg
      (hF_diff (coeffV'_smooth hg j (cst t.1) t.2.1 t.2.2))
      (fun q _ hq0 => by rw [hF_eq0 q hq0, sub_self]) hMx0 hMv0 hRmax0 hm2
  -- Assemble the scalar factors for the 6 terms
  let P2 : ℝ := ((2 : ℝ) ^ (m + 1)) ^ 2
  let K_fp : ℝ := P2 * ((2 * C_n) ^ 2 * S_x + M_x ^ 2) + (2 * C_n * M_x) ^ 2 * (E_exp + S_x + S_v)
  let K_v : ℝ := P2 * ((2 * C_n) ^ 2 + C_n ^ 2) + (2 * C_n * C_n) ^ 2 * (E_exp + S_z)
  let K_d : ℝ := 1 + C_n ^ 2 * (E_exp + S_x + S_v)
  let N_f : ℝ := (Fintype.card (G.UnitFrame (I := I)) : ℝ)
  let B_coord : Fin 2 × G.UnitFrame (I := I) → ℝ := fun ⟨a, i⟩ =>
    let b1 := N_f * ∑ α, N_f * ∑ γ, C1 (a, i, α, γ) * (2 * C_n) ^ 2 * K_fp
    let b2 := N_f * ∑ β, N_f * ∑ γ, C2 (a, i, β, γ) * K_v
    let b3 := N_f * ∑ α, N_f * ∑ γ, C3 (a, i, α, γ) * (2 * C_n) ^ 2 * K_fp
    let b4 := N_f * ∑ β, N_f * ∑ γ, C4 (a, i, β, γ) * K_v
    let b5 := N_f * ∑ β, C5 (a, i, β) * (2 * C_n) ^ 2 * K_d
    let b6 := N_f * ∑ β, C6 (a, i, β) * (2 * C_n) ^ 2 * K_d
    2 * (2 * (2 * (2 * (2 * (b1 + b2) + b3) + b4) + b5) + b6)
  have hB_coord0 : ∀ l, 0 ≤ B_coord l := fun ⟨a, i⟩ => by
    have hKfp : 0 ≤ K_fp := by positivity
    have hKv : 0 ≤ K_v := by positivity
    have hKd : 0 ≤ K_d := by positivity
    have hb1 : 0 ≤ N_f * ∑ α, N_f * ∑ γ, C1 (a, i, α, γ) * (2 * C_n) ^ 2 * K_fp :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun α _ => mul_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun γ _ => mul_nonneg (mul_nonneg (hC10 _) (sq_nonneg _)) hKfp))
    have hb2 : 0 ≤ N_f * ∑ β, N_f * ∑ γ, C2 (a, i, β, γ) * K_v :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun β _ => mul_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun γ _ => mul_nonneg (hC20 _) hKv))
    have hb3 : 0 ≤ N_f * ∑ α, N_f * ∑ γ, C3 (a, i, α, γ) * (2 * C_n) ^ 2 * K_fp :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun α _ => mul_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun γ _ => mul_nonneg (mul_nonneg (hC30 _) (sq_nonneg _)) hKfp))
    have hb4 : 0 ≤ N_f * ∑ β, N_f * ∑ γ, C4 (a, i, β, γ) * K_v :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun β _ => mul_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun γ _ => mul_nonneg (hC40 _) hKv))
    have hb5 : 0 ≤ N_f * ∑ β, C5 (a, i, β) * (2 * C_n) ^ 2 * K_d :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun β _ =>
        mul_nonneg (mul_nonneg (hC50 _) (sq_nonneg _)) hKd)
    have hb6 : 0 ≤ N_f * ∑ β, C6 (a, i, β) * (2 * C_n) ^ 2 * K_d :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun β _ =>
        mul_nonneg (mul_nonneg (hC60 _) (sq_nonneg _)) hKd)
    dsimp only [B_coord]; linarith
  let B_all : ℝ := ∑ l : Fin 2 × G.UnitFrame (I := I), B_coord l
  have hBall0 : 0 ≤ B_all := Finset.sum_nonneg fun l _ => hB_coord0 l
  let C_piece : ℝ := (((g.D.k - 1 : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (g.D.k - 1) *
    (Fintype.card (Fin 2 × G.UnitFrame (I := I)) : ℝ)) * B_all
  have hCpiece0 : 0 ≤ C_piece := by positivity
  let C_j : ℝ := 2 * C_piece + 1
  refine ⟨R_j, C_j, hRj_pos, by dsimp only [C_j]; linarith, ?_⟩
  have hΩ_nhds : ∀ᶠ p in 𝓝 (0 : g.D.P), p ∈ g.D.Ω :=
    hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1.mem_nhds hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  filter_upwards [hΩ_nhds, hemb, hw.2.2.2.2.2, hfp_K_nhds] with p hp hemb_p hgood_p hfp_K
  intro ξ hξ ζ
  have hξ_r0 : ‖ξ‖ ≤ r₀ / 2 := hξ.trans (min_le_left _ _)
  have hξ_rv : 2 * C_n * ‖ξ‖ ≤ r_v := by
    have h1 : ‖ξ‖ ≤ r_v / (2 * C_n) := hξ.trans (min_le_right _ _)
    have h2 : 2 * C_n * (r_v / (2 * C_n)) = r_v := mul_div_cancel₀ r_v (by positivity)
    linarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * C_n by positivity)]
  have mk_dom_nhds : ∀ {η : (w.f p).X}, ‖η‖ ≤ r₀ / 2 →
      ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), η + t • ζ ∈ w.dom p := fun {η} hη => by
    let δt : ℝ := (r₀ / 2) / (‖ζ‖ + 1)
    have hδt_pos : 0 < δt := div_pos (half_pos hr₀_pos) (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδt_pos] with t ht
    have ht_lt : |t| < δt := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    have hmul : |t| * ‖ζ‖ ≤ r₀ / 2 := by
      have h1 : |t| * ‖ζ‖ ≤ δt * (‖ζ‖ + 1) := mul_le_mul ht_lt.le (by linarith) (norm_nonneg ζ) hδt_pos.le
      have h2 : δt * (‖ζ‖ + 1) = r₀ / 2 := div_mul_cancel₀ _ (by positivity)
      linarith
    have hnorm : ‖η + t • ζ‖ ≤ r₀ := calc
      ‖η + t • ζ‖ ≤ ‖η‖ + ‖t • ζ‖ := norm_add_le _ _
      _ = ‖η‖ + |t| * ‖ζ‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ r₀ / 2 + r₀ / 2 := add_le_add hη hmul
      _ = r₀ := add_halves r₀
    exact (hemb_p (η + t • ζ)).1 hnorm
  have hdom_ξ := mk_dom_nhds hξ_r0
  have hdom_0 := mk_dom_nhds (show ‖(0 : (w.f p).X)‖ ≤ r₀ / 2 by rw [norm_zero]; exact (half_pos hr₀_pos).le)
  have hneck_p : ∀ (e' : g.Field p) (c' : g.D.S.E) (r' : ℝ), g.SourceSq p e' c' r' →
      ∃ c₀ : I.R, (∀ b' y, valid (p.1 j) (y 1) → ∀ l, l + 2 ≤ g.D.k →
        ‖iteratedFDeriv ℝ l (fun z => g.neckField p e' j b' z - c₀) y‖ ≤
          C_n * Real.exp (-g.D.δ * (neckKind g p j).region.distance y) * Real.sqrt r') ∧
        ‖c₀‖ ≤ C_n * Real.sqrt r' := fun e' c' r' hsrc' => by
    obtain ⟨c₀, _, hc₀_le, hbd⟩ := hneck_raw p hp e' c' r' hsrc' j
    exact ⟨c₀, fun b' y hval l hl => (hbd b' y hval l hl).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCneck_le (Real.exp_pos _).le) (Real.sqrt_nonneg _)),
      hc₀_le.trans (mul_le_mul_of_nonneg_right hCneck_le (Real.sqrt_nonneg _))⟩
  -- Piece-level quantitative bound for a single `b : Bool`
  have hpiece : ∀ (b : Bool), p.1 j = 0 ∨ b = true →
      ContinuousOn (g.neckForm p (fun z v => diffForm w p ξ ζ z v - w.form p ((w.f p).D ζ) z v) j b)
        {y | valid (p.1 j) (y 1)} ∧
      IsPeriodicIn (neckKind g p j).region
        (g.neckForm p (fun z v => diffForm w p ξ ζ z v - w.form p ((w.f p).D ζ) z v) j b) ∧
      ∃ s : ℝ, HasPieceNormSq (neckKind g p j).region 0 (g.D.k - 1) g.D.δ 0
        (g.neckForm p (fun z v => diffForm w p ξ ζ z v - w.form p ((w.f p).D ζ) z v) j b) s ∧
        s ≤ C_piece * (‖ξ‖ ^ 2 * ‖ζ‖ ^ 2) := by
    intro b hb
    let r := (neckKind g p j).region
    let fp := flatPlane g p j b
    let v_ξ := g.neckField p (w.fld p ξ) j b
    let v_ζ := g.neckField p (w.fld p ζ) j b
    have hsrc_ξ := hgood_p.1.2.2.1 ξ
    have hsrc_ζ := hgood_p.1.2.2.1 ζ
    have hae := ae_mem_strip_neckKind hg hp j
    obtain ⟨hE_int, hE_le⟩ := exp_integral_unif_neckKind hg hp j (α := 2 * g.D.δ) (by linarith)
    have hE_int' : IntegrableOn (fun y => Real.exp (-2 * g.D.δ * r.distance y)) r.period volume := by
      simpa [neg_mul] using hE_int
    have hE_le' : (∫ y in r.period, Real.exp (-2 * g.D.δ * r.distance y)) ≤ E_exp := by
      simpa [neg_mul] using hE_le
    -- `v_ξ` bound on ALL `valid` points for `hmem_K`
    have hvξ_val : ∀ y, valid (p.1 j) (y 1) → ‖v_ξ y‖ ≤ r_v := fun y hy => by
      obtain ⟨c₀, hdec, hc₀⟩ := hneck_p (w.fld p ξ) (w.coeff p ξ) (‖ξ‖ ^ 2) hsrc_ξ
      have h0 := hdec b y hy 0 (by omega)
      rw [norm_iteratedFDeriv_zero, Real.sqrt_sq (norm_nonneg _)] at h0
      rw [Real.sqrt_sq (norm_nonneg _)] at hc₀
      have hd0 : 0 ≤ r.distance y := by
        by_cases ha : p.1 j = 0
        · simp only [r, neckKind, ha, ↓reduceIte, PieceKind.region, CylinderRegion.distance, sub_zero]
          exact hy.1
        · simp only [r, neckKind, ha, ↓reduceIte, PieceKind.region, CylinderRegion.distance, sub_zero]
          exact le_min hy.1 (sub_nonneg.mpr (hy.2.resolve_left ha))
      have hexp1 : Real.exp (-g.D.δ * r.distance y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc ‖v_ξ y‖ = ‖(v_ξ y - c₀) + c₀‖ := by simp
        _ ≤ ‖v_ξ y - c₀‖ + ‖c₀‖ := norm_add_le _ _
        _ ≤ C_n * Real.exp (-g.D.δ * r.distance y) * ‖ξ‖ + C_n * ‖ξ‖ := by linarith
        _ ≤ C_n * 1 * ‖ξ‖ + C_n * ‖ξ‖ := by nlinarith [mul_nonneg hCn_pos.le (norm_nonneg ξ)]
        _ = 2 * C_n * ‖ξ‖ := by ring
        _ ≤ r_v := hξ_rv
    have hmem_K : ∀ y, valid (p.1 j) (y 1) → (fp y, v_ξ y) ∈ exp2Dom g j ∧ (fp y, (0 : I.R)) ∈ exp2Dom g j :=
      fun y hy => ⟨hK_sub ⟨hfp_K b hb y hy, by rw [Metric.mem_closedBall, dist_zero_right]; exact hvξ_val y hy⟩,
        hK_sub ⟨hfp_K b hb y hy, by rw [Metric.mem_closedBall, dist_self]; exact hrv_pos.le⟩⟩
    obtain ⟨hcont, hper⟩ := neckDiffSubD_cont_and_per hg hp hgood_p.1 hgood_p.2.1 hdom_ξ hdom_0 j b hb hmem_K
    refine ⟨hcont, hper, ?_⟩
    -- Smoothness of `fp`, `v_ξ`, `v_ζ` on `r.strip`
    obtain ⟨ε, hε0, _, hfp_sm, _, _, _⟩ := flatPlane_smooth_and_decay hg hp j b hb
    have hfp_cd : ContDiffOn ℝ ∞ fp r.strip := hfp_sm.mono fun y hy => by
      have hval := strip_val_neckKind hy
      exact ⟨by linarith [hval.1], hval.2.imp id fun h => by linarith⟩
    have hvξ_cd : ContDiffOn ℝ (m : WithTop ℕ∞) v_ξ r.strip := fun y hy =>
      (neckField_contDiffAt_valid hg hp hsrc_ξ j b hb (strip_val_neckKind hy)).contDiffWithinAt
    have hvζ_cd : ContDiffOn ℝ (m : WithTop ℕ∞) v_ζ r.strip := fun y hy =>
      (neckField_contDiffAt_valid hg hp hsrc_ζ j b hb (strip_val_neckKind hy)).contDiffWithinAt
    -- Extract uniform jets and bounds for `v_ξ` and `v_ζ`
    obtain ⟨J_ξ, hJ_ξ, hJ_ξ_l2, hvξ_pt, hvξ_der⟩ := extract_neckField_unif hg hp j b hb hCn_pos.le hneck_p hsrc_ξ
    obtain ⟨J_ζ, hJ_ζ, hJ_ζ_l2, hvζ_pt, hvζ_der⟩ := extract_neckField_unif hg hp j b hb hCn_pos.le hneck_p hsrc_ζ
    -- Build 2-component state `z₂ = (fp, v_ξ)` and its jet `Jz₂`
    let R_v : ℝ := 2 * C_n * ‖ξ‖
    have hRv0 : 0 ≤ R_v := by positivity
    let z₂ : PlaneCoord → State2Idx I → ℝ := fun y => e.symm (fp y, v_ξ y)
    let Jz₂ : List (Fin 2) → PlaneCoord → State2Idx I → ℝ := fun u y a =>
      match a with
      | Sum.inl α => partialWord u (fun y' => g.nodeFrame j (fp y') α) y
      | Sum.inr β => J_ξ u y β
    have hz₂_cd : ContDiffOn ℝ (m : WithTop ℕ∞) z₂ r.strip :=
      e.symm.contDiff.comp_contDiffOn ((hfp_cd.of_le (WithTop.coe_le_coe.mpr le_top)).prod hvξ_cd)
    have hz₂K : ∀ y ∈ r.strip, z₂ y ∈ K₂ := fun y hy => by
      simp only [K₂, mem_preimage, z₂, e.apply_symm_apply]
      exact ⟨hfp_K b hb y (strip_val_neckKind hy), by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hvξ_val y (strip_val_neckKind hy)⟩
    have hz₂_inr0 : ∀ y ∈ r.strip, ∀ β, ‖z₂ y (Sum.inr β)‖ ≤ R_v := fun y hy β =>
      (norm_le_pi_norm (v_ξ y) β).trans (hvξ_pt y hy)
    have hfp_bound : ∀ (w' : List (Fin 2)), 1 ≤ w'.length → w'.length ≤ g.D.k → ∀ α,
        (∀ y ∈ r.strip, ‖partialWord w' (fun y' => g.nodeFrame j (fp y') α) y‖ ≤ M_x * Real.exp (-r.distance y)) ∧
        InWeightedL2 r g.D.δ (partialWord w' (fun y' => g.nodeFrame j (fp y') α)) ∧
        weightedL2Sq r g.D.δ (partialWord w' (fun y' => g.nodeFrame j (fp y') α)) ≤ S_x := fun w' hw1 hwk α =>
      flatPlane_unif_coord_and_l2 hg hp j b hb hCfp0 (hfp_unif hp b hb) hfp_cd α hw1 hwk
    have hz₂_inl : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ m → ∀ y ∈ r.strip, ∀ α,
        ‖partialWord u (fun y' => z₂ y' (Sum.inl α)) y‖ ≤ M_x * Real.exp (-g.D.δ * r.distance y) :=
      fun u hu1 hum y hy α => by
        have h1 := (hfp_bound u hu1 (by omega) α).1 y hy
        have hd0 : 0 ≤ r.distance y := cylinderRegion_distance_nonneg_of_mem_strip r hy
        exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hMx0)
    have hz₂_inr : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ m → ∀ y ∈ r.strip, ∀ β,
        ‖partialWord u (fun y' => z₂ y' (Sum.inr β)) y‖ ≤ M_v * R_v * Real.exp (-g.D.δ * r.distance y) :=
      fun u hu1 hum y hy β => by
        have h1 := hvξ_der u hu1 hum y hy β
        have h2 : C_n * ‖ξ‖ ≤ M_v * R_v := by dsimp only [M_v, R_v]; linarith [mul_nonneg hCn_pos.le (norm_nonneg ξ)]
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
    have hz₂_dec : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ m → ∀ y ∈ r.strip,
        ‖partialWord u z₂ y‖ ≤ M_z * Real.exp (-g.D.δ * r.distance y) := fun u hu1 hum y hy => by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg hMz0 (Real.exp_pos _).le)]
      rintro (α | β)
      · rw [partialWord_pi_apply r.isOpen_strip hz₂_cd u hum y hy (Sum.inl α)]
        exact (hz₂_inl u hu1 hum y hy α).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      · rw [partialWord_pi_apply r.isOpen_strip hz₂_cd u hum y hy (Sum.inr β)]
        exact (hz₂_inr u hu1 hum y hy β).trans (mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hξ_rv hMv0).trans (le_max_right _ _)) (Real.exp_pos _).le)
    have hJz₂ : HasCovJet r.strip 0 (m + 1) z₂ Jz₂ := by
      refine hasCovJet_pi_of_coord r.isOpen_strip (fun a u y _ => Jz₂ u y a) fun a => ?_
      rcases a with α | β
      · exact hasCovJet_of_contDiffOn_nat (ι := Fin 1) r.isOpen_strip fun _ =>
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) α).comp
            (g.nodeFrame j).toLinearMap.toContinuousLinearMap).contDiff.comp_contDiffOn hfp_cd).of_le
            (WithTop.coe_le_coe.mpr le_top)
      · exact coord_hasCovJet_of_vec r.isOpen_strip (fun w' hw' => hJ_ξ w' (by omega)) β
    have hJz₂_inl : ∀ u : List (Fin 2), u.length = m + 1 → ∀ α,
        InWeightedL2 r g.D.δ (fun y => Jz₂ u y (Sum.inl α)) ∧ weightedL2Sq r g.D.δ (fun y => Jz₂ u y (Sum.inl α)) ≤ S_x :=
      fun u hu α => (hfp_bound u (by omega) (by omega) α).2
    have hJz₂_inr : ∀ u : List (Fin 2), u.length = m + 1 → ∀ β,
        InWeightedL2 r g.D.δ (fun y => Jz₂ u y (Sum.inr β)) ∧ weightedL2Sq r g.D.δ (fun y => Jz₂ u y (Sum.inr β)) ≤ S_v * R_v ^ 2 :=
      fun u hu β => by
        have h1 := hJ_ξ_l2 u (by omega) (by omega) β
        have hle : ‖ξ‖ ^ 2 ≤ S_v * R_v ^ 2 := by
          dsimp only [S_v, R_v]
          have h2 : ‖ξ‖ ≤ 2 * C_n * ‖ξ‖ := by nlinarith [norm_nonneg ξ]
          nlinarith [sq_le_sq' (by linarith [norm_nonneg ξ]) h2]
        exact ⟨h1.1, h1.2.trans hle⟩
    have hJz₂_top : ∀ u : List (Fin 2), u.length = m + 1 → ∀ a : State2Idx I,
        InWeightedL2 r g.D.δ (fun y => Jz₂ u y a) ∧ weightedL2Sq r g.D.δ (fun y => Jz₂ u y a) ≤ S_z := by
      intro u hu a; rcases a with α | β
      · exact ⟨(hJz₂_inl u hu α).1, (hJz₂_inl u hu α).2.trans (le_max_left _ _)⟩
      · have h1 := hJ_ξ_l2 u (by omega) (by omega) β
        exact ⟨h1.1, h1.2.trans ((sq_le_sq' (by linarith [norm_nonneg ξ]) hξ).trans (le_max_right _ _))⟩
    -- Helper for `v_ζ γ` jet bounds
    have hvζ_jet_data : ∀ γ : G.UnitFrame (I := I),
        ContDiffOn ℝ (m : WithTop ℕ∞) (fun y => v_ζ y γ) r.strip ∧
        HasCovJet r.strip 0 (m + 1) (fun y (_ : Fin 1) => v_ζ y γ) (fun u y (_ : Fin 1) => J_ζ u y γ) ∧
        (∀ u : List (Fin 2), u.length ≤ m →
          AEStronglyMeasurable (fun y => J_ζ u y γ) (volume.restrict r.period) ∧
          ∀ᵐ y ∂(volume.restrict r.period), ‖J_ζ u y γ‖ ≤ 2 * C_n * ‖ζ‖) ∧
        (∀ u : List (Fin 2), u.length = m + 1 →
          InWeightedL2 r g.D.δ (fun y => J_ζ u y γ) ∧ weightedL2Sq r g.D.δ (fun y => J_ζ u y γ) ≤ ‖ζ‖ ^ 2) := by
      intro γ
      have hcd : ContDiffOn ℝ (m : WithTop ℕ∞) (fun y => v_ζ y γ) r.strip :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) γ).contDiff.comp_contDiffOn hvζ_cd
      have hJ : HasCovJet r.strip 0 (m + 1) (fun y _ => v_ζ y γ) (fun u y _ => J_ζ u y γ) :=
        coord_hasCovJet_of_vec r.isOpen_strip (fun w' hw' => hJ_ζ w' (by omega)) γ
      refine ⟨hcd, hJ, fun u hu => ?_, fun u hu => hJ_ζ_l2 u (by omega) (by omega) γ⟩
      have hJ_pw := hasCovJet_of_contDiffOn_nat (ι := Fin 1) r.isOpen_strip (m := m) (f := fun y _ => v_ζ y γ) fun _ => hcd
      have hae_s : (fun y => J_ζ u y γ) =ᵐ[volume.restrict r.strip] partialWord u (fun y => v_ζ y γ) := by
        have h1 := chartWeakCovWord_zero_ae_unique r.isOpen_strip u EventuallyEq.rfl (hJ u (by omega)) (hJ_pw u hu)
        filter_upwards [h1] with y hy using congrFun hy 0
      have hae_p : (fun y => J_ζ u y γ) =ᵐ[volume.restrict r.period] partialWord u (fun y => v_ζ y γ) :=
        ae_period_of_ae_strip hae hae_s
      have hmeas_pw := aestronglyMeasurable_of_continuousOn_strip (partialWord_contDiffOn_nat r.isOpen_strip hcd u hu).continuousOn hae
      refine ⟨hmeas_pw.congr hae_p.symm, ?_⟩
      filter_upwards [hae, hae_p] with y hy heq_y
      rw [heq_y]
      cases u with
      | nil => exact (norm_le_pi_norm (v_ζ y) γ).trans (hvζ_pt y hy)
      | cons d u' =>
        have hexp1 : Real.exp (-g.D.δ * r.distance y) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [cylinderRegion_distance_nonneg_of_mem_strip r hy])
        have h1 := hvζ_der (d :: u') (by simp) hu y hy γ
        have h2 : C_n * ‖ζ‖ * Real.exp (-g.D.δ * r.distance y) ≤ C_n * ‖ζ‖ := by
          nlinarith [mul_nonneg hCn_pos.le (norm_nonneg ζ)]
        linarith [mul_nonneg hCn_pos.le (norm_nonneg ζ)]
    -- Helper for shifted `v_u` jet data (`u_x = ξ` or `ζ`)
    have hshift_data : ∀ {u_x : (w.f p).X} {vu : PlaneCoord → I.R} {Ju : List (Fin 2) → PlaneCoord → I.R},
        ContDiffOn ℝ (m : WithTop ℕ∞) vu r.strip →
        HasCovJet r.strip 0 g.D.k vu Ju →
        (∀ u, 1 ≤ u.length → u.length ≤ g.D.k → ∀ β, InWeightedL2 r g.D.δ (fun y => Ju u y β) ∧ weightedL2Sq r g.D.δ (fun y => Ju u y β) ≤ ‖u_x‖ ^ 2) →
        (∀ u, 1 ≤ u.length → u.length ≤ m → ∀ y ∈ r.strip, ∀ β, ‖partialWord u (fun y' => vu y' β) y‖ ≤ C_n * ‖u_x‖ * Real.exp (-g.D.δ * r.distance y)) →
        ∀ (a' : Fin 2) (β : G.UnitFrame (I := I)),
          ContDiffOn ℝ ((m - 1 : ℕ) : WithTop ℕ∞) (fun y => fderiv ℝ vu y (planeDir a') β) r.strip ∧
          HasCovJet r.strip 0 (m + 1) (fun y _ => fderiv ℝ vu y (planeDir a') β) (shiftedJet vu Ju a' β) ∧
          (AEStronglyMeasurable (fun y => shiftedJet vu Ju a' β [] y 0) (volume.restrict r.period) ∧
            ∀ᵐ y ∂(volume.restrict r.period), ‖shiftedJet vu Ju a' β [] y 0‖ ≤ C_n * ‖u_x‖) ∧
          ∀ v : List (Fin 2), v.length ≤ m + 1 →
            InWeightedL2 r g.D.δ (fun y => shiftedJet vu Ju a' β v y 0) ∧
            weightedL2Sq r g.D.δ (fun y => shiftedJet vu Ju a' β v y 0) ≤ ‖u_x‖ ^ 2 := by
      intro u_x vu Ju hvu_cd hJu hJu_l2 hvu_der a' β
      have hg_cd : ContDiffOn ℝ ((m - 1 : ℕ) : WithTop ℕ∞) (fun y => fderiv ℝ vu y (planeDir a') β) r.strip :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) β).contDiff.comp_contDiffOn
          ((hvu_cd.fderiv_of_isOpen r.isOpen_strip (m := ((m - 1 : ℕ) : WithTop ℕ∞))
            (by exact_mod_cast (show (m - 1) + 1 ≤ m by omega))).clm_apply contDiffOn_const)
      have hJg := hasCovJet_shift r.isOpen_strip (hvu_cd.of_le (by exact_mod_cast (show 1 ≤ m by omega)))
        (by rwa [hm_succ2]) a' β
      refine ⟨hg_cd, hJg, ?_, fun v hv => ?_⟩
      · refine ⟨aestronglyMeasurable_of_continuousOn_strip hg_cd.continuousOn hae, ?_⟩
        filter_upwards [hae] with y hy
        have h1 : fderiv ℝ vu y (planeDir a') β = partialWord [a'] (fun y' => vu y' β) y := by
          rw [← partialWord_pi_apply r.isOpen_strip hvu_cd [a'] (by simp; omega) y hy β]; rfl
        change ‖fderiv ℝ vu y (planeDir a') β‖ ≤ C_n * ‖u_x‖
        rw [h1]
        have hexp1 : Real.exp (-g.D.δ * r.distance y) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [cylinderRegion_distance_nonneg_of_mem_strip r hy])
        exact (hvu_der [a'] (by simp) (by simp; omega) y hy β).trans
          (by nlinarith [mul_nonneg hCn_pos.le (norm_nonneg u_x)])
      · cases v with
        | nil =>
          have h0_s := shiftedJet_nil_ae_eq r.isOpen_strip
            (hvu_cd.of_le (by exact_mod_cast (show 1 ≤ m by omega))) (by rwa [hm_succ2]) a' β
          have h0_p : (fun y => shiftedJet vu Ju a' β [] y 0) =ᵐ[volume.restrict r.period] (fun y => Ju [a'] y β) :=
            ae_period_of_ae_strip hae h0_s
          have h1 := hJu_l2 [a'] (by simp) (by simp; omega) β
          refine ⟨inWeightedL2_congr_ae h0_p.symm h1.1, ?_⟩
          rw [weightedL2Sq_congr_ae h0_p]; exact h1.2
        | cons d v' =>
          exact hJu_l2 ((d :: v') ++ [a']) (by simp)
            (by simp only [List.length_cons, List.length_append, List.length_nil] at hv ⊢; omega) β
    -- Helper for `∂_a' fp_α` jet data
    have hfp_shift_data : ∀ (a' : Fin 2) (α : G.UnitFrame (I := I)),
        let g_fac' := partialWord [a'] (fun y => g.nodeFrame j (fp y) α)
        let J_fac := fun v y (_ : Fin 1) => partialWord (v ++ [a']) (fun y' => g.nodeFrame j (fp y') α) y
        ContDiffOn ℝ ((m - 1 : ℕ) : WithTop ℕ∞) g_fac' r.strip ∧
        HasCovJet r.strip 0 (m + 1) (fun y _ => g_fac' y) J_fac ∧
        (AEStronglyMeasurable (fun y => J_fac [] y 0) (volume.restrict r.period) ∧
          ∀ᵐ y ∂(volume.restrict r.period), ‖J_fac [] y 0‖ ≤ M_x) ∧
        ∀ v : List (Fin 2), v.length ≤ m + 1 →
          InWeightedL2 r g.D.δ (fun y => J_fac v y 0) ∧ weightedL2Sq r g.D.δ (fun y => J_fac v y 0) ≤ S_x := by
      intro a' α
      let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) α).comp
        (g.nodeFrame j).toLinearMap.toContinuousLinearMap
      have hg'_inf : ContDiffOn ℝ ∞ (partialWord [a'] (fun y => g.nodeFrame j (fp y) α)) r.strip :=
        ((L.contDiff.comp_contDiffOn hfp_cd).fderiv_of_isOpen r.isOpen_strip (by simp)).clm_apply contDiffOn_const
      refine ⟨hg'_inf.of_le (WithTop.coe_le_coe.mpr le_top), ?_, ?_, fun v hv => ?_⟩
      · have h := hasCovJet_of_contDiffOn_nat (ι := Fin 1) r.isOpen_strip (m := m + 1)
          (f := fun y _ => partialWord [a'] (fun y' => g.nodeFrame j (fp y') α) y)
          fun _ => hg'_inf.of_le (WithTop.coe_le_coe.mpr le_top)
        have hpw_app : ∀ v : List (Fin 2), partialWord v (partialWord [a'] (fun y' => g.nodeFrame j (fp y') α)) =
            partialWord (v ++ [a']) (fun y' => g.nodeFrame j (fp y') α) := by
          intro v; induction v with
          | nil => rfl
          | cons d v ih => funext y; change fderiv ℝ _ y (planeDir d) = _; rw [ih]; rfl
        simpa [hpw_app] using h
      · refine ⟨aestronglyMeasurable_of_continuousOn_strip hg'_inf.continuousOn hae, ?_⟩
        filter_upwards [hae] with y hy
        have hexp1 : Real.exp (-r.distance y) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [cylinderRegion_distance_nonneg_of_mem_strip r hy])
        exact ((hfp_bound [a'] (by simp) (by simp; omega) α).1 y hy).trans (by nlinarith)
      · exact (hfp_bound (v ++ [a']) (by simp) (by simp only [List.length_append, List.length_singleton]; omega) α).2
    -- Combine all 6 terms for each `(a, i)` coordinate
    have hcoord_bd : ∀ l : Fin 2 × G.UnitFrame (I := I),
        ∃ Jl : List (Fin 2) → PlaneCoord → Fin 1 → ℝ,
          HasCovJet r.strip 0 (m + 1)
            (fun y _ => g.neckForm p (fun z v => diffForm w p ξ ζ z v - w.form p ((w.f p).D ζ) z v) j b y l) Jl ∧
          ∀ u : List (Fin 2), u.length ≤ m + 1 →
            InWeightedL2 r g.D.δ (fun y => Jl u y 0) ∧
            weightedL2Sq r g.D.δ (fun y => Jl u y 0) ≤ B_coord l * (‖ξ‖ ^ 2 * ‖ζ‖ ^ 2) := by
      rintro ⟨a, i⟩
      -- Helper to rewrite `g.nodeFrame j (fderiv ℝ fp y (planeDir a')) α` to `partialWord [a'] ...` on `r.strip`
      have hfp_ae_eq : ∀ (a' : Fin 2) (α : G.UnitFrame (I := I)),
          ∀ y ∈ r.strip, partialWord [a'] (fun y' => g.nodeFrame j (fp y') α) y =
            g.nodeFrame j (fderiv ℝ fp y (planeDir a')) α := fun a' α y hy => by
        let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) α).comp
          (g.nodeFrame j).toLinearMap.toContinuousLinearMap
        exact partialWord_clm_comp r.isOpen_strip hfp_cd L [a'] hy
      -- Term 1
      have ht1 := sum_jet_bound fun α => sum_jet_bound fun γ => by
        obtain ⟨hζ_cd, hζ_J, hζ_bdd, hζ_top⟩ := hvζ_jet_data γ
        obtain ⟨hf_cd, hf_J, hf_bdd, hf_l2⟩ := hfp_shift_data a α
        obtain ⟨hp_cd, hp_J, hp_bdd, hp_l2⟩ := unif_prod_factor hm2 (by positivity) (sq_nonneg _) hMx0 hSx0
          hζ_cd hf_cd hζ_J hf_J hζ_bdd hζ_top hf_bdd hf_l2
        obtain ⟨Jt, hJt, hJt_l2⟩ := hC1 (a, i, α, γ) hδ0 hE_int' hE_le' hE0 hSx0 hSv0 hRv0 hξ_rv
          (by positivity) (by positivity) hae hz₂_cd hz₂K hz₂_inr0 hz₂_inl hz₂_inr hJz₂ hJz₂_inl hJz₂_inr
          hp_cd hp_J hp_bdd hp_l2
        refine ⟨Jt, ?_, fun u hu => ⟨(hJt_l2 u hu).1, (hJt_l2 u hu).2.trans (le_of_eq (by dsimp only [R_v, K_fp, P2]))⟩⟩
        have hae_eq : (fun y (_ : Fin 1) => (d2 (coeffU g j i α) (e (z₂ y)) γ -
            d2 (coeffU g j i α) ((e (z₂ y)).1, (0 : I.R)) γ) *
            (v_ζ y γ * partialWord [a] (fun y' => g.nodeFrame j (fp y') α) y)) =ᵐ[volume.restrict r.strip]
            (fun y _ => (d2 (coeffU g j i α) (fp y, v_ξ y) γ - d2 (coeffU g j i α) (fp y, 0) γ) *
              v_ζ y γ * g.nodeFrame j (fderiv ℝ fp y (planeDir a)) α) := by
          filter_upwards [ae_restrict_mem r.isOpen_strip.measurableSet] with y hy
          funext _; simp only [z₂, e.apply_symm_apply, hfp_ae_eq a α y hy, mul_assoc]
        exact fun u hu => chartWeakCovWord_congr_left_ps hae_eq (hJt u hu)
      -- Term 2
      have ht2 := sum_jet_bound fun β => sum_jet_bound fun γ => by
        obtain ⟨hζ_cd, hζ_J, hζ_bdd, hζ_top⟩ := hvζ_jet_data γ
        obtain ⟨hξ_cd, hξ_J, hξ_bdd, hξ_l2⟩ := hshift_data hvξ_cd hJ_ξ hJ_ξ_l2 hvξ_der a β
        obtain ⟨hp_cd, hp_J, hp_bdd, hp_l2⟩ := unif_prod_factor hm2 (by positivity) (sq_nonneg _)
          (by positivity) (sq_nonneg _) hζ_cd hξ_cd hζ_J hξ_J hζ_bdd hζ_top hξ_bdd hξ_l2
        obtain ⟨Jt, hJt, hJt_l2⟩ := hC2 (a, i, β, γ) hδ0 hE_int' hE_le' hE0 hSz0
          (by positivity) (by positivity) hae hz₂_cd hz₂K hz₂_dec hJz₂ hJz₂_top hp_cd hp_J hp_bdd hp_l2
        refine ⟨Jt, ?_, fun u hu => ⟨(hJt_l2 u hu).1, (hJt_l2 u hu).2.trans (le_of_eq (by dsimp only [K_v, P2]))⟩⟩
        have hae_eq : (fun y (_ : Fin 1) => d2 (coeffV g j i β) (e (z₂ y)) γ *
            (v_ζ y γ * fderiv ℝ v_ξ y (planeDir a) β)) =ᵐ[volume.restrict r.strip]
            (fun y _ => d2 (coeffV g j i β) (fp y, v_ξ y) γ * v_ζ y γ * fderiv ℝ v_ξ y (planeDir a) β) :=
          Eventually.of_forall fun y => by funext _; simp only [z₂, e.apply_symm_apply, mul_assoc]
        exact fun u hu => chartWeakCovWord_congr_left_ps hae_eq (hJt u hu)
      -- Term 3
      have ht3 := sum_jet_bound fun α => sum_jet_bound fun γ => by
        obtain ⟨hζ_cd, hζ_J, hζ_bdd, hζ_top⟩ := hvζ_jet_data γ
        obtain ⟨hf_cd, hf_J, hf_bdd, hf_l2⟩ := hfp_shift_data (1 - a) α
        obtain ⟨hp_cd, hp_J, hp_bdd, hp_l2⟩ := unif_prod_factor hm2 (by positivity) (sq_nonneg _) hMx0 hSx0
          hζ_cd hf_cd hζ_J hf_J hζ_bdd hζ_top hf_bdd hf_l2
        obtain ⟨Jt, hJt, hJt_l2⟩ := hC3 (a, i, α, γ) hδ0 hE_int' hE_le' hE0 hSx0 hSv0 hRv0 hξ_rv
          (by positivity) (by positivity) hae hz₂_cd hz₂K hz₂_inr0 hz₂_inl hz₂_inr hJz₂ hJz₂_inl hJz₂_inr
          hp_cd hp_J hp_bdd hp_l2
        refine ⟨Jt, ?_, fun u hu => ⟨(hJt_l2 u hu).1, (hJt_l2 u hu).2.trans (le_of_eq (by dsimp only [R_v, K_fp, P2]))⟩⟩
        have hae_eq : (fun y (_ : Fin 1) => (d2 (coeffU' g j (cst a) i α) (e (z₂ y)) γ -
            d2 (coeffU' g j (cst a) i α) ((e (z₂ y)).1, (0 : I.R)) γ) *
            (v_ζ y γ * partialWord [1 - a] (fun y' => g.nodeFrame j (fp y') α) y)) =ᵐ[volume.restrict r.strip]
            (fun y _ => (d2 (coeffU' g j (cst a) i α) (fp y, v_ξ y) γ - d2 (coeffU' g j (cst a) i α) (fp y, 0) γ) *
              v_ζ y γ * g.nodeFrame j (fderiv ℝ fp y (planeDir (1 - a))) α) := by
          filter_upwards [ae_restrict_mem r.isOpen_strip.measurableSet] with y hy
          funext _; simp only [z₂, e.apply_symm_apply, hfp_ae_eq (1 - a) α y hy, mul_assoc]
        exact fun u hu => chartWeakCovWord_congr_left_ps hae_eq (hJt u hu)
      -- Term 4
      have ht4 := sum_jet_bound fun β => sum_jet_bound fun γ => by
        obtain ⟨hζ_cd, hζ_J, hζ_bdd, hζ_top⟩ := hvζ_jet_data γ
        obtain ⟨hξ_cd, hξ_J, hξ_bdd, hξ_l2⟩ := hshift_data hvξ_cd hJ_ξ hJ_ξ_l2 hvξ_der (1 - a) β
        obtain ⟨hp_cd, hp_J, hp_bdd, hp_l2⟩ := unif_prod_factor hm2 (by positivity) (sq_nonneg _)
          (by positivity) (sq_nonneg _) hζ_cd hξ_cd hζ_J hξ_J hζ_bdd hζ_top hξ_bdd hξ_l2
        obtain ⟨Jt, hJt, hJt_l2⟩ := hC4 (a, i, β, γ) hδ0 hE_int' hE_le' hE0 hSz0
          (by positivity) (by positivity) hae hz₂_cd hz₂K hz₂_dec hJz₂ hJz₂_top hp_cd hp_J hp_bdd hp_l2
        refine ⟨Jt, ?_, fun u hu => ⟨(hJt_l2 u hu).1, (hJt_l2 u hu).2.trans (le_of_eq (by dsimp only [K_v, P2]))⟩⟩
        have hae_eq : (fun y (_ : Fin 1) => d2 (coeffV' g j (cst a) i β) (e (z₂ y)) γ *
            (v_ζ y γ * fderiv ℝ v_ξ y (planeDir (1 - a)) β)) =ᵐ[volume.restrict r.strip]
            (fun y _ => d2 (coeffV' g j (cst a) i β) (fp y, v_ξ y) γ * v_ζ y γ * fderiv ℝ v_ξ y (planeDir (1 - a)) β) :=
          Eventually.of_forall fun y => by funext _; simp only [z₂, e.apply_symm_apply, mul_assoc]
        exact fun u hu => chartWeakCovWord_congr_left_ps hae_eq (hJt u hu)
      -- Term 5
      have ht5 := sum_jet_bound fun β => by
        obtain ⟨hζs_cd, hζs_J, hζs_bdd, hζs_l2⟩ := hshift_data hvζ_cd hJ_ζ hJ_ζ_l2 hvζ_der a β
        obtain ⟨Jt, hJt, hJt_l2⟩ := hC5 (a, i, β) hδ0 hE_int' hE_le' hE0 hSx0 hSv0 hRv0 hξ_rv
          (by positivity) (sq_nonneg _) hae hz₂_cd hz₂K hz₂_inr0 hz₂_inl hz₂_inr hJz₂ hJz₂_inl hJz₂_inr
          hζs_cd hζs_J hζs_bdd hζs_l2
        refine ⟨Jt, ?_, fun u hu => ⟨(hJt_l2 u hu).1, (hJt_l2 u hu).2.trans (le_of_eq (by dsimp only [R_v, K_d]))⟩⟩
        have hae_eq : (fun y (_ : Fin 1) => (coeffV g j i β (e (z₂ y)) - coeffV g j i β ((e (z₂ y)).1, (0 : I.R))) *
            fderiv ℝ v_ζ y (planeDir a) β) =ᵐ[volume.restrict r.strip]
            (fun y _ => (coeffV g j i β (fp y, v_ξ y) - coeffV g j i β (fp y, 0)) * fderiv ℝ v_ζ y (planeDir a) β) :=
          Eventually.of_forall fun y => by funext _; simp only [z₂, e.apply_symm_apply]
        exact fun u hu => chartWeakCovWord_congr_left_ps hae_eq (hJt u hu)
      -- Term 6
      have ht6 := sum_jet_bound fun β => by
        obtain ⟨hζs_cd, hζs_J, hζs_bdd, hζs_l2⟩ := hshift_data hvζ_cd hJ_ζ hJ_ζ_l2 hvζ_der (1 - a) β
        obtain ⟨Jt, hJt, hJt_l2⟩ := hC6 (a, i, β) hδ0 hE_int' hE_le' hE0 hSx0 hSv0 hRv0 hξ_rv
          (by positivity) (sq_nonneg _) hae hz₂_cd hz₂K hz₂_inr0 hz₂_inl hz₂_inr hJz₂ hJz₂_inl hJz₂_inr
          hζs_cd hζs_J hζs_bdd hζs_l2
        refine ⟨Jt, ?_, fun u hu => ⟨(hJt_l2 u hu).1, (hJt_l2 u hu).2.trans (le_of_eq (by dsimp only [R_v, K_d]))⟩⟩
        have hae_eq : (fun y (_ : Fin 1) => (coeffV' g j (cst a) i β (e (z₂ y)) - coeffV' g j (cst a) i β ((e (z₂ y)).1, (0 : I.R))) *
            fderiv ℝ v_ζ y (planeDir (1 - a)) β) =ᵐ[volume.restrict r.strip]
            (fun y _ => (coeffV' g j (cst a) i β (fp y, v_ξ y) - coeffV' g j (cst a) i β (fp y, 0)) * fderiv ℝ v_ζ y (planeDir (1 - a)) β) :=
          Eventually.of_forall fun y => by funext _; simp only [z₂, e.apply_symm_apply]
        exact fun u hu => chartWeakCovWord_congr_left_ps hae_eq (hJt u hu)
      obtain ⟨Jl, hJl, hJl_l2⟩ := add_jet_bound (add_jet_bound (add_jet_bound (add_jet_bound (add_jet_bound ht1 ht2) ht3) ht4) ht5) ht6
      refine ⟨Jl, ?_, fun u hu => ⟨(hJl_l2 u hu).1, (hJl_l2 u hu).2.trans (le_of_eq ?_)⟩⟩
      · have hae_nf : (fun y (_ : Fin 1) => dnform2SubZero g j (cst a) i (fp y) (v_ξ y) (v_ζ y)
            (fderiv ℝ fp y (planeDir a)) (fderiv ℝ fp y (planeDir (1 - a)))
            (fderiv ℝ v_ξ y (planeDir a)) (fderiv ℝ v_ξ y (planeDir (1 - a)))
            (fderiv ℝ v_ζ y (planeDir a)) (fderiv ℝ v_ζ y (planeDir (1 - a)))) =ᵐ[volume.restrict r.strip]
            (fun y _ => g.neckForm p (fun z v => diffForm w p ξ ζ z v - w.form p ((w.f p).D ζ) z v) j b y (a, i)) := by
          filter_upwards [ae_restrict_mem r.isOpen_strip.measurableSet] with y hy
          funext _
          exact (neckForm_diff_sub_D_eq hg hp hgood_p.1 hgood_p.2.1 hdom_ξ hdom_0 j b hb (strip_val_neckKind hy) a i).symm
        exact fun u hu => chartWeakCovWord_congr_left_ps hae_nf (hJl u hu)
      · dsimp only [B_coord, N_f]
        simp only [← Finset.sum_mul, ← mul_assoc]
        ring
    choose Jc hJc hJc_bd using hcoord_bd
    have hJ_all : HasCovJet r.strip 0 (g.D.k - 1)
        (g.neckForm p (fun z v => diffForm w p ξ ζ z v - w.form p ((w.f p).D ζ) z v) j b)
        (fun u y l => Jc l u y 0) := by
      rw [← hm_succ]
      exact hasCovJet_pi_of_coord r.isOpen_strip Jc hJc
    have hB_le : ∀ (u : List (Fin 2)), u.length ≤ g.D.k - 1 → ∀ l,
        InWeightedL2 r g.D.δ (fun y => Jc l u y 0) ∧
        weightedL2Sq r g.D.δ (fun y => Jc l u y 0) ≤ B_all * (‖ξ‖ ^ 2 * ‖ζ‖ ^ 2) := fun u hu l => by
      have h1 := hJc_bd l u (by omega)
      have hle : B_coord l ≤ B_all := Finset.single_le_sum (fun l' _ => hB_coord0 l') (Finset.mem_univ l)
      exact ⟨h1.1, h1.2.trans (mul_le_mul_of_nonneg_right hle (by positivity))⟩
    obtain ⟨s, hs, hs_le⟩ := hasPieceNormSq_bound_of_inWeightedL2 (by positivity) hJ_all hae hB_le
    exact ⟨s, hs, by simpa [C_piece, mul_assoc] using hs_le⟩
  -- Assemble `CylSq` for node `j`
  by_cases ha : p.1 j = 0
  · obtain ⟨hct, hpt, s₁, hs₁, hs₁_le⟩ := hpiece true (Or.inl ha)
    obtain ⟨hcf, hpf, s₂, hs₂, hs₂_le⟩ := hpiece false (Or.inl ha)
    refine ⟨s₁ + s₂, ?_, ?_⟩
    · simp only [CylSq, ha, ↓reduceIte]
      exact ⟨s₁, s₂, ⟨ha ▸ hct, by simpa [neckKind, ha] using hpt, by simp, by simpa [neckKind, ha] using hs₁⟩,
        ⟨ha ▸ hcf, by simpa [neckKind, ha] using hpf, by simp, by simpa [neckKind, ha] using hs₂⟩, rfl⟩
    · dsimp only [C_j]
      nlinarith [mul_nonneg (sq_nonneg ‖ξ‖) (sq_nonneg ‖ζ‖)]
  · obtain ⟨hct, hpt, s₁, hs₁, hs₁_le⟩ := hpiece true (Or.inr rfl)
    refine ⟨s₁, ?_, ?_⟩
    · simp only [CylSq, ha, ↓reduceIte]
      exact ⟨0, hct, by simpa [neckKind, ha] using hpt, by simp, by simpa [neckKind, ha] using hs₁⟩
    · dsimp only [C_j]
      nlinarith [mul_nonneg (sq_nonneg ‖ξ‖) (sq_nonneg ‖ζ‖), mul_nonneg hCpiece0 (mul_nonneg (sq_nonneg ‖ξ‖) (sq_nonneg ‖ζ‖))]

/-- Main theorem for `XT3_GW_REG_FAMILY_RESIDUAL_DIFF_NECK_LIP`:
uniform Lipschitz weighted Sobolev estimate on the neck/end difference
`diffForm w p ξ ζ - w.form p ((w.f p).D ζ)`. -/
theorem proved : UniformNeckDiffLip := by
  intro I g w hg hw
  choose R_node C_node hR_pos hC_pos hnode using fun j : Fin g.D.N => neckDiffLip_node hg hw j
  let R : ℝ := if h : (Finset.univ : Finset (Fin g.D.N)).Nonempty
    then Finset.univ.inf' h R_node else 1
  have hR_pos_all : 0 < R := by
    dsimp only [R]; split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr fun j _ => hR_pos j
    · exact zero_lt_one
  have hR_le : ∀ j : Fin g.D.N, R ≤ R_node j := fun j => by
    have hne : (Finset.univ : Finset (Fin g.D.N)).Nonempty := ⟨j, Finset.mem_univ j⟩
    dsimp only [R]; rw [dif_pos hne]; exact Finset.inf'_le R_node (Finset.mem_univ j)
  let C : ℝ := (∑ j : Fin g.D.N, C_node j) + 1
  have hC_pos_all : 0 < C := by
    have : 0 ≤ ∑ j : Fin g.D.N, C_node j := Finset.sum_nonneg fun j _ => (hC_pos j).le
    dsimp only [C]; linarith
  refine ⟨R, C, hR_pos_all, hC_pos_all, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hnode] with p hp_all
  intro ξ hξ ζ
  choose b hb_cyl hb_le using fun j : Fin g.D.N => hp_all j ξ (hξ.trans (hR_le j)) ζ
  refine ⟨b, hb_cyl, ?_⟩
  calc ∑ j : Fin g.D.N, b j
      ≤ ∑ j : Fin g.D.N, C_node j * ‖ξ‖ ^ 2 * ‖ζ‖ ^ 2 := Finset.sum_le_sum fun j _ => hb_le j
    _ = (∑ j : Fin g.D.N, C_node j) * ‖ξ‖ ^ 2 * ‖ζ‖ ^ 2 := by
        simp only [Finset.sum_mul]
    _ ≤ C * ‖ξ‖ ^ 2 * ‖ζ‖ ^ 2 := by
        dsimp only [C]; nlinarith [mul_nonneg (sq_nonneg ‖ξ‖) (sq_nonneg ‖ζ‖)]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Lip.Basic
