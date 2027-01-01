import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.Iso
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.CylInterior
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover.Covers

/-!
# Continuous Pointwise Form Evaluation and Ray Derivative of `(w.f p).F`

Proves `exists_form_eval_clm`: for any point `z : g.D.Riem p` and tangent vector `v : ℂ`,
evaluation `η ↦ w.form p η z v` is a continuous linear map `(w.f p).H →L[ℝ] I.V`, using
`local_sobolev_vec_bound` on core disks and `cyl_interior_sobolev_bound` on necks/ends.
Consequently, whenever `(w.f p).F` is Fréchet differentiable at `ξ`, the ray derivative
`t ↦ w.form p ((w.f p).F (ξ + t • ξ')) z v` at `t = 0` equals
`w.form p (fderiv ℝ (w.f p).F ξ ξ') z v`.
-/

noncomputable section

set_option maxHeartbeats 1500000

open scoped Manifold ContDiff Topology BigOperators
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover
open MeasureTheory Set Filter Topology Metric

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization

section FormEval

set_option synthInstance.maxHeartbeats 80000

private def t2Real : T2Space ℝ :=
  ⟨fun x y hxy => by
    refine ⟨Metric.ball x (|x - y| / 2), Metric.ball y (|x - y| / 2),
      Metric.isOpen_ball, Metric.isOpen_ball, ?_, ?_, ?_⟩
    · simp [Metric.mem_ball, abs_pos.mpr (sub_ne_zero.mpr hxy)]
    · simp [Metric.mem_ball, abs_pos.mpr (sub_ne_zero.mpr hxy)]
    · rw [Set.disjoint_left]
      intro z hzx hzy
      rw [Metric.mem_ball, Real.dist_eq] at hzx hzy
      have h1 : |x - y| ≤ |z - x| + |z - y| := by
        calc |x - y| = |(z - y) - (z - x)| := by ring_nf
          _ ≤ |z - y| + |z - x| := abs_sub _ _
          _ = |z - x| + |z - y| := add_comm _ _
      linarith⟩

variable {I : Context} {g : G I} {w : W g} {p : g.D.P}

private lemma compactSq_nonneg {ι : Type} [Fintype ι] {k : ℕ} {f : PlaneCoord → ι → ℝ} {r : ℝ}
    (h : CompactSq k f r) : 0 ≤ r := by
  obtain ⟨_, J, _, _, hr⟩ := h
  rw [hr]
  exact add_nonneg le_rfl (integral_nonneg fun z =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le)

private lemma hasPieceNormSq_nonneg {ι : Type} [Fintype ι] {reg : CylinderRegion} {k : ℕ}
    {δ : ℝ} {c : ι → ℝ} {f : PlaneCoord → ι → ℝ} {s : ℝ}
    (h : HasPieceNormSq reg 0 k δ c f s) : 0 ≤ s := by
  obtain ⟨G, _, _, hs⟩ := h
  rw [hs]
  exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (integral_nonneg fun z =>
      mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le)

private lemma cylSq_nonneg {ι : Type} [Fintype ι] {src : Bool} {k : ℕ} {δ : ℝ} {a : ℂ}
    {f : Bool → PlaneCoord → ι → ℝ} {v : ι → ℝ} {r : ℝ}
    (h : CylSq src k δ a f v r) : 0 ≤ r := by
  by_cases ha : a = 0
  · simp only [CylSq, if_pos ha] at h
    obtain ⟨x, y, hx, hy, rfl⟩ := h
    exact add_nonneg (hasPieceNormSq_nonneg hx.2.2.2) (hasPieceNormSq_nonneg hy.2.2.2)
  · simp only [CylSq, if_neg ha] at h
    obtain ⟨c, hc⟩ := h
    exact hasPieceNormSq_nonneg hc.2.2.2

private lemma abs_apply_le_norm (v : PlaneCoord) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  have h := norm_inner_le_norm (𝕜 := ℝ) (EuclideanSpace.basisFun (Fin 2) ℝ i) v
  rw [← OrthonormalBasis.repr_apply_apply, EuclideanSpace.basisFun_repr,
    (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 i, one_mul, Real.norm_eq_abs] at h
  exact h

private lemma planeCoord_basis_expand {d : PlaneCoord →L[ℝ] ℂ} (hbij : Function.Bijective d)
    (v : ℂ) : ∃ c : Fin 2 → ℝ, v = c 0 • d (planeDir 0) + c 1 • d (planeDir 1) := by
  obtain ⟨u, hu⟩ := hbij.2 v
  refine ⟨fun k => u k, ?_⟩
  have hu_exp : u = u 0 • planeDir 0 + u 1 • planeDir 1 := by
    ext k; fin_cases k <;> simp [planeDir]
  conv_lhs => rw [← hu, hu_exp, map_add, _root_.map_smul, _root_.map_smul]

private lemma form_eval_bound_of_frame {L_inv : I.R →L[ℝ] I.V} {d : PlaneCoord →L[ℝ] ℂ}
    (hbij : Function.Bijective d) (v : ℂ) {C_f : ℝ} (_hC_f : 0 ≤ C_f)
    (f : (w.f p).H → Fin 2 × G.UnitFrame (I := I) → ℝ)
    (hlin : ∀ η : (w.f p).H, ∃ l : ℂ →ₗ[ℝ] I.V, w.form p η z = ⇑l)
    (hrec : ∀ η : (w.f p).H, ∀ k : Fin 2,
      w.form p η z (d (planeDir k)) = L_inv (fun r => f η (k, r)))
    (hbd : ∀ η : (w.f p).H, ‖f η‖ ≤ C_f * ‖η‖) :
    ∃ C : ℝ, ∀ η : (w.f p).H, ‖w.form p η z v‖ ≤ C * ‖η‖ := by
  obtain ⟨c, hv⟩ := planeCoord_basis_expand hbij v
  refine ⟨(|c 0| + |c 1|) * ‖L_inv‖ * C_f, fun η => ?_⟩
  obtain ⟨l, hl⟩ := hlin η
  have hval : w.form p η z v =
      c 0 • L_inv (fun r => f η (0, r)) + c 1 • L_inv (fun r => f η (1, r)) := by
    rw [hv, hl, l.map_add, l.map_smul, l.map_smul, ← hl, hrec η 0, hrec η 1]
  have hslice : ∀ k : Fin 2, ‖(fun r : G.UnitFrame (I := I) => f η (k, r))‖ ≤ ‖f η‖ := by
    intro k
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro r
    exact norm_le_pi_norm (f η) (k, r)
  rw [hval]
  calc ‖c 0 • L_inv (fun r => f η (0, r)) + c 1 • L_inv (fun r => f η (1, r))‖
      ≤ ‖c 0 • L_inv (fun r => f η (0, r))‖ + ‖c 1 • L_inv (fun r => f η (1, r))‖ :=
        norm_add_le _ _
    _ = |c 0| * ‖L_inv (fun r => f η (0, r))‖ + |c 1| * ‖L_inv (fun r => f η (1, r))‖ := by
        simp [norm_smul, Real.norm_eq_abs]
    _ ≤ |c 0| * (‖L_inv‖ * ‖f η‖) + |c 1| * (‖L_inv‖ * ‖f η‖) := by
        gcongr
        · exact (L_inv.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hslice 0) (norm_nonneg _))
        · exact (L_inv.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hslice 1) (norm_nonneg _))
    _ = (|c 0| + |c 1|) * ‖L_inv‖ * ‖f η‖ := by ring
    _ ≤ (|c 0| + |c 1|) * ‖L_inv‖ * (C_f * ‖η‖) := by
        gcongr; exact hbd η
    _ = ((|c 0| + |c 1|) * ‖L_inv‖ * C_f) * ‖η‖ := by ring

/-- Pointwise evaluation `η ↦ w.form p η z v` is a continuous linear map `(w.f p).H →L[ℝ] I.V`. -/
theorem exists_form_eval_clm (hg : g.Good) (hp : p ∈ g.D.Ω) (hw_sp : w.SpacesAt p)
    (z : g.D.Riem p) (v : ℂ) :
    ∃ L : (w.f p).H →L[ℝ] I.V, ∀ η : (w.f p).H, L η = w.form p η z v := by
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  let L₀ : (w.f p).H →ₗ[ℝ] I.V :=
    { toFun := fun η => w.form p η z v
      map_add' := fun η₁ η₂ => by simp
      map_smul' := fun r η => by simp }
  suffices hbd : ∃ C : ℝ, ∀ η : (w.f p).H, ‖w.form p η z v‖ ≤ C * ‖η‖ by
    obtain ⟨C, hC⟩ := hbd
    exact ⟨L₀.mkContinuous C hC, fun η => rfl⟩
  set q : g.D.C p := (g.D.norm p).ν z
  by_cases hreg : q.val ∈ g.D.reg
  · have hk3 : 3 ≤ g.D.k - 1 := by have := hg.1.2.2.2.2.2.2.2.2.1; omega
    have hδ0 : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
    by_cases hmid : q ∈ g.c.middle p (Real.exp (-1 / 4))
    · rcases hmid with ⟨j, w_c, ⟨hwmul, hw1, hw2⟩, hwq⟩
      have hlt1 : Real.exp (-1 / 4 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have hne : w_c.1 ≠ 0 ∨ w_c.2 ≠ 0 := by
        by_contra hall; push_neg at hall
        have ha0 : p.1 j = 0 := by rw [← hwmul, hall.1, zero_mul]
        exact ((hg.2.2.1.2 p hp).1 q).mpr ⟨j, ha0, by rw [← hwq]; exact congrArg (g.c.pair p j) (Prod.ext hall.1 hall.2)⟩ hreg
      have hex_cyl : ∃ (b : Bool) (y : PlaneCoord),
          (p.1 j = 0 ∨ b = true) ∧
          y ∈ wide (p.1 j) ∧ valid (p.1 j) (y 1) ∧ g.c.cyl p j b y = z ∧
          Metric.ball y (1 / 16 : ℝ) ⊆
            (if p.1 j = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length (p.1 j))).region.strip := by
        by_cases ha : p.1 j = 0
        · rcases hne with h1 | h2
          · refine ⟨true, invDisc w_c.1, Or.inl ha, ?_, ?_, ?_, ?_⟩
            · have hy1 : (1 / 4 : ℝ) < (invDisc w_c.1) 1 := by
                rw [invDisc_one]
                have := Real.log_lt_log (norm_pos_iff.mpr h1) hw1
                rw [Real.log_exp] at this; linarith
              exact ⟨by linarith, Or.inl ha⟩
            · have hy1 : (1 / 4 : ℝ) < (invDisc w_c.1) 1 := by
                rw [invDisc_one]
                have := Real.log_lt_log (norm_pos_iff.mpr h1) hw1
                rw [Real.log_exp] at this; linarith
              exact ⟨by linarith, Or.inl ha⟩
            · have hw20 : w_c.2 = 0 := (mul_eq_zero.mp (by rwa [ha] at hwmul)).resolve_left h1
              have hbox : box (p.1 j) true (invDisc w_c.1) = w_c := Prod.ext
                (by simp [box, disc_invDisc h1]) (by simp [box, ha, hw20])
              have hy_wide : invDisc w_c.1 ∈ wide (p.1 j) := by
                have := Real.log_lt_log (norm_pos_iff.mpr h1) hw1
                rw [Real.log_exp] at this; exact ⟨by rw [invDisc_one]; linarith, Or.inl ha⟩
              have hend : g.c.endPt p j true (invDisc w_c.1) = q := by
                rw [((((hg.2.2.1.2 p hp).2.2 j).2.2.2 true).2 _ hy_wide).1, hbox, hwq]
              exact (g.D.norm p).unique_lift _ _ (by change (g.c.endPt p j true _).val ∈ g.D.reg; rw [hend]; exact hreg) hend
            · intro u hu
              simp only [if_pos ha, PieceKind.region, CylinderRegion.strip, mem_setOf_eq]
              have hy1 : (1 / 4 : ℝ) < (invDisc w_c.1) 1 := by
                rw [invDisc_one]
                have := Real.log_lt_log (norm_pos_iff.mpr h1) hw1
                rw [Real.log_exp] at this; linarith
              have hdist : |u 1 - (invDisc w_c.1) 1| < 1 / 16 := by
                have h1' : |u 1 - (invDisc w_c.1) 1| ≤ ‖u - invDisc w_c.1‖ := by
                  exact abs_apply_le_norm (u - invDisc w_c.1) (1 : Fin 2)
                exact h1'.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hu)
              linarith [(abs_lt.mp hdist).1]
          · refine ⟨false, invDisc w_c.2, Or.inl ha, ?_, ?_, ?_, ?_⟩
            · have hy1 : (1 / 4 : ℝ) < (invDisc w_c.2) 1 := by
                rw [invDisc_one]
                have := Real.log_lt_log (norm_pos_iff.mpr h2) hw2
                rw [Real.log_exp] at this; linarith
              exact ⟨by linarith, Or.inl ha⟩
            · have hy1 : (1 / 4 : ℝ) < (invDisc w_c.2) 1 := by
                rw [invDisc_one]
                have := Real.log_lt_log (norm_pos_iff.mpr h2) hw2
                rw [Real.log_exp] at this; linarith
              exact ⟨by linarith, Or.inl ha⟩
            · have hw10 : w_c.1 = 0 := (mul_eq_zero.mp (by rwa [ha] at hwmul)).resolve_right h2
              have hbox : box (p.1 j) false (invDisc w_c.2) = w_c := Prod.ext
                (by simp [box, ha, hw10]) (by simp [box, disc_invDisc h2])
              have hy_wide : invDisc w_c.2 ∈ wide (p.1 j) := by
                have := Real.log_lt_log (norm_pos_iff.mpr h2) hw2
                rw [Real.log_exp] at this; exact ⟨by rw [invDisc_one]; linarith, Or.inl ha⟩
              have hend : g.c.endPt p j false (invDisc w_c.2) = q := by
                rw [((((hg.2.2.1.2 p hp).2.2 j).2.2.2 false).2 _ hy_wide).1, hbox, hwq]
              exact (g.D.norm p).unique_lift _ _ (by change (g.c.endPt p j false _).val ∈ g.D.reg; rw [hend]; exact hreg) hend
            · intro u hu
              simp only [if_pos ha, PieceKind.region, CylinderRegion.strip, mem_setOf_eq]
              have hy1 : (1 / 4 : ℝ) < (invDisc w_c.2) 1 := by
                rw [invDisc_one]
                have := Real.log_lt_log (norm_pos_iff.mpr h2) hw2
                rw [Real.log_exp] at this; linarith
              have hdist : |u 1 - (invDisc w_c.2) 1| < 1 / 16 := by
                have h1' : |u 1 - (invDisc w_c.2) 1| ≤ ‖u - invDisc w_c.2‖ := by
                  exact abs_apply_le_norm (u - invDisc w_c.2) (1 : Fin 2)
                exact h1'.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hu)
              linarith [(abs_lt.mp hdist).1]
        · have h1 : w_c.1 ≠ 0 := fun h => ha (by rw [← hwmul, h, zero_mul])
          have h2 : w_c.2 ≠ 0 := fun h => ha (by rw [← hwmul, h, mul_zero])
          have hlog1 : Real.log ‖w_c.1‖ < -1 / 4 := by
            have := Real.log_lt_log (norm_pos_iff.mpr h1) hw1; rwa [Real.log_exp] at this
          have hlog2 : Real.log ‖w_c.2‖ < -1 / 4 := by
            have := Real.log_lt_log (norm_pos_iff.mpr h2) hw2; rwa [Real.log_exp] at this
          have hloga : Real.log ‖p.1 j‖ = Real.log ‖w_c.1‖ + Real.log ‖w_c.2‖ := by
            rw [← hwmul, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr h1) (norm_ne_zero_iff.mpr h2)]
          have hy_lo : (1 / 4 : ℝ) < (invDisc w_c.1) 1 := by rw [invDisc_one]; linarith
          have hy_hi : (invDisc w_c.1) 1 < 6 * length (p.1 j) - 1 / 4 := by
            rw [invDisc_one, length]; linarith
          refine ⟨true, invDisc w_c.1, Or.inr rfl, ⟨by linarith, Or.inr (by linarith)⟩,
            ⟨by linarith, Or.inr (by linarith)⟩, ?_, ?_⟩
          · have hbox : box (p.1 j) true (invDisc w_c.1) = w_c := Prod.ext
              (by simp [box, disc_invDisc h1])
              (by simp [box, disc_invDisc h1, ← hwmul, mul_div_cancel_left₀ _ h1])
            have hend : g.c.endPt p j true (invDisc w_c.1) = q := by
              rw [((((hg.2.2.1.2 p hp).2.2 j).2.2.2 true).2 _ ⟨by linarith, Or.inr (by linarith)⟩).1,
                hbox, hwq]
            exact (g.D.norm p).unique_lift _ _ (by change (g.c.endPt p j true _).val ∈ g.D.reg; rw [hend]; exact hreg) hend
          · intro u hu
            simp only [if_neg ha, PieceKind.region, CylinderRegion.strip, mem_setOf_eq]
            have hdist : |u 1 - (invDisc w_c.1) 1| < 1 / 16 := by
              have h1' : |u 1 - (invDisc w_c.1) 1| ≤ ‖u - invDisc w_c.1‖ := by
                exact abs_apply_le_norm (u - invDisc w_c.1) (1 : Fin 2)
              exact h1'.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hu)
            exact ⟨by linarith [(abs_lt.mp hdist).1], by linarith [(abs_lt.mp hdist).2]⟩
      obtain ⟨b, y, hb_cond, hy_wide, hy_val, hcyl_z, hball_sub⟩ := hex_cyl
      set reg := (if p.1 j = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length (p.1 j))).region
      obtain ⟨C₀, hC₀, hcyl_bd⟩ := cyl_interior_sobolev_bound
        (ι := Fin 2 × G.UnitFrame (I := I)) (g.D.k - 1) hk3 g.D.δ hδ0
      have hPreg_p := hg.2.2.2.2.1.2.2 p hp
      have hpt_node_tgt : (g.node j, g.u p (g.c.endPt p j b y)) ∈ g.tube.target := by
        have hpr := (hPreg_p.2.2.2 j).2 b y hy_val
        have ht := hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, g.flat p j b (y 1, y 0)⟩ hpr.2.1
        simpa [← hpr.1] using ht.1
      have hpt_cancel : ∀ u : I.V,
          g.tube.pt (g.node j) (g.u p (g.c.endPt p j b y))
            ((g.nodeFrame j).symm (g.anchored p j b y u)) = u := fun u => by
        simp only [G.anchored, LinearEquiv.symm_apply_apply]
        have htgt := (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ hpt_node_tgt).1
        exact ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt).2.2.2 u).1
      letI : T2Space I.R := @Pi.t2Space _ (fun _ => ℝ) _ (fun _ => t2Real)
      let L_inv : I.R →L[ℝ] I.V :=
        ((g.tube.pt (g.node j) (g.u p (g.c.endPt p j b y))).toLinearMap.comp
          (g.nodeFrame j).symm.toLinearMap).toContinuousLinearMap
      have hbij : Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) y) :=
        ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 y hy_wide).2.2.1
      refine form_eval_bound_of_frame (L_inv := L_inv) (d := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) y)
        hbij v (mul_nonneg hC₀.le (Real.exp_pos (-g.D.δ * reg.distance y)).le)
        (fun η => g.neckForm p (w.form p η) j b y)
        (fun η => ((hw_sp.2.2.2.1 η).1 z).1)
        (fun η k => by
          dsimp only [L_inv, G.neckForm]
          simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearEquiv.coe_coe, hcyl_z]
          exact (hpt_cancel _).symm)
        (fun η => ?_)
      obtain ⟨_, a_c, b_c, ha_sq, hb_sq, hr_eq⟩ := hw_sp.2.2.2.1 η
      have hbj_le : b_c j ≤ ‖η‖ ^ 2 := by
        have ha_nn : 0 ≤ ∑ i, a_c i := Finset.sum_nonneg fun i _ => compactSq_nonneg (ha_sq i)
        have hb_le : b_c j ≤ ∑ j', b_c j' :=
          Finset.single_le_sum (fun j' _ => cylSq_nonneg (hb_sq j')) (Finset.mem_univ j)
        linarith
      have hpiece : ∃ s : ℝ, s ≤ b_c j ∧
          ContinuousOn (g.neckForm p (w.form p η) j b) reg.strip ∧
          IsPeriodicIn reg (g.neckForm p (w.form p η) j b) ∧
          HasPieceNormSq reg 0 (g.D.k - 1) g.D.δ 0 (g.neckForm p (w.form p η) j b) s := by
        have hbj := hb_sq j
        by_cases ha : p.1 j = 0
        · simp only [CylSq, if_pos ha, Bool.false_eq_true, ↓reduceIte] at hbj
          obtain ⟨x, y_s, hT, hF, hxy⟩ := hbj
          have hsub : reg.strip ⊆ {u : PlaneCoord | valid (p.1 j) (u 1)} := fun u hu => by
            simp only [reg, if_pos ha, PieceKind.region, CylinderRegion.strip, mem_setOf_eq] at hu
            exact ⟨hu.le, Or.inl ha⟩
          cases b
          · refine ⟨y_s, by linarith [hasPieceNormSq_nonneg hT.2.2.2, hxy], hF.1.mono hsub, ?_, ?_⟩
            · simpa [reg, ha] using hF.2.1
            · simpa [reg, ha] using hF.2.2.2
          · refine ⟨x, by linarith [hasPieceNormSq_nonneg hF.2.2.2, hxy], hT.1.mono hsub, ?_, ?_⟩
            · simpa [reg, ha] using hT.2.1
            · simpa [reg, ha] using hT.2.2.2
        · have hb_true : b = true := hb_cond.resolve_left ha
          subst hb_true
          simp only [CylSq, if_neg ha, Bool.false_eq_true, ↓reduceIte] at hbj
          obtain ⟨c, hc⟩ := hbj
          have hsub : reg.strip ⊆ {u : PlaneCoord | valid (p.1 j) (u 1)} := fun u hu => by
            simp only [reg, if_neg ha, PieceKind.region, CylinderRegion.strip, mem_setOf_eq] at hu
            exact ⟨hu.1.le, Or.inr hu.2.le⟩
          refine ⟨b_c j, le_rfl, hc.1.mono hsub, ?_, ?_⟩
          · simpa [reg, ha] using hc.2.1
          · rw [hc.2.2.1] at hc; simpa [reg, ha] using hc.2.2.2
      obtain ⟨s, hs_le, hcont_s, hper_s, hnorm_s⟩ := hpiece
      have h0 := (hcyl_bd reg (g.neckForm p (w.form p η) j b) 0 s hcont_s hper_s hnorm_s y hball_sub).2 0 (by omega)
      simp only [sub_zero, norm_iteratedFDeriv_zero] at h0
      calc ‖g.neckForm p (w.form p η) j b y‖
          ≤ C₀ * Real.exp (-g.D.δ * reg.distance y) * Real.sqrt s := h0
        _ ≤ C₀ * Real.exp (-g.D.δ * reg.distance y) * Real.sqrt (‖η‖ ^ 2) := by
            gcongr; exact hs_le.trans hbj_le
        _ = C₀ * Real.exp (-g.D.δ * reg.distance y) * ‖η‖ := by
            rw [Real.sqrt_sq (norm_nonneg _)]
    · have hdisk : q ∈ g.c.disks p 1 := (hg.2.1.2 p hp).2.1 hmid
      rcases hdisk with ⟨i, y, hy_d1, hzq⟩
      have hpatch_z : g.c.patch p i y = z :=
        (g.D.norm p).unique_lift _ _ (by change (g.c.pos p i y).val ∈ g.D.reg; rw [hzq]; exact hreg) hzq
      have hy_lt : ‖y‖ < 1 := by simpa [disk, Metric.mem_ball, dist_zero_right] using hy_d1
      let r : ℝ := (1 - ‖y‖) / 4
      have hr_pos : 0 < r := by dsimp only [r]; linarith
      have hrel : IsChartRelCompact (Metric.ball y r) (disk 1) := by
        refine ⟨(isCompact_closedBall y r).of_isClosed_subset isClosed_closure
          Metric.closure_ball_subset_closedBall, ?_⟩
        intro u hu
        have hdu : ‖u - y‖ ≤ r := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using Metric.closure_ball_subset_closedBall hu
        have hnu : ‖u‖ ≤ ‖u - y‖ + ‖y‖ := by simpa using norm_add_le (u - y) y
        change u ∈ Metric.ball (0 : PlaneCoord) 1
        rw [Metric.mem_ball, dist_zero_right]
        dsimp only [r] at hdu; linarith
      obtain ⟨C₀, hC₀, hloc⟩ := local_sobolev_vec_bound
        (ι := Fin 2 × G.UnitFrame (I := I)) (disk 1) (Metric.ball y r)
        Metric.isOpen_ball Metric.isOpen_ball hrel (g.D.k - 1) hk3
      have hy_d2 : y ∈ disk 2 := Metric.ball_subset_ball (by norm_num) hy_d1
      have hbij : Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p i) y) :=
        (((hg.2.1.2 p hp).2.2.2.1 i).2 y hy_d2).2
      letI : T2Space I.R := @Pi.t2Space _ (fun _ => ℝ) _ (fun _ => t2Real)
      let L_inv : I.R →L[ℝ] I.V := (g.frame i y).symm.toLinearMap.toContinuousLinearMap
      refine form_eval_bound_of_frame (L_inv := L_inv) (d := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p i) y)
        hbij v hC₀.le
        (fun η => g.coreForm p (w.form p η) i y)
        (fun η => ((hw_sp.2.2.2.1 η).1 z).1)
        (fun η k => by
          dsimp only [L_inv, G.coreForm]
          simp only [LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe, hpatch_z]
          exact ((g.frame i y).symm_apply_apply _).symm)
        (fun η => ?_)
      obtain ⟨_, a_c, b_c, ha_sq, hb_sq, hr_eq⟩ := hw_sp.2.2.2.1 η
      have hai_le : a_c i ≤ ‖η‖ ^ 2 := by
        have hb_nn : 0 ≤ ∑ j, b_c j := Finset.sum_nonneg fun j _ => cylSq_nonneg (hb_sq j)
        have ha_le : a_c i ≤ ∑ i', a_c i' :=
          Finset.single_le_sum (fun i' _ => compactSq_nonneg (ha_sq i')) (Finset.mem_univ i)
        linarith
      obtain ⟨hcont_d2, J, hJ_d2, hwf, hai_eq⟩ := ha_sq i
      have hJ_d1 : HasCovJet (disk 1) 0 (g.D.k - 1) (g.coreForm p (w.form p η) i) J := by
        simpa [zero_add] using hasCovJet_comp_add_left Metric.isOpen_ball Metric.isOpen_ball
          (0 : PlaneCoord) (fun u hu => by simpa using Metric.ball_subset_ball (by norm_num) hu) hJ_d2
      have hint_d1 : IntegrableOn (fun x => ∑ j ∈ Finset.range (g.D.k - 1 + 1),
          (pieceJets 0 (g.coreForm p (w.form p η) i) J x j) ^ 2) (disk 1) volume := by
        dsimp only [weightedFinite] at hwf
        simpa only [mul_zero, zero_mul, Real.exp_zero, mul_one] using hwf
      have h0 := (hloc (g.coreForm p (w.form p η) i) J
        (hcont_d2.mono (Metric.ball_subset_ball (by norm_num))) hJ_d1 hint_d1).2
        y (subset_closure (Metric.mem_ball_self hr_pos)) 0 (by omega)
      rw [norm_iteratedFDeriv_zero] at h0
      have hint_eq : (∫ x in disk 1, ∑ j ∈ Finset.range (g.D.k - 1 + 1),
          (pieceJets 0 (g.coreForm p (w.form p η) i) J x j) ^ 2) = a_c i := by
        simpa [weightedIntegral, zero_mul, Real.exp_zero, mul_one] using hai_eq.symm
      rw [hint_eq] at h0
      calc ‖g.coreForm p (w.form p η) i y‖
          ≤ C₀ * Real.sqrt (a_c i) := h0
        _ ≤ C₀ * Real.sqrt (‖η‖ ^ 2) := by gcongr
        _ = C₀ * ‖η‖ := by rw [Real.sqrt_sq (norm_nonneg _)]
  · refine ⟨0, fun η => ?_⟩
    have h0 : w.form p η z = 0 := ((hw_sp.2.2.2.1 η).1 z).2.1 hreg
    simp [h0]

/-- If `(w.f p).F` is Fréchet differentiable at `ξ`, then the ray derivative of
`t ↦ w.form p ((w.f p).F (ξ + t • ξ')) z v` at `t = 0` equals
`w.form p (fderiv ℝ (w.f p).F ξ ξ') z v`. -/
theorem hasDerivAt_form_F (hg : g.Good) (hp : p ∈ g.D.Ω) (hw_sp : w.SpacesAt p)
    {ξ : (w.f p).X} (hF_diff : DifferentiableAt ℝ (w.f p).F ξ)
    (ξ' : (w.f p).X) (z : g.D.Riem p) (v : ℂ) :
    HasDerivAt (fun t : ℝ => w.form p ((w.f p).F (ξ + t • ξ')) z v)
      (w.form p (fderiv ℝ (w.f p).F ξ ξ') z v) 0 := by
  obtain ⟨L, hL⟩ := exists_form_eval_clm hg hp hw_sp z v
  have hγ : HasDerivAt (fun t : ℝ => ξ + t • ξ') ξ' 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) ξ).add ((hasDerivAt_id (0 : ℝ)).smul_const ξ')
  have hF0 : HasFDerivAt (w.f p).F (fderiv ℝ (w.f p).F ξ) (ξ + (0 : ℝ) • ξ') := by
    simpa using hF_diff.hasFDerivAt
  have hcomp := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hF0.comp_hasDerivAt (0 : ℝ) hγ)
  simpa [Function.comp_def, hL] using hcomp

end FormEval

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization
