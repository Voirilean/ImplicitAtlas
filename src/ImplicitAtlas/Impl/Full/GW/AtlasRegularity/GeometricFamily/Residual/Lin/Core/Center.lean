import ImplicitAtlas.Specs.Full.GW.AtlasFamilyLinearResidual
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.Geometry

/-! Central insertion, parameter control and the line germs of Pardon (B.5.1–3). -/
noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidual
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open AN EL Set Filter Topology
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
local instance modTop (I : Context) : TopologicalSpace I.Mod := I.τ I.B
local instance zTop (I : Context) : TopologicalSpace I.Z :=
  paramTopology (FinFam I.data (I.B \ I.A))
variable {I : Context} {g : G I} {w : W g}

theorem omega_nhds (hg : g.Good) : g.D.Ω ∈ 𝓝 (0 : g.D.P) :=
  hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1.mem_nhds hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem norm_le_rate (hg : g.Good) (σ : Sites w) {p : g.D.P} (hp : p ∈ g.D.Ω) :
    ‖p‖ ≤ (family I g w σ).rate p := by
  let r (j : Fin g.D.N) :=
    if p.1 j = 0 then (0 : ℝ) else Real.exp (-(1 - g.D.δ) * length (p.1 j))
  have h : ∀ j, ‖p.1 j‖ ≤ r j := by
    intro j
    unfold r
    split_ifs with ha
    · rw [ha, norm_zero]
    · have hs := ((hg.2.2.1.2 p hp).2.2 j).1 ha
      have hd : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
      rw [← exp_neg_six_length ha, Real.exp_le_exp]
      nlinarith [mul_pos hd (show 0 < length (p.1 j) by linarith)]
  have hn (j : Fin g.D.N) : 0 ≤ r j := (norm_nonneg _).trans (h j)
  have hs : 0 ≤ ∑ j, r j := Finset.sum_nonneg fun j _ => hn j
  change max ‖p.1‖ ‖p.2‖ ≤ ‖p.2‖ + ∑ j, r j
  refine max_le (le_trans ?_ (le_add_of_nonneg_left (norm_nonneg _))) (le_add_of_nonneg_right hs)
  exact (pi_norm_le_iff_of_nonneg hs).mpr fun j =>
    (h j).trans (Finset.single_le_sum (fun i _ => hn i) (Finset.mem_univ j))

private theorem disc_surj (a : ℂ) (ha : a ≠ 0) (hl : ‖a‖ < 1) :
    ∃ y : PlaneCoord, valid 0 (y 1) ∧ disc y = a := by
  refine ⟨plane (-Real.log ‖a‖) (twist a), ⟨?_, Or.inl rfl⟩, ?_⟩
  · rw [plane_one]
    exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) hl.le)
  rw [disc_eq_exp, plane_one, plane_zero]
  have hp : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  have ht : -(2 * (Real.pi : ℂ) * ↑(twist a)) = ↑a.arg := by
    unfold twist
    push_cast
    field_simp [hp]
  rw [ht, Complex.ofReal_neg, neg_neg, Complex.exp_add, ← Complex.ofReal_exp,
    Real.exp_log (norm_pos_iff.mpr ha), Complex.norm_eq_abs]
  exact Complex.abs_mul_exp_arg_mul_I a

/-- In the central fibre every point missed by the compact disks lies
on a retained end or at its node. -/
theorem pre_zero (hg : g.Good) (hw : w.Good) (x : w.K) : w.pre 0 x = x.val := by
  have h0 : (0 : g.D.P) ∈ g.D.Ω := mem_of_mem_nhds (omega_nhds hg)
  have h := hw.2.2.2.2.2.self_of_nhds
  have ins := h.2.2.1 x
  apply h.1.2.2.2.2.1
  refine Prod.ext ?_ ins.1
  change w.fld 0 (w.pre 0 x) = w.fld 0 x.val
  funext q
  by_cases hm : q ∈ g.c.middle 0 (Real.exp (-1 / 4))
  · obtain ⟨j, ⟨a,b⟩, ⟨hab,ha,hb⟩, rfl⟩ := hm
    change a * b = 0 at hab
    have he := ins.2.2 j
    have hend (d : Bool) (y : PlaneCoord) (hy : valid 0 (y 1)) :
        w.fld 0 (w.pre 0 x) (g.c.pair 0 j (box 0 d y)) =
          w.fld 0 x.val (g.c.pair 0 j (box 0 d y)) := by
      have hy' := (((hg.2.2.1.2 0 h0).2.2 j).2.2.2 d).2 y (valid_mem_wide hy)
      have hh := he.2 d y hy
      simpa only [Prod.fst_zero, Pi.zero_apply, if_true, plane_eta, hy'.1] using hh
    have hr : Real.exp (-(1:ℝ) / 4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    by_cases hn : a = 0
    · subst a
      by_cases hb0 : b = 0
      · subst b
        exact he.1 rfl
      obtain ⟨y, hy, heq⟩ := disc_surj b hb0 (lt_trans hb hr)
      simpa [box, heq] using hend false y hy
    · have hb0 := (mul_eq_zero.mp hab).resolve_left hn
      subst b
      obtain ⟨y, hy, heq⟩ := disc_surj a hn (lt_trans ha hr)
      simpa [box, heq] using hend true y hy
  obtain ⟨i,z,hz,rfl⟩ := (hg.2.1.2 0 h0).2.1 hm
  exact (g.frame i z).injective (ins.2.1 i z (Metric.ball_subset_ball (by norm_num : (1:ℝ) ≤ 2) hz))

theorem defect_zero (hg : g.Good) (hw : w.Good) (x : w.K) (i : Fin g.c.m) :
    g.coreForm 0 (kernelDefect w 0 x) i = 0 := by
  have hx : (w.f 0).D x.val = 0 := x.property
  funext z l
  simp only [G.coreForm, kernelDefect, pre_zero hg hw x, hx, map_zero, Pi.zero_apply]

theorem line_domains (hw : w.Good) :
    ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ v : (w.f p).X, ∀ᶠ t : ℝ in 𝓝 0,
      t • v ∈ w.dom p ∧ w.ResidueAt p (t • v) ((w.f p).F (t • v)) := by
  obtain ⟨_,r,_,hr,h⟩ := hw.2.2.2.2.1
  filter_upwards [h, hw.2.2.2.2.2] with p hp hf
  intro v
  have ht : Continuous (fun t : ℝ => ‖t • v‖) := (continuous_id.smul continuous_const).norm
  filter_upwards [ht.continuousAt.eventually (gt_mem_nhds (show ‖(0:ℝ) • v‖ < r by simpa using hr))] with t ht'
  have hd := (hp (t • v)).1 (le_of_lt ht')
  exact ⟨hd, hf.2.1.1 _ hd⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
