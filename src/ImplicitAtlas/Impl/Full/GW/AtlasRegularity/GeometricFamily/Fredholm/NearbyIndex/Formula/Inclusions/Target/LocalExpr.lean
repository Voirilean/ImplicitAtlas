import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Target.FrameRead
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Commutator.Germ

/-! Local expression of `formOfRep B H` in any smooth immersed coordinate patch with a
smooth moving frame, yielding:
1. `CompactSq (g.D.k - 1)` on every core disk `g.c.patch p i` (`disk 2`);
2. `ContinuousOn`, `IsChartSobolevLocVec`, and periodicity on every neck/end `g.c.cyl p j b`;
3. `CylSq false (g.D.k - 1) g.D.δ (p.1 j)` on every finite neck (`p.1 j ≠ 0`). -/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Nodes
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd
  (contMDiff_norm_real contMDiff_norm_symm_real)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Commutator
  (contMDiff_totalSpace_mk)

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Target

set_option maxHeartbeats 1200000

variable {I : Context} {g : G I} {p : g.D.P}

/-- Pointwise algebraic identity expressing `A₀ (formOfRep B H (toRiem g p z) v) i` via the
frame transition matrix `N₀ r s = A₀ (B.e a z (Pi.single s 1)) r`. -/
private lemma local_rep_pointwise (B : BundleData I g p) (H : B.A → PlaneCoord → I.R)
    (hcompat : ∀ a b, ∀ y ∈ B.bundle.S.core a,
      (B.bundle.S.chart a).symm y ∈ (B.bundle.S.chart b).source →
      B.bundle.S.chart b ((B.bundle.S.chart a).symm y) ∈ B.bundle.S.core b →
      H b (B.bundle.S.chart b ((B.bundle.S.chart a).symm y)) =
        Matrix.mulVec (B.bundle.F.trans a b ((B.bundle.S.chart a).symm y)) (H a y))
    (a : B.A) (z : (fibCurve g p).N) (y : PlaneCoord)
    (hza : z ∈ (B.bundle.S.chart a).source) (hzy : B.bundle.S.chart a z = y)
    (hya : y ∈ B.bundle.S.core a)
    (hreg : ((g.D.norm p).ν (toRiem g p z)).val ∈ g.D.reg)
    (A₀ : I.V ≃ₗ[ℝ] I.R) (v : ℂ) (c₀ c₁ : ℝ)
    (hv : v = ((c₀ : ℂ) + (c₁ : ℂ) * Complex.I) * chartDir0 B a y)
    (i : G.UnitFrame (I := I)) :
    let N₀ : Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ :=
      fun r s => A₀ (B.e a z (Pi.single s 1)) r
    A₀ (formOfRep B H (toRiem g p z) v) i =
      ∑ j, N₀ i j * (c₀ • H a y - c₁ • (B.bundle.J.J a y).mulVec (H a y)) j := by
  intro N₀
  rw [formOfRep_chart_eval B H hcompat a z y hza hzy hya hreg v c₀ c₁ hv]
  set w : I.R := c₀ • H a y - c₁ • (B.bundle.J.J a y).mulVec (H a y)
  have hw : w = ∑ j : G.UnitFrame (I := I), w j • (Pi.single j (1 : ℝ) : I.R) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw, map_sum, map_sum]
  simp only [_root_.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, N₀]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Local representation of `formOfRep B H` pulled back along any smooth immersion `ψ : U → g.D.Riem p`
into the regular locus and read in a smooth moving frame `A`. -/
lemma local_rep_of_immersion (B : BundleData I g p) (H : B.A → PlaneCoord → I.R)
    (hHcd : ∀ a, ContDiffOn ℝ 1 (H a) (B.bundle.S.core a))
    (hHsob : ∀ a, IsChartSobolevVec (B.bundle.S.core a) (g.D.k - 1) 2 (H a))
    (hcompat : ∀ a b, ∀ y ∈ B.bundle.S.core a,
      (B.bundle.S.chart a).symm y ∈ (B.bundle.S.chart b).source →
      B.bundle.S.chart b ((B.bundle.S.chart a).symm y) ∈ B.bundle.S.core b →
      H b (B.bundle.S.chart b ((B.bundle.S.chart a).symm y)) =
        Matrix.mulVec (B.bundle.F.trans a b ((B.bundle.S.chart a).symm y)) (H a y))
    {U : Set PlaneCoord} (hU : IsOpen U) {ψ : PlaneCoord → g.D.Riem p}
    (hψ_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ ψ U)
    (hψ_reg : ∀ x ∈ U, ((g.D.norm p).ν (ψ x)).val ∈ g.D.reg)
    (hψ_bij : ∀ x ∈ U, Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ψ x))
    {A : PlaneCoord → I.V ≃ₗ[ℝ] I.R}
    (hA_sm : letI := I.J.ac.manifold
      ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V).tangent ∞
        (fun t : PlaneCoord × I.R =>
          (⟨g.u p ((g.D.norm p).ν (ψ t.1)), (A t.1).symm t.2⟩ : I.TX)) (U ×ˢ univ)) :
    let f : PlaneCoord → (Fin 2 × G.UnitFrame (I := I)) → ℝ := fun x l =>
      A x (formOfRep B H (ψ x) (g.deriv p ψ x (planeDir l.1))) l.2
    ContinuousOn f U ∧ IsChartSobolevLocVec U (g.D.k - 1) 2 f := by
  letI := I.J.ac.manifold
  letI := I.J.ac.finite
  intro f
  have hloc : ∀ x₀ ∈ U, ∃ (W : Set PlaneCoord), x₀ ∈ W ∧ IsOpen W ∧
      ContinuousOn f W ∧ IsChartSobolevVec W (g.D.k - 1) 2 f := by
    intro x₀ hx₀
    set n := g.D.S.P.norm (g.D.base p)
    set z₀ : (fibCurve g p).N := n.symm (ψ x₀)
    obtain ⟨a, hza₀, hya₀⟩ := B.bundle.S.core_cover z₀
    set Φ : PlaneCoord → PlaneCoord := fun x => B.bundle.S.chart a (n.symm (ψ x))
    have hns_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (fun x => n.symm (ψ x)) U :=
      (contMDiff_norm_symm_real (g.D.base p)).comp_contMDiffOn hψ_sm
    set U₁ : Set PlaneCoord := U ∩ (fun x => n.symm (ψ x)) ⁻¹' (B.bundle.S.chart a).source
    have hU₁ : IsOpen U₁ :=
      hns_sm.continuousOn.isOpen_inter_preimage hU (B.chart_holo a).1
    have hx₀U₁ : x₀ ∈ U₁ := ⟨hx₀, hza₀⟩
    have hΦ_md : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) ∞ Φ U₁ :=
      (chart_contMDiffOn B a).comp (hns_sm.mono inter_subset_left) (fun _ hx => hx.2)
    have hΦ_cd : ContDiffOn ℝ ∞ Φ U₁ := hΦ_md.contDiffOn
    have hΦ_bij : ∀ x ∈ U₁, Function.Bijective (fderiv ℝ Φ x) := by
      intro x hx
      have h1 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ψ x :=
        (hψ_sm.contMDiffAt (hU.mem_nhds hx.1)).mdifferentiableAt (by simp)
      have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n.symm (ψ x) :=
        (contMDiff_norm_symm_real (g.D.base p)).mdifferentiable (by simp) (ψ x)
      have h3 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (B.bundle.S.chart a) (n.symm (ψ x)) :=
        ((chart_contMDiffOn B a).contMDiffAt ((B.chart_holo a).1.mem_nhds hx.2)).mdifferentiableAt
          (by simp)
      have hcomp : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) Φ x =
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (B.bundle.S.chart a) (n.symm (ψ x))).comp
            ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n.symm (ψ x)).comp
              (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ψ x)) := by
        have h21 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (n.symm ∘ ψ) x :=
          h2.comp x h1
        rw [show Φ = B.bundle.S.chart a ∘ (n.symm ∘ ψ) from rfl,
          mfderiv_comp x h3 h21, mfderiv_comp x h2 h1]; rfl
      rw [← mfderiv_eq_fderiv, hcomp]
      exact (chart_mfderiv_bijective B a hx.2).comp
        ((norm_symm_mfderiv_bijective (ψ x)).comp (hψ_bij x hx.1))
    set U₂ : Set PlaneCoord := U₁ ∩ Φ ⁻¹' B.bundle.S.core a
    have hU₂ : IsOpen U₂ := hΦ_cd.continuousOn.isOpen_inter_preimage hU₁ (B.bundle.S.isOpen_core a)
    have hx₀U₂ : x₀ ∈ U₂ := ⟨hx₀U₁, hya₀⟩
    obtain ⟨W, V, Ψ, hW_open, hV_open, hx₀W, hW_U₂, hΨ_cdV_nat, hΦ_maps, hΨ_maps,
      hΨΦ_W, hΦΨ_V⟩ :=
      ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.local_inverse hU₂
        (fun deg => (contDiffOn_infty.mp (hΦ_cd.mono inter_subset_left)) deg)
        (fun x hx => hΦ_bij x hx.1) hx₀U₂
    have hW_U₁ : W ⊆ U₁ := hW_U₂.trans inter_subset_left
    have hW_U : W ⊆ U := hW_U₁.trans inter_subset_left
    have hV_core : V ⊆ B.bundle.S.core a := fun y hy => by
      have h1 : Ψ y ∈ U₂ := hW_U₂ (hΨ_maps hy)
      have h2 : Φ (Ψ y) ∈ B.bundle.S.core a := h1.2
      rwa [hΦΨ_V y hy] at h2
    have hΦ_cdW : ContDiffOn ℝ ∞ Φ W := hΦ_cd.mono hW_U₁
    let N : PlaneCoord → Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ :=
      fun x i j => A x (B.e a (n.symm (ψ x)) (Pi.single j 1)) i
    have hN_cd : ∀ i j, ContDiffOn ℝ ∞ (fun x => N x i j) W := by
      intro i j
      have hσ : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
          (fun x => (⟨g.u p ((g.D.norm p).ν (ψ x)),
            B.e a (n.symm (ψ x)) (Pi.single j 1)⟩ : I.TX)) W := by
        have hcomp := (B.e_smooth a (Pi.single j 1)).comp (hns_sm.mono hW_U)
          (fun x hx => (hW_U₁ hx).2)
        refine hcomp.congr fun x _ => ?_
        have hpt : fibMap g p ((fibCurve g p).ν (n.symm (ψ x))) =
            g.u p ((g.D.norm p).ν (ψ x)) := by
          rw [fibMap_eq_u_norm_nu, toRiem, n.apply_symm_apply]
        exact Bundle.TotalSpace.ext hpt.symm HEq.rfl
      have hA_W : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V).tangent ∞
          (fun t : PlaneCoord × I.R =>
            (⟨g.u p ((g.D.norm p).ν (ψ t.1)), (A t.1).symm t.2⟩ : I.TX)) (W ×ˢ univ) :=
        hA_sm.mono (prod_mono hW_U Subset.rfl)
      exact contDiffOn_pi.1 (frame_read_smooth hW_open hA_W hσ) i
    let M : PlaneCoord → Matrix (Fin 2 × G.UnitFrame (I := I))
        (Fin 2 × G.UnitFrame (I := I)) ℝ := fun x l m =>
      if m.1 = 0 then
        (fderiv ℝ Φ x (planeDir l.1)) 0 * N x l.2 m.2 -
        (fderiv ℝ Φ x (planeDir l.1)) 1 * (N x * B.bundle.J.J a (Φ x)) l.2 m.2
      else 0
    have hM_cd : ContDiffOn ℝ ∞ (fun x l m => M x l m) W := by
      refine contDiffOn_pi.2 fun l => contDiffOn_pi.2 fun m => ?_
      by_cases hm : m.1 = 0
      · simp only [M, if_pos hm]
        have hdf : ContDiffOn ℝ ∞ (fun x => fderiv ℝ Φ x (planeDir l.1)) W :=
          (hΦ_cdW.fderiv_of_isOpen hW_open le_rfl).clm_apply contDiffOn_const
        have hdf0 : ContDiffOn ℝ ∞ (fun x => (fderiv ℝ Φ x (planeDir l.1)) 0) W :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hdf
        have hdf1 : ContDiffOn ℝ ∞ (fun x => (fderiv ℝ Φ x (planeDir l.1)) 1) W :=
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hdf
        have hJ_cd : ∀ r s, ContDiffOn ℝ ∞ (fun x => B.bundle.J.J a (Φ x) r s) W := by
          intro r s
          have hJ_inf : ContDiffOn ℝ ∞ (fun y => fun r s => B.bundle.J.J a y r s)
              (B.bundle.S.chart a).target :=
            contDiffOn_infty.mpr fun deg => B.bundle.J.smooth deg a
          have hJ_rs : ContDiffOn ℝ ∞ (fun y => B.bundle.J.J a y r s) (B.bundle.S.chart a).target :=
            contDiffOn_pi.1 (contDiffOn_pi.1 hJ_inf r) s
          exact hJ_rs.comp hΦ_cdW fun x hx =>
            (B.bundle.S.relCompact_core a).2 (subset_closure (hV_core (hΦ_maps hx)))
        have hNJ_cd : ContDiffOn ℝ ∞ (fun x => (N x * B.bundle.J.J a (Φ x)) l.2 m.2) W := by
          change ContDiffOn ℝ ∞ (fun x => ∑ r, N x l.2 r * B.bundle.J.J a (Φ x) r m.2) W
          exact ContDiffOn.sum fun r _ => (hN_cd l.2 r).mul (hJ_cd r m.2)
        exact (hdf0.mul (hN_cd l.2 m.2)).sub (hdf1.mul hNJ_cd)
      · simp only [M, if_neg hm]
        exact contDiffOn_const
    let Hext : PlaneCoord → (Fin 2 × G.UnitFrame (I := I)) → ℝ := fun y m => H a y m.2
    have hf_eq : EqOn f (fun x => (M x).mulVec (Hext (Φ x))) W := by
      intro x hx
      have hxU₁ : x ∈ U₁ := hW_U₁ hx
      have hza : n.symm (ψ x) ∈ (B.bundle.S.chart a).source := hxU₁.2
      have hya : Φ x ∈ B.bundle.S.core a := hV_core (hΦ_maps hx)
      have hyt : Φ x ∈ (B.bundle.S.chart a).target :=
        (B.bundle.S.relCompact_core a).2 (subset_closure hya)
      have hleft : (B.bundle.S.chart a).symm (Φ x) = n.symm (ψ x) :=
        (B.bundle.S.chart a).left_inv hza
      have hψ_eq : ψ =ᶠ[𝓝 x] (fun u => toRiem g p ((B.bundle.S.chart a).symm u)) ∘ Φ := by
        filter_upwards [hW_open.mem_nhds hx] with u hu
        simp only [Function.comp_apply, toRiem]
        rw [(B.bundle.S.chart a).left_inv (hW_U₁ hu).2, n.apply_symm_apply]
      funext l
      rcases l with ⟨d, i⟩
      have hderiv_val : g.deriv p ψ x (planeDir d) =
          (((fderiv ℝ Φ x (planeDir d)) 0 : ℝ) +
            ((fderiv ℝ Φ x (planeDir d)) 1 : ℝ) * Complex.I) * chartDir0 B a (Φ x) := by
        have h1 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ)
            (fun u => toRiem g p ((B.bundle.S.chart a).symm u)) (Φ x) :=
          ((toRiem_chart_symm_contMDiffOn B a).contMDiffAt
            ((B.bundle.S.isOpen_target a).mem_nhds hyt)).mdifferentiableAt (by simp)
        have h2 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) Φ x :=
          ((hΦ_cdW.contDiffAt (hW_open.mem_nhds hx)).differentiableAt (by simp)).mdifferentiableAt
        have hch : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ψ x =
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ)
              (fun u => toRiem g p ((B.bundle.S.chart a).symm u)) (Φ x)).comp
              (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) Φ x) := by
          rw [hψ_eq.mfderiv_eq]; exact mfderiv_comp x h1 h2
        set w : PlaneCoord := fderiv ℝ Φ x (planeDir d)
        have hw_dec : w = w 0 • planeDir 0 + w 1 • planeDir 1 := by
          ext k; fin_cases k <;> simp [planeDir, EuclideanSpace.single_apply]
        have hval : g.deriv p ψ x (planeDir d) =
            mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ)
              (fun u => toRiem g p ((B.bundle.S.chart a).symm u)) (Φ x) w := by
          change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ψ x (planeDir d) = _
          rw [hch]
          change (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ)
            (fun u => toRiem g p ((B.bundle.S.chart a).symm u)) (Φ x))
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) Φ x (planeDir d)) = _
          rw [mfderiv_eq_fderiv]; rfl
        conv_lhs => rw [hval, hw_dec, map_add, _root_.map_smul, _root_.map_smul]
        have hhol : (show ℂ from mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ)
            (fun u => toRiem g p ((B.bundle.S.chart a).symm u)) (Φ x) (planeDir 1)) =
            Complex.I * chartDir0 B a (Φ x) :=
          toRiem_chart_symm_holo B a hyt
        change (w 0 : ℝ) • chartDir0 B a (Φ x) +
          (w 1 : ℝ) • (show ℂ from mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ)
            (fun u => toRiem g p ((B.bundle.S.chart a).symm u)) (Φ x) (planeDir 1)) =
          ((w 0 : ℝ) + (w 1 : ℝ) * Complex.I) * chartDir0 B a (Φ x)
        rw [hhol, Complex.real_smul, Complex.real_smul]; ring
      have hψ_tr : toRiem g p (n.symm (ψ x)) = ψ x := n.apply_symm_apply (ψ x)
      have hpw := local_rep_pointwise B H hcompat a (n.symm (ψ x)) (Φ x) hza rfl hya
        (by rw [hψ_tr]; exact hψ_reg x (hW_U hx))
        (A x) (g.deriv p ψ x (planeDir d))
        ((fderiv ℝ Φ x (planeDir d)) 0) ((fderiv ℝ Φ x (planeDir d)) 1) hderiv_val i
      rw [hψ_tr] at hpw
      change A x (formOfRep B H (ψ x) (g.deriv p ψ x (planeDir d))) i =
        ∑ m : Fin 2 × G.UnitFrame (I := I), M x (d, i) m * Hext (Φ x) m
      rw [hpw]
      exact local_mat_mulVec_sub_eq (N x) (B.bundle.J.J a (Φ x)) (H a (Φ x))
        ((fderiv ℝ Φ x (planeDir d)) 0) ((fderiv ℝ Φ x (planeDir d)) 1) i
    obtain ⟨A₀, hA₀_open, hx₀A₀, hA₀_cl, hA₀_comp⟩ :=
      exists_open_between_and_isCompact_closure
        (isCompact_singleton (x := x₀)) hW_open (singleton_subset_iff.mpr hx₀W)
    have hA₀_rel : IsChartRelCompact A₀ W := ⟨hA₀_comp, hA₀_cl⟩
    have hA₀_W : A₀ ⊆ W := subset_closure.trans hA₀_cl
    have hcont_A₀ : ContinuousOn f A₀ := by
      refine (ContinuousOn.congr ?_ (fun x hx => hf_eq (hA₀_W hx)))
      refine continuousOn_pi.2 fun l => ?_
      change ContinuousOn (fun x => ∑ m, M x l m * Hext (Φ x) m) A₀
      exact continuousOn_finset_sum _ fun m _ =>
        ((continuousOn_pi.1 (continuousOn_pi.1 hM_cd.continuousOn l) m).mono hA₀_W).mul
          ((continuousOn_pi.1 (hHcd a).continuousOn m.2).comp
            (hΦ_cdW.continuousOn.mono hA₀_W) (fun x hx => hV_core (hΦ_maps (hA₀_W hx))))
    have him : Φ '' W = V :=
      Set.Subset.antisymm hΦ_maps.image_subset fun y hy => ⟨Ψ y, hΨ_maps hy, hΦΨ_V y hy⟩
    have hinv : HasSmoothChartInverse W Φ := by
      rw [HasSmoothChartInverse, him]
      exact ⟨hV_open, Ψ, hΨ_cdV_nat, fun x hx => hΨΦ_W x hx⟩
    have hp2 : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩
    obtain ⟨_, _, T, hT_open, hT_rel, _, hpull⟩ := pullback (Fin 2 × G.UnitFrame (I := I)) W V
      hW_open hV_open Φ (fun deg => (contDiffOn_infty.mp hΦ_cdW) deg) hΦ_maps hinv
      (g.D.k - 1) 2 hp2 A₀ hA₀_open hA₀_rel
    obtain ⟨_, _, hmul⟩ := matrixMultiplier (Fin 2 × G.UnitFrame (I := I)) W hW_open M
      (fun deg => (contDiffOn_infty.mp hM_cd) deg) (g.D.k - 1) 2 hp2 A₀ hA₀_open hA₀_rel
    have hHext_T : IsChartSobolevVec T (g.D.k - 1) 2 Hext := fun m =>
      restrictChart (B.bundle.S.isOpen_core a) hT_open
        ((subset_closure.trans hT_rel.2).trans hV_core) (hHsob a m.2)
    have hprod := (hmul _ (hpull Hext hHext_T).1).1
    have hsob_A₀ : IsChartSobolevVec A₀ (g.D.k - 1) 2 f := fun l => by
      have hae : (fun x => (M x).mulVec (Hext (Φ x)) l) =ᵐ[volume.restrict A₀]
          (fun x => f x l) := (ae_restrict_iff' hA₀_open.measurableSet).mpr
        (ae_of_all _ fun x hx => congrFun (hf_eq (hA₀_W hx)).symm l)
      exact (aeInvariant A₀ hA₀_open (g.D.k - 1) 2 hp2 _ _ hae (hprod l)).1
    exact ⟨A₀, hx₀A₀ (mem_singleton x₀), hA₀_open, hcont_A₀, hsob_A₀⟩
  refine ⟨?_, localFromCover fun x hx => ?_⟩
  · intro x hx
    obtain ⟨W, hxW, hW_open, hW_cont, -⟩ := hloc x hx
    exact (hW_cont.continuousAt (hW_open.mem_nhds hxW)).continuousWithinAt
  · obtain ⟨W, hxW, hW_open, -, hW_sob⟩ := hloc x hx
    exact ⟨W, hxW, hW_open, hW_sob⟩

/-- `CompactSq (g.D.k - 1)` on every core disk `g.c.patch p i`. -/
lemma core_compactSq (hg : g.Good) (hp : p ∈ g.D.Ω) (B : BundleData I g p)
    (H : B.A → PlaneCoord → I.R)
    (hHcd : ∀ a, ContDiffOn ℝ 1 (H a) (B.bundle.S.core a))
    (hHsob : ∀ a, IsChartSobolevVec (B.bundle.S.core a) (g.D.k - 1) 2 (H a))
    (hcompat : ∀ a b, ∀ y ∈ B.bundle.S.core a,
      (B.bundle.S.chart a).symm y ∈ (B.bundle.S.chart b).source →
      B.bundle.S.chart b ((B.bundle.S.chart a).symm y) ∈ B.bundle.S.core b →
      H b (B.bundle.S.chart b ((B.bundle.S.chart a).symm y)) =
        Matrix.mulVec (B.bundle.F.trans a b ((B.bundle.S.chart a).symm y)) (H a y))
    (i : Fin g.c.m) :
    ∃ r, CompactSq (g.D.k - 1) (g.coreForm p (formOfRep B H) i) r := by
  letI := I.J.ac.manifold
  have hc := (hg.2.1.2 p hp).2.2.2.1 i
  have hA_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V).tangent ∞
      (fun t : PlaneCoord × I.R =>
        (⟨g.u p ((g.D.norm p).ν (g.c.patch p i t.1)), (g.frame i t.1).symm t.2⟩ : I.TX))
      (disk 2 ×ˢ univ) := by
    refine (hg.2.2.2.2.1.2.1 i).congr fun t ht => ?_
    have hpt : g.u p (g.c.pos p i t.1) = g.u 0 (g.c.pos 0 i t.1) :=
      (hg.2.2.2.2.1.2.2 p hp).2.1 i t.1 ht.1
    exact Bundle.TotalSpace.ext hpt HEq.rfl
  obtain ⟨hcont, hloc⟩ := local_rep_of_immersion B H hHcd hHsob hcompat
    Metric.isOpen_ball hc.1 (fun z hz => (hc.2 z hz).1) (fun z hz => (hc.2 z hz).2) hA_sm
  obtain ⟨J, hJ⟩ := glueOrdered Metric.isOpen_ball hloc
  have hcl : IsClosed (Metric.closedBall (0 : PlaneCoord) 1) :=
    (isCompact_closedBall (0 : PlaneCoord) 1).isClosed
  have hrel : IsChartRelCompact (disk 1) (disk 2) :=
    ⟨IsCompact.of_isClosed_subset (isCompact_closedBall (0 : PlaneCoord) 1)
        isClosed_closure (closure_minimal Metric.ball_subset_closedBall hcl),
      (closure_minimal Metric.ball_subset_closedBall hcl).trans
        (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2))⟩
  have hsob1 : IsChartSobolevVec (disk 1) (g.D.k - 1) 2 (g.coreForm p (formOfRep B H) i) :=
    fun l => hloc l (disk 1) Metric.isOpen_ball hrel
  have hJ1 : HasCovJet (disk 1) 0 (g.D.k - 1) (g.coreForm p (formOfRep B H) i) J :=
    fun w hw => restrictWord Metric.isOpen_ball Metric.isOpen_ball
      (Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2)) (hJ w hw)
  have hint0 := integrableOn_jetSum_of_sobolev Metric.isOpen_ball hsob1 hJ1
  have hint : IntegrableOn (fun x =>
      (∑ j ∈ Finset.range (g.D.k - 1 + 1),
        (pieceJets 0 (g.coreForm p (formOfRep B H) i) J x j) ^ 2) *
        Real.exp (2 * 0 * (fun _ : PlaneCoord => (0 : ℝ)) x)) (disk 1) volume := by
    simpa only [mul_zero, zero_mul, Real.exp_zero, mul_one] using hint0
  exact ⟨_, hcont, J, hJ, hint, rfl⟩

/-- Local continuity, `W^{k-1,2}_{loc}` regularity, and periodicity of `g.neckForm p (formOfRep B H) j b`
on the open neighborhood `W b = wide (p.1 j) ∩ (u ∘ endPt, node j)⁻¹(tube.target)`. -/
lemma neck_local_data (hg : g.Good) (hp : p ∈ g.D.Ω) (B : BundleData I g p)
    (H : B.A → PlaneCoord → I.R)
    (hHcd : ∀ a, ContDiffOn ℝ 1 (H a) (B.bundle.S.core a))
    (hHsob : ∀ a, IsChartSobolevVec (B.bundle.S.core a) (g.D.k - 1) 2 (H a))
    (hcompat : ∀ a b, ∀ y ∈ B.bundle.S.core a,
      (B.bundle.S.chart a).symm y ∈ (B.bundle.S.chart b).source →
      B.bundle.S.chart b ((B.bundle.S.chart a).symm y) ∈ B.bundle.S.core b →
      H b (B.bundle.S.chart b ((B.bundle.S.chart a).symm y)) =
        Matrix.mulVec (B.bundle.F.trans a b ((B.bundle.S.chart a).symm y)) (H a y))
    (j : Fin g.D.N) (b : Bool) :
    let W : Set PlaneCoord :=
      wide (p.1 j) ∩ (fun y => (g.u p (g.c.endPt p j b y), g.node j)) ⁻¹' g.tube.target
    IsOpen W ∧
    ({y : PlaneCoord | valid (p.1 j) (y 1)} ⊆ W) ∧
    ContinuousOn (g.neckForm p (formOfRep B H) j b) W ∧
    IsChartSobolevLocVec W (g.D.k - 1) 2 (g.neckForm p (formOfRep B H) j b) ∧
    (∀ y ∈ wide (p.1 j),
      g.neckForm p (formOfRep B H) j b (y + planeDir 0) =
        g.neckForm p (formOfRep B H) j b y) := by
  letI := I.J.ac.manifold
  letI := I.J.ac.finite
  set W : Set PlaneCoord :=
    wide (p.1 j) ∩ (fun y => (g.u p (g.c.endPt p j b y), g.node j)) ⁻¹' g.tube.target
  have hN := (hg.2.2.1.2 p hp).2.2 j
  have hcyl := hN.2.2.2 b
  have hwO : IsOpen (wide (p.1 j)) := wide_isOpen_local (p.1 j)
  have hUs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ (fun z => g.u p ((g.D.norm p).ν z)) :=
    (hg.2.2.2.2.1.2.2 p hp).1
  have hWO : IsOpen W :=
    ((hUs.comp_contMDiffOn hcyl.1).continuousOn.prod continuousOn_const).isOpen_inter_preimage
      hwO hg.2.2.2.1.2.1
  have hvalidW : {y : PlaneCoord | valid (p.1 j) (y 1)} ⊆ W := by
    intro y hy
    refine ⟨valid_mem_wide_local hy, ?_⟩
    obtain ⟨hx, hsrc, -⟩ := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hy
    have h7 := (hg.2.2.2.1.2.2.2.2.2.2.1 _ hsrc).1
    change (g.node j, g.tube.exp (g.node j) (g.flat p j b (y 1, y 0))) ∈ g.tube.target at h7
    rw [← hx] at h7
    exact (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ h7).1
  let A : PlaneCoord → I.V ≃ₗ[ℝ] I.R :=
    fun y => (g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j)).trans (g.nodeFrame j)
  have hA_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V).tangent ∞
      (fun t : PlaneCoord × I.R =>
        (⟨g.u p ((g.D.norm p).ν (g.c.cyl p j b t.1)), (A t.1).symm t.2⟩ : I.TX))
      (W ×ˢ univ) := by
    have h1 : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) (𝓘(ℝ, I.V).tangent.prod 𝓘(ℝ, I.V)) ∞
        (fun t : PlaneCoord × I.R =>
          ((⟨g.node j, (g.nodeFrame j).symm t.2⟩ : I.TX),
            g.u p ((g.D.norm p).ν (g.c.cyl p j b t.1)))) (W ×ˢ univ) := by
      refine ContMDiffOn.prod_mk ?_ ?_
      · have hlin : ContDiff ℝ ∞ (fun t : PlaneCoord × I.R => (g.nodeFrame j).symm t.2) :=
          (LinearMap.toContinuousLinearMap (g.nodeFrame j).symm.toLinearMap).contDiff.comp
            contDiff_snd
        exact ((contMDiff_totalSpace_mk (I := I) (g.node j)).comp hlin.contMDiff).contMDiffOn
      · exact (hUs.comp_contMDiffOn (hcyl.1.mono inter_subset_left)).comp
          contDiffOn_fst.contMDiffOn (fun t ht => ht.1)
    have hpt := hg.2.2.2.1.2.2.2.2.1.comp h1 fun t ht =>
      (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ ht.1.2).1
    refine hpt.congr fun t ht => ?_
    have hsymm : (A t.1).symm t.2 =
        g.tube.pt (g.node j) (g.u p (g.c.endPt p j b t.1)) ((g.nodeFrame j).symm t.2) := by
      have hswap := (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ ht.1.2).1
      have hinv := ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ hswap).2.2.2 ((g.nodeFrame j).symm t.2)).1
      apply (A t.1).injective
      simp only [LinearEquiv.apply_symm_apply, A, LinearEquiv.trans_apply, hinv]
    simp only [Function.comp_apply, hsymm]
  obtain ⟨hcont, hloc⟩ := local_rep_of_immersion B H hHcd hHsob hcompat
    hWO (hcyl.1.mono inter_subset_left) (fun y hy => (hcyl.2 y hy.1).2.1)
    (fun y hy => (hcyl.2 y hy.1).2.2.1) hA_sm
  have hper : ∀ y ∈ wide (p.1 j), g.c.cyl p j b (y + planeDir 0) = g.c.cyl p j b y := by
    intro y hy
    have hy' : y + planeDir 0 ∈ wide (p.1 j) := by
      have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
      simpa only [wide, mem_setOf_eq, h1] using hy
    have hbox : box (p.1 j) b (y + planeDir 0) = box (p.1 j) b y := by
      simp only [box, disc_shift_local]
    refine (g.D.norm p).unique_lift _ _ (hcyl.2 (y + planeDir 0) hy').2.1 ?_
    exact (hcyl.2 (y + planeDir 0) hy').1.trans
      ((congrArg (g.c.pair p j) hbox).trans (hcyl.2 y hy).1.symm)
  have hdper : ∀ y ∈ wide (p.1 j), ∀ v,
      g.deriv p (g.c.cyl p j b) (y + planeDir 0) v = g.deriv p (g.c.cyl p j b) y v := by
    intro y hy v
    have hy' : y + planeDir 0 ∈ wide (p.1 j) := by
      have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
      simpa only [wide, mem_setOf_eq, h1] using hy
    have heq : (g.c.cyl p j b ∘ fun z => z + planeDir 0) =ᶠ[𝓝 y] g.c.cyl p j b := by
      filter_upwards [hwO.mem_nhds hy] with z hz using hper z hz
    have htd : DifferentiableAt ℝ (fun z : PlaneCoord => z + planeDir 0) y :=
      differentiableAt_id.add (differentiableAt_const _)
    have hcd : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) (y + planeDir 0) :=
      (hcyl.1.contMDiffAt (hwO.mem_nhds hy')).mdifferentiableAt (by simp)
    have e1 := DFunLike.congr_fun
      (heq.mfderiv_eq (I := 𝓘(ℝ, PlaneCoord)) (I' := 𝓘(ℝ, ℂ))) v
    have e2 := DFunLike.congr_fun (mfderiv_comp y hcd htd.mdifferentiableAt) v
    have e3 : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) (fun z => z + planeDir 0) y v = v := by
      rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_id']; rfl
    refine Eq.trans ?_ (e2.symm.trans e1)
    change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) (y + planeDir 0) v =
      mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) (y + planeDir 0)
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) (fun z => z + planeDir 0) y v)
    rw [e3]
  have hfper : ∀ y ∈ wide (p.1 j),
      g.neckForm p (formOfRep B H) j b (y + planeDir 0) =
        g.neckForm p (formOfRep B H) j b y := by
    intro y hy
    funext l
    simp only [G.neckForm, G.anchored, Cover.endPt, hper y hy, hdper y hy]
  exact ⟨hWO, hvalidW, hcont, hloc, hfper⟩

/-- `CylSq` for every smoothed neck (`p.1 j ≠ 0`). -/
lemma neck_cylSq_nonzero (hg : g.Good) (hp : p ∈ g.D.Ω) (B : BundleData I g p)
    (H : B.A → PlaneCoord → I.R)
    (hHcd : ∀ a, ContDiffOn ℝ 1 (H a) (B.bundle.S.core a))
    (hHsob : ∀ a, IsChartSobolevVec (B.bundle.S.core a) (g.D.k - 1) 2 (H a))
    (hcompat : ∀ a b, ∀ y ∈ B.bundle.S.core a,
      (B.bundle.S.chart a).symm y ∈ (B.bundle.S.chart b).source →
      B.bundle.S.chart b ((B.bundle.S.chart a).symm y) ∈ B.bundle.S.core b →
      H b (B.bundle.S.chart b ((B.bundle.S.chart a).symm y)) =
        Matrix.mulVec (B.bundle.F.trans a b ((B.bundle.S.chart a).symm y)) (H a y))
    (j : Fin g.D.N) (ha : p.1 j ≠ 0) :
    ∃ r, CylSq false (g.D.k - 1) g.D.δ (p.1 j) (g.neckForm p (formOfRep B H) j) 0 r := by
  obtain ⟨hWO, hvalidW, hcontW, hlocW, hfper⟩ :=
    neck_local_data hg hp B H hHcd hHsob hcompat j true
  set reg := CylinderRegion.finite 0 (6 * length (p.1 j))
  have hstrip_sub : reg.strip ⊆ wide (p.1 j) := fun y hy =>
    valid_mem_wide_local ⟨le_of_lt hy.1, Or.inr (le_of_lt hy.2)⟩
  have hstrip_W : reg.strip ⊆
      wide (p.1 j) ∩ (fun y => (g.u p (g.c.endPt p j true y), g.node j)) ⁻¹' g.tube.target :=
    fun y hy => hvalidW ⟨le_of_lt hy.1, Or.inr (le_of_lt hy.2)⟩
  have hbox_W : box2Local 0 (6 * length (p.1 j)) ⊆
      wide (p.1 j) ∩ (fun y => (g.u p (g.c.endPt p j true y), g.node j)) ⁻¹' g.tube.target := by
    rintro x ⟨q, ⟨-, hq⟩, rfl⟩
    exact hvalidW ⟨hq.1, Or.inr hq.2⟩
  obtain ⟨V₀, hV₀_open, hbox_V₀, hV₀_cl, hV₀_comp⟩ :=
    exists_open_between_and_isCompact_closure
      (isCompact_box2Local 0 (6 * length (p.1 j))) hWO hbox_W
  have hV₀_rel : IsChartRelCompact V₀ _ := ⟨hV₀_comp, hV₀_cl⟩
  have hsob_V₀ : IsChartSobolevVec V₀ (g.D.k - 1) 2 (g.neckForm p (formOfRep B H) j true) :=
    fun l => hlocW l V₀ hV₀_open hV₀_rel
  obtain ⟨J, hJ_W⟩ := glueOrdered hWO hlocW
  have hJ_strip : HasCovJet reg.strip 0 (g.D.k - 1) (g.neckForm p (formOfRep B H) j true) J :=
    fun w hw => restrictWord hWO (CylinderRegion.isOpen_strip reg) hstrip_W (hJ_W w hw)
  have hJ_V₀ : HasCovJet V₀ 0 (g.D.k - 1) (g.neckForm p (formOfRep B H) j true) J :=
    fun w hw => restrictWord hWO hV₀_open (subset_closure.trans hV₀_cl) (hJ_W w hw)
  have hint_V₀ := integrableOn_jetSum_of_sobolev hV₀_open hsob_V₀ hJ_V₀
  have hper_sub : reg.period ⊆ box2Local 0 (6 * length (p.1 j)) := fun x hx =>
    mem_box2Local ⟨hx.1, le_of_lt hx.2.1⟩ hx.2.2
  have hint_per : IntegrableOn (fun x =>
      ∑ j' ∈ Finset.range (g.D.k - 1 + 1),
        (pieceJets 0 (g.neckForm p (formOfRep B H) j true) J x j') ^ 2) reg.period volume :=
    hint_V₀.mono_set (hper_sub.trans hbox_V₀)
  have hw_cont : Continuous (fun x : PlaneCoord => Real.exp (2 * g.D.δ * reg.distance x)) :=
    Real.continuous_exp.comp (continuous_const.mul (CylinderRegion.continuous_distance reg))
  obtain ⟨M, hM⟩ := (isCompact_box2Local 0 (6 * length (p.1 j))).exists_bound_of_continuousOn
    hw_cont.continuousOn
  have hint_wt : Integrable (fun x =>
      (∑ j' ∈ Finset.range (g.D.k - 1 + 1),
        (pieceJets 0 (g.neckForm p (formOfRep B H) j true) J x j') ^ 2) *
        Real.exp (2 * g.D.δ * reg.distance x)) (volume.restrict reg.period) := by
    refine Integrable.mono' (hint_per.const_mul (max M 0)) ?_ ?_
    · exact hint_per.aestronglyMeasurable.mul hw_cont.aestronglyMeasurable
    · refine (ae_restrict_iff' (measurableSet_period_finite _ _)).mpr
        (Eventually.of_forall fun x hx => ?_)
      have hsum_nn : 0 ≤ ∑ j' ∈ Finset.range (g.D.k - 1 + 1),
          (pieceJets 0 (g.neckForm p (formOfRep B H) j true) J x j') ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp_nn : 0 ≤ Real.exp (2 * g.D.δ * reg.distance x) := (Real.exp_pos _).le
      rw [Real.norm_of_nonneg (mul_nonneg hsum_nn hexp_nn), mul_comm (max M 0)]
      refine mul_le_mul_of_nonneg_left ?_ hsum_nn
      have hb := hM x (hper_sub hx)
      rw [Real.norm_of_nonneg hexp_nn] at hb
      exact hb.trans (le_max_left M 0)
  have hIP : IsPeriodicIn reg (g.neckForm p (formOfRep B H) j true) :=
    (ae_restrict_iff' (CylinderRegion.isOpen_strip reg).measurableSet).mpr
      (ae_of_all _ fun y hy => hfper y (hstrip_sub hy))
  refine ⟨frameNormSq (0 : (Fin 2 × G.UnitFrame (I := I)) → ℝ) +
    ∫ x in reg.period, (∑ j' ∈ Finset.range (g.D.k - 1 + 1),
      (pieceJets 0 (g.neckForm p (formOfRep B H) j true) J x j') ^ 2) *
      Real.exp (2 * g.D.δ * reg.distance x), ?_⟩
  unfold CylSq
  dsimp only
  rw [if_neg ha]
  exact ⟨0, hcontW.mono hvalidW, hIP, rfl, J, hJ_strip, hint_wt, rfl⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Target
end
