import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex.BundleAtlas

/-! Smooth connection, `(0,1)`-form cocycle, and pullback bundle assembly `exists_pullbackBundle`
on the normalization `Γ.N` of a nodal curve. -/

noncomputable section
open scoped Manifold ContDiff Topology Bundle
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex

namespace FrameCover

section ConnectionForms
variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X]
  [ChartedSpace V X] {Γ : NodalCurve} {f : Γ.N → X} (C : FrameCover V Γ f)
  [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ,V) ∞ X]

/-- The connection obtained from the flat connections of the frames by a partition of unity. -/
def gam (ρ : SmoothPartitionOfUnity C.pts 𝓘(ℝ,ℂ) Γ.N univ) (a : C.pts) (y : PlaneCoord)
    (d : Fin 2) : Mx V :=
  ∑ c, ρ c ((C.e a).symm y) •
    (C.g c a ((C.e a).symm y) * dM (fun w => C.g a c ((C.e a).symm w)) y (planeDir d))

theorem sum_gam (ρ : SmoothPartitionOfUnity C.pts 𝓘(ℝ,ℂ) Γ.N univ) (a : C.pts)
    (y v : PlaneCoord) :
    ∑ d : Fin 2, v d • C.gam ρ a y d = ∑ c, ρ c ((C.e a).symm y) •
      (C.g c a ((C.e a).symm y) * dM (fun w => C.g a c ((C.e a).symm w)) y v) := by
  simp only [gam, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← sum_dM (fun w => C.g a c ((C.e a).symm w)) y v, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Matrix.mul_smul, smul_comm]

theorem gam_contDiffOn (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,V) ∞ f)
    (ρ : SmoothPartitionOfUnity C.pts 𝓘(ℝ,ℂ) Γ.N univ)
    (hρ : ρ.IsSubordinate fun a => (C.e a).source) (a : C.pts) :
    ContDiffOn ℝ ∞ (fun y => fun (d : Fin 2) (i j : Fin (Module.finrank ℝ V)) =>
      C.gam ρ a y d i j) (C.e a).target := by
  haveI : IsManifold 𝓘(ℝ,ℂ) ∞ Γ.N := Γ.surface.smooth
  refine contDiffOn_pi.2 fun d => contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
  simp only [gam, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine ContDiffOn.sum fun c _ => ?_
  intro y hy
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hz : (C.e a).symm y ∈ tsupport (ρ c)
  · have hc : (C.e a).symm y ∈ (C.e c).source := hρ c hz
    have hac : y ∈ C.ov a c := ⟨hy, hc⟩
    have haa : y ∈ C.ov a a := C.self_mem_ov hy
    have hρs : ContDiffOn ℝ ∞ (fun w => ρ c ((C.e a).symm w)) (C.e a).target :=
      contMDiffOn_iff_contDiffOn.1 ((ρ c).contMDiff.comp_contMDiffOn (C.symm_contMDiffOn a))
    refine (hρs.contDiffAt ((C.e a).open_target.mem_nhds hy)).mul ?_
    simp only [Matrix.mul_apply]
    refine ContDiffAt.sum fun k _ => ContDiffAt.mul ?_ ?_
    · have h := (C.g_contDiffOn hf a c a).contDiffAt
        (((C.isOpen_ov a c).inter (C.isOpen_ov a a)).mem_nhds ⟨hac, haa⟩)
      exact contDiffAt_pi.1 (contDiffAt_pi.1 h i) k
    · have h := (C.g_contDiffOn hf a a c).contDiffAt
        (((C.isOpen_ov a a).inter (C.isOpen_ov a c)).mem_nhds ⟨haa, hac⟩)
      have hk : ContDiffAt ℝ ∞ (fun w => C.g a c ((C.e a).symm w) k j) y :=
        contDiffAt_pi.1 (contDiffAt_pi.1 h k) j
      exact (hk.fderiv_right (m := ∞) (by exact_mod_cast le_top)).clm_apply contDiffAt_const
  · have h0 : ∀ᶠ w in 𝓝 y, ρ c ((C.e a).symm w) = 0 := by
      have hc := ((C.e a).continuousOn_symm.continuousAt
        ((C.e a).open_target.mem_nhds hy)).preimage_mem_nhds
        ((isClosed_tsupport (ρ c)).isOpen_compl.mem_nhds hz)
      filter_upwards [hc] with w hw
      exact image_eq_zero_of_nmem_tsupport hw
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (h0.mono fun w hw => by simp [hw])

theorem gam_transform (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,V) ∞ f)
    (ρ : SmoothPartitionOfUnity C.pts 𝓘(ℝ,ℂ) Γ.N univ)
    (hρ : ρ.IsSubordinate fun a => (C.e a).source) (a b : C.pts) {y : PlaneCoord}
    (hy : y ∈ C.ov a b) (v : PlaneCoord) :
    (∑ d : Fin 2, (fderiv ℝ (chg (C.e a) (C.e b)) y v) d •
        C.gam ρ b (chg (C.e a) (C.e b) y) d) * C.g a b ((C.e a).symm y) =
      C.g a b ((C.e a).symm y) * (∑ d : Fin 2, v d • C.gam ρ a y d) -
        Matrix.of (fderiv ℝ (fun w => fun i j => C.g a b ((C.e a).symm w) i j) y v) := by
  set z := (C.e a).symm y with hzdef
  have hza : z ∈ (C.e a).source := (C.e a).map_target hy.1
  have hzb : z ∈ (C.e b).source := hy.2
  have hzb' : (C.e b).symm (chg (C.e a) (C.e b) y) = z := (C.e b).left_inv hzb
  have haa : y ∈ C.ov a a := C.self_mem_ov hy.1
  have hG : ∀ i j, DifferentiableAt ℝ (fun w => C.g a b ((C.e a).symm w) i j) y :=
    fun i j => C.g_differentiableAt hf a a b ⟨haa, hy⟩ i j
  rw [C.sum_gam ρ b, C.sum_gam ρ a, hzb', of_fderiv_eq_dM hG]
  simp only [← hzdef]
  have h1 : dM (fun w => C.g a b ((C.e a).symm w)) y v =
      ∑ c, ρ c z • dM (fun w => C.g a b ((C.e a).symm w)) y v := by
    rw [← Finset.sum_smul, ← finsum_eq_sum_of_fintype, ρ.sum_eq_one (mem_univ z), one_smul]
  conv_rhs => arg 2; rw [h1]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h0 : ρ c z = 0
  · simp [h0]
  have hzc : z ∈ (C.e c).source := hρ c (subset_tsupport _ h0)
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
  congr 1
  have hac : y ∈ C.ov a c := ⟨hy.1, hzc⟩
  have hH : ∀ i j, DifferentiableAt ℝ (fun w => C.g b c ((C.e a).symm w) i j) y :=
    fun i j => C.g_differentiableAt hf a b c ⟨hy, hac⟩ i j
  have hbc : chg (C.e a) (C.e b) y ∈ C.ov b c := by
    refine ⟨(C.e b).map_source hzb, ?_⟩
    show (C.e b).symm (chg (C.e a) (C.e b) y) ∈ (C.e c).source
    rw [hzb']
    exact hzc
  have hK : ∀ i j, DifferentiableAt ℝ (fun w => C.g b c ((C.e b).symm w) i j)
      (chg (C.e a) (C.e b) y) := fun i j =>
    C.g_differentiableAt hf b b c ⟨C.self_mem_ov ((C.e b).map_source hzb), hbc⟩ i j
  have hφ : DifferentiableAt ℝ (chg (C.e a) (C.e b)) y :=
    ((C.chg_contDiffOn hf.continuous a b).differentiableOn
      (by exact_mod_cast le_top)).differentiableAt ((C.isOpen_ov a b).mem_nhds hy)
  have h2 : dM (fun w => C.g b c ((C.e b).symm w)) (chg (C.e a) (C.e b) y)
      (fderiv ℝ (chg (C.e a) (C.e b)) y v) =
      dM (fun w => C.g b c ((C.e a).symm w)) y v := by
    rw [← dM_comp hK hφ]
    refine dM_congr ?_ v
    filter_upwards [(C.isOpen_ov a b).mem_nhds hy] with w hw
    show C.g b c ((C.e b).symm (C.e b ((C.e a).symm w))) = _
    exact congrArg (C.g b c) ((C.e b).left_inv hw.2)
  have h3 : dM (fun w => C.g a c ((C.e a).symm w)) y v =
      dM (fun w => C.g b c ((C.e a).symm w)) y v * C.g a b z +
        C.g b c z * dM (fun w => C.g a b ((C.e a).symm w)) y v := by
    rw [hzdef, ← dM_mul hH hG]
    refine dM_congr ?_ v
    filter_upwards [(C.isOpen_ov a b).mem_nhds hy, (C.isOpen_ov a c).mem_nhds hac]
      with w hw hw'
    exact (C.g_comp hf.continuous a b c ((C.e a).map_target hw.1) hw.2 hw'.2).symm
  have h4 : C.g a b z * C.g c a z = C.g c b z := C.g_comp hf.continuous c a b hzc hza hzb
  have h5 : C.g c b z * C.g b c z = 1 := by
    rw [C.g_comp hf.continuous b c b hzb hzc hzb, C.g_self hf.continuous b hzb]
  rw [h2, h3, ← Matrix.mul_assoc (C.g a b z), h4, Matrix.mul_add, ← Matrix.mul_assoc (C.g c b z),
    ← Matrix.mul_assoc (C.g c b z), h5, Matrix.one_mul, add_sub_cancel_right]

def connection (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,V) ∞ f)
    (ρ : SmoothPartitionOfUnity C.pts 𝓘(ℝ,ℂ) Γ.N univ)
    (hρ : ρ.IsSubordinate fun a => (C.e a).source) :
    BundleConnection (C.system hf.continuous) (C.cocycle hf) where
  gamma := C.gam ρ
  contDiffOn_gamma a := (C.gam_contDiffOn hf ρ hρ a).of_le (by exact_mod_cast le_top)
  transformation a b _ hy v := C.gam_transform hf ρ hρ a b hy v

theorem connection_smooth (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,V) ∞ f)
    (ρ : SmoothPartitionOfUnity C.pts 𝓘(ℝ,ℂ) Γ.N univ)
    (hρ : ρ.IsSubordinate fun a => (C.e a).source) : (C.connection hf ρ hρ).IsSmooth :=
  fun _ a => (C.gam_contDiffOn hf ρ hρ a).of_le (by exact_mod_cast le_top)

theorem exists_partition : ∃ ρ : SmoothPartitionOfUnity C.pts 𝓘(ℝ,ℂ) Γ.N univ,
    ρ.IsSubordinate fun a => (C.e a).source := by
  haveI : IsManifold 𝓘(ℝ,ℂ) ∞ Γ.N := Γ.surface.smooth
  refine SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ,ℂ)) isClosed_univ _
    (fun a => (C.e a).open_source) fun z _ => ?_
  obtain ⟨a, ha, -⟩ := C.covers z
  exact mem_iUnion.2 ⟨a, ha⟩

/-! #### The bundle of `(0,1)`-forms -/

/-- The complex derivative of the chart change at a point of the surface. -/
def tr (a b : C.pts) (z : Γ.N) : ℂ := deriv (ht a.1 b.1) (chartAt ℂ a.1 z)

def f01 (endo : X → V →L[ℝ] V) (a b : C.pts) (z : Γ.N) : Mx V :=
  (Complex.normSq (C.tr a b z))⁻¹ •
    (((C.tr a b z).re • (1 : Mx V) + (C.tr a b z).im • C.jm endo b z) * C.g a b z)

theorem f01_self (hf : Continuous f) (endo : X → V →L[ℝ] V) (a : C.pts) {z : Γ.N}
    (hz : z ∈ (C.e a).source) : C.f01 endo a a z = 1 := by
  have h : C.tr a a z = 1 := deriv_ht_self a.1 (C.mem_chart hf a hz)
  simp [f01, h, C.g_self hf a hz]

theorem f01_comp (hf : Continuous f) (endo : X → V →L[ℝ] V) (sq : ∀ x v, endo x (endo x v) = -v)
    (a b c : C.pts) {z : Γ.N} (ha : z ∈ (C.e a).source) (hb : z ∈ (C.e b).source)
    (hc : z ∈ (C.e c).source) : C.f01 endo b c z * C.f01 endo a b z = C.f01 endo a c z := by
  have h : C.tr a c z = C.tr b c z * C.tr a b z :=
    deriv_ht_comp a.1 b.1 c.1 (C.mem_chart hf a ha) (C.mem_chart hf b hb) (C.mem_chart hf c hc)
  have hcom : C.g b c z * ((C.tr a b z).re • (1 : Mx V) + (C.tr a b z).im • C.jm endo b z) =
      ((C.tr a b z).re • (1 : Mx V) + (C.tr a b z).im • C.jm endo c z) * C.g b c z := by
    rw [Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
      C.jm_commute hf endo b c hb hc]
  unfold f01
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv, h, Complex.normSq_mul]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (C.g b c z), hcom, Matrix.mul_assoc,
    C.g_comp hf a b c ha hb hc, ← Matrix.mul_assoc,
    complex_mul (C.jm_sq hf endo sq c hc), Complex.mul_re, Complex.mul_im]

theorem tr_symm (a b : C.pts) {y : PlaneCoord} (hy : y ∈ (C.e a).target) :
    C.tr a b ((C.e a).symm y) = deriv (ht a.1 b.1) (plane.symm y) := by
  unfold tr
  rw [C.chart_symm_eq a y hy]

theorem f01_contDiffOn (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,V) ∞ f) (endo : X → V →L[ℝ] V)
    (sm : ContMDiff 𝓘(ℝ,V).tangent 𝓘(ℝ,V).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ,V) X => (⟨v.1, endo v.1 v.2⟩ : TangentBundle 𝓘(ℝ,V) X)))
    (a b : C.pts) :
    ContDiffOn ℝ ∞ (fun y i j => C.f01 endo a b ((C.e a).symm y) i j) (C.ov a b) := by
  haveI : IsManifold 𝓘(ℂ,ℂ) ω Γ.N := Γ.surface.analytic
  have hd : ContDiffOn ℝ ∞ (fun y => deriv (ht a.1 b.1) (plane.symm y)) (C.ov a b) := by
    let D := (chartAt ℂ a.1).target ∩ (chartAt ℂ a.1).symm ⁻¹' (chartAt ℂ b.1).source
    have h1 : ContDiffOn ℂ ∞ (deriv (ht a.1 b.1)) D :=
      (ht_contDiffOn a.1 b.1).deriv_of_isOpen (isOpen_ht_domain a.1 b.1) le_top
    exact (h1.restrict_scalars ℝ).comp plane.symm.contDiff.contDiffOn
      fun y hy => C.ov_domain hf.continuous hy
  have hre : ContDiffOn ℝ ∞ (fun y => (deriv (ht a.1 b.1) (plane.symm y)).re) (C.ov a b) :=
    Complex.reCLM.contDiff.comp_contDiffOn hd
  have him : ContDiffOn ℝ ∞ (fun y => (deriv (ht a.1 b.1) (plane.symm y)).im) (C.ov a b) :=
    Complex.imCLM.contDiff.comp_contDiffOn hd
  have hJ : ContDiffOn ℝ ∞ (fun y i j => C.jm endo b ((C.e a).symm y) i j) (C.ov a b) :=
    C.jm_contDiffOn hf endo sm a b
  have hg : ContDiffOn ℝ ∞ (fun y i j => C.g a b ((C.e a).symm y) i j) (C.ov a b) :=
    (C.g_contDiffOn hf a a b).mono fun y hy => ⟨C.self_mem_ov hy.1, hy⟩
  have hnsq : ContDiffOn ℝ ∞
      (fun y => (Complex.normSq (deriv (ht a.1 b.1) (plane.symm y)))⁻¹) (C.ov a b) := by
    have hsq : ContDiffOn ℝ ∞
        (fun y => Complex.normSq (deriv (ht a.1 b.1) (plane.symm y))) (C.ov a b) :=
      ((hre.mul hre).add (him.mul him)).congr fun y _ => by simp [Complex.normSq_apply]
    refine hsq.inv fun y hy => ?_
    have hne : deriv (ht a.1 b.1) (plane.symm y) ≠ 0 := by
      have hz' : (C.e a).symm y ∈ (chartAt ℂ a.1).source :=
        C.mem_chart hf.continuous a ((C.e a).map_target hy.1)
      have hzb : (C.e a).symm y ∈ (chartAt ℂ b.1).source := C.mem_chart hf.continuous b hy.2
      have h1 := deriv_ht_comp a.1 b.1 a.1 hz' hzb hz'
      rw [deriv_ht_self a.1 hz', C.chart_symm_eq a y hy.1] at h1
      intro h0
      rw [h0, mul_zero] at h1
      exact one_ne_zero h1
    exact (Complex.normSq_pos.2 hne).ne'
  refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
  have hEntry : ContDiffOn ℝ ∞ (fun y =>
      (Complex.normSq (deriv (ht a.1 b.1) (plane.symm y)))⁻¹ *
        ∑ k, ((deriv (ht a.1 b.1) (plane.symm y)).re * (1 : Mx V) i k +
          (deriv (ht a.1 b.1) (plane.symm y)).im * C.jm endo b ((C.e a).symm y) i k) *
          C.g a b ((C.e a).symm y) k j) (C.ov a b) := by
    refine hnsq.mul (ContDiffOn.sum fun k _ => ?_)
    have hJk := (contDiffOn_pi.1 (contDiffOn_pi.1 hJ i) k)
    have hgk := (contDiffOn_pi.1 (contDiffOn_pi.1 hg k) j)
    exact ((hre.mul contDiffOn_const).add (him.mul hJk)).mul hgk
  refine hEntry.congr fun y hy => ?_
  simp only [f01, C.tr_symm a b hy.1, Matrix.smul_apply, Matrix.mul_apply, Matrix.add_apply,
    smul_eq_mul]

def forms (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,V) ∞ f) (endo : X → V →L[ℝ] V)
    (sq : ∀ x v, endo x (endo x v) = -v)
    (sm : ContMDiff 𝓘(ℝ,V).tangent 𝓘(ℝ,V).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ,V) X => (⟨v.1, endo v.1 v.2⟩ : TangentBundle 𝓘(ℝ,V) X))) :
    BundleCocycle (C.system hf.continuous) (Fin (Module.finrank ℝ V)) where
  trans := C.f01 endo
  trans_self a _ hz := C.f01_self hf.continuous endo a hz
  trans_comp a b c _ ha hb hc := C.f01_comp hf.continuous endo sq a b c ha hb hc
  contDiffOn_trans a b := (C.f01_contDiffOn hf endo sm a b).of_le (by exact_mod_cast le_top)

theorem zeroOne (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,V) ∞ f) (endo : X → V →L[ℝ] V)
    (sq : ∀ x v, endo x (endo x v) = -v)
    (sm : ContMDiff 𝓘(ℝ,V).tangent 𝓘(ℝ,V).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ,V) X => (⟨v.1, endo v.1 v.2⟩ : TangentBundle 𝓘(ℝ,V) X))) :
    IsZeroOneCocycle (C.system hf.continuous) (C.cocycle hf) (C.complex hf endo sq sm)
      (C.forms hf endo sq sm) := by
  intro a b y hy
  have hy' : y ∈ C.ov a b := hy
  have h0 : plane.symm (planeDir 0) = 1 := by
    rw [plane_symm_apply]; simp [planeDir]
  have e : (C.system hf.continuous).change a b = chg (C.e a) (C.e b) := rfl
  have hw : fderiv ℝ ((C.system hf.continuous).change a b) y (planeDir 0) =
      plane (C.tr a b ((C.e a).symm y)) := by
    rw [e, C.fderiv_chg hf.continuous a b hy', h0, mul_one, C.tr_symm a b hy'.1]
  have hre : plane (C.tr a b ((C.e a).symm y)) 0 = (C.tr a b ((C.e a).symm y)).re := by
    simp [plane_apply]
  have him : plane (C.tr a b ((C.e a).symm y)) 1 = (C.tr a b ((C.e a).symm y)).im := by
    simp [plane_apply]
  have hJ : (C.complex hf endo sq sm).J b ((C.system hf.continuous).change a b y) =
      C.jm endo b ((C.e a).symm y) := by
    show C.jm endo b ((C.e b).symm (C.e b ((C.e a).symm y))) = _
    exact congrArg (C.jm endo b) ((C.e b).left_inv hy'.2)
  rw [hw, hre, him, hJ]
  show _ * C.f01 endo a b ((C.e a).symm y) = C.g a b ((C.e a).symm y)
  set z := (C.e a).symm y with hz
  have hzb : z ∈ (C.e b).source := hy'.2
  have hne : Complex.normSq (C.tr a b z) ≠ 0 := by
    have hza : z ∈ (chartAt ℂ a.1).source :=
      C.mem_chart hf.continuous a ((C.e a).map_target hy'.1)
    have h1 := deriv_ht_comp a.1 b.1 a.1 hza (C.mem_chart hf.continuous b hzb) hza
    rw [deriv_ht_self a.1 hza] at h1
    refine (Complex.normSq_pos.2 fun h => ?_).ne'
    rw [show deriv (ht a.1 b.1) (chartAt ℂ a.1 z) = 0 from h, mul_zero] at h1
    exact one_ne_zero h1
  have hsub : (C.tr a b z).re • (1 : Mx V) - (C.tr a b z).im • C.jm endo b z =
      (C.tr a b z).re • (1 : Mx V) + (-(C.tr a b z).im) • C.jm endo b z := by
    rw [neg_smul, sub_eq_add_neg]
  unfold f01
  rw [hsub, Matrix.mul_smul, ← Matrix.mul_assoc,
    complex_mul (C.jm_sq hf.continuous endo sq b hzb)]
  have h1 : (C.tr a b z).re * (C.tr a b z).re - -(C.tr a b z).im * (C.tr a b z).im =
      Complex.normSq (C.tr a b z) := by
    rw [Complex.normSq_apply]; ring
  have h2 : (C.tr a b z).re * (C.tr a b z).im + -(C.tr a b z).im * (C.tr a b z).re = 0 := by ring
  rw [h1, h2, zero_smul, add_zero, Matrix.smul_mul, Matrix.one_mul, smul_smul,
    inv_mul_cancel₀ hne, one_smul]

/-! #### The pullback frames -/

/-- The frame of `u^*TX` over the chart `a` (arbitrary outside the chart). -/
def frame (a : C.pts) (z : Γ.N) : (Fin (Module.finrank ℝ V) → ℝ) ≃L[ℝ] V :=
  open Classical in
  if h : f z ∈ (chartAt V (f a.1)).source then
    (fr V).symm.trans (ContinuousLinearEquiv.equivOfInverse (cc (V := V) (f a.1) (f z) (f z))
      (cc (V := V) (f z) (f a.1) (f z))
      (fun v => by rw [cc_comp h (mem_chart_source V (f z)) h, cc_self h])
      (fun v => by
        rw [cc_comp (mem_chart_source V (f z)) h (mem_chart_source V (f z)),
          cc_self (mem_chart_source V (f z))]))
  else (fr V).symm

theorem frame_apply (a : C.pts) {z : Γ.N} (h : f z ∈ (chartAt V (f a.1)).source)
    (v : Fin (Module.finrank ℝ V) → ℝ) :
    C.frame a z v = cc (V := V) (f a.1) (f z) (f z) ((fr V).symm v) := by
  unfold frame
  rw [dif_pos h]
  rfl

end ConnectionForms
end FrameCover

/-- Pullback of `TX` to the normalization as a `CompactNormalizedBundle` with
`PullbackGeometry` and smooth complex-linear frames. -/
theorem exists_pullbackBundle {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace V X] {M : ClosedSymplectic V X} (J : TameJ M)
    (Γ : NodalCurve) (u : Γ.C → X) (hu : Γ.IsSmooth 𝓘(ℝ,V) u) :
    letI := J.ac.manifold
    letI := J.ac.finite
    ∃ (A : Type) (_ : Fintype A)
      (B : CompactNormalizedBundle Γ.N A (Fin (Module.finrank ℝ V)))
      (e : ∀ (_ : A) (z : Γ.N),
        (Fin (Module.finrank ℝ V) → ℝ) ≃L[ℝ] TangentSpace 𝓘(ℝ,V) (u (Γ.ν z)))
      (center : A → X) (basePt : A → Γ.N),
      NodalIndex.PullbackGeometry J Γ u B ∧
      B.F.IsSmooth ∧
      (∀ a : A, IsOpen (B.S.chart a).source ∧
        ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,PlaneCoord) ∞ (B.S.chart a) (B.S.chart a).source ∧
        ContMDiffOn 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) ∞ (B.S.chart a).symm (B.S.chart a).target) ∧
      (∀ a z, z ∈ (B.S.chart a).source →
        u (Γ.ν z) ∈ (chartAt V (center a)).source ∧
        ∀ v, e a z v = cc (V := V) (center a) (u (Γ.ν z)) (u (Γ.ν z)) ((fr V).symm v)) ∧
      (∀ a, (∀ z ∈ (B.S.chart a).source,
          z ∈ (chartAt ℂ (basePt a)).source ∧ B.S.chart a z = plane (chartAt ℂ (basePt a) z)) ∧
        ∀ y ∈ (B.S.chart a).target,
          plane.symm y ∈ (chartAt ℂ (basePt a)).target ∧
          (B.S.chart a).symm y = (chartAt ℂ (basePt a)).symm (plane.symm y)) ∧
      (∀ a (v : Fin (Module.finrank ℝ V) → ℝ), ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,V).tangent ∞
        (fun z : Γ.N => (⟨u (Γ.ν z), e a z v⟩ : TangentBundle 𝓘(ℝ,V) X))
        (B.S.chart a).source) ∧
      (∀ a b z, z ∈ (B.S.chart a).source → z ∈ (B.S.chart b).source →
        ∀ v, e b z (Matrix.mulVec (B.T.trans a b z) v) = e a z v) ∧
      ∀ a z, z ∈ (B.S.chart a).source → ∀ v,
        e a z (Matrix.mulVec (B.J.J a (B.S.chart a z)) v) = J.ac.endo (u (Γ.ν z)) (e a z v) := by
  letI := J.ac.manifold
  haveI := J.ac.finite
  have hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,V) ∞ (fun z => u (Γ.ν z)) := hu
  have sm : ContMDiff 𝓘(ℝ,V).tangent 𝓘(ℝ,V).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ,V) X =>
        (⟨v.1, J.ac.endo v.1 v.2⟩ : TangentBundle 𝓘(ℝ,V) X)) := J.smooth
  obtain ⟨C⟩ := exists_frameCover (V := V) Γ (fun z => u (Γ.ν z)) hf.continuous
  obtain ⟨ρ, hρ⟩ := C.exists_partition
  let B : CompactNormalizedBundle Γ.N C.pts (Fin (Module.finrank ℝ V)) :=
    { S := C.system hf.continuous
      hasOpenOverlaps := C.hasOpenOverlaps hf.continuous
      smoothAtlas := C.isSmoothAtlas hf.continuous
      holomorphicAtlas := C.isHolomorphicAtlas hf.continuous
      separatedAtlas := C.isSeparatedAtlas hf.continuous
      T := C.cocycle hf
      smoothT := C.cocycle_smooth hf
      J := C.complex hf J.ac.endo J.ac.sq sm
      Γ := C.connection hf ρ hρ
      smoothΓ := C.connection_smooth hf ρ hρ
      F := C.forms hf J.ac.endo J.ac.sq sm
      zeroOne := C.zeroOne hf J.ac.endo J.ac.sq sm }
  have hholo : ∀ a : C.pts,
      IsOpen (B.S.chart a).source ∧
      ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω
        (fun z : Γ.N => ((B.S.chart a z 0 : ℝ) : ℂ) +
          ((B.S.chart a z 1 : ℝ) : ℂ) * Complex.I) (B.S.chart a).source ∧
      ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω
        (fun w : ℂ => (B.S.chart a).symm ![w.re,w.im])
        {w : ℂ | ![w.re,w.im] ∈ (B.S.chart a).target} := by
    intro a
    refine ⟨(C.e a).open_source, ?_, ?_⟩
    · have h : ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (chartAt ℂ a.1) (C.e a).source :=
        (contMDiffOn_chart (I := 𝓘(ℂ,ℂ)) (x := a.1) (n := ω)).mono
          fun z hz => C.mem_chart hf.continuous a hz
      refine h.congr fun z _ => ?_
      show ((C.e a z 0 : ℝ) : ℂ) + ((C.e a z 1 : ℝ) : ℂ) * Complex.I = chartAt ℂ a.1 z
      exact (plane_symm_apply (C.e a z)).symm.trans (plane.symm_apply_apply (chartAt ℂ a.1 z))
    · have hsub : {w : ℂ | (![w.re,w.im] : PlaneCoord) ∈ (C.e a).target} ⊆
          (chartAt ℂ a.1).target := fun w hw => by
        have h := planeChart_target_subset _ _ (y := (![w.re,w.im] : PlaneCoord)) hw
        rwa [← plane_apply, plane.symm_apply_apply] at h
      refine ((contMDiffOn_chart_symm (I := 𝓘(ℂ,ℂ)) (x := a.1) (n := ω)).mono hsub).congr
        fun w _ => ?_
      show (chartAt ℂ a.1).symm (plane.symm (![w.re,w.im] : PlaneCoord)) = (chartAt ℂ a.1).symm w
      rw [← plane_apply, plane.symm_apply_apply]
  have hsm_e : ∀ a (v : Fin (Module.finrank ℝ V) → ℝ), ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,V).tangent ∞
      (fun z : Γ.N => (⟨u (Γ.ν z), C.frame a z v⟩ : TangentBundle 𝓘(ℝ,V) X))
      (B.S.chart a).source := by
    intro a v
    let t := trivializationAt V (TangentSpace 𝓘(ℝ,V) : X → Type _) (u (Γ.ν a.1))
    have h : ContMDiffOn 𝓘(ℝ,ℂ) (𝓘(ℝ,V).prod 𝓘(ℝ,V)) ∞
        (fun z => t.toPartialHomeomorph.symm (u (Γ.ν z), (fr V).symm v)) (C.e a).source :=
      ((trivializationAt V (TangentSpace 𝓘(ℝ,V) : X → Type _)
          (u (Γ.ν a.1))).contMDiffOn_symm (n := ∞) (IB := 𝓘(ℝ,V))).comp
        (hf.prod_mk contMDiff_const).contMDiffOn
        fun z hz => t.mem_target.2 (C.mem_target_chart hf.continuous a hz)
    refine h.congr fun z hz => ?_
    have hm := C.mem_target_chart hf.continuous a hz
    have htr : t.toPartialHomeomorph.symm (u (Γ.ν z), (fr V).symm v) =
        (⟨u (Γ.ν z), cc (V := V) (u (Γ.ν a.1)) (u (Γ.ν z)) (u (Γ.ν z)) ((fr V).symm v)⟩ :
          TangentBundle 𝓘(ℝ,V) X) := triv_symm hm _
    rw [htr, C.frame_apply a hm]
  have htrans : ∀ a b z, z ∈ (B.S.chart a).source → z ∈ (B.S.chart b).source →
      ∀ v, C.frame b z (Matrix.mulVec (B.T.trans a b z) v) = C.frame a z v := by
    intro a b z ha hb v
    have hma := C.mem_target_chart hf.continuous a ha
    have hmb := C.mem_target_chart hf.continuous b hb
    show C.frame b z ((C.g a b z).mulVec v) = C.frame a z v
    rw [C.frame_apply b hmb, C.frame_apply a hma]
    unfold FrameCover.g gm
    rw [mat_mulVec, ContinuousLinearEquiv.symm_apply_apply,
      cc_comp hma hmb (mem_chart_source V _)]
  have hJ : ∀ a z, z ∈ (B.S.chart a).source → ∀ v,
      C.frame a z (Matrix.mulVec (B.J.J a (B.S.chart a z)) v) =
        J.ac.endo (u (Γ.ν z)) (C.frame a z v) := by
    intro a z ha v
    have hm := C.mem_target_chart hf.continuous a ha
    show C.frame a z ((C.jm J.ac.endo a ((C.e a).symm (C.e a z))).mulVec v) =
      J.ac.endo (u (Γ.ν z)) (C.frame a z v)
    rw [(C.e a).left_inv ha, C.frame_apply a hm, C.frame_apply a hm]
    unfold FrameCover.jm
    rw [mat_mulVec, ContinuousLinearEquiv.symm_apply_apply]
    exact cc_jl J.ac.endo hm _
  refine ⟨C.pts, inferInstance, B, fun a z => C.frame a z,
    fun a => u (Γ.ν a.1), fun a => a.1,
    ⟨hholo, fun a z => C.frame a z, fun a v => (hsm_e a v).continuousOn, htrans, hJ⟩,
    fun m a b => (C.f01_contDiffOn hf J.ac.endo sm a b).of_le (by exact_mod_cast le_top),
    fun a => ⟨(C.e a).open_source, ?_, C.symm_contMDiffOn a⟩,
    fun a z hz => ⟨C.mem_target_chart hf.continuous a hz,
      fun v => C.frame_apply a (C.mem_target_chart hf.continuous a hz) v⟩,
    fun a => ⟨fun z hz => ⟨C.mem_chart hf.continuous a hz, rfl⟩,
      fun y hy => ⟨planeChart_target_subset _ _ hy, rfl⟩⟩,
    hsm_e, htrans, hJ⟩
  haveI : IsManifold 𝓘(ℝ,ℂ) ∞ Γ.N := Γ.surface.smooth
  have h1 : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (chartAt ℂ a.1) (C.e a).source :=
    (contMDiffOn_chart (I := 𝓘(ℝ,ℂ)) (x := a.1) (n := ∞)).mono
      fun z hz => C.mem_chart hf.continuous a hz
  exact plane.contDiff.contMDiff.comp_contMDiffOn h1

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex
end
