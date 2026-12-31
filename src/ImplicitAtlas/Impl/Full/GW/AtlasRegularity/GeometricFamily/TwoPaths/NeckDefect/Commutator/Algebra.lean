import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Commutator.Transport

/-!
# Pointwise Matrix Commutator Identity (Pardon B.7.3–4)

Defines the commutator matrices `M_mat` and `K_mat` and proves the exact pointwise identity
`g.neckForm p (w.form p ((w.f p).D (w.forward p ξ) - η)) j true y = expansion (p.1 j) M K f v y`
on `interior (p.1 j)` whenever `(w.f 0).D ξ = w.back p η`.
-/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyNeck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open Set Topology Filter AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Commutator

set_option maxHeartbeats 800000

variable {I : Context} {g : G I}

/-- Smooth cutoff `y ↦ g.blend.χ (4 * length a - y 1)` on `PlaneCoord`. -/
def rhoF (g : G I) (a : ℂ) (y : PlaneCoord) : ℝ :=
  rho g a (y 1)

theorem contDiff_rhoF (g : G I) (a : ℂ) : ContDiff ℝ ∞ (rhoF g a) :=
  (contDiff_rho g a).comp (ContinuousLinearMap.contDiff (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))

theorem fderiv_rhoF_eq_zero_of_not_mem (g : G I) (a : ℂ) {y : PlaneCoord}
    (hy : y 1 ∉ Icc (4 * length a - 1) (4 * length a)) :
    fderiv ℝ (rhoF g a) y = 0 := by
  have hlt_or_gt : y 1 < 4 * length a - 1 ∨ 4 * length a < y 1 := by
    by_contra h
    push_neg at h
    exact hy ⟨h.1, h.2⟩
  rcases hlt_or_gt with hlt | hgt
  · have hopen : IsOpen {z : PlaneCoord | z 1 < 4 * length a - 1} :=
      isOpen_lt (ContinuousLinearMap.continuous (EuclideanSpace.proj 1)) continuous_const
    have hev : rhoF g a =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
      filter_upwards [hopen.mem_nhds hlt] with z hz
      exact rho_eq_one_of_le g a hz.le
    rw [hev.fderiv_eq, fderiv_const_apply]
  · have hopen : IsOpen {z : PlaneCoord | 4 * length a < z 1} :=
      isOpen_lt continuous_const (ContinuousLinearMap.continuous (EuclideanSpace.proj 1))
    have hev : rhoF g a =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hgt] with z hz
      exact rho_eq_zero_of_ge g a hz.le
    rw [hev.fderiv_eq, fderiv_const_apply]

/-- Decaying matrix coefficient `M b y : Mat I` on branch `b` at point `y`. -/
def M_mat (g : G I) (R : Fin g.D.N → Coeff I) (p : g.D.P) (j : Fin g.D.N) (b : Bool)
    (y : PlaneCoord) : Mat I :=
  let a := p.1 j
  let x_p := position g p j b
  let x_0 := position g 0 j b
  let dT := fderiv ℝ (T g p j b) y
  rho g a (y 1) •
    ((symbolCLM g j).comp dT.flip +
      (R j (x_p y, fderiv ℝ x_p y)).comp (T g p j b y) -
      (Tform g p j b y).comp (R j (x_0 y, fderiv ℝ x_0 y)))

/-- Cutoff-derivative matrix `K b y : Mat I` on branch `b` at point `y`. -/
def K_mat (g : G I) (p : g.D.P) (j : Fin g.D.N) (_b : Bool) (y : PlaneCoord) : Mat I :=
  (symbolCLM g j).comp
    (ContinuousLinearMap.smulRightL ℝ PlaneCoord I.R (fderiv ℝ (rhoF g (p.1 j)) y))

theorem position_eq_zero_of_mid (ha : p.1 j ≠ 0) (b : Bool) {y : PlaneCoord}
    (h1 : length (p.1 j) < y 1) (h2 : y 1 ≤ 5 * length (p.1 j)) :
    position g p j b y = 0 := by
  unfold position G.flat
  simp only [ha, ↓reduceIte]
  exact pregluedBubbleMap_eq_center (q := (y 1, y 0)) h1 h2

theorem fderiv_position_eq_zero_of_mid (ha : p.1 j ≠ 0) (b : Bool) {y : PlaneCoord}
    (h1 : length (p.1 j) < y 1) (h2 : y 1 < 5 * length (p.1 j)) :
    fderiv ℝ (position g p j b) y = 0 := by
  have hopen : IsOpen {z : PlaneCoord | length (p.1 j) < z 1 ∧ z 1 < 5 * length (p.1 j)} :=
    (isOpen_lt continuous_const (ContinuousLinearMap.continuous (EuclideanSpace.proj 1))).inter
      (isOpen_lt (ContinuousLinearMap.continuous (EuclideanSpace.proj 1)) continuous_const)
  have hev : position g p j b =ᶠ[𝓝 y] fun _ => (0 : I.V) := by
    filter_upwards [hopen.mem_nhds ⟨h1, h2⟩] with z hz
    exact position_eq_zero_of_mid ha b hz.1 hz.2.le
  rw [hev.fderiv_eq, fderiv_const_apply]

/-- Derivative of one branch term `z ↦ rhoF g a z • (T g p j b z (f z) - v)` at `z ∈ (0, 5S)`. -/
private theorem hasFDerivAt_branch_term (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (ha : p.1 j ≠ 0) (b : Bool)
    {f : PlaneCoord → I.R} (v : I.R) {z : PlaneCoord}
    (hz0 : 0 < z 1) (hz5 : z 1 < 5 * length (p.1 j)) (hf : DifferentiableAt ℝ f z) :
    HasFDerivAt (fun w => rhoF g (p.1 j) w • (T g p j b w (f w) - v))
      ((fderiv ℝ (rhoF g (p.1 j)) z).smulRight (f z - v) +
        rho g (p.1 j) (z 1) • ((fderiv ℝ (T g p j b) z).flip (f z) +
          (T g p j b z).comp (fderiv ℝ f z))) z := by
  have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hopen : IsOpen {w : PlaneCoord | 0 < w 1 ∧ w 1 < 5 * length (p.1 j)} :=
    (isOpen_lt continuous_const (ContinuousLinearMap.continuous (EuclideanSpace.proj 1))).inter
      (isOpen_lt (ContinuousLinearMap.continuous (EuclideanSpace.proj 1)) continuous_const)
  have hT_diff : DifferentiableAt ℝ (T g p j b) z :=
    ((contDiffOn_T_pos hg hp j ha b).contDiffAt (hopen.mem_nhds ⟨hz0, hz5⟩)).differentiableAt
      (by exact_mod_cast le_top)
  have hTf : HasFDerivAt (fun w => T g p j b w (f w) - v)
      ((fderiv ℝ (T g p j b) z).flip (f z) + (T g p j b z).comp (fderiv ℝ f z)) z := by
    have h1 := hT_diff.hasFDerivAt.clm_apply hf.hasFDerivAt
    simpa [add_comm] using h1.sub_const v
  have hrho : HasFDerivAt (rhoF g (p.1 j)) (fderiv ℝ (rhoF g (p.1 j)) z) z :=
    (contDiff_rhoF g (p.1 j)).differentiable (by exact_mod_cast le_top) z |>.hasFDerivAt
  have hsmul := hrho.smul hTf
  have hfirst : (fderiv ℝ (rhoF g (p.1 j)) z).smulRight (T g p j b z (f z) - v) =
      (fderiv ℝ (rhoF g (p.1 j)) z).smulRight (f z - v) := by
    by_cases hmem : z 1 ∈ Icc (4 * length (p.1 j) - 1) (4 * length (p.1 j))
    · rw [T_eq_id_of_mid hg hp j ha b (by linarith [hmem.1]) (by linarith [hmem.2]),
        ContinuousLinearMap.id_apply]
    · rw [fderiv_rhoF_eq_zero_of_not_mem g (p.1 j) hmem]
      ext w; simp
  simpa only [rhoF, hfirst, add_comm] using hsmul

/-- Pointwise commutator identity on the region `0 < y 1 < 5 * length (p.1 j) - 1` for either branch `b`. -/
theorem commutator_identity_branch (hg : g.Good) {w : W g} {R : Fin g.D.N → Coeff I}
    {p : g.D.P} (hp : p ∈ g.D.Ω) (hsp : w.SpacesAt p)
    {ξ : (w.f 0).X} {η : (w.f p).H}
    (hins : w.Insert p false ξ (w.forward p ξ))
    (hret : w.Return p η)
    (heq : (w.f 0).D ξ = w.back p η)
    (j : Fin g.D.N) (ha : p.1 j ≠ 0)
    (hR0 : R j 0 = 0)
    (hform_p : ∀ b, ∀ z ∈ interior (p.1 j),
      DifferentiableAt ℝ (g.neckField p (w.fld p (w.forward p ξ)) j b) z ∧
      g.neckForm p (w.form p ((w.f p).D (w.forward p ξ))) j b z =
        symbol g j (fderiv ℝ (g.neckField p (w.fld p (w.forward p ξ)) j b) z) +
          R j (position g p j b z, fderiv ℝ (position g p j b) z)
            (g.neckField p (w.fld p (w.forward p ξ)) j b z))
    (hform_0 : ∀ b, ∀ z ∈ interior ((0 : g.D.P).1 j),
      DifferentiableAt ℝ (g.neckField 0 (w.fld 0 ξ) j b) z ∧
      g.neckForm 0 (w.form 0 ((w.f 0).D ξ)) j b z =
        symbol g j (fderiv ℝ (g.neckField 0 (w.fld 0 ξ) j b) z) +
          R j (position g 0 j b z, fderiv ℝ (position g 0 j b) z)
            (g.neckField 0 (w.fld 0 ξ) j b z))
    (b : Bool) {y : PlaneCoord} (hy : y ∈ interior (p.1 j))
    (hy5 : y 1 < 5 * length (p.1 j) - 1) :
    let a := p.1 j
    let f := g.neckField 0 (w.fld 0 ξ) j
    let v := g.nodeFrame j (w.fld 0 ξ (g.c.pair 0 j 0))
    let M := M_mat g R p j
    let K := K_mat g p j
    g.neckForm p (w.form p ((w.f p).D (w.forward p ξ) - η)) j b y =
      (M b y (f b y) + K b y (f b y - v)) -
      (M (!b) (seam a y) (f (!b) (seam a y)) + K (!b) (seam a y) (f (!b) (seam a y) - v)) := by
  set a := p.1 j
  set S' := length a
  set f := g.neckField 0 (w.fld 0 ξ) j
  set v := g.nodeFrame j (w.fld 0 ξ (g.c.pair 0 j 0))
  set fp := g.neckField p (w.fld p (w.forward p ξ)) j b
  set z := seam a y
  have hS : 4 < S' := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hz : z ∈ interior a := seam_mem_interior ha hy
  have hy0_int : y ∈ interior ((0 : g.D.P).1 j) := ⟨hy.1, Or.inl rfl⟩
  have hz0_int : z ∈ interior ((0 : g.D.P).1 j) := ⟨hz.1, Or.inl rfl⟩
  have hfp_eq : fp =ᶠ[𝓝 y] fun w =>
      v + rhoF g a w • (T g p j b w (f b w) - v) +
        rhoF g a (seam a w) • (T g p j (!b) (seam a w) (f (!b) (seam a w)) - v) := by
    have hopen : IsOpen (AtlasFamilyNeck.interior a) := by
      unfold AtlasFamilyNeck.interior
      refine (isOpen_lt continuous_const (ContinuousLinearMap.continuous (EuclideanSpace.proj 1))).inter ?_
      simp only [ha, false_or]
      exact isOpen_lt (ContinuousLinearMap.continuous (EuclideanSpace.proj 1)) continuous_const
    filter_upwards [hopen.mem_nhds hy] with w hw
    exact neckField_forward_eq hg hp hins j ha b hw
  -- Derivative of left term
  have hL_deriv := hasFDerivAt_branch_term hg hp j ha b v hy.1 (by linarith) (hform_0 b y hy0_int).1
  -- Derivative of right term (split on `y 1 ≤ S' + 1` vs `S' + 1 < y 1`)
  have hR_deriv : HasFDerivAt
      (fun w => rhoF g a (seam a w) • (T g p j (!b) (seam a w) (f (!b) (seam a w)) - v))
      (-((fderiv ℝ (rhoF g a) z).smulRight (f (!b) z - v) +
        rho g a (z 1) • ((fderiv ℝ (T g p j (!b)) z).flip (f (!b) z) +
          (T g p j (!b) z).comp (fderiv ℝ (f (!b)) z)))) y := by
    by_cases hlow : y 1 ≤ S' + 1
    · have hopen : IsOpen {w : PlaneCoord | w 1 < 2 * S'} :=
        isOpen_lt (ContinuousLinearMap.continuous (EuclideanSpace.proj 1)) continuous_const
      have hev : (fun w => rhoF g a (seam a w) •
          (T g p j (!b) (seam a w) (f (!b) (seam a w)) - v)) =ᶠ[𝓝 y] fun _ => (0 : I.R) := by
        filter_upwards [hopen.mem_nhds (by linarith : y 1 < 2 * S')] with w hw
        have hrho0 : rhoF g a (seam a w) = 0 := by
          unfold rhoF; rw [seam_apply_one]; exact rho_eq_zero_of_ge g a (by linarith)
        rw [hrho0, zero_smul]
      have hz_gt : 4 * S' < z 1 := by simp only [z, seam_apply_one]; linarith
      have hrho_z : rho g a (z 1) = 0 := rho_eq_zero_of_ge g a hz_gt.le
      have hdrho_z : fderiv ℝ (rhoF g a) z = 0 :=
        fderiv_rhoF_eq_zero_of_not_mem g a (fun h => not_lt.mpr h.2 hz_gt)
      have hzero : -((0 : PlaneCoord →L[ℝ] ℝ).smulRight (f (!b) z - v) +
          (0 : ℝ) • ((fderiv ℝ (T g p j (!b)) z).flip (f (!b) z) +
            (T g p j (!b) z).comp (fderiv ℝ (f (!b)) z))) = 0 := by
        ext w; simp
      rw [hrho_z, hdrho_z, hzero]
      exact (hasFDerivAt_const (0 : I.R) y).congr_of_eventuallyEq hev
    · push_neg at hlow
      have hz5 : z 1 < 5 * S' := by simp only [z, seam_apply_one]; linarith
      have hbase := hasFDerivAt_branch_term hg hp j ha (!b) v hz.1 hz5 (hform_0 (!b) z hz0_int).1
      have hcomp := hbase.comp y (hasFDerivAt_seam a y)
      simpa [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id] using hcomp
  have hfp_deriv : fderiv ℝ fp y =
      ((fderiv ℝ (rhoF g a) y).smulRight (f b y - v) +
        rho g a (y 1) • ((fderiv ℝ (T g p j b) y).flip (f b y) +
          (T g p j b y).comp (fderiv ℝ (f b) y))) -
      ((fderiv ℝ (rhoF g a) z).smulRight (f (!b) z - v) +
        rho g a (z 1) • ((fderiv ℝ (T g p j (!b)) z).flip (f (!b) z) +
          (T g p j (!b) z).comp (fderiv ℝ (f (!b)) z))) := by
    have hsum := ((hasFDerivAt_const v y).add hL_deriv).add hR_deriv
    have hfp' := hsum.congr_of_eventuallyEq hfp_eq
    simpa [sub_eq_add_neg] using hfp'.fderiv
  -- Compute the `R_p` term on `0 < y 1 < 5 * S' - 1`
  have hRp_eq : R j (position g p j b y, fderiv ℝ (position g p j b) y) (fp y) =
      rho g a (y 1) • R j (position g p j b y, fderiv ℝ (position g p j b) y) (T g p j b y (f b y)) -
      rho g a (z 1) • R j (position g p j (!b) z, fderiv ℝ (position g p j (!b)) z)
        (T g p j (!b) z (f (!b) z)) := by
    by_cases h1 : y 1 ≤ S' + 1
    · have hrho_y : rho g a (y 1) = 1 := rho_eq_one_of_le g a (by linarith)
      have hrho_z : rho g a (z 1) = 0 := by
        rw [show z 1 = 6 * S' - y 1 from seam_apply_one a y]
        exact rho_eq_zero_of_ge g a (by linarith)
      have hfp_y : fp y = T g p j b y (f b y) := by
        dsimp only [fp]
        rw [neckField_forward_eq hg hp hins j ha b hy]
        dsimp only
        rw [hrho_y, show rho g a (6 * S' - y 1) = 0 from by
          simpa [z, seam_apply_one] using hrho_z]
        simp; rfl
      rw [hfp_y, hrho_y, hrho_z, one_smul, zero_smul, sub_zero]
    · push_neg at h1
      have hpos_y : position g p j b y = 0 := position_eq_zero_of_mid ha b (by linarith) (by linarith)
      have hdf_y : fderiv ℝ (position g p j b) y = 0 :=
        fderiv_position_eq_zero_of_mid ha b (by linarith) (by linarith)
      have hpos_z : position g p j (!b) z = 0 := by
        refine position_eq_zero_of_mid ha (!b) ?_ ?_ <;> (simp only [z, seam_apply_one]; linarith)
      have hdf_z : fderiv ℝ (position g p j (!b)) z = 0 := by
        refine fderiv_position_eq_zero_of_mid ha (!b) ?_ ?_ <;> (simp only [z, seam_apply_one]; linarith)
      have h0pair : ((0 : I.V), (0 : PlaneCoord →L[ℝ] I.V)) = 0 := rfl
      rw [hpos_y, hdf_y, hpos_z, hdf_z, h0pair, hR0]
      simp
  -- Assemble the commutator difference
  have hsub_form : g.neckForm p (w.form p ((w.f p).D (w.forward p ξ) - η)) j b y =
      g.neckForm p (w.form p ((w.f p).D (w.forward p ξ))) j b y -
        g.neckForm p (w.form p η) j b y := by
    ext i
    simp only [G.neckForm, G.anchored, map_sub, Pi.sub_apply]
  rw [hsub_form, (hform_p b y hy).2, hRp_eq, neckForm_eta_eq hg hp hsp heq hret j ha b hy,
    (hform_0 b y hy0_int).2, (hform_0 (!b) z hz0_int).2, ← seam_apply_one a y]
  change symbolCLM g j (fderiv ℝ fp y) + _ - _ = _
  rw [hfp_deriv, map_sub, map_add, map_add, map_smul, map_smul, map_add, map_add]
  simp only [symbolCLM_apply]
  rw [symbol_comp_T hg hp j ha b hy, symbol_comp_T hg hp j ha (!b) hz]
  have hsmulR : ∀ (L : PlaneCoord →L[ℝ] ℝ) (w : I.R),
      ContinuousLinearMap.smulRightL ℝ PlaneCoord I.R L w = L.smulRight w := fun _ _ => rfl
  ext i
  simp only [M_mat, K_mat, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    hsmulR, symbolCLM_apply,
    map_add, smul_add, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Main pointwise commutator identity on `interior (p.1 j)` for `b = true`. -/
theorem commutator_identity (hg : g.Good) {w : W g} {R : Fin g.D.N → Coeff I}
    {p : g.D.P} (hp : p ∈ g.D.Ω) (hsp : w.SpacesAt p)
    {ξ : (w.f 0).X} {η : (w.f p).H}
    (hins : w.Insert p false ξ (w.forward p ξ))
    (hret : w.Return p η)
    (heq : (w.f 0).D ξ = w.back p η)
    (j : Fin g.D.N) (ha : p.1 j ≠ 0)
    (hR0 : R j 0 = 0)
    (hform_p : ∀ b, ∀ z ∈ interior (p.1 j),
      DifferentiableAt ℝ (g.neckField p (w.fld p (w.forward p ξ)) j b) z ∧
      g.neckForm p (w.form p ((w.f p).D (w.forward p ξ))) j b z =
        symbol g j (fderiv ℝ (g.neckField p (w.fld p (w.forward p ξ)) j b) z) +
          R j (position g p j b z, fderiv ℝ (position g p j b) z)
            (g.neckField p (w.fld p (w.forward p ξ)) j b z))
    (hform_0 : ∀ b, ∀ z ∈ interior ((0 : g.D.P).1 j),
      DifferentiableAt ℝ (g.neckField 0 (w.fld 0 ξ) j b) z ∧
      g.neckForm 0 (w.form 0 ((w.f 0).D ξ)) j b z =
        symbol g j (fderiv ℝ (g.neckField 0 (w.fld 0 ξ) j b) z) +
          R j (position g 0 j b z, fderiv ℝ (position g 0 j b) z)
            (g.neckField 0 (w.fld 0 ξ) j b z))
    {y : PlaneCoord} (hy : y ∈ interior (p.1 j)) :
    g.neckForm p (w.form p ((w.f p).D (w.forward p ξ) - η)) j true y =
      expansion (p.1 j) (M_mat g R p j) (K_mat g p j) (g.neckField 0 (w.fld 0 ξ) j)
        (g.nodeFrame j (w.fld 0 ξ (g.c.pair 0 j 0))) y := by
  have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  by_cases h5 : y 1 < 5 * length (p.1 j) - 1
  · exact commutator_identity_branch hg hp hsp hins hret heq j ha hR0 hform_p hform_0 true hy h5
  · push_neg at h5
    have hlt : y 1 < 6 * length (p.1 j) := hy.2.resolve_left ha
    have hz : seam (p.1 j) y ∈ interior (p.1 j) := seam_mem_interior ha hy
    have hz5 : seam (p.1 j) y 1 < 5 * length (p.1 j) - 1 := by
      rw [seam_apply_one]; linarith
    have hseam := neckForm_seam hg hp (hsp.2.2.2.1 ((w.f p).D (w.forward p ξ) - η)) j ha true hy
    have hbr := commutator_identity_branch hg hp hsp hins hret heq j ha hR0 hform_p hform_0
      false hz hz5
    simp only [Bool.not_true] at hseam
    simp only [Bool.not_false, seam_seam] at hbr
    rw [hseam, hbr]
    ext i
    simp only [expansion, Pi.sub_apply, Pi.neg_apply]
    ring

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Commutator
