import ImplicitAtlas.Specs.Full.GW.AtlasFamilyNeck
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.SmoothCoeff

/-!
# Parallel Transport, Seam Pullback, and Algebraic Building Blocks (Pardon B.7.3–4)

Defines the continuous linear parallel-transport operators `T` (on `I.R`) and `Tform`
(on `Values I`), proves `J`-commutation (`symbol_comp_T`), identity regions (`y 1 < S - 1`
and `S < y 1 ≤ 5 * S`), smoothness on `{0 < y 1 < 5 * S}`, the seam pullback identity for
`neckForm`, and the algebraic formulas for `w.forward` (`W.Insert false`) and `w.back` (`W.Return`).
-/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyNeck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open Set Topology Filter AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Commutator

variable {I : Context} {g : G I}

/-! ### Continuous linear operators `T`, `Tform`, `symbolCLM`, and cutoff `rho` -/
/-- Smooth cutoff `ρ(s) = g.blend.χ (4 * length a - s)` used by `w.forward` (`blendEarly = false`). -/
def rho (g : G I) (a : ℂ) (s : ℝ) : ℝ :=
  g.blend.χ (4 * length a - s)

theorem contDiff_rho (g : G I) (a : ℂ) : ContDiff ℝ ∞ (rho g a) :=
  g.blend.smooth.comp (contDiff_const.sub contDiff_id)

theorem rho_eq_one_of_le (g : G I) (a : ℂ) {s : ℝ} (hs : s ≤ 4 * length a - 1) :
    rho g a s = 1 :=
  g.blend.one_of_one_le _ (by linarith)

theorem rho_eq_zero_of_ge (g : G I) (a : ℂ) {s : ℝ} (hs : 4 * length a ≤ s) :
    rho g a s = 0 :=
  g.blend.zero_of_nonpos _ (by linarith)

theorem rho_mul_cut (g : G I) {a : ℂ} (hS : 4 < length a) (s : ℝ) :
    rho g a s * g.cut.b (s - 3 * length a) = g.cut.b (s - 3 * length a) := by
  by_cases h : s ≤ 3 * length a + 1
  · rw [rho_eq_one_of_le g a (by linarith), one_mul]
  · push_neg at h
    rw [g.cut.right _ (by linarith), mul_zero]

/-- Continuous linear map version of `transportSide g p j b y : I.R →L[ℝ] I.R`. -/
def T (g : G I) (p : g.D.P) (j : Fin g.D.N) (b : Bool) (y : PlaneCoord) : I.R →L[ℝ] I.R :=
  LinearMap.toContinuousLinearMap (transportSide g p j b y)

/-- Componentwise action of `A : I.R →L[ℝ] I.R` on `Values I = (Fin 2 × UnitFrame) → ℝ`. -/
def formMap (A : I.R →L[ℝ] I.R) : Values I →L[ℝ] Values I :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h i => A (fun r => h (i.1, r)) i.2
      map_add' := fun h₁ h₂ => by
        ext i; change A ((fun r => h₁ (i.1, r)) + (fun r => h₂ (i.1, r))) i.2 = _
        rw [map_add]; rfl
      map_smul' := fun c h => by
        ext i; change A (c • (fun r => h (i.1, r))) i.2 = _
        rw [map_smul]; rfl }

/-- Continuous linear operator sending `A : I.R →L[ℝ] I.R` to `formMap A : Values I →L[ℝ] Values I`. -/
def formMapCLM (I : Context) : (I.R →L[ℝ] I.R) →L[ℝ] (Values I →L[ℝ] Values I) :=
  LinearMap.toContinuousLinearMap
    { toFun := formMap
      map_add' := fun A B => by ext h i; rfl
      map_smul' := fun c A => by ext h i; rfl }

/-- Parallel transport acting on `Values I`. -/
def Tform (g : G I) (p : g.D.P) (j : Fin g.D.N) (b : Bool) (y : PlaneCoord) :
    Values I →L[ℝ] Values I :=
  formMap (T g p j b y)

/-- Fixed linear operator `symbol g j : (PlaneCoord →L[ℝ] I.R) →L[ℝ] Values I`. -/
def symbolCLM (g : G I) (j : Fin g.D.N) : (PlaneCoord →L[ℝ] I.R) →L[ℝ] Values I :=
  LinearMap.toContinuousLinearMap
    { toFun := symbol g j
      map_add' := fun L₁ L₂ => by
        ext i
        simp only [symbol, ContinuousLinearMap.add_apply, map_add, smul_add, Pi.add_apply]
        ring
      map_smul' := fun c L => by
        ext i
        simp only [symbol, ContinuousLinearMap.smul_apply, map_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        ring }

@[simp] theorem symbolCLM_apply (g : G I) (j : Fin g.D.N) (L : PlaneCoord →L[ℝ] I.R) :
    symbolCLM g j L = symbol g j L := rfl

/-! ### `J`-commutation and identity regions for `T` -/

theorem T_comm_nodeJ (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (ha : p.1 j ≠ 0) (b : Bool) {y : PlaneCoord} (hy : y ∈ interior (p.1 j))
    (v : I.R) :
    T g p j b y (g.nodeFrame j (I.J.ac.endo (g.node j) ((g.nodeFrame j).symm v))) =
      g.nodeFrame j (I.J.ac.endo (g.node j) ((g.nodeFrame j).symm (T g p j b y v))) := by
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hval : valid (p.1 j) (y 1) := ⟨hy.1.le, hy.2.imp id le_of_lt⟩
  have hval0 : valid ((0 : g.D.P).1 j) (y 1) := ⟨hy.1.le, Or.inl rfl⟩
  have hup := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hval
  have hu0 := ((hg.2.2.2.2.1.2.2 0 hp0).2.2.2 j).2 b y hval0
  have hflat0 : g.flat 0 j b (y 1, y 0) = g.old j b (y 1, y 0) :=
    flat_eq_old_left (p := 0) (Or.inl rfl)
  have htgt1 : (g.node j, g.u 0 (g.c.endPt 0 j b y)) ∈ g.tube.target := by
    have hsrc : (⟨g.node j, g.old j b (y 1, y 0)⟩ : I.TX) ∈ g.tube.source := by
      simpa [hflat0] using hu0.2.1
    have := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, g.old j b (y 1, y 0)⟩ hsrc).1
    simpa [hu0.1, hflat0] using this
  have htgt2 : (g.u 0 (g.c.endPt 0 j b y), g.u p (g.c.endPt p j b y)) ∈ g.tube.target := hup.2.2
  have htgt3 : (g.u p (g.c.endPt p j b y), g.node j) ∈ g.tube.target := by
    have h1 := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, g.flat p j b (y 1, y 0)⟩ hup.2.1).1
    have h2 : (g.node j, g.u p (g.c.endPt p j b y)) ∈ g.tube.target := by simpa [hup.1] using h1
    exact (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ h2).1
  have hJ1 := fun u => ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt1).2.2.2 u).2
  have hJ2 := fun u => ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt2).2.2.2 u).2
  have hJ3 := fun u => ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt3).2.2.2 u).2
  simp only [T, LinearMap.coe_toContinuousLinearMap', transportSide,
    if_neg (not_le.mpr hy.1), LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]
  rw [hJ1, hJ2, hJ3]

theorem symbol_comp_T (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (ha : p.1 j ≠ 0) (b : Bool) {y : PlaneCoord} (hy : y ∈ interior (p.1 j))
    (L : PlaneCoord →L[ℝ] I.R) :
    symbol g j ((T g p j b y).comp L) = Tform g p j b y (symbol g j L) := by
  ext i
  simp only [Tform, formMap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, symbol, ContinuousLinearMap.comp_apply]
  have hcomm := T_comm_nodeJ hg hp j ha b hy
    (L (if i.1 = 0 then (-(2 * Real.pi)) • planeDir 1 else (2 * Real.pi)⁻¹ • planeDir 0))
  rw [← hcomm]
  have hlin : T g p j b y ((1 / 2 : ℝ) • (L (planeDir i.1) +
      g.nodeFrame j (I.J.ac.endo (g.node j) ((g.nodeFrame j).symm
        (L (if i.1 = 0 then (-(2 * Real.pi)) • planeDir 1
            else (2 * Real.pi)⁻¹ • planeDir 0)))))) =
      (1 / 2 : ℝ) • (T g p j b y (L (planeDir i.1)) +
        T g p j b y (g.nodeFrame j (I.J.ac.endo (g.node j) ((g.nodeFrame j).symm
          (L (if i.1 = 0 then (-(2 * Real.pi)) • planeDir 1
              else (2 * Real.pi)⁻¹ • planeDir 0)))))) := by
    rw [map_smul, map_add]
  exact congrFun hlin.symm i.2

theorem T_eq_id_of_lt_sub_one (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (ha : p.1 j ≠ 0) (b : Bool) {y : PlaneCoord}
    (hy0 : 0 < y 1) (hy1 : y 1 ≤ length (p.1 j) - 1) :
    T g p j b y = ContinuousLinearMap.id ℝ I.R := by
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hval : valid (p.1 j) (y 1) := ⟨hy0.le, Or.inr (by linarith)⟩
  have hval0 : valid ((0 : g.D.P).1 j) (y 1) := ⟨hy0.le, Or.inl rfl⟩
  have hup := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hval
  have hu0 := ((hg.2.2.2.2.1.2.2 0 hp0).2.2.2 j).2 b y hval0
  have hflat0 : g.flat 0 j b (y 1, y 0) = g.old j b (y 1, y 0) :=
    flat_eq_old_left (p := 0) (Or.inl rfl)
  have hflat : g.flat p j b (y 1, y 0) = g.old j b (y 1, y 0) :=
    flat_eq_old_left (Or.inr hy1)
  have hu_eq : g.u p (g.c.endPt p j b y) = g.u 0 (g.c.endPt 0 j b y) := by
    rw [hup.1, hu0.1, hflat, hflat0]
  have htgt : (g.node j, g.u 0 (g.c.endPt 0 j b y)) ∈ g.tube.target := by
    have hsrc : (⟨g.node j, g.old j b (y 1, y 0)⟩ : I.TX) ∈ g.tube.source := by
      simpa [hflat0] using hu0.2.1
    have := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, g.old j b (y 1, y 0)⟩ hsrc).1
    simpa [hu0.1, hflat0] using this
  have hpt_self : ∀ x v, g.tube.pt x x v = v := fun x v => (hg.2.2.2.1.2.2.2.2.2.1 x).2.2.2 v
  have hpt_inv : ∀ v, g.tube.pt (g.u 0 (g.c.endPt 0 j b y)) (g.node j)
      (g.tube.pt (g.node j) (g.u 0 (g.c.endPt 0 j b y)) v) = v :=
    fun v => ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt).2.2.2 v).1
  ext v r
  simp only [T, LinearMap.coe_toContinuousLinearMap', transportSide,
    if_neg (not_le.mpr hy0), LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ContinuousLinearMap.id_apply, hu_eq, hpt_self, hpt_inv, LinearEquiv.apply_symm_apply]

theorem T_eq_id_of_mid (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (ha : p.1 j ≠ 0) (b : Bool) {y : PlaneCoord}
    (h1 : length (p.1 j) < y 1) (h2 : y 1 ≤ 5 * length (p.1 j)) :
    T g p j b y = ContinuousLinearMap.id ℝ I.R := by
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hy0 : 0 < y 1 := by linarith
  have hval : valid (p.1 j) (y 1) := ⟨hy0.le, Or.inr (by linarith)⟩
  have hval0 : valid ((0 : g.D.P).1 j) (y 1) := ⟨hy0.le, Or.inl rfl⟩
  have hup := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hval
  have hu0 := ((hg.2.2.2.2.1.2.2 0 hp0).2.2.2 j).2 b y hval0
  have hflat0 : g.flat 0 j b (y 1, y 0) = g.old j b (y 1, y 0) :=
    flat_eq_old_left (p := 0) (Or.inl rfl)
  have hflat : g.flat p j b (y 1, y 0) = 0 := by
    unfold G.flat; simp only [ha, ↓reduceIte]
    exact pregluedBubbleMap_eq_center (q := (y 1, y 0)) h1 h2
  have hexp0 : g.tube.exp (g.node j) 0 = g.node j := (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).2.1
  have hup_eq : g.u p (g.c.endPt p j b y) = g.node j := by rw [hup.1, hflat, hexp0]
  have htgt : (g.node j, g.u 0 (g.c.endPt 0 j b y)) ∈ g.tube.target := by
    have hsrc : (⟨g.node j, g.old j b (y 1, y 0)⟩ : I.TX) ∈ g.tube.source := by
      simpa [hflat0] using hu0.2.1
    have := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, g.old j b (y 1, y 0)⟩ hsrc).1
    simpa [hu0.1, hflat0] using this
  have hpt_self : ∀ x v, g.tube.pt x x v = v := fun x v => (hg.2.2.2.1.2.2.2.2.2.1 x).2.2.2 v
  have hpt_inv : ∀ v, g.tube.pt (g.u 0 (g.c.endPt 0 j b y)) (g.node j)
      (g.tube.pt (g.node j) (g.u 0 (g.c.endPt 0 j b y)) v) = v :=
    fun v => ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt).2.2.2 v).1
  ext v r
  simp only [T, LinearMap.coe_toContinuousLinearMap', transportSide,
    if_neg (not_le.mpr hy0), LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ContinuousLinearMap.id_apply, hup_eq, hpt_self, hpt_inv, LinearEquiv.apply_symm_apply]

theorem contDiffOn_T_pos (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (ha : p.1 j ≠ 0) (b : Bool) :
    ContDiffOn ℝ ∞ (T g p j b) {y : PlaneCoord | 0 < y 1 ∧ y 1 < 5 * length (p.1 j)} := by
  let U : Set PlaneCoord := {y : PlaneCoord | 0 < y 1 ∧ y 1 < 5 * length (p.1 j)}
  have hcol : ∀ col : Fin (Module.finrank ℝ I.V),
      ContDiffOn ℝ ∞ (fun y => T g p j b y (Pi.single col 1)) U :=
    fun col => contDiffOn_transportSide_pos hg hp j ha b col
  have hsum : ContDiffOn ℝ ∞ (fun y => ∑ col : Fin (Module.finrank ℝ I.V),
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Module.finrank ℝ I.V) => ℝ) col).smulRight
        (T g p j b y (Pi.single col 1))) U := by
    refine ContDiffOn.sum fun col _ => ?_
    exact (ContinuousLinearMap.smulRightL ℝ I.R I.R
      (ContinuousLinearMap.proj col)).contDiff.comp_contDiffOn (hcol col)
  refine hsum.congr fun y _ => ?_
  ext v r
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]
  have hv : v = ∑ col : Fin (Module.finrank ℝ I.V), v col • (Pi.single col (1 : ℝ) : I.R) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]

/-! ### Seam pullback for `neckForm` and `seam` derivative -/

theorem seam_seam (a : ℂ) (y : PlaneCoord) : seam a (seam a y) = y := by
  ext i; fin_cases i <;> simp [seam, plane]

theorem seam_mem_interior {a : ℂ} (ha : a ≠ 0) {y : PlaneCoord} (hy : y ∈ interior a) :
    seam a y ∈ interior a := by
  have hlt : y 1 < 6 * length a := hy.2.resolve_left ha
  exact ⟨by simp [seam, plane]; linarith, Or.inr (by simp [seam, plane]; linarith [hy.1])⟩

theorem hasFDerivAt_seam (a : ℂ) (y : PlaneCoord) :
    HasFDerivAt (seam a) (-ContinuousLinearMap.id ℝ PlaneCoord) y := by
  have hlin : seam a = fun z : PlaneCoord => seam a 0 - z := by
    ext z i; fin_cases i <;> simp [seam, plane]
  rw [hlin]
  simpa using (hasFDerivAt_const (seam a 0) y).sub (hasFDerivAt_id (𝕜 := ℝ) y)

theorem fderiv_seam (a : ℂ) (y : PlaneCoord) :
    fderiv ℝ (seam a) y = -ContinuousLinearMap.id ℝ PlaneCoord :=
  (hasFDerivAt_seam a y).fderiv

theorem neckForm_seam (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {h : g.Form p} {r : ℝ} (hh : g.TargetSq p h r)
    (j : Fin g.D.N) (ha : p.1 j ≠ 0) (b : Bool) {y : PlaneCoord} (hy : y ∈ interior (p.1 j)) :
    g.neckForm p h j b y = -g.neckForm p h j (!b) (seam (p.1 j) y) := by
  have hwide : y ∈ wide (p.1 j) := valid_mem_wide ⟨hy.1.le, hy.2.imp id le_of_lt⟩
  have hwide_s : seam (p.1 j) y ∈ wide (p.1 j) := seam_mem_wide ha hwide
  have hopen_wide : IsOpen (wide (p.1 j)) := by
    unfold wide
    refine (isOpen_lt continuous_const (ContinuousLinearMap.continuous (EuclideanSpace.proj 1))).inter ?_
    simp only [ha, false_or]
    exact isOpen_lt (ContinuousLinearMap.continuous (EuclideanSpace.proj 1)) continuous_const
  have hcyl_eq : g.c.cyl p j b =ᶠ[𝓝 y] fun z => g.c.cyl p j (!b) (seam (p.1 j) z) := by
    filter_upwards [hopen_wide.mem_nhds hwide] with z hz
    exact ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 z hz).2.2.2.2 ha
  have hmd_cyl : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j (!b)) (seam (p.1 j) y) :=
    ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 (!b)).1.contMDiffAt
      (hopen_wide.mem_nhds hwide_s)).mdifferentiableAt (by exact_mod_cast le_top)
  have hmd_seam : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) (seam (p.1 j)) y :=
    (hasFDerivAt_seam (p.1 j) y).differentiableAt.mdifferentiableAt
  have hmf : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) y =
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j (!b)) (seam (p.1 j) y)).comp
        (-ContinuousLinearMap.id ℝ PlaneCoord) := by
    rw [hcyl_eq.mfderiv_eq]
    change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ((g.c.cyl p j (!b)) ∘ seam (p.1 j)) y = _
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, PlaneCoord)) (I' := 𝓘(ℝ, PlaneCoord))
      (I'' := 𝓘(ℝ, ℂ)) y hmd_cyl hmd_seam
    rw [hcomp, mfderiv_eq_fderiv, fderiv_seam]
  have hcyl_pt : g.c.cyl p j b y = g.c.cyl p j (!b) (seam (p.1 j) y) :=
    ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 y hwide).2.2.2.2 ha
  have hend_pt : g.c.endPt p j b y = g.c.endPt p j (!b) (seam (p.1 j) y) :=
    endPt_seam hg hp j ha b hwide
  obtain ⟨l, hl⟩ := (hh.1 (g.c.cyl p j (!b) (seam (p.1 j) y))).1
  ext i
  have hmf_apply : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) y (planeDir i.1) =
      -(mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j (!b)) (seam (p.1 j) y) (planeDir i.1)) := by
    rw [hmf]
    change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j (!b)) (seam (p.1 j) y) (-planeDir i.1) = _
    exact map_neg _ _
  simp only [G.neckForm, G.deriv, G.anchored, Pi.neg_apply]
  rw [hmf_apply, hcyl_pt, hend_pt, hl, map_neg, map_neg, map_neg, Pi.neg_apply]

/-! ### `w.forward` (`W.Insert false`) and `w.back` (`W.Return`) identities -/

theorem T_apply_neckField (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (v : g.Field 0) (j : Fin g.D.N) (ha : p.1 j ≠ 0) (b : Bool)
    {y : PlaneCoord} (hy : y ∈ interior (p.1 j)) :
    T g p j b y (g.neckField 0 v j b y) =
      g.anchored p j b y
        (g.tube.pt (g.tube.exp (g.node j) (g.old j b (y 1, y 0)))
          (g.tube.exp (g.node j) (g.flat p j b (y 1, y 0)))
          (v (g.c.endPt 0 j b y))) := by
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hval : valid (p.1 j) (y 1) := ⟨hy.1.le, hy.2.imp id le_of_lt⟩
  have hup := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hval
  have hu0 := ((hg.2.2.2.2.1.2.2 0 hp0).2.2.2 j).2 b y ⟨hy.1.le, Or.inl rfl⟩
  have hflat0 : g.flat 0 j b (y 1, y 0) = g.old j b (y 1, y 0) :=
    flat_eq_old_left (p := 0) (Or.inl rfl)
  have hu0_eq : g.u 0 (g.c.endPt 0 j b y) = g.tube.exp (g.node j) (g.old j b (y 1, y 0)) := by
    simpa [hflat0] using hu0.1
  have htgt0 : (g.node j, g.u 0 (g.c.endPt 0 j b y)) ∈ g.tube.target := by
    have hsrc : (⟨g.node j, g.old j b (y 1, y 0)⟩ : I.TX) ∈ g.tube.source := by
      simpa [hflat0] using hu0.2.1
    have := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, g.old j b (y 1, y 0)⟩ hsrc).1
    simpa [hu0_eq] using this
  have htgt0_symm : (g.u 0 (g.c.endPt 0 j b y), g.node j) ∈ g.tube.target :=
    (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt0).1
  have hpt_cancel : ∀ u, g.tube.pt (g.node j) (g.u 0 (g.c.endPt 0 j b y))
      (g.tube.pt (g.u 0 (g.c.endPt 0 j b y)) (g.node j) u) = u :=
    fun u => ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt0_symm).2.2.2 u).1
  rw [← hup.1, ← hu0_eq]
  simp only [T, LinearMap.coe_toContinuousLinearMap', transportSide,
    if_neg (not_le.mpr hy.1), G.neckField, G.anchored, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, hpt_cancel]

theorem neckField_forward_eq (hg : g.Good) {w : W g} {p : g.D.P} (hp : p ∈ g.D.Ω)
    {ξ : (w.f 0).X} (hins : w.Insert p false ξ (w.forward p ξ))
    (j : Fin g.D.N) (ha : p.1 j ≠ 0) (b : Bool) {y : PlaneCoord} (hy : y ∈ interior (p.1 j)) :
    let a := p.1 j
    let f := g.neckField 0 (w.fld 0 ξ) j
    let v := g.nodeFrame j (w.fld 0 ξ (g.c.pair 0 j 0))
    g.neckField p (w.fld p (w.forward p ξ)) j b y =
      v + rho g a (y 1) • (T g p j b y (f b y) - v) +
        rho g a (6 * length a - y 1) • (T g p j (!b) (seam a y) (f (!b) (seam a y)) - v) := by
  set a := p.1 j
  set S' := length a
  have hS : 4 < S' := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hval : valid a (y 1) := ⟨hy.1.le, hy.2.imp id le_of_lt⟩
  have hy_s : seam a y ∈ interior a := seam_mem_interior ha hy
  have hend_s : g.c.endPt p j b y = g.c.endPt p j (!b) (seam a y) :=
    endPt_seam hg hp j ha b (valid_mem_wide hval)
  have hflat_s : g.flat p j (!b) (seam a y 1, seam a y 0) = g.flat p j b (y 1, y 0) :=
    flat_seam ha hS b (y 1, y 0)
  have hup := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hval
  have hpt_self : ∀ x u, g.tube.pt x x u = u := fun x u => (hg.2.2.2.1.2.2.2.2.2.1 x).2.2.2 u
  have hexp0 : g.tube.exp (g.node j) 0 = g.node j := (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).2.1
  have hap : p.1 j ≠ 0 := ha
  have hnode_anch : ∀ (_ : S' < y 1) (_ : y 1 ≤ 5 * S'),
      g.anchored p j b y (w.fld 0 ξ (g.c.pair 0 j 0)) =
        g.nodeFrame j (w.fld 0 ξ (g.c.pair 0 j 0)) := by
    intro hgt hle
    have hflat0 : g.flat p j b (y 1, y 0) = 0 := by
      unfold G.flat; simp only [hap, ↓reduceIte]
      exact pregluedBubbleMap_eq_center (q := (y 1, y 0)) hgt hle
    unfold G.anchored
    rw [hup.1, hflat0, hexp0, hpt_self]
  have hTL := T_apply_neckField hg hp (w.fld 0 ξ) j ha b hy
  have hTR : T g p j (!b) (seam a y) (g.neckField 0 (w.fld 0 ξ) j (!b) (seam a y)) =
      g.anchored p j b y
        (g.tube.pt (g.tube.exp (g.node j) (g.old j (!b) (seam a y 1, seam a y 0)))
          (g.tube.exp (g.node j) (g.flat p j b (y 1, y 0)))
          (w.fld 0 ξ (g.c.endPt 0 j (!b) (seam a y)))) := by
    rw [T_apply_neckField hg hp (w.fld 0 ξ) j ha (!b) hy_s, hflat_s]
    unfold G.anchored; rw [← hend_s]
  have hw := (hins.2.2 j).2 b y hval
  simp only [hap, ↓reduceIte, Bool.false_eq_true, glueBubble, glueValues, bubbleSeamPoint,
    bubbleSeam, plane_eta] at hw
  have hseam_eq : plane (6 * length (p.1 j) - y 1) (twist (p.1 j) - y 0) = seam a y := rfl
  have hpair_eq : (6 * length (p.1 j) - y 1, twist (p.1 j) - y 0) = (seam a y 1, seam a y 0) := rfl
  dsimp only
  simp only [G.neckField, hw, hseam_eq, hpair_eq, hflat_s, LinearEquiv.coe_toLinearMap]
  by_cases h1 : y 1 ≤ 2 * S'
  · rw [if_pos h1, ← hTL, rho_eq_one_of_le g a (by linarith),
      rho_eq_zero_of_ge g a (by linarith)]
    simp; rfl
  · by_cases h2 : 4 * S' ≤ y 1
    · rw [if_neg h1, if_pos h2, ← hTR, rho_eq_zero_of_ge g a h2,
        rho_eq_one_of_le g a (by linarith)]
      simp; rfl
    · rw [if_neg h1, if_neg h2]
      have ha_add : ∀ u₁ u₂, g.anchored p j b y (u₁ + u₂) =
          g.anchored p j b y u₁ + g.anchored p j b y u₂ := fun u₁ u₂ => by
        unfold G.anchored; simp [map_add]
      have ha_sub : ∀ u₁ u₂, g.anchored p j b y (u₁ - u₂) =
          g.anchored p j b y u₁ - g.anchored p j b y u₂ := fun u₁ u₂ => by
        unfold G.anchored; simp [map_sub]
      have ha_smul : ∀ (c : ℝ) (u : I.V), g.anchored p j b y (c • u) =
          c • g.anchored p j b y u := fun c u => by
        unfold G.anchored; simp [map_smul]
      rw [ha_add, ha_add, ha_smul, ha_smul, ha_sub, ha_sub,
        hnode_anch (by linarith) (by linarith), ← hTL, ← hTR]
      unfold rho
      rfl

theorem Tform_apply_back (hg : g.Good) {w : W g} {p : g.D.P} (hp : p ∈ g.D.Ω)
    {η : (w.f p).H} (hret : w.Return p η)
    (j : Fin g.D.N) (ha : p.1 j ≠ 0) (b : Bool) {y : PlaneCoord} (hy : y ∈ interior (p.1 j)) :
    Tform g p j b y (g.neckForm 0 (w.form 0 (w.back p η)) j b y) =
      g.cut.b (y 1 - 3 * length (p.1 j)) • g.neckForm p (w.form p η) j b y := by
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlt : y 1 < 6 * length (p.1 j) := hy.2.resolve_left ha
  have hval : valid (p.1 j) (y 1) := ⟨hy.1.le, Or.inr hlt.le⟩
  have hup := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hval
  have hu0 := ((hg.2.2.2.2.1.2.2 0 hp0).2.2.2 j).2 b y ⟨hy.1.le, Or.inl rfl⟩
  have hflat0 : g.flat 0 j b (y 1, y 0) = g.old j b (y 1, y 0) :=
    flat_eq_old_left (p := 0) (Or.inl rfl)
  have htgt0 : (g.node j, g.u 0 (g.c.endPt 0 j b y)) ∈ g.tube.target := by
    have hsrc : (⟨g.node j, g.old j b (y 1, y 0)⟩ : I.TX) ∈ g.tube.source := by
      simpa [hflat0] using hu0.2.1
    have := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, g.old j b (y 1, y 0)⟩ hsrc).1
    simpa [hu0.1, hflat0] using this
  have htgt0_symm : (g.u 0 (g.c.endPt 0 j b y), g.node j) ∈ g.tube.target :=
    (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt0).1
  have htgt_p0 : (g.u p (g.c.endPt p j b y), g.u 0 (g.c.endPt 0 j b y)) ∈ g.tube.target :=
    (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ hup.2.2).1
  have hcancel1 : ∀ u, g.tube.pt (g.node j) (g.u 0 (g.c.endPt 0 j b y))
      (g.tube.pt (g.u 0 (g.c.endPt 0 j b y)) (g.node j) u) = u :=
    fun u => ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt0_symm).2.2.2 u).1
  have hcancel2 : ∀ u, g.tube.pt (g.u 0 (g.c.endPt 0 j b y)) (g.u p (g.c.endPt p j b y))
      (g.tube.pt (g.u p (g.c.endPt p j b y)) (g.u 0 (g.c.endPt 0 j b y)) u) = u :=
    fun u => ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt_p0).2.2.2 u).1
  ext i
  have hret_i := hret.2 j b y hy.1.le (planeDir i.1)
  have hnotgt : ¬ (p.1 j ≠ 0 ∧ 6 * length (p.1 j) < y 1) := fun h => not_lt.mpr hlt.le h.2
  simp only [hnotgt, ↓reduceIte, ha] at hret_i
  simp only [Tform, formMap, T, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, transportSide, if_neg (not_le.mpr hy.1), G.neckForm, G.anchored,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Pi.smul_apply, smul_eq_mul]
  change (g.nodeFrame j
    (g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j)
      (g.tube.pt (g.u 0 (g.c.endPt 0 j b y)) (g.u p (g.c.endPt p j b y))
        (g.tube.pt (g.node j) (g.u 0 (g.c.endPt 0 j b y))
          ((g.nodeFrame j).symm (g.nodeFrame j
            (g.tube.pt (g.u 0 (g.c.endPt 0 j b y)) (g.node j)
              (w.form 0 (w.back p η) (g.c.cyl 0 j b y)
                (g.deriv 0 (g.c.cyl 0 j b) y (planeDir i.1)))))))))) i.2 = _
  rw [LinearEquiv.symm_apply_apply, hcancel1, hret_i, map_smul, map_smul, map_smul, hcancel2]
  rfl

theorem neckForm_eta_eq (hg : g.Good) {w : W g} {p : g.D.P} (hp : p ∈ g.D.Ω)
    (hsp : w.SpacesAt p) {ξ : (w.f 0).X} {η : (w.f p).H}
    (heq : (w.f 0).D ξ = w.back p η) (hret : w.Return p η)
    (j : Fin g.D.N) (ha : p.1 j ≠ 0) (b : Bool) {y : PlaneCoord} (hy : y ∈ interior (p.1 j)) :
    let a := p.1 j
    g.neckForm p (w.form p η) j b y =
      rho g a (y 1) • Tform g p j b y (g.neckForm 0 (w.form 0 ((w.f 0).D ξ)) j b y) -
      rho g a (6 * length a - y 1) •
        Tform g p j (!b) (seam a y) (g.neckForm 0 (w.form 0 ((w.f 0).D ξ)) j (!b) (seam a y)) := by
  set a := p.1 j
  set S' := length a
  have hS : 4 < S' := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hy_s : seam a y ∈ interior a := seam_mem_interior ha hy
  have hL := Tform_apply_back hg hp hret j ha b hy
  have hR := Tform_apply_back hg hp hret j ha (!b) hy_s
  rw [← heq] at hL hR
  have hseam_form : g.neckForm p (w.form p η) j (!b) (seam a y) =
      -g.neckForm p (w.form p η) j b y := by
    have := neckForm_seam hg hp (hsp.2.2.2.1 η) j ha b hy
    rw [this, neg_neg]
  dsimp only
  rw [hL, hR, hseam_form, seam_apply_one, smul_smul, smul_smul, smul_neg, sub_neg_eq_add,
    rho_mul_cut g hS (y 1), rho_mul_cut g hS (6 * S' - y 1), ← add_smul]
  have hpart : g.cut.b (y 1 - 3 * S') + g.cut.b (6 * S' - y 1 - 3 * S') = 1 := by
    rw [show 6 * S' - y 1 - 3 * S' = -(y 1 - 3 * S') by ring]
    exact g.cut.partition (y 1 - 3 * S')
  rw [hpart, one_smul]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Commutator
