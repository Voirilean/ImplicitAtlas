import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.TargetLocal
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core.Expression

/-!
# Core smoothness, cylindrical periodicity, and neck smoothness of `transportForm`

Proves:
1. `coreForm_contDiffOn`: `g.coreForm p (transportForm e (M.η y₀)) i · l` is `C^{g.D.k - 1}` on `disk 2`.
2. `cyl_add_planeDir0` & `neckForm_add_planeDir0`: `1`-periodicity in `y 0` on `wide (p.1 j)`.
3. `neckForm_contDiffOn`: `g.neckForm p (transportForm e (M.η y₀)) j b · l` is `C^{g.D.k - 1}` on
   an open neighborhood of `{y | valid (p.1 j) (y 1)}`.
-/

noncomputable section

set_option maxHeartbeats 1500000

open scoped Manifold ContDiff Topology BigOperators
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
open Set Filter Topology

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization

section TargetNeck

variable {I : Context} {g : G I} {w : W g} {p : g.D.P}
  {a : StableThickened I.J I.β (FinFam I.data I.B)}

/-- `g.coreForm p (transportForm e (M.η y₀)) i · l` is `C^{g.D.k - 1}` on `disk 2`. -/
theorem coreForm_contDiffOn (hg : g.Good) (hp : p ∈ g.D.Ω)
    {ξ : (w.f p).X} (hdom : ξ ∈ w.dom p)
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val))
    (hmap : ∀ c, (w.tuple p ξ).map (g.D.S.P.realise (g.D.base p) (e.hom c)) = a.val.u c)
    {k : ℕ} (M : Model a.val k 2) (hk : g.D.k + 2 ≤ k) (y₀ : M.Y)
    (i : Fin g.c.m) (l : Fin 2 × G.UnitFrame (I := I)) :
    ContDiffOn ℝ ((g.D.k - 1 : ℕ) : WithTop ℕ∞)
      (fun z => g.coreForm p (transportForm (g := g) (p := p) e (M.η y₀)) i z l) (disk 2) := by
  letI := I.J.ac.manifold
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  haveI : IsManifold 𝓘(ℝ, I.V) 1 I.X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  intro z₀ hz₀
  have hpatch : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (g.c.patch p i) z₀ :=
    ((hg.2.1.2 p hp).2.2.2.1 i).1.contMDiffAt (Metric.isOpen_ball.mem_nhds hz₀)
  have hraw := transportRaw_chart_contDiffAt hg hp hdom e hmap M hk y₀ hpatch (planeDir l.1)
  let x₀ := g.u 0 (g.c.pos 0 i z₀)
  have hx₀_eq : g.u p ((g.D.norm p).ν (g.c.patch p i z₀)) = x₀ := (hg.2.2.2.2.1.2.2 p hp).2.1 i z₀ hz₀
  let c₀ := chartAt I.V x₀
  have hraw' : ContDiffAt ℝ ((g.D.k - 1 : ℕ) : WithTop ℕ∞)
      (fun z => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (g.u p (g.c.pos p i z))
        (transportRaw (g := g) (p := p) e (M.η y₀) (g.c.patch p i z)
          (g.deriv p (g.c.patch p i) z (planeDir l.1)))) z₀ := by
    rw [hx₀_eq] at hraw
    exact hraw
  let bV : Basis (Fin (Module.finrank ℝ I.V)) ℝ I.V := Module.finBasis ℝ I.V
  let u₀ : PlaneCoord → I.X := fun z => g.u 0 (g.c.pos 0 i z)
  have h0_mem : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hu₀_md : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) ∞ u₀ z₀ :=
    ((hg.2.2.2.2.1.2.2 0 h0_mem).1.contMDiffAt).comp z₀
      (((hg.2.1.2 0 h0_mem).2.2.2.1 i).1.contMDiffAt
        (Metric.isOpen_ball.mem_nhds hz₀))
  have hMat_cd : ∀ r : Fin (Module.finrank ℝ I.V),
      ContDiffAt ℝ ∞ (fun z => g.frame i z
        (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀.symm (c₀ (u₀ z)) (bV r)) l.2) z₀ := by
    intro r
    have hq_cd : ContDiffAt ℝ ∞ (fun z => c₀ (u₀ z)) z₀ :=
      ((contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, I.V)) (H := I.V) (x := x₀)).contMDiffAt
        (c₀.open_source.mem_nhds (mem_chart_source I.V x₀))).comp z₀ hu₀_md |>.contDiffAt
    have hsec_md : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
        (fun z => (⟨u₀ z, mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀.symm (c₀ (u₀ z)) (bV r)⟩ : I.TX)) z₀ := by
      let s_in : PlaneCoord → I.TX := fun z =>
        (extChartAt 𝓘(ℝ, I.V).tangent (⟨x₀, 0⟩ : I.TX)).symm (c₀ (u₀ z), bV r)
      have hmem_t : (c₀ (u₀ z₀), bV r) ∈
          (extChartAt 𝓘(ℝ, I.V).tangent (⟨x₀, 0⟩ : I.TX)).target :=
        (extChartAt_tangent_symm_val_and_mem x₀ (c₀.map_source (mem_chart_source I.V x₀)) (bV r)).1
      have hs_md : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞ s_in z₀ :=
        ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, I.V).tangent) (x := (⟨x₀, 0⟩ : I.TX))).contMDiffAt
          ((isOpen_extChartAt_target (I := 𝓘(ℝ, I.V).tangent) _).mem_nhds hmem_t)).comp z₀
          (hq_cd.prod contDiffAt_const).contMDiffAt
      refine hs_md.congr_of_eventuallyEq ?_
      filter_upwards [hu₀_md.continuousAt.preimage_mem_nhds
        (c₀.open_source.mem_nhds (mem_chart_source I.V x₀))] with z hz
      dsimp only [s_in]
      rw [extChartAt_tangent_symm_val x₀ (c₀.map_source hz) (bV r), c₀.left_inv hz]
    have hfr := in_frame hg i contDiffAt_id hz₀ hsec_md
    exact ((ContinuousLinearMap.proj (R := ℝ) l.2).contDiff.contDiffAt).comp z₀ hfr
  have hsum_cd : ContDiffAt ℝ ((g.D.k - 1 : ℕ) : WithTop ℕ∞)
      (fun z => ∑ r : Fin (Module.finrank ℝ I.V),
        (bV.repr (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (g.u p (g.c.pos p i z))
          (transportRaw (g := g) (p := p) e (M.η y₀) (g.c.patch p i z)
            (g.deriv p (g.c.patch p i) z (planeDir l.1)))) r) *
        g.frame i z (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀.symm (c₀ (u₀ z)) (bV r)) l.2) z₀ := by
    refine ContDiffAt.sum fun r _ => ContDiffAt.mul ?_ ((hMat_cd r).of_le (WithTop.coe_le_coe.mpr (le_top : ((g.D.k - 1 : ℕ) : ℕ∞) ≤ ⊤)))
    let Lr : I.V →L[ℝ] ℝ := (bV.coord r).toContinuousLinearMap
    exact (Lr.contDiff.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : ((g.D.k - 1 : ℕ) : ℕ∞) ≤ ⊤))).comp z₀ hraw'
  refine (hsum_cd.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [Metric.isOpen_ball.mem_nhds hz₀,
    hu₀_md.continuousAt.preimage_mem_nhds (c₀.open_source.mem_nhds (mem_chart_source I.V x₀))] with z hz hzc
  have hreg_z : (g.c.pos p i z).val ∈ g.D.reg := (((hg.2.1.2 p hp).2.2.2.1 i).2 z hz).1
  have hu_eq_z : g.u p (g.c.pos p i z) = u₀ z := (hg.2.2.2.2.1.2.2 p hp).2.1 i z hz
  dsimp only [G.coreForm]
  rw [transportForm_eq_raw_of_reg (g := g) (p := p) e (M.η y₀) hreg_z]
  set vec := transportRaw (g := g) (p := p) e (M.η y₀) (g.c.patch p i z)
    (g.deriv p (g.c.patch p i) z (planeDir l.1))
  have hvec_rec : vec = mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀.symm (c₀ (u₀ z))
      (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (u₀ z) vec) :=
    (mfderiv_chart_symm_comp_chart x₀ hzc vec).symm
  have hexp : mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (u₀ z) vec =
      ∑ r : Fin (Module.finrank ℝ I.V),
        bV.repr (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (u₀ z) vec) r • bV r :=
    (bV.sum_repr _).symm
  conv_lhs => rw [hvec_rec, hexp]
  rw [map_sum, map_sum, Finset.sum_apply, hu_eq_z]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul]

/-- `g.c.cyl p j b` is `1`-periodic in `y 0` on `wide (p.1 j)` for both `p.1 j = 0` and `p.1 j ≠ 0`. -/
lemma cyl_add_planeDir0 (hg : g.Good) (hp : p ∈ g.D.Ω) (j : Fin g.D.N) (b : Bool)
    {y : PlaneCoord} (hy : y ∈ wide (p.1 j)) :
    g.c.cyl p j b (y + planeDir 0) = g.c.cyl p j b y := by
  have hy1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
  have hy_shift : y + planeDir 0 ∈ wide (p.1 j) := by
    refine ⟨by rw [hy1]; exact hy.1, ?_⟩
    rcases hy.2 with h0 | hlt
    · exact Or.inl h0
    · exact Or.inr (by rw [hy1]; exact hlt)
  have hdisc_shift : disc (y + planeDir 0) = disc y := by
    rw [disc_eq_exp, disc_eq_exp, discLogCLM_apply, discLogCLM_apply, hy1]
    have hy0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir, EuclideanSpace.single_apply]
    rw [hy0]
    have hexp : (-(y 1 : ℂ) + -(2 * Real.pi * ((y 0 + 1 : ℝ) : ℂ)) * Complex.I) =
        (-(y 1 : ℂ) + -(2 * Real.pi * (y 0 : ℂ)) * Complex.I) +
          ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hN := ((hg.2.2.1.2 p hp).2.2 j).2.2.2 b
  have h1 := (hN.2 y hy).1
  have h2 := (hN.2 (y + planeDir 0) hy_shift).1
  have hreg := (hN.2 y hy).2.1
  have hbox : box (p.1 j) b (y + planeDir 0) = box (p.1 j) b y := by
    simp only [box, hdisc_shift]
  have hend : g.c.endPt p j b (y + planeDir 0) = g.c.endPt p j b y := by
    rw [h2, h1, hbox]
  have hreg2 : ((g.D.norm p).ν (g.c.cyl p j b (y + planeDir 0))).val ∈ g.D.reg := by
    change (g.c.endPt p j b (y + planeDir 0)).val ∈ g.D.reg
    rw [hend]; exact hreg
  exact (g.D.norm p).unique_lift _ _ hreg2 hend

/-- `g.neckForm p h j b` is `1`-periodic in `y 0` on `wide (p.1 j)`. -/
lemma neckForm_add_planeDir0 (hg : g.Good) (hp : p ∈ g.D.Ω) (j : Fin g.D.N) (b : Bool)
    (h : g.Form p) {y : PlaneCoord} (hy : y ∈ wide (p.1 j)) :
    g.neckForm p h j b (y + planeDir 0) = g.neckForm p h j b y := by
  have hwide_open : IsOpen (wide (p.1 j)) := by
    have h1 : IsOpen {z : PlaneCoord | -1 / 4 < z 1} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    by_cases ha : p.1 j = 0
    · simpa [wide, ha] using h1
    · have h2 : IsOpen {z : PlaneCoord | z 1 < 6 * length (p.1 j) + 1 / 4} :=
        isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous continuous_const
      simpa [wide, ha] using h1.inter h2
  have hcyl := cyl_add_planeDir0 hg hp j b hy
  have hend : g.c.endPt p j b (y + planeDir 0) = g.c.endPt p j b y := by
    simp only [Cover.endPt, hcyl]
  have hloc : (fun z => g.c.cyl p j b (z + planeDir 0)) =ᶠ[𝓝 y] g.c.cyl p j b := by
    filter_upwards [hwide_open.mem_nhds hy] with z hz using cyl_add_planeDir0 hg hp j b hz
  have hd_eq : ∀ d : Fin 2, g.deriv p (g.c.cyl p j b) (y + planeDir 0) (planeDir d) =
      g.deriv p (g.c.cyl p j b) y (planeDir d) := fun d => by
    have hy1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
    have hy_shift : y + planeDir 0 ∈ wide (p.1 j) :=
      ⟨by rw [hy1]; exact hy.1, hy.2.imp id (fun hlt => by rw [hy1]; exact hlt)⟩
    have hd_cyl : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) (y + planeDir 0) :=
      ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).1.contMDiffAt
        (hwide_open.mem_nhds hy_shift)).mdifferentiableAt (by simp)
    have hd_tr : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) (fun z => z + planeDir 0) y :=
      ((hasFDerivAt_id y).add_const (planeDir 0)).differentiableAt.mdifferentiableAt
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, PlaneCoord)) (I' := 𝓘(ℝ, PlaneCoord)) (I'' := 𝓘(ℝ, ℂ))
      y hd_cyl hd_tr
    have hf_id : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) (fun z => z + planeDir 0) y =
        ContinuousLinearMap.id ℝ PlaneCoord := by
      rw [mfderiv_eq_fderiv]; exact (hasFDerivAt_id y).add_const (planeDir 0) |>.fderiv
    have h1 : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (fun z => g.c.cyl p j b (z + planeDir 0)) y =
        mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) (y + planeDir 0) := by
      change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b ∘ fun z => z + planeDir 0) y = _
      rw [hcomp, hf_id]
      ext v; rfl
    have h2 : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (fun z => g.c.cyl p j b (z + planeDir 0)) y =
        mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) y := hloc.mfderiv_eq
    change (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) (y + planeDir 0)) (planeDir d) = _
    rw [← h1, h2]; rfl
  funext l
  dsimp only [G.neckForm, G.anchored]
  rw [hcyl, hend, hd_eq l.1]

/-- On the open neighborhood `U := wide (p.1 j) ∩ {y | (g.u p (g.c.endPt p j b y), g.node j) ∈ g.tube.target}`
of `{y | valid (p.1 j) (y 1)}`, `g.neckForm p (transportForm e (M.η y₀)) j b · l` is `C^{g.D.k - 1}`. -/
theorem neckForm_contDiffOn (hg : g.Good) (hp : p ∈ g.D.Ω)
    {ξ : (w.f p).X} (hdom : ξ ∈ w.dom p)
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val))
    (hmap : ∀ c, (w.tuple p ξ).map (g.D.S.P.realise (g.D.base p) (e.hom c)) = a.val.u c)
    {k : ℕ} (M : Model a.val k 2) (hk : g.D.k + 2 ≤ k) (y₀ : M.Y)
    (j : Fin g.D.N) (b : Bool) :
    ∃ U : Set PlaneCoord, IsOpen U ∧ {y : PlaneCoord | valid (p.1 j) (y 1)} ⊆ U ∧ U ⊆ wide (p.1 j) ∧
      ∀ l : Fin 2 × G.UnitFrame (I := I),
        ContDiffOn ℝ ((g.D.k - 1 : ℕ) : WithTop ℕ∞)
          (fun y => g.neckForm p (transportForm (g := g) (p := p) e (M.η y₀)) j b y l) U := by
  letI := I.J.ac.manifold
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  haveI : IsManifold 𝓘(ℝ, I.V) 1 I.X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  have hwide_open : IsOpen (wide (p.1 j)) := by
    have h1 : IsOpen {z : PlaneCoord | -1 / 4 < z 1} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    by_cases ha : p.1 j = 0
    · simpa [wide, ha] using h1
    · have h2 : IsOpen {z : PlaneCoord | z 1 < 6 * length (p.1 j) + 1 / 4} :=
        isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous continuous_const
      simpa [wide, ha] using h1.inter h2
  let u_e : PlaneCoord → I.X := fun y => g.u p (g.c.endPt p j b y)
  have hu_e_md : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) ∞ u_e (wide (p.1 j)) :=
    (hg.2.2.2.2.1.2.2 p hp).1.comp_contMDiffOn (((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).1
  let U : Set PlaneCoord := wide (p.1 j) ∩ {y | (u_e y, g.node j) ∈ g.tube.target}
  have hU_open : IsOpen U :=
    (hu_e_md.continuousOn.prod continuousOn_const).isOpen_inter_preimage hwide_open hg.2.2.2.1.2.1
  have hU_sub : {y : PlaneCoord | valid (p.1 j) (y 1)} ⊆ U := by
    intro y hy
    refine ⟨⟨by linarith [hy.1], hy.2.imp id fun h => by linarith⟩, ?_⟩
    have hpre := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hy
    have ht1 : (g.node j, u_e y) ∈ g.tube.target := by
      rw [show u_e y = g.tube.exp (g.node j) (g.flat p j b (y 1, y 0)) from hpre.1]
      exact (hg.2.2.2.1.2.2.2.2.2.2.1 _ hpre.2.1).1
    exact (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ ht1).1
  refine ⟨U, hU_open, hU_sub, inter_subset_left, fun l z₀ hz₀ => ?_⟩
  have hcyl : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (g.c.cyl p j b) z₀ :=
    (((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).1.contMDiffAt (hwide_open.mem_nhds hz₀.1)
  have hraw := transportRaw_chart_contDiffAt hg hp hdom e hmap M hk y₀ hcyl (planeDir l.1)
  let x₀ := u_e z₀
  let c₀ := chartAt I.V x₀
  let bV : Basis (Fin (Module.finrank ℝ I.V)) ℝ I.V := Module.finBasis ℝ I.V
  have hu_e_at : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) ∞ u_e z₀ :=
    hu_e_md.contMDiffAt (hwide_open.mem_nhds hz₀.1)
  have hMat_cd : ∀ r : Fin (Module.finrank ℝ I.V),
      ContDiffAt ℝ ∞ (fun y => g.anchored p j b y
        (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀.symm (c₀ (u_e y)) (bV r)) l.2) z₀ := by
    intro r
    have hpt_cd := contDiffAt_pt_chart hg hu_e_at (contMDiffAt_const (c := g.node j))
      (mem_chart_source I.V x₀) (mem_chart_source I.V (g.node j)) hz₀.2 (bV r)
    let L_node : I.V →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) l.2).comp
        (((g.nodeFrame j).toLinearMap.toContinuousLinearMap).comp
          (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V (g.node j)).symm
            (chartAt I.V (g.node j) (g.node j))))
    refine ((L_node.contDiff.contDiffAt).comp z₀ hpt_cd).congr_of_eventuallyEq ?_
    filter_upwards with y
    dsimp only [Function.comp_def, L_node, G.anchored, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply]
    exact congrArg (fun v => g.nodeFrame j v l.2)
      (mfderiv_chart_symm_comp_chart (g.node j) (mem_chart_source I.V (g.node j))
        (g.tube.pt (u_e y) (g.node j) (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀.symm (c₀ (u_e y)) (bV r)))).symm
  have hsum_cd : ContDiffAt ℝ ((g.D.k - 1 : ℕ) : WithTop ℕ∞)
      (fun y => ∑ r : Fin (Module.finrank ℝ I.V),
        (bV.repr (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (u_e y)
          (transportRaw (g := g) (p := p) e (M.η y₀) (g.c.cyl p j b y)
            (g.deriv p (g.c.cyl p j b) y (planeDir l.1)))) r) *
        g.anchored p j b y (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀.symm (c₀ (u_e y)) (bV r)) l.2) z₀ := by
    refine ContDiffAt.sum fun r _ => ContDiffAt.mul ?_ ((hMat_cd r).of_le (WithTop.coe_le_coe.mpr (le_top : ((g.D.k - 1 : ℕ) : ℕ∞) ≤ ⊤)))
    let Lr : I.V →L[ℝ] ℝ := (bV.coord r).toContinuousLinearMap
    exact (Lr.contDiff.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : ((g.D.k - 1 : ℕ) : ℕ∞) ≤ ⊤))).comp z₀ hraw
  refine (hsum_cd.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hwide_open.mem_nhds hz₀.1,
    hu_e_at.continuousAt.preimage_mem_nhds (c₀.open_source.mem_nhds (mem_chart_source I.V x₀))] with y hyw hyc
  have hreg_y : (g.c.endPt p j b y).val ∈ g.D.reg := ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 y hyw).2.1
  dsimp only [G.neckForm]
  rw [transportForm_eq_raw_of_reg (g := g) (p := p) e (M.η y₀) hreg_y]
  set vec := transportRaw (g := g) (p := p) e (M.η y₀) (g.c.cyl p j b y)
    (g.deriv p (g.c.cyl p j b) y (planeDir l.1))
  have hvec_rec : vec = mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀.symm (c₀ (u_e y))
      (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (u_e y) vec) :=
    (mfderiv_chart_symm_comp_chart x₀ hyc vec).symm
  have hexp : mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (u_e y) vec =
      ∑ r : Fin (Module.finrank ℝ I.V),
        bV.repr (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (u_e y) vec) r • bV r :=
    (bV.sum_repr _).symm
  conv_lhs => rw [hvec_rec, hexp]
  dsimp only [G.anchored]
  rw [map_sum, map_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, map_smul, map_smul, Pi.smul_apply, smul_eq_mul]

end TargetNeck

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization
