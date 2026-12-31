import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders.PointwiseEval

/-!
# Pointwise Differentiability and Linearization on Cylindrical Strips

Proves `hasFDerivAt_neckForm_raw_and_pointwise`: simultaneously establishes pointwise
`DifferentiableAt` of `raw S p t · (cyl p j b y) v` at `0` for all `v : ℂ` AND the exact
linearization formula `g.neckForm p (variation S p t x) j b y = linNeckExpr ...`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres ImplicitAtlas.Full.GW.AtlasFamilyFibresResidual
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Assemble

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders

set_option maxHeartbeats 2500000

/-- Linearity of `raw S p t x z` in the tangent vector `v : ℂ`. -/
private def rawLinearAt {I : Context} {g : G I} (S : FiberSpaces g) (p : g.D.P) (t : Picks S p)
    (x : S.X p) (z : g.D.Riem p) : ℂ →ₗ[ℝ] I.V where
  toFun := raw S p t x z
  map_add' v w := by
    have ha : (g.D.S.input.geometry.norm (g.D.base p)).dν z (v + w) =
        (g.D.S.input.geometry.norm (g.D.base p)).dν z v +
        (g.D.S.input.geometry.norm (g.D.base p)).dν z w := by
      apply Subtype.ext; exact map_add _ _ _
    have hja : (g.D.S.input.geometry.norm (g.D.base p)).surface.j z (v + w) =
        (g.D.S.input.geometry.norm (g.D.base p)).surface.j z v +
        (g.D.S.input.geometry.norm (g.D.base p)).surface.j z w := by
      change Complex.I * (v + w) = Complex.I * v + Complex.I * w; ring
    simp only [raw]
    split
    · split
      · rw [← map_add]; congr 1
        simp only [GWTuple.residualSection, gwResidual, antilinearPart,
          NodalPerturbation.pullback, moving, hja, map_add, ha, smul_add]
        split
        · abel
        · simp only [add_zero]; abel
      · simp
    · simp
  map_smul' c v := by
    have hs : (g.D.S.input.geometry.norm (g.D.base p)).dν z (c • v) =
        c • (g.D.S.input.geometry.norm (g.D.base p)).dν z v := by
      apply Subtype.ext; exact _root_.map_smul _ _ _
    have hjs : (g.D.S.input.geometry.norm (g.D.base p)).surface.j z (c • v) =
        c • (g.D.S.input.geometry.norm (g.D.base p)).surface.j z v := by
      change Complex.I * (c • v) = c • (Complex.I * v)
      exact mul_smul_comm c Complex.I v
    simp only [raw, RingHom.id_apply]
    split
    · split
      · rw [← _root_.map_smul]; congr 1
        simp only [GWTuple.residualSection, gwResidual, antilinearPart,
          NodalPerturbation.pullback, moving, hjs, _root_.map_smul, hs, smul_add,
          smul_comm (1 / 2 : ℝ) c]
        split <;> simp only [_root_.map_smul, hs, smul_zero, add_zero]
      · simp
    · simp

/-- Simultaneous pointwise differentiability of `raw S p t · (cyl p j b y) v` at `0` AND the
exact formula `g.neckForm p (variation S p t x) j b y = linNeckExpr ...` for all `x : S.X p`. -/
theorem hasFDerivAt_neckForm_raw_and_pointwise {I : Context} {g : G I} {S : FiberSpaces g}
    {p : g.D.P} {t : Picks S p} {R : ℝ}
    (hg : g.Good) (hp : p ∈ g.D.Ω) (hR : 0 < R) (hW : Window S p t R)
    (j : Fin g.D.N) (b : Bool) {y : PlaneCoord} (hy : valid (p.1 j) (y 1))
    {u₀ : PlaneCoord → I.R} (hu₀_diff : DifferentiableAt ℝ u₀ y)
    (hu₀_eq : ∀ᶠ z in 𝓝 y,
      g.u p (g.c.endPt p j b z) = g.tube.exp (g.node j) ((g.nodeFrame j).symm (u₀ z)) ∧
      (⟨g.node j, (g.nodeFrame j).symm (u₀ z)⟩ : I.TX) ∈ g.tube.source)
    (hξ_diff : ∀ x : S.X p, DifferentiableAt ℝ (g.neckField p (S.fld p x) j b) y)
    {C : ℝ} (_hC : 0 ≤ C)
    (hξ_bd : ∀ x : S.X p,
      ‖g.neckField p (S.fld p x) j b y‖ ≤ C * ‖x‖ ∧
      ∀ d : Fin 2, ‖fderiv ℝ (g.neckField p (S.fld p x) j b) y (planeDir d)‖ ≤ C * ‖x‖) :
    (∀ v : ℂ, DifferentiableAt ℝ (fun x => raw S p t x (g.c.cyl p j b y) v) 0) ∧
    ∀ x : S.X p, g.neckForm p (variation S p t x) j b y =
      linNeckExpr g j (u₀ y)
        (fderiv ℝ u₀ y (planeDir 0)) (fderiv ℝ u₀ y (planeDir 1))
        (g.neckField p (S.fld p x) j b y)
        (fderiv ℝ (g.neckField p (S.fld p x) j b) y (planeDir 0))
        (fderiv ℝ (g.neckField p (S.fld p x) j b) y (planeDir 1)) := by
  letI := I.J.ac.manifold
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  have htube := hg.2.2.2.1
  have hu0_src : (⟨g.node j, (g.nodeFrame j).symm (u₀ y)⟩ : I.TX) ∈ g.tube.source :=
    (hu₀_eq.self_of_nhds).2
  have hdom0 : (u₀ y, (0 : I.R)) ∈ nodeDom g j := by
    refine ⟨hu0_src, ?_⟩
    simp only [map_zero]
    exact (htube.2.2.2.2.2.1 _).1
  let L0_lin : S.X p →ₗ[ℝ] I.R :=
    { toFun := fun x => g.neckField p (S.fld p x) j b y
      map_add' := fun x₁ x₂ => by
        simp [G.neckField, G.anchored, map_add]
      map_smul' := fun c x => by
        simp [G.neckField, G.anchored, _root_.map_smul] }
  let L0 : S.X p →L[ℝ] I.R := L0_lin.mkContinuous C fun x => (hξ_bd x).1
  let L1 : Fin 2 → S.X p →L[ℝ] I.R := fun d =>
    LinearMap.mkContinuous
      { toFun := fun x => fderiv ℝ (g.neckField p (S.fld p x) j b) y (planeDir d)
        map_add' := fun x₁ x₂ => by
          have heq : g.neckField p (S.fld p (x₁ + x₂)) j b =
              fun z => g.neckField p (S.fld p x₁) j b z + g.neckField p (S.fld p x₂) j b z := by
            ext z i; simp [G.neckField, G.anchored, map_add]
          change fderiv ℝ (g.neckField p (S.fld p (x₁ + x₂)) j b) y (planeDir d) = _
          rw [heq, ((hξ_diff x₁).hasFDerivAt.add (hξ_diff x₂).hasFDerivAt).fderiv]
          rfl
        map_smul' := fun c x => by
          have heq : g.neckField p (S.fld p (c • x)) j b =
              fun z => c • g.neckField p (S.fld p x) j b z := by
            ext z i; simp [G.neckField, G.anchored, _root_.map_smul]
          change fderiv ℝ (g.neckField p (S.fld p (c • x)) j b) y (planeDir d) = _
          rw [heq, ((hξ_diff x).hasFDerivAt.const_smul c).fderiv]
          rfl } C fun x => (hξ_bd x).2 d
  let projC : Component I → (I.R →L[ℝ] ℝ) := fun i =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Component I => ℝ) i
  have hdiff_evalDir : ∀ (d : Fin 2) (r : Component I),
      HasFDerivAt
        (fun x : S.X p => evalDir g j (u₀ y, L0 x)
          (fderiv ℝ u₀ y (planeDir d)) (L1 d x) r)
        ((∑ c : Component I, ∑ k : Component I,
            (fderiv ℝ (fun v => matA1 g j (u₀ y, v) r c) 0 (Pi.single k 1) *
              fderiv ℝ u₀ y (planeDir d) c) • ((projC k).comp L0)) +
          ∑ c : Component I,
            (matA2 g j (u₀ y, 0) r c) • ((projC c).comp (L1 d))) 0 := by
    intro d r
    have hA1 : ∀ c : Component I, HasFDerivAt
        (fun x : S.X p => matA1 g j (u₀ y, L0 x) r c * fderiv ℝ u₀ y (planeDir d) c)
        (∑ k : Component I,
          (fderiv ℝ (fun v => matA1 g j (u₀ y, v) r c) 0 (Pi.single k 1) *
            fderiv ℝ u₀ y (planeDir d) c) • ((projC k).comp L0)) 0 := by
      intro c
      have hm_at : ContDiffAt ℝ ∞ (fun q => matA1 g j q r c) (u₀ y, 0) :=
        (matA1_contDiffOn hg j r c).contDiffAt ((nodeDom_isOpen hg j).mem_nhds hdom0)
      have hv_diff : DifferentiableAt ℝ (fun v => matA1 g j (u₀ y, v) r c) 0 :=
        (hm_at.differentiableAt (by simp)).comp (0 : I.R)
          (f := fun v : I.R => (u₀ y, v)) ((differentiableAt_const (u₀ y)).prod differentiableAt_id)
      have hv_diff0 : HasFDerivAt (fun v => matA1 g j (u₀ y, v) r c)
          (fderiv ℝ (fun v => matA1 g j (u₀ y, v) r c) 0) (L0 0) := by
        simpa [map_zero] using hv_diff.hasFDerivAt
      have hcomp : HasFDerivAt (fun x : S.X p => matA1 g j (u₀ y, L0 x) r c)
          ((fderiv ℝ (fun v => matA1 g j (u₀ y, v) r c) 0).comp L0) 0 :=
        hv_diff0.comp (0 : S.X p) L0.hasFDerivAt
      have hmul := hcomp.mul_const (fderiv ℝ u₀ y (planeDir d) c)
      convert hmul using 1
      ext x
      simp only [projC, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      have hLx : L0 x = ∑ k : Component I, (L0 x k) • (Pi.single k (1 : ℝ) : I.R) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hLx]
      simp only [map_sum, _root_.map_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hA2 : ∀ c : Component I, HasFDerivAt
        (fun x : S.X p => matA2 g j (u₀ y, L0 x) r c * L1 d x c)
        ((matA2 g j (u₀ y, 0) r c) • ((projC c).comp (L1 d))) 0 := by
      intro c
      have hm_at : ContDiffAt ℝ ∞ (fun q => matA2 g j q r c) (u₀ y, 0) :=
        (matA2_contDiffOn hg j r c).contDiffAt ((nodeDom_isOpen hg j).mem_nhds hdom0)
      have hv_diff : DifferentiableAt ℝ (fun v => matA2 g j (u₀ y, v) r c) (L0 0) := by
        simpa [map_zero] using (hm_at.differentiableAt (by simp)).comp (0 : I.R)
          (f := fun v : I.R => (u₀ y, v)) ((differentiableAt_const (u₀ y)).prod differentiableAt_id)
      have h1 : DifferentiableAt ℝ (fun x : S.X p => matA2 g j (u₀ y, L0 x) r c) 0 :=
        hv_diff.comp (0 : S.X p) L0.differentiableAt
      have h2 : HasFDerivAt (fun x : S.X p => L1 d x c) ((projC c).comp (L1 d)) 0 :=
        ((projC c).comp (L1 d)).hasFDerivAt
      have hmul := h1.hasFDerivAt.mul h2
      convert hmul using 1
      ext x
      simp [projC, map_zero]
    exact (HasFDerivAt.sum fun c _ => hA1 c).add (HasFDerivAt.sum fun c _ => hA2 c)
  let linCLM : S.X p →L[ℝ] Vec I := ContinuousLinearMap.pi fun l =>
    match l.1 with
    | ⟨0, _⟩ =>
      (1 / 2 : ℝ) •
        (((∑ c : Component I, ∑ k : Component I,
            (fderiv ℝ (fun v => matA1 g j (u₀ y, v) l.2 c) 0 (Pi.single k 1) *
              fderiv ℝ u₀ y (planeDir 0) c) • ((projC k).comp L0)) +
          ∑ c : Component I,
            (matA2 g j (u₀ y, 0) l.2 c) • ((projC c).comp (L1 0))) -
        (2 * Real.pi) • ∑ c : Component I, (J0Mat g j l.2 c) •
          ((∑ c' : Component I, ∑ k : Component I,
              (fderiv ℝ (fun v => matA1 g j (u₀ y, v) c c') 0 (Pi.single k 1) *
                fderiv ℝ u₀ y (planeDir 1) c') • ((projC k).comp L0)) +
            ∑ c' : Component I,
              (matA2 g j (u₀ y, 0) c c') • ((projC c').comp (L1 1))))
    | ⟨1, _⟩ =>
      (1 / 2 : ℝ) •
        (((∑ c : Component I, ∑ k : Component I,
            (fderiv ℝ (fun v => matA1 g j (u₀ y, v) l.2 c) 0 (Pi.single k 1) *
              fderiv ℝ u₀ y (planeDir 1) c) • ((projC k).comp L0)) +
          ∑ c : Component I,
            (matA2 g j (u₀ y, 0) l.2 c) • ((projC c).comp (L1 1))) +
        (2 * Real.pi)⁻¹ • ∑ c : Component I, (J0Mat g j l.2 c) •
          ((∑ c' : Component I, ∑ k : Component I,
              (fderiv ℝ (fun v => matA1 g j (u₀ y, v) c c') 0 (Pi.single k 1) *
                fderiv ℝ u₀ y (planeDir 0) c') • ((projC k).comp L0)) +
            ∑ c' : Component I,
              (matA2 g j (u₀ y, 0) c c') • ((projC c').comp (L1 0))))
  have hlin_apply : ∀ x : S.X p, linCLM x =
      linNeckExpr g j (u₀ y)
        (fderiv ℝ u₀ y (planeDir 0)) (fderiv ℝ u₀ y (planeDir 1))
        (g.neckField p (S.fld p x) j b y)
        (fderiv ℝ (g.neckField p (S.fld p x) j b) y (planeDir 0))
        (fderiv ℝ (g.neckField p (S.fld p x) j b) y (planeDir 1)) := by
    intro x
    ext ⟨d, r⟩
    fin_cases d <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, linCLM, linNeckExpr, linDir, projC,
        ContinuousLinearMap.pi_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, L0, L1, L0_lin,
        LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1; congr 1
      · congr 1
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => by ring
      · congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        congr 1; congr 1
        refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun k _ => by ring
  have hfd_neck : HasFDerivAt (fun x => g.neckForm p (raw S p t x) j b y) linCLM 0 := by
    have hev : (fun x => g.neckForm p (raw S p t x) j b y) =ᶠ[𝓝 (0 : S.X p)]
        fun x => evalNeckExpr g j (u₀ y)
          (fderiv ℝ u₀ y (planeDir 0)) (fderiv ℝ u₀ y (planeDir 1))
          (L0 x) (L1 0 x) (L1 1 x) := by
      filter_upwards [Metric.ball_mem_nhds (0 : S.X p) hR] with x hx
      rw [mem_ball_zero_iff] at hx
      exact neckForm_raw_eq_evalNeckExpr hg hp hW hx j b hy hu₀_diff hu₀_eq (hξ_diff x)
    refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
    refine hasFDerivAt_pi.mpr fun ⟨d, r⟩ => ?_
    fin_cases d
    · exact (((hdiff_evalDir 0 r).sub
        ((HasFDerivAt.sum fun c _ => (hdiff_evalDir 1 c).const_mul (J0Mat g j r c)).const_mul
          (2 * Real.pi))).const_mul (1 / 2 : ℝ))
    · exact (((hdiff_evalDir 1 r).add
        ((HasFDerivAt.sum fun c _ => (hdiff_evalDir 0 c).const_mul (J0Mat g j r c)).const_mul
          (2 * Real.pi)⁻¹)).const_mul (1 / 2 : ℝ))
  have hdiff_raw_dir : ∀ d : Fin 2,
      DifferentiableAt ℝ
        (fun x => raw S p t x (g.c.cyl p j b y) (g.deriv p (g.c.cyl p j b) y (planeDir d))) 0 := by
    intro d
    let E : I.R →L[ℝ] I.V :=
      LinearMap.toContinuousLinearMap
        ((g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j)).trans (g.nodeFrame j)).symm.toLinearMap
    let proj_d : Vec I →L[ℝ] I.R := ContinuousLinearMap.pi fun r =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 × Component I => ℝ) (d, r)
    have heq : (fun x => raw S p t x (g.c.cyl p j b y)
        (g.deriv p (g.c.cyl p j b) y (planeDir d))) =
        (E.comp proj_d) ∘ (fun x => g.neckForm p (raw S p t x) j b y) := by
      funext x
      change raw S p t x (g.c.cyl p j b y) (g.deriv p (g.c.cyl p j b) y (planeDir d)) =
        ((g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j)).trans (g.nodeFrame j)).symm
          (fun r => ((g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j)).trans (g.nodeFrame j))
            (raw S p t x (g.c.cyl p j b y) (g.deriv p (g.c.cyl p j b) y (planeDir d))) r)
      exact (LinearEquiv.symm_apply_apply _ _).symm
    rw [heq]
    exact (E.comp proj_d).differentiableAt.comp 0 hfd_neck.differentiableAt
  have hdiff_all : ∀ v : ℂ,
      DifferentiableAt ℝ (fun x => raw S p t x (g.c.cyl p j b y) v) 0 := by
    intro v
    have hyw : y ∈ wide (p.1 j) := Cover.valid_mem_wide hy
    have hbij := ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 y hyw).2.2.1
    obtain ⟨u, rfl⟩ := hbij.2 v
    let u' : PlaneCoord := u
    have hu_eq : u' = ∑ d : Fin 2, u' d • planeDir d := (decomp u').symm
    have hdu : g.deriv p (g.c.cyl p j b) y u' =
        ∑ d : Fin 2, u' d • g.deriv p (g.c.cyl p j b) y (planeDir d) := by
      unfold G.deriv
      conv_lhs => rw [hu_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ => _root_.map_smul _ _ _
    have hfn : (fun x => raw S p t x (g.c.cyl p j b y) (g.deriv p (g.c.cyl p j b) y u')) =
        fun x => ∑ d : Fin 2, u' d • raw S p t x (g.c.cyl p j b y)
          (g.deriv p (g.c.cyl p j b) y (planeDir d)) := by
      funext x
      change rawLinearAt S p t x (g.c.cyl p j b y) (g.deriv p (g.c.cyl p j b) y u') = _
      rw [hdu, map_sum]
      refine Finset.sum_congr rfl fun d _ => _root_.map_smul _ _ _
    change DifferentiableAt ℝ (fun x => raw S p t x (g.c.cyl p j b y) (g.deriv p (g.c.cyl p j b) y u')) 0
    rw [hfn]
    exact DifferentiableAt.sum fun d _ => (hdiff_raw_dir d).const_smul (u' d)
  refine ⟨hdiff_all, fun x => ?_⟩
  rw [← hlin_apply x, ← hfd_neck.fderiv]
  ext ⟨d, r⟩
  let A : I.V →L[ℝ] ℝ :=
    (projC r).comp
      (LinearMap.toContinuousLinearMap
        ((g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j)).trans (g.nodeFrame j)).toLinearMap)
  have hcomp_proj :
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 × Component I => ℝ) (d, r)).comp
      (fderiv ℝ (fun z => g.neckForm p (raw S p t z) j b y) 0) =
      A.comp (fderiv ℝ (fun z => raw S p t z (g.c.cyl p j b y)
        (g.deriv p (g.c.cyl p j b) y (planeDir d))) 0) := by
    have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 × Component I => ℝ) (d, r)).hasFDerivAt.comp
      (0 : S.X p) hfd_neck.differentiableAt.hasFDerivAt).fderiv
    have h2 := (A.hasFDerivAt.comp (0 : S.X p) (hdiff_raw_dir d).hasFDerivAt).fderiv
    rw [← h1, ← h2]
    rfl
  have happ := congrArg (fun f : S.X p →L[ℝ] ℝ => f x) hcomp_proj
  exact happ.symm

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders
