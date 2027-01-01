import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex.CompactDiffAux

/-!
Local pointwise cancellation and smooth-coefficient matrix representation of the difference
`targetSec (D_u u) - (B.localOperator b).applySmooth (sourceSec u)` on a chart `b : A`.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Manifold ContDiff BigOperators
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.HoloJet
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalPert

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex

set_option maxHeartbeats 800000

section LocalDiff

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X]
  {W : ClosedSymplectic V X} {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- Combined index type for the zero-order source + linearized perturbation vector. -/
abbrev DiffIdx (ι V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  Option (ι × Fin 2) × Fin (Module.finrank ℝ V)

/-- Local vector of `W^{k-1,2}` model components (source `M.H.source` and linearized perturbation
`deriv (pertComp ...) 0`) on `M.H.core ic`. -/
def diffModelVec {k : ℕ} (M : Model a k 2) (f : Chart M)
    (hdim : M.H.dim = Module.finrank ℝ V) (ic : Fin M.H.count) (u : M.U)
    (y' : PlaneCoord) (q : DiffIdx ι V) : ℝ :=
  match q.1 with
  | none => M.H.source (M.ξ u) ic (finCongr hdim.symm q.2) y'
  | some (i, l_dir) =>
      deriv (fun s : ℝ =>
        pertComp f.toCoordinates f.φ i (a.param i) l_dir ic (finCongr hdim.symm q.2) (s • u) y') 0

/-- Local smooth coefficient matrix expressing `targetSec (D_u u) - applySmooth (sourceSec u)`
in terms of `diffModelVec`. -/
def diffCoeffMat {k : ℕ} (M : Model a k 2) (f : Chart M) {A : Type} [Fintype A]
    (B : CompactNormalizedBundle a.domain.curve.N A (Fin (Module.finrank ℝ V)))
    (b : A) (hdim : M.H.dim = Module.finrank ℝ V) (ic : Fin M.H.count)
    (tr : PlaneCoord → PlaneCoord)
    (Mat : PlaneCoord → Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ)
    (y : PlaneCoord) (p q : DiffIdx ι V) : ℝ :=
  match p.1, q.1 with
  | none, none =>
      (∑ l_dir : Fin 2, ∑ j : Fin (Module.finrank ℝ V),
        Mat y p.2 j * fderiv ℝ tr y (planeDir 0) l_dir *
          dbarLinA M f.toCoordinates ic l_dir (finCongr hdim.symm j) (finCongr hdim.symm q.2) (tr y)) -
      (1 / 2 : ℝ) * (
        fderiv ℝ (fun y' => Mat y' p.2 q.2) y (planeDir 0) +
        ∑ r : Fin (Module.finrank ℝ V),
          B.J.J b y p.2 r * fderiv ℝ (fun y' => Mat y' r q.2) y (planeDir 1) +
        ∑ r : Fin (Module.finrank ℝ V),
          (B.Γ.gamma b y 0 + B.J.J b y * B.Γ.gamma b y 1) p.2 r * Mat y r q.2)
  | none, some (_, l_dir) =>
      Mat y p.2 q.2 * fderiv ℝ tr y (planeDir 0) l_dir
  | some _, _ => 0

/-- Smoothness of `diffCoeffMat` on an open set `Ω` mapped into `coverFitSet M.H ic`. -/
theorem diffCoeffMat_smooth {k : ℕ} (M : Model a k 2) (f : Chart M) {A : Type} [Fintype A]
    (B : CompactNormalizedBundle a.domain.curve.N A (Fin (Module.finrank ℝ V)))
    (b : A) (hdim : M.H.dim = Module.finrank ℝ V) (ic : Fin M.H.count)
    (tr : PlaneCoord → PlaneCoord)
    (Mat : PlaneCoord → Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ)
    {Ω : Set PlaneCoord} (hΩo : IsOpen Ω)
    (hΩt : Ω ⊆ (B.S.chart b).target)
    (hΩfit : MapsTo tr Ω (coverFitSet M.H ic))
    (htr_sm : ∀ r : ℕ, ContDiffOn ℝ r tr Ω)
    (hMat_sm : ∀ r : ℕ, ContDiffOn ℝ r (fun y i j => Mat y i j) Ω) :
    ∀ r : ℕ, ContDiffOn ℝ r (fun y p q => diffCoeffMat M f B b hdim ic tr Mat y p q) Ω := by
  intro r
  have htr_fd : ∀ l_dir : Fin 2, ContDiffOn ℝ r (fun y => fderiv ℝ tr y (planeDir 0) l_dir) Ω := by
    intro l_dir
    have h1 : ContDiffOn ℝ r (fun y => fderiv ℝ tr y) Ω := fun y hy =>
      (((htr_sm (r + 1)).contDiffAt (hΩo.mem_nhds hy)).fderiv_right (by norm_cast)).contDiffWithinAt
    exact (EuclideanSpace.proj l_dir).contDiff.comp_contDiffOn (h1.clm_apply contDiffOn_const)
  have hMat_ij : ∀ i j, ContDiffOn ℝ (r + 1 : ℕ) (fun y => Mat y i j) Ω := fun i j =>
    contDiffOn_pi.1 (contDiffOn_pi.1 (hMat_sm (r + 1)) i) j
  have hMat_r : ∀ i j, ContDiffOn ℝ r (fun y => Mat y i j) Ω := fun i j =>
    contDiffOn_pi.1 (contDiffOn_pi.1 (hMat_sm r) i) j
  have hMat_fd : ∀ (d : Fin 2) i j,
      ContDiffOn ℝ r (fun y => fderiv ℝ (fun y' => Mat y' i j) y (planeDir d)) Ω := by
    intro d i j
    have h1 : ContDiffOn ℝ r (fun y => fderiv ℝ (fun y' => Mat y' i j) y) Ω := fun y hy =>
      (((hMat_ij i j).contDiffAt (hΩo.mem_nhds hy)).fderiv_right (by norm_cast)).contDiffWithinAt
    exact h1.clm_apply contDiffOn_const
  have hJ_sm : ∀ i j, ContDiffOn ℝ r (fun y => B.J.J b y i j) Ω := fun i j =>
    (contDiffOn_pi.1 (contDiffOn_pi.1 (B.J.smooth r b) i) j).mono hΩt
  have hG_sm : ∀ (d : Fin 2) i j, ContDiffOn ℝ r (fun y => B.Γ.gamma b y d i j) Ω := fun d i j =>
    (contDiffOn_pi.1 (contDiffOn_pi.1 (contDiffOn_pi.1 (B.smoothΓ r b) d) i) j).mono hΩt
  rw [contDiffOn_pi]; intro p; rw [contDiffOn_pi]; intro q
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  cases p1 with
  | some _ => exact contDiffOn_const
  | none =>
    cases q1 with
    | some il =>
      simpa [diffCoeffMat] using (hMat_r p2 q2).mul (htr_fd il.2)
    | none =>
      simp only [diffCoeffMat]
      refine ContDiffOn.sub ?_ ?_
      · refine ContDiffOn.sum fun l_dir _ => ContDiffOn.sum fun j _ => ?_
        have hdbar : ContDiffOn ℝ r
            (fun y => dbarLinA M f.toCoordinates ic l_dir (finCongr hdim.symm j) (finCongr hdim.symm q2) (tr y)) Ω :=
          (contDiffOn_dbarLinA M f.toCoordinates ic l_dir (finCongr hdim.symm j) (finCongr hdim.symm q2) r).comp
            (htr_sm r) hΩfit
        exact ((hMat_r p2 j).mul (htr_fd l_dir)).mul hdbar
      · refine contDiffOn_const.mul ((hMat_fd 0 p2 q2).add ?_ |>.add ?_)
        · exact ContDiffOn.sum fun s _ => (hJ_sm p2 s).mul (hMat_fd 1 s q2)
        · refine ContDiffOn.sum fun s _ => ContDiffOn.mul ?_ (hMat_r s q2)
          simp only [Matrix.add_apply, Matrix.mul_apply]
          exact (hG_sm 0 p2 s).add (ContDiffOn.sum fun t _ => (hJ_sm p2 t).mul (hG_sm 1 t s))

/-- Pointwise cancellation at `y ∈ Ω`:
`targetSec (D_u u) b y p2 - (B.localOperator b).applySmooth (sourceSec u b) y p2`
equals `(diffCoeffMat ... y).mulVec (diffModelVec ... (tr y)) (none, p2)`. -/
theorem local_diff_point_identity {k : ℕ} (M : Model a k 2) (f : Chart M) {A : Type} [Fintype A]
    (B : CompactNormalizedBundle a.domain.curve.N A (Fin (Module.finrank ℝ V)))
    (e : ∀ (_ : A) (z : a.domain.curve.N),
      (Fin (Module.finrank ℝ V) → ℝ) ≃L[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)))
    (center : A → X) (basePt : A → a.domain.curve.N)
    (hframe : ∀ b z, z ∈ (B.S.chart b).source →
      a.u (a.domain.curve.ν z) ∈ (chartAt V (center b)).source ∧
      ∀ v, e b z v = cc (V := V) (center b) (a.u (a.domain.curve.ν z))
        (a.u (a.domain.curve.ν z)) ((fr V).symm v))
    (hchart_holo : ∀ b : A,
      (∀ z ∈ (B.S.chart b).source, z ∈ (chartAt ℂ (basePt b)).source ∧
        B.S.chart b z = plane (chartAt ℂ (basePt b) z)) ∧
      (∀ y ∈ (B.S.chart b).target, plane.symm y ∈ (chartAt ℂ (basePt b)).target ∧
        (B.S.chart b).symm y = (chartAt ℂ (basePt b)).symm (plane.symm y)))
    (hJ : ∀ b z, z ∈ (B.S.chart b).source → ∀ v,
      e b z (Matrix.mulVec (B.J.J b (B.S.chart b z)) v) =
        J.ac.endo (a.u (a.domain.curve.ν z)) (e b z v))
    (b : A) (ic : Fin M.H.count)
    (hdim : M.H.dim = Module.finrank ℝ V)
    (F_H : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ))
    (hF_H : ∀ v j, F_H v j = M.H.frame v (finCongr hdim.symm j))
    {Ω : Set PlaneCoord} (hΩo : IsOpen Ω)
    (hΩt : Ω ⊆ (B.S.chart b).target)
    (hΩ_ic : ∀ y ∈ Ω, (B.S.chart b).symm y ∈ (M.H.coord ic).source)
    (hΩ_core : ∀ y ∈ Ω, M.H.coord ic ((B.S.chart b).symm y) ∈ M.H.core ic)
    (Mat : PlaneCoord → Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ)
    (hMat_sm : ∀ r : ℕ, ContDiffOn ℝ r (fun y i j => Mat y i j) Ω)
    (hMat_eq : ∀ y ∈ Ω, ∀ w : TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν ((B.S.chart b).symm y))),
      fr V (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (center b))
          (a.u (a.domain.curve.ν ((B.S.chart b).symm y))) w) =
        (Mat y).mulVec (F_H (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center ic))
          (a.u (a.domain.curve.ν ((B.S.chart b).symm y))) w)))
    (u : M.U) {y : PlaneCoord} (hy : y ∈ Ω)
    (hsrc_eq : ∀ y' ∈ Ω, sourceSec M B e u b y' =
      (Mat y').mulVec (fun j => M.H.source (M.ξ u) ic (finCongr hdim.symm j)
        (M.H.coord ic ((B.S.chart b).symm y'))))
    (htgt_eq : targetSec M B e (fderiv ℝ f.F f.center (u, 0)) b y =
      (Mat y).mulVec (fun j => ∑ l_dir : Fin 2,
        fderiv ℝ (fun y' => M.H.coord ic ((B.S.chart b).symm y')) y (planeDir 0) l_dir *
          M.H.target (M.η (fderiv ℝ f.F f.center (u, 0))) l_dir ic (finCongr hdim.symm j)
            (M.H.coord ic ((B.S.chart b).symm y))))
    (hpert_diff : ∀ (l_dir : Fin 2) (j : Fin M.H.dim) (i : ι),
      DifferentiableAt ℝ
        (fun s : ℝ => pertComp f.toCoordinates f.φ i (a.param i) l_dir ic j (s • u)
          (M.H.coord ic ((B.S.chart b).symm y))) 0)
    (p2 : Fin (Module.finrank ℝ V)) :
    targetSec M B e (fderiv ℝ f.F f.center (u, 0)) b y p2 -
      (B.localOperator b).applySmooth (sourceSec M B e u b) y p2 =
    (Matrix.of (diffCoeffMat M f B b hdim ic (fun y' => M.H.coord ic ((B.S.chart b).symm y')) Mat y)).mulVec
      (diffModelVec M f hdim ic u (M.H.coord ic ((B.S.chart b).symm y))) (none, p2) := by
  let tr : PlaneCoord → PlaneCoord := fun y' => M.H.coord ic ((B.S.chart b).symm y')
  let Φ : PlaneCoord → PlaneCoord :=
    fun y' => M.H.coord ic ((chartAt ℂ (basePt b)).symm (complexOfPlane y'))
  let sH : PlaneCoord → Fin (Module.finrank ℝ V) → ℝ :=
    fun y' j => M.H.source (M.ξ u) ic (finCongr hdim.symm j) (tr y')
  have htr_eq_Φ : ∀ y' ∈ Ω, tr y' = Φ y' := fun y' hy' => by
    simp only [tr, Φ, complexOfPlane_eq_plane_symm, (hchart_holo b).2 y' (hΩt hy')]
  have htr_ev_Φ : tr =ᶠ[𝓝 y] Φ := Filter.eventually_of_mem (hΩo.mem_nhds hy) htr_eq_Φ
  have htr_fd : fderiv ℝ tr y = fderiv ℝ Φ y := htr_ev_Φ.fderiv_eq
  have hy_fit : tr y ∈ coverFitSet M.H ic :=
    ⟨(M.H.compact ic).2 (subset_closure (hΩ_core y hy)),
     M.H.fits ic (tr y) (subset_closure (hΩ_core y hy))⟩
  -- `C^1` regularity of `sH` and `Mat` at `y`
  have htr_diff : DifferentiableAt ℝ tr y := by
    have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞
        (fun x' => (chartAt ℂ (basePt b)).symm (complexOfPlane x')) y := by
      letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
      have hx_tgt : complexOfPlane y ∈ (chartAt ℂ (basePt b)).target := by
        rw [complexOfPlane_eq_plane_symm]; exact ((hchart_holo b).2 y (hΩt hy)).1
      exact ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := basePt b)).contMDiffAt
        ((chartAt ℂ (basePt b)).open_target.mem_nhds hx_tgt)).comp y
        complexOfPlaneCLM.contDiff.contMDiff.contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) ∞ Φ y := by
      letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
      have hx_src : (chartAt ℂ (basePt b)).symm (complexOfPlane y) ∈ (M.H.coord ic).source := by
        rw [complexOfPlane_eq_plane_symm, ← ((hchart_holo b).2 y (hΩt hy)).2]; exact hΩ_ic y hy
      exact ((M.H.smooth ic).contMDiffAt ((M.H.coord ic).open_source.mem_nhds hx_src)).comp y h1
    exact ((contMDiffAt_iff_contDiffAt.1 h2).differentiableAt (by simp)).congr_of_eventuallyEq htr_ev_Φ
  have hsH_diff : ∀ j, DifferentiableAt ℝ (fun y' => sH y' j) y := fun j =>
    (((contDiffOn_source_fitSet M u ic (finCongr hdim.symm j)).contDiffAt
      ((isOpen_coverFitSet M.H ic).mem_nhds hy_fit)).differentiableAt le_rfl).comp y htr_diff
  have hMat_diff : ∀ i j, DifferentiableAt ℝ (fun y' => Mat y' i j) y := fun i j =>
    ((contDiffOn_pi.1 (contDiffOn_pi.1 (hMat_sm 1) i) j).contDiffAt (hΩo.mem_nhds hy)).differentiableAt
      (by simp)
  -- Product rule for `fderiv (sourceSec M B e u b) y (planeDir d) r`
  have hfd_src : ∀ (d : Fin 2) (r : Fin (Module.finrank ℝ V)),
      fderiv ℝ (sourceSec M B e u b) y (planeDir d) r =
        ∑ q : Fin (Module.finrank ℝ V),
          (fderiv ℝ (fun y' => Mat y' r q) y (planeDir d) * sH y q +
            Mat y r q * fderiv ℝ (fun y' => sH y' q) y (planeDir d)) := by
    intro d r
    have hcomp_ev : (fun y' => sourceSec M B e u b y' r) =ᶠ[𝓝 y]
        (fun y' => ∑ q : Fin (Module.finrank ℝ V), Mat y' r q * sH y' q) :=
      Filter.eventually_of_mem (hΩo.mem_nhds hy) fun y' hy' => by
        simpa [Matrix.mulVec, dotProduct, sH, tr] using congrFun (hsrc_eq y' hy') r
    have hdiff_src : DifferentiableAt ℝ (sourceSec M B e u b) y := by
      refine differentiableAt_pi.2 fun i => ?_
      have hsum_d : DifferentiableAt ℝ (fun y' => ∑ q, Mat y' i q * sH y' q) y :=
        DifferentiableAt.sum fun q _ => (hMat_diff i q).mul (hsH_diff q)
      exact hsum_d.congr_of_eventuallyEq (Filter.eventually_of_mem (hΩo.mem_nhds hy) fun y' hy' => by
        simpa [Matrix.mulVec, dotProduct, sH, tr] using congrFun (hsrc_eq y' hy') i)
    have hproj : fderiv ℝ (sourceSec M B e u b) y (planeDir d) r =
        fderiv ℝ (fun y' => sourceSec M B e u b y' r) y (planeDir d) := by
      have hp := (ContinuousLinearMap.proj (R := ℝ) r).hasFDerivAt.comp y hdiff_src.hasFDerivAt
      simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using
        (congrArg (fun L => L (planeDir d)) hp.fderiv).symm
    rw [hproj, hcomp_ev.fderiv_eq]
    have hsum_hfd : HasFDerivAt (fun y' => ∑ q : Fin (Module.finrank ℝ V), Mat y' r q * sH y' q)
        (∑ q : Fin (Module.finrank ℝ V),
          (sH y q • fderiv ℝ (fun y' => Mat y' r q) y +
          Mat y r q • fderiv ℝ (fun y' => sH y' q) y)) y := by
      have hterm : ∀ q : Fin (Module.finrank ℝ V),
          HasFDerivAt (fun y' => Mat y' r q * sH y' q)
            (sH y q • fderiv ℝ (fun y' => Mat y' r q) y +
              Mat y r q • fderiv ℝ (fun y' => sH y' q) y) y := fun q => by
        simpa [smul_eq_mul, add_comm] using
          ((hMat_diff r q).hasFDerivAt.mul (hsH_diff q).hasFDerivAt)
      exact HasFDerivAt.sum fun q _ => hterm q
    rw [hsum_hfd.fderiv]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun q _ => by ring
  -- Conjugation `B.J.J b y * Mat y = Mat y * J_H`
  have hconj := jMat_conj_eq M B e center hframe hJ b ic hdim F_H hF_H y (hΩt hy)
    (hΩ_ic y hy) hy_fit (Mat y) (hMat_eq y hy)
  -- Cauchy-Riemann identity for each `j : Fin (Module.finrank ℝ V)`
  have hcr : ∀ j : Fin (Module.finrank ℝ V),
      fderiv ℝ (fun y' => sH y' j) y (planeDir 0) +
        ∑ q : Fin (Module.finrank ℝ V),
          jMat M ic (tr y) (finCongr hdim.symm j) (finCongr hdim.symm q) *
            fderiv ℝ (fun y' => sH y' q) y (planeDir 1) =
      2 * ∑ l_dir : Fin 2, fderiv ℝ tr y (planeDir 0) l_dir *
        (M.H.target (M.η (fderiv ℝ f.F f.center (u, 0))) l_dir ic (finCongr hdim.symm j) (tr y) -
          (∑ q : Fin (Module.finrank ℝ V),
            dbarLinA M f.toCoordinates ic l_dir (finCongr hdim.symm j) (finCongr hdim.symm q) (tr y) *
              sH y q) -
          ∑ i : ι, deriv (fun s : ℝ =>
            pertComp f.toCoordinates f.φ i (a.param i) l_dir ic (finCongr hdim.symm j) (s • u) (tr y)) 0) := by
    intro j
    have hx_tgt : complexOfPlane y ∈ (chartAt ℂ (basePt b)).target := by
      rw [complexOfPlane_eq_plane_symm]; exact ((hchart_holo b).2 y (hΩt hy)).1
    have hx_src : (chartAt ℂ (basePt b)).symm (complexOfPlane y) ∈ (M.H.coord ic).source := by
      rw [complexOfPlane_eq_plane_symm, ← ((hchart_holo b).2 y (hΩt hy)).2]; exact hΩ_ic y hy
    have hty : M.H.coord ic ((B.S.chart b).symm y) =
        M.H.coord ic ((chartAt ℂ (basePt b)).symm (complexOfPlane y)) := htr_eq_Φ y hy
    have hΦ_core : Φ y ∈ M.H.core ic := by
      rw [← htr_eq_Φ y hy]; exact hΩ_core y hy
    have h0 := holo_chart_crOp_eq M f u ic (finCongr hdim.symm j) (basePt b) hx_tgt hx_src hΦ_core
      (fun l_dir i => by
        have := hpert_diff l_dir (finCongr hdim.symm j) i
        rwa [hty] at this)
    dsimp only at h0
    have hsH_ev : ∀ j', (fun y' => sH y' j') =ᶠ[𝓝 y]
        (fun y' => M.H.source (M.ξ u) ic (finCongr hdim.symm j') (Φ y')) := fun j' =>
      htr_ev_Φ.mono fun y' hy' => by simp only [sH, hy']
    have hsum_j' : ∑ j' : Fin M.H.dim,
          jMat M ic (M.H.coord ic ((chartAt ℂ (basePt b)).symm (complexOfPlane y)))
              (finCongr hdim.symm j) j' *
            fderiv ℝ (fun x' => M.H.source (M.ξ u) ic j'
              (M.H.coord ic ((chartAt ℂ (basePt b)).symm (complexOfPlane x')))) y (planeDir 1) =
        ∑ q : Fin (Module.finrank ℝ V),
          jMat M ic (tr y) (finCongr hdim.symm j) (finCongr hdim.symm q) *
            fderiv ℝ (fun y' => sH y' q) y (planeDir 1) := by
      rw [← Equiv.sum_comp (finCongr hdim.symm)]
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp only [tr]
      rw [← hty, (hsH_ev q).fderiv_eq]
    have hsum_dbar : ∀ l_dir : Fin 2,
        ∑ j' : Fin M.H.dim,
          dbarLinA M f.toCoordinates ic l_dir (finCongr hdim.symm j) j'
              (M.H.coord ic ((chartAt ℂ (basePt b)).symm (complexOfPlane y))) *
            M.H.source (M.ξ u) ic j'
              (M.H.coord ic ((chartAt ℂ (basePt b)).symm (complexOfPlane y))) =
        ∑ q : Fin (Module.finrank ℝ V),
          dbarLinA M f.toCoordinates ic l_dir (finCongr hdim.symm j) (finCongr hdim.symm q) (tr y) *
            sH y q := fun l_dir => by
      rw [← Equiv.sum_comp (finCongr hdim.symm)]
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp only [sH, tr]
      rw [← hty]
    rw [(hsH_ev j).fderiv_eq, ← hsum_j', h0, ← htr_fd]
    congr 1
    refine Finset.sum_congr rfl fun l_dir _ => ?_
    rw [hsum_dbar l_dir]
    dsimp only [tr]
    rw [← hty]
  -- Now expand LHS and RHS and match term-by-term!
  have hRHS : (Matrix.of (diffCoeffMat M f B b hdim ic tr Mat y)).mulVec
        (diffModelVec M f hdim ic u (tr y)) (none, p2) =
      (∑ q : Fin (Module.finrank ℝ V),
        diffCoeffMat M f B b hdim ic tr Mat y (none, p2) (none, q) * sH y q) +
      ∑ i : ι, ∑ l_dir : Fin 2, ∑ q : Fin (Module.finrank ℝ V),
        Mat y p2 q * fderiv ℝ tr y (planeDir 0) l_dir *
          deriv (fun s : ℝ =>
            pertComp f.toCoordinates f.φ i (a.param i) l_dir ic (finCongr hdim.symm q) (s • u) (tr y)) 0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_option]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l_dir _ =>
      Finset.sum_congr rfl fun q _ => rfl
  have hG0 : (∑ x : Fin 2, planeDir 0 x • B.Γ.gamma b y x) = B.Γ.gamma b y 0 := by
    simp [Fin.sum_univ_two, planeDir]
  have hG1 : (∑ x : Fin 2, planeDir 1 x • B.Γ.gamma b y x) = B.Γ.gamma b y 1 := by
    simp [Fin.sum_univ_two, planeDir]
  have hsH_fold : ∀ q, M.H.source (M.ξ u) ic (finCongr hdim.symm q) (tr y) = sH y q :=
    fun _ => rfl
  rw [hRHS, htgt_eq, B.localOperator_applySmooth]
  simp only [zeroOneProjection, BundleConnection.covariantDeriv, hG0, hG1, Pi.smul_apply,
    Pi.add_apply, Matrix.mulVec, dotProduct, smul_eq_mul, hfd_src, hsrc_eq y hy, hsH_fold]
  -- Substitute `B.J.J b y * Mat y = Mat y * J_H` on the `∂₁ sH` double sum
  have hJ_sH : ∑ r : Fin (Module.finrank ℝ V),
        B.J.J b y p2 r * ∑ q : Fin (Module.finrank ℝ V),
          Mat y r q * fderiv ℝ (fun y' => sH y' q) y (planeDir 1) =
      ∑ j : Fin (Module.finrank ℝ V),
        Mat y p2 j * ∑ q : Fin (Module.finrank ℝ V),
          jMat M ic (tr y) (finCongr hdim.symm j) (finCongr hdim.symm q) *
            fderiv ℝ (fun y' => sH y' q) y (planeDir 1) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hcell := congrFun (congrFun hconj p2) q
    simp only [Matrix.mul_apply, Matrix.of_apply] at hcell
    calc ∑ r, B.J.J b y p2 r * (Mat y r q * fderiv ℝ (fun y' => sH y' q) y (planeDir 1))
        = (∑ r, B.J.J b y p2 r * Mat y r q) * fderiv ℝ (fun y' => sH y' q) y (planeDir 1) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
      _ = (∑ j, Mat y p2 j * jMat M ic (tr y) (finCongr hdim.symm j) (finCongr hdim.symm q)) *
            fderiv ℝ (fun y' => sH y' q) y (planeDir 1) := by rw [hcell]
      _ = ∑ j, Mat y p2 j * (jMat M ic (tr y) (finCongr hdim.symm j) (finCongr hdim.symm q) *
            fderiv ℝ (fun y' => sH y' q) y (planeDir 1)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
  -- Expand the `(B.Γ.gamma 0 + J * B.Γ.gamma 1) * Mat * sH` term
  have hGamma : (∑ q, B.Γ.gamma b y 0 p2 q * ∑ t, Mat y q t * sH y t) +
        (∑ r, B.J.J b y p2 r * ∑ q, B.Γ.gamma b y 1 r q * ∑ t, Mat y q t * sH y t) =
      ∑ t, (∑ r, (B.Γ.gamma b y 0 + B.J.J b y * B.Γ.gamma b y 1) p2 r * Mat y r t) * sH y t := by
    simp only [Matrix.add_apply, Matrix.mul_apply, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => by ring
    · conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by ring
  -- Separate first-order `sH` terms from `∂ Mat` and `Γ` terms on the LHS
  have hsplit0 : ∑ q, (fderiv ℝ (fun y' => Mat y' p2 q) y (planeDir 0) * sH y q +
        Mat y p2 q * fderiv ℝ (fun y' => sH y' q) y (planeDir 0)) =
      (∑ q, fderiv ℝ (fun y' => Mat y' p2 q) y (planeDir 0) * sH y q) +
      (∑ q, Mat y p2 q * fderiv ℝ (fun y' => sH y' q) y (planeDir 0)) := Finset.sum_add_distrib
  have hsplit1 : ∑ r, B.J.J b y p2 r *
        ((∑ q, (fderiv ℝ (fun y' => Mat y' r q) y (planeDir 1) * sH y q +
            Mat y r q * fderiv ℝ (fun y' => sH y' q) y (planeDir 1))) +
          ∑ q, B.Γ.gamma b y 1 r q * ∑ t, Mat y q t * sH y t) =
      (∑ q, (∑ r, B.J.J b y p2 r * fderiv ℝ (fun y' => Mat y' r q) y (planeDir 1)) * sH y q) +
      (∑ r, B.J.J b y p2 r * ∑ q, Mat y r q * fderiv ℝ (fun y' => sH y' q) y (planeDir 1)) +
      (∑ r, B.J.J b y p2 r * ∑ q, B.Γ.gamma b y 1 r q * ∑ t, Mat y q t * sH y t) := by
    simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
    congr 2
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by ring
  rw [hsplit0, hsplit1, hJ_sH]
  have hcr_sum : (1 / 2 : ℝ) *
        ((∑ j, Mat y p2 j * fderiv ℝ (fun y' => sH y' j) y (planeDir 0)) +
          ∑ j, Mat y p2 j * ∑ q, jMat M ic (tr y) (finCongr hdim.symm j) (finCongr hdim.symm q) *
            fderiv ℝ (fun y' => sH y' q) y (planeDir 1)) =
      (∑ j, Mat y p2 j * ∑ l_dir : Fin 2, fderiv ℝ tr y (planeDir 0) l_dir *
        M.H.target (M.η (fderiv ℝ f.F f.center (u, 0))) l_dir ic (finCongr hdim.symm j) (tr y)) -
      (∑ q, (∑ l_dir : Fin 2, ∑ j, Mat y p2 j * fderiv ℝ tr y (planeDir 0) l_dir *
        dbarLinA M f.toCoordinates ic l_dir (finCongr hdim.symm j) (finCongr hdim.symm q) (tr y)) * sH y q) -
      (∑ i : ι, ∑ l_dir : Fin 2, ∑ j, Mat y p2 j * fderiv ℝ tr y (planeDir 0) l_dir *
        deriv (fun s : ℝ =>
          pertComp f.toCoordinates f.φ i (a.param i) l_dir ic (finCongr hdim.symm j) (s • u) (tr y)) 0) := by
    rw [← Finset.sum_add_distrib]
    have hstep : ∀ j, Mat y p2 j * fderiv ℝ (fun y' => sH y' j) y (planeDir 0) +
          Mat y p2 j * ∑ q, jMat M ic (tr y) (finCongr hdim.symm j) (finCongr hdim.symm q) *
            fderiv ℝ (fun y' => sH y' q) y (planeDir 1) =
        2 * (Mat y p2 j * ∑ l_dir : Fin 2, fderiv ℝ tr y (planeDir 0) l_dir *
          (M.H.target (M.η (fderiv ℝ f.F f.center (u, 0))) l_dir ic (finCongr hdim.symm j) (tr y) -
            (∑ q, dbarLinA M f.toCoordinates ic l_dir (finCongr hdim.symm j) (finCongr hdim.symm q) (tr y) * sH y q) -
            ∑ i : ι, deriv (fun s : ℝ =>
              pertComp f.toCoordinates f.φ i (a.param i) l_dir ic (finCongr hdim.symm j) (s • u) (tr y)) 0)) := fun j => by
      rw [← mul_add, hcr j]; ring
    simp_rw [hstep, ← Finset.mul_sum]
    have hhalf : (1 / 2 : ℝ) * (2 * ∑ j, Mat y p2 j * ∑ l_dir : Fin 2, fderiv ℝ tr y (planeDir 0) l_dir *
          (M.H.target (M.η (fderiv ℝ f.F f.center (u, 0))) l_dir ic (finCongr hdim.symm j) (tr y) -
            (∑ q, dbarLinA M f.toCoordinates ic l_dir (finCongr hdim.symm j) (finCongr hdim.symm q) (tr y) * sH y q) -
            ∑ i : ι, deriv (fun s : ℝ =>
              pertComp f.toCoordinates f.φ i (a.param i) l_dir ic (finCongr hdim.symm j) (s • u) (tr y)) 0)) =
        ∑ j, Mat y p2 j * ∑ l_dir : Fin 2, fderiv ℝ tr y (planeDir 0) l_dir *
          (M.H.target (M.η (fderiv ℝ f.F f.center (u, 0))) l_dir ic (finCongr hdim.symm j) (tr y) -
            (∑ q, dbarLinA M f.toCoordinates ic l_dir (finCongr hdim.symm j) (finCongr hdim.symm q) (tr y) * sH y q) -
            ∑ i : ι, deriv (fun s : ℝ =>
              pertComp f.toCoordinates f.φ i (a.param i) l_dir ic (finCongr hdim.symm j) (s • u) (tr y)) 0) := by ring
    rw [hhalf]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · congr 1
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext l_dir; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun l_dir _ =>
        Finset.sum_congr rfl fun j _ => by ring
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext l_dir; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l_dir _ =>
        Finset.sum_congr rfl fun j _ => by ring
  -- Combine `hcr_sum` and `hGamma` to finish!
  have htr_def : (fun y' => M.H.coord ic ((B.S.chart b).symm y')) = tr := rfl
  have htr_y : M.H.coord ic ((B.S.chart b).symm y) = tr y := rfl
  have hsH_fold' : ∀ q,
      M.H.source (M.ξ u) ic (finCongr hdim.symm q) (M.H.coord ic ((B.S.chart b).symm y)) = sH y q :=
    fun _ => rfl
  have h12 : ∀ a b : ℝ, (1 / 2 : ℝ) * a * b = (1 / 2 : ℝ) * (a * b) := fun _ _ => mul_assoc _ _ _
  simp only [mul_add] at hcr_sum
  simp only [diffCoeffMat, sub_mul, mul_add, add_mul, h12, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, htr_def, htr_y, hsH_fold']
  linarith [hcr_sum, hGamma]

end LocalDiff

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex
end
