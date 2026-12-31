import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.LiftDeriv
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.TransportDeriv
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.DbarDeriv

/-!
# Full linearized operator on any cover

Combines the `∂̄` linearization (`DbarDeriv`), parallel transport cancellation (`TransportDeriv`),
and perturbation linearization (`LiftDeriv`) into a single smooth elliptic operator `fullOp`
whose action on `H.source (M.ξ v)` plus the smooth inhomogeneous term `η_pert (M.ξ v) (M.coeff e)`
equals `H.target (M.η (fderiv ℝ f.F f.center (v, e))) 0 i` on `chartDomain H i`,
independently of the choice of model `M` and chart `f`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology
open Filter Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.EL

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up

section FullLinear

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- Pointwise evaluation of `H.target (M.η w) 0 i j y` in any cover `H` is a continuous linear
functional on `M.Y`. -/
theorem target_eval_clm_cover {k : ℕ} {p : ℝ} (M : Model a k p) (H : Cover a)
    (i : Fin H.count) (j : Fin H.dim) {y : PlaneCoord} (hy : y ∈ chartDomain H i) :
    ∃ L : M.Y →L[ℝ] ℝ, ∀ w : M.Y, L w = H.target (M.η w) 0 i j y := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, ℂ) 1 a.domain.curve.N := IsManifold.of_le (n := ∞) (mod_cast le_top)
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  set z := (H.coord i).symm y
  obtain ⟨i', hz_src, hy'_core⟩ := M.H.covers z
  set y' := M.H.coord i' z
  have hy'_inv : (M.H.coord i').symm y' = z := (M.H.coord i').left_inv hz_src
  have hz_c' : a.u (a.domain.curve.ν z) ∈ (chartAt V (M.H.center i')).source := by
    have hfit := M.H.fits i' y' (subset_closure hy'_core)
    rwa [hy'_inv] at hfit
  have hclm : ∀ (l' : Fin 2) (j' : Fin M.H.dim),
      ∃ L : M.Y →L[ℝ] ℝ, ∀ w : M.Y, L w = M.H.target (M.η w) l' i' j' y' :=
    fun l' j' => target_eval_clm M l' i' j' hy'_core
  choose L_eval hL_eval using hclm
  -- Tangent vector expansion in `(M.H.coord i')` at `z`.
  let v₀ : TangentSpace 𝓘(ℝ, ℂ) z := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir 0)
  let c_vec : PlaneCoord := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (M.H.coord i') z v₀
  have hv₀_exp : v₀ = ∑ l' : Fin 2, c_vec l' •
      mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i').symm y' (planeDir l') := by
    have hc_exp : c_vec = ∑ l' : Fin 2, c_vec l' • planeDir l' := by
      ext r; fin_cases r <;> simp [Fin.sum_univ_two, planeDir]
    have hev : (M.H.coord i').symm ∘ M.H.coord i' =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem ((M.H.coord i').open_source.mem_nhds hz_src) fun q hq =>
        (M.H.coord i').left_inv hq
    have hd1 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i').symm y' :=
      ((M.H.inv i').mdifferentiableOn (mod_cast le_top)).mdifferentiableAt
        ((M.H.coord i').open_target.mem_nhds ((M.H.coord i').map_source hz_src))
    have hd2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (M.H.coord i') z :=
      ((M.H.smooth i').mdifferentiableOn (mod_cast le_top)).mdifferentiableAt
        ((M.H.coord i').open_source.mem_nhds hz_src)
    have hcid : (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i').symm y').comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (M.H.coord i') z) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) z) := by
      have h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((M.H.coord i').symm ∘ (M.H.coord i')) z =
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i').symm y').comp
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (M.H.coord i') z) :=
        mfderiv_comp z hd1 hd2
      rw [hev.mfderiv_eq, mfderiv_id] at h
      exact h.symm
    have h1 : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i').symm y' c_vec = v₀ :=
      congrArg (fun L => L v₀) hcid
    rw [← h1]
    conv_lhs => rw [hc_exp]
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _
  -- Target chart transition coefficients at `a.u (ν z)`.
  let c_i := chartAt V (H.center i)
  let c_i' := chartAt V (M.H.center i')
  let x := a.u (a.domain.curve.ν z)
  let T_mat : Fin M.H.dim → ℝ := fun j' =>
    H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_i x
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_i'.symm (c_i' x)
        (M.H.frame.symm (Pi.single j' (1 : ℝ))))) j
  refine ⟨∑ l' : Fin 2, ∑ j' : Fin M.H.dim, (c_vec l' * T_mat j') • L_eval l' j', fun w => ?_⟩
  have hlin_w : ∃ Lw : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) x, M.η w z = ⇑Lw :=
    (((M.target (M.η w)).mp ⟨w, rfl⟩).1 z).1
  obtain ⟨Lw, hLw⟩ := hlin_w
  have hvec_exp : ∀ vec : TangentSpace 𝓘(ℝ, V) x,
      H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_i x vec) j =
        ∑ j' : Fin M.H.dim, T_mat j' * M.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_i' x vec) j' := by
    intro vec
    have hev : c_i'.symm ∘ c_i' =ᶠ[𝓝 x] id :=
      Filter.eventually_of_mem (c_i'.open_source.mem_nhds hz_c') fun q hq => c_i'.left_inv hq
    have hd1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c_i'.symm (c_i' x) :=
      ((contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := M.H.center i')).mdifferentiableOn
        (mod_cast le_top)).mdifferentiableAt (c_i'.open_target.mem_nhds (c_i'.map_source hz_c'))
    have hd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c_i' x :=
      ((contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := M.H.center i')).mdifferentiableOn
        (mod_cast le_top)).mdifferentiableAt (c_i'.open_source.mem_nhds hz_c')
    have hcid : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_i'.symm (c_i' x)).comp
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_i' x) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, V) x) := by
      rw [← mfderiv_comp x hd1 hd2, hev.mfderiv_eq, mfderiv_id]
    have hvec1 : vec = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_i'.symm (c_i' x)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_i' x vec) := (congrArg (fun L => L vec) hcid).symm
    set u' : Fin M.H.dim → ℝ := M.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_i' x vec)
    have hu'_exp : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_i' x vec =
        ∑ j' : Fin M.H.dim, u' j' • M.H.frame.symm (Pi.single j' (1 : ℝ)) := by
      have h1 : u' = ∑ j' : Fin M.H.dim, u' j' • (Pi.single j' (1 : ℝ) : Fin M.H.dim → ℝ) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      calc mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_i' x vec = M.H.frame.symm u' :=
            (M.H.frame.symm_apply_apply _).symm
        _ = M.H.frame.symm (∑ j' : Fin M.H.dim, u' j' • (Pi.single j' (1 : ℝ) : Fin M.H.dim → ℝ)) := by
            conv_lhs => rw [h1]
        _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _
    conv_lhs => rw [hvec1, hu'_exp]
    rw [map_sum, map_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [map_smul, map_smul, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  simp only [ContinuousLinearMap.coe_sum', ContinuousLinearMap.coe_smul', Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, hL_eval]
  change _ = H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_i x (M.η w z v₀)) j
  rw [hLw, hv₀_exp, map_sum, map_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [map_smul, map_smul, map_smul, Pi.smul_apply, smul_eq_mul, ← hLw,
    hvec_exp (M.η w z (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i').symm y' (planeDir l'))),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  have hmt : M.H.target (M.η w) l' i' j' y' =
      M.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_i' x
        (M.η w z (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i').symm y' (planeDir l')))) j' := by
    dsimp only [Cover.target, Cover.components, c_i', x]; rw [hy'_inv]
  rw [hmt]; ring

/-- Differentiating `raw` along a ray `(t • v, M.coeff.symm a.param + t • e)` at `t = 0`
recovers `H.target (M.η (fderiv ℝ f.F f.center (v, e))) 0 i` in any cover `H`. -/
theorem hasDerivAt_target_raw_cover {k : ℕ} {p : ℝ} {M : Model a k p} (f : Chart M)
    (H : Cover a) (v : M.U) (e : M.E) (i : Fin H.count)
    {y : PlaneCoord} (hy : y ∈ chartDomain H i) :
    HasDerivAt
      (fun t : ℝ => fun j : Fin H.dim =>
        H.target (raw f.toCoordinates f.φ (t • v, M.coeff.symm a.param + t • e)) 0 i j y)
      (fun j : Fin H.dim => H.target (M.η (fderiv ℝ f.F f.center (v, e))) 0 i j y) 0 := by
  rw [hasDerivAt_pi]
  intro j
  obtain ⟨L, hL⟩ := target_eval_clm_cover M H i j hy
  have hFopen : IsOpen (f.radius ×ˢ (Set.univ : Set M.E)) := f.isOpen.prod isOpen_univ
  have hcenter : f.center ∈ f.radius ×ˢ (Set.univ : Set M.E) := ⟨f.zero_mem, trivial⟩
  have hFd : HasFDerivAt f.F (fderiv ℝ f.F f.center) f.center :=
    ((f.differentiable.contDiffAt (hFopen.mem_nhds hcenter)).differentiableAt (by norm_num)).hasFDerivAt
  let γ : ℝ → M.U × M.E := fun t => (t • v, M.coeff.symm a.param + t • e)
  have hγ0 : γ 0 = f.center := by simp [γ, Chart.center]
  have hγd : HasDerivAt γ (v, e) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have h2 : HasDerivAt (fun t : ℝ => M.coeff.symm a.param + t • e) e 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (M.coeff.symm a.param)).add
        ((hasDerivAt_id (0 : ℝ)).smul_const e)
    simpa [γ] using (h1.hasFDerivAt.prod h2.hasFDerivAt).hasDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => L (f.F (γ t))) (L (fderiv ℝ f.F f.center (v, e))) 0 := by
    have hFd' : HasFDerivAt f.F (fderiv ℝ f.F f.center) (γ 0) := by rwa [hγ0]
    exact L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hFd'.comp_hasDerivAt (0 : ℝ) hγd)
  rw [hL] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_
  have hrad : ∀ᶠ t : ℝ in 𝓝 0, t • v ∈ f.radius :=
    (continuousAt_id.smul continuousAt_const).preimage_mem_nhds
      (by simpa using f.isOpen.mem_nhds f.zero_mem)
  filter_upwards [hrad] with t ht
  rw [hL, f.equation (γ t) ht]

/-- Full first-order linear elliptic operator `dbarOp H i + B_pert`. -/
def fullOp (H : Cover a) (i : Fin H.count)
    (B_pert : PlaneCoord → Matrix (Fin H.dim) (Fin H.dim) ℝ) :
    ChartFirstOrder (Fin H.dim) where
  A := (dbarOp H i).A
  B := fun y => (dbarOp H i).B y + B_pert y

/-- Adding a `C^∞` zeroth-order matrix `B_pert` preserves smooth ellipticity. -/
theorem fullOp_smoothEllipticOn (H : Cover a) (i : Fin H.count)
    (B_pert : PlaneCoord → Matrix (Fin H.dim) (Fin H.dim) ℝ)
    (hB : ∀ r s, ContDiffOn ℝ ∞ (fun y => B_pert y r s) (chartDomain H i)) :
    (fullOp H i B_pert).SmoothEllipticOn (chartDomain H i) := by
  have hd := dbarOp_smoothEllipticOn H i
  refine ⟨hd.1, ?_, hd.2.2⟩
  intro r s m
  have : (fun y => (fullOp H i B_pert).B y r s) =
      fun y => (dbarOp H i).B y r s + B_pert y r s := rfl
  rw [this]
  exact (hd.2.1 r s m).add ((hB r s).of_le
    (by simpa using (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤))))

/-- On `chartDomain H i`, the pointwise value of `H.target (M.η (fderiv f.F f.center (v, e))) 0 i`
equals `(fullOp H i B_pert).applySmooth (H.source (M.ξ v) i) + η_pert (M.ξ v) (M.coeff e)`,
independently of the choice of model `M` and chart `f`. -/
theorem target_deriv_eq_fullOp {k₁ : ℕ} (M₁ : Model a k₁ 2) (b₁ : Chart M₁)
    (H : Cover a) (i : Fin H.count) (l : ℕ) (hl : 2 ≤ l)
    (hb₁_φ : ∀ j : ι, ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M₁.U))
      𝓘(ℝ, DM.TotalModel g (n + (α j).r)) l
      (fun q : a.domain.curve.N × M₁.U => b₁.φ q.2 j (a.domain.curve.ν q.1))
      (Set.univ ×ˢ b₁.radius)) :
    ∃ (B_pert : PlaneCoord → Matrix (Fin H.dim) (Fin H.dim) ℝ)
      (η_pert : (∀ c : a.domain.curve.C, TangentSpace 𝓘(ℝ, V) (a.u c)) →
        (∀ j : ι, (α j).E) → PlaneCoord → Fin H.dim → ℝ),
      (fullOp H i B_pert).SmoothEllipticOn (chartDomain H i) ∧
      (∀ ξ_sec e_sec, ContDiffOn ℝ (l - 2 : ℕ) (η_pert ξ_sec e_sec) (chartDomain H i)) ∧
      (∀ {k : ℕ} {p : ℝ} (M : Model a k p) (f : Chart M) (v : M.U) (e : M.E)
        {y : PlaneCoord} (hy : y ∈ chartDomain H i),
        (fun j => H.target (M.η (fderiv ℝ f.F f.center (v, e))) 0 i j y) =
          (fullOp H i B_pert).applySmooth (fun x j => H.source (M.ξ v) i j x) y +
          η_pert (M.ξ v) (M.coeff e) y) := by
  obtain ⟨B_pert, η_pert, hB_cd, hη_cd, hpert_d⟩ := exists_pert_decomp M₁ b₁ H i l hl hb₁_φ
  refine ⟨B_pert, η_pert, fullOp_smoothEllipticOn H i B_pert hB_cd, hη_cd, ?_⟩
  intro k p M f v e y hy
  set z := (H.coord i).symm y
  set v₀ := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir 0)
  have hξ_cd : ∀ j : Fin H.dim, ContDiffAt ℝ 1 (H.source (M.ξ v) i j) y := fun j =>
    (source_contDiffOn_cover M H v i j).contDiffAt ((isOpen_chartDomain H i).mem_nhds hy)
  have hd_dbar := hasDerivAt_normalizedDbar_zero f H i v hy hξ_cd
  have hd_pert := hpert_d M f v e hy
  have hd_sum := hd_dbar.add hd_pert
  let R : ℝ → V := fun t =>
    normalizedDbar J a.domain.curve.surface a.domain.curve.ν (vary f.toCoordinates (t • v)) z v₀ +
    ∑ j : ι, (α j).pulledForm a.domain (vary f.toCoordinates (t • v))
      (f.φ (t • v) j) (a.param j + t • M.coeff e j) z v₀
  have hR0 : R 0 = 0 := by
    have hres : GW.residual
        (normalizedDbar J a.domain.curve.surface a.domain.curve.ν (vary f.toCoordinates ((0 : ℝ) • v)))
        (fun j => (α j).pulled a.domain (vary f.toCoordinates ((0 : ℝ) • v)) (f.φ ((0 : ℝ) • v) j))
        (fun j => a.param j + (0 : ℝ) • M.coeff e j) = 0 := by
      have aux : ∀ u : a.domain.curve.C → X, u = a.u → GW.residual
          (normalizedDbar J a.domain.curve.surface a.domain.curve.ν u)
          (fun j => (α j).pulled a.domain u (f.φ ((0 : ℝ) • v) j))
          (fun j => a.param j + (0 : ℝ) • M.coeff e j) = 0 := by
        rintro _ rfl
        simp only [zero_smul, add_zero, f.extendsMap.1]
        exact a.equation
      exact aux _ (by rw [zero_smul]; exact vary_zero f.toCoordinates)
    have hpt := congrFun (congrFun hres z) v₀
    simpa [R, GW.residual, ThickeningDatum.pulled, Finset.sum_apply] using hpt
  have hd_R_frame : HasDerivAt
      (fun t : ℝ => H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i))
        (f.exp (a.u (a.domain.curve.ν z)) (M.ξ (t • v) (a.domain.curve.ν z))) (R t)))
      ((fullOp H i B_pert).applySmooth (fun x j => H.source (M.ξ v) i j x) y +
        η_pert (M.ξ v) (M.coeff e) y) 0 := by
    have hrhs : (dbarOp H i).applySmooth (fun x j => H.source (M.ξ v) i j x) y +
        ((B_pert y).mulVec (fun r => H.source (M.ξ v) i r y) + η_pert (M.ξ v) (M.coeff e) y) =
        (fullOp H i B_pert).applySmooth (fun x j => H.source (M.ξ v) i j x) y +
        η_pert (M.ξ v) (M.coeff e) y := by
      ext r
      simp only [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, fullOp, Pi.add_apply,
        Matrix.add_mulVec]
      ring
    rw [hrhs] at hd_sum
    refine hd_sum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [R, vary]
    rw [map_add, map_add]
  have hd_R : HasDerivAt
      (fun t : ℝ => mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i))
        (f.exp (a.u (a.domain.curve.ν z)) (M.ξ (t • v) (a.domain.curve.ν z))) (R t))
      (H.frame.symm ((fullOp H i B_pert).applySmooth (fun x j => H.source (M.ξ v) i j x) y +
        η_pert (M.ξ v) (M.coeff e) y)) 0 := by
    simpa [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
      H.frame.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd_R_frame
  have hd_tr := hasDerivAt_transport_zero f z v (H.center i) hy.2 hR0 hd_R
  have hd_tr_frame : HasDerivAt
      (fun t : ℝ => H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i))
        (a.u (a.domain.curve.ν z))
        (f.transport (a.u (a.domain.curve.ν z)) (M.ξ (t • v) (a.domain.curve.ν z)) (R t))))
      ((fullOp H i B_pert).applySmooth (fun x j => H.source (M.ξ v) i j x) y +
        η_pert (M.ξ v) (M.coeff e) y) 0 := by
    simpa [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using
      H.frame.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd_tr
  have hd_raw := hasDerivAt_target_raw_cover f H v e i hy
  have hraw_eq : (fun t : ℝ => fun j : Fin H.dim =>
      H.target (raw f.toCoordinates f.φ (t • v, M.coeff.symm a.param + t • e)) 0 i j y) =
      (fun t : ℝ => H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i))
        (a.u (a.domain.curve.ν z))
        (f.transport (a.u (a.domain.curve.ν z)) (M.ξ (t • v) (a.domain.curve.ν z)) (R t)))) := by
    funext t j
    dsimp only [Cover.target, Cover.components, raw, GW.residual, R, z, v₀]
    congr 3
    have hcoeff : ∀ j' : ι, M.coeff (M.coeff.symm a.param + t • e) j' =
        a.param j' + t • M.coeff e j' := fun j' => by
      rw [map_add, map_smul, LinearEquiv.apply_symm_apply]; rfl
    simp only [hcoeff, Pi.add_apply, Finset.sum_apply, ThickeningDatum.pulled,
      LinearMap.coe_mk, AddHom.coe_mk]
  rw [hraw_eq] at hd_raw
  exact hd_raw.unique hd_tr_frame

end FullLinear

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
