import ImplicitAtlas.Specs.Full.EL.FloerGluingChoiceIndepSplit
import ImplicitAtlas.Specs.Full.EL.FloerGluingSurjSplit

/-!
# Analytical Primitives for the Scaled Glued Right Inverse (`StabHom.RightInv`)

Provides four self-contained building blocks:
1. `exists_bounded_rightInv` and `exists_single_rightInv`: Hahn–Banach bounded right inverse
   for any surjective continuous linear map with finite-dimensional kernel between Banach spaces
   (in particular, `augmented m.op C.L` for a single Floer datum `m` and stabilization `C`).
2. `mkAntiLinear`: canonical `(0, 1)`-form determined by its `∂_s` (`planeDir 1`) component.
3. `tubeTransport`: smooth fibre transport along a `FloerTube A` via `d(A.exp t) ∘ d(A.log t)`.
4. `exists_neumann_rightInv`: Neumann series inversion under an equivalent norm `N` with
   contraction `N (D (Q y) - y) ≤ (1 / 2) * N y`, yielding `D (Q z) = y` with `N z ≤ 2 * N y`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvBase

open Filter Topology Set Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open scoped Manifold ContDiff

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

private theorem normed_t2Space (E : Type*) [NormedAddCommGroup E] : T2Space E :=
  ⟨fun x y hxy => by
    have hd : 0 < dist x y := dist_pos.2 hxy
    refine ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
      Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self (by linarith),
      Metric.mem_ball_self (by linarith), Set.disjoint_left.2 fun z hx hy => ?_⟩
    have h1 : dist z x < dist x y / 2 := Metric.mem_ball.1 hx
    have h2 : dist z y < dist x y / 2 := Metric.mem_ball.1 hy
    have h3 : dist x y ≤ dist x z + dist z y := dist_triangle x z y
    rw [dist_comm x z] at h3
    linarith⟩

/-! ### 1. Bounded right inverse via Hahn–Banach complement of a finite-dimensional kernel -/

section RightInv

/-- Every surjective continuous linear map between Banach spaces with finite-dimensional kernel
admits a bounded linear right inverse. -/
theorem exists_bounded_rightInv {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (A : W →L[ℝ] Y) (hsurj : Function.Surjective A)
    (hfin : FiniteDimensional ℝ (LinearMap.ker A.toLinearMap)) :
    ∃ Q : Y →L[ℝ] W, ∀ y : Y, A (Q y) = y := by
  let K : Submodule ℝ W := LinearMap.ker A.toLinearMap
  haveI : FiniteDimensional ℝ K := hfin
  haveI : Module.Free ℝ K := Module.Free.of_divisionRing ℝ K
  haveI : T2Space K := normed_t2Space K
  haveI : T2Space W := normed_t2Space W
  let b := Module.finBasis ℝ K
  let ι := Fin (Module.finrank ℝ K)
  have hex : ∀ i : ι, ∃ f : W →L[ℝ] ℝ, ∀ x : K, f x = b.coord i x := by
    intro i
    let g : K →L[ℝ] ℝ := ⟨b.coord i, (b.coord i).continuous_of_finiteDimensional⟩
    obtain ⟨f, hf, _⟩ := exists_extension_norm_eq K g
    exact ⟨f, hf⟩
  choose f hf using hex
  let P : W →L[ℝ] W := ∑ i : ι, (f i).smulRight (b i : W)
  have hP_apply : ∀ w : W, P w = ∑ i : ι, f i w • (b i : W) := fun w => by
    simp [P, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]
  have hP_mem : ∀ w : W, P w ∈ K := fun w => by
    rw [hP_apply]
    exact Submodule.sum_mem K fun i _ => Submodule.smul_mem K (f i w) (b i).2
  have hP_fix : ∀ x : K, P (x : W) = (x : W) := fun x => by
    rw [hP_apply]
    have hsum : (∑ i : ι, (b.coord i x) • (b i : W)) = ((∑ i : ι, (b.coord i x) • b i : K) : W) := by
      simp
    have hrepr : (∑ i : ι, (b.coord i x) • b i) = x := by
      simpa [Basis.coord_apply] using b.sum_repr x
    calc
      ∑ i : ι, f i (x : W) • (b i : W)
          = ∑ i : ι, (b.coord i x) • (b i : W) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hf i x]
      _ = ((∑ i : ι, (b.coord i x) • b i : K) : W) := hsum
      _ = (x : W) := by rw [hrepr]
  let M : Submodule ℝ W := LinearMap.ker P.toLinearMap
  have hM_closed : IsClosed (M : Set W) := by
    have hEq : (M : Set W) = P ⁻¹' ({0} : Set W) := rfl
    rw [hEq]
    exact isClosed_singleton.preimage P.continuous
  haveI : CompleteSpace M := hM_closed.completeSpace_coe
  let AM : M →L[ℝ] Y := A.comp M.subtypeL
  have hAM_ker : LinearMap.ker AM.toLinearMap = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hAx : A (x : W) = 0 := hx
    have hxK : (x : W) ∈ K := hAx
    have hPx : P (x : W) = (x : W) := hP_fix ⟨x, hxK⟩
    have hPx0 : P (x : W) = 0 := x.2
    exact Subtype.ext (hPx.symm.trans hPx0)
  have hAM_range : LinearMap.range AM.toLinearMap = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    obtain ⟨w, hw⟩ := hsurj y
    let w' : W := w - P w
    have hw'M : w' ∈ M := by
      change P (w - P w) = 0
      rw [map_sub, hP_fix ⟨P w, hP_mem w⟩, sub_self]
    refine ⟨⟨w', hw'M⟩, ?_⟩
    change A (w - P w) = y
    have hAP : A (P w) = 0 := hP_mem w
    rw [map_sub, hw, hAP, sub_zero]
  let e : M ≃L[ℝ] Y := ContinuousLinearEquiv.ofBijective AM hAM_ker hAM_range
  refine ⟨M.subtypeL.comp e.symm.toContinuousLinearMap, fun y => ?_⟩
  change AM (e.symm y) = y
  exact ContinuousLinearEquiv.ofBijective_apply_symm_apply AM hAM_ker hAM_range y

/-- Every single Floer datum `m` with a compactly supported stabilization `C` admits a bounded
right inverse `Q : m.Y →L[ℝ] Aux C.n × m.W` to `augmented m.op C.L`. -/
theorem exists_single_rightInv {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) (C : FloerCompactStabilization m) :
    ∃ Q : m.Y →L[ℝ] Aux C.n × m.W, ∀ y : m.Y, stabilizedValue m.op C.L (Q y) = y := by
  have hfin : FiniteDimensional ℝ (LinearMap.ker (augmented m.op C.L).toLinearMap) :=
    stabilized_finite m.op C.L m.fredholm
  exact exists_bounded_rightInv (augmented m.op C.L) C.surj hfin

end RightInv

/-! ### 2. Canonical `(0, 1)`-forms from their `∂_s` component -/

section AntiLinear

/-- The unique `(J, j)`-anti-linear map `PlaneCoord →L[ℝ] T.E` sending `planeDir 1` (`∂_s`)
to `v` and `planeDir 0` (`∂_t`) to `-J.endo x v`. -/
def mkAntiLinear {T : FloerTarget} (J : AlmostComplexStructure T.I T.M)
    (x : T.M) (v : TangentSpace T.I x) : PlaneCoord →L[ℝ] T.E :=
  (EuclideanSpace.proj (1 : Fin 2)).smulRight v -
    (EuclideanSpace.proj (0 : Fin 2)).smulRight (J.endo x v)

@[simp]
theorem mkAntiLinear_apply {T : FloerTarget} (J : AlmostComplexStructure T.I T.M)
    (x : T.M) (v : TangentSpace T.I x) (w : PlaneCoord) :
    mkAntiLinear J x v w = w 1 • v - w 0 • J.endo x v := rfl

@[simp]
theorem mkAntiLinear_dir1 {T : FloerTarget} (J : AlmostComplexStructure T.I T.M)
    (x : T.M) (v : TangentSpace T.I x) :
    mkAntiLinear J x v (planeDir 1) = v := by
  simp [mkAntiLinear_apply, planeDir]

@[simp]
theorem mkAntiLinear_dir0 {T : FloerTarget} (J : AlmostComplexStructure T.I T.M)
    (x : T.M) (v : TangentSpace T.I x) :
    mkAntiLinear J x v (planeDir 0) = -J.endo x v := by
  simp [mkAntiLinear_apply, planeDir]

theorem mkAntiLinear_rot {T : FloerTarget} (J : AlmostComplexStructure T.I T.M)
    (x : T.M) (v : TangentSpace T.I x) (w : PlaneCoord) :
    mkAntiLinear J x v (planeRot w) = -J.endo x (mkAntiLinear J x v w) := by
  have h0 : planeRot w 0 = w 1 := by simp [planeRot, planeDir]
  have h1 : planeRot w 1 = -w 0 := by simp [planeRot, planeDir]
  rw [mkAntiLinear_apply, h0, h1, mkAntiLinear_apply, map_sub, map_smul, map_smul, J.sq x v]
  module

theorem mkAntiLinear_eq_of_antiLinear {T : FloerTarget} (J : AlmostComplexStructure T.I T.M)
    (x : T.M) (L : PlaneCoord →L[ℝ] T.E)
    (hL : ∀ w : PlaneCoord, L (planeRot w) = -J.endo x (L w)) :
    mkAntiLinear J x (L (planeDir 1)) = L := by
  ext w
  have hw : w = w 0 • planeDir 0 + w 1 • planeDir 1 := by
    ext i
    fin_cases i <;> simp [planeDir]
  have hrot1 : planeRot (planeDir 1) = planeDir 0 := by
    ext i
    fin_cases i <;> simp [planeRot, planeDir]
  have hL0 : L (planeDir 0) = -J.endo x (L (planeDir 1)) := by
    rw [← hrot1]
    exact hL (planeDir 1)
  conv_rhs => rw [hw]
  rw [map_add, map_smul, map_smul, hL0, mkAntiLinear_apply]
  module

theorem mkAntiLinear_zero {T : FloerTarget} (J : AlmostComplexStructure T.I T.M) (x : T.M) :
    mkAntiLinear J x 0 = 0 := by
  ext w
  simp [mkAntiLinear_apply]

theorem mkAntiLinear_add {T : FloerTarget} (J : AlmostComplexStructure T.I T.M)
    (x : T.M) (v₁ v₂ : TangentSpace T.I x) :
    mkAntiLinear J x (v₁ + v₂) = mkAntiLinear J x v₁ + mkAntiLinear J x v₂ := by
  ext w
  simp only [mkAntiLinear_apply, ContinuousLinearMap.add_apply, map_add]
  module

theorem mkAntiLinear_smul {T : FloerTarget} (J : AlmostComplexStructure T.I T.M)
    (x : T.M) (c : ℝ) (v : TangentSpace T.I x) :
    mkAntiLinear J x (c • v) = c • mkAntiLinear J x v := by
  ext w
  simp only [mkAntiLinear_apply, ContinuousLinearMap.smul_apply, map_smul]
  module

end AntiLinear

/-! ### 3. Fibre transport along a `FloerTube` -/

section TubeTransport

/-- Fibrewise linear transport from `T_x M` to `T_y M` induced by a `FloerTube A` at time `t`. -/
def tubeTransport {T : FloerTarget} {q : FloerEnd T} (A : FloerTube q)
    (t : FloerTime) (x y : T.M) : TangentSpace T.I x →L[ℝ] TangentSpace T.I y :=
  (mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp t) (A.log t y)).comp
    (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) x)

theorem isOpen_tube_dom {T : FloerTarget} {q : FloerEnd T} (A : FloerTube q) (t : FloerTime) :
    IsOpen (A.dom t) := by
  obtain ⟨r, rfl⟩ := Quotient.exists_rep t
  have hcont : Continuous (fun v : Fin A.n → ℝ => (r, v)) := continuous_const.prod_mk continuous_id
  exact A.openDom.preimage hcont

theorem isOpen_tube_image {T : FloerTarget} {q : FloerEnd T} (A : FloerTube q) (t : FloerTime) :
    IsOpen (A.image t) := by
  obtain ⟨r, rfl⟩ := Quotient.exists_rep t
  have hcont : Continuous (fun x : T.M => (r, x)) := continuous_const.prod_mk continuous_id
  exact A.openImage.preimage hcont

theorem mdifferentiableAt_tube_exp {T : FloerTarget} {q : FloerEnd T} (A : FloerTube q)
    (t : FloerTime) {v : Fin A.n → ℝ} (hv : v ∈ A.dom t) :
    MDifferentiableAt 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp t) v := by
  obtain ⟨r, rfl⟩ := Quotient.exists_rep t
  have hmem : (r, v) ∈ {z : ℝ × (Fin A.n → ℝ) | z.2 ∈ A.dom (z.1 : FloerTime)} := hv
  have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) T.I
      (fun z : ℝ × (Fin A.n → ℝ) => A.exp (z.1 : FloerTime) z.2) (r, v) :=
    (A.smoothExp.contMDiffAt (A.openDom.mem_nhds hmem)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, Fin A.n → ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ))
      (fun u : Fin A.n → ℝ => (r, u)) v :=
    (mdifferentiableAt_const (c := r)).prod_mk mdifferentiableAt_id
  exact h1.comp v h2

theorem mdifferentiableAt_tube_log {T : FloerTarget} {q : FloerEnd T} (A : FloerTube q)
    (t : FloerTime) {x : T.M} (hx : x ∈ A.image t) :
    MDifferentiableAt T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) x := by
  obtain ⟨r, rfl⟩ := Quotient.exists_rep t
  have hmem : (r, x) ∈ {z : ℝ × T.M | z.2 ∈ A.image (z.1 : FloerTime)} := hx
  have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod T.I) 𝓘(ℝ, Fin A.n → ℝ)
      (fun z : ℝ × T.M => A.log (z.1 : FloerTime) z.2) (r, x) :=
    (A.smoothLog.contMDiffAt (A.openImage.mem_nhds hmem)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt T.I (𝓘(ℝ, ℝ).prod T.I) (fun y : T.M => (r, y)) x :=
    (mdifferentiableAt_const (c := r)).prod_mk mdifferentiableAt_id
  exact h1.comp x h2

theorem tubeTransport_self {T : FloerTarget} {q : FloerEnd T} (A : FloerTube q)
    (t : FloerTime) {x : T.M} (hx : x ∈ A.image t) :
    tubeTransport A t x x = ContinuousLinearMap.id ℝ (TangentSpace T.I x) := by
  have hlog : MDifferentiableAt T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) x :=
    mdifferentiableAt_tube_log A t hx
  have hexp : MDifferentiableAt 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp t) (A.log t x) :=
    mdifferentiableAt_tube_exp A t (A.exp_log t x hx).1
  have hcomp : tubeTransport A t x x = mfderiv T.I T.I (A.exp t ∘ A.log t) x :=
    (mfderiv_comp x hexp hlog).symm
  have hev : (A.exp t ∘ A.log t) =ᶠ[𝓝 x] id := by
    filter_upwards [(isOpen_tube_image A t).mem_nhds hx] with y hy
    exact (A.exp_log t y hy).2
  rw [hcomp, hev.mfderiv_eq, mfderiv_id]

theorem mfderiv_log_comp_exp {T : FloerTarget} {q : FloerEnd T} (A : FloerTube q)
    (t : FloerTime) {v : Fin A.n → ℝ} (hv : v ∈ A.dom t) :
    (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) (A.exp t v)).comp
      (mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp t) v) =
      ContinuousLinearMap.id ℝ (Fin A.n → ℝ) := by
  have hexp : MDifferentiableAt 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp t) v :=
    mdifferentiableAt_tube_exp A t hv
  have hlog : MDifferentiableAt T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) (A.exp t v) :=
    mdifferentiableAt_tube_log A t (A.log_exp t v hv).1
  have hcomp := (mfderiv_comp v hlog hexp).symm
  have hev : (A.log t ∘ A.exp t) =ᶠ[𝓝 v] id := by
    filter_upwards [(isOpen_tube_dom A t).mem_nhds hv] with u hu
    exact (A.log_exp t u hu).2
  rw [hcomp, hev.mfderiv_eq, mfderiv_id]
  rfl

theorem mfderiv_log_tubeTransport {T : FloerTarget} {q : FloerEnd T} (A : FloerTube q)
    (t : FloerTime) (x : T.M) {y : T.M} (hy : y ∈ A.image t) (v : TangentSpace T.I x) :
    mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) y (tubeTransport A t x y v) =
      mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) x v := by
  have hdom : A.log t y ∈ A.dom t := (A.exp_log t y hy).1
  have hexp_eq : A.exp t (A.log t y) = y := (A.exp_log t y hy).2
  have hcancel := mfderiv_log_comp_exp A t hdom
  rw [hexp_eq] at hcancel
  have h1 := ContinuousLinearMap.ext_iff.mp hcancel
    (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) x v)
  simpa [tubeTransport] using h1

theorem tubeTransport_comp {T : FloerTarget} {q : FloerEnd T} (A : FloerTube q)
    (t : FloerTime) (x : T.M) {y : T.M} (hy : y ∈ A.image t) (z : T.M) :
    (tubeTransport A t y z).comp (tubeTransport A t x y) = tubeTransport A t x z := by
  ext v
  simp only [ContinuousLinearMap.comp_apply]
  change (mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp t) (A.log t z))
      ((mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) y) (tubeTransport A t x y v)) =
    (mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp t) (A.log t z))
      ((mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) x) v)
  rw [mfderiv_log_tubeTransport A t x hy v]

end TubeTransport

/-! ### 4. Abstract Neumann series right inverse under an equivalent norm -/

section Neumann

/-- If `Q : Y →L[ℝ] W` is an approximate right inverse to `D : W →L[ℝ] Y` with residual
contraction `N (D (Q y) - y) ≤ (1 / 2) * N y` in a norm `N` equivalent to `‖·‖` on a Banach
space `Y`, then every `y : Y` has a Neumann-corrected preimage `z : Y` with `D (Q z) = y` and
`N z ≤ 2 * N y`. -/
theorem exists_neumann_rightInv {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (D : W →L[ℝ] Y) (Q : Y →L[ℝ] W) (N : Y → ℝ)
    (hN_nonneg : ∀ y, 0 ≤ N y)
    (hN_add : ∀ y₁ y₂, N (y₁ + y₂) ≤ N y₁ + N y₂)
    (hN_neg : ∀ y, N (-y) = N y)
    (C₁ C₂ : ℝ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hN_low : ∀ y, ‖y‖ ≤ C₁ * N y)
    (hN_high : ∀ y, N y ≤ C₂ * ‖y‖)
    (hcontract : ∀ y, N (D (Q y) - y) ≤ (1 / 2) * N y)
    (y : Y) :
    ∃ z : Y, D (Q z) = y ∧ N z ≤ 2 * N y := by
  haveI : T2Space Y := normed_t2Space Y
  let E : Y →L[ℝ] Y := ContinuousLinearMap.id ℝ Y - D.comp Q
  have hE_step : ∀ u : Y, N (E u) ≤ (1 / 2) * N u := by
    intro u
    have hEq : E u = -(D (Q u) - u) := by
      simp [E]
    rw [hEq, hN_neg]
    exact hcontract u
  have hE_iter : ∀ n : ℕ, N (E^[n] y) ≤ (1 / 2 : ℝ) ^ n * N y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      calc
        N (E (E^[n] y)) ≤ (1 / 2) * N (E^[n] y) := hE_step _
        _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ n * N y) := by linarith
        _ = (1 / 2 : ℝ) ^ (n + 1) * N y := by ring
  have hnorm_iter : ∀ n : ℕ, ‖E^[n] y‖ ≤ (C₁ * N y) * (1 / 2 : ℝ) ^ n := fun n => by
    calc
      ‖E^[n] y‖ ≤ C₁ * N (E^[n] y) := hN_low _
      _ ≤ C₁ * ((1 / 2 : ℝ) ^ n * N y) := mul_le_mul_of_nonneg_left (hE_iter n) hC₁.le
      _ = (C₁ * N y) * (1 / 2 : ℝ) ^ n := by ring
  have hsum_geom : Summable (fun n : ℕ => (C₁ * N y) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left (C₁ * N y)
  have hsum_norm : Summable (fun n : ℕ => ‖E^[n] y‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_iter hsum_geom
  have hsum : Summable (fun n : ℕ => E^[n] y) := hsum_norm.of_norm
  let z : Y := ∑' n : ℕ, E^[n] y
  have hEz : E z = ∑' n : ℕ, E^[n + 1] y := by
    have h1 : HasSum (fun n : ℕ => E (E^[n] y)) (E z) :=
      hsum.hasSum.map E.toLinearMap E.continuous
    have h2 : (fun n : ℕ => E (E^[n] y)) = (fun n : ℕ => E^[n + 1] y) := by
      funext n
      exact (Function.iterate_succ_apply' E n y).symm
    rw [h2] at h1
    exact h1.tsum_eq.symm
  have hz_eq : z = y + E z := by
    rw [hEz]
    simpa [z] using tsum_eq_zero_add hsum
  have hDQz : D (Q z) = y := by
    have hdef : E z = z - D (Q z) := rfl
    calc
      D (Q z) = z - E z := by rw [hdef]; abel
      _ = (y + E z) - E z := by rw [← hz_eq]
      _ = y := by abel
  have hN_part : ∀ K : ℕ, N (∑ n ∈ Finset.range K, E^[n] y) ≤ 2 * N y := by
    intro K
    have h1 : ∀ M : ℕ, N (∑ n ∈ Finset.range M, E^[n] y) ≤
        (∑ n ∈ Finset.range M, (1 / 2 : ℝ) ^ n) * N y := by
      intro M
      induction M with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, zero_mul]
        have h0 : N (0 : Y) ≤ C₂ * ‖(0 : Y)‖ := hN_high 0
        simpa using h0
      | succ M ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, add_mul]
        exact (hN_add _ _).trans (add_le_add ih (hE_iter M))
    have hgeom : (∑ n ∈ Finset.range K, (1 / 2 : ℝ) ^ n) ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
      have heq : ((1 / 2 : ℝ) ^ K - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ K := by ring
      linarith
    exact (h1 K).trans (mul_le_mul_of_nonneg_right hgeom (hN_nonneg y))
  have hNz : N z ≤ 2 * N y := by
    have htend : Tendsto (fun K : ℕ => ∑ n ∈ Finset.range K, E^[n] y) atTop (𝓝 z) :=
      hsum.hasSum.tendsto_sum_nat
    have hbound : ∀ K : ℕ, N z ≤ 2 * N y + C₂ * ‖z - ∑ n ∈ Finset.range K, E^[n] y‖ := by
      intro K
      have hdecomp : z = (∑ n ∈ Finset.range K, E^[n] y) + (z - ∑ n ∈ Finset.range K, E^[n] y) := by
        abel
      calc
        N z ≤ N (∑ n ∈ Finset.range K, E^[n] y) + N (z - ∑ n ∈ Finset.range K, E^[n] y) := by
              conv_lhs => rw [hdecomp]
              exact hN_add _ _
        _ ≤ 2 * N y + C₂ * ‖z - ∑ n ∈ Finset.range K, E^[n] y‖ :=
              add_le_add (hN_part K) (hN_high _)
    have hsub : Tendsto (fun K : ℕ => z - ∑ n ∈ Finset.range K, E^[n] y) atTop (𝓝 (0 : Y)) := by
      have h := (tendsto_const_nhds (x := z)).sub htend
      rwa [sub_self] at h
    have hnorm : Tendsto (fun K : ℕ => ‖z - ∑ n ∈ Finset.range K, E^[n] y‖) atTop (𝓝 (0 : ℝ)) := by
      have h := hsub.norm
      rwa [norm_zero] at h
    have hmul : Tendsto (fun K : ℕ => C₂ * ‖z - ∑ n ∈ Finset.range K, E^[n] y‖) atTop (𝓝 (0 : ℝ)) := by
      have h := hnorm.const_mul C₂
      rwa [mul_zero] at h
    have hlim : Tendsto (fun K : ℕ => 2 * N y + C₂ * ‖z - ∑ n ∈ Finset.range K, E^[n] y‖)
        atTop (𝓝 (2 * N y)) := by
      have h := hmul.const_add (2 * N y)
      rwa [add_zero] at h
    exact ge_of_tendsto' hlim hbound
  exact ⟨z, hDQz, hNz⟩

end Neumann

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvBase

end
