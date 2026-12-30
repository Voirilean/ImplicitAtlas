import ImplicitAtlas.Specs.Full.HF.CappedGeometrySplit
import ImplicitAtlas.Impl.Full.GW.FirstChernPairing.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZGeom.SymplecticDeform

/-!
# First Chern pairing via determinant winding of `J`-unitary recapping frames

Pardon, arXiv:1309.2370v6, Definition 10.2.3(ii) (p. 103) & (9.2.4).
Given a smooth `ω`-compatible `J : GW.TameJ M`, a Chern pairing functional `φ : GW.H₂ X →ₗ[ℤ] ℤ`
with `GW.IsFirstChernPairing J φ`, and two continuous `J`-unitary frames `W_u, W_v` along caps
`u, v : Cap γ` of the same loop `γ`, we prove that the transition loop
`U(t) = W_v(γ(t))⁻¹ ∘ W_u(γ(t)) ∈ U(n)` has a continuous determinant phase `θ : ℝ → ℝ` with
`exp(i θ(t)) = det_ℂ(U(t))` and `θ(1) - θ(0) = 2π · φ(gluedClass D v u)`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZGeom

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Chern
open ImplicitAtlas.Impl.Full.GW.FirstChernPairing.Basic

/-- Any `ℝ`-linear map from a finite-dimensional normed space `E` to `Fin n → ℂ` is continuous. -/
theorem linearMap_continuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (B : E →ₗ[ℝ] (Fin n → ℂ)) : Continuous B := by
  haveI : T2Space E := ⟨fun x y hxy => by
    have hpos : 0 < dist x y / 2 := half_pos (dist_pos.mpr hxy)
    refine ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
      Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self hpos, Metric.mem_ball_self hpos,
      Set.disjoint_left.mpr fun z hzx hzy => ?_⟩
    have h1 := dist_triangle x z y
    rw [Metric.mem_ball] at hzx hzy
    rw [dist_comm] at hzx
    linarith only [h1, hzx, hzy]⟩
  exact B.continuous_of_finiteDimensional

section ChernWinding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

/-- Transport a `J`-frame along a point equality `h : x = y`. -/
def frameCast {M : GW.ClosedSymplectic E X} (J : GW.TameJ M) {n : ℕ} {x y : X}
    (h : x = y) (F : J.Frame n x) : J.Frame n y := h ▸ F

omit [FiniteDimensional ℝ E] in
theorem fev_frameCast {M : GW.ClosedSymplectic E X} (J : GW.TameJ M) {n : ℕ} {x y : X}
    (h : x = y) (F : J.Frame n x) (a : Fin n → ℂ) :
    fev J (frameCast J h F) a = fev J F a := by
  cases h; rfl

/-- Unitary transition `Fv⁻¹ ∘ Fu : CZ.V n ≃ₗ[ℂ] CZ.V n` between two `J`-frames at the same point. -/
def frameTrans {M : GW.ClosedSymplectic E X} (J : GW.TameJ M) {n : ℕ} {x : X}
    (Fu Fv : J.Frame n x) : CZ.V n ≃ₗ[ℂ] CZ.V n :=
  letI := J.fiberModule x
  Fu.trans Fv.symm

omit [FiniteDimensional ℝ E] in
theorem fev_frameTrans {M : GW.ClosedSymplectic E X} (J : GW.TameJ M) {n : ℕ} {x : X}
    (Fu Fv : J.Frame n x) (a : CZ.V n) :
    fev J Fv (frameTrans J Fu Fv a) = fev J Fu a := by
  letI := J.fiberModule x
  let fu : (Fin n → ℂ) ≃ₗ[ℂ] TangentSpace 𝓘(ℝ, E) x := Fu
  let fv : (Fin n → ℂ) ≃ₗ[ℂ] TangentSpace 𝓘(ℝ, E) x := Fv
  exact fv.apply_symm_apply (fu a)

omit [FiniteDimensional ℝ E] in
theorem fev_frameTrans_symm {M : GW.ClosedSymplectic E X} (J : GW.TameJ M) {n : ℕ} {x : X}
    (Fu Fv : J.Frame n x) (a : CZ.V n) :
    fev J Fu ((frameTrans J Fu Fv).symm a) = fev J Fv a := by
  letI := J.fiberModule x
  let fu : (Fin n → ℂ) ≃ₗ[ℂ] TangentSpace 𝓘(ℝ, E) x := Fu
  let fv : (Fin n → ℂ) ≃ₗ[ℂ] TangentSpace 𝓘(ℝ, E) x := Fv
  exact fu.apply_symm_apply (fv a)

omit [FiniteDimensional ℝ E] in
private theorem omega_eq_of_eq (M : GW.ClosedSymplectic E X) {x y : X} (h : x = y)
    {u₁ v₁ u₂ v₂ : E} (hu : u₁ = u₂) (hv : v₁ = v₂) :
    M.symp.omega x u₁ v₁ = M.symp.omega y u₂ v₂ := by
  cases h; cases hu; cases hv; rfl

omit [FiniteDimensional ℝ E] in
private theorem frameInv_frameCast {M : GW.ClosedSymplectic E X} (J : GW.TameJ M) {n : ℕ} {x y : X}
    (h : x = y) (F : J.Frame n x) (w : E) :
    frameInv J (frameCast J h F) w = frameInv J F w := by
  cases h; rfl

omit [FiniteDimensional ℝ E] in
private theorem frameTrans_congr {M : GW.ClosedSymplectic E X} (J : GW.TameJ M) {n : ℕ}
    {γ : LoopCircle → X} (u v : Cap γ)
    (W_u : ∀ z : CappingDisk, J.Frame n (u.val z))
    (W_v : ∀ z : CappingDisk, J.Frame n (v.val z))
    {z₁ z₂ : CappingDisk} (hz : z₁ = z₂)
    (h₁ : u.val z₁ = v.val z₁) (h₂ : u.val z₂ = v.val z₂) :
    frameTrans J (frameCast J h₁ (W_u z₁)) (W_v z₁) =
      frameTrans J (frameCast J h₂ (W_u z₂)) (W_v z₂) := by
  cases hz; rfl

omit [FiniteDimensional ℝ E] in
private theorem detRatio_rim_eq (M : GW.ClosedSymplectic E X) (J : GW.TameJ M)
    (F : GW.Chern.Frames J) {γ : LoopCircle → X} (u v : Cap γ)
    (W_u : ∀ z : CappingDisk, J.Frame F.n (u.val z))
    (W_v : ∀ z : CappingDisk, J.Frame F.n (v.val z))
    (s : Delta 1) :
    let hpt : u.val (rim s) = v.val (rim s) := (u.property _).trans (v.property _).symm
    J.detRatio (F.edge (v.val.comp rim) s) (W_v (rim s)) =
      J.detRatio (F.edge (u.val.comp rim) s) (W_u (rim s)) *
        LinearMap.det (frameTrans J (frameCast J hpt (W_u (rim s))) (W_v (rim s))).toLinearMap := by
  intro hpt
  have hrim_eq : u.val.comp rim = v.val.comp rim := by
    ext p; exact (u.property _).trans (v.property _).symm
  have h1 : J.detRatio (F.edge (v.val.comp rim) s) (W_v (rim s)) =
      J.detRatio (F.edge (v.val.comp rim) s) (frameCast J hpt (W_u (rim s))) *
        J.detRatio (frameCast J hpt (W_u (rim s))) (W_v (rim s)) :=
    (detRatio_mul J _ _ _).symm
  have h2 : J.detRatio (frameCast J hpt (W_u (rim s))) (W_v (rim s)) =
      LinearMap.det (frameTrans J (frameCast J hpt (W_u (rim s))) (W_v (rim s))).toLinearMap := rfl
  have h3 : J.detRatio (F.edge (v.val.comp rim) s) (frameCast J hpt (W_u (rim s))) =
      J.detRatio (F.edge (u.val.comp rim) s) (W_u (rim s)) := by
    rw [detRatio_eq_det, detRatio_eq_det]
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    have hedge : fev J (F.edge (v.val.comp rim) s) (Pi.single j 1) =
        fev J (F.edge (u.val.comp rim) s) (Pi.single j 1) := by
      rw [← hrim_eq]
    change (frameInv J (frameCast J hpt (W_u (rim s)))
        (fev J (F.edge (v.val.comp rim) s) (Pi.single j 1))) i =
      (frameInv J (W_u (rim s))
        (fev J (F.edge (u.val.comp rim) s) (Pi.single j 1))) i
    rw [frameInv_frameCast, hedge]
  rw [h1, h2, h3]

/-- Evaluation of the Chern obstruction cochain `total J F` on `diskChain D u` via a global
continuous `J`-frame `W` along `u : Cap γ`. -/
theorem total_diskChain_eq (M : GW.ClosedSymplectic E X) (J : GW.TameJ M)
    (F : GW.Chern.Frames J) (D : DiskChain) {γ : LoopCircle → X} (u : Cap γ)
    (W : ∀ z : CappingDisk, J.Frame F.n (u.val z))
    (hW : letI := M.symp.manifold; ∀ a z₀, VAt u.val (fun z => fev J (W z) a) z₀)
    (L : C(Delta 1, ℂ))
    (hL : ∀ t, Complex.exp (L t) = J.detRatio (F.edge (u.val.comp rim) t) (W (rim t))) :
    total J F (diskChain D u) = (wd L).im / (2 * Real.pi) := by
  letI := M.symp.manifold
  letI := M.compact
  letI := M.hausdorff
  -- Choose a continuous logarithm of `detRatio (F.edge (u ∘ e)) (W ∘ e)` for every 1-simplex `e`
  have hex : ∀ e : Simplex 1 CappingDisk, ∃ f : C(Delta 1, ℂ),
      ∀ t, Complex.exp (f t) = J.detRatio (F.edge (u.val.comp e) t) (W (e t)) := by
    intro e
    refine exists_log _ ?_ (fun t => detRatio_ne_zero J _ _)
    refine continuous_detRatio J (fun t => u.val (e t))
      (fun t => F.edge (u.val.comp e) t) (fun t => W (e t))
      (fun a t => edge_vat J F (u.val.comp e) a t)
      (fun a t => VAt.comp (g := u.val) (v := fun z => fev J (W z) a) (φ := e)
        (hW a (e t)) e.continuous.continuousAt)
  choose lg hlg using hex
  -- Additive cochain on 1-chains of `CappingDisk`
  let α : Chain 1 CappingDisk →ₗ[ℤ] ℝ :=
    Finsupp.lift ℝ ℤ (Simplex 1 CappingDisk) (fun e => (wd (lg e)).im / (2 * Real.pi))
  have hα_single : ∀ (e : Simplex 1 CappingDisk) (m : ℤ),
      α (Finsupp.single e m) = (m : ℝ) * ((wd (lg e)).im / (2 * Real.pi)) := fun e m => by
    simp [α, Finsupp.lift_apply, zsmul_eq_mul]
  -- On every 2-simplex `τ` of `CappingDisk`, `obstruction F (u ∘ τ) = α (∂τ)`
  have hkey : (total J F).comp (pushChain u.val 2) = α.comp (boundary 2) := by
    refine Finsupp.lhom_ext fun τ m => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, pushChain_single, total_single]
    change (m : ℝ) * GW.Chern.obstruction F (u.val.comp τ) = α (boundaryPos 1 (Finsupp.single τ m))
    rw [boundaryPos_single, map_sum]
    have hobs : GW.Chern.obstruction F (u.val.comp τ) =
        (∑ i : Fin 3, (-1 : ℝ) ^ i.val * (wd (lg (τ.comp (faceMap 1 i)))).im) / (2 * Real.pi) :=
      obstruction_eq J F (u.val.comp τ) (fun p => W (τ p))
        (fun a p => VAt.comp (g := u.val) (v := fun z => fev J (W z) a) (φ := τ)
          (hW a (τ p)) τ.continuous.continuousAt)
        (fun i => lg (τ.comp (faceMap 1 i)))
        (fun i t => hlg (τ.comp (faceMap 1 i)) t)
    rw [hobs, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hα_single]
    push_cast
    ring
  have hchain := LinearMap.congr_fun hkey D.chain
  simp only [LinearMap.comp_apply] at hchain
  rw [diskChain, hchain, D.oriented, hα_single, Int.cast_one, one_mul]
  have hwd : wd (lg rim) = wd L := wd_eq (lg rim) L fun t => (hlg rim t).trans (hL t).symm
  rw [hwd]

/-- Standard parameterization of `Delta 1` by `t ∈ [0, 1]`. -/
def delta1Pt (t : ℝ) : Delta 1 :=
  let s := max 0 (min 1 t)
  ⟨![1 - s, s], by
    constructor
    · intro i
      fin_cases i
      · change 0 ≤ 1 - s
        have : s ≤ 1 := max_le zero_le_one (min_le_left 1 t)
        linarith only [this]
      · change 0 ≤ s
        exact le_max_left 0 _
    · rw [Fin.sum_univ_two]
      change (1 - s) + s = 1
      ring⟩

theorem continuous_delta1Pt : Continuous delta1Pt := by
  refine Continuous.subtype_mk ?_ _
  have hs : Continuous (fun t : ℝ => max (0 : ℝ) (min (1 : ℝ) t)) :=
    continuous_const.max (continuous_const.min continuous_id)
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_const.sub hs
  · exact hs

theorem delta1Pt_zero : delta1Pt 0 = endpoint 0 := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [delta1Pt, endpoint, Pi.single_apply]

theorem delta1Pt_one : delta1Pt 1 = endpoint 1 := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [delta1Pt, endpoint, Pi.single_apply]

theorem rim_delta1Pt {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    rim (delta1Pt t) = boundaryPoint (turn (t : AN.FloerTime)) := by
  have hs : max (0 : ℝ) (min (1 : ℝ) t) = t := by
    rw [min_eq_right ht.2, max_eq_right ht.1]
  rw [turn_real]
  simp only [rim, ContinuousMap.coe_mk, delta1Pt, Matrix.cons_val_one, Matrix.head_cons, hs]

/-- Transition unitary loop `U(t) = W_v(z(t))⁻¹ ∘ W_u(z(t))` between two continuous `J`-unitary
frames on caps `u, v : Cap γ` has determinant winding equal to `φ (gluedClass D v u)`. -/
theorem exists_unitary_transition_phase (M : GW.ClosedSymplectic E X) {J : GW.TameJ M}
    (φ : GW.H₂ X →ₗ[ℤ] ℤ) (hφ : GW.IsFirstChernPairing J φ)
    (D : DiskChain) {γ : LoopCircle → X} (u v : Cap γ)
    {n : ℕ} (hn : Nonempty X → Module.finrank ℝ E = 2 * n)
    (W_u : ∀ z : CappingDisk, J.Frame n (u.val z))
    (W_v : ∀ z : CappingDisk, J.Frame n (v.val z))
    (hWu_symp : ∀ z a b, M.symp.omega (u.val z) (J.frameEval (W_u z) a) (J.frameEval (W_u z) b) = CZ.std a b)
    (hWv_symp : ∀ z a b, M.symp.omega (v.val z) (J.frameEval (W_v z) a) (J.frameEval (W_v z) b) = CZ.std a b)
    (hWu_cont : letI := M.symp.manifold; ∀ a, Continuous (fun z => (⟨u.val z, J.frameEval (W_u z) a⟩ : TangentBundle 𝓘(ℝ, E) X)))
    (hWv_cont : letI := M.symp.manifold; ∀ a, Continuous (fun z => (⟨v.val z, J.frameEval (W_v z) a⟩ : TangentBundle 𝓘(ℝ, E) X))) :
    let zpath : ℝ → CappingDisk := fun t => boundaryPoint (turn (t : AN.FloerTime))
    let hbd : ∀ t : ℝ, u.val (zpath t) = v.val (zpath t) := fun _ =>
      (u.property _).trans (v.property _).symm
    let U : ℝ → (CZ.V n ≃ₗ[ℂ] CZ.V n) := fun t =>
      frameTrans J (frameCast J (hbd t) (W_u (zpath t))) (W_v (zpath t))
    ∃ θ : ℝ → ℝ,
      (∀ a, ContinuousOn (fun t => (U t a : CZ.V n)) (Set.Icc 0 1)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic ((U t).toLinearMap.restrictScalars ℝ)) ∧
      U 1 = U 0 ∧
      ContinuousOn θ (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp ((θ t : ℂ) * Complex.I) = LinearMap.det (U t).toLinearMap) ∧
      θ 1 - θ 0 = 2 * Real.pi * (φ (gluedClass D v u) : ℝ) := by
  letI := M.symp.manifold
  letI := M.compact
  letI := M.hausdorff
  obtain ⟨F⟩ := hφ.1
  have hX : Nonempty X := ⟨u.val ⟨0, by simp⟩⟩
  have hFn : F.n = n := by
    have h1 := F.rank hX
    have h2 := hn hX
    exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) (h1.symm.trans h2)
  subst hFn
  let zpath : ℝ → CappingDisk := fun t => boundaryPoint (turn (t : AN.FloerTime))
  have hbd : ∀ t : ℝ, u.val (zpath t) = v.val (zpath t) := fun t =>
    (u.property _).trans (v.property _).symm
  let U : ℝ → (CZ.V F.n ≃ₗ[ℂ] CZ.V F.n) := fun t =>
    frameTrans J (frameCast J (hbd t) (W_u (zpath t))) (W_v (zpath t))
  have hU_apply : ∀ (t : ℝ) (a : CZ.V F.n),
      fev J (W_v (zpath t)) (U t a) = fev J (W_u (zpath t)) a := fun t a => by
    exact (fev_frameTrans J (frameCast J (hbd t) (W_u (zpath t))) (W_v (zpath t)) a).trans
      (fev_frameCast J (hbd t) (W_u (zpath t)) a)
  have hU_symp : ∀ t : ℝ, CZ.symplectic ((U t).toLinearMap.restrictScalars ℝ) := by
    intro t a b
    have h1 := hWv_symp (zpath t) (U t a) (U t b)
    have h2 := omega_eq_of_eq M (hbd t) (hU_apply t a).symm (hU_apply t b).symm
    exact h1.symm.trans (h2.symm.trans (hWu_symp (zpath t) a b))
  have hU_eq_10 : U 1 = U 0 := by
    have h10 : ((1 : ℝ) : AN.FloerTime) = ((0 : ℝ) : AN.FloerTime) := by simp [AN.FloerTime]
    have hz : zpath 1 = zpath 0 := by simp only [zpath, h10]
    refine LinearEquiv.ext fun a => ?_
    apply (toReal J (W_v (zpath 0))).injective
    change fev J (W_v (zpath 0)) (U 1 a) = fev J (W_v (zpath 0)) (U 0 a)
    rw [← hz, hU_apply 1 a, hz, hU_apply 0 a]
  -- Continuity of `U t a`
  have hzpath_cont : Continuous zpath := by
    have hbd_c : Continuous boundaryPoint := Continuous.subtype_mk continuous_subtype_val _
    exact hbd_c.comp (turn.continuous.comp continuous_quot_mk)
  have hU_cont : ∀ a : CZ.V F.n, Continuous (fun t : ℝ => U t a) := by
    intro a
    refine continuous_iff_continuousAt.mpr fun t₀ => ?_
    set c := v.val (zpath t₀)
    have hvc : ContinuousAt (fun t => v.val (zpath t)) t₀ :=
      (v.val.continuous.comp hzpath_cont).continuousAt
    have hdom : ∀ᶠ t in 𝓝 t₀, v.val (zpath t) ∈ Dom E c :=
      hvc.eventually ((dom_open (E := E) c).mem_nhds (mem_dom (E := E) c))
    let B : E ≃ₗ[ℝ] (Fin F.n → ℂ) := (toReal J (W_v (zpath t₀))).symm
    have hBc : Continuous B := linearMap_continuous B.toLinearMap
    let N : ℝ → (Fin F.n → ℂ) →L[ℝ] (Fin F.n → ℂ) := fun t =>
      ({ toFun := fun w => B (chartTo c (v.val (zpath t)) (fev J (W_v (zpath t)) w))
         map_add' := fun w₁ w₂ => by simp [fev, frameEval_add, map_add]
         map_smul' := fun r w => by simp [fev, frameEval_smul, map_smul] } :
        (Fin F.n → ℂ) →ₗ[ℝ] (Fin F.n → ℂ)).toContinuousLinearMap
    have hN_cont : ContinuousAt N t₀ := by
      refine clm_continuousAt fun w => ?_
      have hv_vat : VAt (fun t => v.val (zpath t)) (fun t => fev J (W_v (zpath t)) w) t₀ :=
        VAt.comp (g := v.val) (v := fun z => fev J (W_v z) w) (φ := zpath)
          (hWv_cont w).continuousAt hzpath_cont.continuousAt
      exact hBc.continuousAt.comp (hv_vat.chart (mem_dom (E := E) c))
    have hN_unit : ∀ᶠ t in 𝓝 t₀, IsUnit (N t) := by
      filter_upwards [hdom] with t ht
      refine ContinuousLinearMap.isUnit_iff_bijective.mpr ?_
      have h1 : Function.Bijective (toReal J (W_v (zpath t))) := (toReal J (W_v (zpath t))).bijective
      have h2 : Function.Bijective (chartTo c (v.val (zpath t))) :=
        Function.bijective_iff_has_inverse.mpr
          ⟨chartFrom c (v.val (zpath t)), chartFrom_chartTo ht, chartTo_chartFrom ht⟩
      exact B.bijective.comp (h2.comp h1)
    have hinv_cont : ContinuousAt (fun t => Ring.inverse (N t)) t₀ := by
      obtain ⟨uN, huN⟩ := hN_unit.self_of_nhds
      have h1 : ContinuousAt Ring.inverse (N t₀) := by
        rw [← huN]
        exact NormedRing.inverse_continuousAt uN
      exact h1.comp hN_cont
    have h_rhs_cont : ContinuousAt
        (fun t => B (chartTo c (v.val (zpath t)) (fev J (W_u (zpath t)) a))) t₀ := by
      have hu_vat : VAt (fun t => v.val (zpath t)) (fun t => fev J (W_u (zpath t)) a) t₀ := by
        have h1 : VAt (fun t => u.val (zpath t)) (fun t => fev J (W_u (zpath t)) a) t₀ :=
          VAt.comp (g := u.val) (v := fun z => fev J (W_u z) a) (φ := zpath)
            (hWu_cont a).continuousAt hzpath_cont.continuousAt
        have heq : (fun t => u.val (zpath t)) = fun t => v.val (zpath t) := funext hbd
        rwa [heq] at h1
      exact hBc.continuousAt.comp (hu_vat.chart (mem_dom (E := E) c))
    have hprod_cont : ContinuousAt
        (fun t => Ring.inverse (N t) (B (chartTo c (v.val (zpath t)) (fev J (W_u (zpath t)) a)))) t₀ :=
      isBoundedBilinearMap_apply.continuous.continuousAt.comp (hinv_cont.prod h_rhs_cont)
    refine hprod_cont.congr ?_
    filter_upwards [hN_unit] with t htu
    have hNt : N t (U t a) = B (chartTo c (v.val (zpath t)) (fev J (W_u (zpath t)) a)) := by
      change B (chartTo c (v.val (zpath t)) (fev J (W_v (zpath t)) (U t a))) = _
      rw [hU_apply]
    rw [← hNt]
    have hcancel := congrArg (fun T : (Fin F.n → ℂ) →L[ℝ] (Fin F.n → ℂ) => T (U t a))
      (Ring.inverse_mul_cancel (N t) htu)
    exact hcancel
  -- Construct continuous logarithms `L_u, L_v` on `Delta 1` along `u ∘ rim = v ∘ rim`
  have hrim_eq : u.val.comp rim = v.val.comp rim := by
    ext p; exact (u.property _).trans (v.property _).symm
  obtain ⟨L_u, hLu⟩ := exists_log
    (fun t => J.detRatio (F.edge (u.val.comp rim) t) (W_u (rim t)))
    (continuous_detRatio J (fun t => u.val (rim t))
      (fun t => F.edge (u.val.comp rim) t) (fun t => W_u (rim t))
      (fun a t => edge_vat J F (u.val.comp rim) a t)
      (fun a t => VAt.comp (g := u.val) (v := fun z => fev J (W_u z) a) (φ := rim)
        (hWu_cont a).continuousAt rim.continuous.continuousAt))
    (fun t => detRatio_ne_zero J _ _)
  obtain ⟨L_v, hLv⟩ := exists_log
    (fun t => J.detRatio (F.edge (v.val.comp rim) t) (W_v (rim t)))
    (continuous_detRatio J (fun t => v.val (rim t))
      (fun t => F.edge (v.val.comp rim) t) (fun t => W_v (rim t))
      (fun a t => edge_vat J F (v.val.comp rim) a t)
      (fun a t => VAt.comp (g := v.val) (v := fun z => fev J (W_v z) a) (φ := rim)
        (hWv_cont a).continuousAt rim.continuous.continuousAt))
    (fun t => detRatio_ne_zero J _ _)
  -- Compare `total J F (diskChain D v - diskChain D u)` with `wd (L_v - L_u)`
  have htot_u : total J F (diskChain D u) = (wd L_u).im / (2 * Real.pi) :=
    total_diskChain_eq M J F D u W_u (fun a z₀ => (hWu_cont a).continuousAt) L_u hLu
  have htot_v : total J F (diskChain D v) = (wd L_v).im / (2 * Real.pi) :=
    total_diskChain_eq M J F D v W_v (fun a z₀ => (hWv_cont a).continuousAt) L_v hLv
  have hphi_val : (φ (gluedClass D v u) : ℝ) = ((wd L_v).im - (wd L_u).im) / (2 * Real.pi) := by
    rw [gluedClass, hφ.2 F _ (gluedCycle D v u), ← total_eq J F, map_sub, htot_v, htot_u, sub_div]
  let θ : ℝ → ℝ := fun t => (L_v (delta1Pt t) - L_u (delta1Pt t)).im
  refine ⟨θ, fun a => (hU_cont a).continuousOn, fun t _ => hU_symp t, hU_eq_10, ?_, ?_, ?_⟩
  · exact (Complex.continuous_im.comp
      ((L_v.continuous.comp continuous_delta1Pt).sub (L_u.continuous.comp continuous_delta1Pt))).continuousOn
  · intro t ht
    have hrim_t : rim (delta1Pt t) = zpath t := rim_delta1Pt ht
    -- `Complex.exp (L_v (delta1Pt t) - L_u (delta1Pt t)) = LinearMap.det (U t).toLinearMap`
    have hexp_diff : Complex.exp (L_v (delta1Pt t) - L_u (delta1Pt t)) =
        LinearMap.det (U t).toLinearMap := by
      rw [Complex.exp_sub, hLv, hLu]
      have hdet_mul := detRatio_rim_eq M J F u v W_u W_v (delta1Pt t)
      dsimp only at hdet_mul
      have hU_rim := frameTrans_congr J u v W_u W_v hrim_t
        ((u.property _).trans (v.property _).symm) (hbd t)
      rw [hU_rim] at hdet_mul
      rw [hdet_mul, mul_div_cancel_left₀ _ (detRatio_ne_zero J _ _)]
    -- Since `‖det (U t)‖ = 1`, the real part of `L_v - L_u` is `0`!
    have hnorm : ‖Complex.exp (L_v (delta1Pt t) - L_u (delta1Pt t))‖ = 1 := by
      rw [hexp_diff]
      exact norm_det_unitary (U t) (hU_symp t)
    rw [Complex.norm_eq_abs, Complex.abs_exp] at hnorm
    have hre : (L_v (delta1Pt t) - L_u (delta1Pt t)).re = 0 :=
      Real.exp_injective (hnorm.trans Real.exp_zero.symm)
    have hcmplx : L_v (delta1Pt t) - L_u (delta1Pt t) = ((θ t : ℂ) * Complex.I) := by
      apply Complex.ext
      · simp [hre]
      · simp [θ]
    rw [← hcmplx, hexp_diff]
  · have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [hphi_val, mul_div_cancel₀ _ hpi]
    simp only [θ, delta1Pt_zero, delta1Pt_one, wd, Complex.sub_im]
    ring

end ChernWinding

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZGeom
end
