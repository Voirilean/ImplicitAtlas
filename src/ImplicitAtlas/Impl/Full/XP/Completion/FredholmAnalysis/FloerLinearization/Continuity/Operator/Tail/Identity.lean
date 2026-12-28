import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.Coef
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst.Data

/-! At a point, the composite coefficient applied to the coordinates of the reference section is
the tube expression of the pulled-back value. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst
  (jetIx theta inpt Psi jθ packF packG gDim fDim gblk gblk_packG cPhi cT cA cDA cCorr cX cDX
    colF chiC dchiC ptC pts cJ0 tsC fblk fblk_packF tsC_packF Psi_identify jdom dH d2H djm_eq)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
  (Ex ex Dl Dlog Dlog_eq)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch
  (from_to complex_apply phat)
open scoped Manifold ContDiff Topology

/-! ### Coordinates -/

section Coords

variable (X : FloerCylinderInput) (c x : X.target.M)

theorem tc_fc (hx : x ∈ (extChartAt X.target.I c).source) (w : X.target.E) :
    X.target.toCoords c x (X.target.fromCoords c x w) = w :=
  ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.toCoords_fromCoords
    X c x hx w

theorem fc_tc (hx : x ∈ (extChartAt X.target.I c).source) (w : X.target.E) :
    X.target.fromCoords c x (X.target.toCoords c x w) = w :=
  from_to X c x hx w

end Coords

/-- Fibre derivatives only see the function on the fibre. -/
theorem fderiv_inr {U E F : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : U × E → F} {u : U} {c : E} (hf : DifferentiableAt ℝ f (u, c)) :
    (fderiv ℝ f (u, c)).comp (ContinuousLinearMap.inr ℝ U E) = fderiv ℝ (fun x => f (u, x)) c :=
  (hf.hasFDerivAt.comp c (hasFDerivAt_prod_mk_right (𝕜 := ℝ) u c)).fderiv.symm

/-! ### The jets where the path is constant -/

theorem theta_congr (F : FloerCylinderInput) (a : F.target.M) (t s s' : ℝ) {c : F.target.E}
    (hc : c ∈ (F.localChart a).target) (hJ : F.path.J s = F.path.J s')
    (hH : F.path.H s = F.path.H s') :
    theta F a ((t, s), c) = theta F a ((t, s'), c) := by
  haveI : FiniteDimensional ℝ F.target.E := F.target.σ.finite
  have ho : IsOpen (univ ×ˢ (F.localChart a).target : Set ((ℝ × ℝ) × F.target.E)) :=
    CoreEst.isOpen_hdomain F a
  have hmem : ∀ s0 : ℝ, (((t, s0), c) : (ℝ × ℝ) × F.target.E) ∈
      (univ ×ˢ (F.localChart a).target : Set ((ℝ × ℝ) × F.target.E)) := fun s0 => ⟨mem_univ _, hc⟩
  have dt : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      {f : (ℝ × ℝ) × F.target.E → G}, ContDiffOn ℝ ∞ f (univ ×ˢ (F.localChart a).target) →
      ∀ s0 : ℝ, DifferentiableAt ℝ f ((t, s0), c) := fun h s0 =>
    (h.contDiffAt (ho.mem_nhds (hmem s0))).differentiableAt (by exact_mod_cast le_top)
  have hh : ∀ x : F.target.E, F.path.hCoord a ((t, s), x) = F.path.hCoord a ((t, s'), x) := by
    intro x
    show F.path.H s _ _ = F.path.H s' _ _
    rw [hH]
  have hsm : ContDiffOn ℝ ∞ (F.path.hCoord a) (univ ×ˢ (F.localChart a).target) :=
    CoreEst.path_hCoord_smooth F.path a
  have e1 : ∀ x ∈ (F.localChart a).target, dH F a ((t, s), x) = dH F a ((t, s'), x) := by
    intro x hx
    have d : ∀ s0 : ℝ, DifferentiableAt ℝ (F.path.hCoord a) ((t, s0), x) := fun s0 =>
      (hsm.contDiffAt (ho.mem_nhds (show (((t, s0), x) : (ℝ × ℝ) × F.target.E) ∈
        (univ ×ˢ (F.localChart a).target : Set ((ℝ × ℝ) × F.target.E)) from
          ⟨mem_univ _, hx⟩))).differentiableAt (by exact_mod_cast le_top)
    unfold CoreEst.dH
    rw [fderiv_inr (d s), fderiv_inr (d s')]
    exact congrArg (fun f => fderiv ℝ f x) (funext hh)
  have e2 : d2H F a ((t, s), c) = d2H F a ((t, s'), c) := by
    unfold CoreEst.d2H
    rw [fderiv_inr (dt (CoreEst.dH_smooth F a) s), fderiv_inr (dt (CoreEst.dH_smooth F a) s')]
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [(CoreEst.isOpen_target F a).mem_nhds hc] with x hx
    exact e1 x hx
  have ec : ∀ x : F.target.E, F.complexAt s a x = F.complexAt s' a x := by
    intro x
    unfold FloerCylinderInput.complexAt
    rw [hJ]
  have e3 : (fderiv ℝ (CoreEst.jm F a) ((t, s), c)).comp
        (ContinuousLinearMap.inr ℝ (ℝ × ℝ) F.target.E) =
      (fderiv ℝ (CoreEst.jm F a) ((t, s'), c)).comp
        (ContinuousLinearMap.inr ℝ (ℝ × ℝ) F.target.E) := by
    rw [djm_eq F a ((t, s), c) (hmem s), djm_eq F a ((t, s'), c) (hmem s')]
    exact congrArg (fun f => fderiv ℝ f c) (funext ec)
  have eh : (fderiv ℝ (F.path.hCoord a) ((t, s), c)).comp
        (ContinuousLinearMap.inr ℝ (ℝ × ℝ) F.target.E) =
      (fderiv ℝ (F.path.hCoord a) ((t, s'), c)).comp
        (ContinuousLinearMap.inr ℝ (ℝ × ℝ) F.target.E) := e1 c hc
  unfold CoreEst.theta CoreEst.jet4
  refine Prod.ext (ec c) (Prod.ext e3 (Prod.ext eh e2))

/-- `Psi` sees the time and axial coordinates only through the base path. -/
theorem Psi_congr_ts (F₁ : FloerCylinderInput) (R : FloerRealTransport F₁.target)
    (P₀ : FloerCylinderPath F₁.target F₁.p F₁.q) (a : F₁.target.M) {n : ℕ}
    (e : F₁.target.E ≃L[ℝ] (Fin n → ℝ)) (v : ℝ × ℝ) (t t' s s' : ℝ)
    (blk : Fin 6 → Fin n → ℝ) (θ : Fin (CoreEst.jetDim F₁) → ℝ) (h : P₀.J s = P₀.J s') :
    Psi F₁ R P₀ a e v (packF ![t, s] blk, θ) = Psi F₁ R P₀ a e v (packF ![t', s'] blk, θ) := by
  have hpt : ∀ j : Fin 6, ptC F₁ e j (packF ![t, s] blk) = ptC F₁ e j (packF ![t', s'] blk) := by
    intro j
    show e.symm (fblk j (packF ![t, s] blk)) = e.symm (fblk j (packF ![t', s'] blk))
    rw [fblk_packF, fblk_packF]
  have hpts : pts F₁ e (packF ![t, s] blk, θ) = pts F₁ e (packF ![t', s'] blk, θ) :=
    Prod.ext (hpt 0) (hpt 1)
  have hJ0 : cJ0 F₁ P₀ a e (packF ![t, s] blk, θ) = cJ0 F₁ P₀ a e (packF ![t', s'] blk, θ) := by
    unfold CoreEst.cJ0
    have h1 : tsC 1 (packF ![t, s] blk) = s := by rw [tsC_packF]; rfl
    have h2 : tsC 1 (packF ![t', s'] blk) = s' := by rw [tsC_packF]; rfl
    rw [hpts]
    dsimp only
    rw [h1, h2, h]
  have hcol : ∀ (j k : Fin 6) (w : ℝ × ℝ), CoreEst.colF F₁ e j k w (packF ![t, s] blk) =
      CoreEst.colF F₁ e j k w (packF ![t', s'] blk) := by
    intro j k w
    show w.1 • ptC F₁ e j _ + w.2 • ptC F₁ e k _ = w.1 • ptC F₁ e j _ + w.2 • ptC F₁ e k _
    rw [hpt j, hpt k]
  have hj : jθ F₁ (packF ![t, s] blk, θ) = jθ F₁ (packF ![t', s'] blk, θ) := rfl
  have hA : cA F₁ R a e (packF ![t, s] blk, θ) = cA F₁ R a e (packF ![t', s'] blk, θ) := by
    unfold CoreEst.cA
    rw [hpts]
  have hPhi : cPhi F₁ R P₀ a e (packF ![t, s] blk, θ) =
      cPhi F₁ R P₀ a e (packF ![t', s'] blk, θ) := by
    unfold CoreEst.cPhi
    rw [hA, hj, hJ0]
  have hT : ∀ w : ℝ × ℝ, cT F₁ R a e w (packF ![t, s] blk, θ) =
      cT F₁ R a e w (packF ![t', s'] blk, θ) := by
    intro w
    have h1 : cDA F₁ R a e (packF ![t, s] blk, θ) = cDA F₁ R a e (packF ![t', s'] blk, θ) := by
      unfold CoreEst.cDA
      rw [hpts]
    have h2 : cCorr F₁ a e (packF ![t, s] blk, θ) = cCorr F₁ a e (packF ![t', s'] blk, θ) := by
      unfold CoreEst.cCorr
      rw [hpts]
      rfl
    have h3 : cX F₁ a e (packF ![t, s] blk, θ) = cX F₁ a e (packF ![t', s'] blk, θ) := by
      unfold CoreEst.cX
      rw [hpts]
      rfl
    have h4 : cDX F₁ a e (packF ![t, s] blk, θ) = cDX F₁ a e (packF ![t', s'] blk, θ) := by
      unfold CoreEst.cDX
      rw [hpts]
      rfl
    unfold CoreEst.cT
    rw [hA, h1, h2, h3, h4]
    dsimp only
    rw [hcol 2 3 w, hcol 4 5 w]
  unfold CoreEst.Psi
  rw [hPhi, hj, hT v, hT (cylinderRotation v)]

/-! ### The chart transports -/

section Transport

variable (X : FloerCylinderInput) (R : FloerRealTransport X.target) (b a x y : X.target.M)

theorem chartTr_apply (hx : x ∈ (extChartAt X.target.I b).source)
    (hy : y ∈ (extChartAt X.target.I a).source) (w : X.target.E) :
    chartTr R b a (extChartAt X.target.I b x, extChartAt X.target.I a y) w =
      X.target.toCoords a y (R.map x y (X.target.fromCoords b x w)) := by
  show X.target.toCoords a ((extChartAt X.target.I a).symm (extChartAt X.target.I a y))
      (R.map ((extChartAt X.target.I b).symm (extChartAt X.target.I b x))
        ((extChartAt X.target.I a).symm (extChartAt X.target.I a y))
        (X.target.fromCoords b ((extChartAt X.target.I b).symm (extChartAt X.target.I b x)) w)) = _
  rw [(extChartAt X.target.I a).left_inv hy, (extChartAt X.target.I b).left_inv hx]

/-- The chart form of a complex linearized transport. -/
theorem chartComplex_apply (J₀ J₁ : ℝ → AlmostComplexStructure X.target.I X.target.M) (s : ℝ)
    (hx : x ∈ (extChartAt X.target.I b).source) (hy : y ∈ (extChartAt X.target.I a).source)
    (K : X.target.E →L[ℝ] X.target.E)
    (hK : ∀ w, K (X.target.toCoords a y w) =
      X.target.toCoords a y ((show X.target.E →L[ℝ] X.target.E from (J₁ s).endo y) w))
    (w : X.target.E) :
    ((1 / 2 : ℝ) • (chartTr R b a (extChartAt X.target.I b x, extChartAt X.target.I a y) -
      K.comp ((chartTr R b a (extChartAt X.target.I b x, extChartAt X.target.I a y)).comp
        (floerChartJ (J₀ s) b (extChartAt X.target.I b x))))) w =
      X.target.toCoords a y
        (R.complexMap (J₀ s) (J₁ s) x y (X.target.fromCoords b x w)) := by
  have hj : floerChartJ (J₀ s) b (extChartAt X.target.I b x) w =
      X.target.toCoords b x ((show X.target.E →L[ℝ] X.target.E from (J₀ s).endo x)
        (X.target.fromCoords b x w)) := by
    show X.target.toCoords b ((extChartAt X.target.I b).symm (extChartAt X.target.I b x))
      ((show X.target.E →L[ℝ] X.target.E from
          (J₀ s).endo ((extChartAt X.target.I b).symm (extChartAt X.target.I b x)))
        (X.target.fromCoords b ((extChartAt X.target.I b).symm (extChartAt X.target.I b x)) w)) = _
    rw [(extChartAt X.target.I b).left_inv hx]
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hj,
    chartTr_apply X R b a x y hx hy, chartTr_apply X R b a x y hx hy,
    fc_tc X b x hx, hK, ← _root_.map_sub, ← _root_.map_smul]
  rfl

end Transport

/-! ### The identity -/

section Ident

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  (R : FloerRealTransport T) (P₀ P₁ : FloerCylinderPath T p q) (u₁ : FloerCylinderMap T p q)
  (h₁ : P₁.admissible k δ) (a b : T.M) {d : ℕ} (e : T.E ≃L[ℝ] (Fin d → ℝ)) {o : FloerEnd T}
  (A : FloerTube o) {m : ℕ} (M0 : ℝ × (Fin A.n → ℝ) → (Fin m → ℝ) →L[ℝ] T.E)

/-- The data of the three points at one `(t, v)`. -/
structure AtPoint (F : Fin (bDim A.n) → ℝ) (p₀ p₁ p₂ : T.M) : Prop where
  img0 : p₀ ∈ A.image (bT 0 F : FloerTime)
  img1 : p₁ ∈ A.image (bT 0 F : FloerTime)
  img2 : p₂ ∈ A.image (bT 0 F : FloerTime)
  v0 : bV 0 F = A.log (bT 0 F : FloerTime) p₀
  v1 : bV 1 F = A.log (bT 0 F : FloerTime) p₁
  v2 : bV 2 F = A.log (bT 0 F : FloerTime) p₂
  src0 : p₀ ∈ (extChartAt T.I b).source
  src1 : p₁ ∈ (extChartAt T.I a).source
  src2 : p₂ ∈ (extChartAt T.I a).source

variable {a b A}

theorem AtPoint.cpt0 {F : Fin (bDim A.n) → ℝ} {p₀ p₁ p₂ : T.M} (h : AtPoint a b A F p₀ p₁ p₂) :
    cpt0 (inpt P₁ u₁ h₁) b A F = extChartAt T.I b p₀ := by
  show extChartAt T.I b (A.exp (bT 0 F : FloerTime) (bV 0 F)) = _
  rw [h.v0, (A.exp_log _ _ h.img0).2]

theorem AtPoint.cpt1 {F : Fin (bDim A.n) → ℝ} {p₀ p₁ p₂ : T.M} (h : AtPoint a b A F p₀ p₁ p₂) :
    cpt1 (inpt P₁ u₁ h₁) a A F = extChartAt T.I a p₁ := by
  show extChartAt T.I a (A.exp (bT 0 F : FloerTime) (bV 1 F)) = _
  rw [h.v1, (A.exp_log _ _ h.img1).2]

theorem AtPoint.cpt {F : Fin (bDim A.n) → ℝ} {p₀ p₁ p₂ : T.M} (h : AtPoint a b A F p₀ p₁ p₂) :
    cpt (inpt P₁ u₁ h₁) a A F = extChartAt T.I a p₂ := by
  show extChartAt T.I a (A.exp (bT 0 F : FloerTime) (bV 2 F)) = _
  rw [h.v2, (A.exp_log _ _ h.img2).2]

/-- The input matrix is the coordinates along `u₁` of the section with the same transport. -/
theorem Mx_eq {F : Fin (bDim A.n) → ℝ} {p₀ p₁ p₂ : T.M} (h : AtPoint a b A F p₀ p₁ p₂)
    (hu : IsUnit (R.map p₁ p₂)) (g : Fin m → ℝ) (ξ ξ₀ : T.E)
    (hξ : ξ = T.fromCoords b p₀ (M0 (bT 0 F, bV 0 F) g))
    (hξ₀ : R.map p₁ p₂ ξ₀ = R.map p₀ p₂ ξ) :
    Mx (inpt P₁ u₁ h₁) R a b e A M0 F g = e (T.toCoords a p₁ ξ₀) := by
  let X : FloerCylinderInput := inpt P₁ u₁ h₁
  have c0 := h.cpt0 P₁ u₁ h₁
  have c1 := h.cpt1 P₁ u₁ h₁
  have c2 := h.cpt P₁ u₁ h₁
  have e1 : ex A a (bT 0 F, bV 1 F) = extChartAt T.I a p₁ := c1
  have e2 : ex A a (bT 0 F, bV 2 F) = extChartAt T.I a p₂ := c2
  have e0 : ex A b (bT 0 F, bV 0 F) = extChartAt T.I b p₀ := c0
  haveI : FiniteDimensional ℝ T.E := T.σ.finite
  set K := chartTr R a a (extChartAt T.I a p₁, extChartAt T.I a p₂) with hK
  have hKa : ∀ w, K w = T.toCoords a p₂ (R.map p₁ p₂ (T.fromCoords a p₁ w)) :=
    chartTr_apply X R a a p₁ p₂ h.src1 h.src2
  have hKi : Function.Injective K := by
    intro w w' hw
    rw [hKa, hKa] at hw
    have h1 := congrArg (T.fromCoords a p₂) hw
    rw [fc_tc X a p₂ h.src2, fc_tc X a p₂ h.src2] at h1
    obtain ⟨un, hun⟩ := hu
    have h2 : T.fromCoords a p₁ w = T.fromCoords a p₁ w' := by
      have h3 := congrArg (fun z => (↑un⁻¹ : T.E →L[ℝ] T.E) z) h1
      have h4 : ∀ z, (↑un⁻¹ : T.E →L[ℝ] T.E) (R.map p₁ p₂ z) = z := fun z => by
        rw [← hun]
        exact congrArg (fun L : T.E →L[ℝ] T.E => L z) un.inv_mul
      simpa only [h4] using h3
    have h5 := congrArg (T.toCoords a p₁) h2
    rwa [tc_fc X a p₁ h.src1, tc_fc X a p₁ h.src1] at h5
  have hKe : ∃ L : T.E ≃L[ℝ] T.E, (L : T.E →L[ℝ] T.E) = K :=
    ⟨(LinearEquiv.ofInjectiveEndo K.toLinearMap hKi).toContinuousLinearEquiv, by
      ext w; rfl⟩
  obtain ⟨L, hL⟩ := hKe
  show e (ContinuousLinearMap.inverse
      (chartTr R a a (ex A a (bT 0 F, bV 1 F), ex A a (bT 0 F, bV 2 F)))
      (chartTr R b a (ex A b (bT 0 F, bV 0 F), ex A a (bT 0 F, bV 2 F))
        (M0 (bT 0 F, bV 0 F) g))) = _
  rw [e0, e1, e2, ← hK, chartTr_apply X R b a p₀ p₂ h.src0 h.src2, ← hξ, ← hξ₀]
  have hKL : K (T.toCoords a p₁ ξ₀) = T.toCoords a p₂ (R.map p₁ p₂ ξ₀) := by
    rw [hKa, fc_tc X a p₁ h.src1]
  rw [← hKL, ← hL, ContinuousLinearMap.inverse_equiv]
  exact congrArg e (L.symm_apply_apply _)

/-- **The identity**: the composite coefficient gives the tube expression of the pulled-back
value. -/
theorem Phi_eq (P : FloerCylinderPath T p q) (hP : P.admissible k δ) (u : FloerCylinderMap T p q)
    (C : FloerConnectionData (inpt P u hP)) {F : Fin (bDim A.n) → ℝ} {p₀ p₁ p₂ : T.M}
    (h : AtPoint a b A F p₀ p₁ p₂) (y : PlaneCoord) (hy0 : y 0 = bT 0 F)
    (hu₁ : u₁.outward true y = p₁) (hu : u.outward true y = p₂)
    (hs0 : P₀.J (bT 1 F) = P₀.J (y 1)) (hs1 : P₁.J (bT 1 F) = P₁.J (y 1))
    (η ηv : T.E)
    (hη : R.complexMap (P₁.J (y 1)) (P.J (y 1)) p₁ p₂ ηv =
      R.complexMap (P₀.J (y 1)) (P.J (y 1)) p₀ p₂ η)
    (hunit : IsUnit (R.complexMap (P₀.J (y 1)) (P.J (y 1)) p₀ p₂))
    (g : Fin m → ℝ) (gd : Fin 2 → Fin m → ℝ)
    (U₀ U dχ : Fin 2 → PlaneCoord → Fin d → ℝ) (χ : PlaneCoord → Fin d → ℝ)
    (hU₀ : ∀ i, U₀ i y = e (dcpt1 (inpt P₁ u₁ h₁) a A i F))
    (hU : ∀ i, U i y = e (dcpt (inpt P₁ u₁ h₁) a A i F))
    (hχ : χ y = Mx (inpt P₁ u₁ h₁) R a b e A M0 F g)
    (hdχ : ∀ i, dχ i y = dMx (inpt P₁ u₁ h₁) R a b e A M0 i F g +
      Mx (inpt P₁ u₁ h₁) R a b e A M0 F (gd i))
    (dd : Fin 2)
    (hjet : floerPulledCoords C R P₁ u₁ a e U₀ U χ dχ dd y = e (T.toCoords a p₁ ηv)) :
    Phi (inpt P₁ u₁ h₁) R P₀ a b e A M0 (floerTS (planeDir dd))
        (F, jetIx (inpt P₁ u₁ h₁) (theta (inpt P u hP) a
          ((bT 0 F, y 1), extChartAt T.I a p₂)))
        (packG ![g, gd 0, gd 1]) =
      Dlog A (bT 0 F) p₀ η := by
  haveI : FiniteDimensional ℝ T.E := T.σ.finite
  set X₁ : FloerCylinderInput := inpt P₁ u₁ h₁ with hX₁
  set θ : Fin (CoreEst.jetDim X₁) → ℝ := jetIx X₁ (theta (inpt P u hP) a
    ((bT 0 F, y 1), extChartAt T.I a p₂)) with hθ
  have c0 : Tail.cpt0 X₁ b A F = extChartAt T.I b p₀ := h.cpt0 P₁ u₁ h₁
  have c1 : Tail.cpt1 X₁ a A F = extChartAt T.I a p₁ := h.cpt1 P₁ u₁ h₁
  have c2 : Tail.cpt X₁ a A F = extChartAt T.I a p₂ := h.cpt P₁ u₁ h₁
  -- the linear map on the reference section
  have hG : Gm X₁ R a b e A M0 F (packG ![g, gd 0, gd 1]) = packG ![χ y, dχ 0 y, dχ 1 y] := by
    have hg : ∀ j : Fin 3, gblk j (packG ![g, gd 0, gd 1]) = ![g, gd 0, gd 1] j :=
      fun j => gblk_packG _ j
    unfold Tail.Gm
    rw [ContinuousLinearMap.comp_apply, packGL_apply]
    refine congrArg packG (funext fun j => ?_)
    fin_cases j
    · show Mx X₁ R a b e A M0 F (gblk 0 (packG ![g, gd 0, gd 1])) = χ y
      rw [hg, hχ]
      rfl
    · show dMx X₁ R a b e A M0 0 F (gblk 0 (packG ![g, gd 0, gd 1])) +
        Mx X₁ R a b e A M0 F (gblk 1 (packG ![g, gd 0, gd 1])) = dχ 0 y
      rw [hg, hg, hdχ]
      rfl
    · show dMx X₁ R a b e A M0 1 F (gblk 0 (packG ![g, gd 0, gd 1])) +
        Mx X₁ R a b e A M0 F (gblk 2 (packG ![g, gd 0, gd 1])) = dχ 1 y
      rw [hg, hg, hdχ]
      rfl
  -- the value of `Psi`
  have hPsi : Psi X₁ R X₁.path a e (floerTS (planeDir dd)) (parg X₁ a e A F, θ)
      (packG ![χ y, dχ 0 y, dχ 1 y]) = e (T.toCoords a p₁ ηv) := by
    have hi := Psi_identify R P₁ P₁ u₁ u₁ h₁ a e P hP u C U₀ U dχ χ dd y
      (by rw [hu₁]; exact h.src1) (by rw [hu]; exact h.src2)
    rw [hjet, hu₁, hu] at hi
    rw [← hi]
    have e1 : parg X₁ a e A F = packF ![bT 0 F, bT 1 F] ![e (extChartAt T.I a p₁),
        e (extChartAt T.I a p₂), U₀ 0 y, U₀ 1 y, U 0 y, U 1 y] := by
      unfold Tail.parg
      rw [c1, c2, hU₀, hU₀, hU, hU]
    have e2 : θ = jetIx X₁ (theta (inpt P u hP) a ((y 0, y 1), extChartAt T.I a p₂)) := by
      rw [hθ, hy0]
    rw [e1, e2]
    exact congrFun (congrArg DFunLike.coe
      (Psi_congr_ts X₁ R P₁ a e _ (bT 0 F) (y 0) (bT 1 F) (y 1) _ _ hs1)) _
  -- the coefficient of the data
  have hj : ∀ w, jθ X₁ (parg X₁ a e A F, θ) (T.toCoords a p₂ w) =
      T.toCoords a p₂ ((show T.E →L[ℝ] T.E from (P.J (y 1)).endo p₂) w) := by
    intro w
    have h1 : jθ X₁ (parg X₁ a e A F, θ) =
        (inpt P u hP).complexAt (y 1) a (extChartAt T.I a p₂) := by
      show ((jetIx X₁).symm θ).1 = _
      rw [hθ, (jetIx X₁).symm_apply_apply]
      rfl
    rw [h1]
    exact complex_apply (inpt P u hP) (y 1) a p₂ h.src2 w
  have hcPhi : ∀ w, cPhi X₁ R X₁.path a e (parg X₁ a e A F, θ) w =
      T.toCoords a p₂ (R.complexMap (P₁.J (y 1)) (P.J (y 1)) p₁ p₂ (T.fromCoords a p₁ w)) := by
    intro w
    have hpts : pts X₁ e (parg X₁ a e A F, θ) =
        (extChartAt T.I a p₁, extChartAt T.I a p₂) := by
      refine Prod.ext ?_ ?_
      · show e.symm (fblk 0 (parg X₁ a e A F)) = _
        unfold Tail.parg
        rw [fblk_packF]
        show e.symm (e (Tail.cpt1 X₁ a A F)) = _
        rw [c1, e.symm_apply_apply]
      · show e.symm (fblk 1 (parg X₁ a e A F)) = _
        unfold Tail.parg
        rw [fblk_packF]
        show e.symm (e (Tail.cpt X₁ a A F)) = _
        rw [c2, e.symm_apply_apply]
    have hA : cA X₁ R a e (parg X₁ a e A F, θ) =
        chartTr R a a (extChartAt T.I a p₁, extChartAt T.I a p₂) := by
      unfold CoreEst.cA
      rw [hpts]
      rfl
    have hJ0 : cJ0 X₁ X₁.path a e (parg X₁ a e A F, θ) =
        floerChartJ (P₁.J (y 1)) a (extChartAt T.I a p₁) := by
      unfold CoreEst.cJ0
      have h1 : tsC 1 (parg X₁ a e A F) = bT 1 F := by
        unfold Tail.parg
        rw [tsC_packF]
        rfl
      rw [hpts]
      dsimp only
      rw [h1]
      show floerChartJ (P₁.J (bT 1 F)) a _ = _
      rw [hs1]
    unfold CoreEst.cPhi
    rw [hA, hJ0]
    exact chartComplex_apply (inpt P u hP) R a a p₁ p₂ P₁.J P.J (y 1) h.src1 h.src2 _ hj w
  have hTc : ∀ w, Tc X₁ R P₀ a b e A F θ w =
      T.toCoords a p₂ (R.complexMap (P₀.J (y 1)) (P.J (y 1)) p₀ p₂ (T.fromCoords b p₀ w)) := by
    intro w
    unfold Tail.Tc
    rw [c0, c2, hs0]
    exact chartComplex_apply (inpt P u hP) R b a p₀ p₂ P₀.J P.J (y 1) h.src0 h.src2 _ hj w
  have hTe : ∃ L : T.E ≃L[ℝ] T.E, (L : T.E →L[ℝ] T.E) = Tc X₁ R P₀ a b e A F θ := by
    have hi : Function.Injective (Tc X₁ R P₀ a b e A F θ) := by
      intro w w' hw
      rw [hTc, hTc] at hw
      have h1 := congrArg (T.fromCoords a p₂) hw
      rw [fc_tc (inpt P u hP) a p₂ h.src2, fc_tc (inpt P u hP) a p₂ h.src2] at h1
      obtain ⟨un, hun⟩ := hunit
      have h2 : T.fromCoords b p₀ w = T.fromCoords b p₀ w' := by
        have h3 := congrArg (fun z => (↑un⁻¹ : T.E →L[ℝ] T.E) z) h1
        have h4 : ∀ z, (↑un⁻¹ : T.E →L[ℝ] T.E)
            (R.complexMap (P₀.J (y 1)) (P.J (y 1)) p₀ p₂ z) = z := fun z => by
          rw [← hun]
          exact congrArg (fun L : T.E →L[ℝ] T.E => L z) un.inv_mul
        simpa only [h4] using h3
      have h5 := congrArg (T.toCoords b p₀) h2
      rwa [tc_fc (inpt P u hP) b p₀ h.src0, tc_fc (inpt P u hP) b p₀ h.src0] at h5
    exact ⟨(LinearEquiv.ofInjectiveEndo (Tc X₁ R P₀ a b e A F θ).toLinearMap
      hi).toContinuousLinearEquiv, by ext w; rfl⟩
  obtain ⟨L, hL⟩ := hTe
  have hchain : ContinuousLinearMap.inverse (Tc X₁ R P₀ a b e A F θ)
      (cPhi X₁ R X₁.path a e (parg X₁ a e A F, θ) (T.toCoords a p₁ ηv)) =
        T.toCoords b p₀ η := by
    have h1 : cPhi X₁ R X₁.path a e (parg X₁ a e A F, θ) (T.toCoords a p₁ ηv) =
        Tc X₁ R P₀ a b e A F θ (T.toCoords b p₀ η) := by
      rw [hcPhi, hTc, fc_tc (inpt P u hP) a p₁ h.src1, fc_tc (inpt P u hP) b p₀ h.src0, hη]
    rw [h1, ← hL, ContinuousLinearMap.inverse_equiv]
    exact L.symm_apply_apply _
  rw [Tail.Phi]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [hG, hPsi, e.symm_apply_apply, hchain, c0]
  exact (Dlog_eq A b (bT 0 F) h.src0 h.img0 η).symm

end Ident

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail
end
