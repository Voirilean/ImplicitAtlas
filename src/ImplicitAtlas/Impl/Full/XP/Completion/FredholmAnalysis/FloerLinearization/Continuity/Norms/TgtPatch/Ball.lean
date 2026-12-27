import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerNormContinuityPieces
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch.Coords
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.Corrected.JSmooth.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.Chart
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topology.Basic

/-! The estimate near one point: the coefficient argument applied to the Floer data. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening
open scoped ENNReal ContDiff Topology Manifold

theorem sob_congr {U : Set PlaneCoord} {k : ℕ} {f f' : PlaneCoord → ℝ}
    (h : f =ᵐ[volume.restrict U] f') (hf : IsChartSobolev U k 2 f) :
    IsChartSobolev U k 2 f' := by
  obtain ⟨G, hG⟩ := hf
  exact ⟨G, fun ab hab => ⟨word_of_ae h.symm _ _ (hG ab hab).1, (hG ab hab).2⟩⟩

theorem norm_congr {U : Set PlaneCoord} {k : ℕ} {f f' : PlaneCoord → ℝ}
    (h : f =ᵐ[volume.restrict U] f') :
    chartSobolevNorm U k 2 f = chartSobolevNorm U k 2 f' := by
  unfold chartSobolevNorm
  rw [Topo.enorm_congr h]

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- The conjugate of an endomorphism of the model space by a frame. -/
def conj {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (e : E ≃L[ℝ] (Fin n → ℝ))
    (M : E →L[ℝ] E) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  (e : E →L[ℝ] (Fin n → ℝ)).comp (M.comp (e.symm : (Fin n → ℝ) →L[ℝ] E))

theorem conj_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (e : E ≃L[ℝ] (Fin n → ℝ)) (M : E →L[ℝ] E) (v : Fin n → ℝ) :
    conj e M v = e (M (e.symm v)) := rfl

theorem conj_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (e : E ≃L[ℝ] (Fin n → ℝ)) {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M : X → E →L[ℝ] E} {s : Set X} (hM : ContDiffOn ℝ ∞ M s) :
    ContDiffOn ℝ ∞ (fun x => conj e (M x)) s :=
  contDiffOn_const.clm_comp (hM.clm_comp contDiffOn_const)

/-- The bound for the derivatives of the difference of the two almost complex structures, from
the derivatives of the coordinate expressions. -/
theorem diff_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n m : ℕ}
    (e : E ≃L[ℝ] (Fin n → ℝ)) (L : E →L[ℝ] (Fin n → ℝ)) {f₁ f₂ : ℝ × E → E}
    {s : Set (ℝ × E)} (hs : IsOpen s) (h1 : ContDiffOn ℝ ∞ f₁ s) (h2 : ContDiffOn ℝ ∞ f₂ s)
    {ε : ℝ} (hε : 0 < ε) (K : Set (ℝ × (Fin n → ℝ)))
    (hK : ∀ z ∈ K, ((ContinuousLinearEquiv.refl ℝ ℝ).prod e.symm) z ∈ s)
    {i : ℕ} (hi : i ≤ m) {z : ℝ × (Fin n → ℝ)} (hz : z ∈ K)
    (hd : ‖iteratedFDeriv ℝ i f₁ (((ContinuousLinearEquiv.refl ℝ ℝ).prod e.symm) z) -
        iteratedFDeriv ℝ i f₂ (((ContinuousLinearEquiv.refl ℝ ℝ).prod e.symm) z)‖ <
      ε / ((‖L‖ + 1) *
        (‖(((ContinuousLinearEquiv.refl ℝ ℝ).prod e.symm :
          (ℝ × (Fin n → ℝ)) ≃L[ℝ] (ℝ × E)) : (ℝ × (Fin n → ℝ)) →L[ℝ] (ℝ × E))‖ + 1) ^ m)) :
    ‖iteratedFDeriv ℝ i (fun w => L (f₁ (((ContinuousLinearEquiv.refl ℝ ℝ).prod e.symm) w) -
      f₂ (((ContinuousLinearEquiv.refl ℝ ℝ).prod e.symm) w))) z‖ ≤ ε := by
  set g : (ℝ × (Fin n → ℝ)) ≃L[ℝ] (ℝ × E) := (ContinuousLinearEquiv.refl ℝ ℝ).prod e.symm with hg
  set G : ℝ := ‖(g : (ℝ × (Fin n → ℝ)) →L[ℝ] (ℝ × E))‖ with hG
  have hG0 : 0 ≤ G := norm_nonneg _
  have hgs : IsOpen (g ⁻¹' s) := hs.preimage g.continuous
  have hzs : g z ∈ s := hK z hz
  have hsub : ContDiffOn ℝ ∞ (fun p => f₁ p - f₂ p) s := h1.sub h2
  have hcomp : ContDiffOn ℝ ∞ (fun w => (fun p => f₁ p - f₂ p) (g w)) (g ⁻¹' s) :=
    hsub.comp g.contDiff.contDiffOn (mapsTo_preimage g s)
  have hin : iteratedFDerivWithin ℝ i (fun p => f₁ p - f₂ p) s (g z) =
      iteratedFDeriv ℝ i f₁ (g z) - iteratedFDeriv ℝ i f₂ (g z) := by
    have := iteratedFDerivWithin_add_apply (𝕜 := ℝ) (i := i) (f := fun p => f₁ p - f₂ p)
      (g := f₂) (s := s) (x := g z) (hsub.of_le (nat_le_smooth i)) (h2.of_le (nat_le_smooth i))
      hs.uniqueDiffOn hzs
    have e : (fun p => f₁ p - f₂ p) + f₂ = f₁ := by
      funext p
      simp
    rw [e, iteratedFDerivWithin_of_isOpen i hs hzs, iteratedFDerivWithin_of_isOpen i hs hzs,
      iteratedFDerivWithin_of_isOpen i hs hzs] at this
    rw [iteratedFDerivWithin_of_isOpen i hs hzs, eq_sub_iff_add_eq]
    exact this.symm
  have hR := g.iteratedFDerivWithin_comp_right (fun p => f₁ p - f₂ p) hs.uniqueDiffOn hzs i
  have hnR : ‖iteratedFDeriv ℝ i (fun w => f₁ (g w) - f₂ (g w)) z‖ ≤
      ‖iteratedFDeriv ℝ i f₁ (g z) - iteratedFDeriv ℝ i f₂ (g z)‖ * G ^ i := by
    rw [← iteratedFDerivWithin_of_isOpen i hgs (show z ∈ g ⁻¹' s from hzs)]
    change ‖iteratedFDerivWithin ℝ i ((fun p => f₁ p - f₂ p) ∘ g) (g ⁻¹' s) z‖ ≤ _
    rw [hR, hin]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow : G ^ i ≤ (G + 1) ^ m :=
    (pow_le_pow_left₀ hG0 (by linarith) i).trans (pow_le_pow_right₀ (by linarith) hi)
  have hg2 : ContDiffAt ℝ ∞ (fun w => f₁ (g w) - f₂ (g w)) z :=
    hcomp.contDiffAt (hgs.mem_nhds hzs)
  have h3 : ‖iteratedFDeriv ℝ i (fun w => f₁ (g w) - f₂ (g w)) z‖ ≤ ε / (‖L‖ + 1) := by
    have h4 : ε / ((‖L‖ + 1) * (G + 1) ^ m) * (G + 1) ^ m = ε / (‖L‖ + 1) := by
      have : (G + 1) ^ m ≠ 0 := (pow_pos (by linarith) _).ne'
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ this]
    rw [← h4]
    exact hnR.trans (mul_le_mul hd.le hpow (pow_nonneg hG0 _)
      (le_trans (norm_nonneg _) hd.le))
  change ‖iteratedFDeriv ℝ i (L ∘ fun w => f₁ (g w) - f₂ (g w)) z‖ ≤ ε
  rw [L.iteratedFDeriv_comp_left (hg2.of_le (nat_le_smooth i)) le_rfl]
  refine (L.norm_compContinuousMultilinearMap_le _).trans ?_
  refine (mul_le_mul_of_nonneg_left h3 (norm_nonneg L)).trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg L]

/-- The coefficient paths are smooth in the chart. -/
theorem jCoord_smooth (X : FloerCylinderInput) (a : X.target.M) (v : X.target.E) :
    ContDiffOn ℝ ∞ (fun p : ℝ × X.target.E => X.complexAt p.1 a p.2 v)
      (Set.univ ×ˢ (X.localChart a).target) :=
  (corrected_complex_joint_smooth X a).clm_apply contDiffOn_const

/-! ### The operators in frame coordinates -/

theorem from_to (X : FloerCylinderInput) (c x : X.target.M)
    (hx : x ∈ (extChartAt X.target.I c).source) (w : X.target.E) :
    X.target.fromCoords c x (X.target.toCoords c x w) = w :=
  Bridge.fromCoords_toCoords X c x hx w

theorem complex_apply (X : FloerCylinderInput) (s : ℝ) (c x : X.target.M)
    (hx : x ∈ (extChartAt X.target.I c).source) (w : X.target.E) :
    X.complexAt s c (extChartAt X.target.I c x) (X.target.toCoords c x w) =
      X.target.toCoords c x ((X.path.J s).endo x w) := by
  rw [Bridge.complexAt_chart X s c x hx]
  have h := Bridge.fromCoords_toCoords X c x hx w
  exact congrArg (fun z => X.target.toCoords c x
    ((show X.target.E →L[ℝ] X.target.E from (X.path.J s).endo x) z)) h

/-- The real transport read in the chart at `c`. -/
def phat (P : FloerRealTransport T) (c : T.M) (z : T.E × T.E) : T.E →L[ℝ] T.E :=
  (T.toCoords c ((extChartAt T.I c).symm z.2)).comp
    ((P.map ((extChartAt T.I c).symm z.1) ((extChartAt T.I c).symm z.2)).comp
      (T.fromCoords c ((extChartAt T.I c).symm z.1)))

def domD (P : FloerRealTransport T) (c : T.M) : Set (T.E × T.E) :=
  {z | z.1 ∈ (extChartAt T.I c).target ∧ z.2 ∈ (extChartAt T.I c).target ∧
    ((extChartAt T.I c).symm z.1, (extChartAt T.I c).symm z.2) ∈ P.diagNbhd}

theorem domD_open (P : FloerRealTransport T) (c : T.M) : IsOpen (domD P c) := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  have h1 : IsOpen ((extChartAt T.I c).target ×ˢ (extChartAt T.I c).target) :=
    (isOpen_extChartAt_target c).prod (isOpen_extChartAt_target c)
  have h2 : ContinuousOn
      (fun z : T.E × T.E => ((extChartAt T.I c).symm z.1, (extChartAt T.I c).symm z.2))
      ((extChartAt T.I c).target ×ˢ (extChartAt T.I c).target) :=
    ((continuousOn_extChartAt_symm c).comp continuous_fst.continuousOn fun z hz => hz.1).prod
      ((continuousOn_extChartAt_symm c).comp continuous_snd.continuousOn fun z hz => hz.2)
  have h3 := h2.isOpen_inter_preimage h1 P.isOpen_diagNbhd
  have e : domD P c = (extChartAt T.I c).target ×ˢ (extChartAt T.I c).target ∩
      (fun z : T.E × T.E => ((extChartAt T.I c).symm z.1, (extChartAt T.I c).symm z.2)) ⁻¹'
        P.diagNbhd := by
    ext z
    simp only [domD, mem_setOf_eq, mem_inter_iff, mem_prod, mem_preimage, and_assoc]
  rw [e]
  exact h3

theorem phat_smooth (P : FloerRealTransport T) (c : T.M) :
    ContDiffOn ℝ ∞ (phat P c) (domD P c) := by
  intro z hz
  obtain ⟨hz1, hz2, hz3⟩ := hz
  have hs1 := (extChartAt T.I c).map_target hz1
  have hs2 := (extChartAt T.I c).map_target hz2
  obtain ⟨V₁, V₂, hV1, hV2, h1, h2, hsm⟩ := P.smooth_in_charts _ _ hz3 c c hs1 hs2
  rw [(extChartAt T.I c).right_inv hz1] at h1
  rw [(extChartAt T.I c).right_inv hz2] at h2
  have hat : ContDiffAt ℝ ∞ (phat P c) z :=
    (hsm.contDiffAt ((hV1.prod hV2).mem_nhds ⟨h1, h2⟩)).of_le le_rfl
  exact hat.contDiffWithinAt

theorem phat_apply (X : FloerCylinderInput) (P : FloerRealTransport X.target) (c x y : X.target.M)
    (hx : x ∈ (extChartAt X.target.I c).source) (hy : y ∈ (extChartAt X.target.I c).source)
    (w : X.target.E) :
    phat P c (extChartAt X.target.I c x, extChartAt X.target.I c y)
        (X.target.toCoords c x w) = X.target.toCoords c y (P.map x y w) := by
  unfold phat
  simp only [ContinuousLinearMap.comp_apply]
  rw [(extChartAt X.target.I c).left_inv hx, (extChartAt X.target.I c).left_inv hy,
    from_to X c x hx]

/-- The argument of the coefficients: the two points in frame coordinates and `s`. -/
def coeff (u0 u1 : FloerCylinderMap T p q) (c : T.M) {n : ℕ} (e : T.E ≃L[ℝ] (Fin n → ℝ))
    (y : PlaneCoord) : Fin (n + n + 1) → ℝ :=
  enc (e (extChartAt T.I c (u1.outward true y))) (e (extChartAt T.I c (u0.outward true y))) (y 1)

def pairMap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (e : E ≃L[ℝ] (Fin n → ℝ)) : (Fin (n + n + 1) → ℝ) →L[ℝ] E × E :=
  ((e.symm : (Fin n → ℝ) →L[ℝ] E).comp (pr2 n)).prod ((e.symm : (Fin n → ℝ) →L[ℝ] E).comp (pr1 n))

def arg1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (e : E ≃L[ℝ] (Fin n → ℝ)) : (Fin (n + n + 1) → ℝ) →L[ℝ] ℝ × E :=
  (pr3 n).prod ((e.symm : (Fin n → ℝ) →L[ℝ] E).comp (pr1 n))

def arg0 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (e : E ≃L[ℝ] (Fin n → ℝ)) : (Fin (n + n + 1) → ℝ) →L[ℝ] ℝ × E :=
  (pr3 n).prod ((e.symm : (Fin n → ℝ) →L[ℝ] E).comp (pr2 n))

def pOp (P : FloerRealTransport T) (C0 : ℝ × T.E → T.E →L[ℝ] T.E) (c : T.M) {n : ℕ}
    (e : T.E ≃L[ℝ] (Fin n → ℝ)) (F : Fin (n + n + 1) → ℝ) : T.E →L[ℝ] T.E :=
  (phat P c (pairMap e F)).comp (C0 (arg0 e F))

def mOp (P : FloerRealTransport T) (C0 C1 : ℝ × T.E → T.E →L[ℝ] T.E) (c : T.M) {n : ℕ}
    (e : T.E ≃L[ℝ] (Fin n → ℝ)) (F : Fin (n + n + 1) → ℝ) : T.E →L[ℝ] T.E :=
  (1 / 2 : ℝ) • (phat P c (pairMap e F) - (C1 (arg1 e F)).comp (pOp P C0 c e F))

theorem conj_split {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (e : E ≃L[ℝ] (Fin n → ℝ)) (Φ Ca Cb J : E →L[ℝ] E) (v : Fin n → ℝ) :
    conj e ((1 / 2 : ℝ) • (Φ - Ca.comp (Φ.comp J))) v +
        conj e ((-(1 / 2) : ℝ) • (Cb - Ca)) (conj e (Φ.comp J) v) =
      conj e ((1 / 2 : ℝ) • (Φ - Cb.comp (Φ.comp J))) v := by
  simp only [conj_apply, e.symm_apply_apply, ← map_add]
  congr 1
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply]
  module

/-- The component of the transported form in the patch coordinates. -/
def tcoord (P : FloerRealTransport T) (P0 P1 : FloerCylinderPath T p q)
    (u0 u1 : FloerCylinderMap T p q) (c : T.M) {n : ℕ} (e : T.E ≃L[ℝ] (Fin n → ℝ))
    (η : PlaneCoord → T.E) (y : PlaneCoord) : Fin n → ℝ :=
  e (T.toCoords c (u1.outward true y)
    (P.complexMap (P0.J (y 1)) (P1.J (y 1)) (u0.outward true y) (u1.outward true y) (η y)))

abbrev inp (P1 : FloerCylinderPath T p q) (u1 : FloerCylinderMap T p q)
    (h1 : P1.admissible k δ) : FloerCylinderInput :=
  ⟨T, p, q, P1, u1, k, δ, h1⟩

/-- The operator in frame coordinates applied to the reference coordinates of the section gives
the coordinates of the transported section. -/
theorem mOp_apply (P : FloerRealTransport T) (P0 P1 : FloerCylinderPath T p q)
    (u0 u1 : FloerCylinderMap T p q) (h0 : P0.admissible k δ) (h1 : P1.admissible k δ)
    (c : T.M) {n : ℕ} (e : T.E ≃L[ℝ] (Fin n → ℝ)) (η : PlaneCoord → T.E) (y : PlaneCoord)
    (hs0 : u0.outward true y ∈ (extChartAt T.I c).source)
    (hs1 : u1.outward true y ∈ (extChartAt T.I c).source) :
    conj e (mOp P (fun z => (inp P0 u0 h0).complexAt z.1 c z.2)
        (fun z => (inp P1 u1 h1).complexAt z.1 c z.2) c e (coeff u0 u1 c e y))
        (e (T.toCoords c (u0.outward true y) (η y))) =
      tcoord P P0 P1 u0 u1 c e η y := by
  have e1 : pr1 n (coeff u0 u1 c e y) = e (extChartAt T.I c (u1.outward true y)) :=
    pr1_enc _ _ _
  have e2 : pr2 n (coeff u0 u1 c e y) = e (extChartAt T.I c (u0.outward true y)) :=
    pr2_enc _ _ _
  have e3 : pr3 n (coeff u0 u1 c e y) = y 1 := pr3_enc _ _ _
  have hp : pairMap e (coeff u0 u1 c e y) =
      (extChartAt T.I c (u0.outward true y), extChartAt T.I c (u1.outward true y)) := by
    refine Prod.ext ?_ ?_
    · show e.symm (pr2 n (coeff u0 u1 c e y)) = _
      rw [e2, e.symm_apply_apply]
    · show e.symm (pr1 n (coeff u0 u1 c e y)) = _
      rw [e1, e.symm_apply_apply]
  have a1 : arg1 e (coeff u0 u1 c e y) = (y 1, extChartAt T.I c (u1.outward true y)) := by
    refine Prod.ext e3 ?_
    show e.symm (pr1 n (coeff u0 u1 c e y)) = _
    rw [e1, e.symm_apply_apply]
  have a0 : arg0 e (coeff u0 u1 c e y) = (y 1, extChartAt T.I c (u0.outward true y)) := by
    refine Prod.ext e3 ?_
    show e.symm (pr2 n (coeff u0 u1 c e y)) = _
    rw [e2, e.symm_apply_apply]
  have hΦ : ∀ w : T.E, phat P c (extChartAt T.I c (u0.outward true y),
        extChartAt T.I c (u1.outward true y)) (T.toCoords c (u0.outward true y) w) =
      T.toCoords c (u1.outward true y) (P.map (u0.outward true y) (u1.outward true y) w) :=
    fun w => phat_apply (inp P0 u0 h0) P c _ _ hs0 hs1 w
  have hC0 : ∀ w : T.E, (inp P0 u0 h0).complexAt (y 1) c
        (extChartAt T.I c (u0.outward true y)) (T.toCoords c (u0.outward true y) w) =
      T.toCoords c (u0.outward true y) ((P0.J (y 1)).endo (u0.outward true y) w) :=
    fun w => complex_apply (inp P0 u0 h0) (y 1) c _ hs0 w
  have hC1 : ∀ w : T.E, (inp P1 u1 h1).complexAt (y 1) c
        (extChartAt T.I c (u1.outward true y)) (T.toCoords c (u1.outward true y) w) =
      T.toCoords c (u1.outward true y) ((P1.J (y 1)).endo (u1.outward true y) w) :=
    fun w => complex_apply (inp P1 u1 h1) (y 1) c _ hs1 w
  unfold tcoord
  rw [conj_apply, e.symm_apply_apply]
  congr 1
  unfold mOp pOp
  rw [hp, a1, a0]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply]
  rw [hΦ, hC0, hΦ, hC1]
  unfold FloerRealTransport.complexMap
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, _root_.map_smul, _root_.map_sub]
  rfl

theorem coeff_cont (u0 u1 : FloerCylinderMap T p q) (c : T.M) {n : ℕ}
    (e : T.E ≃L[ℝ] (Fin n → ℝ)) {s : Set PlaneCoord}
    (h0 : ∀ y ∈ s, u0.outward true y ∈ (extChartAt T.I c).source)
    (h1 : ∀ y ∈ s, u1.outward true y ∈ (extChartAt T.I c).source) :
    ContinuousOn (coeff u0 u1 c e) s := by
  refine continuousOn_pi.2 fun i => ?_
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i =>
      simp only [coeff, enc_first]
      exact (continuous_apply i).comp_continuousOn (Topo.coordB_cont c e u1 true h1)
    | right i =>
      simp only [coeff, enc_second]
      exact (continuous_apply i).comp_continuousOn (Topo.coordB_cont c e u0 true h0)
  | right i =>
    simp only [coeff, enc_third]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousOn

theorem coeff_sob (P1 : FloerCylinderPath T p q) (hP1 : P1.admissible k δ)
    (u0 u1 : FloerCylinderMap T p q) (hu0 : u0.localW k) (hu1 : u1.localW k)
    (c : T.M) {n : ℕ} (e : T.E ≃L[ℝ] (Fin n → ℝ)) (y0 : PlaneCoord) {r : ℝ}
    (h0 : ∀ y ∈ closedBall y0 r, u0.outward true y ∈ (extChartAt T.I c).source)
    (h1 : ∀ y ∈ closedBall y0 r, u1.outward true y ∈ (extChartAt T.I c).source) :
    ∀ i, IsChartSobolev (ball y0 r) (k - 1) 2 (fun y => coeff u0 u1 c e y i) := by
  have A0 := Tube.coord_sobolev (inp P1 u0 hP1) hu0 true c e y0 h0
  have A1 := Tube.coord_sobolev (inp P1 u1 hP1) hu1 true c e y0 h1
  intro i
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i =>
      simp only [coeff, enc_first]
      exact sob_mono (Nat.sub_le k 1) (A1 i)
    | right i =>
      simp only [coeff, enc_second]
      exact sob_mono (Nat.sub_le k 1) (A0 i)
  | right i =>
    simp only [coeff, enc_third]
    exact smooth_sob isOpen_ball
      ((isCompact_closedBall y0 r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (k - 1)

/-- The estimate near one point: in a neighbourhood of `a` in the stage, the patch coordinates of
the transported forms differ from those at `a` by a small multiple of the reference norm. -/
theorem ball_est (hl : FloerLocalMultiplierContinuity) (hc : FloerUniformCompositionBound)
    (P : FloerRealTransport T) (P0 : FloerCylinderPath T p q) (hP0 : P0.admissible k δ)
    (u0 : FloerCylinderMap T p q) (hu0 : u0.localW k) {R : ℕ} (a : FloerStage T p q k δ R)
    (hdiag : ∀ y, (u0.outward true y, a.map.outward true y) ∈ P.diagNbhd)
    (c : T.M) {n : ℕ} (e : T.E ≃L[ℝ] (Fin n → ℝ)) (y0 : PlaneCoord) {r : ℝ} (hr : 0 < r)
    (hsrc0 : ∀ y ∈ closedBall y0 r, u0.outward true y ∈ (extChartAt T.I c).source)
    (hsrca : ∀ y ∈ closedBall y0 r, a.map.outward true y ∈ (extChartAt T.I c).source)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ O : Set (FloerPair T p q),
      @IsOpen _ (TopologicalSpace.generateFrom
        {s | FloerBasic k δ (fun _ => Set.univ) 0 s}) O ∧ a.view ∈ O ∧
      ∀ b : FloerStage T p q k δ R, b.view ∈ O →
        (∀ y, (u0.outward true y, b.map.outward true y) ∈ P.diagNbhd) →
        ∀ η : PlaneCoord → T.E,
          (∀ i, IsChartSobolev (ball y0 (r / 2)) (k - 1) 2
            (fun y => e (T.toCoords c (u0.outward true y) (η y)) i)) →
          (∀ i, IsChartSobolev (ball y0 (r / 4)) (k - 1) 2
            (fun y => tcoord P P0 b.path u0 b.map c e η y i -
              tcoord P P0 a.path u0 a.map c e η y i)) ∧
          ∑ i, chartSobolevNorm (ball y0 (r / 4)) (k - 1) 2
              (fun y => tcoord P P0 b.path u0 b.map c e η y i -
                tcoord P P0 a.path u0 a.map c e η y i) ≤
            ε * ∑ i, chartSobolevNorm (ball y0 (r / 2)) (k - 1) 2
              (fun y => e (T.toCoords c (u0.outward true y) (η y)) i) := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI : FiniteDimensional ℝ T.E := T.σ.finite
  have hk : 6 ≤ k := hP0.1
  set C0 : ℝ × T.E → T.E →L[ℝ] T.E := fun z => (inp P0 u0 hP0).complexAt z.1 c z.2 with hC0def
  set Ca : ℝ × T.E → T.E →L[ℝ] T.E :=
    fun z => (inp a.path a.map a.small).complexAt z.1 c z.2 with hCadef
  have hC0 : ContDiffOn ℝ ∞ C0 (univ ×ˢ (extChartAt T.I c).target) :=
    corrected_complex_joint_smooth (inp P0 u0 hP0) c
  have hCa : ContDiffOn ℝ ∞ Ca (univ ×ˢ (extChartAt T.I c).target) :=
    corrected_complex_joint_smooth (inp a.path a.map a.small) c
  set W : Set (Fin (n + n + 1) → ℝ) := pairMap e ⁻¹' domD P c with hWdef
  have hWo : IsOpen W := (domD_open P c).preimage (pairMap e).continuous
  have hph : ContDiffOn ℝ ∞ (fun F => phat P c (pairMap e F)) W :=
    (phat_smooth P c).comp (pairMap e).contDiff.contDiffOn (mapsTo_preimage _ _)
  have h0W : ContDiffOn ℝ ∞ (fun F => C0 (arg0 e F)) W :=
    hC0.comp (arg0 e).contDiff.contDiffOn fun F hF => ⟨mem_univ _, hF.1⟩
  have haW : ContDiffOn ℝ ∞ (fun F => Ca (arg1 e F)) W :=
    hCa.comp (arg1 e).contDiff.contDiffOn fun F hF => ⟨mem_univ _, hF.2.1⟩
  have hpW : ContDiffOn ℝ ∞ (pOp P C0 c e) W := hph.clm_comp h0W
  have hmW : ContDiffOn ℝ ∞ (mOp P C0 Ca c e) W :=
    (hph.sub (haW.clm_comp hpW)).const_smul (1 / 2 : ℝ)
  have hfaW : ∀ y ∈ closedBall y0 (3 * r / 4), coeff u0 a.map c e y ∈ W := by
    intro y hy
    have hyr : y ∈ closedBall y0 r := closedBall_subset_closedBall (by linarith) hy
    have h0 := hsrc0 y hyr
    have h1 := hsrca y hyr
    have hp : pairMap e (coeff u0 a.map c e y) =
        (extChartAt T.I c (u0.outward true y), extChartAt T.I c (a.map.outward true y)) := by
      refine Prod.ext ?_ ?_
      · show e.symm (pr2 n (coeff u0 a.map c e y)) = _
        unfold coeff
        rw [pr2_enc, e.symm_apply_apply]
      · show e.symm (pr1 n (coeff u0 a.map c e y)) = _
        unfold coeff
        rw [pr1_enc, e.symm_apply_apply]
    show pairMap e (coeff u0 a.map c e y) ∈ domD P c
    rw [hp]
    refine ⟨(extChartAt T.I c).map_source h0, (extChartAt T.I c).map_source h1, ?_⟩
    dsimp only
    rw [(extChartAt T.I c).left_inv h0, (extChartAt T.I c).left_inv h1]
    exact hdiag y
  set Ω : Set (ℝ × (Fin n → ℝ)) := {z | e.symm z.2 ∈ (extChartAt T.I c).target} with hΩdef
  have hΩ : IsOpen Ω :=
    (isOpen_extChartAt_target c).preimage (e.symm.continuous.comp continuous_snd)
  have hWΩ : ∀ F ∈ W, (pr3 n).prod (pr1 n) F ∈ Ω := fun F hF => hF.2.1
  have hball : ∀ y ∈ ball y0 r, y ∈ closedBall y0 r := fun y hy => ball_subset_closedBall hy
  obtain ⟨η₁, δ₁, K, hη, hδ, hK, hKΩ, hcore⟩ :=
    core hl hc (N := n + n + 1) (d := n) (m := k - 1) (by omega) y0 hr (coeff u0 a.map c e)
      (coeff_cont u0 a.map c e (fun y hy => hsrc0 y (hball y hy))
        (fun y hy => hsrca y (hball y hy)))
      (coeff_sob P0 hP0 u0 a.map hu0 a.weighted.1 c e y0 hsrc0 hsrca)
      W hWo hfaW (fun F => conj e (mOp P C0 Ca c e F)) (conj_smooth e hmW)
      (fun F => conj e (pOp P C0 c e F)) (conj_smooth e hpW)
      ((pr3 n).prod (pr1 n)) Ω hΩ hWΩ ε hε
  obtain ⟨S, hS, haS, hSprop⟩ := Topo.core_near (k := k) (δ := δ) (fun _ => Set.univ) 0 a.map
    a.weighted true c e y0 hr hsrca (ε := η₁ / (n + 1)) (div_pos hη (by positivity))
  set g : (ℝ × (Fin n → ℝ)) ≃L[ℝ] (ℝ × T.E) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prod e.symm with hgdef
  set L : T.E →L[ℝ] (Fin n → ℝ) := (-(1 / 2) : ℝ) • (e : T.E →L[ℝ] (Fin n → ℝ)) with hLdef
  set εj : ℝ := δ₁ / ((‖L‖ + 1) *
    (‖(g : (ℝ × (Fin n → ℝ)) →L[ℝ] (ℝ × T.E))‖ + 1) ^ (k - 1)) with hεjdef
  have hεj : 0 < εj := div_pos hδ (by positivity)
  set J : Fin k → Fin n → Set (FloerPair T p q) := fun i j =>
    {z | ∀ y ∈ g '' K,
      ‖iteratedFDeriv ℝ i (z.1.jCoord c (e.symm (Pi.single j 1))) y -
        iteratedFDeriv ℝ i (a.path.jCoord c (e.symm (Pi.single j 1))) y‖ < εj} with hJdef
  have hJ : ∀ i j, FloerBasic k δ (fun _ => Set.univ) 0 (J i j) := by
    intro i j
    refine FloerBasic.j a.path c (e.symm (Pi.single j 1)) i (g '' K) (hK.image g.continuous)
      ?_ εj hεj
    rintro z ⟨w, hw, rfl⟩
    exact hKΩ hw
  letI : TopologicalSpace (FloerPair T p q) :=
    TopologicalSpace.generateFrom {s | FloerBasic k δ (fun _ => Set.univ) 0 s}
  refine ⟨S ∩ ⋂ i, ⋂ j, J i j, ?_, ?_, ?_⟩
  · have hSo : IsOpen S := TopologicalSpace.isOpen_generateFrom_of_mem hS
    exact hSo.inter (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      TopologicalSpace.isOpen_generateFrom_of_mem (hJ i j))
  · refine ⟨haS _, mem_iInter.2 fun i => mem_iInter.2 fun j => ?_⟩
    intro y _
    show ‖iteratedFDeriv ℝ i (a.path.jCoord c (e.symm (Pi.single j 1))) y -
      iteratedFDeriv ℝ i (a.path.jCoord c (e.symm (Pi.single j 1))) y‖ < εj
    rw [sub_self, norm_zero]
    exact hεj
  intro b hbO hdiagb η hηs
  obtain ⟨hbS, hbJ⟩ := hbO
  obtain ⟨hsrcb, hbn⟩ := hSprop b.view hbS
  replace hsrcb : ∀ y ∈ closedBall y0 r, b.map.outward true y ∈ (extChartAt T.I c).source := hsrcb
  set Cb : ℝ × T.E → T.E →L[ℝ] T.E :=
    fun z => (inp b.path b.map b.small).complexAt z.1 c z.2 with hCbdef
  have hCb : ContDiffOn ℝ ∞ Cb (univ ×ˢ (extChartAt T.I c).target) :=
    corrected_complex_joint_smooth (inp b.path b.map b.small) c
  set D : ℝ × (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    fun z => conj e ((-(1 / 2) : ℝ) • (Cb (g z) - Ca (g z))) with hDdef
  have hgΩ : MapsTo g Ω (univ ×ˢ (extChartAt T.I c).target) := fun z hz => ⟨mem_univ _, hz⟩
  have hDs : ContDiffOn ℝ ∞ D Ω :=
    conj_smooth e (((hCb.comp g.contDiff.contDiffOn hgΩ).sub
      (hCa.comp g.contDiff.contDiffOn hgΩ)).const_smul _)
  have hfs := coeff_sob b.path b.small u0 b.map hu0 b.weighted.1 c e y0
    hsrc0 hsrcb
  have hfa := coeff_sob P0 hP0 u0 a.map hu0 a.weighted.1 c e y0 hsrc0 hsrca
  have hdn : (∑ i, chartSobolevENorm (ball y0 r) (k - 1) 2
      (fun y => coeff u0 b.map c e y i - coeff u0 a.map c e y i)) ≤ ENNReal.ofReal η₁ := by
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    have z1 : ∀ i : Fin n, chartSobolevENorm (ball y0 r) (k - 1) 2
        (fun y => coeff u0 b.map c e y (Fin.castAdd 1 (Fin.natAdd n i)) -
          coeff u0 a.map c e y (Fin.castAdd 1 (Fin.natAdd n i))) = 0 := by
      intro i
      simp only [coeff, enc_second, sub_self]
      exact Topo.enorm_zero _
    have z2 : ∀ i : Fin 1, chartSobolevENorm (ball y0 r) (k - 1) 2
        (fun y => coeff u0 b.map c e y (Fin.natAdd (n + n) i) -
          coeff u0 a.map c e y (Fin.natAdd (n + n) i)) = 0 := by
      intro i
      simp only [coeff, enc_third, sub_self]
      exact Topo.enorm_zero _
    have z3 : ∀ i : Fin n, chartSobolevENorm (ball y0 r) (k - 1) 2
        (fun y => coeff u0 b.map c e y (Fin.castAdd 1 (Fin.castAdd n i)) -
          coeff u0 a.map c e y (Fin.castAdd 1 (Fin.castAdd n i))) ≤
          ENNReal.ofReal (η₁ / (n + 1)) := by
      intro i
      simp only [coeff, enc_first]
      exact (enorm_mono (Nat.sub_le k 1) _).trans (hbn i)
    rw [Finset.sum_eq_zero fun i _ => z1 i, Finset.sum_eq_zero fun i _ => z2 i, add_zero,
      add_zero]
    refine (Finset.sum_le_sum fun i _ => z3 i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [hη]
  have hDb : ∀ j : Fin n, ∀ i ≤ k - 1, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ i (fun z => D z (Pi.single j 1)) z‖ ≤ δ₁ := by
    intro j i hi z hz
    have hfun : (fun z => D z (Pi.single j 1)) =
        fun w => L (Cb (g w) (e.symm (Pi.single j 1)) - Ca (g w) (e.symm (Pi.single j 1))) := by
      funext w
      simp only [hDdef, hLdef, conj_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sub_apply, _root_.map_smul, ContinuousLinearEquiv.coe_coe]
      try rfl
    rw [hfun]
    have hik : i < k := by omega
    refine diff_bound (m := k - 1) e L (f₁ := fun z => Cb z (e.symm (Pi.single j 1)))
      (f₂ := fun z => Ca z (e.symm (Pi.single j 1))) (s := univ ×ˢ (extChartAt T.I c).target)
      (isOpen_univ.prod (isOpen_extChartAt_target c)) (hCb.clm_apply contDiffOn_const)
      (hCa.clm_apply contDiffOn_const) hδ K (fun w hw => hgΩ (hKΩ hw)) hi hz ?_
    exact mem_iInter.1 (mem_iInter.1 hbJ ⟨i, hik⟩) j (g z) (mem_image_of_mem _ hz)
  obtain ⟨h1, h2⟩ := hcore (coeff u0 b.map c e) D
    (coeff_cont u0 b.map c e (fun y hy => hsrc0 y (hball y hy))
      (fun y hy => hsrcb y (hball y hy)))
    (fun i => sob_sub isOpen_ball (hfs i) (hfa i)) hdn hDs hDb
    (fun y => e (T.toCoords c (u0.outward true y) (η y))) hηs
  have hae' : ∀ i, (fun y =>
      (conj e (mOp P C0 Ca c e (coeff u0 b.map c e y))
          (e (T.toCoords c (u0.outward true y) (η y))) +
        D ((pr3 n).prod (pr1 n) (coeff u0 b.map c e y))
          (conj e (pOp P C0 c e (coeff u0 b.map c e y))
            (e (T.toCoords c (u0.outward true y) (η y)))) -
        conj e (mOp P C0 Ca c e (coeff u0 a.map c e y))
          (e (T.toCoords c (u0.outward true y) (η y)))) i)
      =ᵐ[volume.restrict (ball y0 (r / 4))]
      (fun y => tcoord P P0 b.path u0 b.map c e η y i -
        tcoord P P0 a.path u0 a.map c e η y i) := by
    intro i
    refine ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_
    have hyr : y ∈ closedBall y0 r :=
      ball_subset_closedBall (ball_subset_ball (by linarith) hy)
    have h0 := hsrc0 y hyr
    have ha1 := hsrca y hyr
    have hb1 := hsrcb y hyr
    have Ha : conj e (mOp P C0 Ca c e (coeff u0 a.map c e y))
        (e (T.toCoords c (u0.outward true y) (η y))) = tcoord P P0 a.path u0 a.map c e η y :=
      mOp_apply P P0 a.path u0 a.map hP0 a.small c e η y h0 ha1
    have Hb : conj e (mOp P C0 Cb c e (coeff u0 b.map c e y))
        (e (T.toCoords c (u0.outward true y) (η y))) = tcoord P P0 b.path u0 b.map c e η y :=
      mOp_apply P P0 b.path u0 b.map hP0 b.small c e η y h0 hb1
    have hsplit : conj e (mOp P C0 Ca c e (coeff u0 b.map c e y))
          (e (T.toCoords c (u0.outward true y) (η y))) +
        D ((pr3 n).prod (pr1 n) (coeff u0 b.map c e y))
          (conj e (pOp P C0 c e (coeff u0 b.map c e y))
            (e (T.toCoords c (u0.outward true y) (η y)))) =
        conj e (mOp P C0 Cb c e (coeff u0 b.map c e y))
          (e (T.toCoords c (u0.outward true y) (η y))) :=
      conj_split e _ (Ca (arg1 e (coeff u0 b.map c e y))) (Cb (arg1 e (coeff u0 b.map c e y)))
        _ _
    show (_ + _ - _ : Fin n → ℝ) i = _
    rw [hsplit, Hb, Ha]
    rfl
  have h1' : ∀ i, IsChartSobolev (ball y0 (r / 4)) (k - 1) 2
      (fun y => tcoord P P0 b.path u0 b.map c e η y i -
        tcoord P P0 a.path u0 a.map c e η y i) := fun i => sob_congr (hae' i) (h1 i)
  refine ⟨h1', ?_⟩
  have h3 : (∑ i, chartSobolevENorm (ball y0 (r / 4)) (k - 1) 2
      (fun y => tcoord P P0 b.path u0 b.map c e η y i -
        tcoord P P0 a.path u0 a.map c e η y i)) ≤
      ENNReal.ofReal ε * ∑ i, chartSobolevENorm (ball y0 (r / 2)) (k - 1) 2
        (fun y => e (T.toCoords c (u0.outward true y) (η y)) i) := by
    refine le_trans (le_of_eq ?_) h2
    exact Finset.sum_congr rfl fun i _ => (Topo.enorm_congr (hae' i)).symm
  rw [Finset.sum_congr rfl fun i _ => enorm_real isOpen_ball (h1' i),
    Finset.sum_congr rfl fun i _ => enorm_real isOpen_ball (hηs i),
    ← ENNReal.ofReal_sum_of_nonneg fun i _ => ?_,
    ← ENNReal.ofReal_sum_of_nonneg fun i _ => ?_, ← ENNReal.ofReal_mul hε.le,
    ENNReal.ofReal_le_ofReal_iff] at h3
  · exact h3
  · exact mul_nonneg hε.le (Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg)
  · exact ENNReal.toReal_nonneg
  · exact ENNReal.toReal_nonneg

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch
