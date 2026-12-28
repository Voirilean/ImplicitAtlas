import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst.Symbol
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail.Geom

/-! The pulled-back value of C.13.2 in the coordinates of a smooth end tube, with the base point
`x₁` for the local formula, as one smooth coefficient `Φ (f, θ)` applied to the coordinates of the
reference section and of its derivatives.

The data `f` consist of the time, the axial coordinate, the tube logarithms `v₀, v₁, v` of `u₀`,
`u₁`, `u` and their first derivatives. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst
  (jetIx Psi domZ isOpen_domZ Psi_smooth jθ jθ_smooth packF packG gDim fDim gIx gblk
    gblk_packG cPhi domZ_sub cPhi_smooth inverse_smooth jetDim)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
  (Ex domS isOpen_domS eS ex isOpen_eS ex_smooth lS lx isOpen_lS Dl Dl_smooth)
open scoped Manifold ContDiff Topology

/-! ### Transport read in two charts -/

section Charts

variable {T : FloerTarget} (P : FloerRealTransport T) (b a : T.M)

/-- The real transport from the chart at `b` to the chart at `a`. -/
def chartTr (z : T.E × T.E) : T.E →L[ℝ] T.E :=
  (T.toCoords a ((extChartAt T.I a).symm z.2)).comp
    ((P.map ((extChartAt T.I b).symm z.1) ((extChartAt T.I a).symm z.2)).comp
      (T.fromCoords b ((extChartAt T.I b).symm z.1)))

def trDom : Set (T.E × T.E) :=
  {z | z.1 ∈ (extChartAt T.I b).target ∧ z.2 ∈ (extChartAt T.I a).target ∧
    ((extChartAt T.I b).symm z.1, (extChartAt T.I a).symm z.2) ∈ P.diagNbhd}

theorem isOpen_trDom : IsOpen (trDom P b a) := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  have h1 : IsOpen ((extChartAt T.I b).target ×ˢ (extChartAt T.I a).target) :=
    (isOpen_extChartAt_target b).prod (isOpen_extChartAt_target a)
  have h2 : ContinuousOn
      (fun z : T.E × T.E => ((extChartAt T.I b).symm z.1, (extChartAt T.I a).symm z.2))
      ((extChartAt T.I b).target ×ˢ (extChartAt T.I a).target) :=
    ((continuousOn_extChartAt_symm b).comp continuous_fst.continuousOn fun z hz => hz.1).prod
      ((continuousOn_extChartAt_symm a).comp continuous_snd.continuousOn fun z hz => hz.2)
  have h3 := h2.isOpen_inter_preimage h1 P.isOpen_diagNbhd
  have e : trDom P b a = (extChartAt T.I b).target ×ˢ (extChartAt T.I a).target ∩
      (fun z : T.E × T.E => ((extChartAt T.I b).symm z.1, (extChartAt T.I a).symm z.2)) ⁻¹'
        P.diagNbhd := by
    ext z
    simp only [trDom, mem_setOf_eq, mem_inter_iff, mem_prod, mem_preimage, and_assoc]
  rw [e]
  exact h3

theorem chartTr_smooth : ContDiffOn ℝ ∞ (chartTr P b a) (trDom P b a) := by
  intro z hz
  obtain ⟨hz1, hz2, hz3⟩ := hz
  have hs1 := (extChartAt T.I b).map_target hz1
  have hs2 := (extChartAt T.I a).map_target hz2
  obtain ⟨V₁, V₂, hV1, hV2, h1, h2, hsm⟩ := P.smooth_in_charts _ _ hz3 b a hs1 hs2
  rw [(extChartAt T.I b).right_inv hz1] at h1
  rw [(extChartAt T.I a).right_inv hz2] at h2
  have hat : ContDiffAt ℝ ∞ (chartTr P b a) z :=
    (hsm.contDiffAt ((hV1.prod hV2).mem_nhds ⟨h1, h2⟩)).of_le le_rfl
  exact hat.contDiffWithinAt

end Charts

/-! ### Data coordinates -/

section Pack

variable (n : ℕ)

abbrev BIdx : Type := Fin 2 ⊕ (Fin 9 × Fin n)

abbrev bDim : ℕ := Fintype.card (BIdx n)

def bIx : BIdx n ≃ Fin (bDim n) := Fintype.equivFin _

variable {n}

def packB (ts : Fin 2 → ℝ) (blk : Fin 9 → Fin n → ℝ) : Fin (bDim n) → ℝ :=
  fun i => Sum.elim ts (fun x => blk x.1 x.2) ((bIx n).symm i)

/-- Time (`j = 0`) or axial coordinate (`j = 1`). -/
def bT (j : Fin 2) : (Fin (bDim n) → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (bDim n) => ℝ) (bIx n (Sum.inl j))

/-- The blocks: `v₀, v₁, v, ∂₀v₀, ∂₁v₀, ∂₀v₁, ∂₁v₁, ∂₀v, ∂₁v`. -/
def bV (j : Fin 9) : (Fin (bDim n) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun q =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (bDim n) => ℝ) (bIx n (Sum.inr (j, q)))

theorem bT_packB (ts : Fin 2 → ℝ) (blk : Fin 9 → Fin n → ℝ) (j : Fin 2) :
    bT j (packB ts blk) = ts j := by
  change packB ts blk (bIx n (Sum.inl j)) = ts j
  unfold packB
  rw [Equiv.symm_apply_apply]
  rfl

theorem bV_packB (ts : Fin 2 → ℝ) (blk : Fin 9 → Fin n → ℝ) (j : Fin 9) :
    bV j (packB ts blk) = blk j := by
  funext q
  change packB ts blk (bIx n (Sum.inr (j, q))) = blk j q
  unfold packB
  rw [Equiv.symm_apply_apply]
  rfl

/-- `packG` as a continuous linear map. -/
def packGL (d : ℕ) : (Fin 3 → Fin d → ℝ) →L[ℝ] (Fin (gDim d) → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) ((gIx d).symm i).2).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Fin d → ℝ) ((gIx d).symm i).1)

theorem packGL_apply (d : ℕ) (blk : Fin 3 → Fin d → ℝ) : packGL d blk = packG blk := rfl

end Pack

/-! ### The composite coefficient -/

section Coef

variable (F₁ : FloerCylinderInput) (R : FloerRealTransport F₁.target)
  (P₀ : FloerCylinderPath F₁.target F₁.p F₁.q) (a b : F₁.target.M) {d : ℕ}
  (e : F₁.target.E ≃L[ℝ] (Fin d → ℝ)) {o : FloerEnd F₁.target} (A : FloerTube o) {m : ℕ}
  (M0 : ℝ × (Fin A.n → ℝ) → (Fin m → ℝ) →L[ℝ] F₁.target.E)

local instance : FiniteDimensional ℝ F₁.target.E := F₁.target.σ.finite

/-- The tube coordinates `(t, v)` read from the data block `j`. -/
def pv (j : Fin 9) : (Fin (bDim A.n) → ℝ) →L[ℝ] ℝ × (Fin A.n → ℝ) :=
  (bT 0).prod (bV j)

/-- The derivative of `(t, v)` in the direction `i`, from the derivative block `j`. -/
def dv (i : Fin 2) (j : Fin 9) (F : Fin (bDim A.n) → ℝ) : ℝ × (Fin A.n → ℝ) :=
  (if i = 0 then 1 else 0, bV j F)

theorem dv_smooth (i : Fin 2) (j : Fin 9) : ContDiff ℝ ∞ (dv F₁ A i j) :=
  contDiff_const.prod (bV j).contDiff

/-- The chart points of `u₀` (chart `b`), `u₁` and `u` (chart `a`). -/
def cpt0 (F : Fin (bDim A.n) → ℝ) : F₁.target.E := ex A b (pv F₁ A 0 F)

def cpt1 (F : Fin (bDim A.n) → ℝ) : F₁.target.E := ex A a (pv F₁ A 1 F)

def cpt (F : Fin (bDim A.n) → ℝ) : F₁.target.E := ex A a (pv F₁ A 2 F)

/-- The derivatives of the chart points of `u₁` and `u`. -/
def dcpt1 (i : Fin 2) (F : Fin (bDim A.n) → ℝ) : F₁.target.E :=
  fderiv ℝ (ex A a) (pv F₁ A 1 F) (dv F₁ A i (5 + if i = 0 then 0 else 1) F)

def dcpt (i : Fin 2) (F : Fin (bDim A.n) → ℝ) : F₁.target.E :=
  fderiv ℝ (ex A a) (pv F₁ A 2 F) (dv F₁ A i (7 + if i = 0 then 0 else 1) F)

/-- The arguments of `CoreEst.Psi` with base `u₁`. -/
def parg (F : Fin (bDim A.n) → ℝ) : Fin (fDim d) → ℝ :=
  packF ![bT 0 F, bT 1 F] ![e (cpt1 F₁ a A F), e (cpt F₁ a A F), e (dcpt1 F₁ a A 0 F),
    e (dcpt1 F₁ a A 1 F), e (dcpt F₁ a A 0 F), e (dcpt F₁ a A 1 F)]

/-- The variables `(t, v₀, v₁, v)` of the input matrix. -/
def pjM : (Fin (bDim A.n) → ℝ) →L[ℝ] ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) × (Fin A.n → ℝ) :=
  (bT 0).prod ((bV 0).prod ((bV 1).prod (bV 2)))

def djM (i : Fin 2) (F : Fin (bDim A.n) → ℝ) :
    ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) × (Fin A.n → ℝ) :=
  (if i = 0 then 1 else 0, bV (3 + if i = 0 then 0 else 1) F,
    bV (5 + if i = 0 then 0 else 1) F, bV (7 + if i = 0 then 0 else 1) F)

/-- Input matrix: coordinates of `ξ` along `u₀` to the chart coordinates of the section along `u₁`
with the same transport to `u`. -/
def MxT (w : ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) × (Fin A.n → ℝ)) :
    (Fin m → ℝ) →L[ℝ] (Fin d → ℝ) :=
  (e : F₁.target.E →L[ℝ] (Fin d → ℝ)).comp
    ((ContinuousLinearMap.inverse (chartTr R a a (ex A a (w.1, w.2.2.1), ex A a (w.1, w.2.2.2)))).comp
      ((chartTr R b a (ex A b (w.1, w.2.1), ex A a (w.1, w.2.2.2))).comp (M0 (w.1, w.2.1))))

def Mx (F : Fin (bDim A.n) → ℝ) : (Fin m → ℝ) →L[ℝ] (Fin d → ℝ) :=
  MxT F₁ R a b e A M0 (pjM F₁ A F)

def dMx (i : Fin 2) (F : Fin (bDim A.n) → ℝ) : (Fin m → ℝ) →L[ℝ] (Fin d → ℝ) :=
  fderiv ℝ (MxT F₁ R a b e A M0) (pjM F₁ A F) (djM F₁ A i F)

/-- The linear map on `(g, ∂₀g, ∂₁g)` giving `(χ, ∂₀χ, ∂₁χ)`. -/
def Gm (F : Fin (bDim A.n) → ℝ) : (Fin (gDim m) → ℝ) →L[ℝ] (Fin (gDim d) → ℝ) :=
  (packGL d).comp (ContinuousLinearMap.pi
    ![(Mx F₁ R a b e A M0 F).comp (gblk 0),
      (dMx F₁ R a b e A M0 0 F).comp (gblk 0) + (Mx F₁ R a b e A M0 F).comp (gblk 1),
      (dMx F₁ R a b e A M0 1 F).comp (gblk 0) + (Mx F₁ R a b e A M0 F).comp (gblk 2)])

/-- The linearized transport from `u₀` to `u` in the charts. -/
def Tc (F : Fin (bDim A.n) → ℝ) (θ : Fin (jetDim F₁) → ℝ) : F₁.target.E →L[ℝ] F₁.target.E :=
  (1 / 2 : ℝ) • (chartTr R b a (cpt0 F₁ b A F, cpt F₁ a A F) -
    (jθ F₁ (parg F₁ a e A F, θ)).comp
      ((chartTr R b a (cpt0 F₁ b A F, cpt F₁ a A F)).comp
        (floerChartJ (P₀.J (bT 1 F)) b (cpt0 F₁ b A F))))

/-- The composite coefficient: coordinates of `ξ` and its derivatives to the tube coordinates of
the pulled-back value. -/
def Phi (v : ℝ × ℝ) (p : (Fin (bDim A.n) → ℝ) × (Fin (jetDim F₁) → ℝ)) :
    (Fin (gDim m) → ℝ) →L[ℝ] (Fin A.n → ℝ) :=
  (Dl A b (bT 0 p.1, cpt0 F₁ b A p.1)).comp
    ((ContinuousLinearMap.inverse (Tc F₁ R P₀ a b e A p.1 p.2)).comp
      ((cPhi F₁ R F₁.path a e (parg F₁ a e A p.1, p.2)).comp
        ((e.symm : (Fin d → ℝ) →L[ℝ] F₁.target.E).comp
          ((Psi F₁ R F₁.path a e v (parg F₁ a e A p.1, p.2)).comp
            (Gm F₁ R a b e A M0 p.1)))))

/-! ### The domain of smoothness -/

variable (ΩM : Set (ℝ × (Fin A.n → ℝ)))

def W0 : Set (Fin (bDim A.n) → ℝ) :=
  {F | pv F₁ A 0 F ∈ eS A b ∧ pv F₁ A 1 F ∈ eS A a ∧ pv F₁ A 2 F ∈ eS A a ∧
    pv F₁ A 0 F ∈ ΩM ∧ (cpt0 F₁ b A F, cpt F₁ a A F) ∈ trDom R b a ∧
    (cpt1 F₁ a A F, cpt F₁ a A F) ∈ trDom R a a ∧
    IsUnit (chartTr R a a (cpt1 F₁ a A F, cpt F₁ a A F))}

def ZPhi : Set ((Fin (bDim A.n) → ℝ) × (Fin (jetDim F₁) → ℝ)) :=
  {p | p.1 ∈ W0 F₁ R a b A ΩM ∧ (parg F₁ a e A p.1, p.2) ∈ domZ F₁ R F₁.path a e ∧
    IsUnit (Tc F₁ R P₀ a b e A p.1 p.2)}

/-! ### Smoothness -/

def OmM : Set (ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) × (Fin A.n → ℝ)) :=
  {w | (w.1, w.2.1) ∈ eS A b ∧ (w.1, w.2.2.1) ∈ eS A a ∧ (w.1, w.2.2.2) ∈ eS A a ∧
    (w.1, w.2.1) ∈ ΩM ∧ (ex A b (w.1, w.2.1), ex A a (w.1, w.2.2.2)) ∈ trDom R b a ∧
    (ex A a (w.1, w.2.2.1), ex A a (w.1, w.2.2.2)) ∈ trDom R a a ∧
    IsUnit (chartTr R a a (ex A a (w.1, w.2.2.1), ex A a (w.1, w.2.2.2)))}

theorem pjM_mem (F : Fin (bDim A.n) → ℝ) (hF : F ∈ W0 F₁ R a b A ΩM) :
    pjM F₁ A F ∈ OmM F₁ R a b A ΩM := hF

theorem isOpen_OmM (hΩ : IsOpen ΩM) : IsOpen (OmM F₁ R a b A ΩM) := by
  have c01 : Continuous fun w : ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) × (Fin A.n → ℝ) =>
      (w.1, w.2.1) := continuous_fst.prod_mk (continuous_fst.comp continuous_snd)
  have c11 : Continuous fun w : ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) × (Fin A.n → ℝ) =>
      (w.1, w.2.2.1) :=
    continuous_fst.prod_mk (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have c21 : Continuous fun w : ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) × (Fin A.n → ℝ) =>
      (w.1, w.2.2.2) :=
    continuous_fst.prod_mk (continuous_snd.comp (continuous_snd.comp continuous_snd))
  set S1 : Set (ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) × (Fin A.n → ℝ)) :=
    (fun w => (w.1, w.2.1)) ⁻¹' eS A b ∩ (fun w => (w.1, w.2.2.1)) ⁻¹' eS A a ∩
      (fun w => (w.1, w.2.2.2)) ⁻¹' eS A a ∩ (fun w => (w.1, w.2.1)) ⁻¹' ΩM with hS1
  have h1 : IsOpen S1 := ((((isOpen_eS A b).preimage c01).inter
    ((isOpen_eS A a).preimage c11)).inter ((isOpen_eS A a).preimage c21)).inter (hΩ.preimage c01)
  have k0 : ContinuousOn (fun w : ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) × (Fin A.n → ℝ) =>
      ex A b (w.1, w.2.1)) S1 :=
    (ex_smooth A b).continuousOn.comp c01.continuousOn fun w hw => hw.1.1.1
  have k1 : ContinuousOn (fun w : ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) × (Fin A.n → ℝ) =>
      ex A a (w.1, w.2.2.1)) S1 :=
    (ex_smooth A a).continuousOn.comp c11.continuousOn fun w hw => hw.1.1.2
  have k2 : ContinuousOn (fun w : ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) × (Fin A.n → ℝ) =>
      ex A a (w.1, w.2.2.2)) S1 :=
    (ex_smooth A a).continuousOn.comp c21.continuousOn fun w hw => hw.1.2
  have h2 := (k0.prod k2).isOpen_inter_preimage h1 (isOpen_trDom R b a)
  have h3 := ((k1.prod k2).mono inter_subset_left).isOpen_inter_preimage h2 (isOpen_trDom R a a)
  have k3 : ContinuousOn (fun w : ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) × (Fin A.n → ℝ) =>
      chartTr R a a (ex A a (w.1, w.2.2.1), ex A a (w.1, w.2.2.2)))
      (S1 ∩ (fun w => (ex A b (w.1, w.2.1), ex A a (w.1, w.2.2.2))) ⁻¹' trDom R b a ∩
        (fun w => (ex A a (w.1, w.2.2.1), ex A a (w.1, w.2.2.2))) ⁻¹' trDom R a a) :=
    (chartTr_smooth R a a).continuousOn.comp
      ((k1.prod k2).mono (inter_subset_left.trans inter_subset_left)) fun w hw => hw.2
  have h4 := k3.isOpen_inter_preimage h3 (Units.isOpen (R := F₁.target.E →L[ℝ] F₁.target.E))
  have e1 : OmM F₁ R a b A ΩM = S1 ∩
      (fun w => (ex A b (w.1, w.2.1), ex A a (w.1, w.2.2.2))) ⁻¹' trDom R b a ∩
      (fun w => (ex A a (w.1, w.2.2.1), ex A a (w.1, w.2.2.2))) ⁻¹' trDom R a a ∩
      (fun w => chartTr R a a (ex A a (w.1, w.2.2.1), ex A a (w.1, w.2.2.2))) ⁻¹'
        {x | IsUnit x} := by
    ext w
    simp only [OmM, hS1, mem_setOf_eq, mem_inter_iff, mem_preimage, and_assoc]
  rw [e1]
  exact h4

theorem isOpen_W0 (hΩ : IsOpen ΩM) : IsOpen (W0 F₁ R a b A ΩM) := by
  have e1 : W0 F₁ R a b A ΩM = (pjM F₁ A) ⁻¹' OmM F₁ R a b A ΩM := rfl
  rw [e1]
  exact (isOpen_OmM F₁ R a b A ΩM hΩ).preimage (pjM F₁ A).continuous

variable {ΩM}

theorem MxT_smooth (hM : ContDiffOn ℝ ∞ M0 ΩM) :
    ContDiffOn ℝ ∞ (MxT F₁ R a b e A M0) (OmM F₁ R a b A ΩM) := by
  have c01 : ContDiff ℝ ∞ fun w : ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) × (Fin A.n → ℝ) =>
      (w.1, w.2.1) := contDiff_fst.prod (contDiff_fst.comp contDiff_snd)
  have c11 : ContDiff ℝ ∞ fun w : ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) × (Fin A.n → ℝ) =>
      (w.1, w.2.2.1) := contDiff_fst.prod (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  have c21 : ContDiff ℝ ∞ fun w : ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) × (Fin A.n → ℝ) =>
      (w.1, w.2.2.2) := contDiff_fst.prod (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have k0 : ContDiffOn ℝ ∞ (fun w : ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) × (Fin A.n → ℝ) =>
      ex A b (w.1, w.2.1)) (OmM F₁ R a b A ΩM) :=
    (ex_smooth A b).comp c01.contDiffOn fun w hw => hw.1
  have k1 : ContDiffOn ℝ ∞ (fun w : ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) × (Fin A.n → ℝ) =>
      ex A a (w.1, w.2.2.1)) (OmM F₁ R a b A ΩM) :=
    (ex_smooth A a).comp c11.contDiffOn fun w hw => hw.2.1
  have k2 : ContDiffOn ℝ ∞ (fun w : ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) × (Fin A.n → ℝ) =>
      ex A a (w.1, w.2.2.2)) (OmM F₁ R a b A ΩM) :=
    (ex_smooth A a).comp c21.contDiffOn fun w hw => hw.2.2.1
  have t1 : ContDiffOn ℝ ∞ (fun w : ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) × (Fin A.n → ℝ) =>
      chartTr R a a (ex A a (w.1, w.2.2.1), ex A a (w.1, w.2.2.2))) (OmM F₁ R a b A ΩM) :=
    (chartTr_smooth R a a).comp (k1.prod k2) fun w hw => hw.2.2.2.2.2.1
  have t2 : ContDiffOn ℝ ∞ (fun w : ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) × (Fin A.n → ℝ) =>
      chartTr R b a (ex A b (w.1, w.2.1), ex A a (w.1, w.2.2.2))) (OmM F₁ R a b A ΩM) :=
    (chartTr_smooth R b a).comp (k0.prod k2) fun w hw => hw.2.2.2.2.1
  have t3 : ContDiffOn ℝ ∞ (fun w : ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) × (Fin A.n → ℝ) =>
      M0 (w.1, w.2.1)) (OmM F₁ R a b A ΩM) :=
    hM.comp c01.contDiffOn fun w hw => hw.2.2.2.1
  have t4 := inverse_smooth t1 fun w hw => ?_
  · exact contDiffOn_const.clm_comp (t4.clm_comp (t2.clm_comp t3))
  · obtain ⟨u, hu⟩ := hw.2.2.2.2.2.2
    exact ⟨ContinuousLinearEquiv.ofUnit u, by rw [← hu]; rfl⟩

theorem djM_smooth (i : Fin 2) : ContDiff ℝ ∞ (djM F₁ A i) :=
  contDiff_const.prod ((bV _).contDiff.prod ((bV _).contDiff.prod (bV _).contDiff))

theorem Mx_smooth (hM : ContDiffOn ℝ ∞ M0 ΩM) :
    ContDiffOn ℝ ∞ (Mx F₁ R a b e A M0) (W0 F₁ R a b A ΩM) :=
  (MxT_smooth F₁ R a b e A M0 hM).comp (pjM F₁ A).contDiff.contDiffOn
    fun F hF => pjM_mem F₁ R a b A ΩM F hF

theorem dMx_smooth (hΩ : IsOpen ΩM) (hM : ContDiffOn ℝ ∞ M0 ΩM) (i : Fin 2) :
    ContDiffOn ℝ ∞ (dMx F₁ R a b e A M0 i) (W0 F₁ R a b A ΩM) := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ (MxT F₁ R a b e A M0)) (OmM F₁ R a b A ΩM) :=
    (MxT_smooth F₁ R a b e A M0 hM).fderiv_of_isOpen (isOpen_OmM F₁ R a b A ΩM hΩ)
      (by exact_mod_cast le_top)
  exact (h1.comp (pjM F₁ A).contDiff.contDiffOn
    fun F hF => pjM_mem F₁ R a b A ΩM F hF).clm_apply (djM_smooth F₁ A i).contDiffOn

theorem Gm_smooth (hΩ : IsOpen ΩM) (hM : ContDiffOn ℝ ∞ M0 ΩM) :
    ContDiffOn ℝ ∞ (Gm F₁ R a b e A M0) (W0 F₁ R a b A ΩM) := by
  have h0 := Mx_smooth F₁ R a b e A M0 hM
  have h1 := fun i => dMx_smooth F₁ R a b e A M0 hΩ hM i
  have hpi : ContDiffOn ℝ ∞ (fun F => ContinuousLinearMap.pi
      ![(Mx F₁ R a b e A M0 F).comp (gblk 0),
        (dMx F₁ R a b e A M0 0 F).comp (gblk 0) + (Mx F₁ R a b e A M0 F).comp (gblk 1),
        (dMx F₁ R a b e A M0 1 F).comp (gblk 0) + (Mx F₁ R a b e A M0 F).comp (gblk 2)])
      (W0 F₁ R a b A ΩM) := by
    refine contDiffOn_clm_apply.2 fun x => contDiffOn_pi.2 fun j => ?_
    fin_cases j
    · exact (h0.clm_comp contDiffOn_const).clm_apply contDiffOn_const
    · exact (((h1 0).clm_comp contDiffOn_const).add (h0.clm_comp contDiffOn_const)).clm_apply
        contDiffOn_const
    · exact (((h1 1).clm_comp contDiffOn_const).add (h0.clm_comp contDiffOn_const)).clm_apply
        contDiffOn_const
  exact contDiffOn_const.clm_comp hpi

theorem cpt0_smooth : ContDiffOn ℝ ∞ (cpt0 F₁ b A) (W0 F₁ R a b A ΩM) :=
  (ex_smooth A b).comp (pv F₁ A 0).contDiff.contDiffOn fun F hF => hF.1

theorem cpt1_smooth : ContDiffOn ℝ ∞ (cpt1 F₁ a A) (W0 F₁ R a b A ΩM) :=
  (ex_smooth A a).comp (pv F₁ A 1).contDiff.contDiffOn fun F hF => hF.2.1

theorem cpt_smooth : ContDiffOn ℝ ∞ (cpt F₁ a A) (W0 F₁ R a b A ΩM) :=
  (ex_smooth A a).comp (pv F₁ A 2).contDiff.contDiffOn fun F hF => hF.2.2.1

theorem dex_smooth (j : Fin 9) (l : Fin 9) (i : Fin 2)
    (h : ∀ F ∈ W0 F₁ R a b A ΩM, pv F₁ A j F ∈ eS A a) :
    ContDiffOn ℝ ∞ (fun F => fderiv ℝ (ex A a) (pv F₁ A j F) (dv F₁ A i l F))
      (W0 F₁ R a b A ΩM) := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ (ex A a)) (eS A a) :=
    (ex_smooth A a).fderiv_of_isOpen (isOpen_eS A a) (by exact_mod_cast le_top)
  exact (h1.comp (pv F₁ A j).contDiff.contDiffOn h).clm_apply (dv_smooth F₁ A i l).contDiffOn

theorem parg_smooth : ContDiffOn ℝ ∞ (parg F₁ a e A) (W0 F₁ R a b A ΩM) := by
  have h1 := cpt1_smooth F₁ R a b A (ΩM := ΩM)
  have h2 := cpt_smooth F₁ R a b A (ΩM := ΩM)
  have d1 : ∀ i, ContDiffOn ℝ ∞ (dcpt1 F₁ a A i) (W0 F₁ R a b A ΩM) := fun i =>
    dex_smooth F₁ R a b A 1 _ i fun F hF => hF.2.1
  have d2 : ∀ i, ContDiffOn ℝ ∞ (dcpt F₁ a A i) (W0 F₁ R a b A ΩM) := fun i =>
    dex_smooth F₁ R a b A 2 _ i fun F hF => hF.2.2.1
  have he : ∀ {f : (Fin (bDim A.n) → ℝ) → F₁.target.E}, ContDiffOn ℝ ∞ f (W0 F₁ R a b A ΩM) →
      ContDiffOn ℝ ∞ (fun F => e (f F)) (W0 F₁ R a b A ΩM) := fun h =>
    (e : F₁.target.E →L[ℝ] (Fin d → ℝ)).contDiff.comp_contDiffOn h
  refine contDiffOn_pi.2 fun i => ?_
  obtain ⟨s, rfl⟩ := (CoreEst.fIx d).surjective i
  rcases s with j | ⟨c, q⟩
  · have e1 : (fun F => parg F₁ a e A F (CoreEst.fIx d (Sum.inl j))) = fun F => bT j F := by
      funext F
      refine (CoreEst.packF_ts _ _ j).trans ?_
      fin_cases j <;> rfl
    rw [e1]
    exact (bT j).contDiff.contDiffOn
  · have e1 : (fun F => parg F₁ a e A F (CoreEst.fIx d (Sum.inr (c, q)))) = fun F =>
        ![e (cpt1 F₁ a A F), e (cpt F₁ a A F), e (dcpt1 F₁ a A 0 F), e (dcpt1 F₁ a A 1 F),
          e (dcpt F₁ a A 0 F), e (dcpt F₁ a A 1 F)] c q :=
      funext fun F => CoreEst.packF_blk _ _ c q
    rw [e1]
    fin_cases c
    · exact contDiffOn_pi.1 (he h1) q
    · exact contDiffOn_pi.1 (he h2) q
    · exact contDiffOn_pi.1 (he (d1 0)) q
    · exact contDiffOn_pi.1 (he (d1 1)) q
    · exact contDiffOn_pi.1 (he (d2 0)) q
    · exact contDiffOn_pi.1 (he (d2 1)) q

theorem arg_smooth : ContDiffOn ℝ ∞
    (fun p : (Fin (bDim A.n) → ℝ) × (Fin (jetDim F₁) → ℝ) => (parg F₁ a e A p.1, p.2))
    (W0 F₁ R a b A ΩM ×ˢ univ) :=
  ((parg_smooth F₁ R a b e A).comp contDiff_fst.contDiffOn fun p hp => hp.1).prod
    contDiff_snd.contDiffOn

theorem cpt0_mem (F : Fin (bDim A.n) → ℝ) (hF : F ∈ W0 F₁ R a b A ΩM) :
    cpt0 F₁ b A F ∈ (extChartAt F₁.target.I b).target :=
  (extChartAt F₁.target.I b).map_source hF.1.2

theorem cpt0_lS (F : Fin (bDim A.n) → ℝ) (hF : F ∈ W0 F₁ R a b A ΩM) :
    (bT 0 F, cpt0 F₁ b A F) ∈ lS A b := by
  refine ⟨cpt0_mem F₁ R a b A F hF, ?_⟩
  have h1 : (extChartAt F₁.target.I b).symm (cpt0 F₁ b A F) = Ex A (bT 0 F) (bV 0 F) :=
    (extChartAt F₁.target.I b).left_inv hF.1.2
  rw [h1]
  exact ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail.Ex_mem
    A _ hF.1.1

theorem Tc_smooth : ContDiffOn ℝ ∞
    (fun p : (Fin (bDim A.n) → ℝ) × (Fin (jetDim F₁) → ℝ) => Tc F₁ R P₀ a b e A p.1 p.2)
    (W0 F₁ R a b A ΩM ×ˢ univ) := by
  have hfst : ∀ {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
      {f : (Fin (bDim A.n) → ℝ) → E'}, ContDiffOn ℝ ∞ f (W0 F₁ R a b A ΩM) →
      ContDiffOn ℝ ∞ (fun p : (Fin (bDim A.n) → ℝ) × (Fin (jetDim F₁) → ℝ) => f p.1)
        (W0 F₁ R a b A ΩM ×ˢ univ) := fun h => h.comp contDiff_fst.contDiffOn fun p hp => hp.1
  have h0 := cpt0_smooth F₁ R a b A (ΩM := ΩM)
  have htr : ContDiffOn ℝ ∞ (fun F => chartTr R b a (cpt0 F₁ b A F, cpt F₁ a A F))
      (W0 F₁ R a b A ΩM) :=
    (chartTr_smooth R b a).comp (h0.prod (cpt_smooth F₁ R a b A)) fun F hF => hF.2.2.2.2.1
  have hJ0 : ContDiffOn ℝ ∞ (fun F => floerChartJ (P₀.J (bT 1 F)) b (cpt0 F₁ b A F))
      (W0 F₁ R a b A ΩM) :=
    (CoreEst.chartJ_smooth P₀ b).comp ((bT 1).contDiff.contDiffOn.prod h0)
      fun F hF => ⟨mem_univ _, cpt0_mem F₁ R a b A F hF⟩
  have hj : ContDiffOn ℝ ∞ (fun p : (Fin (bDim A.n) → ℝ) × (Fin (jetDim F₁) → ℝ) =>
      jθ F₁ (parg F₁ a e A p.1, p.2)) (W0 F₁ R a b A ΩM ×ˢ univ) :=
    (jθ_smooth F₁ (n := d)).comp_contDiffOn (arg_smooth F₁ R a b e A)
  exact ((hfst htr).sub (hj.clm_comp ((hfst htr).clm_comp (hfst hJ0)))).const_smul _

theorem isOpen_ZPhi (hΩ : IsOpen ΩM) : IsOpen (ZPhi F₁ R P₀ a b e A ΩM) := by
  have h1 : IsOpen (W0 F₁ R a b A ΩM ×ˢ (univ : Set (Fin (jetDim F₁) → ℝ))) :=
    (isOpen_W0 F₁ R a b A ΩM hΩ).prod isOpen_univ
  have h2 := (arg_smooth F₁ R a b e A (ΩM := ΩM)).continuousOn.isOpen_inter_preimage h1
    (isOpen_domZ F₁ R F₁.path a e)
  have h3 := ((Tc_smooth F₁ R P₀ a b e A (ΩM := ΩM)).continuousOn.mono
    inter_subset_left).isOpen_inter_preimage h2
    (Units.isOpen (R := F₁.target.E →L[ℝ] F₁.target.E))
  have e1 : ZPhi F₁ R P₀ a b e A ΩM = W0 F₁ R a b A ΩM ×ˢ univ ∩
      (fun p : (Fin (bDim A.n) → ℝ) × (Fin (jetDim F₁) → ℝ) => (parg F₁ a e A p.1, p.2)) ⁻¹'
        domZ F₁ R F₁.path a e ∩
      (fun p => Tc F₁ R P₀ a b e A p.1 p.2) ⁻¹' {x | IsUnit x} := by
    ext p
    simp only [ZPhi, mem_setOf_eq, mem_inter_iff, mem_prod, mem_univ, and_true, mem_preimage,
      and_assoc]
  rw [e1]
  exact h3

theorem Phi_smooth (hΩ : IsOpen ΩM) (hM : ContDiffOn ℝ ∞ M0 ΩM) (v : ℝ × ℝ) :
    ContDiffOn ℝ ∞ (Phi F₁ R P₀ a b e A M0 v) (ZPhi F₁ R P₀ a b e A ΩM) := by
  have hsub : ZPhi F₁ R P₀ a b e A ΩM ⊆ W0 F₁ R a b A ΩM ×ˢ univ := fun p hp =>
    ⟨hp.1, mem_univ _⟩
  have hfst : ∀ {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
      {f : (Fin (bDim A.n) → ℝ) → E'}, ContDiffOn ℝ ∞ f (W0 F₁ R a b A ΩM) →
      ContDiffOn ℝ ∞ (fun p : (Fin (bDim A.n) → ℝ) × (Fin (jetDim F₁) → ℝ) => f p.1)
        (ZPhi F₁ R P₀ a b e A ΩM) := fun h =>
    h.comp contDiff_fst.contDiffOn fun p hp => hp.1
  have harg := (arg_smooth F₁ R a b e A (ΩM := ΩM)).mono hsub
  have hmaps : MapsTo (fun p : (Fin (bDim A.n) → ℝ) × (Fin (jetDim F₁) → ℝ) =>
      (parg F₁ a e A p.1, p.2)) (ZPhi F₁ R P₀ a b e A ΩM) (domZ F₁ R F₁.path a e) :=
    fun p hp => hp.2.1
  have hPsi := (Psi_smooth F₁ R F₁.path a e v).comp harg hmaps
  have hPhi := (cPhi_smooth F₁ R F₁.path a e (n := d)).comp harg
    (fun p hp => domZ_sub F₁ R F₁.path a e (hmaps hp))
  have hT := (Tc_smooth F₁ R P₀ a b e A (ΩM := ΩM)).mono hsub
  have hTi := inverse_smooth hT fun p hp => by
    obtain ⟨u, hu⟩ := hp.2.2
    exact ⟨ContinuousLinearEquiv.ofUnit u, by rw [← hu]; rfl⟩
  have hN : ContDiffOn ℝ ∞ (fun F => Dl A b (bT 0 F, cpt0 F₁ b A F)) (W0 F₁ R a b A ΩM) :=
    (Dl_smooth A b).comp ((bT 0).contDiff.contDiffOn.prod (cpt0_smooth F₁ R a b A))
      fun F hF => cpt0_lS F₁ R a b A F hF
  have hG := hfst (Gm_smooth F₁ R a b e A M0 hΩ hM)
  exact (hfst hN).clm_comp (hTi.clm_comp (hPhi.clm_comp (contDiffOn_const.clm_comp
    (hPsi.clm_comp hG))))

end Coef

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail
end
