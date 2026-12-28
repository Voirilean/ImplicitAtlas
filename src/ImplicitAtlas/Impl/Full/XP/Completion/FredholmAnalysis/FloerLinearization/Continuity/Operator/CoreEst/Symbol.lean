import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst.Jets
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch.Ball

/-! The pulled-back value of C.13.2 as a fixed smooth coefficient `Ψ (f, θ)` applied to the
coordinates of the reference section and of its derivatives. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch
  (phat domD domD_open phat_smooth)
open scoped Manifold ContDiff Topology

/-! ### Packing coordinates -/

section Pack

variable (n : ℕ)

abbrev FIdx : Type := Fin 2 ⊕ (Fin 6 × Fin n)

abbrev GIdx : Type := Fin 3 × Fin n

abbrev fDim : ℕ := Fintype.card (FIdx n)

abbrev gDim : ℕ := Fintype.card (GIdx n)

def fIx : FIdx n ≃ Fin (fDim n) := Fintype.equivFin _

def gIx : GIdx n ≃ Fin (gDim n) := Fintype.equivFin _

variable {n}

def packF (ts : Fin 2 → ℝ) (blk : Fin 6 → Fin n → ℝ) : Fin (fDim n) → ℝ :=
  fun i => Sum.elim ts (fun x => blk x.1 x.2) ((fIx n).symm i)

def packG (blk : Fin 3 → Fin n → ℝ) : Fin (gDim n) → ℝ :=
  fun i => blk ((gIx n).symm i).1 ((gIx n).symm i).2

theorem packF_ts (ts : Fin 2 → ℝ) (blk : Fin 6 → Fin n → ℝ) (j : Fin 2) :
    packF ts blk (fIx n (Sum.inl j)) = ts j := by
  unfold packF
  rw [Equiv.symm_apply_apply]
  rfl

theorem packF_blk (ts : Fin 2 → ℝ) (blk : Fin 6 → Fin n → ℝ) (j : Fin 6) (q : Fin n) :
    packF ts blk (fIx n (Sum.inr (j, q))) = blk j q := by
  unfold packF
  rw [Equiv.symm_apply_apply]
  rfl

theorem packG_blk (blk : Fin 3 → Fin n → ℝ) (j : Fin 3) (q : Fin n) :
    packG blk (gIx n (j, q)) = blk j q := by
  unfold packG
  rw [Equiv.symm_apply_apply]

/-- Time or axial coordinate. -/
def tsC (j : Fin 2) : (Fin (fDim n) → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (fDim n) => ℝ) (fIx n (Sum.inl j))

def fblk (j : Fin 6) : (Fin (fDim n) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun q =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (fDim n) => ℝ) (fIx n (Sum.inr (j, q)))

def gblk (j : Fin 3) : (Fin (gDim n) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun q =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (gDim n) => ℝ) (gIx n (j, q))

theorem tsC_packF (ts : Fin 2 → ℝ) (blk : Fin 6 → Fin n → ℝ) (j : Fin 2) :
    tsC j (packF ts blk) = ts j := packF_ts ts blk j

theorem fblk_packF (ts : Fin 2 → ℝ) (blk : Fin 6 → Fin n → ℝ) (j : Fin 6) :
    fblk j (packF ts blk) = blk j := funext fun q => packF_blk ts blk j q

theorem gblk_packG (blk : Fin 3 → Fin n → ℝ) (j : Fin 3) :
    gblk j (packG blk) = blk j := funext fun q => packG_blk blk j q

end Pack

/-! ### The coefficient -/

section Coef

variable (F₁ : FloerCylinderInput) (R : FloerRealTransport F₁.target)
  (P₀ : FloerCylinderPath F₁.target F₁.p F₁.q) (a : F₁.target.M) {n : ℕ}
  (e : F₁.target.E ≃L[ℝ] (Fin n → ℝ))

local instance : FiniteDimensional ℝ F₁.target.E := F₁.target.σ.finite

/-- The jets of the path at a point: `J`, `∂J`, `∂H` and `∂²H`. -/
abbrev JetSpace (F : FloerCylinderInput) : Type :=
  (F.target.E →L[ℝ] F.target.E) × (F.target.E →L[ℝ] F.target.E →L[ℝ] F.target.E) ×
    (F.target.E →L[ℝ] ℝ) × (F.target.E →L[ℝ] F.target.E →L[ℝ] ℝ)

def jetDim : ℕ := Module.finrank ℝ (JetSpace F₁)

def jetIx : JetSpace F₁ ≃L[ℝ] (Fin (jetDim F₁) → ℝ) :=
  ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_fin_fun]; rfl)

/-- The coefficient arguments. -/
abbrev Arg : Type := (Fin (fDim n) → ℝ) × (Fin (jetDim F₁) → ℝ)

def jθ (p : Arg F₁ (n := n)) : F₁.target.E →L[ℝ] F₁.target.E := ((jetIx F₁).symm p.2).1

def djθ (p : Arg F₁ (n := n)) : F₁.target.E →L[ℝ] F₁.target.E →L[ℝ] F₁.target.E :=
  ((jetIx F₁).symm p.2).2.1

def dhθ (p : Arg F₁ (n := n)) : F₁.target.E →L[ℝ] ℝ := ((jetIx F₁).symm p.2).2.2.1

def d2hθ (p : Arg F₁ (n := n)) : F₁.target.E →L[ℝ] F₁.target.E →L[ℝ] ℝ :=
  ((jetIx F₁).symm p.2).2.2.2

/-- A point of the model space read from a block of the data. -/
def ptC (j : Fin 6) : (Fin (fDim n) → ℝ) →L[ℝ] F₁.target.E :=
  (e.symm : (Fin n → ℝ) →L[ℝ] F₁.target.E).comp (fblk j)

def colF (j k : Fin 6) (w : ℝ × ℝ) : (Fin (fDim n) → ℝ) →L[ℝ] F₁.target.E :=
  w.1 • ptC F₁ e j + w.2 • ptC F₁ e k

def chiC : (Fin (gDim n) → ℝ) →L[ℝ] F₁.target.E :=
  (e.symm : (Fin n → ℝ) →L[ℝ] F₁.target.E).comp (gblk 0)

def dchiC (w : ℝ × ℝ) : (Fin (gDim n) → ℝ) →L[ℝ] F₁.target.E :=
  w.1 • (e.symm : (Fin n → ℝ) →L[ℝ] F₁.target.E).comp (gblk 1) +
    w.2 • (e.symm : (Fin n → ℝ) →L[ℝ] F₁.target.E).comp (gblk 2)

/-- The two chart points. -/
def pts (p : Arg F₁ (n := n)) : F₁.target.E × F₁.target.E :=
  (ptC F₁ e 0 p.1, ptC F₁ e 1 p.1)

def cA (p : Arg F₁ (n := n)) : F₁.target.E →L[ℝ] F₁.target.E := phat R a (pts F₁ e p)

def cDA (p : Arg F₁ (n := n)) :
    F₁.target.E × F₁.target.E →L[ℝ] F₁.target.E →L[ℝ] F₁.target.E :=
  fderiv ℝ (phat R a) (pts F₁ e p)

def cJ0 (p : Arg F₁ (n := n)) : F₁.target.E →L[ℝ] F₁.target.E :=
  floerChartJ (P₀.J (tsC 1 p.1)) a (pts F₁ e p).1

def cPhi (p : Arg F₁ (n := n)) : F₁.target.E →L[ℝ] F₁.target.E :=
  (1 / 2 : ℝ) • (cA F₁ R a e p - (jθ F₁ p).comp ((cA F₁ R a e p).comp (cJ0 F₁ P₀ a e p)))

def cCorr (p : Arg F₁ (n := n)) :
    F₁.target.E →L[ℝ] F₁.target.E →L[ℝ] F₁.target.E :=
  corrJet F₁ a (pts F₁ e p).2 (jθ F₁ p) (djθ F₁ p)

def cX (p : Arg F₁ (n := n)) : F₁.target.E := fieldJet F₁ a (pts F₁ e p).2 (dhθ F₁ p)

def cDX (p : Arg F₁ (n := n)) : F₁.target.E →L[ℝ] F₁.target.E :=
  dfieldJet F₁ a (pts F₁ e p).2 (dhθ F₁ p) (d2hθ F₁ p)

/-- The unprojected tensor on the direction `w`, linear in the section. -/
def cT (w : ℝ × ℝ) (p : Arg F₁ (n := n)) : (Fin (gDim n) → ℝ) →L[ℝ] F₁.target.E :=
  (cA F₁ R a e p).comp (dchiC F₁ e w) +
    (cDA F₁ R a e p (colF F₁ e 2 3 w p.1, colF F₁ e 4 5 w p.1)).comp (chiC F₁ e) -
    w.1 • ((cDX F₁ a e p).comp ((cA F₁ R a e p).comp (chiC F₁ e))) +
    ((cCorr F₁ a e p).flip (colF F₁ e 4 5 w p.1 - w.1 • cX F₁ a e p)).comp
      ((cA F₁ R a e p).comp (chiC F₁ e))

/-- The coefficient of the pulled-back value on the direction `v`. -/
def Psi (v : ℝ × ℝ) (p : Arg F₁ (n := n)) : (Fin (gDim n) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  (e : F₁.target.E →L[ℝ] (Fin n → ℝ)).comp
    ((ContinuousLinearMap.inverse (cPhi F₁ R P₀ a e p)).comp
      ((1 / 2 : ℝ) • (cT F₁ R a e v p +
        (jθ F₁ p).comp (cT F₁ R a e (cylinderRotation v) p))))

/-! ### The open set of smoothness -/

def dom0 : Set (Arg F₁ (n := n)) := {p | pts F₁ e p ∈ domD R a}

def domZ : Set (Arg F₁ (n := n)) :=
  {p | pts F₁ e p ∈ domD R a ∧
    (∃ g : F₁.target.E ≃L[ℝ] (F₁.target.E →L[ℝ] ℝ),
      (g : F₁.target.E →L[ℝ] F₁.target.E →L[ℝ] ℝ) = gForm F₁ a (pts F₁ e p).2 (jθ F₁ p)) ∧
    (∃ g : F₁.target.E ≃L[ℝ] F₁.target.E,
      (g : F₁.target.E →L[ℝ] F₁.target.E) = cPhi F₁ R P₀ a e p)}

theorem pts_smooth : ContDiff ℝ ∞ (pts F₁ e) :=
  ((ptC F₁ e 0).contDiff.comp contDiff_fst).prod ((ptC F₁ e 1).contDiff.comp contDiff_fst)

theorem isOpen_dom0 : IsOpen (dom0 F₁ R a e) :=
  (domD_open R a).preimage (pts_smooth F₁ e).continuous

theorem mem_target0 {p : Arg F₁ (n := n)} (hp : p ∈ dom0 F₁ R a e) :
    (pts F₁ e p).1 ∈ (F₁.localChart a).target ∧ (pts F₁ e p).2 ∈ (F₁.localChart a).target :=
  ⟨hp.1, hp.2.1⟩

theorem jθ_smooth : ContDiff ℝ ∞ (jθ F₁ (n := n)) :=
  ((ContinuousLinearMap.fst ℝ _ _).comp
    ((jetIx F₁).symm : (Fin (jetDim F₁) → ℝ) →L[ℝ] JetSpace F₁)).contDiff.comp contDiff_snd

theorem djθ_smooth : ContDiff ℝ ∞ (djθ F₁ (n := n)) :=
  ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
    ((jetIx F₁).symm : (Fin (jetDim F₁) → ℝ) →L[ℝ] JetSpace F₁))).contDiff.comp contDiff_snd

theorem dhθ_smooth : ContDiff ℝ ∞ (dhθ F₁ (n := n)) :=
  ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp
      ((jetIx F₁).symm : (Fin (jetDim F₁) → ℝ) →L[ℝ] JetSpace F₁)))).contDiff.comp
        contDiff_snd

theorem d2hθ_smooth : ContDiff ℝ ∞ (d2hθ F₁ (n := n)) :=
  ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp
      ((jetIx F₁).symm : (Fin (jetDim F₁) → ℝ) →L[ℝ] JetSpace F₁)))).contDiff.comp
        contDiff_snd

theorem inverse_smooth {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : X → E →L[ℝ] F} {s : Set X} (hg : ContDiffOn ℝ ∞ g s)
    (h : ∀ x ∈ s, ∃ e : E ≃L[ℝ] F, (e : E →L[ℝ] F) = g x) :
    ContDiffOn ℝ ∞ (fun x => ContinuousLinearMap.inverse (g x)) s := by
  intro x hx
  obtain ⟨e, he⟩ := h x hx
  have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (g x) := by
    rw [← he]
    exact contDiffAt_map_inverse e
  exact h1.comp_contDiffWithinAt x (hg x hx)

theorem cA_smooth : ContDiffOn ℝ ∞ (cA F₁ R a e (n := n)) (dom0 F₁ R a e) :=
  (phat_smooth R a).comp (pts_smooth F₁ e).contDiffOn fun _ hp => hp

theorem cDA_smooth : ContDiffOn ℝ ∞ (cDA F₁ R a e (n := n)) (dom0 F₁ R a e) :=
  ((phat_smooth R a).fderiv_of_isOpen (domD_open R a) (by exact_mod_cast le_top)).comp
    (pts_smooth F₁ e).contDiffOn fun _ hp => hp

theorem cJ0_smooth : ContDiffOn ℝ ∞ (cJ0 F₁ P₀ a e (n := n)) (dom0 F₁ R a e) := by
  have h := chartJ_smooth P₀ a
  have hmap : ContDiff ℝ ∞ (fun p : Arg F₁ (n := n) => (tsC 1 p.1, (pts F₁ e p).1)) :=
    ((tsC 1).contDiff.comp contDiff_fst).prod (contDiff_fst.comp (pts_smooth F₁ e))
  exact h.comp hmap.contDiffOn fun p hp => ⟨mem_univ _, (mem_target0 F₁ R a e hp).1⟩

theorem cPhi_smooth : ContDiffOn ℝ ∞ (cPhi F₁ R P₀ a e (n := n)) (dom0 F₁ R a e) := by
  have hA := cA_smooth F₁ R a e (n := n)
  have hJ := (jθ_smooth F₁ (n := n)).contDiffOn (s := dom0 F₁ R a e)
  exact (hA.sub (hJ.clm_comp (hA.clm_comp (cJ0_smooth F₁ R P₀ a e)))).const_smul _

theorem chartForm_smooth2 : ContDiffOn ℝ ∞
    (fun p : Arg F₁ (n := n) => Connection.chartForm F₁ a (pts F₁ e p).2) (dom0 F₁ R a e) :=
  (Connection.contDiffOn_chartForm F₁ a).comp
    (contDiff_snd.comp (pts_smooth F₁ e)).contDiffOn
    fun _ hp => (mem_target0 F₁ R a e hp).2

theorem dchartForm_smooth : ContDiffOn ℝ ∞
    (fun p : Arg F₁ (n := n) => fderiv ℝ (Connection.chartForm F₁ a) (pts F₁ e p).2)
    (dom0 F₁ R a e) :=
  ((Connection.contDiffOn_chartForm F₁ a).fderiv_of_isOpen (m := ∞) (isOpen_target F₁ a)
    (by exact_mod_cast le_top)).comp (contDiff_snd.comp (pts_smooth F₁ e)).contDiffOn
    fun _ hp => (mem_target0 F₁ R a e hp).2

theorem gForm_smooth : ContDiffOn ℝ ∞
    (fun p : Arg F₁ (n := n) => gForm F₁ a (pts F₁ e p).2 (jθ F₁ p)) (dom0 F₁ R a e) := by
  have h1 : ContDiffOn ℝ ∞ (fun p : Arg F₁ (n := n) =>
      (ContinuousLinearMap.compL ℝ F₁.target.E F₁.target.E ℝ).flip (jθ F₁ p))
      (dom0 F₁ R a e) :=
    ((ContinuousLinearMap.compL ℝ F₁.target.E F₁.target.E ℝ).flip.contDiff.comp
      (jθ_smooth F₁)).contDiffOn
  exact h1.clm_comp (chartForm_smooth2 F₁ R a e)

theorem isOpen_domZ : IsOpen (domZ F₁ R P₀ a e) := by
  have h1 : IsOpen (dom0 F₁ R a e ∩
      (fun p : Arg F₁ (n := n) => gForm F₁ a (pts F₁ e p).2 (jθ F₁ p)) ⁻¹'
        range ((↑) : (F₁.target.E ≃L[ℝ] (F₁.target.E →L[ℝ] ℝ)) →
          F₁.target.E →L[ℝ] F₁.target.E →L[ℝ] ℝ)) :=
    (gForm_smooth F₁ R a e).continuousOn.isOpen_inter_preimage (isOpen_dom0 F₁ R a e)
      ContinuousLinearEquiv.isOpen
  have h2 : IsOpen (dom0 F₁ R a e ∩ (cPhi F₁ R P₀ a e (n := n)) ⁻¹'
      range ((↑) : (F₁.target.E ≃L[ℝ] F₁.target.E) → F₁.target.E →L[ℝ] F₁.target.E)) :=
    (cPhi_smooth F₁ R P₀ a e).continuousOn.isOpen_inter_preimage (isOpen_dom0 F₁ R a e)
      ContinuousLinearEquiv.isOpen
  have h3 := h1.inter h2
  have e1 : domZ F₁ R P₀ a e = (dom0 F₁ R a e ∩
      (fun p : Arg F₁ (n := n) => gForm F₁ a (pts F₁ e p).2 (jθ F₁ p)) ⁻¹'
        range ((↑) : (F₁.target.E ≃L[ℝ] (F₁.target.E →L[ℝ] ℝ)) →
          F₁.target.E →L[ℝ] F₁.target.E →L[ℝ] ℝ)) ∩
      (dom0 F₁ R a e ∩ (cPhi F₁ R P₀ a e (n := n)) ⁻¹'
        range ((↑) : (F₁.target.E ≃L[ℝ] F₁.target.E) → F₁.target.E →L[ℝ] F₁.target.E)) := by
    ext p
    simp only [domZ, dom0, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_range]
    tauto
  rw [e1]
  exact h3

theorem domZ_sub : domZ F₁ R P₀ a e ⊆ dom0 F₁ R a e (n := n) := fun _ hp => hp.1

theorem Psi_smooth (v : ℝ × ℝ) :
    ContDiffOn ℝ ∞ (Psi F₁ R P₀ a e (n := n) v) (domZ F₁ R P₀ a e) := by
  have hsub := domZ_sub F₁ R P₀ a e (n := n)
  have hA := (cA_smooth F₁ R a e (n := n)).mono hsub
  have hDA := (cDA_smooth F₁ R a e (n := n)).mono hsub
  have hJ := (jθ_smooth F₁ (n := n)).contDiffOn (s := domZ F₁ R P₀ a e)
  have hPhi := (cPhi_smooth F₁ R P₀ a e (n := n)).mono hsub
  have hcf := (chartForm_smooth2 F₁ R a e (n := n)).mono hsub
  have hdcf := (dchartForm_smooth F₁ R a e (n := n)).mono hsub
  have hg := (gForm_smooth F₁ R a e (n := n)).mono hsub
  have hcfinv : ContDiffOn ℝ ∞ (fun p : Arg F₁ (n := n) =>
      ContinuousLinearMap.inverse (Connection.chartForm F₁ a (pts F₁ e p).2))
      (domZ F₁ R P₀ a e) :=
    inverse_smooth hcf fun p hp =>
      chartForm_equiv F₁ a (mem_target0 F₁ R a e (hsub hp)).2
  have hginv : ContDiffOn ℝ ∞ (fun p : Arg F₁ (n := n) =>
      ContinuousLinearMap.inverse (gForm F₁ a (pts F₁ e p).2 (jθ F₁ p)))
      (domZ F₁ R P₀ a e) := inverse_smooth hg fun p hp => hp.2.1
  have hPhiinv : ContDiffOn ℝ ∞ (fun p : Arg F₁ (n := n) =>
      ContinuousLinearMap.inverse (cPhi F₁ R P₀ a e p)) (domZ F₁ R P₀ a e) :=
    inverse_smooth hPhi fun p hp => hp.2.2
  have hdj := (djθ_smooth F₁ (n := n)).contDiffOn (s := domZ F₁ R P₀ a e)
  have hdh := (dhθ_smooth F₁ (n := n)).contDiffOn (s := domZ F₁ R P₀ a e)
  have hd2h := (d2hθ_smooth F₁ (n := n)).contDiffOn (s := domZ F₁ R P₀ a e)
  have hgder : ContDiffOn ℝ ∞ (fun p : Arg F₁ (n := n) =>
      gDer F₁ a (pts F₁ e p).2 (jθ F₁ p) (djθ F₁ p)) (domZ F₁ R P₀ a e) := by
    have h1 : ContDiffOn ℝ ∞ (fun p : Arg F₁ (n := n) =>
        (ContinuousLinearMap.compL ℝ F₁.target.E F₁.target.E ℝ).flip (jθ F₁ p))
        (domZ F₁ R P₀ a e) :=
      ((ContinuousLinearMap.compL ℝ F₁.target.E F₁.target.E ℝ).flip.contDiff.comp
        (jθ_smooth F₁)).contDiffOn
    have h2 : ContDiffOn ℝ ∞ (fun p : Arg F₁ (n := n) =>
        (ContinuousLinearMap.compL ℝ F₁.target.E (F₁.target.E →L[ℝ] ℝ) (F₁.target.E →L[ℝ] ℝ))
          ((ContinuousLinearMap.compL ℝ F₁.target.E F₁.target.E ℝ).flip (jθ F₁ p)))
        (domZ F₁ R P₀ a e) :=
      (ContinuousLinearMap.compL ℝ F₁.target.E (F₁.target.E →L[ℝ] ℝ)
        (F₁.target.E →L[ℝ] ℝ)).contDiff.comp_contDiffOn h1
    have h3 : ContDiffOn ℝ ∞ (fun p : Arg F₁ (n := n) =>
        (ContinuousLinearMap.compL ℝ F₁.target.E (F₁.target.E →L[ℝ] ℝ)
          (F₁.target.E →L[ℝ] ℝ)).flip (Connection.chartForm F₁ a (pts F₁ e p).2))
        (domZ F₁ R P₀ a e) :=
      (ContinuousLinearMap.compL ℝ F₁.target.E (F₁.target.E →L[ℝ] ℝ)
        (F₁.target.E →L[ℝ] ℝ)).flip.contDiff.comp_contDiffOn hcf
    exact (h2.clm_comp hdcf).add
      ((h3.clm_comp contDiffOn_const).clm_comp hdj)
  have hlc : ContDiffOn ℝ ∞ (fun p : Arg F₁ (n := n) =>
      lcJet F₁ a (pts F₁ e p).2 (jθ F₁ p) (djθ F₁ p)) (domZ F₁ R P₀ a e) := by
    have h1 := (ContinuousLinearMap.compL ℝ F₁.target.E (F₁.target.E →L[ℝ] ℝ)
      F₁.target.E).contDiff.comp_contDiffOn hginv
    exact h1.clm_comp ((koszulL F₁).contDiff.comp_contDiffOn hgder)
  have hcorr : ContDiffOn ℝ ∞ (cCorr F₁ a e (n := n)) (domZ F₁ R P₀ a e) := by
    have h1 := (ContinuousLinearMap.compL ℝ F₁.target.E F₁.target.E
      F₁.target.E).contDiff.comp_contDiffOn hJ
    have h2 := (ContinuousLinearMap.compL ℝ F₁.target.E F₁.target.E
      F₁.target.E).flip.contDiff.comp_contDiffOn hJ
    exact (hlc.sub (h1.clm_comp (hdj.add (h2.clm_comp hlc)))).const_smul _
  have hX : ContDiffOn ℝ ∞ (cX F₁ a e (n := n)) (domZ F₁ R P₀ a e) := hcfinv.clm_apply hdh
  have hDX : ContDiffOn ℝ ∞ (cDX F₁ a e (n := n)) (domZ F₁ R P₀ a e) := by
    have h1 : ContDiffOn ℝ ∞ (fun p : Arg F₁ (n := n) =>
        (fderiv ℝ (Connection.chartForm F₁ a) (pts F₁ e p).2).flip (cX F₁ a e p))
        (domZ F₁ R P₀ a e) := by
      have h2 := (ContinuousLinearMap.flipₗᵢ ℝ F₁.target.E F₁.target.E
        (F₁.target.E →L[ℝ] ℝ)).toContinuousLinearEquiv.toContinuousLinearMap.contDiff
        |>.comp_contDiffOn hdcf
      exact h2.clm_apply hX
    exact hcfinv.clm_comp (hd2h.sub h1)
  have hcol : ∀ (j k : Fin 6) (w : ℝ × ℝ), ContDiffOn ℝ ∞
      (fun p : Arg F₁ (n := n) => colF F₁ e j k w p.1) (domZ F₁ R P₀ a e) := fun j k w =>
    ((colF F₁ e j k w).contDiff.comp contDiff_fst).contDiffOn
  have hT : ∀ w : ℝ × ℝ, ContDiffOn ℝ ∞ (cT F₁ R a e (n := n) w) (domZ F₁ R P₀ a e) := by
    intro w
    have hAchi : ContDiffOn ℝ ∞ (fun p : Arg F₁ (n := n) =>
        (cA F₁ R a e p).comp (chiC F₁ e)) (domZ F₁ R P₀ a e) := hA.clm_comp contDiffOn_const
    have t1 : ContDiffOn ℝ ∞ (fun p : Arg F₁ (n := n) =>
        (cA F₁ R a e p).comp (dchiC F₁ e w)) (domZ F₁ R P₀ a e) := hA.clm_comp contDiffOn_const
    have t2 := (hDA.clm_apply ((hcol 2 3 w).prod (hcol 4 5 w))).clm_comp
      (contDiffOn_const (c := chiC F₁ e (n := n)))
    have t3 := (hDX.clm_comp hAchi).const_smul w.1
    have hflip := (ContinuousLinearMap.flipₗᵢ ℝ F₁.target.E F₁.target.E
      F₁.target.E).toContinuousLinearEquiv.toContinuousLinearMap.contDiff
      |>.comp_contDiffOn hcorr
    have t4 := (hflip.clm_apply ((hcol 4 5 w).sub (hX.const_smul w.1))).clm_comp hAchi
    exact ((t1.add t2).sub t3).add t4
  have hsum := ((hT v).add (hJ.clm_comp (hT (cylinderRotation v)))).const_smul (1 / 2 : ℝ)
  exact contDiffOn_const.clm_comp (hPhiinv.clm_comp hsum)

end Coef

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst
