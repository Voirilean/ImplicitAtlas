import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerDerivative
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.LeviCivita.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.Corrected.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Multiplier.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.JetShift
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.Order
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Evaluations.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevSectionsBanach.Algebra
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.AE

/-!
Pardon, arXiv:1309.2370v6, (C.13.4): the local `W^{k-1,2}` regularity of the solutions of the
weak linearised Floer equation.

In a patch the coordinates of `η (planeDir d)` are almost everywhere a linear expression in the
first weak derivatives of the coordinates of `u` and of the section `ξ`, and in `ξ` itself, whose
coefficients are smooth functions of the point of the cylinder, the coordinates of `u` and the
coordinates of `ξ`.  All inputs are of class `W^{k-1,2}`, so the multiplication estimate gives the
result on every patch.  This reduction to multiplication is not spelled out in the paper.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityLocal

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

/-! ### Blocks of real coordinates -/

def leftCLM (n m : ℕ) : (Fin (n + m) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd m i)

def rightCLM (n m : ℕ) : (Fin (n + m) → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd n i)

theorem leftCLM_append {n m : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ) :
    leftCLM n m (Fin.append a b) = a :=
  funext fun i => Fin.append_left a b i

theorem rightCLM_append {n m : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ) :
    rightCLM n m (Fin.append a b) = b :=
  funext fun i => Fin.append_right a b i

theorem sobolev_append {U : Set PlaneCoord} {k n m : ℕ} {a : PlaneCoord → Fin n → ℝ}
    {b : PlaneCoord → Fin m → ℝ} (ha : ∀ i, IsChartSobolev U k 2 (fun y => a y i))
    (hb : ∀ i, IsChartSobolev U k 2 (fun y => b y i)) (i : Fin (n + m)) :
    IsChartSobolev U k 2 (fun y => Fin.append (a y) (b y) i) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using ha j
  · simpa only [Fin.append_right] using hb j

theorem continuousOn_append {s : Set PlaneCoord} {n m : ℕ} {a : PlaneCoord → Fin n → ℝ}
    {b : PlaneCoord → Fin m → ℝ} (ha : ContinuousOn a s) (hb : ContinuousOn b s) :
    ContinuousOn (fun y => Fin.append (a y) (b y)) s := by
  refine continuousOn_pi.2 fun i => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using continuousOn_pi.1 ha j
  · simpa only [Fin.append_right] using continuousOn_pi.1 hb j

/-! ### Smoothness of the coordinate Hamiltonian field -/

section Field

variable (F : FloerCylinderInput)

local instance instManifold : IsManifold F.target.I ∞ F.target.M := F.target.σ.manifold
local instance instFinite : FiniteDimensional ℝ F.target.E := F.target.σ.finite
local instance instBoundaryless : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩

theorem isOpen_field_domain (a : F.target.M) :
    IsOpen (univ ×ˢ (F.localChart a).target : Set ((ℝ × ℝ) × F.target.E)) :=
  isOpen_univ.prod (isOpen_extChartAt_target a)

theorem contDiffOn_fieldAt (a : F.target.M) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × F.target.E => F.fieldAt q.1 a q.2)
      (univ ×ˢ (F.localChart a).target) := by
  have hO := isOpen_field_domain F a
  set h : (ℝ × ℝ) × F.target.E → ℝ := fun q =>
    F.path.H q.1.2 ((F.localChart a).symm q.2) (q.1.1 : FloerTime) with hhdef
  have hh : ContDiffOn ℝ ∞ h (univ ×ˢ (F.localChart a).target) := by
    rw [← contMDiffOn_iff_contDiffOn]
    have hm : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × F.target.E)
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod F.target.I) ∞
        (fun q : (ℝ × ℝ) × F.target.E => ((q.1.1, q.1.2), (F.localChart a).symm q.2))
        (univ ×ˢ (F.localChart a).target) := by
      refine ContMDiffOn.prod_mk (ContMDiffOn.prod_mk
        (contDiff_fst.comp contDiff_fst).contMDiff.contMDiffOn
        (contDiff_snd.comp contDiff_fst).contMDiff.contMDiffOn) ?_
      exact (contMDiffOn_extChartAt_symm a).comp contDiff_snd.contMDiff.contMDiffOn
        (fun q hq => hq.2)
    exact F.path.smoothH.comp_contMDiffOn hm
  set D : (ℝ × ℝ) × F.target.E → F.target.E →L[ℝ] ℝ := fun q =>
    (fderiv ℝ h q).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) F.target.E) with hDdef
  have hD : ContDiffOn ℝ ∞ D (univ ×ˢ (F.localChart a).target) :=
    (hh.fderiv_of_isOpen hO (by exact_mod_cast le_top)).clm_comp contDiffOn_const
  have hpart : ∀ q ∈ (univ ×ˢ (F.localChart a).target : Set ((ℝ × ℝ) × F.target.E)),
      fderiv ℝ (fun x => h (q.1, x)) q.2 = D q := by
    intro q hq
    have hd : DifferentiableAt ℝ h q :=
      (hh.contDiffAt (hO.mem_nhds hq)).differentiableAt (by exact_mod_cast le_top)
    have := hd.hasFDerivAt.comp q.2 (hasFDerivAt_prod_mk_right (𝕜 := ℝ) q.1 q.2)
    exact this.fderiv
  have hΩ : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × F.target.E => Connection.chartForm F a q.2)
      (univ ×ˢ (F.localChart a).target) :=
    (Connection.contDiffOn_chartForm F a).comp contDiffOn_snd (fun q hq => hq.2)
  have hfrom : ∀ x ∈ (F.localChart a).target,
      mfderivWithin 𝓘(ℝ, F.target.E) F.target.I (F.localChart a).symm
        (F.localChart a).target x = F.fromCoords a x :=
    fun x hx => mfderivWithin_of_isOpen (isOpen_extChartAt_target a) hx
  have hform : ∀ x ∈ (F.localChart a).target, ∀ v w : F.target.E,
      Connection.chartForm F a x v w = F.target.σ.omega ((F.localChart a).symm x)
        (F.fromCoords a x v) (F.fromCoords a x w) := by
    intro x hx v w
    rw [← hfrom x hx]
    rfl
  have hinvcoords : ∀ x ∈ (F.localChart a).target, ∀ u : F.target.E,
      F.fromCoords a x (F.toCoords a ((F.localChart a).symm x) u) = u := by
    intro x hx u
    let A : F.target.E →ₗ[ℝ] F.target.E := (F.toCoords a ((F.localChart a).symm x)).toLinearMap
    let B : F.target.E →ₗ[ℝ] F.target.E := (F.fromCoords a x).toLinearMap
    have hAB : A.comp B = LinearMap.id :=
      LinearMap.ext fun w => Connection.toCoords_fromCoords F a hx w
    exact LinearMap.congr_fun (LinearMap.comp_eq_id_comm.1 hAB) u
  have hinv : ∀ x ∈ (F.localChart a).target,
      ∃ e : F.target.E ≃L[ℝ] (F.target.E →L[ℝ] ℝ),
        (e : F.target.E →L[ℝ] F.target.E →L[ℝ] ℝ) = Connection.chartForm F a x := by
    intro x hx
    have hinj : Function.Injective (Connection.chartForm F a x) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h0 : F.fromCoords a x v = (0 : F.target.E) := by
        refine (F.target.σ.nondegenerate ((F.localChart a).symm x)) (F.fromCoords a x v)
          fun u => ?_
        have := DFunLike.congr_fun hv (F.toCoords a ((F.localChart a).symm x) u)
        rw [hform x hx] at this
        exact (congrArg _ (hinvcoords x hx u)).symm.trans this
      have := Connection.toCoords_fromCoords F a hx v
      change F.toCoords a ((F.localChart a).symm x) (F.fromCoords a x v) = v at this
      rw [h0, map_zero] at this
      exact this.symm
    have hdim : Module.finrank ℝ F.target.E = Module.finrank ℝ (F.target.E →L[ℝ] ℝ) := by
      rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := F.target.E)
        (F' := ℝ)).finrank_eq]
      exact (Subspace.dual_finrank_eq).symm
    let e := (LinearMap.linearEquivOfInjective (Connection.chartForm F a x).toLinearMap hinj
      hdim).toContinuousLinearEquiv
    exact ⟨e, ContinuousLinearMap.ext fun v => rfl⟩
  have hfield : ∀ q ∈ (univ ×ˢ (F.localChart a).target : Set ((ℝ × ℝ) × F.target.E)),
      F.fieldAt q.1 a q.2 = (Connection.chartForm F a q.2).inverse (D q) := by
    rintro ⟨z, x⟩ hq
    have hx : x ∈ (F.localChart a).target := hq.2
    obtain ⟨e, he⟩ := hinv x hx
    set H : F.target.M → ℝ := fun m => F.path.H z.2 m z.1 with hH
    have hHs : ContMDiff F.target.I 𝓘(ℝ, ℝ) ∞ H :=
      F.path.smoothH.comp ((contMDiff_const (c := z)).prod_mk contMDiff_id)
    have key : Connection.chartForm F a x (F.fieldAt z a x) = D (z, x) := by
      rw [← hpart (z, x) hq]
      refine ContinuousLinearMap.ext fun v => ?_
      have hsymm : MDifferentiableAt 𝓘(ℝ, F.target.E) F.target.I (F.localChart a).symm x :=
        (Connection.contMDiffAt_symm F a hx).mdifferentiableAt (by exact_mod_cast le_top)
      have hd : fderiv ℝ (fun x' => h (z, x')) x v =
          mfderiv F.target.I 𝓘(ℝ, ℝ) H ((F.localChart a).symm x) (F.fromCoords a x v) := by
        have hc := mfderiv_comp x (I' := F.target.I) (g := H) (f := (F.localChart a).symm)
          ((hHs _).mdifferentiableAt (by exact_mod_cast le_top)) hsymm
        rw [mfderiv_eq_fderiv] at hc
        exact DFunLike.congr_fun hc v
      rw [hd, hform x hx]
      have hX : F.fromCoords a x (F.fieldAt z a x) =
          hamiltonianField F.target.σ H ((F.localChart a).symm x) :=
        hinvcoords x hx _
      rw [hX]
      exact hamiltonianField_spec F.target.σ H ((F.localChart a).symm x) (F.fromCoords a x v)
    change F.fieldAt z a x = (Connection.chartForm F a x).inverse (D (z, x))
    rw [← key, ← he, ContinuousLinearMap.inverse_equiv]
    exact (e.symm_apply_apply _).symm
  intro q hq
  obtain ⟨e, he⟩ := hinv q.2 hq.2
  have hI : ContDiffWithinAt ℝ ∞
      (fun q : (ℝ × ℝ) × F.target.E => (Connection.chartForm F a q.2).inverse)
      (univ ×ˢ (F.localChart a).target) q := by
    have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (Connection.chartForm F a q.2) := by
      rw [← he]
      exact contDiffAt_map_inverse e
    exact h1.comp_contDiffWithinAt q (hΩ q hq)
  exact (hI.clm_apply (hD q hq)).congr_of_mem (fun q' hq' => hfield q' hq') hq

theorem contDiffOn_fderiv_fieldAt (a : F.target.M) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × F.target.E => fderiv ℝ (F.fieldAt q.1 a) q.2)
      (univ ×ˢ (F.localChart a).target) := by
  have hO := isOpen_field_domain F a
  have hX := contDiffOn_fieldAt F a
  refine ((hX.fderiv_of_isOpen (m := ∞) hO (by exact_mod_cast le_top)).clm_comp
    (contDiffOn_const (c := ContinuousLinearMap.inr ℝ (ℝ × ℝ) F.target.E))).congr
    fun q hq => ?_
  have hd := ((hX.contDiffAt (hO.mem_nhds hq)).differentiableAt
    (by exact_mod_cast le_top)).hasFDerivAt.comp q.2 (hasFDerivAt_prod_mk_right (𝕜 := ℝ) q.1 q.2)
  exact hd.fderiv

end Field

/-! ### The principal value on the two basis vectors -/

section Value

variable {F : FloerCylinderInput} (C : FloerConnectionData F)

theorem value_time (a : F.target.M) (z : ℝ × ℝ) (χ : F.target.E)
    (du dv : (ℝ × ℝ) →L[ℝ] F.target.E) :
    floerPrincipalValue C .trajectory a z χ du dv (1, 0) =
      (1 / 2 : ℝ) • ((dv (1, 0) + C.corrected z.2 a (F.localMap a z) (du (1, 0)) χ +
          C.torsion z.2 a (F.localMap a z) χ (du (1, 0)) -
          (fderiv ℝ (F.fieldAt z a) (F.localMap a z) χ +
            C.corrected z.2 a (F.localMap a z) χ (F.fieldAt z a (F.localMap a z)))) -
        F.complexAt z.2 a (F.localMap a z)
          (dv (0, 1) + C.corrected z.2 a (F.localMap a z) (du (0, 1)) χ +
            C.torsion z.2 a (F.localMap a z) χ (du (0, 1)))) := by
  have hr : cylinderRotation (1, 0) = -((0, 1) : ℝ × ℝ) := by
    ext <;> simp [cylinderRotation]
  have h1 : ((ContinuousLinearMap.fst ℝ ℝ ℝ) ((1, 0) : ℝ × ℝ)) = 1 := rfl
  have h0 : ((ContinuousLinearMap.fst ℝ ℝ ℝ) ((0, 1) : ℝ × ℝ)) = 0 := rfl
  simp only [floerPrincipalValue, cylinderProject, floerPrincipalTensor,
    FloerHamiltonianConvention.coeff, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply, hr, map_neg,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.flip_apply, h1, h0, one_smul,
    zero_smul, smul_zero, add_zero, neg_smul, map_add, map_sub, neg_zero]
  module

theorem value_axis (a : F.target.M) (z : ℝ × ℝ) (χ : F.target.E)
    (du dv : (ℝ × ℝ) →L[ℝ] F.target.E) :
    floerPrincipalValue C .trajectory a z χ du dv (0, 1) =
      (1 / 2 : ℝ) • ((dv (0, 1) + C.corrected z.2 a (F.localMap a z) (du (0, 1)) χ +
          C.torsion z.2 a (F.localMap a z) χ (du (0, 1))) +
        F.complexAt z.2 a (F.localMap a z)
          (dv (1, 0) + C.corrected z.2 a (F.localMap a z) (du (1, 0)) χ +
            C.torsion z.2 a (F.localMap a z) χ (du (1, 0)) -
            (fderiv ℝ (F.fieldAt z a) (F.localMap a z) χ +
              C.corrected z.2 a (F.localMap a z) χ (F.fieldAt z a (F.localMap a z))))) := by
  have hr : cylinderRotation (0, 1) = ((1, 0) : ℝ × ℝ) := by
    ext <;> simp [cylinderRotation]
  have h1 : ((ContinuousLinearMap.fst ℝ ℝ ℝ) ((1, 0) : ℝ × ℝ)) = 1 := rfl
  have h0 : ((ContinuousLinearMap.fst ℝ ℝ ℝ) ((0, 1) : ℝ × ℝ)) = 0 := rfl
  simp only [floerPrincipalValue, cylinderProject, floerPrincipalTensor,
    FloerHamiltonianConvention.coeff, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply, hr, map_neg,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.flip_apply, h1, h0, one_smul,
    zero_smul, smul_zero, add_zero, neg_smul, map_add, map_sub, neg_zero]
  module

end Value

/-! ### The coefficient of the linear expression -/

section Coeff

variable {F : FloerCylinderInput} (C : FloerConnectionData F) (a : F.target.M) {n : ℕ}
  (e : F.target.E ≃L[ℝ] (Fin n → ℝ))

local instance : FiniteDimensional ℝ F.target.E := F.target.σ.finite

/-- Axial coordinate, coordinates of `u` and coordinates of `ξ` among the coefficient
arguments. -/
def sOf (w : Fin (1 + (n + n)) → ℝ) : ℝ := leftCLM 1 (n + n) w 0

def cOf (w : Fin (1 + (n + n)) → ℝ) : F.target.E := e.symm (leftCLM n n (rightCLM 1 (n + n) w))

def chiOf (w : Fin (1 + (n + n)) → ℝ) : F.target.E :=
  e.symm (rightCLM n n (rightCLM 1 (n + n) w))

/-- The five blocks of the linear argument. -/
abbrev blocks (n : ℕ) : ℕ := n + (n + (n + (n + n)))

def q0 : (Fin (blocks n) → ℝ) →L[ℝ] F.target.E :=
  (e.symm : (Fin n → ℝ) →L[ℝ] F.target.E).comp (leftCLM n _)

def q1 : (Fin (blocks n) → ℝ) →L[ℝ] F.target.E :=
  (e.symm : (Fin n → ℝ) →L[ℝ] F.target.E).comp ((leftCLM n _).comp (rightCLM n _))

def q2 : (Fin (blocks n) → ℝ) →L[ℝ] F.target.E :=
  (e.symm : (Fin n → ℝ) →L[ℝ] F.target.E).comp
    ((leftCLM n _).comp ((rightCLM n _).comp (rightCLM n _)))

def q3 : (Fin (blocks n) → ℝ) →L[ℝ] F.target.E :=
  (e.symm : (Fin n → ℝ) →L[ℝ] F.target.E).comp
    ((leftCLM n n).comp ((rightCLM n _).comp ((rightCLM n _).comp (rightCLM n _))))

def q4 : (Fin (blocks n) → ℝ) →L[ℝ] F.target.E :=
  (e.symm : (Fin n → ℝ) →L[ℝ] F.target.E).comp
    ((rightCLM n n).comp ((rightCLM n _).comp ((rightCLM n _).comp (rightCLM n _))))

def timePart (p : ℝ × (Fin (1 + (n + n)) → ℝ)) : (Fin (blocks n) → ℝ) →L[ℝ] F.target.E :=
  q2 e + ((C.corrected (sOf p.2) a (cOf e p.2)).flip (chiOf e p.2)).comp (q0 e) +
    (C.torsion (sOf p.2) a (cOf e p.2) (chiOf e p.2)).comp (q0 e) -
    ((fderiv ℝ (F.fieldAt (p.1, sOf p.2) a) (cOf e p.2)).comp (q4 e) +
      ((C.corrected (sOf p.2) a (cOf e p.2)).flip
        (F.fieldAt (p.1, sOf p.2) a (cOf e p.2))).comp (q4 e))

def axisPart (p : ℝ × (Fin (1 + (n + n)) → ℝ)) : (Fin (blocks n) → ℝ) →L[ℝ] F.target.E :=
  q3 e + ((C.corrected (sOf p.2) a (cOf e p.2)).flip (chiOf e p.2)).comp (q1 e) +
    (C.torsion (sOf p.2) a (cOf e p.2) (chiOf e p.2)).comp (q1 e)

def coeff (d : Fin 2) (p : ℝ × (Fin (1 + (n + n)) → ℝ)) :
    (Fin (blocks n) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  (e : F.target.E →L[ℝ] (Fin n → ℝ)).comp ((1 / 2 : ℝ) •
    (if d = 0 then
      timePart C a e p - (F.complexAt (sOf p.2) a (cOf e p.2)).comp (axisPart C a e p)
    else
      axisPart C a e p + (F.complexAt (sOf p.2) a (cOf e p.2)).comp (timePart C a e p)))

def coeffDomain : Set (ℝ × (Fin (1 + (n + n)) → ℝ)) :=
  (fun p => cOf e p.2) ⁻¹' (F.localChart a).target

theorem contDiff_cOf :
    ContDiff ℝ ∞ (fun p : ℝ × (Fin (1 + (n + n)) → ℝ) => cOf e p.2) :=
  (e.symm : (Fin n → ℝ) →L[ℝ] F.target.E).contDiff.comp
    (((leftCLM n n).comp (rightCLM 1 (n + n))).contDiff.comp contDiff_snd)

theorem isOpen_coeffDomain : IsOpen (coeffDomain a e) := by
  haveI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  exact (isOpen_extChartAt_target a).preimage (contDiff_cOf e).continuous

theorem contDiff_sOf :
    ContDiff ℝ ∞ (fun p : ℝ × (Fin (1 + (n + n)) → ℝ) => sOf p.2) :=
  (contDiff_apply ℝ ℝ (0 : Fin 1)).comp ((leftCLM 1 (n + n)).contDiff.comp contDiff_snd)

theorem contDiff_chiOf :
    ContDiff ℝ ∞ (fun p : ℝ × (Fin (1 + (n + n)) → ℝ) => chiOf e p.2) :=
  (e.symm : (Fin n → ℝ) →L[ℝ] F.target.E).contDiff.comp
    (((rightCLM n n).comp (rightCLM 1 (n + n))).contDiff.comp contDiff_snd)

theorem smooth_point :
    ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (1 + (n + n)) → ℝ) => (sOf p.2, cOf e p.2))
      (coeffDomain a e) :=
  ((contDiff_sOf (n := n)).prod (contDiff_cOf e)).contDiffOn

theorem maps_point : MapsTo (fun p : ℝ × (Fin (1 + (n + n)) → ℝ) => (sOf p.2, cOf e p.2))
    (coeffDomain a e) (univ ×ˢ (F.localChart a).target) :=
  fun _ hp => ⟨mem_univ _, hp⟩

theorem smooth_full :
    ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (1 + (n + n)) → ℝ) => ((p.1, sOf p.2), cOf e p.2))
      (coeffDomain a e) :=
  ((contDiff_fst.prod (contDiff_sOf (n := n))).prod (contDiff_cOf e)).contDiffOn

theorem maps_full : MapsTo (fun p : ℝ × (Fin (1 + (n + n)) → ℝ) => ((p.1, sOf p.2), cOf e p.2))
    (coeffDomain a e) (univ ×ˢ (F.localChart a).target) :=
  fun _ hp => ⟨mem_univ _, hp⟩

theorem smooth_corrected : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (1 + (n + n)) → ℝ) =>
    C.corrected (sOf p.2) a (cOf e p.2)) (coeffDomain a e) := by
  have h0 := (Connection.corrected_smooth_changes F C).1 a
  have h := h0.comp (smooth_point a e) (maps_point a e)
  exact h

theorem smooth_J : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (1 + (n + n)) → ℝ) =>
    F.complexAt (sOf p.2) a (cOf e p.2)) (coeffDomain a e) := by
  have h0 : ContDiffOn ℝ ∞ (fun q : ℝ × F.target.E => F.complexAt q.1 a q.2)
      (univ ×ˢ (F.localChart a).target) :=
    contDiffOn_clm_apply.2 fun w => Connection.contDiffOn_complexAt_apply F a w
  have h := h0.comp (smooth_point a e) (maps_point a e)
  exact h

theorem smooth_X : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (1 + (n + n)) → ℝ) =>
    F.fieldAt (p.1, sOf p.2) a (cOf e p.2)) (coeffDomain a e) := by
  have h := (contDiffOn_fieldAt F a).comp (smooth_full a e) (maps_full a e)
  exact h

theorem smooth_DX : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (1 + (n + n)) → ℝ) =>
    fderiv ℝ (F.fieldAt (p.1, sOf p.2) a) (cOf e p.2)) (coeffDomain a e) := by
  have h := (contDiffOn_fderiv_fieldAt F a).comp (smooth_full a e) (maps_full a e)
  exact h

theorem smooth_torsion {v : ℝ × (Fin (1 + (n + n)) → ℝ) → F.target.E}
    (hv : ContDiffOn ℝ ∞ v (coeffDomain a e)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (1 + (n + n)) → ℝ) =>
      C.torsion (sOf p.2) a (cOf e p.2) (chiOf e p.2) (v p)) (coeffDomain a e) := by
  have hA := smooth_corrected C a e
  have hχ := (contDiff_chiOf e).contDiffOn (s := coeffDomain a e)
  simp only [FloerConnectionData.torsion_apply]
  exact ((hA.clm_apply hχ).clm_apply hv).sub ((hA.clm_apply hv).clm_apply hχ)

theorem smooth_time (g : Fin (blocks n) → ℝ) :
    ContDiffOn ℝ ∞ (fun p => timePart C a e p g) (coeffDomain a e) := by
  have hA := smooth_corrected C a e
  have hX := smooth_X a e
  have hDX := smooth_DX a e
  have hχ := (contDiff_chiOf e).contDiffOn (s := coeffDomain a e)
  have c : ∀ u : F.target.E, ContDiffOn ℝ ∞ (fun _ : ℝ × (Fin (1 + (n + n)) → ℝ) => u)
      (coeffDomain a e) := fun u => contDiffOn_const
  have h1 := (hA.clm_apply (c (q0 e g))).clm_apply hχ
  have h2 := smooth_torsion C a e (c (q0 e g))
  have h3 := hDX.clm_apply (c (q4 e g))
  have h4 := (hA.clm_apply (c (q4 e g))).clm_apply hX
  have h := (((c (q2 e g)).add h1).add h2).sub (h3.add h4)
  refine h.congr fun p _ => ?_
  rfl

theorem smooth_axis (g : Fin (blocks n) → ℝ) :
    ContDiffOn ℝ ∞ (fun p => axisPart C a e p g) (coeffDomain a e) := by
  have hA := smooth_corrected C a e
  have hχ := (contDiff_chiOf e).contDiffOn (s := coeffDomain a e)
  have c : ∀ u : F.target.E, ContDiffOn ℝ ∞ (fun _ : ℝ × (Fin (1 + (n + n)) → ℝ) => u)
      (coeffDomain a e) := fun u => contDiffOn_const
  have h1 := (hA.clm_apply (c (q1 e g))).clm_apply hχ
  have h2 := smooth_torsion C a e (c (q1 e g))
  have h := ((c (q3 e g)).add h1).add h2
  refine h.congr fun p _ => ?_
  rfl

theorem contDiffOn_coeff (d : Fin 2) : ContDiffOn ℝ ∞ (coeff C a e d) (coeffDomain a e) := by
  refine contDiffOn_clm_apply.2 fun g => ?_
  have hJ := smooth_J a e
  have htime := smooth_time C a e g
  have haxis := smooth_axis C a e g
  by_cases hd : d = 0
  · have h := (e : F.target.E →L[ℝ] (Fin n → ℝ)).contDiff.comp_contDiffOn
      ((htime.sub (hJ.clm_apply haxis)).const_smul (1 / 2 : ℝ))
    refine h.congr fun p _ => ?_
    simp only [coeff, if_pos hd]
    rfl
  · have h := (e : F.target.E →L[ℝ] (Fin n → ℝ)).contDiff.comp_contDiffOn
      ((haxis.add (hJ.clm_apply htime)).const_smul (1 / 2 : ℝ))
    refine h.congr fun p _ => ?_
    simp only [coeff, if_neg hd]
    rfl

end Coeff

/-! ### The regularity -/

private theorem two_exponent : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩

private theorem sobolev_restrict {U V : Set PlaneCoord} (hV : IsOpen V) (hVU : V ⊆ U) {k : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) : IsChartSobolev V k 2 f :=
  ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.isChartSobolevVec_restrict
    (ι := Unit) U V hV hVU k 2 (f := fun x _ => f x) (fun _ => hf) ()

set_option maxHeartbeats 800000 in
/-- Every periodic solution of the weak linearised equation is locally of class `W^{k-1,2}`. -/
theorem mem_local : ∀ (x : FloerOperatorDatum) (C : FloerConnectionData x.raw)
    (cs : FloerNormChoice x.raw) (ξ : FloerAlong x.raw), ξ ∈ cs.sourceCarrier →
    ∀ η : FloerForms x.raw, IsPeriodicAE η →
      FloerWeakEquation C .trajectory ξ η →
      ∀ d : Fin 2, x.raw.IsLocalSobolev (x.raw.k - 1) (fun y => η y (planeDir d)) := by
  intro x C cs ξ hξ η _ hw d P i
  have hk : 6 ≤ x.raw.k := x.raw.small.1
  have hlift : Continuous x.raw.liftMap := by
    change Continuous fun y : PlaneCoord => x.raw.map.u ((y 0 : FloerTime), y 1)
    exact x.raw.map.u.continuous.comp
      ((continuous_quotient_mk'.comp (EuclideanSpace.proj (0 : Fin 2) :
          PlaneCoord →L[ℝ] ℝ).continuous).prod_mk
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)
  -- two larger patches
  have hO : IsOpen (x.raw.liftMap ⁻¹' (extChartAt x.raw.target.I P.base).source) :=
    (isOpen_extChartAt_source P.base).preimage hlift
  obtain ⟨δ, hδ, hsub⟩ := P.isCompact_closure.exists_cthickening_subset_open hO
    (fun y hy => P.inPatch hy)
  set U1 : Set PlaneCoord := thickening (δ / 2) (closure P.region) with hU1
  set U2 : Set PlaneCoord := thickening δ (closure P.region) with hU2
  have hU1o : IsOpen U1 := isOpen_thickening
  have hU2o : IsOpen U2 := isOpen_thickening
  have h12 : closure U1 ⊆ U2 := (closure_thickening_subset_cthickening _ _).trans
    (cthickening_subset_thickening' hδ (half_lt_self hδ) _)
  have hU1c : IsCompact (closure U1) :=
    (P.isCompact_closure.cthickening (r := δ / 2)).of_isClosed_subset isClosed_closure
      (closure_thickening_subset_cthickening _ _)
  have hU2c : IsCompact (closure U2) :=
    (P.isCompact_closure.cthickening (r := δ)).of_isClosed_subset isClosed_closure
      (closure_thickening_subset_cthickening _ _)
  have hPU1 : closure P.region ⊆ U1 := self_subset_thickening (by positivity) _
  have hU12 : U1 ⊆ U2 := subset_closure.trans h12
  have hPU2 : P.region ⊆ U2 := (subset_closure.trans hPU1).trans hU12
  have hin : x.raw.map.inPatch P.base U2 := fun y hy =>
    hsub (closure_thickening_subset_cthickening δ _ hy)
  let P2 : FloerPatch x.raw := ⟨P.base, P.dim, P.frame, U2, hU2o, hU2c, hin⟩
  have hsrc : ∀ y ∈ U2, x.raw.liftMap y ∈ (extChartAt x.raw.target.I P.base).source :=
    fun y hy => hin (subset_closure hy)
  -- weak jets
  have hu : ∀ j : Fin P.dim, IsChartSobolev U2 x.raw.k 2
      (fun y => P.frame (P2.uCoord y) j) :=
    x.weighted.1 P.base U2 hU2o hU2c hin P.dim P.frame
  choose Gu hGu using hu
  have hv : ∀ j : Fin P.dim, IsChartSobolev U2 x.raw.k 2 (fun y => P2.expr ξ y j) :=
    hξ.2.1 P2
  choose Gv hGv using hv
  have hrep : ∀ j : Fin P.dim, ∃ R : PlaneCoord → ℝ, ContDiffOn ℝ (0 : ℕ) R U2 ∧
      (fun y => P2.expr ξ y j) =ᵐ[volume.restrict U2] R := by
    intro j
    refine LocalChart.Representative.representativeEmbedding U2 hU2o x.raw.k 0 2 two_exponent
      ?_ _ ⟨Gv j, hGv j⟩
    unfold ChartSobolevPointwiseCondition
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have h6 : (6 : ℝ) ≤ x.raw.k := by exact_mod_cast hk
    rw [h2]
    push_cast
    linarith
  choose R hRc hRae using hrep
  let Uc : FloerColumns x.raw := fun d' y =>
    P.frame.symm (fun j => Gu j (Elliptic.Cylindrical.Rellich.unitMultiIndex d') y)
  let Vc : FloerColumns x.raw := fun d' y =>
    P.frame.symm (fun j => Gv j (Elliptic.Cylindrical.Rellich.unitMultiIndex d') y)
  have hjet : P2.IsFirstJet ξ Uc Vc := by
    constructor
    · intro d' j
      have h := Elliptic.Cylindrical.Rellich.unit_weakDeriv (by omega : 0 < x.raw.k)
        (hGu j) d'
      have e1 : (fun y => P.frame (Uc d' y) j) =
          Gu j (Elliptic.Cylindrical.Rellich.unitMultiIndex d') := by
        funext y
        exact congrFun (P.frame.apply_symm_apply _) j
      change chartWeakDeriv U2 (planeDir d') (fun y => P.frame (P2.uCoord y) j)
        (fun y => P.frame (Uc d' y) j)
      rw [e1]
      exact h
    · intro d' j
      have h := Elliptic.Cylindrical.Rellich.unit_weakDeriv (by omega : 0 < x.raw.k)
        (hGv j) d'
      have e1 : (fun y => P.frame (Vc d' y) j) =
          Gv j (Elliptic.Cylindrical.Rellich.unitMultiIndex d') := by
        funext y
        exact congrFun (P.frame.apply_symm_apply _) j
      change chartWeakDeriv U2 (planeDir d') (fun y => P2.expr ξ y j)
        (fun y => P.frame (Vc d' y) j)
      rw [e1]
      exact h
  have hform := (hw P2).2 Uc Vc hjet
  -- coefficient and linear arguments
  let f : PlaneCoord → Fin (1 + (P.dim + P.dim)) → ℝ := fun y =>
    Fin.append (fun _ : Fin 1 => y 1)
      (Fin.append (P.frame (P2.uCoord y)) (fun j => R j y))
  let g : PlaneCoord → Fin (blocks P.dim) → ℝ := fun y =>
    Fin.append (fun j => Gu j (Elliptic.Cylindrical.Rellich.unitMultiIndex 0) y)
      (Fin.append (fun j => Gu j (Elliptic.Cylindrical.Rellich.unitMultiIndex 1) y)
        (Fin.append (fun j => Gv j (Elliptic.Cylindrical.Rellich.unitMultiIndex 0) y)
          (Fin.append (fun j => Gv j (Elliptic.Cylindrical.Rellich.unitMultiIndex 1) y)
            (fun j => R j y))))
  have hk1 : x.raw.k - 1 ≤ x.raw.k := Nat.sub_le _ _
  have low : ∀ h : PlaneCoord → ℝ, IsChartSobolev U2 x.raw.k 2 h →
      IsChartSobolev U1 (x.raw.k - 1) 2 h := fun h hh =>
    sobolev_restrict hU1o hU12
      (Elliptic.Cylindrical.Rellich.isChartSobolev_mono_order hk1 hh)
  have hRS : ∀ j, IsChartSobolev U2 x.raw.k 2 (R j) := fun j =>
    (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant U2 hU2o x.raw.k 2
      two_exponent _ _ (hRae j) ⟨Gv j, hGv j⟩).1
  have hy1 : IsChartSobolev U1 (x.raw.k - 1) 2 (fun y : PlaneCoord => y 1) :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Evaluations.isChartSobolev_of_smoothOn
      hU1o isOpen_univ hU1c subset_closure (subset_univ _)
      (fun m => (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.contDiffOn) _
  have hfS : ∀ j, IsChartSobolev U1 (x.raw.k - 1) 2 (fun y => f y j) :=
    sobolev_append (fun _ => hy1)
      (sobolev_append (fun j => low _ ⟨Gu j, hGu j⟩) (fun j => low _ (hRS j)))
  have hgS : ∀ j, IsChartSobolev U1 (x.raw.k - 1) 2 (fun y => g y j) := by
    have dU : ∀ (d' : Fin 2) (j : Fin P.dim), IsChartSobolev U1 (x.raw.k - 1) 2
        (Gu j (Elliptic.Cylindrical.Rellich.unitMultiIndex d')) := by
      intro d' j
      have hG : HasChartWeakJet U2 (x.raw.k - 1 + 1) 2 (fun y => P.frame (P2.uCoord y) j)
          (Gu j) := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ x.raw.k)]
        exact hGu j
      exact sobolev_restrict hU1o hU12
        ⟨_, (Elliptic.Cylindrical.Rellich.jet_shift hU2o two_exponent hG d').1⟩
    have dV : ∀ (d' : Fin 2) (j : Fin P.dim), IsChartSobolev U1 (x.raw.k - 1) 2
        (Gv j (Elliptic.Cylindrical.Rellich.unitMultiIndex d')) := by
      intro d' j
      have hG : HasChartWeakJet U2 (x.raw.k - 1 + 1) 2 (fun y => P2.expr ξ y j) (Gv j) := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ x.raw.k)]
        exact hGv j
      exact sobolev_restrict hU1o hU12
        ⟨_, (Elliptic.Cylindrical.Rellich.jet_shift hU2o two_exponent hG d').1⟩
    exact sobolev_append (dU 0) (sobolev_append (dU 1) (sobolev_append (dV 0)
      (sobolev_append (dV 1) (fun j => low _ (hRS j)))))
  have huc : ContinuousOn (fun y => P.frame (P2.uCoord y)) U2 := by
    have h1 : ContinuousOn (fun y => extChartAt x.raw.target.I P.base (x.raw.liftMap y)) U2 :=
      (continuousOn_extChartAt P.base).comp hlift.continuousOn hsrc
    exact P.frame.continuous.comp_continuousOn h1
  have hfc : ContinuousOn f U2 :=
    continuousOn_append
      (continuousOn_pi.2 fun _ =>
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn)
      (continuousOn_append huc (continuousOn_pi.2 fun j => (hRc j).continuousOn))
  set K : Set (ℝ × (Fin (1 + (P.dim + P.dim)) → ℝ)) := (fun y => (y 0, f y)) '' closure U1
    with hK
  have hKc : IsCompact K := by
    refine hU1c.image_of_continuousOn (ContinuousOn.prod ?_ (hfc.mono h12))
    exact (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn
  have hcf : ∀ y, cOf P.frame (f y) = P2.uCoord y := by
    intro y
    unfold cOf
    simp only [f, rightCLM_append, leftCLM_append, ContinuousLinearEquiv.symm_apply_apply]
  have hKW : K ⊆ coeffDomain P.base P.frame := by
    rintro _ ⟨y, hy, rfl⟩
    change cOf P.frame (f y) ∈ (x.raw.localChart P.base).target
    rw [hcf]
    exact (extChartAt x.raw.target.I P.base).map_source (hsrc y (h12 hy))
  set Rn : ℝ≥0∞ := ∑ j, chartSobolevENorm U1 (x.raw.k - 1) 2 (fun y => f y j) with hRn
  have hRtop : Rn ≠ ⊤ := by
    refine (ENNReal.sum_lt_top.2 fun j _ => lt_top_iff_ne_top.2 ?_).ne
    exact (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant U1 hU1o (x.raw.k - 1) 2
      two_exponent _ _ EventuallyEq.rfl (hfS j)).2.1
  obtain ⟨Cm, -, hm⟩ := Model.Multiplier.linearMultiplier (1 + (P.dim + P.dim)) (blocks P.dim)
    P.dim (x.raw.k - 1) (by omega) U1 P.region hU1o P.isOpen_region
    ⟨P.isCompact_closure, hPU1⟩ (coeffDomain P.base P.frame) K
    (isOpen_coeffDomain P.base P.frame) hKc hKW (coeff C P.base P.frame d)
    (contDiffOn_coeff C P.base P.frame d) Rn hRtop
  have hres := (hm f g (hfc.mono hU12) (fun y hy => ⟨y, subset_closure hy, rfl⟩) le_rfl hgS).1 i
  -- identification with the coordinates of `η`
  have hae : (fun y => coeff C P.base P.frame d (y 0, f y) (g y) i) =ᵐ[volume.restrict P.region]
      fun y => P.expr (fun y => η y (planeDir d)) y i := by
    have hRall : ∀ᵐ y ∂volume.restrict U2, ∀ j, P2.expr ξ y j = R j y := ae_all_iff.2 hRae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hPU2 hform,
      ae_restrict_of_ae_restrict_of_subset hPU2 hRall] with y hy hr
    have hsf : sOf (f y) = y 1 := by
      unfold sOf
      simp only [f, leftCLM_append]
    have hχf : chiOf P.frame (f y) = P2.vCoord ξ y := by
      unfold chiOf
      have h1 : (fun j => R j y) = P.frame (P2.vCoord ξ y) := funext fun j => (hr j).symm
      simp only [f, rightCLM_append]
      rw [h1, ContinuousLinearEquiv.symm_apply_apply]
    have h0 : q0 P.frame (g y) = Uc 0 y := by
      simp only [q0, ContinuousLinearMap.comp_apply, g, leftCLM_append]
      rfl
    have h1 : q1 P.frame (g y) = Uc 1 y := by
      simp only [q1, ContinuousLinearMap.comp_apply, g, leftCLM_append, rightCLM_append]
      rfl
    have h2 : q2 P.frame (g y) = Vc 0 y := by
      simp only [q2, ContinuousLinearMap.comp_apply, g, leftCLM_append, rightCLM_append]
      rfl
    have h3 : q3 P.frame (g y) = Vc 1 y := by
      simp only [q3, ContinuousLinearMap.comp_apply, g, leftCLM_append, rightCLM_append]
      rfl
    have h4 : q4 P.frame (g y) = P2.vCoord ξ y := by
      simp only [q4, ContinuousLinearMap.comp_apply, g, rightCLM_append]
      have h5 : (fun j => R j y) = P.frame (P2.vCoord ξ y) := funext fun j => (hr j).symm
      rw [h5]
      exact P.frame.symm_apply_apply _
    have hU0 : FloerColumns.atPoint (F := x.raw) Uc y (1, 0) = Uc 0 y := by
      simp [FloerColumns.atPoint]
    have hU1' : FloerColumns.atPoint (F := x.raw) Uc y (0, 1) = Uc 1 y := by
      simp [FloerColumns.atPoint]
    have hV0 : FloerColumns.atPoint (F := x.raw) Vc y (1, 0) = Vc 0 y := by
      simp [FloerColumns.atPoint]
    have hV1 : FloerColumns.atPoint (F := x.raw) Vc y (0, 1) = Vc 1 y := by
      simp [FloerColumns.atPoint]
    have hv := hy (planeDir d)
    have hmain : coeff C P.base P.frame d (y 0, f y) (g y) =
        P.frame (floerPrincipalValue C .trajectory P.base (floerTS y) (P2.vCoord ξ y)
          (FloerColumns.atPoint (F := x.raw) Uc y) (FloerColumns.atPoint (F := x.raw) Vc y)
          (floerTS (planeDir d))) := by
      have hz : x.raw.localMap P.base (floerTS y) = P2.uCoord y := rfl
      have hz2 : (floerTS y).2 = y 1 := rfl
      have hz3 : (y 0, y 1) = floerTS y := rfl
      have htime : timePart C P.base P.frame (y 0, f y) (g y) =
          FloerColumns.atPoint (F := x.raw) Vc y (1, 0) +
            C.corrected (y 1) P.base (P2.uCoord y)
              (FloerColumns.atPoint (F := x.raw) Uc y (1, 0)) (P2.vCoord ξ y) +
            C.torsion (y 1) P.base (P2.uCoord y) (P2.vCoord ξ y)
              (FloerColumns.atPoint (F := x.raw) Uc y (1, 0)) -
            (fderiv ℝ (x.raw.fieldAt (floerTS y) P.base) (P2.uCoord y) (P2.vCoord ξ y) +
              C.corrected (y 1) P.base (P2.uCoord y) (P2.vCoord ξ y)
                (x.raw.fieldAt (floerTS y) P.base (P2.uCoord y))) := by
        simp only [timePart, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, hsf, hcf, hχf, h0, h2,
          h4, hU0, hV0, hz3]
      have haxis : axisPart C P.base P.frame (y 0, f y) (g y) =
          FloerColumns.atPoint (F := x.raw) Vc y (0, 1) +
            C.corrected (y 1) P.base (P2.uCoord y)
              (FloerColumns.atPoint (F := x.raw) Uc y (0, 1)) (P2.vCoord ξ y) +
            C.torsion (y 1) P.base (P2.uCoord y) (P2.vCoord ξ y)
              (FloerColumns.atPoint (F := x.raw) Uc y (0, 1)) := by
        simp only [axisPart, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.flip_apply, hsf, hcf, hχf, h1, h3, hU1', hV1]
      have hd2 : d = 0 ∨ d = 1 := by omega
      rcases hd2 with rfl | rfl
      · rw [floerTS_time, value_time]
        simp only [coeff, if_true, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, htime, haxis, hsf,
          hcf, hz, hz2]
        rfl
      · rw [floerTS_axis, value_axis]
        simp only [coeff, one_ne_zero, if_false, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, htime, haxis, hsf,
          hcf, hz, hz2]
        rfl
    change coeff C P.base P.frame d (y 0, f y) (g y) i =
      P.frame (x.raw.toCoords P.base (x.raw.liftMap y) (η y (planeDir d))) i
    rw [hv, hmain]
  exact (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant P.region P.isOpen_region
    (x.raw.k - 1) 2 two_exponent _ _ hae hres).1

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityLocal
