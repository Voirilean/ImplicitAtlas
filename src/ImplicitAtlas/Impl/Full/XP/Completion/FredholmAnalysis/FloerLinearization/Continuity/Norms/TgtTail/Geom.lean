import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerNormContinuityPieces

/-!
Tube coordinates of the almost complex structure and of a real transport along a smooth end tube:
smoothness and local chart formulas.
-/

noncomputable section

set_option autoImplicit false

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail

open Set Filter ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open scoped Manifold ContDiff Topology

instance targetBoundaryless (T : FloerTarget) : T.I.Boundaryless := ⟨T.boundaryless⟩

section Tube

variable {T : FloerTarget} {o : FloerEnd T} (A : FloerTube o)

def Ex (t : ℝ) (v : Fin A.n → ℝ) : T.M := A.exp (t : FloerTime) v

def domS : Set (ℝ × (Fin A.n → ℝ)) := {z | z.2 ∈ A.dom (z.1 : FloerTime)}

theorem isOpen_domS : IsOpen (domS A) := A.openDom

theorem isOpen_img (t : ℝ) : IsOpen (A.image (t : FloerTime)) :=
  A.openImage.preimage (f := fun w : T.M => (t, w)) (continuous_const.prod_mk continuous_id)

theorem isOpen_dm (t : ℝ) : IsOpen (A.dom (t : FloerTime)) :=
  A.openDom.preimage (f := fun w : Fin A.n → ℝ => (t, w)) (continuous_const.prod_mk continuous_id)

def Dexp (t : ℝ) (v : Fin A.n → ℝ) : (Fin A.n → ℝ) →L[ℝ] T.E :=
  mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp (t : FloerTime)) v

def Dlog (t : ℝ) (u : T.M) : T.E →L[ℝ] (Fin A.n → ℝ) :=
  mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (t : FloerTime)) u

theorem mdiff_log (t : ℝ) {u : T.M} (hu : u ∈ A.image (t : FloerTime)) :
    MDifferentiableAt T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (t : FloerTime)) u := by
  letI := T.σ.manifold
  have h1 : ContMDiffOn T.I (𝓘(ℝ, ℝ).prod T.I) ∞
      (fun w : T.M => (t, w)) (A.image (t : FloerTime)) :=
    (contMDiff_const.prod_mk contMDiff_id).contMDiffOn
  have h2 := A.smoothLog.comp h1 (fun w hw => hw)
  exact (h2.contMDiffAt ((isOpen_img A t).mem_nhds hu)).mdifferentiableAt
    (by exact WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ ⊤))

theorem mdiff_exp (t : ℝ) {v : Fin A.n → ℝ} (hv : v ∈ A.dom (t : FloerTime)) :
    MDifferentiableAt 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp (t : FloerTime)) v := by
  letI := T.σ.manifold
  have h1 : ContMDiffOn 𝓘(ℝ, Fin A.n → ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) ∞
      (fun w : Fin A.n → ℝ => (t, w)) (A.dom (t : FloerTime)) :=
    (contMDiff_const.prod_mk contMDiff_id).contMDiffOn
  have h2 := A.smoothExp.comp h1 (fun w hw => hw)
  exact (h2.contMDiffAt ((isOpen_dm A t).mem_nhds hv)).mdifferentiableAt
    (by exact WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ ⊤))

theorem Ex_mem (t : ℝ) {v : Fin A.n → ℝ} (hv : v ∈ A.dom (t : FloerTime)) :
    Ex A t v ∈ A.image (t : FloerTime) := (A.log_exp _ _ hv).1

theorem Dlog_Dexp (t : ℝ) {v : Fin A.n → ℝ} (hv : v ∈ A.dom (t : FloerTime))
    (w : Fin A.n → ℝ) : Dlog A t (Ex A t v) (Dexp A t v w) = w := by
  have d1 := mdiff_log A t (Ex_mem A t hv)
  have d2 := mdiff_exp A t hv
  have hc := d1.hasMFDerivAt.comp v d2.hasMFDerivAt
  have hid := hc.congr_of_eventuallyEq (f₁ := (id : (Fin A.n → ℝ) → Fin A.n → ℝ)) (by
    filter_upwards [(isOpen_dm A t).mem_nhds hv] with z hz
    exact ((A.log_exp (t : FloerTime) z hz).2).symm)
  have huniq := hid.mfderiv.symm.trans (mfderiv_id (I := 𝓘(ℝ, Fin A.n → ℝ)) (x := v))
  exact DFunLike.congr_fun huniq w

theorem Dexp_Dlog (t : ℝ) {u : T.M} (hu : u ∈ A.image (t : FloerTime)) (w : T.E) :
    Dexp A t (A.log (t : FloerTime) u) (Dlog A t u w) = w := by
  have hlog := (A.exp_log (t : FloerTime) u hu).1
  have d1 := mdiff_log A t hu
  have d2 := mdiff_exp A t hlog
  have hc := d2.hasMFDerivAt.comp u d1.hasMFDerivAt
  have hid := hc.congr_of_eventuallyEq (f₁ := (id : T.M → T.M)) (by
    filter_upwards [(isOpen_img A t).mem_nhds hu] with z hz
    exact ((A.exp_log (t : FloerTime) z hz).2).symm)
  have huniq := hid.mfderiv.symm.trans (mfderiv_id (I := T.I) (x := u))
  exact DFunLike.congr_fun huniq w

/-- `J` in tube coordinates. -/
def Kj (J : AlmostComplexStructure T.I T.M) (t : ℝ) (v : Fin A.n → ℝ) :
    (Fin A.n → ℝ) →L[ℝ] (Fin A.n → ℝ) :=
  (Dlog A t (Ex A t v)).comp
    (((show T.E →L[ℝ] T.E from J.endo (Ex A t v))).comp (Dexp A t v))

/-- A transport in tube coordinates. -/
def Pt (M : T.M → T.M → (T.E →L[ℝ] T.E)) (t : ℝ) (v₀ v : Fin A.n → ℝ) :
    (Fin A.n → ℝ) →L[ℝ] (Fin A.n → ℝ) :=
  (Dlog A t (Ex A t v)).comp ((M (Ex A t v₀) (Ex A t v)).comp (Dexp A t v₀))

theorem coe_add_one (t : ℝ) : ((t + 1 : ℝ) : FloerTime) = (t : FloerTime) :=
  AddCircle.coe_add_period 1 t

theorem Ex_periodic (t : ℝ) (v : Fin A.n → ℝ) : Ex A (t + 1) v = Ex A t v := by
  unfold Ex; rw [coe_add_one]

theorem Kj_periodic (J : AlmostComplexStructure T.I T.M) (t : ℝ) (v : Fin A.n → ℝ) :
    Kj A J (t + 1) v = Kj A J t v := by
  unfold Kj Dlog Dexp Ex; rw [coe_add_one]

theorem Pt_periodic (M : T.M → T.M → (T.E →L[ℝ] T.E)) (t : ℝ) (v₀ v : Fin A.n → ℝ) :
    Pt A M (t + 1) v₀ v = Pt A M t v₀ v := by
  unfold Pt Dlog Dexp Ex; rw [coe_add_one]

/-! ### Charts -/

variable (x : T.M)

def eS : Set (ℝ × (Fin A.n → ℝ)) :=
  domS A ∩ {z | Ex A z.1 z.2 ∈ (extChartAt T.I x).source}

def ex (z : ℝ × (Fin A.n → ℝ)) : T.E := extChartAt T.I x (Ex A z.1 z.2)

theorem Ex_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) T.I ∞
    (fun z : ℝ × (Fin A.n → ℝ) => Ex A z.1 z.2) (domS A) := A.smoothExp

theorem isOpen_eS : IsOpen (eS A x) :=
  (Ex_smooth A).continuousOn.isOpen_inter_preimage (isOpen_domS A) (isOpen_extChartAt_source x)

theorem ex_smooth : ContDiffOn ℝ ∞ (ex A x) (eS A x) := by
  letI := T.σ.manifold
  have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) 𝓘(ℝ, T.E) ∞ (ex A x) (eS A x) :=
    (contMDiffOn_extChartAt (I := T.I) (n := ∞) (x := x)).comp
      ((Ex_smooth A).mono inter_subset_left) (fun z hz => by
        have := hz.2
        rwa [mem_setOf_eq, extChartAt_source] at this)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
  exact h1.contDiffOn

def De (z : ℝ × (Fin A.n → ℝ)) : (Fin A.n → ℝ) →L[ℝ] T.E :=
  fderiv ℝ (fun v => ex A x (z.1, v)) z.2

theorem ex_diffAt {z : ℝ × (Fin A.n → ℝ)} (hz : z ∈ eS A x) :
    DifferentiableAt ℝ (ex A x) z :=
  ((ex_smooth A x).contDiffAt ((isOpen_eS A x).mem_nhds hz)).differentiableAt
    (by exact WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ ⊤))

theorem hasDe {z : ℝ × (Fin A.n → ℝ)} (hz : z ∈ eS A x) :
    HasFDerivAt (fun v => ex A x (z.1, v))
      ((fderiv ℝ (ex A x) z).comp (ContinuousLinearMap.inr ℝ ℝ (Fin A.n → ℝ))) z.2 := by
  have h0 : HasFDerivAt (ex A x) (fderiv ℝ (ex A x) z) (z.1, z.2) :=
    (ex_diffAt A x hz).hasFDerivAt
  exact h0.comp z.2 (hasFDerivAt_prod_mk_right (𝕜 := ℝ) z.1 z.2)

theorem De_eq {z : ℝ × (Fin A.n → ℝ)} (hz : z ∈ eS A x) :
    De A x z = (fderiv ℝ (ex A x) z).comp (ContinuousLinearMap.inr ℝ ℝ (Fin A.n → ℝ)) :=
  (hasDe A x hz).fderiv

theorem De_smooth : ContDiffOn ℝ ∞ (De A x) (eS A x) := by
  refine (((ex_smooth A x).fderiv_of_isOpen (isOpen_eS A x) (by exact le_rfl)).clm_comp
    (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ (Fin A.n → ℝ)))).congr ?_
  intro z hz
  exact De_eq A x hz

theorem Dexp_eq {z : ℝ × (Fin A.n → ℝ)} (hz : z ∈ eS A x) (w : Fin A.n → ℝ) :
    Dexp A z.1 z.2 w =
      mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I x).symm (ex A x z) (De A x z w) := by
  letI := T.σ.manifold
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  have ht : ex A x z ∈ (extChartAt T.I x).target := (extChartAt T.I x).map_source hz.2
  have d1 : MDifferentiableAt 𝓘(ℝ, T.E) T.I (extChartAt T.I x).symm (ex A x z) :=
    ((contMDiffOn_extChartAt_symm (I := T.I) (n := ∞) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds ht)).mdifferentiableAt
      (by exact WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ ⊤))
  have d2' : DifferentiableAt ℝ (fun v => ex A x (z.1, v)) z.2 := (hasDe A x hz).differentiableAt
  have d2 : MDifferentiableAt 𝓘(ℝ, Fin A.n → ℝ) 𝓘(ℝ, T.E) (fun v => ex A x (z.1, v)) z.2 :=
    mdifferentiableAt_iff_differentiableAt.2 d2'
  have hc := d1.hasMFDerivAt.comp z.2 d2.hasMFDerivAt
  have hev : A.exp (z.1 : FloerTime) =ᶠ[𝓝 z.2]
      ((extChartAt T.I x).symm ∘ fun v => ex A x (z.1, v)) := by
    have ho : IsOpen {v : Fin A.n → ℝ | (z.1, v) ∈ eS A x} :=
      (isOpen_eS A x).preimage (continuous_const.prod_mk continuous_id)
    filter_upwards [ho.mem_nhds (show (z.1, z.2) ∈ eS A x from hz)] with v hv
    exact ((extChartAt T.I x).left_inv hv.2).symm
  have hid := hc.congr_of_eventuallyEq (f₁ := A.exp (z.1 : FloerTime)) hev
  have h := hid.mfderiv
  rw [mfderiv_eq_fderiv] at h
  exact DFunLike.congr_fun h w

/-- The chart expression of the logarithm. -/
def lS : Set (ℝ × T.E) :=
  {z | z.2 ∈ (extChartAt T.I x).target ∧ (extChartAt T.I x).symm z.2 ∈ A.image (z.1 : FloerTime)}

def lx (z : ℝ × T.E) : Fin A.n → ℝ := A.log (z.1 : FloerTime) ((extChartAt T.I x).symm z.2)

theorem symm_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, T.E)) (𝓘(ℝ, ℝ).prod T.I) ∞
    (fun z : ℝ × T.E => (z.1, (extChartAt T.I x).symm z.2))
    {z : ℝ × T.E | z.2 ∈ (extChartAt T.I x).target} := by
  letI := T.σ.manifold
  exact contMDiffOn_fst.prod_mk ((contMDiffOn_extChartAt_symm (I := T.I) (n := ∞) x).comp
    contMDiffOn_snd (fun z hz => hz))

theorem isOpen_lS : IsOpen (lS A x) := by
  have h0 : IsOpen {z : ℝ × T.E | z.2 ∈ (extChartAt T.I x).target} :=
    (isOpen_extChartAt_target x).preimage continuous_snd
  exact (symm_smooth (T := T) x).continuousOn.isOpen_inter_preimage h0 A.openImage

theorem lx_smooth : ContDiffOn ℝ ∞ (lx A x) (lS A x) := by
  letI := T.σ.manifold
  have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, T.E)) 𝓘(ℝ, Fin A.n → ℝ) ∞ (lx A x) (lS A x) :=
    A.smoothLog.comp ((symm_smooth (T := T) x).mono fun z hz => hz.1) fun z hz => hz.2
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
  exact h1.contDiffOn

def Dl (z : ℝ × T.E) : T.E →L[ℝ] (Fin A.n → ℝ) := fderiv ℝ (fun e => lx A x (z.1, e)) z.2

theorem lx_diffAt {z : ℝ × T.E} (hz : z ∈ lS A x) : DifferentiableAt ℝ (lx A x) z :=
  ((lx_smooth A x).contDiffAt ((isOpen_lS A x).mem_nhds hz)).differentiableAt
    (by exact WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ ⊤))

theorem hasDl {z : ℝ × T.E} (hz : z ∈ lS A x) :
    HasFDerivAt (fun e => lx A x (z.1, e))
      ((fderiv ℝ (lx A x) z).comp (ContinuousLinearMap.inr ℝ ℝ T.E)) z.2 := by
  have h0 : HasFDerivAt (lx A x) (fderiv ℝ (lx A x) z) (z.1, z.2) :=
    (lx_diffAt A x hz).hasFDerivAt
  exact h0.comp z.2 (hasFDerivAt_prod_mk_right (𝕜 := ℝ) z.1 z.2)

theorem Dl_smooth : ContDiffOn ℝ ∞ (Dl A x) (lS A x) := by
  refine (((lx_smooth A x).fderiv_of_isOpen (isOpen_lS A x) (by exact le_rfl)).clm_comp
    (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ T.E))).congr ?_
  intro z hz
  exact (hasDl A x hz).fderiv

theorem Dlog_eq (t : ℝ) {u : T.M} (hu : u ∈ (extChartAt T.I x).source)
    (hi : u ∈ A.image (t : FloerTime)) (w : T.E) :
    Dlog A t u w =
      Dl A x (t, extChartAt T.I x u) (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I x) u w) := by
  letI := T.σ.manifold
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  have hz : (t, extChartAt T.I x u) ∈ lS A x := by
    refine ⟨(extChartAt T.I x).map_source hu, ?_⟩
    show (extChartAt T.I x).symm (extChartAt T.I x u) ∈ _
    rw [(extChartAt T.I x).left_inv hu]
    exact hi
  have d1 : MDifferentiableAt T.I 𝓘(ℝ, T.E) (extChartAt T.I x) u :=
    (contMDiffAt_extChartAt' (I := T.I) (n := ∞)
      (by rwa [extChartAt_source] at hu)).mdifferentiableAt
      (by exact WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ ⊤))
  have d2' : DifferentiableAt ℝ (fun e => lx A x (t, e)) (extChartAt T.I x u) :=
    (hasDl A x hz).differentiableAt
  have d2 : MDifferentiableAt 𝓘(ℝ, T.E) 𝓘(ℝ, Fin A.n → ℝ) (fun e => lx A x (t, e))
      (extChartAt T.I x u) := mdifferentiableAt_iff_differentiableAt.2 d2'
  have hc := d2.hasMFDerivAt.comp u d1.hasMFDerivAt
  have hev : A.log (t : FloerTime) =ᶠ[𝓝 u]
      ((fun e => lx A x (t, e)) ∘ extChartAt T.I x) := by
    filter_upwards [(isOpen_extChartAt_source (I := T.I) x).mem_nhds hu] with w hw
    show A.log (t : FloerTime) w = A.log (t : FloerTime) ((extChartAt T.I x).symm (extChartAt T.I x w))
    rw [(extChartAt T.I x).left_inv hw]
  have hid := hc.congr_of_eventuallyEq (f₁ := A.log (t : FloerTime)) hev
  have h := hid.mfderiv
  rw [mfderiv_eq_fderiv] at h
  exact DFunLike.congr_fun h w

/-! ### The almost complex structure in a chart -/

def jc (J : AlmostComplexStructure T.I T.M) (e : T.E) : T.E →L[ℝ] T.E :=
  (show T.E →L[ℝ] T.E from
    mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I x) ((extChartAt T.I x).symm e)).comp
    ((show T.E →L[ℝ] T.E from J.endo ((extChartAt T.I x).symm e)).comp
      (show T.E →L[ℝ] T.E from mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I x).symm e))

theorem smooth_jc (J : ℝ → AlmostComplexStructure T.I T.M)
    (hJ : letI := T.σ.manifold
      ContMDiff (𝓘(ℝ, ℝ).prod T.I.tangent) T.I.tangent ∞
        (fun z : ℝ × TangentBundle T.I T.M =>
          (⟨z.2.1, (J z.1).endo z.2.1 z.2.2⟩ : TangentBundle T.I T.M)))
    (w : T.E) :
    ContDiffOn ℝ ∞ (fun p : ℝ × T.E => jc (T := T) x (J p.1) p.2 w)
      (univ ×ˢ (extChartAt T.I x).target) := by
  letI := T.σ.manifold
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  set S : Set (ℝ × T.E) := univ ×ˢ (extChartAt T.I x).target with hS
  have ho : IsOpen (extChartAt T.I x).target := isOpen_extChartAt_target x
  have h12 := (contMDiffOn_snd (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, T.E)) (n := ∞) (s := S)).prod_mk
    (contMDiffOn_const (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, T.E)) (I' := 𝓘(ℝ, T.E)) (n := ∞) (c := w) (s := S))
  rw [chartedSpaceSelf_prod (H := T.E) (H' := T.E)] at h12
  have h3 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, T.E)) 𝓘(ℝ, T.E).tangent ∞
      (fun z : ℝ × T.E => (⟨z.2, w⟩ : TangentBundle 𝓘(ℝ, T.E) T.E)) S :=
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, T.E)) (n := ⊤) :
      ContMDiff (𝓘(ℝ, T.E).prod 𝓘(ℝ, T.E)) 𝓘(ℝ, T.E).tangent ∞
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, T.E)).symm).comp_contMDiffOn
      (M' := ModelProd T.E T.E) h12
  have h4 := (contMDiffOn_extChartAt_symm (I := T.I) (n := ∞) x).contMDiffOn_tangentMapWithin
    (m := ∞) (by simp) ho.uniqueMDiffOn
  have h5 := h4.comp h3 (fun z hz => hz.2)
  have h6 := hJ.comp_contMDiffOn (contMDiffOn_fst.prod_mk h5)
  have h7 := (contMDiffOn_extChartAt (I := T.I) (n := ∞) (x := x)).contMDiffOn_tangentMapWithin
    (m := ∞) (by simp) (chartAt T.B x).open_source.uniqueMDiffOn
  have h8 := h7.comp h6 (fun z hz => by
    show (extChartAt T.I x).symm z.2 ∈ (chartAt T.B x).source
    have := (extChartAt T.I x).map_target hz.2
    rwa [extChartAt_source] at this)
  have h9 := (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ, T.E)) (n := ⊤) :
    ContMDiff 𝓘(ℝ, T.E).tangent (𝓘(ℝ, T.E).prod 𝓘(ℝ, T.E)) ∞
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, T.E))).comp_contMDiffOn h8
  have h10 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, T.E)) 𝓘(ℝ, T.E) ∞
      (fun p : ℝ × T.E => jc (T := T) x (J p.1) p.2 w) S := by
    refine (contMDiff_snd.comp_contMDiffOn (I' := 𝓘(ℝ, T.E).prod 𝓘(ℝ, T.E))
      (M' := T.E × T.E) (by rwa [chartedSpaceSelf_prod (H := T.E) (H' := T.E)])).congr ?_
    intro p hp
    have hs : (extChartAt T.I x).symm p.2 ∈ (chartAt T.B x).source := by
      have := (extChartAt T.I x).map_target hp.2
      rwa [extChartAt_source] at this
    have e1 := mfderivWithin_of_isOpen (I := 𝓘(ℝ, T.E)) (I' := T.I)
      (f := (extChartAt T.I x).symm) ho hp.2
    have e2 := mfderivWithin_of_isOpen (I := T.I) (I' := 𝓘(ℝ, T.E))
      (f := extChartAt T.I x) (chartAt T.B x).open_source hs
    show jc (T := T) x (J p.1) p.2 w = _
    unfold jc
    simp only [Function.comp, tangentMapWithin, tangentBundleModelSpaceHomeomorph_coe]
    rw [e1, e2]
    rfl
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h10
  exact h10.contDiffOn

end Tube

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
end
