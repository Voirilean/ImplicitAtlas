import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Geometry.Basic

/-!
# The Floer equation in exponential coordinates along an orbit

Pardon, proof of Proposition C.11.1: writing a cylinder close to a periodic orbit as
`u(t, s) = e(t, ξ(t, s))`, the Floer equation becomes
`∂ₛξ + K(t, ξ) ∂ₜξ + R(t, ξ) = 0` with `K² = -1` and `R(t, 0) = 0`, where
`K = L⁻¹ J L`, `R = L⁻¹ J (∂ₜe - X_H)` and `L = ∂_ξ e`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay

open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL Set Filter
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport
  (fieldCoord fieldCoord_eq contDiffAt_fieldCoord mdifferentiableAt_chart contMDiffAt_chart_symm)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral
  (chartEquiv smooth_localField)
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type} [TopologicalSpace F]
  {I : ModelWithCorners ℝ E F} {M : Type} [TopologicalSpace M] [ChartedSpace F M]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Velocity of a curve, as a vector of the model space. -/
def curveVel (I : ModelWithCorners ℝ E F) (f : ℝ → M) (t : ℝ) : E :=
  mfderiv 𝓘(ℝ, ℝ) I f t (1 : ℝ)

/-- Derivative of a map defined on the coordinate space, with values in the model space. -/
def vertDeriv (I : ModelWithCorners ℝ E F) (g : V → M) (z : V) : V →L[ℝ] E :=
  mfderiv 𝓘(ℝ, V) I g z

/-- Derivative of the chart at `p`, at the point `x`. -/
def chartD (I : ModelWithCorners ℝ E F) (p x : M) : E →L[ℝ] E :=
  mfderiv I 𝓘(ℝ, E) (extChartAt I p) x

/-- Derivative of the inverse chart at `p`. -/
def chartDi (I : ModelWithCorners ℝ E F) (p : M) (y : E) : E →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm y

/-- The almost complex structure at a point, as an endomorphism of the model space. -/
def jAt (J : AlmostComplexStructure I M) (x : M) : E →L[ℝ] E := J.endo x

/-- The Hamiltonian field at time `t`, as a vector of the model space. -/
def hamField (σ : SymplecticStructure I M) (H : ℝ → M → ℝ) (t : ℝ) (x : M) : E :=
  hamiltonianField σ (H t) x

/-- The coefficient `K = L⁻¹ J L`. -/
def coefK (J : AlmostComplexStructure I M) (e : ℝ → V → M) (q : ℝ × V) : V →L[ℝ] V :=
  (vertDeriv I (e q.1) q.2).inverse.comp
    ((jAt J (e q.1 q.2)).comp (vertDeriv I (e q.1) q.2))

/-- The coefficient `R = L⁻¹ J (∂ₜe - X_H)`. -/
def coefR (σ : SymplecticStructure I M) (J : AlmostComplexStructure I M) (H : ℝ → M → ℝ)
    (e : ℝ → V → M) (q : ℝ × V) : V :=
  (vertDeriv I (e q.1) q.2).inverse (jAt J (e q.1 q.2)
    (curveVel I (fun s => e s q.2) q.1 - hamField σ H q.1 (e q.1 q.2)))

/-- The map `e` read in the chart at `p`. -/
def coordMap (I : ModelWithCorners ℝ E F) (e : ℝ → V → M) (p : M) (q : ℝ × V) : E :=
  extChartAt I p (e q.1 q.2)

theorem isOpen_small (ρ : ℝ) : IsOpen {p : ℝ × V | ‖p.2‖ < ρ} :=
  isOpen_lt continuous_snd.norm continuous_const

section Chart

variable [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  (e : ℝ → V → M) (ρ : ℝ)
  (hs : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) I ∞ (Function.uncurry e) {p | ‖p.2‖ < ρ})

include hs

theorem contMDiffAt_family {q : ℝ × V} (hq : ‖q.2‖ < ρ) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) I ∞ (Function.uncurry e) q :=
  hs.contMDiffAt ((isOpen_small ρ).mem_nhds hq)

theorem mdifferentiableAt_time {t : ℝ} {z : V} (hz : ‖z‖ < ρ) :
    MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s => e s z) t := by
  have h := (contMDiffAt_family e ρ hs (q := (t, z)) hz).comp t
    (contMDiffAt_id.prod_mk contMDiffAt_const)
  exact h.mdifferentiableAt (by norm_num)

theorem mdifferentiableAt_vert {q : ℝ × V} (hq : ‖q.2‖ < ρ) :
    MDifferentiableAt 𝓘(ℝ, V) I (e q.1) q.2 := by
  have h := (contMDiffAt_family e ρ hs hq).comp q.2
    (contMDiffAt_const.prod_mk (contMDiffAt_id (I := 𝓘(ℝ, V)) (x := q.2)))
  exact h.mdifferentiableAt (by norm_num)

theorem contDiffAt_coordMap (p : M) {q : ℝ × V} (hq : ‖q.2‖ < ρ)
    (hx : e q.1 q.2 ∈ (extChartAt I p).source) : ContDiffAt ℝ ∞ (coordMap I e p) q := by
  have h1 : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I p) (Function.uncurry e q) :=
    (contMDiffOn_extChartAt (I := I) (n := ∞) (x := p)).contMDiffAt
      ((chartAt F p).open_source.mem_nhds (by rw [extChartAt_source] at hx; exact hx))
  have h2 := h1.comp q (contMDiffAt_family e ρ hs hq)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
  exact contMDiffAt_iff_contDiffAt.1 h2

/-- The chain rule for `e` read in a chart. -/
theorem fderiv_coordMap (p : M) {q : ℝ × V} (hq : ‖q.2‖ < ρ)
    (hx : e q.1 q.2 ∈ (extChartAt I p).source) (a : ℝ) (b : V) :
    fderiv ℝ (coordMap I e p) q (a, b) =
      chartD I p (e q.1 q.2)
        (a • curveVel I (fun s => e s q.2) q.1 + vertDeriv I (e q.1) q.2 b) := by
  have hd := ((contDiffAt_coordMap e ρ hs p hq hx).differentiableAt (by norm_num)).hasFDerivAt
  have hφ := mdifferentiableAt_chart p hx
  have hir : HasFDerivAt (fun z : V => (q.1, z)) (ContinuousLinearMap.inr ℝ ℝ V) q.2 :=
    (hasFDerivAt_const q.1 q.2).prod (hasFDerivAt_id q.2)
  have hil : HasFDerivAt (fun s : ℝ => (s, q.2)) (ContinuousLinearMap.inl ℝ ℝ V) q.1 :=
    (hasFDerivAt_id q.1).prod (hasFDerivAt_const q.2 q.1)
  have hr : HasFDerivAt (fun z : V => coordMap I e p (q.1, z))
      ((fderiv ℝ (coordMap I e p) q).comp (ContinuousLinearMap.inr ℝ ℝ V)) q.2 :=
    HasFDerivAt.comp (g := coordMap I e p) (f := fun z : V => (q.1, z)) q.2 hd hir
  have hl : HasFDerivAt (fun s : ℝ => coordMap I e p (s, q.2))
      ((fderiv ℝ (coordMap I e p) q).comp (ContinuousLinearMap.inl ℝ ℝ V)) q.1 :=
    HasFDerivAt.comp (g := coordMap I e p) (f := fun s : ℝ => (s, q.2)) q.1 hd hil
  have hb : fderiv ℝ (coordMap I e p) q (0, b) =
      chartD I p (e q.1 q.2) (vertDeriv I (e q.1) q.2 b) := by
    have m := mfderiv_comp q.2 hφ (mdifferentiableAt_vert e ρ hs hq)
    rw [mfderiv_eq_fderiv] at m
    have h' : fderiv ℝ (extChartAt I p ∘ e q.1) q.2 =
        (fderiv ℝ (coordMap I e p) q).comp (ContinuousLinearMap.inr ℝ ℝ V) := hr.fderiv
    rw [h'] at m
    exact DFunLike.congr_fun m b
  have ha : fderiv ℝ (coordMap I e p) q (a, 0) =
      chartD I p (e q.1 q.2) (a • curveVel I (fun s => e s q.2) q.1) := by
    have m := mfderiv_comp q.1 hφ (mdifferentiableAt_time e ρ hs (t := q.1) hq)
    rw [mfderiv_eq_fderiv] at m
    have h' : fderiv ℝ (extChartAt I p ∘ fun s => e s q.2) q.1 =
        (fderiv ℝ (coordMap I e p) q).comp (ContinuousLinearMap.inl ℝ ℝ V) := hl.fderiv
    rw [h'] at m
    have hlin : (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ, ℝ) I (fun s => e s q.2) q.1) a =
        a • curveVel I (fun s => e s q.2) q.1 := by
      have h := (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ, ℝ) I (fun s => e s q.2) q.1).map_smul a 1
      rw [smul_eq_mul, mul_one] at h
      exact h
    rw [← hlin]
    exact DFunLike.congr_fun m a
  have hab : ((a, b) : ℝ × V) = (a, 0) + (0, b) := by simp
  rw [hab, map_add, ha, hb, ← map_add]

end Chart

/-- The almost complex structure read in the chart at `p` is smooth near `p`. -/
theorem exists_coordJ [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M]
    (J : AlmostComplexStructure I M) (p : M) :
    ∃ (O : Set E) (Jh : E → E →L[ℝ] E), IsOpen O ∧ extChartAt I p p ∈ O ∧
      ContDiffOn ℝ ∞ Jh O ∧
      ∀ x ∈ (extChartAt I p).source, extChartAt I p x ∈ O → ∀ u : E,
        Jh (extChartAt I p x) (chartD I p x u) = chartD I p x (jAt J x u) := by
  set φ := extChartAt I p with hφdef
  obtain ⟨f⟩ : Nonempty (SmoothBumpFunction I p) := inferInstance
  have hsymm : φ.symm (φ p) = p := φ.left_inv (mem_extChartAt_source p)
  have h1 : ∀ᶠ y in 𝓝 (φ p), f (φ.symm y) = 1 := by
    have h2 : ∀ᶠ x in 𝓝 (φ.symm (φ p)), f x = 1 := by
      rw [hsymm]
      exact f.eventuallyEq_one
    have hc : ContinuousAt φ.symm (φ p) :=
      (contMDiffAt_chart_symm p (φ.map_source (mem_extChartAt_source p))).continuousAt
    exact hc.eventually h2
  have h3 : ∀ᶠ y in 𝓝 (φ p), y ∈ φ.target :=
    (isOpen_extChartAt_target p).mem_nhds (φ.map_source (mem_extChartAt_source p))
  obtain ⟨O, hO, hOo, hpO⟩ := _root_.mem_nhds_iff.1 (h1.and h3)
  set Jh : E → E →L[ℝ] E := fun y =>
    (chartD I p (φ.symm y)).comp ((jAt J (φ.symm y)).comp (chartDi I p y)) with hJh
  have hsm : ContDiffOn ℝ ∞ Jh O := by
    rw [contDiffOn_clm_apply]
    intro u y hy
    set Y : ∀ x : M, TangentSpace I x := fun x => f x •
      (show E from mfderiv 𝓘(ℝ, E) I φ.symm (φ x) u) with hY
    have hJY := J.smooth Y (smooth_localField I p u f)
    set S := (chartAt F p).source with hSdef
    have hS : IsOpen S := (chartAt F p).open_source
    have hch : ContMDiffOn I 𝓘(ℝ, E) ∞ φ S := contMDiffOn_extChartAt
    have hT := hch.contMDiffOn_tangentMapWithin (m := ∞) (by exact le_rfl) hS.uniqueMDiffOn
    have hopen : IsOpen (Bundle.TotalSpace.proj ⁻¹' S : Set (TangentBundle I M)) :=
      hS.preimage (FiberBundle.continuous_proj E (TangentSpace I))
    have key : ∀ y' ∈ O, ContDiffAt ℝ ∞ (fun y => (tangentMapWithin I 𝓘(ℝ, E) φ S
        (⟨φ.symm y, J.endo (φ.symm y) (Y (φ.symm y))⟩ : TangentBundle I M)).2) y' := by
      intro y' hy'
      have hyt : y' ∈ φ.target := (hO hy').2
      have hmem : φ.symm y' ∈ S := by
        have h := φ.map_target hyt
        rwa [extChartAt_source] at h
      have hsec : ContMDiffAt 𝓘(ℝ, E) I.tangent ∞
          (fun y => (⟨φ.symm y, J.endo (φ.symm y) (Y (φ.symm y))⟩ : TangentBundle I M)) y' :=
        (hJY (φ.symm y')).comp y' (contMDiffAt_chart_symm p hyt)
      have hcomp := (hT.contMDiffAt (hopen.mem_nhds
        (x := ⟨φ.symm y', J.endo (φ.symm y') (Y (φ.symm y'))⟩) hmem)).comp y' hsec
      have h2 := ((Bundle.contMDiffAt_totalSpace _ _).1 hcomp).2
      simp only [trivializationAt_model_space_apply] at h2
      exact contMDiffAt_iff_contDiffAt.1 h2
    refine ((key y hy).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hOo.mem_nhds hy] with y' hy'
    have hyt : y' ∈ φ.target := (hO hy').2
    have hmem : φ.symm y' ∈ S := by
      have h := φ.map_target hyt
      rwa [extChartAt_source] at h
    have hYu : (Y (φ.symm y') : E) = chartDi I p y' u := by
      show f (φ.symm y') • _ = _
      rw [(hO hy').1, one_smul, φ.right_inv hyt]
      rfl
    show chartD I p (φ.symm y') (jAt J (φ.symm y') (chartDi I p y' u)) =
      (mfderivWithin I 𝓘(ℝ, E) φ S (φ.symm y') (J.endo (φ.symm y') (Y (φ.symm y'))) : E)
    rw [mfderivWithin_of_isOpen hS hmem, ← hYu]
    rfl
  refine ⟨O, Jh, hOo, hpO, hsm, ?_⟩
  intro x hx _ u
  have hi : chartDi I p (φ x) (chartD I p x u) = u :=
    (chartEquiv I p hx).symm_apply_apply u
  show chartD I p (φ.symm (φ x)) (jAt J (φ.symm (φ x)) (chartDi I p (φ x) (chartD I p x u))) =
    chartD I p x (jAt J x u)
  rw [hi, φ.left_inv hx]

/-- Near `(t₀, 0)` the vertical derivative is invertible and both coefficients are smooth. -/
theorem local_coefficients [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    [T2Space M] [FiniteDimensional ℝ V]
    (σ : SymplecticStructure I M) (J : AlmostComplexStructure I M) (H : ℝ → M → ℝ)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry H))
    (e : ℝ → V → M) (ρ : ℝ) (hρ : 0 < ρ)
    (hs : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) I ∞ (Function.uncurry e) {p | ‖p.2‖ < ρ})
    (t0 : ℝ) (hfr : ∃ A : V ≃L[ℝ] E, (A : V →L[ℝ] E) = vertDeriv I (e t0) 0) :
    ∃ W : Set (ℝ × V), IsOpen W ∧ (t0, (0 : V)) ∈ W ∧ ∀ q ∈ W,
      ‖q.2‖ < ρ ∧ (∃ A : V ≃L[ℝ] E, (A : V →L[ℝ] E) = vertDeriv I (e q.1) q.2) ∧
        ContDiffAt ℝ ∞ (coefK J e) q ∧ ContDiffAt ℝ ∞ (coefR σ J H e) q := by
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  set p := e t0 0 with hp
  set φ := extChartAt I p with hφdef
  set N : Set (ℝ × V) := {q | ‖q.2‖ < ρ} ∩ Function.uncurry e ⁻¹' φ.source with hNdef
  have hNo : IsOpen N :=
    hs.continuousOn.isOpen_inter_preimage (isOpen_small ρ) (isOpen_extChartAt_source p)
  set eh := coordMap I e p with hehdef
  have hehat : ∀ q ∈ N, ContDiffAt ℝ ∞ eh q := fun q hq =>
    contDiffAt_coordMap e ρ hs p hq.1 hq.2
  have heh : ContDiffOn ℝ ∞ eh N := fun q hq => (hehat q hq).contDiffWithinAt
  have hdK : ContDiffOn ℝ ∞ (fderiv ℝ eh) N := heh.fderiv_of_isOpen hNo (by exact le_rfl)
  set Dz : ℝ × V → V →L[ℝ] E := fun q =>
    (fderiv ℝ eh q).comp (ContinuousLinearMap.inr ℝ ℝ V) with hDzdef
  have hDz : ContDiffOn ℝ ∞ Dz N := hdK.clm_comp contDiffOn_const
  set Dt : ℝ × V → E := fun q => fderiv ℝ eh q (1, 0) with hDtdef
  have hDt : ContDiffOn ℝ ∞ Dt N := hdK.clm_apply contDiffOn_const
  have hDzeq : ∀ q ∈ N, Dz q =
      (chartD I p (e q.1 q.2)).comp (vertDeriv I (e q.1) q.2) := by
    intro q hq
    apply ContinuousLinearMap.ext
    intro b
    have h := fderiv_coordMap e ρ hs p hq.1 hq.2 0 b
    rw [zero_smul, zero_add] at h
    exact h
  obtain ⟨O, Jh, hOo, hpO, hJs, hJp⟩ := exists_coordJ J p
  set W1 : Set (ℝ × V) := N ∩ eh ⁻¹' O with hW1
  have hW1o : IsOpen W1 := heh.continuousOn.isOpen_inter_preimage hNo hOo
  set W : Set (ℝ × V) := W1 ∩ Dz ⁻¹' range (fun A : V ≃L[ℝ] E => (A : V →L[ℝ] E)) with hWdef
  have hWo : IsOpen W :=
    (hDz.continuousOn.mono inter_subset_left).isOpen_inter_preimage hW1o
      ContinuousLinearEquiv.isOpen
  have h0N : ((t0, 0) : ℝ × V) ∈ N :=
    ⟨show ‖(0 : V)‖ < ρ by rw [norm_zero]; exact hρ, mem_extChartAt_source p⟩
  have h0W : ((t0, 0) : ℝ × V) ∈ W := by
    refine ⟨⟨h0N, hpO⟩, ?_⟩
    obtain ⟨A, hA⟩ := hfr
    refine ⟨A.trans (chartEquiv I p h0N.2), ?_⟩
    rw [hDzeq _ h0N]
    apply ContinuousLinearMap.ext
    intro b
    show chartD I p (e t0 0) (A b) = chartD I p (e t0 0) (vertDeriv I (e t0) 0 b)
    rw [← hA]
    rfl
  have hinv : ∀ q ∈ W, ∃ A : V ≃L[ℝ] E, (A : V →L[ℝ] E) = vertDeriv I (e q.1) q.2 := by
    rintro q ⟨⟨hqN, -⟩, B, hB⟩
    refine ⟨B.trans (chartEquiv I p hqN.2).symm, ?_⟩
    apply ContinuousLinearMap.ext
    intro b
    have h : B b = chartEquiv I p hqN.2 (vertDeriv I (e q.1) q.2 b) := by
      have h' := DFunLike.congr_fun (hB.trans (hDzeq q hqN)) b
      exact h'
    show (chartEquiv I p hqN.2).symm (B b) = _
    rw [h]
    exact (chartEquiv I p hqN.2).symm_apply_apply _
  refine ⟨W, hWo, h0W, fun q hq => ?_⟩
  have hqN : q ∈ N := hq.1.1
  have hformula : ∀ q' ∈ W,
      coefK J e q' = (Dz q').inverse.comp ((Jh (eh q')).comp (Dz q')) ∧
      coefR σ J H e q' =
        (Dz q').inverse (Jh (eh q') (Dt q' - fieldCoord σ H p q'.1 (eh q'))) := by
    intro q' hq'
    have hq'N : q' ∈ N := hq'.1.1
    have hO : eh q' ∈ O := hq'.1.2
    obtain ⟨A, hA⟩ := hinv q' hq'
    set x := e q'.1 q'.2 with hxdef
    have hx : x ∈ φ.source := hq'N.2
    set C := chartEquiv I p hx with hC
    have hB : ((A.trans C : V ≃L[ℝ] E) : V →L[ℝ] E) = Dz q' := by
      rw [hDzeq q' hq'N]
      apply ContinuousLinearMap.ext
      intro b
      show chartD I p x (A b) = chartD I p x (vertDeriv I (e q'.1) q'.2 b)
      rw [← hA]
      rfl
    have hJ : ∀ w : E, Jh (eh q') (C w) = C (jAt J x w) := fun w => hJp x hx hO w
    have hsymm : ∀ w : E, (A.trans C).symm (C w) = A.symm w := by
      intro w
      show A.symm (C.symm (C w)) = A.symm w
      rw [C.symm_apply_apply]
    constructor
    · apply ContinuousLinearMap.ext
      intro v
      unfold coefK
      rw [← hA, ← hB, ContinuousLinearMap.inverse_equiv, ContinuousLinearMap.inverse_equiv]
      show A.symm (jAt J x (A v)) = (A.trans C).symm (Jh (eh q') (C (A v)))
      rw [hJ, hsymm]
    · have hDtq : Dt q' = C (curveVel I (fun s => e s q'.2) q'.1) := by
        have h := fderiv_coordMap e ρ hs p hq'N.1 hq'N.2 1 0
        rw [one_smul, map_zero, add_zero] at h
        exact h
      have hXq : fieldCoord σ H p q'.1 (eh q') = C (hamField σ H q'.1 x) :=
        fieldCoord_eq σ H p (fun s => hH.comp (contMDiff_const.prod_mk contMDiff_id)) q'.1 hx
      unfold coefR
      rw [← hA, ← hB, ContinuousLinearMap.inverse_equiv, ContinuousLinearMap.inverse_equiv,
        hDtq, hXq, ← map_sub C]
      show A.symm (jAt J x (curveVel I (fun s => e s q'.2) q'.1 - hamField σ H q'.1 x)) =
        (A.trans C).symm (Jh (eh q')
          (C (curveVel I (fun s => e s q'.2) q'.1 - hamField σ H q'.1 x)))
      rw [hJ, hsymm]
  have hDzat : ContDiffAt ℝ ∞ Dz q := hDz.contDiffAt (hNo.mem_nhds hqN)
  have hDtat : ContDiffAt ℝ ∞ Dt q := hDt.contDiffAt (hNo.mem_nhds hqN)
  have hXat : ContDiffAt ℝ ∞ (fun q' => fieldCoord σ H p q'.1 (eh q')) q := by
    have h := contDiffAt_fieldCoord σ H p hH q.1 (z := eh q) (φ.map_source hqN.2)
    exact h.comp q (contDiffAt_fst.prod (hehat q hqN))
  have hJat : ContDiffAt ℝ ∞ (fun q' => Jh (eh q')) q :=
    (hJs.contDiffAt (hOo.mem_nhds hq.1.2)).comp q (hehat q hqN)
  have hinvat : ContDiffAt ℝ ∞ (fun q' => (Dz q').inverse) q := by
    obtain ⟨B, hB⟩ := hq.2
    have h : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (V →L[ℝ] E) → E →L[ℝ] V) (Dz q) := by
      rw [← hB]
      exact contDiffAt_map_inverse B
    exact h.comp q hDzat
  refine ⟨hqN.1, hinv q hq, ?_, ?_⟩
  · refine (hinvat.clm_comp (hJat.clm_comp hDzat)).congr_of_eventuallyEq ?_
    filter_upwards [hWo.mem_nhds hq] with q' hq'
    exact (hformula q' hq').1
  · refine (hinvat.clm_apply (hJat.clm_apply (hDtat.sub hXat))).congr_of_eventuallyEq ?_
    filter_upwards [hWo.mem_nhds hq] with q' hq'
    exact (hformula q' hq').2

/-- Derivative of a map of the plane, as a vector of the model space. -/
def planeDeriv (I : ModelWithCorners ℝ E F) (u : PlaneCoord → M) (x v : PlaneCoord) : E :=
  mfderiv 𝓘(ℝ, PlaneCoord) I u x v

/-- The derivative of the cylinder `u(x) = e(x₀, ξ(x))`. -/
theorem mfderiv_cylinder [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    (e : ℝ → V → M) (ρ : ℝ)
    (hs : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) I ∞ (Function.uncurry e) {p | ‖p.2‖ < ρ})
    (ξ : PlaneCoord → V) (x : PlaneCoord) (hz : ‖ξ x‖ < ρ) (hξ : ContDiffAt ℝ ∞ ξ x)
    (v : PlaneCoord) :
    planeDeriv I (fun y => e (y 0) (ξ y)) x v =
      v 0 • curveVel I (fun s => e s (ξ x)) (x 0) +
        vertDeriv I (e (x 0)) (ξ x) (fderiv ℝ ξ x v) := by
  set q : ℝ × V := (x 0, ξ x) with hqdef
  set p := e (x 0) (ξ x) with hp
  set u : PlaneCoord → M := fun y => e (y 0) (ξ y) with hudef
  set g : PlaneCoord → ℝ × V := fun y => (y 0, ξ y) with hgdef
  have hq : ‖q.2‖ < ρ := hz
  have hxc : u x ∈ (extChartAt I p).source := mem_extChartAt_source _
  have h0 : HasFDerivAt (fun y : PlaneCoord => y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hg : ContDiffAt ℝ ∞ g x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt).prod hξ
  have hgm : ContMDiffAt 𝓘(ℝ, PlaneCoord) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) ∞ g x := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contMDiffAt_iff_contDiffAt.2 hg
  have hu : ContMDiffAt 𝓘(ℝ, PlaneCoord) I ∞ u x :=
    (contMDiffAt_family e ρ hs (q := q) hq).comp x hgm
  have h1 := mfderiv_comp x (mdifferentiableAt_chart p hxc) (hu.mdifferentiableAt (by norm_num))
  rw [mfderiv_eq_fderiv] at h1
  have hg' : HasFDerivAt g ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).prod (fderiv ℝ ξ x)) x :=
    h0.prod (hξ.differentiableAt (by norm_num)).hasFDerivAt
  have h2 : fderiv ℝ (extChartAt I p ∘ u) x = (fderiv ℝ (coordMap I e p) q).comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).prod (fderiv ℝ ξ x)) :=
    (((contDiffAt_coordMap e ρ hs p hq hxc).differentiableAt
      (by norm_num)).hasFDerivAt.comp x hg').fderiv
  have h3 : fderiv ℝ (extChartAt I p ∘ u) x v =
      chartD I p (u x) (mfderiv 𝓘(ℝ, PlaneCoord) I u x v) := DFunLike.congr_fun h1 v
  rw [h2] at h3
  have h4 := fderiv_coordMap e ρ hs p hq hxc (v 0) (fderiv ℝ ξ x v)
  have h5 := h4.symm.trans h3
  exact ((chartEquiv I p hxc).injective h5).symm

/-- **Exponential coordinates for the Floer equation** (Pardon, proof of C.11.1). -/
theorem cylinderCoordinates {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] (I : ModelWithCorners ℝ E F) (hI : Set.range I = Set.univ)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [T2Space M] [SecondCountableTopology M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ}
    {γ : ℝ → M} (G : OrbitFrame σ J H γ V)
    (e : ℝ → V → M) (ρ : ℝ) (he : G.IsExpChart e ρ) :
    ∃ (δ : ℝ) (K : ℝ × V → V →L[ℝ] V) (R : ℝ × V → V),
    0 < δ ∧ δ ≤ ρ ∧
    (ContDiffOn ℝ ∞ K {p : ℝ × V | ‖p.2‖ < δ} ∧
    ContDiffOn ℝ ∞ R {p : ℝ × V | ‖p.2‖ < δ} ∧
    (∀ t z, ‖z‖ < δ → K (t+1,z) = K (t,z)) ∧
    (∀ t z, ‖z‖ < δ → R (t+1,z) = R (t,z)) ∧
    (∀ t z, ‖z‖ < δ → ∀ v, K (t,z) (K (t,z) v) = -v) ∧
    (∀ t, R (t,0) = 0)) ∧
    ∀ (r : CylinderRegion) (ξ : PlaneCoord → V),
      SmallFloerCylinder σ J H e r δ ξ →
      ∀ x ∈ interior (cylinderDomain r),
      fderiv ℝ ξ x (planeDir 1) +
        K (x 0, ξ x) (fderiv ℝ ξ x (planeDir 0)) + R (x 0, ξ x) = 0 := by
  haveI : I.Boundaryless := ⟨hI⟩
  haveI := σ.manifold
  haveI := σ.finite
  obtain ⟨hρ, hper, hs, hat⟩ := he
  have hfr : ∀ t, ∃ A : V ≃L[ℝ] E, (A : V →L[ℝ] E) = vertDeriv I (e t) 0 := by
    intro t
    refine ⟨(show V ≃L[ℝ] E from G.frame t), ?_⟩
    apply ContinuousLinearMap.ext
    intro v
    have h := congrArg (fun w : TangentBundle I M => (show E from w.2)) ((hat t).2.2 v)
    exact h.symm
  have hshift : ∀ (n : ℤ) (s : ℝ), e (s + n) = e s := by
    intro n s
    have h := (hper.int_mul n) s
    rwa [mul_one] at h
  have hHshift : ∀ (n : ℤ) (s : ℝ), H (s + n) = H s := by
    intro n s
    have h := (G.hPeriodic.int_mul n) s
    rwa [mul_one] at h
  have hvel : ∀ (n : ℤ) (t : ℝ) (z : V), ‖z‖ < ρ →
      curveVel I (fun s => e s z) (t + n) = curveVel I (fun s => e s z) t := by
    intro n t z hz
    have hf := mdifferentiableAt_time e ρ hs (t := t + n) hz
    have hadd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s + n) t :=
      (differentiableAt_id.add_const (n : ℝ)).mdifferentiableAt
    have hcomp := mfderiv_comp t hf hadd
    have heq : (fun s => e s z) ∘ (fun s : ℝ => s + n) = fun s => e s z :=
      funext fun s => congrFun (hshift n s) z
    have hd : fderiv ℝ (fun s : ℝ => s + n) t = ContinuousLinearMap.id ℝ ℝ := by
      rw [fderiv_add_const, fderiv_id']
    rw [heq, mfderiv_eq_fderiv (f := fun s : ℝ => s + n), hd] at hcomp
    exact (DFunLike.congr_fun hcomp (1 : ℝ)).symm
  have hKshift : ∀ (n : ℤ) (t : ℝ) (z : V), coefK J e (t + n, z) = coefK J e (t, z) := by
    intro n t z
    unfold coefK
    simp only [hshift n t]
  have hRshift : ∀ (n : ℤ) (t : ℝ) (z : V), ‖z‖ < ρ →
      coefR σ J H e (t + n, z) = coefR σ J H e (t, z) := by
    intro n t z hz
    have hX : hamField σ H (t + n) (e t z) = hamField σ H t (e t z) := by
      unfold hamField
      rw [hHshift n t]
    unfold coefR
    simp only [hvel n t z hz, hshift n t, hX]
  let P : ℝ → V → Prop := fun t z =>
    ‖z‖ < ρ ∧ (∃ A : V ≃L[ℝ] E, (A : V →L[ℝ] E) = vertDeriv I (e t) z) ∧
      ContDiffAt ℝ ∞ (coefK J e) (t, z) ∧ ContDiffAt ℝ ∞ (coefR σ J H e) (t, z)
  have hloc : ∀ t0, ∀ᶠ zt : V × ℝ in 𝓝 ((0 : V), t0), P zt.2 zt.1 := by
    intro t0
    obtain ⟨W, hWo, hW0, hW⟩ :=
      local_coefficients σ J H G.hSmooth e ρ hρ hs t0 (hfr t0)
    have hc : Continuous (fun zt : V × ℝ => (zt.2, zt.1)) := continuous_snd.prod_mk continuous_fst
    filter_upwards [(hWo.preimage hc).mem_nhds (x := ((0 : V), t0)) hW0] with zt hzt
    exact hW _ hzt
  have hev : ∀ᶠ z in 𝓝 (0 : V), ∀ t ∈ Icc (0 : ℝ) 1, P t z :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually
      (x₀ := (0 : V)) (P := fun z t => P t z) fun t _ => hloc t
  obtain ⟨δ0, hδ0, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set δ := min δ0 ρ with hδ
  have hδρ : δ ≤ ρ := min_le_right _ _
  have hP : ∀ t z, ‖z‖ < δ → P (Int.fract t) z := fun t z hz =>
    hball (by rw [dist_zero_right]; exact hz.trans_le (min_le_left _ _)) _
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hfract : ∀ t : ℝ, Int.fract t + (⌊t⌋ : ℝ) = t := fun t => Int.fract_add_floor t
  have hfr' : ∀ t : ℝ, t - (⌊t⌋ : ℝ) = Int.fract t := fun t => Int.self_sub_floor t
  have hinv : ∀ t z, ‖z‖ < δ → ∃ A : V ≃L[ℝ] E, (A : V →L[ℝ] E) = vertDeriv I (e t) z := by
    intro t z hz
    have h := (hP t z hz).2.1
    have he' : e t = e (Int.fract t) := by
      have h' := hshift ⌊t⌋ (Int.fract t)
      rwa [hfract] at h'
    rwa [he']
  have hsub : ∀ (n : ℤ) (q : ℝ × V), ContDiffAt ℝ ∞ (fun q : ℝ × V => (q.1 - (n : ℝ), q.2)) q :=
    fun n q => (contDiffAt_fst.sub contDiffAt_const).prod contDiffAt_snd
  have hKat : ∀ t z, ‖z‖ < δ → ContDiffAt ℝ ∞ (coefK J e) (t, z) := by
    intro t z hz
    have h := (hP t z hz).2.2.1
    rw [← hfr' t] at h
    have h' := h.comp (t, z) (hsub ⌊t⌋ (t, z))
    refine h'.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    have hq := hKshift ⌊t⌋ (q.1 - ⌊t⌋) q.2
    rw [sub_add_cancel] at hq
    exact hq
  have hRat : ∀ t z, ‖z‖ < δ → ContDiffAt ℝ ∞ (coefR σ J H e) (t, z) := by
    intro t z hz
    have h := (hP t z hz).2.2.2
    rw [← hfr' t] at h
    have h' := h.comp (t, z) (hsub ⌊t⌋ (t, z))
    refine h'.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_small ρ).mem_nhds (x := (t, z))
      (show ‖z‖ < ρ from hz.trans_le hδρ)] with q hq
    have hq' := hRshift ⌊t⌋ (q.1 - ⌊t⌋) q.2 hq
    rw [sub_add_cancel] at hq'
    exact hq'
  refine ⟨δ, coefK J e, coefR σ J H e, lt_min hδ0 hρ, hδρ, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro q hq
    exact (hKat q.1 q.2 hq).contDiffWithinAt
  · intro q hq
    exact (hRat q.1 q.2 hq).contDiffWithinAt
  · intro t z _
    have h := hKshift 1 t z
    rwa [Int.cast_one] at h
  · intro t z hz
    have h := hRshift 1 t z (hz.trans_le hδρ)
    rwa [Int.cast_one] at h
  · intro t z hz v
    obtain ⟨A, hA⟩ := hinv t z hz
    unfold coefK
    rw [← hA, ContinuousLinearMap.inverse_equiv]
    show A.symm (jAt J (e t z) (A (A.symm (jAt J (e t z) (A v))))) = -v
    have hsq : jAt J (e t z) (jAt J (e t z) (A v)) = -(A v) := J.sq (e t z) (A v)
    rw [A.apply_symm_apply, hsq, map_neg, A.symm_apply_apply]
  · intro t
    have hf : (fun s => e s 0) = fun r => G.flow r (γ 0) :=
      funext fun s => ((hat s).1).trans (G.trajectory s).symm
    have hx : G.flow t (γ 0) = e t 0 := (G.trajectory t).trans ((hat t).1).symm
    have hv : curveVel I (fun s => e s 0) t = hamField σ H t (e t 0) := by
      have h1 : curveVel I (fun s => e s 0) t = curveVel I (fun r => G.flow r (γ 0)) t := by
        rw [hf]
      have h2 : curveVel I (fun r => G.flow r (γ 0)) t = hamField σ H t (G.flow t (γ 0)) :=
        G.ode t (γ 0) (G.along t)
      rw [h1, h2, hx]
    unfold coefR
    show (vertDeriv I (e t) 0).inverse (jAt J (e t 0)
      (curveVel I (fun s => e s 0) t - hamField σ H t (e t 0))) = 0
    rw [hv, sub_self, map_zero, map_zero]
  · intro r ξ hcyl x hx
    obtain ⟨-, hsm, hbd, heq⟩ := hcyl
    have hz : ‖ξ x‖ < δ := (hbd x (interior_subset hx)).2
    have hzρ : ‖ξ x‖ < ρ := hz.trans_le hδρ
    have hξ : ContDiffAt ℝ ∞ ξ x := hsm.contDiffAt (isOpen_interior.mem_nhds hx)
    have hdu := mfderiv_cylinder (I := I) e ρ hs ξ x hzρ hξ
    have h' : planeDeriv I (fun y => e (y 0) (ξ y)) x (planeDir 1) +
        jAt J (e (x 0) (ξ x))
          (planeDeriv I (fun y => e (y 0) (ξ y)) x (planeDir 0) -
            hamField σ H (x 0) (e (x 0) (ξ x))) = 0 := heq x hx
    rw [hdu, hdu] at h'
    have p00 : (planeDir 0) 0 = 1 := by simp [planeDir]
    have p10 : (planeDir 1) 0 = 0 := by simp [planeDir]
    rw [p00, p10, one_smul, zero_smul, zero_add] at h'
    obtain ⟨A, hA⟩ := hinv (x 0) (ξ x) hz
    have hk : ∀ w : V, A (coefK J e (x 0, ξ x) w) = jAt J (e (x 0) (ξ x)) (A w) := by
      intro w
      unfold coefK
      rw [← hA, ContinuousLinearMap.inverse_equiv]
      exact A.apply_symm_apply _
    have hr : A (coefR σ J H e (x 0, ξ x)) = jAt J (e (x 0) (ξ x))
        (curveVel I (fun s => e s (ξ x)) (x 0) - hamField σ H (x 0) (e (x 0) (ξ x))) := by
      unfold coefR
      rw [← hA, ContinuousLinearMap.inverse_equiv]
      exact A.apply_symm_apply _
    have hL : ∀ w : V, vertDeriv I (e (x 0)) (ξ x) w = A w := by
      intro w
      rw [← hA]
      rfl
    rw [hL, hL] at h'
    apply A.injective
    rw [map_add, map_add, map_zero, hk, hr, add_assoc, ← map_add]
    have habel : A (fderiv ℝ ξ x (planeDir 0)) +
        (curveVel I (fun s => e s (ξ x)) (x 0) - hamField σ H (x 0) (e (x 0) (ξ x))) =
        curveVel I (fun s => e s (ξ x)) (x 0) + A (fderiv ℝ ξ x (planeDir 0)) -
          hamField σ H (x 0) (e (x 0) (ξ x)) := by
      abel
    rw [habel]
    exact h'

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
