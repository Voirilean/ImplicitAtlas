import ImplicitAtlas.Specs.Full.MC.SmallHamiltonian
import ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.Proof
import VirtualFundamentalClass.Impl.Transversality.EuclideanSard
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Morse functions with distinct critical values on closed manifolds

Weber, arXiv:math/0411465, Theorem 2.4; Milnor, *Morse theory*, §6.  A closed manifold is
immersed into a Euclidean space by finitely many cut off charts.  The linear functionals whose
composite with the immersion is Morse on a given compact chart piece form an open dense set, by
compactness and Sard's theorem.  Small locally constant bumps at the finitely many critical points
then separate the critical values.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace ImplicitAtlas.Impl.Full.MC.MorseFunctionExistence

open ImplicitAtlas.Full ImplicitAtlas.Full.MC VFC

attribute [local instance 2000] ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.t2_normed

/-! ### Conditions quantified over a compact set -/

theorem isOpen_forall_compact {P Z : Type*} [TopologicalSpace P] [TopologicalSpace Z] {C : Set Z}
    (hC : IsCompact C) (Q : P → Z → Prop) (hQ : IsOpen {q : P × C | Q q.1 q.2}) :
    IsOpen {p | ∀ z ∈ C, Q p z} := by
  haveI := isCompact_iff_compactSpace.mp hC
  have h : {p | ∀ z ∈ C, Q p z} = (Prod.fst '' {q : P × C | Q q.1 q.2}ᶜ)ᶜ := by
    ext p
    constructor
    · rintro hp ⟨⟨a, ⟨z, hz⟩⟩, hn, rfl⟩
      exact hn (hp z hz)
    · intro hp z hz
      by_contra hn
      exact hp ⟨(p, ⟨z, hz⟩), hn, rfl⟩
  rw [h]
  exact (isClosedMap_fst_of_compactSpace _ hQ.isClosed_compl).isOpen_compl

/-! ### Height functions of a map into a normed space -/

section Height

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Functionals `ℓ` for which `ℓ ∘ F` has only nondegenerate critical points on `C`. -/
def good (F : Rn d → V) (C : Set (Rn d)) : Set (V →L[ℝ] ℝ) :=
  {ℓ | ∀ z ∈ C, ℓ.comp (fderiv ℝ F z) = 0 → Function.Injective
    ((ContinuousLinearMap.compL ℝ (Rn d) V ℝ ℓ).comp (fderiv ℝ (fderiv ℝ F) z))}

theorem fderiv_comp_clm (ℓ : V →L[ℝ] ℝ) {F : Rn d → V} {Ω : Set (Rn d)} (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ ∞ F Ω) {z : Rn d} (hz : z ∈ Ω) :
    fderiv ℝ (ℓ ∘ F) z = ℓ.comp (fderiv ℝ F z) :=
  (ℓ.hasFDerivAt.comp z ((hF.contDiffAt (hΩ.mem_nhds hz)).differentiableAt
    (by exact_mod_cast le_top)).hasFDerivAt).fderiv

theorem fderiv_fderiv_comp_clm (ℓ : V →L[ℝ] ℝ) {F : Rn d → V} {Ω : Set (Rn d)} (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ ∞ F Ω) {z : Rn d} (hz : z ∈ Ω) :
    fderiv ℝ (fderiv ℝ (ℓ ∘ F)) z =
      (ContinuousLinearMap.compL ℝ (Rn d) V ℝ ℓ).comp (fderiv ℝ (fderiv ℝ F) z) := by
  have e : fderiv ℝ (ℓ ∘ F) =ᶠ[𝓝 z]
      fun y => ContinuousLinearMap.compL ℝ (Rn d) V ℝ ℓ (fderiv ℝ F y) := by
    filter_upwards [hΩ.mem_nhds hz] with y hy
    exact fderiv_comp_clm ℓ hΩ hF hy
  rw [e.fderiv_eq]
  have hF' : ContDiffOn ℝ ∞ (fderiv ℝ F) Ω := hF.fderiv_of_isOpen hΩ (by exact_mod_cast le_top)
  have hd : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF'.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by exact_mod_cast le_top)
  exact ((ContinuousLinearMap.compL ℝ (Rn d) V ℝ ℓ).hasFDerivAt.comp z hd.hasFDerivAt).fderiv

theorem isOpen_good [FiniteDimensional ℝ V] {F : Rn d → V} {Ω C : Set (Rn d)} (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ ∞ F Ω) (hC : IsCompact C) (hCΩ : C ⊆ Ω) : IsOpen (good F C) := by
  have hF' : ContDiffOn ℝ ∞ (fderiv ℝ F) Ω := hF.fderiv_of_isOpen hΩ (by exact_mod_cast le_top)
  have h1 : ContinuousOn (fderiv ℝ F) Ω := hF'.continuousOn
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ F)) Ω :=
    hF'.continuousOn_fderiv_of_isOpen hΩ (by exact_mod_cast le_top)
  refine isOpen_forall_compact hC _ ?_
  have c1 : Continuous fun q : (V →L[ℝ] ℝ) × C => fderiv ℝ F q.2 :=
    (continuousOn_iff_continuous_restrict.mp (h1.mono hCΩ)).comp continuous_snd
  have c2 : Continuous fun q : (V →L[ℝ] ℝ) × C => fderiv ℝ (fderiv ℝ F) q.2 :=
    (continuousOn_iff_continuous_restrict.mp (h2.mono hCΩ)).comp continuous_snd
  have d1 : Continuous fun q : (V →L[ℝ] ℝ) × C => q.1.comp (fderiv ℝ F q.2) :=
    continuous_fst.clm_comp c1
  have d2 : Continuous fun q : (V →L[ℝ] ℝ) × C =>
      (ContinuousLinearMap.compL ℝ (Rn d) V ℝ q.1).comp (fderiv ℝ (fderiv ℝ F) q.2) :=
    ((ContinuousLinearMap.compL ℝ (Rn d) V ℝ).continuous.comp continuous_fst).clm_comp c2
  have e : {q : (V →L[ℝ] ℝ) × C | q.1.comp (fderiv ℝ F q.2) = 0 → Function.Injective
        ((ContinuousLinearMap.compL ℝ (Rn d) V ℝ q.1).comp (fderiv ℝ (fderiv ℝ F) q.2))} =
      {q | q.1.comp (fderiv ℝ F q.2) ≠ 0} ∪
        (fun q : (V →L[ℝ] ℝ) × C => (ContinuousLinearMap.compL ℝ (Rn d) V ℝ q.1).comp
          (fderiv ℝ (fderiv ℝ F) q.2)) ⁻¹' {L | Function.Injective L} := by
    ext q
    exact imp_iff_not_or
  rw [e]
  exact (isOpen_ne_fun d1 continuous_const).union (ContinuousLinearMap.isOpen_injective.preimage d2)

theorem dense_good {F : Rn d → V} {Ω C : Set (Rn d)} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    (hCΩ : C ⊆ Ω) (π : V →L[ℝ] Rn d) (hπ : ∀ z ∈ Ω, π (F z) = z) : Dense (good F C) := by
  have hfin : Module.finrank ℝ (Rn d →L[ℝ] ℝ) = Module.finrank ℝ (Rn d) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Rn d) (F' := ℝ)).finrank_eq]
    exact Subspace.dual_finrank_eq
  obtain ⟨T⟩ : Nonempty ((Rn d →L[ℝ] ℝ) ≃L[ℝ] Rn d) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq hfin⟩
  rw [Metric.dense_iff]
  intro ℓ0 r hr
  let h : Rn d → ℝ := ℓ0 ∘ F
  let G : Rn d → Rn d := fun z => T (fderiv ℝ h z)
  have hhs : ContDiffOn ℝ ∞ h Ω := ℓ0.contDiff.comp_contDiffOn hF
  have hh' : ContDiffOn ℝ ∞ (fderiv ℝ h) Ω := hhs.fderiv_of_isOpen hΩ (by exact_mod_cast le_top)
  have hGs : ContDiffOn ℝ ∞ G Ω := T.toContinuousLinearMap.contDiff.comp_contDiffOn hh'
  have hnull := volume_critical_values_eq_zero Ω G hΩ hGs
  set N := G '' {y | y ∈ Ω ∧ ¬ Function.Surjective (fderiv ℝ G y)} with hN
  have hdense : Dense {y | y ∉ N} :=
    MeasureTheory.Measure.dense_of_ae (measure_zero_iff_ae_nmem.mp hnull)
  set a := ‖T.symm.toContinuousLinearMap‖ * ‖π‖ with ha
  have ha0 : 0 ≤ a := by positivity
  have hδ : 0 < r / (a + 1) := div_pos hr (by linarith)
  obtain ⟨y, hyN, hy⟩ := hdense.exists_dist_lt (0 : Rn d) hδ
  have hy' : ‖y‖ < r / (a + 1) := by simpa using hy
  let β : Rn d →L[ℝ] ℝ := T.symm (-y)
  let ℓ : V →L[ℝ] ℝ := ℓ0 + β.comp π
  refine ⟨ℓ, ?_, ?_⟩
  · rw [mem_ball_iff_norm]
    have e : ℓ - ℓ0 = β.comp π := add_sub_cancel_left _ _
    have hβ : ‖β‖ ≤ ‖T.symm.toContinuousLinearMap‖ * ‖y‖ := by
      have := T.symm.toContinuousLinearMap.le_opNorm (-y)
      rwa [norm_neg] at this
    calc ‖ℓ - ℓ0‖ = ‖β.comp π‖ := by rw [e]
      _ ≤ ‖β‖ * ‖π‖ := β.opNorm_comp_le π
      _ ≤ (‖T.symm.toContinuousLinearMap‖ * ‖y‖) * ‖π‖ :=
          mul_le_mul_of_nonneg_right hβ (norm_nonneg _)
      _ = a * ‖y‖ := by rw [ha]; ring
      _ ≤ a * (r / (a + 1)) := mul_le_mul_of_nonneg_left hy'.le ha0
      _ < (a + 1) * (r / (a + 1)) := mul_lt_mul_of_pos_right (by linarith) hδ
      _ = r := by field_simp
  · intro z hz hcrit
    have hzΩ := hCΩ hz
    have heq : ∀ x ∈ Ω, (ℓ ∘ F) =ᶠ[𝓝 x] fun w => h w + β w := by
      intro x hx
      filter_upwards [hΩ.mem_nhds hx] with w hw
      change ℓ0 (F w) + β (π (F w)) = ℓ0 (F w) + β w
      rw [hπ w hw]
    have hd1 : ∀ x ∈ Ω, fderiv ℝ (ℓ ∘ F) x = fderiv ℝ h x + β := by
      intro x hx
      rw [(heq x hx).fderiv_eq]
      exact (((hhs.contDiffAt (hΩ.mem_nhds hx)).differentiableAt
        (by exact_mod_cast le_top)).hasFDerivAt.add β.hasFDerivAt).fderiv
    have hd2 : fderiv ℝ (fderiv ℝ (ℓ ∘ F)) z = fderiv ℝ (fderiv ℝ h) z := by
      have e : fderiv ℝ (ℓ ∘ F) =ᶠ[𝓝 z] fun x => fderiv ℝ h x + β := by
        filter_upwards [hΩ.mem_nhds hzΩ] with x hx
        exact hd1 x hx
      rw [e.fderiv_eq, fderiv_add_const]
    rw [← fderiv_comp_clm ℓ hΩ hF hzΩ, hd1 z hzΩ] at hcrit
    rw [← fderiv_fderiv_comp_clm ℓ hΩ hF hzΩ, hd2]
    by_contra hni
    apply hyN
    refine ⟨z, ⟨hzΩ, fun hs => hni ?_⟩, ?_⟩
    · have hdh : DifferentiableAt ℝ (fderiv ℝ h) z :=
        (hh'.contDiffAt (hΩ.mem_nhds hzΩ)).differentiableAt (by exact_mod_cast le_top)
      have hG' : fderiv ℝ G z = T.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ h) z) :=
        (T.toContinuousLinearMap.hasFDerivAt.comp z hdh.hasFDerivAt).fderiv
      have hs' : Function.Surjective (fderiv ℝ (fderiv ℝ h) z) := by
        intro φ
        obtain ⟨v, hv⟩ := hs (T φ)
        rw [hG'] at hv
        exact ⟨v, T.injective hv⟩
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin.symm
        (f := (fderiv ℝ (fderiv ℝ h) z).toLinearMap)).mpr hs'
    · change T (fderiv ℝ h z) = y
      have e : fderiv ℝ h z = -β := eq_neg_of_add_eq_zero_left hcrit
      rw [e, map_neg]
      change -(T (T.symm (-y))) = y
      rw [T.apply_symm_apply, neg_neg]

end Height

/-! ### Charts in Euclidean coordinates -/

section Chart

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℝ] Rn d)

/-- The chart at `c` in Euclidean coordinates. -/
def coord (c x : X) : Rn d := e (chartAt E c x)

/-- The inverse of `coord`. -/
def param (c : X) (z : Rn d) : X := (chartAt E c).symm (e.symm z)

/-- The domain of `param`. -/
def dom (c : X) : Set (Rn d) := e.symm ⁻¹' (chartAt E c).target

theorem isOpen_dom (c : X) : IsOpen (dom e c) :=
  (chartAt E c).open_target.preimage e.symm.continuous

theorem coord_mem_dom {c x : X} (h : x ∈ (chartAt E c).source) : coord e c x ∈ dom e c := by
  change e.symm (e (chartAt E c x)) ∈ (chartAt E c).target
  rw [e.symm_apply_apply]
  exact (chartAt E c).map_source h

theorem param_coord {c x : X} (h : x ∈ (chartAt E c).source) : param e c (coord e c x) = x := by
  unfold param coord
  rw [e.symm_apply_apply]
  exact (chartAt E c).left_inv h

theorem coord_param {c : X} {z : Rn d} (h : z ∈ dom e c) : coord e c (param e c z) = z := by
  unfold param coord
  rw [(chartAt E c).right_inv h, e.apply_symm_apply]

theorem continuousOn_param (c : X) : ContinuousOn (param e c) (dom e c) :=
  (chartAt E c).continuousOn_symm.comp e.symm.continuous.continuousOn (fun _ h => h)

variable [IsManifold 𝓘(ℝ, E) ∞ X]

theorem contDiffOn_rep {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {u : X → G}
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, G) ∞ u) (c : X) : ContDiffOn ℝ ∞ (u ∘ param e c) (dom e c) := by
  have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, G) ∞ (u ∘ (chartAt E c).symm) (chartAt E c).target :=
    hu.comp_contMDiffOn contMDiffOn_chart_symm
  exact (contMDiffOn_iff_contDiffOn.mp h1).comp e.symm.contDiff.contDiffOn (fun _ hz => hz)

/-- Change of chart for the first derivative, and for the second one at a critical point. -/
theorem chart_transfer {u : X → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ u) {c p : X}
    (hp : p ∈ (chartAt E c).source) :
    ∃ A : E →L[ℝ] Rn d, Function.Bijective A ∧
      fderiv ℝ (fun v : E => u ((chartAt E p).symm v)) (chartAt E p p) =
        (fderiv ℝ (u ∘ param e c) (coord e c p)).comp A ∧
      (fderiv ℝ (u ∘ param e c) (coord e c p) = 0 → ∀ v : E, hessian E u p v =
        (fderiv ℝ (fderiv ℝ (u ∘ param e c)) (coord e c p) (A v)).comp A) := by
  set y0 := chartAt E p p with hy0
  set z0 := coord e c p with hz0
  set w := u ∘ param e c with hw
  let τ : E → Rn d := fun v => coord e c ((chartAt E p).symm v)
  let σ : Rn d → E := fun z => chartAt E p (param e c z)
  set Oτ : Set E := (chartAt E p).target ∩ (chartAt E p).symm ⁻¹' (chartAt E c).source with hOτd
  set Oσ : Set (Rn d) := dom e c ∩ param e c ⁻¹' (chartAt E p).source with hOσd
  have hOτ : IsOpen Oτ := (chartAt E p).isOpen_inter_preimage_symm (chartAt E c).open_source
  have hOσ : IsOpen Oσ :=
    (continuousOn_param e c).isOpen_inter_preimage (isOpen_dom e c) (chartAt E p).open_source
  have hsymm : (chartAt E p).symm y0 = p := (chartAt E p).left_inv (mem_chart_source E p)
  have hy : y0 ∈ Oτ := by
    refine ⟨mem_chart_target E p, ?_⟩
    change (chartAt E p).symm y0 ∈ (chartAt E c).source
    rw [hsymm]
    exact hp
  have hτ0 : τ y0 = z0 := by
    change coord e c ((chartAt E p).symm y0) = z0
    rw [hsymm]
  have hz : z0 ∈ Oσ := by
    refine ⟨coord_mem_dom e hp, ?_⟩
    change param e c (coord e c p) ∈ (chartAt E p).source
    rw [param_coord e hp]
    exact mem_chart_source E p
  have hσ0 : σ z0 = y0 := by
    change chartAt E p (param e c (coord e c p)) = y0
    rw [param_coord e hp]
  have hτs : ContDiffOn ℝ ∞ τ Oτ := by
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E c ∘ (chartAt E p).symm) Oτ :=
      contMDiffOn_chart.comp (contMDiffOn_chart_symm.mono inter_subset_left) (fun _ h => h.2)
    exact e.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.mp h1)
  have hσs : ContDiffOn ℝ ∞ σ Oσ := by
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E p ∘ (chartAt E c).symm)
        ((chartAt E c).target ∩ (chartAt E c).symm ⁻¹' (chartAt E p).source) :=
      contMDiffOn_chart.comp (contMDiffOn_chart_symm.mono inter_subset_left) (fun _ h => h.2)
    exact (contMDiffOn_iff_contDiffOn.mp h1).comp e.symm.contDiff.contDiffOn (fun _ h => h)
  have hστ : ∀ v ∈ Oτ, σ (τ v) = v := by
    intro v hv
    change chartAt E p (param e c (coord e c ((chartAt E p).symm v))) = v
    rw [param_coord e hv.2]
    exact (chartAt E p).right_inv hv.1
  have hτσ : ∀ z ∈ Oσ, τ (σ z) = z := by
    intro z hz'
    change coord e c ((chartAt E p).symm (chartAt E p (param e c z))) = z
    rw [(chartAt E p).left_inv hz'.2]
    exact coord_param e hz'.1
  have dτ : ∀ v ∈ Oτ, HasFDerivAt τ (fderiv ℝ τ v) v := fun v hv =>
    ((hτs.contDiffAt (hOτ.mem_nhds hv)).differentiableAt (by exact_mod_cast le_top)).hasFDerivAt
  have dσ : HasFDerivAt σ (fderiv ℝ σ z0) z0 :=
    ((hσs.contDiffAt (hOσ.mem_nhds hz)).differentiableAt (by exact_mod_cast le_top)).hasFDerivAt
  set A := fderiv ℝ τ y0 with hA
  set B := fderiv ℝ σ z0 with hB
  have hBA : B.comp A = ContinuousLinearMap.id ℝ E := by
    have h1 : HasFDerivAt (σ ∘ τ) (B.comp A) y0 := by
      have h3 : HasFDerivAt σ B (τ y0) := by
        rw [hτ0]
        exact dσ
      exact h3.comp y0 (dτ y0 hy)
    have h2 : HasFDerivAt (σ ∘ τ) (ContinuousLinearMap.id ℝ E) y0 := by
      refine (hasFDerivAt_id y0).congr_of_eventuallyEq ?_
      filter_upwards [hOτ.mem_nhds hy] with v hv
      exact hστ v hv
    exact h1.unique h2
  have hAB : A.comp B = ContinuousLinearMap.id ℝ (Rn d) := by
    have h1 : HasFDerivAt (τ ∘ σ) (A.comp B) z0 := by
      have h3 : HasFDerivAt τ A (σ z0) := by
        rw [hσ0]
        exact dτ y0 hy
      exact h3.comp z0 dσ
    have h2 : HasFDerivAt (τ ∘ σ) (ContinuousLinearMap.id ℝ (Rn d)) z0 := by
      refine (hasFDerivAt_id z0).congr_of_eventuallyEq ?_
      filter_upwards [hOσ.mem_nhds hz] with z hz'
      exact hτσ z hz'
    exact h1.unique h2
  have hbij : Function.Bijective A := by
    refine ⟨fun a b h => ?_, fun z => ⟨B z, ?_⟩⟩
    · have := congrArg B h
      change (B.comp A) a = (B.comp A) b at this
      rwa [hBA] at this
    · change (A.comp B) z = z
      rw [hAB]
      rfl
  have hws : ContDiffOn ℝ ∞ w (dom e c) := contDiffOn_rep e hu c
  have dw : ∀ v ∈ Oτ, HasFDerivAt w (fderiv ℝ w (τ v)) (τ v) := fun v hv =>
    ((hws.contDiffAt ((isOpen_dom e c).mem_nhds (coord_mem_dom e hv.2))).differentiableAt
      (by exact_mod_cast le_top)).hasFDerivAt
  have hD : ∀ v ∈ Oτ, fderiv ℝ (fun v : E => u ((chartAt E p).symm v)) v =
      (fderiv ℝ w (τ v)).comp (fderiv ℝ τ v) := by
    intro v hv
    have h1 : (fun v : E => u ((chartAt E p).symm v)) =ᶠ[𝓝 v] w ∘ τ := by
      filter_upwards [hOτ.mem_nhds hv] with x hx
      change u ((chartAt E p).symm x) = u (param e c (coord e c ((chartAt E p).symm x)))
      rw [param_coord e hx.2]
    rw [h1.fderiv_eq]
    exact ((dw v hv).comp v (dτ v hv)).fderiv
  refine ⟨A, hbij, ?_, fun h0 v => ?_⟩
  · rw [hD y0 hy, hτ0]
  · have h1 : fderiv ℝ (fun v : E => u ((chartAt E p).symm v)) =ᶠ[𝓝 y0]
        fun v => (fderiv ℝ w (τ v)).comp (fderiv ℝ τ v) := by
      filter_upwards [hOτ.mem_nhds hy] with x hx
      exact hD x hx
    have hw' : ContDiffOn ℝ ∞ (fderiv ℝ w) (dom e c) :=
      hws.fderiv_of_isOpen (isOpen_dom e c) (by exact_mod_cast le_top)
    have dw' : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) z0) (τ y0) := by
      rw [hτ0]
      exact ((hw'.contDiffAt ((isOpen_dom e c).mem_nhds (coord_mem_dom e hp))).differentiableAt
        (by exact_mod_cast le_top)).hasFDerivAt
    have hc : HasFDerivAt (fun v => fderiv ℝ w (τ v)) ((fderiv ℝ (fderiv ℝ w) z0).comp A) y0 :=
      dw'.comp y0 (dτ y0 hy)
    have hτ' : ContDiffOn ℝ ∞ (fderiv ℝ τ) Oτ :=
      hτs.fderiv_of_isOpen hOτ (by exact_mod_cast le_top)
    have hdd : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) y0) y0 :=
      ((hτ'.contDiffAt (hOτ.mem_nhds hy)).differentiableAt
        (by exact_mod_cast le_top)).hasFDerivAt
    have h2 := (hc.clm_comp hdd).fderiv
    have h0' : fderiv ℝ w (τ y0) = 0 := by rw [hτ0]; exact h0
    unfold hessian
    rw [← hy0, h1.fderiv_eq, h2]
    ext t
    simp [h0', A]

end Chart

/-! ### Existence -/

set_option maxHeartbeats 4000000 in
theorem proved :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
      ∃ f : X → ℝ, IsMorse E f ∧ Set.InjOn f (criticalLocus E f) := by
  intro E _ _ X _ _ M
  letI := M.symp.manifold
  haveI := M.symp.finite
  haveI := M.compact
  haveI := M.hausdorff
  let d := Module.finrank ℝ E
  obtain ⟨e⟩ : Nonempty (E ≃L[ℝ] Rn d) := ⟨toEuclidean⟩
  have hb : ∀ x : X, ∃ (ρ : SmoothBumpFunction 𝓘(ℝ, E) x) (K : Set X),
      IsCompact K ∧ x ∈ interior K ∧ K ⊆ interior {y | ρ y = 1} := by
    intro x
    obtain ⟨ρ⟩ : Nonempty (SmoothBumpFunction 𝓘(ℝ, E) x) := inferInstance
    have h1 : x ∈ interior {y | ρ y = 1} := mem_interior_iff_mem_nhds.mpr ρ.eventuallyEq_one
    obtain ⟨K, hK, hxK, hKW⟩ := exists_compact_subset isOpen_interior h1
    exact ⟨ρ, K, hK, hxK, hKW⟩
  choose ρ K hK hxK hKW using hb
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (K x))
    (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x, hxK x⟩)
  have hcover : ∀ p : X, ∃ j : t, p ∈ K j.1 := by
    intro p
    obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.mp (ht (mem_univ p))
    exact ⟨⟨j, hj⟩, interior_subset hpj⟩
  have hKsrc : ∀ x, K x ⊆ (chartAt E x).source := by
    intro x y hy
    refine (ρ x).support_subset_source ?_
    have h1 : ρ x y = 1 := interior_subset (s := {y | ρ x y = 1}) (hKW x hy)
    rw [Function.mem_support, h1]
    exact one_ne_zero
  let Φ : X → (t → Rn d) := fun x j => ρ j.1 x • e (chartAt E j.1 x)
  have hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, t → Rn d) ∞ Φ :=
    contMDiff_pi_space.mpr fun j => (ρ j.1).contMDiff_smul
      (e.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_chart)
  have hcoord : ∀ x : X, ∀ L : Set X, IsCompact L → L ⊆ (chartAt E x).source →
      IsCompact (coord e x '' L) := fun x L hL h =>
    hL.image_of_continuousOn
      ((e.continuous.comp_continuousOn (chartAt E x).continuousOn).mono h)
  have hsub : ∀ x : X, ∀ L : Set X, L ⊆ (chartAt E x).source → coord e x '' L ⊆ dom e x := by
    rintro x L h _ ⟨y, hy, rfl⟩
    exact coord_mem_dom e (h hy)
  have hFs : ∀ j : t, ContDiffOn ℝ ∞ (Φ ∘ param e j.1) (dom e j.1) := fun j =>
    contDiffOn_rep e hΦ j.1
  have hopen : ∀ j : t, IsOpen (good (Φ ∘ param e j.1) (coord e j.1 '' K j.1)) := fun j =>
    isOpen_good (isOpen_dom e j.1) (hFs j) (hcoord _ _ (hK _) (hKsrc _)) (hsub _ _ (hKsrc _))
  have hdense : ∀ j : t, Dense (good (Φ ∘ param e j.1) (coord e j.1 '' K j.1)) := by
    intro j
    let Ω := dom e j.1 ∩ param e j.1 ⁻¹' interior {y | ρ j.1 y = 1}
    have hΩ : IsOpen Ω :=
      (continuousOn_param e j.1).isOpen_inter_preimage (isOpen_dom e j.1) isOpen_interior
    have hCΩ : coord e j.1 '' K j.1 ⊆ Ω := by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨coord_mem_dom e (hKsrc _ hy), ?_⟩
      change param e j.1 (coord e j.1 y) ∈ interior {y | ρ j.1 y = 1}
      rw [param_coord e (hKsrc _ hy)]
      exact hKW _ hy
    refine dense_good hΩ ((hFs j).mono inter_subset_left) hCΩ
      (ContinuousLinearMap.proj j) (fun z hz => ?_)
    change ρ j.1 (param e j.1 z) • coord e j.1 (param e j.1 z) = z
    have h1 : ρ j.1 (param e j.1 z) = 1 :=
      interior_subset (s := {y | ρ j.1 y = 1}) hz.2
    rw [h1, one_smul, coord_param e hz.1]
  haveI : BaireSpace ((t → Rn d) →L[ℝ] ℝ) := BaireSpace.of_pseudoEMetricSpace_completeSpace
  obtain ⟨ℓ, hℓ⟩ := (dense_iInter_of_isOpen hopen hdense).nonempty
  rw [mem_iInter] at hℓ
  set f0 : X → ℝ := ℓ ∘ Φ with hf0d
  have hf0 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f0 := ℓ.contMDiff.comp hΦ
  have hM0 : IsMorse E f0 := by
    refine ⟨hf0, fun p hp => ?_⟩
    obtain ⟨j, hj⟩ := hcover p
    have hps := hKsrc _ hj
    obtain ⟨A, hA, h1, h2⟩ := chart_transfer e hf0 hps
    have e0 : f0 ∘ param e j.1 = ℓ ∘ (Φ ∘ param e j.1) := rfl
    have hz0 : coord e j.1 p ∈ dom e j.1 := coord_mem_dom e hps
    have hcrit : fderiv ℝ (f0 ∘ param e j.1) (coord e j.1 p) = 0 := by
      have h3 : (fderiv ℝ (f0 ∘ param e j.1) (coord e j.1 p)).comp A = 0 := h1.symm.trans hp
      refine ContinuousLinearMap.ext fun z => ?_
      obtain ⟨v, rfl⟩ := hA.2 z
      exact DFunLike.congr_fun h3 v
    have hinj : Function.Injective
        (fderiv ℝ (fderiv ℝ (f0 ∘ param e j.1)) (coord e j.1 p)) := by
      rw [e0, fderiv_fderiv_comp_clm ℓ (isOpen_dom e j.1) (hFs j) hz0]
      refine hℓ j _ (mem_image_of_mem _ hj) ?_
      rw [← fderiv_comp_clm ℓ (isOpen_dom e j.1) (hFs j) hz0, ← e0]
      exact hcrit
    intro a b hab
    rw [h2 hcrit a, h2 hcrit b] at hab
    have h4 : fderiv ℝ (fderiv ℝ (f0 ∘ param e j.1)) (coord e j.1 p) (A a) =
        fderiv ℝ (fderiv ℝ (f0 ∘ param e j.1)) (coord e j.1 p) (A b) := by
      refine ContinuousLinearMap.ext fun z => ?_
      obtain ⟨v, rfl⟩ := hA.2 z
      exact DFunLike.congr_fun hab v
    exact hA.1 (hinj h4)
  have hfin : (criticalLocus E f0).Finite :=
    GradientFlowExistence.finite_criticalLocus M f0 hM0
  haveI : Fintype (criticalLocus E f0) := hfin.fintype
  obtain ⟨U, hU, hUd⟩ := hfin.t2_separation
  have hβ : ∀ c : criticalLocus E f0, ∃ β : SmoothBumpFunction 𝓘(ℝ, E) c.1,
      tsupport β ⊆ U c.1 := by
    intro c
    obtain ⟨β, -, h⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) c.1).mem_iff.mp
      ((hU c.1).2.mem_nhds (hU c.1).1)
    exact ⟨β, h⟩
  choose β hβ using hβ
  let W : criticalLocus E f0 → Set X := fun c => interior {y | β c y = 1}
  have hWself : ∀ c : criticalLocus E f0, c.1 ∈ W c := fun c =>
    mem_interior_iff_mem_nhds.mpr (β c).eventuallyEq_one
  let Z : Set X := (⋃ c, W c)ᶜ
  have hZ : IsClosed Z := (isOpen_iUnion fun _ => isOpen_interior).isClosed_compl
  have hZK : ∀ j : t, K j.1 ∩ Z ⊆ (chartAt E j.1).source := fun j =>
    inter_subset_left.trans (hKsrc _)
  let O : t → Set (criticalLocus E f0 → ℝ) := fun j =>
    {ε | ∀ z ∈ coord e j.1 '' (K j.1 ∩ Z), fderiv ℝ (f0 ∘ param e j.1) z +
      ∑ c, ε c • fderiv ℝ (β c ∘ param e j.1) z ≠ 0}
  have hcont : ∀ (j : t) (u : X → ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ u →
      ContinuousOn (fderiv ℝ (u ∘ param e j.1)) (dom e j.1) := fun j u hu =>
    (contDiffOn_rep e hu j.1).continuousOn_fderiv_of_isOpen (isOpen_dom e j.1)
      (by exact_mod_cast le_top)
  have hOopen : ∀ j : t, IsOpen (O j) := by
    intro j
    refine isOpen_forall_compact (hcoord _ _ ((hK _).inter_right hZ) (hZK j)) _ ?_
    have c1 : ∀ u : X → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ u →
        Continuous fun q : (criticalLocus E f0 → ℝ) × (coord e j.1 '' (K j.1 ∩ Z)) =>
          fderiv ℝ (u ∘ param e j.1) q.2 := fun u hu =>
      (continuousOn_iff_continuous_restrict.mp
        ((hcont j u hu).mono (hsub _ _ (hZK j)))).comp continuous_snd
    refine isOpen_ne_fun ((c1 f0 hf0).add ?_) continuous_const
    exact continuous_finset_sum _ fun c _ =>
      ((continuous_apply c).comp continuous_fst).smul (c1 _ (β c).contMDiff)
  have h0O : ∀ j : t, (0 : criticalLocus E f0 → ℝ) ∈ O j := by
    rintro j _ ⟨p, hp, rfl⟩ h
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at h
    obtain ⟨A, -, h1, -⟩ := chart_transfer e hf0 (hZK j hp)
    have hpc : p ∈ criticalLocus E f0 := by
      change fderiv ℝ (fun v : E => f0 ((chartAt E p).symm v)) (chartAt E p p) = 0
      rw [h1, h, ContinuousLinearMap.zero_comp]
    exact hp.2 (mem_iUnion.mpr ⟨⟨p, hpc⟩, hWself ⟨p, hpc⟩⟩)
  let k : criticalLocus E f0 → ℝ := fun c => (Fintype.equivFin (criticalLocus E f0) c : ℕ)
  have hk : Function.Injective k := fun a b h =>
    (Fintype.equivFin _).injective (Fin.val_injective (Nat.cast_injective h))
  have hN : {s : ℝ | s • k ∈ ⋂ j, O j} ∈ 𝓝 (0 : ℝ) := by
    refine ((isOpen_iInter_of_finite hOopen).preimage
      (continuous_id.smul continuous_const)).mem_nhds ?_
    change (0 : ℝ) • k ∈ ⋂ j, O j
    rw [zero_smul]
    exact mem_iInter.mpr h0O
  have hbad : {s : ℝ | ∃ a b : criticalLocus E f0, a ≠ b ∧
      f0 a.1 + s * k a = f0 b.1 + s * k b}.Finite := by
    refine (Set.finite_range (fun q : criticalLocus E f0 × criticalLocus E f0 =>
      (f0 q.2.1 - f0 q.1.1) / (k q.1 - k q.2))).subset ?_
    rintro s ⟨a, b, hab, h⟩
    refine ⟨(a, b), ?_⟩
    have hne : k a - k b ≠ 0 := sub_ne_zero.mpr fun h' => hab (hk h')
    change (f0 b.1 - f0 a.1) / (k a - k b) = s
    rw [div_eq_iff hne]
    linear_combination -h
  obtain ⟨s, hsN, hsbad⟩ := ((infinite_of_mem_nhds (0 : ℝ) hN).diff hbad).nonempty
  let g : X → ℝ := fun x => f0 x + ∑ c, (s * k c) • β c x
  have hsum : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x => ∑ c, (s * k c) • β c x) :=
    contMDiff_finset_sum fun c _ => contMDiff_const.smul (β c).contMDiff
  have hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g := hf0.add hsum
  have hlocal : ∀ (c0 : criticalLocus E f0), ∀ p ∈ W c0,
      g =ᶠ[𝓝 p] fun x => f0 x + s * k c0 := by
    intro c0 p hp
    have h1 : ∀ᶠ x in 𝓝 p, β c0 x = 1 := mem_interior_iff_mem_nhds.mp hp
    have h2 : ∀ᶠ x in 𝓝 p, ∀ c, c ≠ c0 → β c x = 0 := by
      refine eventually_all.mpr fun c => ?_
      by_cases hc : c = c0
      · exact Eventually.of_forall fun _ h => absurd hc h
      have hpU : p ∈ U c0.1 := by
        refine hβ c0 (subset_tsupport _ ?_)
        have h3 : β c0 p = 1 := interior_subset (s := {y | β c0 y = 1}) hp
        rw [Function.mem_support, h3]
        exact one_ne_zero
      have hpt : p ∉ tsupport (β c) := by
        intro h
        have hd : Disjoint (U c.1) (U c0.1) :=
          hUd c.2 c0.2 (fun h' => hc (Subtype.ext h'))
        exact Set.disjoint_left.mp hd (hβ c h) hpU
      filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hpt] with x hx _
      exact hx
    filter_upwards [h1, h2] with x hx1 hx2
    change f0 x + ∑ c, (s * k c) • β c x = f0 x + s * k c0
    rw [Finset.sum_eq_single c0 (fun c _ hc => by rw [hx2 c hc, smul_zero])
      (fun h => absurd (Finset.mem_univ _) h), hx1, smul_eq_mul, mul_one]
  have hcritg : ∀ p ∈ criticalLocus E g, ∃ c0 : criticalLocus E f0, p = c0.1 ∧ p ∈ W c0 ∧
      p ∈ criticalLocus E f0 ∧ hessian E g p = hessian E f0 p := by
    intro p hp
    have hpW : p ∈ ⋃ c, W c := by
      by_contra hpZ
      obtain ⟨j, hj⟩ := hcover p
      have hps := hKsrc _ hj
      have hz0 : coord e j.1 p ∈ dom e j.1 := coord_mem_dom e hps
      obtain ⟨A, hA, h1, -⟩ := chart_transfer e hg hps
      have h3 : (fderiv ℝ (g ∘ param e j.1) (coord e j.1 p)).comp A = 0 := h1.symm.trans hp
      have h4 : fderiv ℝ (g ∘ param e j.1) (coord e j.1 p) = 0 := by
        refine ContinuousLinearMap.ext fun z => ?_
        obtain ⟨v, rfl⟩ := hA.2 z
        exact DFunLike.congr_fun h3 v
      have hdiff : ∀ u : X → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ u →
          HasFDerivAt (u ∘ param e j.1) (fderiv ℝ (u ∘ param e j.1) (coord e j.1 p))
            (coord e j.1 p) := fun u hu =>
        (((contDiffOn_rep e hu j.1).contDiffAt
          ((isOpen_dom e j.1).mem_nhds hz0)).differentiableAt
          (by exact_mod_cast le_top)).hasFDerivAt
      have h5 : HasFDerivAt (g ∘ param e j.1) (fderiv ℝ (f0 ∘ param e j.1) (coord e j.1 p) +
          ∑ c, (s * k c) • fderiv ℝ (β c ∘ param e j.1) (coord e j.1 p)) (coord e j.1 p) := by
        refine (hdiff f0 hf0).add ?_
        exact HasFDerivAt.sum fun c _ => (hdiff _ (β c).contMDiff).const_smul (s * k c)
      rw [h5.fderiv] at h4
      exact (mem_iInter.mp hsN j) _ (mem_image_of_mem _ ⟨hj, hpZ⟩) h4
    obtain ⟨c0, hc0⟩ := mem_iUnion.mp hpW
    have hev := hlocal c0 p hc0
    have hsymm : (chartAt E p).symm (chartAt E p p) = p :=
      (chartAt E p).left_inv (mem_chart_source E p)
    have h1 : (fun v : E => g ((chartAt E p).symm v)) =ᶠ[𝓝 (chartAt E p p)]
        fun v => f0 ((chartAt E p).symm v) + s * k c0 := by
      have h2 := (chartAt E p).continuousAt_symm (mem_chart_target E p)
      rw [ContinuousAt, hsymm] at h2
      exact h2.eventually hev
    have h3 : fderiv ℝ (fun v : E => g ((chartAt E p).symm v)) =ᶠ[𝓝 (chartAt E p p)]
        fderiv ℝ (fun v : E => f0 ((chartAt E p).symm v)) := by
      refine h1.fderiv.trans (Eventually.of_forall fun v => ?_)
      exact fderiv_add_const _
    have hpc : p ∈ criticalLocus E f0 := by
      change fderiv ℝ (fun v : E => f0 ((chartAt E p).symm v)) (chartAt E p p) = 0
      rw [← h3.self_of_nhds]
      exact hp
    refine ⟨c0, ?_, hc0, hpc, h3.fderiv_eq⟩
    by_contra hne
    have hpU : p ∈ U c0.1 := by
      refine hβ c0 (subset_tsupport _ ?_)
      have h6 : β c0 p = 1 := interior_subset (s := {y | β c0 y = 1}) hc0
      rw [Function.mem_support, h6]
      exact one_ne_zero
    exact Set.disjoint_left.mp (hUd hpc c0.2 hne) (hU p).1 hpU
  refine ⟨g, ⟨hg, fun p hp => ?_⟩, fun a ha b hb hab => ?_⟩
  · obtain ⟨c0, -, -, hpc, hh⟩ := hcritg p hp
    rw [hh]
    exact hM0.2 p hpc
  · obtain ⟨ca, ea, haW, -, -⟩ := hcritg a ha
    obtain ⟨cb, eb, hbW, -, -⟩ := hcritg b hb
    have ga : g a = f0 ca.1 + s * k ca := by rw [(hlocal ca a haW).self_of_nhds, ea]
    have gb : g b = f0 cb.1 + s * k cb := by rw [(hlocal cb b hbW).self_of_nhds, eb]
    have h : ca = cb := by
      by_contra hne
      exact hsbad ⟨ca, cb, hne, by rw [← ga, ← gb, hab]⟩
    rw [ea, eb, h]

end ImplicitAtlas.Impl.Full.MC.MorseFunctionExistence
