import ImplicitAtlas.Specs.Full.GW.GromovAnalysis
import Mathlib.MeasureTheory.Function.Jacobian

/-! Behaviour of holomorphicity and energy under holomorphic changes of variable,
from plane domains into the plane or into a normalizing surface. -/
noncomputable section
open scoped Manifold ContDiff ENNReal NNReal Topology
open MeasureTheory

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck

open ImplicitAtlas.Full ImplicitAtlas.Full.GW

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} (J : TameJ M)

/-- The Cauchy–Riemann equation at one point of a map from a complex curve. -/
def CR {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N] (f : N → X) (z : N) : Prop :=
  ∀ c : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z (Complex.I * c) =
    J.ac.endo (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z c)

theorem cr_of_one {f : ℂ → X} {w : ℂ}
    (h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f w Complex.I =
      J.ac.endo (f w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f w (1 : ℂ))) : CR J f w := by
  intro c
  set D : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f w with hD
  let A : E →L[ℝ] E := J.ac.endo (f w)
  have hI : D Complex.I = A (D 1) := h
  have hA : ∀ v : E, A (A v) = -v := fun v => J.ac.sq (f w) v
  have hc : ∀ a : ℂ, D a = a.re • D 1 + a.im • A (D 1) := by
    intro a
    have ha : a = a.re • (1 : ℂ) + a.im • Complex.I := by
      simp [Complex.real_smul]
    conv_lhs => rw [ha]
    rw [map_add, _root_.map_smul, _root_.map_smul, hI]
  show D (Complex.I * c) = A (D c)
  rw [hc (Complex.I * c), hc c]
  simp only [map_add, _root_.map_smul, hA, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
    one_mul, zero_sub, Complex.mul_im, zero_add, neg_smul, smul_neg]
  abel

theorem omega_self (x : X) (v : TangentSpace 𝓘(ℝ, E) x) : M.symp.omega x v v = 0 := by
  have h := M.symp.skew x v v
  linarith

theorem energy_combination (x : X) (v : TangentSpace 𝓘(ℝ, E) x) (a b : ℝ) :
    M.symp.omega x (a • v + b • J.ac.endo x v) (J.ac.endo x (a • v + b • J.ac.endo x v)) =
      (a ^ 2 + b ^ 2) * M.symp.omega x v (J.ac.endo x v) := by
  have h2 : J.ac.endo x (J.ac.endo x v) = -v := J.ac.sq x v
  have hs : M.symp.omega x (J.ac.endo x v) v = -M.symp.omega x v (J.ac.endo x v) :=
    M.symp.skew x _ _
  simp only [map_add, _root_.map_smul, h2, smul_neg, map_neg, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, omega_self, hs]
  ring

/-- A holomorphic map between complex curves has a complex linear real derivative. -/
theorem hasMFDerivAt_real {N N' : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
    [TopologicalSpace N'] [ChartedSpace ℂ N'] {f : N → N'} {x : N}
    (hf : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f x) :
    ∃ L : ℂ →L[ℂ] ℂ, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x (L.restrictScalars ℝ) := by
  have h := hf.hasMFDerivAt
  refine ⟨mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f x, h.1, ?_⟩
  have h2 := h.2
  simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
    modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
    Set.range_id] at h2 ⊢
  exact h2.restrictScalars ℝ

/-- Precomposition with a holomorphic map keeps the Cauchy–Riemann equation. -/
theorem comp_holomorphic {N N' : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
    [TopologicalSpace N'] [ChartedSpace ℂ N'] {f : N' → X} {σ : N → N'} {x : N}
    (hσ : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) σ x)
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (σ x)) (h : CR J f (σ x)) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (f ∘ σ) x ∧ CR J (f ∘ σ) x := by
  obtain ⟨L, hL⟩ := hasMFDerivAt_real hσ
  have hc := hf.hasMFDerivAt.comp x hL
  refine ⟨hc.mdifferentiableAt, fun c => ?_⟩
  rw [hc.mfderiv]
  show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (σ x) (L (Complex.I * c)) =
    J.ac.endo (f (σ x)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (σ x) (L c))
  have hL' : L (Complex.I * c) = Complex.I * L c := by
    rw [← smul_eq_mul, L.map_smul, smul_eq_mul]
  rw [hL']
  exact h (L c)

/-- Smooth solutions on the normalization satisfy the Cauchy–Riemann equation. -/
theorem cr_of_normalization {C : Type} (S : AN.NormalizingSurface) (ν : S.carrier → C)
    (u : C → X) (h : IsHolomorphicOnNormalization J S ν u) (z : S.carrier) :
    CR J (u ∘ ν) z := by
  intro c
  have h0 := h.2 z c
  unfold normalizedDbar curveDbar AN.antilinearPart at h0
  have h1 := (smul_eq_zero.mp h0).resolve_left (by norm_num)
  set D : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ ν) z with hD
  let A : E →L[ℝ] E := J.ac.endo (u (ν z))
  have h2 : D c + A (D (Complex.I * c)) = 0 := h1
  have hA : ∀ v : E, A (A v) = -v := fun v => J.ac.sq (u (ν z)) v
  show D (Complex.I * c) = A (D c)
  have h3 := congrArg A (eq_neg_of_add_eq_zero_right h2)
  rw [hA, map_neg] at h3
  exact neg_injective h3

theorem energyDensity_comp {g : ℂ → X} {h : ℂ → ℂ} {t d : ℂ} (hh : HasDerivAt h d t)
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) g (h t)) (hcr : CR J g (h t)) :
    energyDensity J (g ∘ h) t = ‖d‖ ^ 2 * energyDensity J g (h t) := by
  have hf : HasFDerivAt h (((1 : ℂ →L[ℂ] ℂ).smulRight d).restrictScalars ℝ) t :=
    hh.hasFDerivAt.restrictScalars ℝ
  have hc := hg.hasMFDerivAt.comp t hf.hasMFDerivAt
  set D : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) g (h t) with hD
  let A : E →L[ℝ] E := J.ac.endo (g (h t))
  have hI : D Complex.I = A (D 1) := by
    have h1 : D (Complex.I * 1) = A (D 1) := hcr 1
    rwa [mul_one] at h1
  have hd : D d = d.re • D 1 + d.im • A (D 1) := by
    have ha : d = d.re • (1 : ℂ) + d.im • Complex.I := by
      simp [Complex.real_smul]
    conv_lhs => rw [ha]
    rw [map_add, _root_.map_smul, _root_.map_smul, hI]
  have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (g ∘ h) t (1 : ℂ) = D d := by
    rw [hc.mfderiv]
    show D ((1 : ℂ) • d) = D d
    rw [one_smul]
  unfold energyDensity
  rw [h1, hd]
  have h2 := energy_combination J (g (h t)) (D 1) d.re d.im
  refine h2.trans ?_
  rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]
  show (d.re ^ 2 + d.im ^ 2) * _ = (d.re * d.re + d.im * d.im) * _
  rw [sq, sq]
  rfl

theorem det_smulRight (d : ℂ) :
    (((1 : ℂ →L[ℂ] ℂ).smulRight d).restrictScalars ℝ).det = ‖d‖ ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two,
    Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]

/-- Energy is invariant under injective holomorphic changes of the plane variable. -/
theorem localEnergy_comp {g : ℂ → X} {h : ℂ → ℂ} {V D : Set ℂ} (hV : IsOpen V)
    (hD : MeasurableSet D) (hDV : D ⊆ V) (hh : DifferentiableOn ℂ h V) (hinj : Set.InjOn h V)
    (hg : ∀ t ∈ D, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) g (h t) ∧ CR J g (h t)) :
    localEnergy J (g ∘ h) D = localEnergy J g (h '' D) := by
  have hd : ∀ t ∈ D, HasDerivAt h (deriv h t) t := fun t ht =>
    (hh.differentiableAt (hV.mem_nhds (hDV ht))).hasDerivAt
  unfold localEnergy
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hD
    (f' := fun t => ((1 : ℂ →L[ℂ] ℂ).smulRight (deriv h t)).restrictScalars ℝ)
    (fun t ht => ((hd t ht).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
    (hinj.mono hDV)]
  refine setLIntegral_congr_fun hD (Filter.Eventually.of_forall fun t ht => ?_)
  rw [det_smulRight, abs_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
    energyDensity_comp J (hd t ht) (hg t ht).1 (hg t ht).2]

theorem holomorphicOn_comp {g : ℂ → X} {h : ℂ → ℂ} {U V : Set ℂ} (hV : IsOpen V)
    (hU : IsOpen U) (hg : HolomorphicOn J g U) (hh : DifferentiableOn ℂ h V)
    (hm : Set.MapsTo h V U) : HolomorphicOn J (g ∘ h) V := by
  have hhr : ContDiffOn ℝ ∞ h V :=
    ((hh.contDiffOn hV).restrict_scalars ℝ)
  refine ⟨hg.1.comp hhr.contMDiffOn hm, fun t ht => ?_⟩
  have hd := (hh.differentiableAt (hV.mem_nhds ht)).hasDerivAt
  have hgd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) g (h t) :=
    ((hg.1 (h t) (hm ht)).contMDiffAt (hU.mem_nhds (hm ht))).mdifferentiableAt (by decide)
  have hf : HasFDerivAt h (((1 : ℂ →L[ℂ] ℂ).smulRight (deriv h t)).restrictScalars ℝ) t :=
    hd.hasFDerivAt.restrictScalars ℝ
  have hc := hgd.hasMFDerivAt.comp t hf.hasMFDerivAt
  have hcr : CR J g (h t) := cr_of_one J (hg.2 (h t) (hm ht))
  have key : CR J (g ∘ h) t := by
    intro c
    rw [hc.mfderiv]
    show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) g (h t) ((Complex.I * c) • deriv h t) =
      J.ac.endo (g (h t)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) g (h t) (c • deriv h t))
    rw [smul_eq_mul, smul_eq_mul, mul_assoc]
    exact hcr _
  have := key 1
  rwa [mul_one] at this

theorem surfaceEnergy_mono (S : AN.NormalizingSurface) (f : S.carrier → X)
    {A B : Set S.carrier} (h : A ⊆ B) : surfaceEnergy J S f A ≤ surfaceEnergy J S f B := by
  unfold surfaceEnergy
  refine iSup_le fun t => iSup_le fun V => iSup_le fun h1 => iSup_le fun h2 => ?_
  exact le_iSup_of_le t (le_iSup_of_le V (le_iSup_of_le
    (fun z hz => ⟨(h1 z hz).1, (h1 z hz).2.1, (h1 z hz).2.2.trans h⟩) (le_iSup_of_le h2 le_rfl)))

/-- A holomorphic disc in a normalizing surface gives a holomorphic map of the plane domain. -/
theorem holomorphicOn_surface (S : AN.NormalizingSurface) {f : S.carrier → X}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f) (hcr : ∀ z, CR J f z) {σ : ℂ → S.carrier} {D : Set ℂ}
    (hD : IsOpen D) (hσ : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω σ D) :
    HolomorphicOn J (f ∘ σ) D := by
  have hr : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ σ D := by
    intro t ht
    have h := hσ t ht
    rw [contMDiffWithinAt_iff] at h ⊢
    exact ⟨h.1, (h.2.restrict_scalars ℝ).of_le le_top⟩
  refine ⟨hf.comp_contMDiffOn hr, fun t ht => ?_⟩
  have hσd : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) σ t :=
    ((hσ t ht).contMDiffAt (hD.mem_nhds ht)).mdifferentiableAt (by decide)
  have h := (comp_holomorphic J hσd ((hf (σ t)).mdifferentiableAt (by decide)) (hcr _)).2 1
  rwa [mul_one] at h

/-- The energy of an injective holomorphic disc is at most the energy of its image. -/
theorem localEnergy_le_surfaceEnergy (S : AN.NormalizingSurface) {f : S.carrier → X}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f) (hcr : ∀ z, CR J f z) {σ : ℂ → S.carrier} {D : Set ℂ}
    (hD : IsOpen D) (hσ : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω σ D) (hinj : Set.InjOn σ D) :
    localEnergy J (f ∘ σ) D ≤ surfaceEnergy J S f (σ '' D) := by
  classical
  rcases D.eq_empty_or_nonempty with rfl | hne
  · simp [localEnergy]
  have hc : ContinuousOn σ D := hσ.continuousOn
  set O : S.carrier → Set ℂ := fun z => D ∩ σ ⁻¹' (chartAt ℂ z).source with hO
  have hOo : ∀ z, IsOpen (O z) := fun z => hc.isOpen_inter_preimage hD (chartAt ℂ z).open_source
  have hOD : ⋃ z, O z = D := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun z => Set.inter_subset_left) fun t ht => ?_
    exact Set.mem_iUnion.2 ⟨σ t, ht, mem_chart_source ℂ (σ t)⟩
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable O hOo
  have hTne : T.Nonempty := by
    obtain ⟨t, ht⟩ := hne
    rw [← hOD, ← hT] at ht
    obtain ⟨z, hz⟩ := Set.mem_iUnion.1 ht
    obtain ⟨hzT, -⟩ := Set.mem_iUnion.1 hz
    exact ⟨z, hzT⟩
  obtain ⟨e, he⟩ := hTc.exists_eq_range hTne
  set P : ℕ → Set ℂ := disjointed (fun n => O (e n)) with hP
  have hPm : ∀ n, MeasurableSet (P n) := fun n =>
    MeasurableSet.disjointed (fun k => (hOo (e k)).measurableSet) n
  have hPd : Pairwise (Function.onFun Disjoint P) := disjoint_disjointed _
  have hPO : ∀ n, P n ⊆ O (e n) := fun n => disjointed_subset (fun n => O (e n)) n
  have hPU : ⋃ n, P n = D := by
    rw [hP, iUnion_disjointed, ← hOD, ← hT, he]
    exact (Set.biUnion_range (f := e) (g := O)).symm
  have hPD : ∀ n, P n ⊆ D := fun n => (hPO n).trans Set.inter_subset_left
  have hsum : localEnergy J (f ∘ σ) D = ∑' n, localEnergy J (f ∘ σ) (P n) := by
    unfold localEnergy
    rw [← lintegral_iUnion hPm hPd, hPU]
  rw [hsum, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  set t : Finset S.carrier := (Finset.range N).image e with ht
  set Q : S.carrier → Set ℂ := fun z => ⋃ n ∈ (Finset.range N).filter (fun n => e n = z), P n
    with hQ
  set V : S.carrier → Set ℂ := fun z => (fun t => chartAt ℂ z (σ t)) '' Q z with hV
  have hQm : ∀ z, MeasurableSet (Q z) := fun z =>
    Finset.measurableSet_biUnion _ fun n _ => hPm n
  have hQO : ∀ z, Q z ⊆ O z := by
    intro z x hx
    obtain ⟨n, hn, hxn⟩ := Set.mem_iUnion₂.1 hx
    have h := hPO n hxn
    rwa [(Finset.mem_filter.1 hn).2] at h
  have hhd : ∀ z, DifferentiableOn ℂ (fun t => chartAt ℂ z (σ t)) (O z) := by
    intro z x hx
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ z ∘ σ) x :=
      (contMDiffOn_chart.contMDiffAt ((chartAt ℂ z).open_source.mem_nhds hx.2)).comp x
        ((hσ x hx.1).contMDiffAt (hD.mem_nhds hx.1))
    exact ((contMDiffAt_iff_contDiffAt.1 h1).differentiableAt le_top).differentiableWithinAt
  have hhi : ∀ z, Set.InjOn (fun t => chartAt ℂ z (σ t)) (O z) := by
    intro z a ha b hb hab
    exact hinj ha.1 hb.1 ((chartAt ℂ z).injOn ha.2 hb.2 hab)
  have himg : ∀ z, (chartAt ℂ z).symm '' V z = σ '' Q z := by
    intro z
    rw [hV]
    simp only [Set.image_image]
    exact Set.image_congr fun x hx => (chartAt ℂ z).left_inv (hQO z hx).2
  have henergy : ∀ z, localEnergy J (f ∘ (chartAt ℂ z).symm) (V z) =
      localEnergy J (f ∘ σ) (Q z) := by
    intro z
    have hcomp := localEnergy_comp J (g := f ∘ (chartAt ℂ z).symm)
      (h := fun t => chartAt ℂ z (σ t)) (hOo z) (hQm z) (hQO z) (hhd z) (hhi z) (by
        intro x hx
        have hx' := hQO z hx
        have hw : chartAt ℂ z (σ x) ∈ (chartAt ℂ z).target := (chartAt ℂ z).map_source hx'.2
        have hψ : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ z).symm (chartAt ℂ z (σ x)) :=
          ((contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω)).contMDiffAt
            ((chartAt ℂ z).open_target.mem_nhds hw)).mdifferentiableAt (by decide)
        exact comp_holomorphic J hψ ((hf _).mdifferentiableAt (by decide)) (hcr _))
    rw [← hcomp]
    unfold localEnergy
    refine setLIntegral_congr_fun (hQm z) (Filter.Eventually.of_forall fun x hx => ?_)
    have heq : ((f ∘ (chartAt ℂ z).symm) ∘ fun t => chartAt ℂ z (σ t)) =ᶠ[𝓝 x] f ∘ σ := by
      filter_upwards [(hOo z).mem_nhds (hQO z hx)] with y hy
      exact congrArg f ((chartAt ℂ z).left_inv hy.2)
    have hd := heq.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, E))
    have hv := heq.eq_of_nhds
    unfold energyDensity
    rw [hd, hv]
  have hsum2 : ∑ n ∈ Finset.range N, localEnergy J (f ∘ σ) (P n) =
      ∑ z ∈ t, localEnergy J (f ∘ (chartAt ℂ z).symm) (V z) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := e) (t := t)
      (fun n hn => Finset.mem_image_of_mem e hn)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [henergy z]
    unfold localEnergy
    exact (lintegral_biUnion_finset (hPd.set_pairwise _) (fun n _ => hPm n) _).symm
  rw [hsum2]
  unfold surfaceEnergy
  refine le_iSup_of_le t (le_iSup_of_le V (le_iSup_of_le ?_ (le_iSup_of_le ?_ le_rfl)))
  · intro z _
    refine ⟨?_, ?_, ?_⟩
    · exact (hQm z).image_of_continuousOn_injOn
        (((hhd z).continuousOn).mono (hQO z)) ((hhi z).mono (hQO z))
    · rintro _ ⟨x, hx, rfl⟩
      exact (chartAt ℂ z).map_source (hQO z hx).2
    · rw [himg z]
      exact Set.image_subset σ ((hQO z).trans Set.inter_subset_left)
  · intro a _ b _ hab
    show Disjoint ((chartAt ℂ a).symm '' V a) ((chartAt ℂ b).symm '' V b)
    rw [himg a, himg b, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hyx : y = x := hinj (hQO b hy).1 (hQO a hx).1 hxy
    subst hyx
    obtain ⟨n, hn, hxn⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨m, hm, hxm⟩ := Set.mem_iUnion₂.1 hy
    have hnm : n = m := by
      by_contra h
      exact Set.disjoint_left.1 (hPd h) hxn hxm
    exact hab (((Finset.mem_filter.1 hn).2.symm.trans (congrArg e hnm)).trans
      (Finset.mem_filter.1 hm).2)

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck
end
