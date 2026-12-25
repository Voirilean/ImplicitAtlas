import ImplicitAtlas.Specs.Full.EL.FloerWeightedMaps
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.Basic

/-!
Weak derivative words on open subsets of the plane: pullback under affine isometries, gluing
over arbitrary open covers, and periodic representatives.  Used for Pardon, arXiv:1309.2370,
C.1.6 and C.13.2.  The finite partition-of-unity argument follows
`SobolevChartCalculus.Locality` (Pardon B.1.6 and B.4), whose lemmas are private there.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube

open MeasureTheory Set Filter ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap
  (deriv_congr word_unique testDir)
open scoped ENNReal ContDiff Topology Manifold

theorem weak_restrict {U V : Set PlaneCoord} (hV : IsOpen V) (hU : IsOpen U)
    (h : V ⊆ U) {v : PlaneCoord} {f g : PlaneCoord → ℝ} (hd : chartWeakDeriv U v f g) :
    chartWeakDeriv V v f g := by
  obtain ⟨hf, hg, hid⟩ := hd
  refine ⟨hf.mono_set h, hg.mono_set h, fun φ hφ => ?_⟩
  have hφU : IsChartTestFunction U φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans h⟩
  have e1 : (∫ x in U, f x * (fderiv ℝ φ x) v) = ∫ x in V, f x * (fderiv ℝ φ x) v := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet h fun x hx => ?_
    have : fderiv ℝ φ x = 0 := by
      by_contra hh
      exact hx.2 (hφ.2.2 (support_fderiv_subset ℝ hh))
    simp [this]
  have e2 : (∫ x in U, g x * φ x) = ∫ x in V, g x * φ x := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet h fun x hx => ?_
    have : φ x = 0 := image_eq_zero_of_nmem_tsupport fun hh => hx.2 (hφ.2.2 hh)
    simp [this]
  rw [← e1, ← e2]
  exact hid φ hφU

theorem word_restrict {U V : Set PlaneCoord} (hV : IsOpen V) (hU : IsOpen U) (h : V ⊆ U) :
    ∀ (w : List PlaneCoord) (f g : PlaneCoord → ℝ), chartWeakDerivWord U w f g →
      chartWeakDerivWord V w f g
  | [], f, g, hw => show f =ᵐ[volume.restrict V] g from ae_restrict_of_ae_restrict_of_subset h hw
  | _ :: w, f, _, ⟨k, hk, hd⟩ =>
    ⟨k, word_restrict hV hU h w f k hk, weak_restrict hV hU h hd⟩

theorem word_congr_left {U : Set PlaneCoord} {f f' : PlaneCoord → ℝ}
    (hf : f =ᵐ[volume.restrict U] f') :
    ∀ (w : List PlaneCoord) (g : PlaneCoord → ℝ), chartWeakDerivWord U w f g →
      chartWeakDerivWord U w f' g
  | [], _, h => (hf.symm.trans h : f' =ᵐ[volume.restrict U] _)
  | _ :: w, _, ⟨k, hk, hd⟩ => ⟨k, word_congr_left hf w k hk, hd⟩

theorem word_congr_right {U : Set PlaneCoord} {f g g' : PlaneCoord → ℝ}
    (hg : g =ᵐ[volume.restrict U] g') :
    ∀ (w : List PlaneCoord), chartWeakDerivWord U w f g → chartWeakDerivWord U w f g'
  | [], h => (h.trans hg : f =ᵐ[volume.restrict U] g')
  | _ :: _, ⟨k, hk, hd⟩ => ⟨k, hk, deriv_congr hd EventuallyEq.rfl hg⟩

theorem word_aesm {U : Set PlaneCoord} {f : PlaneCoord → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict U)) :
    ∀ (w : List PlaneCoord) (g : PlaneCoord → ℝ), chartWeakDerivWord U w f g →
      AEStronglyMeasurable g (volume.restrict U)
  | [], _, h => hf.congr h
  | _ :: _, _, ⟨_, _, hd⟩ => hd.2.1.aestronglyMeasurable

/-! ### Affine isometries -/

theorem affine_mp (A : PlaneCoord ≃ₗᵢ[ℝ] PlaneCoord) (c : PlaneCoord) :
    MeasurePreserving (fun y => A y + c) volume volume :=
  (measurePreserving_add_right volume c).comp A.measurePreserving

theorem affine_emb (A : PlaneCoord ≃ₗᵢ[ℝ] PlaneCoord) (c : PlaneCoord) :
    MeasurableEmbedding (fun y => A y + c) :=
  (A.toHomeomorph.trans (Homeomorph.addRight c)).measurableEmbedding

theorem affine_cont (A : PlaneCoord ≃ₗᵢ[ℝ] PlaneCoord) (c : PlaneCoord) :
    Continuous (fun y => A y + c) := A.continuous.add continuous_const

theorem locInt_affine {U : Set PlaneCoord} (hU : IsOpen U) (A : PlaneCoord ≃ₗᵢ[ℝ] PlaneCoord)
    (c : PlaneCoord) {f : PlaneCoord → ℝ} (hf : LocallyIntegrableOn f U volume) :
    LocallyIntegrableOn (fun y => f (A y + c)) ((fun y => A y + c) ⁻¹' U) volume := by
  refine (locallyIntegrableOn_iff
    ((hU.preimage (affine_cont A c)).isLocallyClosed)).2 fun K hK hKc => ?_
  have hsub : (fun y => A y + c) '' K ⊆ U := image_subset_iff.2 hK
  have hi := hf.integrableOn_compact_subset hsub (hKc.image (affine_cont A c))
  have h2 := ((affine_mp A c).integrableOn_comp_preimage (affine_emb A c)).2 hi
  rwa [preimage_image_eq _ (affine_emb A c).injective] at h2

theorem weak_affine {U : Set PlaneCoord} (hU : IsOpen U) (A : PlaneCoord ≃ₗᵢ[ℝ] PlaneCoord)
    (c v : PlaneCoord) {f g : PlaneCoord → ℝ} (h : chartWeakDeriv U (A v) f g) :
    chartWeakDeriv ((fun y => A y + c) ⁻¹' U) v (fun y => f (A y + c))
      (fun y => g (A y + c)) := by
  refine ⟨locInt_affine hU A c h.1, locInt_affine hU A c h.2.1, fun φ hφ => ?_⟩
  set inv : PlaneCoord → PlaneCoord := fun z => A.symm (z - c) with hinv
  have hinvL : ∀ y, inv (A y + c) = y := fun y => by simp [hinv]
  have hLinv : ∀ z, A (inv z) + c = z := fun z => by simp [hinv]
  have hinvc : Continuous inv := A.symm.continuous.comp (continuous_id.sub continuous_const)
  set ψ : PlaneCoord → ℝ := fun z => φ (inv z) with hψ
  have hinvs : ∀ m : ℕ, ContDiff ℝ m inv := fun m =>
    (A.symm.toContinuousLinearEquiv : PlaneCoord →L[ℝ] PlaneCoord).contDiff.comp
      (contDiff_id.sub contDiff_const)
  have hsub : tsupport ψ ⊆ (fun y => A y + c) '' tsupport φ := by
    refine closure_minimal (fun z hz => ⟨inv z, subset_tsupport _ hz, hLinv z⟩) ?_
    exact (hφ.2.1.image (affine_cont A c)).isClosed
  have htest : IsChartTestFunction U ψ := by
    refine ⟨fun m => (hφ.1 m).comp (hinvs m), ?_, hsub.trans ?_⟩
    · exact (hφ.2.1.image (affine_cont A c)).of_isClosed_subset (isClosed_tsupport _) hsub
    · exact image_subset_iff.2 hφ.2.2
  have hfd : ∀ y, fderiv ℝ ψ (A y + c) (A v) = fderiv ℝ φ y v := by
    intro y
    have h1 : HasFDerivAt inv (A.symm.toContinuousLinearEquiv : PlaneCoord →L[ℝ] PlaneCoord)
        (A y + c) :=
      (A.symm.toContinuousLinearEquiv : PlaneCoord →L[ℝ] PlaneCoord).hasFDerivAt.comp
        (A y + c) ((hasFDerivAt_id (A y + c)).sub_const c)
    have h2 : HasFDerivAt φ (fderiv ℝ φ y) (inv (A y + c)) := by
      rw [hinvL]
      exact (((hφ.1 1).differentiable le_rfl) y).hasFDerivAt
    have h3 := (h2.comp (A y + c) h1).fderiv
    change fderiv ℝ (φ ∘ inv) (A y + c) (A v) = _
    rw [h3]
    show fderiv ℝ φ y (A.symm (A v)) = fderiv ℝ φ y v
    rw [A.symm_apply_apply]
  have e1 : (∫ x in (fun y => A y + c) ⁻¹' U, f (A x + c) * fderiv ℝ φ x v) =
      ∫ z in U, f z * fderiv ℝ ψ z (A v) := by
    rw [← (affine_mp A c).setIntegral_preimage_emb (affine_emb A c)
      (fun z => f z * fderiv ℝ ψ z (A v)) U]
    congr 1
    funext x
    rw [hfd x]
  have e2 : (∫ x in (fun y => A y + c) ⁻¹' U, g (A x + c) * φ x) =
      ∫ z in U, g z * ψ z := by
    rw [← (affine_mp A c).setIntegral_preimage_emb (affine_emb A c) (fun z => g z * ψ z) U]
    congr 1
    funext x
    rw [hψ]
    simp only [hinvL]
  rw [e1, e2]
  exact h.2.2 ψ htest

theorem word_affine {U : Set PlaneCoord} (hU : IsOpen U) (A : PlaneCoord ≃ₗᵢ[ℝ] PlaneCoord)
    (c : PlaneCoord) : ∀ (w : List PlaneCoord) (f g : PlaneCoord → ℝ),
    chartWeakDerivWord U (w.map A) f g →
      chartWeakDerivWord ((fun y => A y + c) ⁻¹' U) w (fun y => f (A y + c))
        (fun y => g (A y + c))
  | [], _, _, h =>
    ((affine_mp A c).restrict_preimage hU.measurableSet).quasiMeasurePreserving.ae_eq_comp h
  | v :: w, f, _, ⟨k, hk, hd⟩ =>
    ⟨_, word_affine hU A c w f k hk, weak_affine hU A c v hd⟩

theorem word_translate {U : Set PlaneCoord} (hU : IsOpen U) (c : PlaneCoord)
    (w : List PlaneCoord) (f g : PlaneCoord → ℝ) (h : chartWeakDerivWord U w f g) :
    chartWeakDerivWord ((fun y => y + c) ⁻¹' U) w (fun y => f (y + c)) (fun y => g (y + c)) :=
  word_affine hU (LinearIsometryEquiv.refl ℝ PlaneCoord) c w f g
    (by simpa using h)

/-! ### Signs of directions -/

theorem weak_sign {U : Set PlaneCoord} {v : PlaneCoord} {f g : PlaneCoord → ℝ} (σ τ : ℝ)
    (h : chartWeakDeriv U v f g) :
    chartWeakDeriv U (σ • v) (fun y => τ * f y) (fun y => σ * τ * g y) := by
  have hsm : ∀ (c : ℝ) (u : PlaneCoord → ℝ), LocallyIntegrableOn u U volume →
      LocallyIntegrableOn (fun y => c * u y) U volume := by
    intro c u hu x hx
    obtain ⟨s, hs, hi⟩ := hu x hx
    exact ⟨s, hs, (Integrable.smul c hi : _)⟩
  refine ⟨hsm τ f h.1, hsm (σ * τ) g h.2.1, fun φ hφ => ?_⟩
  have e1 : (∫ x in U, τ * f x * fderiv ℝ φ x (σ • v)) =
      σ * τ * ∫ x in U, f x * fderiv ℝ φ x v := by
    rw [← integral_mul_left]
    congr 1
    funext x
    rw [ContinuousLinearMap.map_smul, smul_eq_mul]
    ring
  have e2 : (∫ x in U, σ * τ * g x * φ x) = σ * τ * ∫ x in U, g x * φ x := by
    rw [← integral_mul_left]
    congr 1
    funext x
    ring
  rw [e1, e2, h.2.2 φ hφ, mul_neg]

theorem word_sign {U : Set PlaneCoord} {T : PlaneCoord → PlaneCoord} {f : PlaneCoord → ℝ} :
    ∀ (w : List PlaneCoord), (∀ v ∈ w, ∃ σ : ℝ, σ ^ 2 = 1 ∧ T v = σ • v) →
      ∀ g : PlaneCoord → ℝ, chartWeakDerivWord U w f g →
        ∃ τ : ℝ, τ ^ 2 = 1 ∧ chartWeakDerivWord U (w.map T) f (fun y => τ * g y)
  | [], _, g, h => ⟨1, one_pow 2, by
      simpa only [List.map_nil, one_mul, chartWeakDerivWord] using h⟩
  | v :: w, hT, g, ⟨k, hk, hd⟩ => by
      obtain ⟨σ, hσ, e⟩ := hT v (List.mem_cons_self _ _)
      obtain ⟨τ, hτ, ih⟩ := word_sign w (fun x hx => hT x (List.mem_cons_of_mem _ hx)) k hk
      refine ⟨σ * τ, by rw [mul_pow, hσ, hτ, one_mul], _, ih, ?_⟩
      rw [e]
      exact weak_sign σ τ hd

/-! ### Gluing over open covers -/

private theorem deriv_finite {ι : Type*} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U)
    (W : ι → Set PlaneCoord) (hW : ∀ i, IsOpen (W i)) (hcov : U ⊆ ⋃ i, W i) {v : PlaneCoord}
    {f g : PlaneCoord → ℝ} (hf : LocallyIntegrableOn f U volume)
    (hg : LocallyIntegrableOn g U volume) (h : ∀ i, chartWeakDeriv (W i ∩ U) v f g)
    (φ : PlaneCoord → ℝ) (hφ : IsChartTestFunction U φ) :
    (∫ x in U, f x * fderiv ℝ φ x v) = -∫ x in U, g x * φ x := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, PlaneCoord)
    (isClosed_tsupport φ) W hW (hφ.2.2.trans hcov)
  set ψ : ι → PlaneCoord → ℝ := fun i x => ρ i x * φ x with hψ
  have hψt : ∀ i, IsChartTestFunction (W i ∩ U) (ψ i) := by
    intro i
    have hs : ContDiff ℝ ∞ (ρ i) := contMDiff_iff_contDiff.1 (ρ i).contMDiff
    refine ⟨fun m => ((contDiff_infty.1 hs) m).mul (hφ.1 m), hφ.2.1.mul_left, subset_inter ?_ ?_⟩
    · exact tsupport_mul_subset_left.trans (hρ i)
    · exact tsupport_mul_subset_right.trans hφ.2.2
  have hψU : ∀ i, IsChartTestFunction U (ψ i) := fun i =>
    ⟨(hψt i).1, (hψt i).2.1, (hψt i).2.2.trans inter_subset_right⟩
  have hsum : φ = fun x => ∑ i, ψ i x := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · have h1 := ρ.sum_eq_one hx
      rw [finsum_eq_sum_of_fintype] at h1
      simp only [hψ, ← Finset.sum_mul, h1, one_mul]
    · simp [hψ, image_eq_zero_of_nmem_tsupport hx]
  have hdiff : ∀ i x, DifferentiableAt ℝ (ψ i) x := fun i x =>
    (((hψt i).1 1).differentiable le_rfl) x
  have hfd : ∀ x, fderiv ℝ φ x v = ∑ i, fderiv ℝ (ψ i) x v := by
    intro x
    conv_lhs => rw [hsum]
    rw [fderiv_sum fun i _ => hdiff i x, ContinuousLinearMap.sum_apply]
  have I1 : ∀ i, IntegrableOn (fun x => f x * fderiv ℝ (ψ i) x v) U volume := fun i =>
    (testDir (hψU i) v).integrableOn_mul hU hf
  have I2 : ∀ i, IntegrableOn (fun x => g x * ψ i x) U volume := fun i =>
    (hψU i).integrableOn_mul hU hg
  have key : ∀ i, (∫ x in U, f x * fderiv ℝ (ψ i) x v) = -∫ x in U, g x * ψ i x := by
    intro i
    have e1 : (∫ x in U, f x * fderiv ℝ (ψ i) x v) =
        ∫ x in W i ∩ U, f x * fderiv ℝ (ψ i) x v := by
      refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet inter_subset_right
        fun x hx => ?_
      have : fderiv ℝ (ψ i) x = 0 := by
        by_contra hh
        exact hx.2 ((hψt i).2.2 (support_fderiv_subset ℝ hh))
      simp [this]
    have e2 : (∫ x in U, g x * ψ i x) = ∫ x in W i ∩ U, g x * ψ i x := by
      refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet inter_subset_right
        fun x hx => ?_
      have : ψ i x = 0 := image_eq_zero_of_nmem_tsupport fun hh => hx.2 ((hψt i).2.2 hh)
      simp [this]
    rw [e1, e2]
    exact (h i).2.2 (ψ i) (hψt i)
  calc (∫ x in U, f x * fderiv ℝ φ x v)
      = ∫ x in U, ∑ i, f x * fderiv ℝ (ψ i) x v := by
        congr 1
        funext x
        rw [hfd x, Finset.mul_sum]
    _ = ∑ i, ∫ x in U, f x * fderiv ℝ (ψ i) x v := integral_finset_sum _ fun i _ => I1 i
    _ = ∑ i, -∫ x in U, g x * ψ i x := Finset.sum_congr rfl fun i _ => key i
    _ = -∑ i, ∫ x in U, g x * ψ i x := Finset.sum_neg_distrib
    _ = -∫ x in U, ∑ i, g x * ψ i x := by
        rw [integral_finset_sum _ fun i _ => I2 i]
    _ = -∫ x in U, g x * φ x := by
        congr 2
        funext x
        rw [← Finset.mul_sum]
        exact congrArg (g x * ·) (congrFun hsum x).symm

/-- A weak derivative which exists near every point exists on the whole open set. -/
theorem weak_of_local {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord} {f : PlaneCoord → ℝ}
    (h : ∀ z ∈ U, ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧ ∃ g, chartWeakDeriv V v f g) :
    ∃ g, chartWeakDeriv U v f g := by
  classical
  choose V hVo hzV hVU G hG using fun z : U => h z.1 z.2
  obtain ⟨S, hS, hSu⟩ := TopologicalSpace.isOpen_iUnion_countable V hVo
  have hcov : U ⊆ ⋃ i : S, V i.1 := by
    intro z hz
    have : z ∈ ⋃ i, V i := mem_iUnion.2 ⟨⟨z, hz⟩, hzV ⟨z, hz⟩⟩
    rw [← hSu] at this
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 this
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hzi⟩
  haveI : Countable S := hS.to_subtype
  set H : PlaneCoord → ℝ := fun x => if hx : ∃ i : S, x ∈ V i.1 then G hx.choose.1 x else 0
    with hH
  have hagree : ∀ i : S, G i.1 =ᵐ[volume.restrict (V i.1)] H := by
    intro i
    have hpair : ∀ j : S, ∀ᵐ x ∂volume, x ∈ V i.1 ∩ V j.1 → G i.1 x = G j.1 x := by
      intro j
      have hO : IsOpen (V i.1 ∩ V j.1) := (hVo i.1).inter (hVo j.1)
      have e := chartWeakDeriv.ae_unique hO
        (weak_restrict hO (hVo i.1) inter_subset_left (hG i.1))
        (weak_restrict hO (hVo j.1) inter_subset_right (hG j.1))
      exact (ae_restrict_iff' hO.measurableSet).1 e
    rw [EventuallyEq, ae_restrict_iff' (hVo i.1).measurableSet]
    filter_upwards [ae_all_iff.2 hpair] with x hx hxi
    have hex : ∃ i : S, x ∈ V i.1 := ⟨i, hxi⟩
    simp only [hH, dif_pos hex]
    exact hx hex.choose ⟨hxi, hex.choose_spec⟩
  have hdi : ∀ i : S, chartWeakDeriv (V i.1) v f H := fun i =>
    deriv_congr (hG i.1) EventuallyEq.rfl (hagree i)
  have loc : ∀ u : PlaneCoord → ℝ, (∀ i : S, LocallyIntegrableOn u (V i.1) volume) →
      LocallyIntegrableOn u U volume := by
    intro u hu x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
    have h1 := hu i x hi
    rw [(hVo i.1).nhdsWithin_eq hi] at h1
    exact h1.filter_mono nhdsWithin_le_nhds
  have hfU := loc f fun i => (hdi i).1
  have hgU := loc H fun i => (hdi i).2.1
  refine ⟨H, hfU, hgU, fun φ hφ => ?_⟩
  obtain ⟨s, hs⟩ := hφ.2.1.elim_finite_subcover (fun i : S => V i.1) (fun i => hVo i.1)
    (hφ.2.2.trans hcov)
  set U' : Set PlaneCoord := U ∩ ⋃ i : s, V i.1.1 with hU'
  have hU'o : IsOpen U' := hU.inter (isOpen_iUnion fun i => hVo _)
  have hU'U : U' ⊆ U := inter_subset_left
  have hts : tsupport φ ⊆ U' := by
    intro x hx
    refine ⟨hφ.2.2 hx, ?_⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hs hx)
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  have hφ' : IsChartTestFunction U' φ := ⟨hφ.1, hφ.2.1, hts⟩
  have key := deriv_finite hU'o (fun i : s => V i.1.1) (fun i => hVo _)
    (fun x hx => hx.2) (hfU.mono_set hU'U) (hgU.mono_set hU'U) (v := v)
    (fun i => by
      have hsub : V i.1.1 ∩ U' ⊆ V i.1.1 := inter_subset_left
      exact weak_restrict ((hVo _).inter hU'o) (hVo _) hsub (hdi i.1)) φ hφ'
  have e1 : (∫ x in U, f x * fderiv ℝ φ x v) = ∫ x in U', f x * fderiv ℝ φ x v := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet hU'U fun x hx => ?_
    have : fderiv ℝ φ x = 0 := by
      by_contra hh
      exact hx.2 (hts (support_fderiv_subset ℝ hh))
    simp [this]
  have e2 : (∫ x in U, H x * φ x) = ∫ x in U', H x * φ x := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet hU'U fun x hx => ?_
    have : φ x = 0 := image_eq_zero_of_nmem_tsupport fun hh => hx.2 (hts hh)
    simp [this]
  rw [e1, e2]
  exact key

theorem word_of_local {U : Set PlaneCoord} (hU : IsOpen U) (f : PlaneCoord → ℝ) :
    ∀ (w : List PlaneCoord),
      (∀ z ∈ U, ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧ ∃ g, chartWeakDerivWord V w f g) →
      ∃ g, chartWeakDerivWord U w f g
  | [], _ => ⟨f, show f =ᵐ[volume.restrict U] f from EventuallyEq.rfl⟩
  | v :: w, h => by
      have hw : ∀ z ∈ U, ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧ ∃ g, chartWeakDerivWord V w f g := by
        intro z hz
        obtain ⟨V, hV, hzV, hVU, g, k, hk, _⟩ := h z hz
        exact ⟨V, hV, hzV, hVU, k, hk⟩
      obtain ⟨k, hk⟩ := word_of_local hU f w hw
      have hd : ∀ z ∈ U, ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧ ∃ g, chartWeakDeriv V v k g := by
        intro z hz
        obtain ⟨V, hV, hzV, hVU, g, k', hk', hd⟩ := h z hz
        have e : k' =ᵐ[volume.restrict V] k :=
          word_unique hV w f k' k hk' (word_restrict hV hU hVU w f k hk)
        exact ⟨V, hV, hzV, hVU, g, deriv_congr hd e EventuallyEq.rfl⟩
      obtain ⟨g, hg⟩ := weak_of_local hU hd
      exact ⟨g, k, hk, hg⟩

/-! ### Periodic representatives -/

theorem word_periodic {U : Set PlaneCoord} (hU : IsOpen U) {e : PlaneCoord}
    (hUe : ∀ (y : PlaneCoord) (n : ℤ), y + n • e ∈ U ↔ y ∈ U) {f : PlaneCoord → ℝ}
    (hf : Function.Periodic f e) (w : List PlaneCoord) (g : PlaneCoord → ℝ)
    (h : chartWeakDerivWord U w f g) (m : PlaneCoord → ℤ)
    (hm : ∀ y, m (y + e) = m y + 1) :
    ∃ g', Function.Periodic g' e ∧ chartWeakDerivWord U w f g' := by
  have hshift : ∀ n : ℤ, ∀ᵐ y ∂(volume.restrict U), g (y + n • e) = g y := by
    intro n
    have h1 := word_translate hU (n • e) w f g h
    have eU : (fun y => y + n • e) ⁻¹' U = U := by
      ext y
      exact hUe y n
    have ef : (fun y => f (y + n • e)) = f := funext fun y => hf.zsmul n y
    rw [eU, ef] at h1
    exact word_unique hU w f _ g h1 h
  refine ⟨fun y => g (y + (-m y) • e), fun y => ?_, word_congr_right ?_ w h⟩
  · have : y + e + (-m (y + e)) • e = y + (-m y) • e := by
      rw [hm, neg_add, add_smul, neg_one_zsmul, neg_smul]
      abel
    simp only [this]
  · filter_upwards [ae_all_iff.2 hshift] with y hy
    exact (hy (-m y)).symm

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
end
