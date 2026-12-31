import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.JetBridge

/-!
# Translation Invariance of `iteratedFDeriv` and `HasCovJet`

Proves translation invariance of `iteratedFDeriv` and `HasCovJet` on `PlaneCoord`.
-/

set_option maxHeartbeats 800000

noncomputable section
open scoped Manifold ContDiff BigOperators
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open MeasureTheory Set Topology Filter AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev

theorem iteratedFDeriv_comp_add_left {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∀ (l : ℕ) (f : PlaneCoord → F) (y x : PlaneCoord),
      iteratedFDeriv ℝ l (fun u => f (y + u)) x = iteratedFDeriv ℝ l f (y + x)
  | 0, f, y, x => by ext v; simp [iteratedFDeriv_zero_apply]
  | l + 1, f, y, x => by
    have hfun : iteratedFDeriv ℝ l (fun u => f (y + u)) =
        fun u => iteratedFDeriv ℝ l f (y + u) := by
      funext u; exact iteratedFDeriv_comp_add_left l f y u
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left]
    simp only [Function.comp_apply, hfun]
    have hfd : fderiv ℝ (fun u => iteratedFDeriv ℝ l f (y + u)) x =
        fderiv ℝ (iteratedFDeriv ℝ l f) (y + x) := by
      have heq : (fun u => iteratedFDeriv ℝ l f (y + u)) =
          fun u => iteratedFDeriv ℝ l f (u + y) := by
        funext u; rw [add_comm]
      rw [heq, add_comm y x]
      exact fderiv_comp_add_right y
    rw [hfd]

private lemma ae_comp_add_left {α : Type*} {U V : Set PlaneCoord}
    (hU : IsOpen U) (hV : IsOpen V) (y : PlaneCoord) (hmap : ∀ u ∈ U, y + u ∈ V)
    {f₁ f₂ : PlaneCoord → α} (heq : f₁ =ᵐ[volume.restrict V] f₂) :
    (fun u => f₁ (y + u)) =ᵐ[volume.restrict U] (fun u => f₂ (y + u)) := by
  have hmp : MeasurePreserving (fun u : PlaneCoord => y + u) volume volume :=
    measurePreserving_add_left volume y
  have h1 : ∀ᵐ z ∂volume, z ∈ V → f₁ z = f₂ z := (ae_restrict_iff' hV.measurableSet).mp heq
  exact (ae_restrict_iff' hU.measurableSet).mpr
    ((hmp.quasiMeasurePreserving.ae h1).mono fun u hu huU => hu (hmap u huU))

private lemma locallyIntegrableOn_comp_add_left {U V : Set PlaneCoord}
    (y : PlaneCoord) (hmap : ∀ u ∈ U, y + u ∈ V)
    {q : PlaneCoord → ℝ} (hq : LocallyIntegrableOn q V volume) :
    LocallyIntegrableOn (fun u => q (y + u)) U volume := by
  have hmp : MeasurePreserving (fun u : PlaneCoord => y + u) volume volume :=
    measurePreserving_add_left volume y
  intro x hx
  obtain ⟨s, hs, hint⟩ := hq (y + x) (hmap x hx)
  have hcont : Continuous (fun u : PlaneCoord => y + u) := continuous_const.add continuous_id
  rcases mem_nhdsWithin.mp hs with ⟨t, ht_open, hxt, hts⟩
  have hmem : (fun u => y + u) ⁻¹' s ∈ 𝓝[U] x := by
    refine Filter.mem_of_superset
      (inter_mem_nhdsWithin U (ht_open.preimage hcont |>.mem_nhds hxt)) ?_
    rintro u ⟨huU, hut⟩
    exact hts ⟨hut, hmap u huU⟩
  refine ⟨(fun u => y + u) ⁻¹' s ∩ U, Filter.inter_mem hmem self_mem_nhdsWithin, ?_⟩
  have hpre : IntegrableOn (fun u => q (y + u)) ((fun u => y + u) ⁻¹' s) volume :=
    (hmp.integrableOn_comp_preimage (Homeomorph.addLeft y).measurableEmbedding).mpr hint
  exact hpre.mono_set Set.inter_subset_left

private lemma chartWeakDeriv_comp_add_left {U V : Set PlaneCoord}
    (y : PlaneCoord) (hmap : ∀ u ∈ U, y + u ∈ V)
    (v : PlaneCoord) {f g : PlaneCoord → ℝ} (hfg : chartWeakDeriv V v f g) :
    chartWeakDeriv U v (fun u => f (y + u)) (fun u => g (y + u)) := by
  refine ⟨locallyIntegrableOn_comp_add_left y hmap hfg.1,
    locallyIntegrableOn_comp_add_left y hmap hfg.2.1, fun φ hφ => ?_⟩
  let ψ : PlaneCoord → ℝ := fun z => φ (z - y)
  have hcl_img : IsClosed ((fun u : PlaneCoord => y + u) '' tsupport φ) :=
    (Homeomorph.addLeft y).isClosed_image.mpr isClosed_closure
  have hsub_img : tsupport ψ ⊆ (fun u => y + u) '' tsupport φ := by
    refine closure_minimal ?_ hcl_img
    intro z hz
    exact ⟨z - y, subset_closure hz, add_sub_cancel y z⟩
  have hψ_tsupp : tsupport ψ ⊆ V :=
    hsub_img.trans fun _ ⟨u, hu, heq⟩ => heq ▸ hmap u (hφ.2.2 hu)
  have hψ : IsChartTestFunction V ψ :=
    ⟨fun m => (hφ.1 m).comp (contDiff_id.sub contDiff_const),
     (hφ.2.1.image (continuous_const.add continuous_id)).of_isClosed_subset
       isClosed_closure hsub_img,
     hψ_tsupp⟩
  have hfdψ : ∀ z, fderiv ℝ ψ z = fderiv ℝ φ (z - y) := fun z => by
    have heq : ψ = fun w => φ (w + -y) := by funext w; simp [ψ, sub_eq_add_neg]
    rw [heq, sub_eq_add_neg]
    exact fderiv_comp_add_right (-y)
  have hkey := hfg.2.2 ψ hψ
  have hzero1 : ∀ u ∉ U, f (y + u) * (fderiv ℝ φ u) v = 0 := fun u hu => by
    have : (fderiv ℝ φ u) v = 0 :=
      image_eq_zero_of_nmem_tsupport (f := fun x => (fderiv ℝ φ x) v)
        (fun hm => hu (hφ.2.2 (tsupport_fderiv_apply_subset v hm)))
    simp [this]
  have hzero1' : ∀ z ∉ V, f z * (fderiv ℝ ψ z) v = 0 := fun z hz => by
    have : (fderiv ℝ ψ z) v = 0 :=
      image_eq_zero_of_nmem_tsupport (f := fun x => (fderiv ℝ ψ x) v)
        (fun hm => hz (hψ_tsupp (tsupport_fderiv_apply_subset v hm)))
    simp [this]
  have hzero2 : ∀ u ∉ U, g (y + u) * φ u = 0 := fun u hu => by
    simp [image_eq_zero_of_nmem_tsupport (fun hm => hu (hφ.2.2 hm))]
  have hzero2' : ∀ z ∉ V, g z * ψ z = 0 := fun z hz => by
    simp [image_eq_zero_of_nmem_tsupport (fun hm => hz (hψ_tsupp hm))]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero1,
    setIntegral_eq_integral_of_forall_compl_eq_zero hzero2]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero1',
    setIntegral_eq_integral_of_forall_compl_eq_zero hzero2'] at hkey
  have h1 : (∫ u, f (y + u) * (fderiv ℝ φ u) v) = ∫ z, f z * (fderiv ℝ ψ z) v := by
    have hshift := integral_add_left_eq_self (μ := (volume : Measure PlaneCoord))
      (fun z => f z * (fderiv ℝ ψ z) v) y
    rw [← hshift]
    congr 1; funext u; simp [hfdψ]
  have h2 : (∫ u, g (y + u) * φ u) = ∫ z, g z * ψ z := by
    have hshift := integral_add_left_eq_self (μ := (volume : Measure PlaneCoord))
      (fun z => g z * ψ z) y
    rw [← hshift]
    congr 1; funext u; simp [ψ]
  rw [h1, h2, hkey]

theorem hasCovJet_comp_add_left {ι : Type*} [Fintype ι] {U V : Set PlaneCoord}
    (hU : IsOpen U) (hV : IsOpen V) (y : PlaneCoord) (hmap : ∀ u ∈ U, y + u ∈ V)
    {k : ℕ} {h : PlaneCoord → ι → ℝ} {G : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hG : HasCovJet V 0 k h G) :
    HasCovJet U 0 k (fun u => h (y + u)) (fun w u => G w (y + u)) := by
  intro w hw
  induction w with
  | nil =>
    exact ae_comp_add_left hU hV y hmap (hG [] hw)
  | cons d w' ih =>
    rcases hG (d :: w') hw with ⟨mid, hmid, hd⟩
    refine ⟨fun u => G w' (y + u), ih (Nat.le_of_succ_le hw), ?_⟩
    refine (chartWeakCovDeriv_zero_iff (U := U) d _ _).mpr fun i => ?_
    have heq : G w' =ᵐ[volume.restrict V] mid :=
      chartWeakCovWord_zero_ae_unique hV w' (EventuallyEq.rfl (f := h))
        (hG w' (Nat.le_of_succ_le hw)) hmid
    have heqi : (fun x => G w' x i) =ᵐ[volume.restrict V] (fun x => mid x i) :=
      heq.mono fun x hx => congrFun hx i
    have hd' : chartWeakDeriv V (planeDir d) (fun x => G w' x i) (fun x => G (d :: w') x i) :=
      chartWeakDeriv_congr heqi.symm EventuallyEq.rfl
        ((chartWeakCovDeriv_zero_iff (U := V) d mid (G (d :: w'))).mp hd i)
    exact chartWeakDeriv_comp_add_left (U := U) (V := V)
      (f := fun x => G w' x i) (g := fun x => G (d :: w') x i) y hmap (planeDir d) hd'

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
