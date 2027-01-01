import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtSurj.Rep
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.CylShift

/-!
# Window Restriction of Cylindrical End Sobolev Functions

Restricts an `IsEndSobolev r k f` function on a cylindrical strip `r.strip` to the open window
`endWindow r = {y | -1 < y 0 ∧ y 0 < 2 ∧ y ∈ r.strip}`, proving `IsChartSobolev (endWindow r) k 2 f`.
-/

noncomputable section
open scoped Manifold ContDiff Topology ENNReal BigOperators
open MeasureTheory Set Metric Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtSurj

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 2000

def endWindow (r : CylinderRegion) : Set PlaneCoord :=
  {y | -1 < y 0 ∧ y 0 < 2 ∧ y ∈ r.strip}

lemma isOpen_endWindow (r : CylinderRegion) : IsOpen (endWindow r) := by
  have h0 : Continuous fun y : PlaneCoord => y 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  exact (isOpen_lt continuous_const h0).inter
    ((isOpen_lt h0 continuous_const).inter r.isOpen_strip)

private lemma fderiv_eq_zero_of_nmem_tsupport {φ : PlaneCoord → ℝ} {x : PlaneCoord}
    (hx : x ∉ tsupport φ) : fderiv ℝ φ x = 0 := by
  have h0 : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hx) fun y hy =>
      image_eq_zero_of_nmem_tsupport hy
  rw [h0.fderiv_eq, fderiv_const]; rfl

private lemma chartWeakDeriv_mono {U V : Set PlaneCoord} (hsub : U ⊆ V) {v : PlaneCoord}
    {f g : PlaneCoord → ℝ} (hfg : chartWeakDeriv V v f g) :
    chartWeakDeriv U v f g := by
  refine ⟨hfg.1.mono_set hsub, hfg.2.1.mono_set hsub, fun φ hφ => ?_⟩
  have hφV : IsChartTestFunction V φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hsub⟩
  have hkey := hfg.2.2 φ hφV
  have hz1 : ∀ x ∉ U, f x * (fderiv ℝ φ x) v = 0 := fun x hx => by
    rw [fderiv_eq_zero_of_nmem_tsupport (fun hm => hx (hφ.2.2 hm))]; simp
  have hz1' : ∀ x ∉ V, f x * (fderiv ℝ φ x) v = 0 := fun x hx => hz1 x (fun h => hx (hsub h))
  have hz2 : ∀ x ∉ U, g x * φ x = 0 := fun x hx => by
    simp [image_eq_zero_of_nmem_tsupport (fun hm => hx (hφ.2.2 hm))]
  have hz2' : ∀ x ∉ V, g x * φ x = 0 := fun x hx => hz2 x (fun h => hx (hsub h))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz1,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz2]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz1',
    setIntegral_eq_integral_of_forall_compl_eq_zero hz2'] at hkey
  exact hkey

private lemma chartWeakDerivWord_mono {U V : Set PlaneCoord} (hsub : U ⊆ V) :
    ∀ (w : List PlaneCoord) {f g : PlaneCoord → ℝ},
      chartWeakDerivWord V w f g → chartWeakDerivWord U w f g
  | [], _, _, h => ae_restrict_of_ae_restrict_of_subset hsub h
  | _ :: w, _, _, ⟨mid, h1, h2⟩ =>
      ⟨mid, chartWeakDerivWord_mono hsub w h1, chartWeakDeriv_mono hsub h2⟩

private lemma locallyIntegrableOn_comp_add_right {U V : Set PlaneCoord} (y : PlaneCoord)
    (hmap : ∀ u ∈ U, u + y ∈ V) {q : PlaneCoord → ℝ} (hq : LocallyIntegrableOn q V volume) :
    LocallyIntegrableOn (fun u => q (u + y)) U volume := by
  have hmp : MeasurePreserving (fun u : PlaneCoord => u + y) volume volume :=
    measurePreserving_add_right volume y
  intro x hx
  obtain ⟨s, hs, hint⟩ := hq (x + y) (hmap x hx)
  rcases mem_nhdsWithin.mp hs with ⟨t, ht_open, hxt, hts⟩
  have hmem : (fun u => u + y) ⁻¹' s ∈ 𝓝[U] x := by
    refine Filter.mem_of_superset
      (inter_mem_nhdsWithin U ((ht_open.preimage (continuous_id.add continuous_const)).mem_nhds hxt)) ?_
    rintro u ⟨huU, hut⟩
    exact hts ⟨hut, hmap u huU⟩
  refine ⟨(fun u => u + y) ⁻¹' s ∩ U, Filter.inter_mem hmem self_mem_nhdsWithin, ?_⟩
  exact ((hmp.integrableOn_comp_preimage (Homeomorph.addRight y).measurableEmbedding).mpr
    hint).mono_set Set.inter_subset_left

private lemma chartWeakDeriv_comp_add_right {U V : Set PlaneCoord} (y : PlaneCoord)
    (hmap : ∀ u ∈ U, u + y ∈ V) (v : PlaneCoord) {f g : PlaneCoord → ℝ}
    (hfg : chartWeakDeriv V v f g) :
    chartWeakDeriv U v (fun u => f (u + y)) (fun u => g (u + y)) := by
  refine ⟨locallyIntegrableOn_comp_add_right y hmap hfg.1,
    locallyIntegrableOn_comp_add_right y hmap hfg.2.1, fun φ hφ => ?_⟩
  let ψ : PlaneCoord → ℝ := fun z => φ (z - y)
  have hcl : IsClosed ((fun u : PlaneCoord => u + y) '' tsupport φ) :=
    (Homeomorph.addRight y).isClosed_image.mpr isClosed_closure
  have hsub_img : tsupport ψ ⊆ (fun u => u + y) '' tsupport φ :=
    closure_minimal (fun z hz => ⟨z - y, subset_closure hz, sub_add_cancel z y⟩) hcl
  have hψ_tsupp : tsupport ψ ⊆ V :=
    hsub_img.trans fun _ ⟨u, hu, heq⟩ => heq ▸ hmap u (hφ.2.2 hu)
  have hψ : IsChartTestFunction V ψ :=
    ⟨fun m => (hφ.1 m).comp (contDiff_id.sub contDiff_const),
     (hφ.2.1.image (continuous_id.add continuous_const)).of_isClosed_subset isClosed_closure hsub_img,
     hψ_tsupp⟩
  have hfdψ : ∀ z, fderiv ℝ ψ z = fderiv ℝ φ (z - y) := fun z => by
    have heq : ψ = fun w => φ (w + -y) := by funext w; simp [ψ, sub_eq_add_neg]
    rw [heq, sub_eq_add_neg]; exact fderiv_comp_add_right (-y)
  have hkey := hfg.2.2 ψ hψ
  have hz1 : ∀ u ∉ U, f (u + y) * (fderiv ℝ φ u) v = 0 := fun u hu => by
    rw [fderiv_eq_zero_of_nmem_tsupport (fun hm => hu (hφ.2.2 hm))]; simp
  have hz1' : ∀ z ∉ V, f z * (fderiv ℝ ψ z) v = 0 := fun z hz => by
    rw [fderiv_eq_zero_of_nmem_tsupport (fun hm => hz (hψ_tsupp hm))]; simp
  have hz2 : ∀ u ∉ U, g (u + y) * φ u = 0 := fun u hu => by
    simp [image_eq_zero_of_nmem_tsupport (fun hm => hu (hφ.2.2 hm))]
  have hz2' : ∀ z ∉ V, g z * ψ z = 0 := fun z hz => by
    simp [image_eq_zero_of_nmem_tsupport (fun hm => hz (hψ_tsupp hm))]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz1,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz2]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz1',
    setIntegral_eq_integral_of_forall_compl_eq_zero hz2'] at hkey
  have h1 : (∫ u, f (u + y) * (fderiv ℝ φ u) v) = ∫ z, f z * (fderiv ℝ ψ z) v := by
    rw [← integral_add_right_eq_self (μ := (volume : Measure PlaneCoord))
      (fun z => f z * (fderiv ℝ ψ z) v) y]
    congr 1; funext u; simp [hfdψ]
  have h2 : (∫ u, g (u + y) * φ u) = ∫ z, g z * ψ z := by
    rw [← integral_add_right_eq_self (μ := (volume : Measure PlaneCoord))
      (fun z => g z * ψ z) y]
    congr 1; funext u; simp [ψ]
  rw [h1, h2]; exact hkey

private lemma chartWeakDerivWord_comp_add_right {U V : Set PlaneCoord} (hU : IsOpen U)
    (hV : IsOpen V) (y : PlaneCoord) (hmap : ∀ u ∈ U, u + y ∈ V) :
    ∀ (w : List PlaneCoord) {f g : PlaneCoord → ℝ},
      chartWeakDerivWord V w f g →
      chartWeakDerivWord U w (fun u => f (u + y)) (fun u => g (u + y))
  | [], _, _, h => by
    have hmp := measurePreserving_add_right (volume : Measure PlaneCoord) y
    have h1 := (ae_restrict_iff' hV.measurableSet).mp h
    exact (ae_restrict_iff' hU.measurableSet).mpr
      ((hmp.quasiMeasurePreserving.ae h1).mono fun u hu huU => hu (hmap u huU))
  | v :: w, _, _, ⟨mid, h1, h2⟩ =>
      ⟨fun u => mid (u + y), chartWeakDerivWord_comp_add_right hU hV y hmap w h1,
        chartWeakDeriv_comp_add_right y hmap v h2⟩

lemma isEndPeriodic_intShift {r : CylinderRegion} {f : PlaneCoord → ℝ}
    (hper : IsEndPeriodic r f) (n : ℤ) :
    (fun y => f (y + intShift n)) =ᵐ[volume.restrict r.strip] f := by
  have hshift : ∀ (m : ℤ) {g₁ g₂ : PlaneCoord → ℝ},
      g₁ =ᵐ[volume.restrict r.strip] g₂ →
      (fun y => g₁ (y + intShift m)) =ᵐ[volume.restrict r.strip] (fun y => g₂ (y + intShift m)) := by
    intro m g₁ g₂ h
    have hmp := measurePreserving_add_right (volume : Measure PlaneCoord) (intShift m)
    have h1 := (ae_restrict_iff' r.isOpen_strip.measurableSet).mp h
    exact (ae_restrict_iff' r.isOpen_strip.measurableSet).mpr
      ((hmp.quasiMeasurePreserving.ae h1).mono fun u hu huS =>
        hu ((mem_strip_add_intShift r m u).mpr huS))
  induction n using Int.induction_on with
  | hz => simp [intShift_zero]
  | hp k ih =>
    have hstep : (fun y => f (y + intShift ((k : ℤ) + 1))) =ᵐ[volume.restrict r.strip]
        (fun y => f (y + intShift (k : ℤ))) :=
      (hshift (k : ℤ) hper).mono fun y hy => by
        have heq : y + intShift ((k : ℤ) + 1) = y + intShift (k : ℤ) + planeDir 0 := by
          rw [intShift_add, intShift_one, add_assoc]
        simpa [heq] using hy
    exact hstep.trans ih
  | hn k ih =>
    have hstep : (fun y => f (y + intShift (-(k : ℤ) - 1))) =ᵐ[volume.restrict r.strip]
        (fun y => f (y + intShift (-(k : ℤ)))) :=
      (hshift (-(k : ℤ) - 1) hper).symm.mono fun y hy => by
        have heq : y + intShift (-(k : ℤ) - 1) + planeDir 0 = y + intShift (-(k : ℤ)) := by
          rw [add_assoc, ← intShift_one, ← intShift_add]; ring_nf
        simpa [heq] using hy
    exact hstep.trans ih

lemma isChartSobolev_of_isEndSobolev_window {r : CylinderRegion} {k : ℕ} (hk : 1 ≤ k)
    {f : PlaneCoord → ℝ} (hf : IsEndSobolev r k f) :
    IsChartSobolev (endWindow r) k 2 f := by
  rcases hf with ⟨hper, G, hG⟩
  refine ⟨G, fun ab hab => ?_⟩
  have hstrip_sub : endWindow r ⊆ r.strip := fun _ h => h.2.2
  refine ⟨chartWeakDerivWord_mono hstrip_sub _ (hG ab hab).1, ?_⟩
  have hG_per : IsEndPeriodic r (G ab) := by
    have hmap : ∀ u ∈ r.strip, u + planeDir 0 ∈ r.strip := fun u hu => by
      simpa [intShift_one] using (mem_strip_add_intShift r 1 u).mpr hu
    have h1 := chartWeakDerivWord_comp_add_right r.isOpen_strip r.isOpen_strip (planeDir 0) hmap
      (chartDirectionWord ab) (hG ab hab).1
    exact weakWordUnique_ae r.strip r.isOpen_strip (chartDirectionWord ab)
      (fun u => f (u + planeDir 0)) f (fun u => G ab (u + planeDir 0)) (G ab)
      hper h1 (hG ab hab).1
  haveI : SecondCountableTopology PlaneCoord :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isInducing.secondCountableTopology
  have haesm : AEStronglyMeasurable (G ab) (volume.restrict (endWindow r)) := by
    by_cases h0 : ab = (0, 0)
    · subst h0
      have h10 : (1, 0) ∈ chartMultiIndices k := by simp [chartMultiIndices]; omega
      have hw10 := (hG (1, 0) h10).1
      have hword : chartDirectionWord (1, 0) = [planeDir 0] := by simp [chartDirectionWord]
      rw [chartWeakDerivMulti, hword, chartWeakDerivWord] at hw10
      rcases hw10 with ⟨mid, hmid, hd⟩
      have h00 : f =ᵐ[volume.restrict r.strip] G (0, 0) := (hG (0, 0) hab).1
      have hae : mid =ᵐ[volume.restrict r.strip] G (0, 0) := hmid.symm.trans h00
      exact (hd.1.aestronglyMeasurable.congr hae).mono_measure
        (Measure.restrict_mono hstrip_sub le_rfl)
    · have hne : chartDirectionWord ab ≠ [] := by
        intro hemp
        have hlen : (chartDirectionWord ab).length = 0 := by rw [hemp]; rfl
        simp [chartDirectionWord] at hlen
        exact h0 (Prod.ext hlen.1 hlen.2)
      obtain ⟨v, w, hvw⟩ := List.exists_cons_of_ne_nil hne
      have hw := (hG ab hab).1
      rw [chartWeakDerivMulti, hvw, chartWeakDerivWord] at hw
      rcases hw with ⟨_, _, hd⟩
      exact hd.2.1.aestronglyMeasurable.mono_measure (Measure.restrict_mono hstrip_sub le_rfl)
  refine ⟨haesm, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) ENNReal.ofNat_ne_top]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  let S : ℤ → Set PlaneCoord := fun m => {y | (m : ℝ) ≤ y 0 ∧ y 0 < (m : ℝ) + 1 ∧ y ∈ r.strip}
  have hS0_sub : S 0 ⊆ r.period := fun y ⟨h1, h2, h3⟩ => by
    cases r with
    | positive a => exact ⟨by simpa using h1, by simpa using h2, le_of_lt h3⟩
    | negative b => exact ⟨by simpa using h1, by simpa using h2, le_of_lt h3⟩
    | finite a b => exact ⟨by simpa using h1, by simpa using h2, le_of_lt h3.1, le_of_lt h3.2⟩
  have hSm_le : ∀ m : ℤ,
      ∫⁻ y in S m, ‖G ab y‖ₑ ^ (2 : ℝ) ≤ ∫⁻ z in r.period, ‖G ab z‖ₑ ^ (2 : ℝ) := fun m => by
    have hae : (fun y => G ab (y + intShift (-m))) =ᵐ[volume.restrict (S m)] G ab :=
      ae_restrict_of_ae_restrict_of_subset (fun _ h => h.2.2) (isEndPeriodic_intShift hG_per (-m))
    have heq1 : ∫⁻ y in S m, ‖G ab y‖ₑ ^ (2 : ℝ) =
        ∫⁻ y in S m, ‖G ab (y + intShift (-m))‖ₑ ^ (2 : ℝ) :=
      lintegral_congr_ae (hae.symm.mono fun y hy => congrArg (fun x => ‖x‖ₑ ^ (2 : ℝ)) hy)
    have hpre : (fun y => y + intShift (-m)) ⁻¹' S 0 = S m := by
      ext y
      simp only [S, mem_preimage, mem_setOf_eq, PiLp.add_apply, intShift_apply_zero,
        Int.cast_neg, Int.cast_zero, zero_add]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨by linarith, by linarith, (mem_strip_add_intShift r (-m) y).mp h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨by linarith, by linarith, (mem_strip_add_intShift r (-m) y).mpr h3⟩
    have hmp := measurePreserving_add_right (volume : Measure PlaneCoord) (intShift (-m))
    rw [heq1, ← hpre]
    have hchg := hmp.setLIntegral_comp_preimage_emb
      (Homeomorph.addRight (intShift (-m))).measurableEmbedding
      (fun z => ‖G ab z‖ₑ ^ (2 : ℝ)) (S 0)
    rw [hchg]
    exact lintegral_mono_set hS0_sub
  have hcover : endWindow r ⊆ S (-1) ∪ (S 0 ∪ S 1) := by
    intro y ⟨h1, h2, h3⟩
    by_cases hc0 : y 0 < 0
    · exact Or.inl ⟨by norm_num; linarith, by norm_num; exact hc0, h3⟩
    · by_cases hc1 : y 0 < 1
      · exact Or.inr (Or.inl ⟨by norm_num; linarith, by norm_num; exact hc1, h3⟩)
      · exact Or.inr (Or.inr ⟨by norm_num; linarith, by norm_num; exact h2, h3⟩)
  have hfin : ∫⁻ z in r.period, ‖G ab z‖ₑ ^ (2 : ℝ) < ⊤ := (hG ab hab).2
  have hle : ∫⁻ y in endWindow r, ‖G ab y‖ₑ ^ (2 : ℝ) ≤
      (∫⁻ y in S (-1), ‖G ab y‖ₑ ^ (2 : ℝ)) +
      ((∫⁻ y in S 0, ‖G ab y‖ₑ ^ (2 : ℝ)) + (∫⁻ y in S 1, ‖G ab y‖ₑ ^ (2 : ℝ))) :=
    (lintegral_mono_set hcover).trans ((lintegral_union_le _ _ _).trans
      (add_le_add_left (lintegral_union_le _ _ _) _))
  exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨lt_of_le_of_lt (hSm_le (-1)) hfin,
    ENNReal.add_lt_top.mpr ⟨lt_of_le_of_lt (hSm_le 0) hfin, lt_of_le_of_lt (hSm_le 1) hfin⟩⟩)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtSurj
