import ImplicitAtlas.Specs.Full.HF.TrajCompactSplit
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit.Energy
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.PotentialDrop

/-!
# Activity Measure, Concentration, Potential, and Maximizer for Floer Trajectories

Establishes the exact measure-theoretic properties of `floerActivityOn = floerEnergyOn + morseVariationOn`
and the concentration/potential/maximizer machinery for `FloerMarkedSeq D x`:
1. `cylinder_const_of_bubble`: on every bubble branch `c ≠ T.main (T.pieceOf c)`, `T.cylinder i c`
   is constant (via Liouville's theorem on `AN.RiemannSphere`), so `a.building.map i c` satisfies
   `Limit.CR (tameJAt σ p) AN.riemannSphereSurface`.
2. `bubbleBranchEnergyOn_eq_localEnergy`: for every solved trajectory `a` and bubble branch `c`,
   `bubbleBranchEnergyOn σ a.toData c S = GW.localEnergy (tameJAt σ p) (a.building.map i c ∘ OnePoint.some) {z | (c, OnePoint.some z) ∈ S}`.
3. `floerActivityMeasure`: genuine atomless finite Borel `Measure a.tree.Preimage` agreeing with
   `floerActivityOn σ a.toData` on every measurable set, bounded above by `Emax + n`.
4. `chartActivityMeasure`: pullback of `floerActivityMeasure` along any open embedding
   `Ψ : U ⊆ ℂ → a.tree.Preimage`, producing an atomless finite `Measure ℂ` for direct input to
   `MinRadius.exists_min_radius_disc` and `MinRadius.mu_image_le_of_min_radius`.
5. `subSeq`, `ballActivity`, `concentration`, `potential`, `ActivityQuantized`,
   `forget_fiber_concentration_le`, `exists_concentration_of_not_noConcentration`,
   `exists_maximizer`, `exists_concentration_stable_subseq`, and `potential_lt_of_bubble_data`.
-/

noncomputable section

open scoped Manifold Topology ContDiff ENNReal NNReal
open Set Filter MeasureTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.ActivityMeasure

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajectoriesSplit
open ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.PotentialDrop

/-! ### Fast explicit instances avoiding typeclass search timeouts -/

private lemma t2Space_real_fast : T2Space ℝ :=
  ⟨fun x y hne => by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨Set.Iio ((x + y) / 2), Set.Ioi ((x + y) / 2), isOpen_Iio, isOpen_Ioi,
        show x < (x + y) / 2 by linarith only [h],
        show (x + y) / 2 < y by linarith only [h],
        Set.disjoint_left.2 fun z hz1 hz2 => by
          simp only [Set.mem_Iio, Set.mem_Ioi] at hz1 hz2; linarith only [hz1, hz2]⟩
    · exact ⟨Set.Ioi ((x + y) / 2), Set.Iio ((x + y) / 2), isOpen_Ioi, isOpen_Iio,
        show (x + y) / 2 < x by linarith only [h],
        show y < (x + y) / 2 by linarith only [h],
        Set.disjoint_left.2 fun z hz1 hz2 => by
          simp only [Set.mem_Iio, Set.mem_Ioi] at hz1 hz2; linarith only [hz1, hz2]⟩⟩

private lemma sigmaFinite_volume_real_fast : SigmaFinite (volume : Measure ℝ) :=
  ⟨⟨{ set := fun m : ℕ => Set.Icc (-(m : ℝ)) (m : ℝ)
      set_mem := fun _ => trivial
      finite := fun m => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
      spanning := by
        ext x; simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true]
        obtain ⟨m, hm⟩ := exists_nat_gt |x|
        rw [abs_lt] at hm
        exact ⟨m, hm.1.le, hm.2.le⟩ }⟩⟩

private lemma volume_subsingleton_prod {S : Set (ℝ × ℝ)} (hS : S.Subsingleton) :
    (volume : Measure (ℝ × ℝ)) S = 0 := by
  haveI : SigmaFinite (volume : Measure ℝ) := sigmaFinite_volume_real_fast
  rcases hS.eq_empty_or_singleton with rfl | ⟨p, rfl⟩
  · simp
  · have h : ({p} : Set (ℝ × ℝ)) = {p.1} ×ˢ {p.2} := by ext ⟨x, y⟩; simp [Prod.ext_iff]
    rw [h, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma volume_complex_singleton (z : ℂ) : (volume : Measure ℂ) {z} = 0 := by
  haveI : SigmaFinite (volume : Measure ℝ) := sigmaFinite_volume_real_fast
  haveI : T2Space ℝ := t2Space_real_fast
  have hpre : Complex.measurableEquivRealProd ⁻¹' ({(z.re, z.im)} : Set (ℝ × ℝ)) = {z} := by
    ext w; simp [Complex.ext_iff]
  have hprod : ({(z.re, z.im)} : Set (ℝ × ℝ)) = {z.re} ×ˢ {z.im} := by
    ext ⟨a, b⟩; simp [Prod.ext_iff]
  have hmeas : MeasurableSet ({(z.re, z.im)} : Set (ℝ × ℝ)) := by
    rw [hprod]
    exact isClosed_singleton.measurableSet.prod isClosed_singleton.measurableSet
  rw [← hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage hmeas.nullMeasurableSet]
  exact volume_subsingleton_prod Set.subsingleton_singleton

private lemma volume_subsingleton_complex {S : Set ℂ} (hS : S.Subsingleton) :
    (volume : Measure ℂ) S = 0 := by
  rcases hS.eq_empty_or_singleton with rfl | ⟨z, rfl⟩
  · simp
  · exact volume_complex_singleton z

/-! ### Section 1: Bubble-branch constancy and exact `localEnergy` representation -/

private lemma dense_range_onePoint_some :
    Dense (Set.range (OnePoint.some : ℂ → AN.RiemannSphere)) := by
  have heq : Set.range (OnePoint.some : ℂ → AN.RiemannSphere) = {OnePoint.infty}ᶜ := by
    ext z
    induction z using OnePoint.rec with
    | infty => simp
    | coe w => simp
  rw [heq]
  intro z
  induction z using OnePoint.rec with
  | coe w => exact subset_closure (OnePoint.coe_ne_infty w)
  | infty =>
    rw [mem_closure_iff_nhds]
    intro U hU
    rw [OnePoint.nhds_infty_eq, Filter.mem_sup, Filter.mem_map] at hU
    have hle_cc : cocompact ℂ ≤ coclosedCompact ℂ :=
      le_iInf fun s => le_iInf fun _ => le_iInf fun hs => iInf_le_of_le s (iInf_le_of_le hs le_rfl)
    obtain ⟨K, hKc, hKU⟩ := Filter.mem_cocompact.1 (hle_cc hU.1)
    have hne : (Kᶜ : Set ℂ).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
      have huniv : (Set.univ : Set ℂ) = K := hempty.symm
      haveI : CompactSpace ℂ := isCompact_univ_iff.1 (huniv ▸ hKc)
      exact not_compactSpace_iff.2 inferInstance ‹CompactSpace ℂ›
    obtain ⟨w, hw⟩ := hne
    exact ⟨OnePoint.some w, hKU hw, OnePoint.coe_ne_infty w⟩

/-- On a bubble branch `c ≠ T.main (T.pieceOf c)`, the holomorphic cylinder coordinate
`T.cylinder i c : AN.RiemannSphere → AN.Cylinder` is constant (Liouville's theorem). -/
theorem cylinder_const_of_bubble {k : ℕ} (T : AN.FloerCylinderTree k) (c : T.Branch)
    (hc : c ≠ T.main (T.pieceOf c)) (x y : AN.RiemannSphere) :
    T.cylinder (T.pieceOf c) c x = T.cylinder (T.pieceOf c) c y := by
  classical
  let i := T.pieceOf c
  let f : AN.RiemannSphere → ℂ := fun z => (T.cylinder i c z).coord
  have hdom : AN.cylinderDomain T.main T.negEnd T.posEnd i c = Set.univ := by
    unfold AN.cylinderDomain
    exact if_neg hc
  have hf_mdiff : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f := by
    have h1 := T.cylinder_holomorphic i c rfl
    rw [hdom] at h1
    exact mdifferentiableOn_univ.1 h1
  have hf_cont : Continuous f := hf_mdiff.continuous
  let g : ℂ → ℂ := f ∘ OnePoint.some
  have hg_diff : Differentiable ℂ g := by
    intro w
    have h1 := hf_mdiff (OnePoint.some w)
    have hch : chartAt ℂ (OnePoint.some w : AN.RiemannSphere) = AN.RiemannSphere.chart0 := by
      show (if (OnePoint.some w : AN.RiemannSphere) = OnePoint.infty then
        AN.RiemannSphere.chartInf else AN.RiemannSphere.chart0) = _
      rw [if_neg (OnePoint.coe_ne_infty w)]
    rw [mdifferentiableAt_iff] at h1
    have h2 := h1.2
    simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend_coe,
      modelWithCornersSelf_coe, PartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, hch,
      AN.RiemannSphere.chart0_apply, AN.RiemannSphere.chart0_symm_apply,
      AN.RiemannSphere.toC, range_id, differentiableWithinAt_univ, chartAt_self_eq,
      PartialHomeomorph.refl_apply, PartialHomeomorph.refl_symm] at h2
    exact h2
  have hg_bdd : Bornology.IsBounded (Set.range g) :=
    (isCompact_range hf_cont).isBounded.subset (Set.range_comp_subset_range _ _)
  have hg_const : ∀ w₁ w₂ : ℂ, g w₁ = g w₂ := fun w₁ w₂ =>
    hg_diff.apply_eq_apply_of_bounded hg_bdd w₁ w₂
  have hf_const : ∀ z : AN.RiemannSphere, f z = f (OnePoint.some 0) := by
    have heq_fun : f = fun _ => f (OnePoint.some 0) :=
      Continuous.ext_on dense_range_onePoint_some hf_cont continuous_const
        (by rintro _ ⟨w, rfl⟩; exact hg_const w 0)
    intro z
    exact congrFun heq_fun z
  exact AN.Cylinder.coord_injective ((hf_const x).trans (hf_const y).symm)

/-- On any bubble branch `c ≠ a.tree.main (a.tree.pieceOf c)` of a solved `FloerTrajectory`,
`a.building.map i c` satisfies the `J^σ(p)`-holomorphic Cauchy–Riemann condition `Limit.CR`. -/
theorem bubble_cr_of_equation {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
    {n k : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (a : FloerTrajectory σ γm γp k) (c : a.tree.Branch) (hc : c ≠ a.tree.main (a.tree.pieceOf c)) :
    let i := a.tree.pieceOf c
    let p := a.line.line i (a.tree.cylinder i c (default : AN.RiemannSphere)).2
    CR (tameJAt σ p) AN.riemannSphereSurface (a.building.map i c) := by
  intro i p
  have hdom : AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c = Set.univ := by
    unfold AN.cylinderDomain; exact if_neg hc
  have hsm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (a.building.map i c) := by
    have h1 := a.building.map_smooth i c rfl
    rw [hdom] at h1
    exact contMDiffOn_univ.1 h1
  refine ⟨hsm, fun x v => ?_⟩
  have hconst : ∀ y : AN.RiemannSphere, a.tree.cylinder i c y = a.tree.cylinder i c default :=
    fun y => cylinder_const_of_bubble a.tree c hc y default
  have hcd0 : ∀ w : ℂ, cylinderDifferential a.tree i c x w = (0, 0) := by
    intro w
    unfold cylinderDifferential
    dsimp only
    have hZ : (fun y : AN.RiemannSphere => (a.tree.cylinder i c y).coord) =
        fun _ => (a.tree.cylinder i c default).coord :=
      funext fun y => congrArg AN.Cylinder.coord (hconst y)
    rw [hZ, mfderiv_const]
    change (((0 : ℂ) / (a.tree.cylinder i c x).coord).im,
      ((0 : ℂ) / (a.tree.cylinder i c x).coord).re) = (0, 0)
    simp
  have heq := a.equation i c rfl x (by rw [hdom]; trivial) v
  have heq1 := congrArg Prod.fst heq
  simp only [hcd0, floerJ, cylinderJ, cylinderA, zero_smul, sub_self, smul_zero, add_zero] at heq1
  rw [hconst x] at heq1
  exact heq1.symm

/-- On a bubble branch of a solved trajectory, `bubbleBranchEnergyOn` equals `GW.localEnergy` on
the affine chart `OnePoint.some : ℂ → AN.RiemannSphere` for every measurable subset `S`. -/
theorem bubbleBranchEnergyOn_eq_localEnergy {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
    {n k : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (a : FloerTrajectory σ γm γp k) (c : a.tree.Branch) (hc : c ≠ a.tree.main (a.tree.pieceOf c))
    {S : Set a.tree.Preimage} (hS : MeasurableSet {z : ℂ | (c, OnePoint.some z) ∈ S}) :
    let i := a.tree.pieceOf c
    let p := a.line.line i (a.tree.cylinder i c (default : AN.RiemannSphere)).2
    bubbleBranchEnergyOn σ a.toData c S =
      GW.localEnergy (tameJAt σ p) (a.building.map i c ∘ OnePoint.some)
        {z : ℂ | (c, OnePoint.some z) ∈ S} := by
  intro i p
  classical
  set J := tameJAt σ p
  set f := a.building.map i c
  set Q : Set ℂ := {z : ℂ | (c, OnePoint.some z) ∈ S}
  have hcr : CR J AN.riemannSphereSurface f := bubble_cr_of_equation a c hc
  have hlam_sm : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (OnePoint.some : ℂ → AN.RiemannSphere) Set.univ := by
    intro w _
    have hch : chartAt ℂ (OnePoint.some w : AN.RiemannSphere) = AN.RiemannSphere.chart0 := by
      show (if (OnePoint.some w : AN.RiemannSphere) = OnePoint.infty then
        AN.RiemannSphere.chartInf else AN.RiemannSphere.chart0) = _
      rw [if_neg (OnePoint.coe_ne_infty w)]
    rw [contMDiffWithinAt_univ, contMDiffAt_iff]
    refine ⟨OnePoint.continuous_coe.continuousAt, ?_⟩
    simp only [extChartAt, PartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
      PartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_id,
      Function.id_comp, hch, AN.RiemannSphere.chart0_apply, AN.RiemannSphere.chart0_symm_apply,
      chartAt_self_eq, PartialHomeomorph.refl_symm, PartialHomeomorph.refl_apply,
      range_id, contDiffWithinAt_univ]
    exact contDiffAt_id
  have hlam_inj : Set.InjOn (OnePoint.some : ℂ → AN.RiemannSphere) Set.univ :=
    fun _ _ _ _ h => OnePoint.coe_injective h
  apply le_antisymm
  · unfold bubbleBranchEnergyOn surfaceEnergy
    refine iSup_le fun t => iSup_le fun V => iSup_le fun hV => iSup_le fun hdisj => ?_
    let W : AN.RiemannSphere → Set ℂ := fun z =>
      V z ∩ ((chartAt ℂ z).target ∩ (chartAt ℂ z).symm ⁻¹' ({OnePoint.infty}ᶜ : Set AN.RiemannSphere))
    have hW_meas : ∀ z ∈ t, MeasurableSet (W z) := fun z hz =>
      (hV z hz).1.inter (((chartAt ℂ z).continuousOn_symm.isOpen_inter_preimage
        (chartAt ℂ z).open_target isOpen_compl_singleton).measurableSet)
    have hW_eq : ∀ z ∈ t, localEnergy J (f ∘ (chartAt ℂ z).symm) (V z) =
        localEnergy J (f ∘ (chartAt ℂ z).symm) (W z) := by
      intro z hz
      unfold localEnergy
      refine setLIntegral_congr ?_
      have hsub : W z ⊆ V z := Set.inter_subset_left
      have hdiff_sub : V z \ W z ⊆ (chartAt ℂ z).target ∩ (chartAt ℂ z).symm ⁻¹' {OnePoint.infty} := by
        intro w ⟨hwV, hwNotW⟩
        have hwt := (hV z hz).2.1 hwV
        refine ⟨hwt, ?_⟩
        by_contra hne
        exact hwNotW ⟨hwV, hwt, hne⟩
      have hsubsingleton : ((chartAt ℂ z).target ∩ (chartAt ℂ z).symm ⁻¹' {OnePoint.infty}).Subsingleton := by
        intro w₁ ⟨h₁t, h₁eq⟩ w₂ ⟨h₂t, h₂eq⟩
        exact (chartAt ℂ z).symm.injOn h₁t h₂t (h₁eq.trans h₂eq.symm)
      have hzero : volume (V z \ W z) = 0 :=
        measure_mono_null hdiff_sub (volume_subsingleton_complex hsubsingleton)
      rw [Filter.EventuallyEq, ae_iff]
      have hset : {x | (x ∈ V z) ≠ (x ∈ W z)} ⊆ V z \ W z := by
        intro x hx
        by_cases hxV : x ∈ V z
        · exact ⟨hxV, fun hxW => hx (by simp [hxV, hxW])⟩
        · have hxW : x ∉ W z := fun h => hxV (hsub h)
          exact absurd (by simp [hxV, hxW]) hx
      exact measure_mono_null hset hzero
    let Qz : AN.RiemannSphere → Set ℂ := fun z =>
      (Set.univ ∩ (OnePoint.some : ℂ → AN.RiemannSphere) ⁻¹' (chartAt ℂ z).source) ∩
        (fun w : ℂ => chartAt ℂ z (OnePoint.some w)) ⁻¹' W z
    have hQz_meas : ∀ z ∈ t, MeasurableSet (Qz z) := by
      intro z hz
      have hopen : IsOpen (Set.univ ∩ (OnePoint.some : ℂ → AN.RiemannSphere) ⁻¹' (chartAt ℂ z).source) :=
        hlam_sm.continuousOn.isOpen_inter_preimage isOpen_univ (chartAt ℂ z).open_source
      exact measurableSet_inter_preimage hopen
        ((chartAt ℂ z).continuousOn.comp (hlam_sm.continuousOn.mono Set.inter_subset_left)
          fun _ hw => hw.2) (hW_meas z hz)
    have hQz_img : ∀ z ∈ t, (fun w : ℂ => chartAt ℂ z (OnePoint.some w)) '' Qz z = W z := by
      intro z _
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩; exact hw.2
      · intro hy
        have hyt : y ∈ (chartAt ℂ z).target := hy.2.1
        have hy_ne : (chartAt ℂ z).symm y ≠ OnePoint.infty := hy.2.2
        obtain ⟨w, hw⟩ : ∃ w : ℂ, OnePoint.some w = (chartAt ℂ z).symm y := by
          cases h : (chartAt ℂ z).symm y with
          | none => exact absurd h hy_ne
          | some w => exact ⟨w, rfl⟩
        have hws : OnePoint.some w ∈ (chartAt ℂ z).source := hw ▸ (chartAt ℂ z).map_target hyt
        have hcw : chartAt ℂ z (OnePoint.some w) = y := by
          change (chartAt ℂ z) (OnePoint.some w) = y
          rw [hw, (chartAt ℂ z).right_inv hyt]
        exact ⟨w, ⟨⟨trivial, hws⟩, Set.mem_preimage.2 (hcw.symm ▸ hy)⟩, hcw⟩
    have hQz_en : ∀ z ∈ t, localEnergy J (f ∘ (chartAt ℂ z).symm) (W z) =
        localEnergy J (f ∘ OnePoint.some) (Qz z) := by
      intro z hz
      rw [← hQz_img z hz]
      exact (localEnergy_chart J hcr isOpen_univ hlam_sm hlam_inj z (hQz_meas z hz)
        fun _ hw => hw.1).2
    have hQz_disj : (t : Set AN.riemannSphereSurface.carrier).PairwiseDisjoint Qz := by
      intro a ha b hb hab
      show Disjoint (Qz a) (Qz b)
      rw [Set.disjoint_left]
      intro w hwa hwb
      have ha_img : OnePoint.some w ∈ (chartAt ℂ a).symm '' V a :=
        ⟨_, hwa.2.1, (chartAt ℂ a).left_inv hwa.1.2⟩
      have hb_img : OnePoint.some w ∈ (chartAt ℂ b).symm '' V b :=
        ⟨_, hwb.2.1, (chartAt ℂ b).left_inv hwb.1.2⟩
      exact Set.disjoint_left.1 (hdisj ha hb hab) ha_img hb_img
    have hQz_sub : ∀ z ∈ t, Qz z ⊆ Q := by
      intro z hz w hw
      have himg : OnePoint.some w ∈ (chartAt ℂ z).symm '' V z :=
        ⟨_, hw.2.1, (chartAt ℂ z).left_inv hw.1.2⟩
      exact (hV z hz).2.2 himg
    calc ∑ z ∈ t, localEnergy J (f ∘ (chartAt ℂ z).symm) (V z)
        = ∑ z ∈ t, localEnergy J (f ∘ OnePoint.some) (Qz z) :=
          Finset.sum_congr rfl fun z hz => (hW_eq z hz).trans (hQz_en z hz)
      _ = localEnergy J (f ∘ OnePoint.some) (⋃ z ∈ t, Qz z) := by
          unfold localEnergy
          exact (lintegral_biUnion_finset hQz_disj hQz_meas _).symm
      _ ≤ localEnergy J (f ∘ OnePoint.some) Q :=
          lintegral_mono_set (Set.iUnion₂_subset hQz_sub)
  · unfold bubbleBranchEnergyOn
    exact localEnergy_le_surfaceEnergy (S := AN.riemannSphereSurface) J f hcr
      (lam := OnePoint.some) (U := Set.univ) (Q := Q) (A := {x : AN.RiemannSphere | (c, x) ∈ S})
      isOpen_univ hlam_sm hlam_inj hS (Set.subset_univ Q) (by rintro _ ⟨w, hw, rfl⟩; exact hw)

/-! ### Section 2: Uniform total Morse variation and activity bound -/

lemma velocity_nonneg {n : ℕ} (x : AN.FloerSimplex n) (j : Fin n) :
    0 ≤ AN.FloerSimplex.velocity x.val j := by
  unfold AN.FloerSimplex.velocity
  have ⟨h0, h1⟩ := x.property.2 j
  exact mul_nonneg Real.pi_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos]))

lemma morseVelocityNorm_nonneg {n : ℕ} (ℓ : ℝ → AN.FloerSimplex n) (s : ℝ) :
    0 ≤ morseVelocityNorm ℓ s :=
  Finset.sum_nonneg fun j _ => velocity_nonneg (ℓ s) j

lemma lintegral_velocity_le {n k : ℕ} (p : AN.FloerMorsePath n k) (i : Fin k) (j : Fin n) :
    ∫⁻ s : ℝ, ENNReal.ofReal (AN.FloerSimplex.velocity (p.line i s).val j) ≤
      ENNReal.ofReal ((AN.FloerSimplex.vertex (p.vertex i.succ)).val j -
        (AN.FloerSimplex.vertex (p.vertex i.castSucc)).val j) := by
  haveI : T2Space ℝ := t2Space_real_fast
  have hcont : Continuous (fun s : ℝ => AN.FloerSimplex.velocity (p.line i s).val j) := by
    unfold AN.FloerSimplex.velocity
    have hsm : Continuous (fun s : ℝ => (p.line i s).val j) :=
      (continuous_apply j).comp (p.smooth i).continuous
    exact continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul hsm))
  have hIcc : ∀ m : ℕ, ∫⁻ s in Set.Ioc (-(m : ℝ)) (m : ℝ),
      ENNReal.ofReal (AN.FloerSimplex.velocity (p.line i s).val j) =
      ENNReal.ofReal ((p.line i (m : ℝ)).val j - (p.line i (-(m : ℝ))).val j) := by
    intro m
    have hle : -(m : ℝ) ≤ (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (hcont.integrableOn_Ioc)
      (Filter.Eventually.of_forall fun s => velocity_nonneg (p.line i s) j)]
    congr 1
    rw [← intervalIntegral.integral_of_le hle]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => p.flow i s j) (hcont.intervalIntegrable _ _)
  have hlim_pos : Tendsto (fun m : ℕ => (p.line i (m : ℝ)).val j) atTop
      (𝓝 ((AN.FloerSimplex.vertex (p.vertex i.succ)).val j)) :=
    ((continuous_apply j).comp continuous_subtype_val).continuousAt.tendsto.comp
      ((p.rightLimit i).comp tendsto_natCast_atTop_atTop)
  have hlim_neg : Tendsto (fun m : ℕ => (p.line i (-(m : ℝ))).val j) atTop
      (𝓝 ((AN.FloerSimplex.vertex (p.vertex i.castSucc)).val j)) :=
    ((continuous_apply j).comp continuous_subtype_val).continuousAt.tendsto.comp
      ((p.leftLimit i).comp (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  have hlim_rhs : Tendsto (fun m : ℕ => ENNReal.ofReal ((p.line i (m : ℝ)).val j - (p.line i (-(m : ℝ))).val j))
      atTop (𝓝 (ENNReal.ofReal ((AN.FloerSimplex.vertex (p.vertex i.succ)).val j -
        (AN.FloerSimplex.vertex (p.vertex i.castSucc)).val j))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hlim_pos.sub hlim_neg)
  let g : ℕ → ℝ → ℝ≥0∞ := fun m =>
    (Set.Ioc (-(m : ℝ)) (m : ℝ)).indicator fun s => ENNReal.ofReal (AN.FloerSimplex.velocity (p.line i s).val j)
  have hg_mono : Monotone g := by
    intro a b hab s
    have hsub : Set.Ioc (-(a : ℝ)) (a : ℝ) ⊆ Set.Ioc (-(b : ℝ)) (b : ℝ) := by
      intro t ⟨h1, h2⟩
      have hab' : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.2 hab
      exact ⟨by linarith only [h1, hab'], by linarith only [h2, hab']⟩
    exact Set.indicator_le_indicator_of_subset hsub (fun _ => zero_le _) s
  have hg_meas : ∀ m, Measurable (g m) := fun m =>
    (ENNReal.continuous_ofReal.measurable.comp hcont.measurable).indicator measurableSet_Ioc
  have hg_sup : ∀ s : ℝ, (⨆ m : ℕ, g m s) = ENNReal.ofReal (AN.FloerSimplex.velocity (p.line i s).val j) := by
    intro s
    apply le_antisymm
    · refine iSup_le fun m => Set.indicator_le_self _ _ s
    · obtain ⟨m, hm⟩ := exists_nat_gt |s|
      refine le_iSup_of_le m ?_
      have hmem : s ∈ Set.Ioc (-(m : ℝ)) (m : ℝ) := by
        rw [abs_lt] at hm
        exact ⟨hm.1, hm.2.le⟩
      simp [g, hmem]
  have hsup_eq : ∫⁻ s : ℝ, ENNReal.ofReal (AN.FloerSimplex.velocity (p.line i s).val j) =
      ⨆ m : ℕ, ∫⁻ s in Set.Ioc (-(m : ℝ)) (m : ℝ),
        ENNReal.ofReal (AN.FloerSimplex.velocity (p.line i s).val j) := by
    calc ∫⁻ s : ℝ, ENNReal.ofReal (AN.FloerSimplex.velocity (p.line i s).val j)
        = ∫⁻ s : ℝ, ⨆ m : ℕ, g m s := by simp_rw [hg_sup]
      _ = ⨆ m : ℕ, ∫⁻ s : ℝ, g m s := MeasureTheory.lintegral_iSup hg_meas hg_mono
      _ = ⨆ m : ℕ, ∫⁻ s in Set.Ioc (-(m : ℝ)) (m : ℝ),
            ENNReal.ofReal (AN.FloerSimplex.velocity (p.line i s).val j) := by
          congr 1; funext m
          exact MeasureTheory.lintegral_indicator measurableSet_Ioc _
  rw [hsup_eq]
  refine iSup_le fun m => ?_
  rw [hIcc m]
  -- Since `t ↦ (p.line i t).val j` is monotone increasing, `(p.line i m) - (p.line i (-m))` is monotone in `m`.
  have hmono_line : Monotone (fun t : ℝ => (p.line i t).val j) :=
    monotone_of_deriv_nonneg (fun s => (p.flow i s j).differentiableAt) fun s => by
      rw [(p.flow i s j).deriv]; exact velocity_nonneg (p.line i s) j
  have hmono_seq : Monotone (fun k : ℕ => ENNReal.ofReal ((p.line i (k : ℝ)).val j - (p.line i (-(k : ℝ))).val j)) := by
    intro a b hab
    refine ENNReal.ofReal_le_ofReal ?_
    have hab' : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.2 hab
    have h1 := hmono_line hab'
    have h2 := hmono_line (show -(b : ℝ) ≤ -(a : ℝ) by linarith only [hab'])
    linarith only [h1, h2]
  exact ge_of_tendsto hlim_rhs (Filter.eventually_atTop.2 ⟨m, fun k hk => hmono_seq hk⟩)

private lemma fin_sum_univ_sub {k : ℕ} (f : Fin (k + 1) → ℝ) :
    ∑ i : Fin k, (f i.succ - f i.castSucc) = f (Fin.last k) - f 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun r : Fin (k + 1) => f r.castSucc)
    have h2 : ∑ i : Fin k, (f i.castSucc.succ - f i.castSucc.castSucc) =
        ∑ i : Fin k, (f i.succ.castSucc - f i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ => by rw [Fin.succ_castSucc]
    rw [h2, h1, Fin.castSucc_zero, Fin.succ_last]
    ring

/-- Total Morse variation of any trajectory over `Set.univ` is at most `n`. -/
theorem morseVariationOn_univ_le {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
    {n k : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (a : FloerTrajectoryData σ γm γp k) :
    morseVariationOn σ a Set.univ ≤ (n : ℝ≥0∞) := by
  unfold morseVariationOn
  have hpiece : ∀ i : Fin k,
      (∫⁻ q in {q : ℝ × ℝ | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
          (a.tree.main i, ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈ Set.univ},
        ENNReal.ofReal ((1 / (2 * Real.pi)) * morseVelocityNorm (a.line.line i) q.2)) ≤
      ∑ j : Fin n, ENNReal.ofReal ((AN.FloerSimplex.vertex (a.line.vertex i.succ)).val j -
        (AN.FloerSimplex.vertex (a.line.vertex i.castSucc)).val j) := by
    intro i
    have hdom : {q : ℝ × ℝ | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
          (a.tree.main i, ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈ Set.univ} =
        Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ (Set.univ : Set ℝ) := by
      ext q; simp
    rw [hdom]
    haveI : SigmaFinite (volume : Measure ℝ) := sigmaFinite_volume_real_fast
    haveI : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
    have hprod : (volume : Measure (ℝ × ℝ)).restrict (Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.univ) =
        (volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))).prod volume := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [hprod]
    have hcont_s : Continuous (fun s : ℝ => ENNReal.ofReal ((1 / (2 * Real.pi)) * morseVelocityNorm (a.line.line i) s)) := by
      refine ENNReal.continuous_ofReal.comp (continuous_const.mul ?_)
      refine continuous_finset_sum _ fun j _ => ?_
      unfold AN.FloerSimplex.velocity
      exact continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul
        ((continuous_apply j).comp (a.line.smooth i).continuous)))
    rw [MeasureTheory.lintegral_prod_symm
      (fun q : ℝ × ℝ => ENNReal.ofReal ((1 / (2 * Real.pi)) * morseVelocityNorm (a.line.line i) q.2))
      (hcont_s.comp continuous_snd).aemeasurable]
    simp only [MeasureTheory.lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero]
    have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hmul : ∀ s : ℝ, ENNReal.ofReal ((1 / (2 * Real.pi)) * morseVelocityNorm (a.line.line i) s) *
        ENNReal.ofReal (2 * Real.pi) = ENNReal.ofReal (morseVelocityNorm (a.line.line i) s) := by
      intro s
      rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (morseVelocityNorm_nonneg _ _))]
      congr 1
      field_simp [hpi_pos.ne']
    simp_rw [hmul]
    unfold morseVelocityNorm
    have hsum_ofReal : ∀ s : ℝ, ENNReal.ofReal (∑ j : Fin n, AN.FloerSimplex.velocity (a.line.line i s).val j) =
        ∑ j : Fin n, ENNReal.ofReal (AN.FloerSimplex.velocity (a.line.line i s).val j) := fun s =>
      ENNReal.ofReal_sum_of_nonneg fun j _ => velocity_nonneg (a.line.line i s) j
    simp_rw [hsum_ofReal]
    rw [MeasureTheory.lintegral_finset_sum _ fun j _ => by
      refine ENNReal.continuous_ofReal.measurable.comp ?_
      unfold AN.FloerSimplex.velocity
      exact (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul
        ((continuous_apply j).comp (a.line.smooth i).continuous)))).measurable]
    exact Finset.sum_le_sum fun j _ => lintegral_velocity_le a.line i j
  calc ∑ i : Fin k, _
      ≤ ∑ i : Fin k, ∑ j : Fin n,
          ENNReal.ofReal ((AN.FloerSimplex.vertex (a.line.vertex i.succ)).val j -
            (AN.FloerSimplex.vertex (a.line.vertex i.castSucc)).val j) :=
        Finset.sum_le_sum fun i _ => hpiece i
    _ = ∑ j : Fin n, ∑ i : Fin k,
          ENNReal.ofReal ((AN.FloerSimplex.vertex (a.line.vertex i.succ)).val j -
            (AN.FloerSimplex.vertex (a.line.vertex i.castSucc)).val j) := Finset.sum_comm
    _ ≤ ∑ j : Fin n, (1 : ℝ≥0∞) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hnonneg : ∀ i : Fin k, 0 ≤ (AN.FloerSimplex.vertex (a.line.vertex i.succ)).val j -
            (AN.FloerSimplex.vertex (a.line.vertex i.castSucc)).val j := by
          intro i
          have hord : a.line.vertex i.castSucc ≤ a.line.vertex i.succ :=
            a.line.ordered (Fin.castSucc_le_succ i)
          simp only [AN.FloerSimplex.vertex]
          split_ifs <;> try norm_num
          omega
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hnonneg i]
        have htel : ∑ i : Fin k, ((AN.FloerSimplex.vertex (a.line.vertex i.succ)).val j -
            (AN.FloerSimplex.vertex (a.line.vertex i.castSucc)).val j) =
            (AN.FloerSimplex.vertex (a.line.vertex (Fin.last k))).val j -
              (AN.FloerSimplex.vertex (a.line.vertex 0)).val j :=
          fin_sum_univ_sub (fun r : Fin (k + 1) => (AN.FloerSimplex.vertex (a.line.vertex r)).val j)
        rw [htel, a.line.first, a.line.last]
        have h0 : (AN.FloerSimplex.vertex (0 : Fin (n + 1))).val j = 0 := by
          simp only [AN.FloerSimplex.vertex, Fin.val_zero, add_zero]
          rw [if_neg (not_le.2 j.isLt)]
        have hn : (AN.FloerSimplex.vertex (Fin.last n)).val j = 1 := by
          simp only [AN.FloerSimplex.vertex, Fin.val_last]
          rw [if_pos (by omega)]
        rw [h0, hn, sub_zero, ENNReal.ofReal_one]
    _ = (n : ℝ≥0∞) := by simp

theorem floerActivityOn_univ_le {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
    {n k : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    {Emax : ℝ≥0} (a : FloerTrajectoryData σ γm γp k) (hE : floerTotalEnergy σ a ≤ Emax) :
    floerActivityOn σ a Set.univ ≤ (Emax : ℝ≥0∞) + n :=
  add_le_add hE (morseVariationOn_univ_le a)

theorem floerActivityOn_mono {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
    {n k : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (a : FloerTrajectoryData σ γm γp k) {S₁ S₂ : Set a.tree.Preimage} (h : S₁ ⊆ S₂) :
    floerActivityOn σ a S₁ ≤ floerActivityOn σ a S₂ := by
  unfold floerActivityOn floerEnergyOn mainPieceFloerEnergyOn bubbleBranchEnergyOn morseVariationOn
  refine add_le_add (add_le_add (Finset.sum_le_sum fun i _ => ?_) (Finset.sum_le_sum fun c _ => ?_))
    (Finset.sum_le_sum fun i _ => ?_)
  · exact lintegral_mono_set fun q hq => ⟨hq.1, h hq.2⟩
  · exact ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit.surfaceEnergy_mono _ _ fun x hx => h hx
  · exact lintegral_mono_set fun q hq => ⟨hq.1, h hq.2⟩

/-! ### Section 3: Exact atomless Borel `Measure` for `floerActivityOn` -/

section MeasureRep

private lemma continuousAt_of_tendsto_nhdsWithin {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} {a : α}
    (h : Tendsto f (𝓝[≠] a) (𝓝 (f a))) : ContinuousAt f a := by
  rw [ContinuousAt, ← nhdsWithin_compl_singleton_sup_pure a, Filter.tendsto_sup]
  exact ⟨h, tendsto_pure_nhds f a⟩

open Classical in
private def mainHomeoFun {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k) (x : AN.RiemannSphere) :
    AN.RiemannSphere :=
  if x = T.negEnd i then OnePoint.some (0 : ℂ)
  else if x = T.posEnd i then OnePoint.infty
  else OnePoint.some (T.cylinder i (T.main i) x).coord

/-- The canonical homeomorphism `AN.RiemannSphere ≃ₜ AN.RiemannSphere` sending `negEnd i ↦ 0`,
`posEnd i ↦ ∞`, and `x ↦ (T.cylinder i (T.main i) x).coord` on the main cylinder. -/
def mainHomeo {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k) :
    AN.RiemannSphere ≃ₜ AN.RiemannSphere := by
  classical
  let f : AN.RiemannSphere → AN.RiemannSphere := mainHomeoFun T i
  have hf_bij : Function.Bijective f := by
    have hbij := T.cylinder_main_bijective i
    constructor
    · intro x y hxy
      by_cases hx0 : x = T.negEnd i
      · by_cases hy0 : y = T.negEnd i
        · exact hx0.trans hy0.symm
        · by_cases hy1 : y = T.posEnd i
          · simp only [f, mainHomeoFun, if_pos hx0, if_neg hy0, if_pos hy1] at hxy
            exact absurd hxy (OnePoint.coe_ne_infty 0)
          · simp only [f, mainHomeoFun, if_pos hx0, if_neg hy0, if_neg hy1] at hxy
            exact absurd (OnePoint.coe_injective hxy).symm (AN.Cylinder.coord_ne_zero _)
      · by_cases hx1 : x = T.posEnd i
        · by_cases hy0 : y = T.negEnd i
          · simp only [f, mainHomeoFun, if_neg hx0, if_pos hx1, if_pos hy0] at hxy
            exact absurd hxy.symm (OnePoint.coe_ne_infty 0)
          · by_cases hy1 : y = T.posEnd i
            · exact hx1.trans hy1.symm
            · simp only [f, mainHomeoFun, if_neg hx0, if_pos hx1, if_neg hy0, if_neg hy1] at hxy
              exact absurd hxy.symm (OnePoint.coe_ne_infty _)
        · by_cases hy0 : y = T.negEnd i
          · simp only [f, mainHomeoFun, if_neg hx0, if_neg hx1, if_pos hy0] at hxy
            exact absurd (OnePoint.coe_injective hxy) (AN.Cylinder.coord_ne_zero _)
          · by_cases hy1 : y = T.posEnd i
            · simp only [f, mainHomeoFun, if_neg hx0, if_neg hx1, if_neg hy0, if_pos hy1] at hxy
              exact absurd hxy (OnePoint.coe_ne_infty _)
            · simp only [f, mainHomeoFun, if_neg hx0, if_neg hx1, if_neg hy0, if_neg hy1] at hxy
              have hcyl : T.cylinder i (T.main i) x = T.cylinder i (T.main i) y :=
                AN.Cylinder.coord_injective (OnePoint.coe_injective hxy)
              exact congrArg Subtype.val (hbij.1 (a₁ := ⟨x, hx0, hx1⟩) (a₂ := ⟨y, hy0, hy1⟩) hcyl)
    · intro w
      induction w using OnePoint.rec with
      | infty =>
        refine ⟨T.posEnd i, ?_⟩
        simp [f, mainHomeoFun, (T.negEnd_ne_posEnd i).symm]
      | coe z =>
        by_cases hz : z = 0
        · subst hz
          exact ⟨T.negEnd i, by simp [f, mainHomeoFun]⟩
        · obtain ⟨p, hp⟩ := AN.Cylinder.exists_coord_eq hz
          obtain ⟨⟨x, hx0, hx1⟩, hx⟩ := hbij.2 p
          refine ⟨x, ?_⟩
          simp only [f, mainHomeoFun, if_neg hx0, if_neg hx1]
          have h1 : (T.cylinder i (T.main i) x).coord = z := by
            rw [show T.cylinder i (T.main i) x = p from hx, hp]
          rw [h1]
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx0 : x = T.negEnd i
    · subst hx0
      apply continuousAt_of_tendsto_nhdsWithin
      rw [show f (T.negEnd i) = OnePoint.some (0 : ℂ) by simp [f, mainHomeoFun]]
      have hnorm : Tendsto (fun y : AN.RiemannSphere => ‖(T.cylinder i (T.main i) y).coord‖)
          (𝓝[≠] (T.negEnd i)) (𝓝 0) :=
        (Real.tendsto_exp_atBot.comp (T.cylinder_tendsto_neg i)).congr fun y =>
          (AN.Cylinder.norm_coord _).symm
      have hcoord0 : Tendsto (fun y : AN.RiemannSphere => (T.cylinder i (T.main i) y).coord)
          (𝓝[≠] (T.negEnd i)) (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 hnorm
      have hsome : Tendsto (fun y : AN.RiemannSphere => OnePoint.some (T.cylinder i (T.main i) y).coord)
          (𝓝[≠] (T.negEnd i)) (𝓝 (OnePoint.some (0 : ℂ))) :=
        OnePoint.continuous_coe.continuousAt.tendsto.comp hcoord0
      refine hsome.congr' ?_
      have hne_pos : ∀ᶠ y in 𝓝[≠] (T.negEnd i), y ≠ T.posEnd i :=
        nhdsWithin_le_nhds (isOpen_ne.mem_nhds (T.negEnd_ne_posEnd i))
      filter_upwards [self_mem_nhdsWithin, hne_pos] with y hy0 hy1
      have hy0' : y ≠ T.negEnd i := hy0
      simp only [f, mainHomeoFun, if_neg hy0', if_neg hy1]
    · by_cases hx1 : x = T.posEnd i
      · subst hx1
        apply continuousAt_of_tendsto_nhdsWithin
        rw [show f (T.posEnd i) = OnePoint.infty by simp [f, mainHomeoFun, (T.negEnd_ne_posEnd i).symm]]
        have hnorm : Tendsto (fun y : AN.RiemannSphere => ‖(T.cylinder i (T.main i) y).coord‖)
            (𝓝[≠] (T.posEnd i)) atTop :=
          (Real.tendsto_exp_atTop.comp (T.cylinder_tendsto_pos i)).congr fun y =>
            (AN.Cylinder.norm_coord _).symm
        have hcoc : Tendsto (fun y : AN.RiemannSphere => (T.cylinder i (T.main i) y).coord)
            (𝓝[≠] (T.posEnd i)) (coclosedCompact ℂ) := by
          have hle_cc : cocompact ℂ ≤ coclosedCompact ℂ :=
            le_iInf fun s => le_iInf fun _ => le_iInf fun hs => iInf_le_of_le s (iInf_le_of_le hs le_rfl)
          refine (Filter.tendsto_iff_forall_eventually_mem.2 fun s hs => ?_).mono_right hle_cc
          obtain ⟨K, hKc, hKs⟩ := Filter.mem_cocompact.1 hs
          obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall (0 : ℂ)
          filter_upwards [hnorm.eventually (Filter.eventually_gt_atTop R)] with y hy
          refine hKs fun hmem => ?_
          have hle : ‖(T.cylinder i (T.main i) y).coord‖ ≤ R := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
          linarith only [hy, hle]
        have hinf : Tendsto (fun y : AN.RiemannSphere => OnePoint.some (T.cylinder i (T.main i) y).coord)
            (𝓝[≠] (T.posEnd i)) (𝓝 (OnePoint.infty : AN.RiemannSphere)) := by
          rw [OnePoint.nhds_infty_eq]
          exact (Filter.tendsto_map.comp hcoc).mono_right le_sup_left
        refine hinf.congr' ?_
        have hne_neg : ∀ᶠ y in 𝓝[≠] (T.posEnd i), y ≠ T.negEnd i :=
          nhdsWithin_le_nhds (isOpen_ne.mem_nhds (T.negEnd_ne_posEnd i).symm)
        filter_upwards [hne_neg, self_mem_nhdsWithin] with y hy0 hy1
        have hy1' : y ≠ T.posEnd i := hy1
        simp only [f, mainHomeoFun, if_neg hy0, if_neg hy1']
      · have hdom : AN.cylinderDomain T.main T.negEnd T.posEnd i (T.main i) =
            {T.negEnd i, T.posEnd i}ᶜ := by
          unfold AN.cylinderDomain; exact if_pos rfl
        have hopen : IsOpen ({T.negEnd i, T.posEnd i}ᶜ : Set AN.RiemannSphere) :=
          ((isClosed_singleton (x := T.negEnd i)).union (isClosed_singleton (x := T.posEnd i))).isOpen_compl
        have hxmem : x ∈ ({T.negEnd i, T.posEnd i}ᶜ : Set AN.RiemannSphere) := by
          rintro (rfl | rfl) <;> contradiction
        have hmd := T.cylinder_holomorphic i (T.main i) (T.main_piece i)
        rw [hdom] at hmd
        have hcc : ContinuousAt (fun y : AN.RiemannSphere => OnePoint.some (T.cylinder i (T.main i) y).coord) x :=
          OnePoint.continuous_coe.continuousAt.comp (hmd.continuousOn.continuousAt (hopen.mem_nhds hxmem))
        refine hcc.congr ?_
        filter_upwards [hopen.mem_nhds hxmem] with y hy
        have hy0 : y ≠ T.negEnd i := fun h => hy (Or.inl h)
        have hy1 : y ≠ T.posEnd i := fun h => hy (Or.inr h)
        simp only [f, mainHomeoFun, if_neg hy0, if_neg hy1]
  haveI : T2Space AN.RiemannSphere := AN.riemannSphereSurface.hausdorff
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij) hf_cont

lemma mainHomeo_symm_eq {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k) (q : ℝ × ℝ) :
    (mainHomeo T i).symm (OnePoint.some (Complex.exp ((q.2 : ℂ) + Complex.I * (q.1 : ℂ)))) =
      ((T.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1 := by
  apply (mainHomeo T i).injective
  rw [(mainHomeo T i).apply_symm_apply]
  set x := (T.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)
  have hx0 : x.1 ≠ T.negEnd i := x.2.1
  have hx1 : x.1 ≠ T.posEnd i := x.2.2
  have hval : mainHomeo T i x.1 = OnePoint.some (T.cylinder i (T.main i) x.1).coord := by
    change mainHomeoFun T i x.1 = _
    unfold mainHomeoFun
    split_ifs <;> first | contradiction | rfl
  rw [hval]
  have heq : T.cylinder i (T.main i) x.1 = ((q.1 : AN.AngleCircle), q.2) :=
    (T.mainEquiv i).apply_symm_apply ((q.1 : AN.AngleCircle), q.2)
  rw [heq, AN.Cylinder.coord_mk, mul_comm Complex.I]

/-- Parametrization of main cylinder `i` from `ℝ × ℝ` into `T.Preimage`. -/
def mainParam {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k) (q : ℝ × ℝ) : T.Preimage :=
  (T.main i, ((T.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1)

lemma continuous_mainParam {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k) :
    Continuous (mainParam T i) := by
  have heq : mainParam T i = fun q : ℝ × ℝ =>
      (T.main i, (mainHomeo T i).symm (OnePoint.some (Complex.exp ((q.2 : ℂ) + Complex.I * (q.1 : ℂ))))) := by
    funext q
    simp only [mainParam, mainHomeo_symm_eq]
  rw [heq]
  exact continuous_const.prod_mk ((mainHomeo T i).symm.continuous.comp
    (OnePoint.continuous_coe.comp (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_snd).add
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))))))

lemma injOn_mainParam {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k) :
    Set.InjOn (mainParam T i) (Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ (Set.univ : Set ℝ)) := by
  intro q₁ hq₁ q₂ hq₂ heq
  have h1 : ((T.mainEquiv i).symm ((q₁.1 : AN.AngleCircle), q₁.2)).1 =
      ((T.mainEquiv i).symm ((q₂.1 : AN.AngleCircle), q₂.2)).1 := congrArg Prod.snd heq
  have h2 : (((q₁.1 : AN.AngleCircle), q₁.2) : AN.Cylinder) = ((q₂.1 : AN.AngleCircle), q₂.2) :=
    (T.mainEquiv i).symm.injective (Subtype.ext h1)
  have hs : q₁.2 = q₂.2 := (Prod.ext_iff.1 h2).2
  have ht_ang : (q₁.1 : AN.AngleCircle) = (q₂.1 : AN.AngleCircle) := (Prod.ext_iff.1 h2).1
  have ht : q₁.1 = q₂.1 := by
    rw [QuotientAddGroup.eq] at ht_ang
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 ht_ang
    have hdiff : q₂.1 - q₁.1 = (m : ℝ) * (2 * Real.pi) := by
      have hm' : (m : ℝ) * (2 * Real.pi) = -q₁.1 + q₂.1 := by
        simpa [zsmul_eq_mul] using hm
      linarith only [hm']
    have hpi : 0 < 2 * Real.pi := by positivity
    have hlt : -(2 * Real.pi) < q₂.1 - q₁.1 ∧ q₂.1 - q₁.1 < 2 * Real.pi :=
      ⟨by linarith only [hq₁.1.2, hq₂.1.1], by linarith only [hq₁.1.1, hq₂.1.2]⟩
    have hm_gt : (-1 : ℤ) < m := by
      by_contra hle; push_neg at hle
      have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast hle
      nlinarith only [hm_le, hpi, hdiff, hlt.1]
    have hm_lt : m < (1 : ℤ) := by
      by_contra hge; push_neg at hge
      have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
      nlinarith only [hm_ge, hpi, hdiff, hlt.2]
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [Int.cast_zero, zero_mul] at hdiff
    linarith only [hdiff]
  exact Prod.ext ht hs

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
  {n k : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

/-- Exact Borel `Measure` on `a.tree.Preimage` representing `floerActivityOn σ a.toData`. -/
def floerActivityMeasure (a : FloerTrajectory σ γm γp k) :
    @Measure a.tree.Preimage (borel a.tree.Preimage) :=
  letI : MeasurableSpace a.tree.Preimage := borel a.tree.Preimage
  (∑ i : Fin k,
    Measure.map (mainParam a.tree i)
      ((volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ (Set.univ : Set ℝ))).withDensity
        (fun q : ℝ × ℝ =>
          ENNReal.ofReal (AN.floerEnergyDensity σ (a.line.line i)
            (fun r : ℝ × ℝ => a.tree.mainCylinderMap a.building.map i ((r.1 : AN.AngleCircle), r.2))
            q.1 q.2) +
          ENNReal.ofReal ((1 / (2 * Real.pi)) * morseVelocityNorm (a.line.line i) q.2)))) +
  ∑ c ∈ Finset.univ.filter (fun c : a.tree.Branch => c ≠ a.tree.main (a.tree.pieceOf c)),
    Measure.map (fun z : ℂ => ((c, OnePoint.some z) : a.tree.Preimage))
      (volume.withDensity (fun z : ℂ =>
        let i := a.tree.pieceOf c
        let p := a.line.line i (a.tree.cylinder i c (default : AN.RiemannSphere)).2
        ENNReal.ofReal (GW.energyDensity (tameJAt σ p) (a.building.map i c ∘ OnePoint.some) z)))

theorem floerActivityMeasure_apply (a : FloerTrajectory σ γm γp k)
    {S : Set a.tree.Preimage} (hS : @MeasurableSet _ (borel a.tree.Preimage) S) :
    floerActivityMeasure a S = floerActivityOn σ a.toData S := by
  letI : MeasurableSpace a.tree.Preimage := borel a.tree.Preimage
  haveI : BorelSpace a.tree.Preimage := ⟨rfl⟩
  unfold floerActivityMeasure floerActivityOn floerEnergyOn mainPieceFloerEnergyOn
    morseVariationOn
  simp only [Measure.coe_add, Measure.coe_finset_sum, Pi.add_apply, Finset.sum_apply]
  have hmain : ∀ i : Fin k,
      Measure.map (mainParam a.tree i)
        ((volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ (Set.univ : Set ℝ))).withDensity
          (fun q : ℝ × ℝ =>
            ENNReal.ofReal (AN.floerEnergyDensity σ (a.line.line i)
              (fun r : ℝ × ℝ => a.tree.mainCylinderMap a.building.map i ((r.1 : AN.AngleCircle), r.2))
              q.1 q.2) +
            ENNReal.ofReal ((1 / (2 * Real.pi)) * morseVelocityNorm (a.line.line i) q.2))) S =
      (∫⁻ q in {q : ℝ × ℝ | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
          (a.tree.main i, ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈ S},
        ENNReal.ofReal (AN.floerEnergyDensity σ (a.line.line i)
          (fun r : ℝ × ℝ => a.tree.mainCylinderMap a.building.map i ((r.1 : AN.AngleCircle), r.2))
          q.1 q.2)) +
      (∫⁻ q in {q : ℝ × ℝ | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
          (a.tree.main i, ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈ S},
        ENNReal.ofReal ((1 / (2 * Real.pi)) * morseVelocityNorm (a.line.line i) q.2)) := by
    intro i
    have hm_meas : Measurable (mainParam a.tree i) := (continuous_mainParam a.tree i).measurable
    rw [Measure.map_apply hm_meas hS, withDensity_apply _ (hm_meas hS)]
    have hset : mainParam a.tree i ⁻¹' S ∩ (Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ (Set.univ : Set ℝ)) =
        {q : ℝ × ℝ | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
          (a.tree.main i, ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈ S} := by
      ext q; simp [mainParam, and_comm]
    rw [Measure.restrict_restrict (hm_meas hS), hset]
    have hg_meas : Measurable (fun q : ℝ × ℝ =>
        ENNReal.ofReal ((1 / (2 * Real.pi)) * morseVelocityNorm (a.line.line i) q.2)) := by
      refine ENNReal.continuous_ofReal.measurable.comp (continuous_const.mul ?_).measurable
      refine continuous_finset_sum _ fun j _ => ?_
      unfold AN.FloerSimplex.velocity
      exact continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul
        ((continuous_apply j).comp ((a.line.smooth i).continuous.comp continuous_snd))))
    exact MeasureTheory.lintegral_add_right _ hg_meas
  have hbub : ∀ c ∈ Finset.univ.filter (fun c : a.tree.Branch => c ≠ a.tree.main (a.tree.pieceOf c)),
      Measure.map (fun z : ℂ => ((c, OnePoint.some z) : a.tree.Preimage))
        (volume.withDensity (fun z : ℂ =>
          let i := a.tree.pieceOf c
          let p := a.line.line i (a.tree.cylinder i c (default : AN.RiemannSphere)).2
          ENNReal.ofReal (GW.energyDensity (tameJAt σ p) (a.building.map i c ∘ OnePoint.some) z))) S =
      bubbleBranchEnergyOn σ a.toData c S := by
    intro c hc
    have hc_ne : c ≠ a.tree.main (a.tree.pieceOf c) := (Finset.mem_filter.1 hc).2
    have hcont : Continuous (fun z : ℂ => ((c, OnePoint.some z) : a.tree.Preimage)) :=
      continuous_const.prod_mk OnePoint.continuous_coe
    have hmeas_pre : MeasurableSet ((fun z : ℂ => ((c, OnePoint.some z) : a.tree.Preimage)) ⁻¹' S) :=
      hcont.measurable hS
    rw [Measure.map_apply hcont.measurable hS, withDensity_apply _ hmeas_pre]
    exact (bubbleBranchEnergyOn_eq_localEnergy a c hc_ne hmeas_pre).symm
  rw [Finset.sum_congr rfl fun i _ => hmain i, Finset.sum_add_distrib,
    Finset.sum_congr rfl hbub]
  set E_main := ∑ i : Fin k,
    ∫⁻ q in {q : ℝ × ℝ | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
        (a.tree.main i, ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈ S},
      ENNReal.ofReal (AN.floerEnergyDensity σ (a.line.line i)
        (fun r : ℝ × ℝ => a.tree.mainCylinderMap a.building.map i ((r.1 : AN.AngleCircle), r.2))
        q.1 q.2)
  set M_main := ∑ i : Fin k,
    ∫⁻ q in {q : ℝ × ℝ | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
        (a.tree.main i, ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈ S},
      ENNReal.ofReal ((1 / (2 * Real.pi)) * morseVelocityNorm (a.line.line i) q.2)
  set E_bub := ∑ c ∈ Finset.univ.filter (fun c : a.tree.Branch => c ≠ a.tree.main (a.tree.pieceOf c)),
    bubbleBranchEnergyOn σ a.toData c S
  change (E_main + M_main) + E_bub = (E_main + E_bub) + M_main
  rw [add_assoc, add_comm M_main E_bub, ← add_assoc]

omit [FiniteDimensional ℝ E] in
theorem floerActivityMeasure_singleton (a : FloerTrajectory σ γm γp k) (q : a.tree.Preimage) :
    floerActivityMeasure a {q} = 0 := by
  letI : MeasurableSpace a.tree.Preimage := borel a.tree.Preimage
  haveI : BorelSpace a.tree.Preimage := ⟨rfl⟩
  have hq_meas : MeasurableSet ({q} : Set a.tree.Preimage) := isClosed_singleton.measurableSet
  unfold floerActivityMeasure
  simp only [Measure.coe_add, Measure.coe_finset_sum, Pi.add_apply, Finset.sum_apply]
  have hmain0 : ∀ i : Fin k,
      Measure.map (mainParam a.tree i)
        ((volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ (Set.univ : Set ℝ))).withDensity
          (fun q : ℝ × ℝ =>
            ENNReal.ofReal (AN.floerEnergyDensity σ (a.line.line i)
              (fun r : ℝ × ℝ => a.tree.mainCylinderMap a.building.map i ((r.1 : AN.AngleCircle), r.2))
              q.1 q.2) +
            ENNReal.ofReal ((1 / (2 * Real.pi)) * morseVelocityNorm (a.line.line i) q.2)))
        {q} = 0 := by
    intro i
    have hm_meas : Measurable (mainParam a.tree i) := (continuous_mainParam a.tree i).measurable
    rw [Measure.map_apply hm_meas hq_meas, withDensity_apply _ (hm_meas hq_meas),
      Measure.restrict_restrict (hm_meas hq_meas)]
    have hsub : (mainParam a.tree i ⁻¹' {q} ∩ (Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.univ)).Subsingleton := by
      intro p₁ hp₁ p₂ hp₂
      exact injOn_mainParam a.tree i hp₁.2 hp₂.2 (hp₁.1.trans hp₂.1.symm)
    have hvol0 : volume (mainParam a.tree i ⁻¹' {q} ∩ (Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.univ)) = 0 :=
      volume_subsingleton_prod hsub
    rw [Measure.restrict_eq_zero.2 hvol0, lintegral_zero_measure]
  have hbub0 : ∀ c ∈ Finset.univ.filter (fun c : a.tree.Branch => c ≠ a.tree.main (a.tree.pieceOf c)),
      Measure.map (fun z : ℂ => ((c, OnePoint.some z) : a.tree.Preimage))
        (volume.withDensity (fun z : ℂ =>
          let i := a.tree.pieceOf c
          let p := a.line.line i (a.tree.cylinder i c (default : AN.RiemannSphere)).2
          ENNReal.ofReal (GW.energyDensity (tameJAt σ p) (a.building.map i c ∘ OnePoint.some) z)))
        {q} = 0 := by
    intro c _
    have hcont : Continuous (fun z : ℂ => ((c, OnePoint.some z) : a.tree.Preimage)) :=
      continuous_const.prod_mk OnePoint.continuous_coe
    rw [Measure.map_apply hcont.measurable hq_meas,
      withDensity_apply _ (hcont.measurable hq_meas)]
    have hsub : ((fun z : ℂ => ((c, OnePoint.some z) : a.tree.Preimage)) ⁻¹' {q}).Subsingleton := by
      intro z₁ hz₁ z₂ hz₂
      exact OnePoint.coe_injective (congrArg Prod.snd (hz₁.trans hz₂.symm))
    rw [Measure.restrict_eq_zero.2 (volume_subsingleton_complex hsub), lintegral_zero_measure]
  rw [Finset.sum_eq_zero fun i _ => hmain0 i, Finset.sum_eq_zero hbub0, add_zero]

/-- Pullback Borel `Measure ℂ` of `floerActivityMeasure a` along a map `Ψ : ℂ → a.tree.Preimage`
restricted to an open set `U ⊆ ℂ`. -/
def chartActivityMeasure (a : FloerTrajectory σ γm γp k) (U : Set ℂ)
    (Ψ : ℂ → a.tree.Preimage) : Measure ℂ :=
  letI : MeasurableSpace a.tree.Preimage := borel a.tree.Preimage
  Measure.map (Subtype.val : U → ℂ)
    (Measure.comap (fun z : U => Ψ z.1) (floerActivityMeasure a))

theorem chartActivityMeasure_apply (a : FloerTrajectory σ γm γp k) {U : Set ℂ} (_hU : IsOpen U)
    {Ψ : ℂ → a.tree.Preimage} (hΨ_open : Topology.IsOpenEmbedding (fun z : U => Ψ z.1))
    {V : Set ℂ} (hV : MeasurableSet V) :
    chartActivityMeasure a U Ψ V = floerActivityOn σ a.toData (Ψ '' (V ∩ U)) := by
  letI : MeasurableSpace a.tree.Preimage := borel a.tree.Preimage
  haveI : BorelSpace a.tree.Preimage := ⟨rfl⟩
  unfold chartActivityMeasure
  rw [Measure.map_apply measurable_subtype_coe hV]
  have hme : MeasurableEmbedding (fun z : U => Ψ z.1) := hΨ_open.measurableEmbedding
  have hpre : MeasurableSet ((Subtype.val : U → ℂ) ⁻¹' V) := measurable_subtype_coe hV
  rw [Measure.comap_apply _ hme.injective (fun s hs => hme.measurableSet_image.2 hs) _ hpre]
  have himg : (fun z : U => Ψ z.1) '' ((Subtype.val : U → ℂ) ⁻¹' V) = Ψ '' (V ∩ U) := by
    ext y
    constructor
    · rintro ⟨⟨z, hzU⟩, hzV, rfl⟩; exact ⟨z, ⟨hzV, hzU⟩, rfl⟩
    · rintro ⟨z, ⟨hzV, hzU⟩, rfl⟩; exact ⟨⟨z, hzU⟩, hzV, rfl⟩
  rw [himg]
  exact floerActivityMeasure_apply a (himg ▸ hme.measurableSet_image.2 hpre)

theorem chartActivityMeasure_singleton (a : FloerTrajectory σ γm γp k) {U : Set ℂ} (hU : IsOpen U)
    {Ψ : ℂ → a.tree.Preimage} (hΨ_open : Topology.IsOpenEmbedding (fun z : U => Ψ z.1)) (z : ℂ) :
    chartActivityMeasure a U Ψ {z} = 0 := by
  letI : MeasurableSpace a.tree.Preimage := borel a.tree.Preimage
  haveI : BorelSpace a.tree.Preimage := ⟨rfl⟩
  rw [chartActivityMeasure_apply a hU hΨ_open (isClosed_singleton.measurableSet)]
  by_cases hzU : z ∈ U
  · have hset : Ψ '' ({z} ∩ U) = {Ψ z} := by
      ext y
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, ⟨rfl, _⟩, rfl⟩; rfl
      · rintro rfl; exact ⟨z, ⟨rfl, hzU⟩, rfl⟩
    rw [hset, ← floerActivityMeasure_apply a isClosed_singleton.measurableSet]
    exact floerActivityMeasure_singleton a (Ψ z)
  · have hset : Ψ '' ({z} ∩ U) = ∅ := by
      ext y; simp [hzU]
    rw [hset, ← floerActivityMeasure_apply a MeasurableSet.empty]
    simp

theorem chartActivityMeasure_univ_le (a : FloerTrajectory σ γm γp k) {U : Set ℂ} (hU : IsOpen U)
    {Ψ : ℂ → a.tree.Preimage} (hΨ_open : Topology.IsOpenEmbedding (fun z : U => Ψ z.1)) :
    chartActivityMeasure a U Ψ Set.univ ≤ floerActivityOn σ a.toData (Ψ '' U) := by
  rw [chartActivityMeasure_apply a hU hΨ_open MeasurableSet.univ, Set.univ_inter]

end MeasureRep

/-! ### Section 4: Concentration, potential, maximizer, and potential drop -/

section Concentration

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
  {n : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
  {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}

private lemma liminf_le_liminf_comp_nat (f : ℕ → ℝ≥0∞) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Filter.liminf f atTop ≤ Filter.liminf (f ∘ φ) atTop := by
  rw [Filter.liminf_eq, Filter.liminf_eq]
  exact sSup_le_sSup fun b hb => hφ.tendsto_atTop.eventually hb

private lemma add_liminf_le_liminf_add (f g : ℕ → ℝ≥0∞) :
    Filter.liminf f atTop + Filter.liminf g atTop ≤ Filter.liminf (fun m => f m + g m) atTop := by
  rw [Filter.liminf_eq, Filter.liminf_eq, Filter.liminf_eq]
  rw [sSup_eq_iSup, sSup_eq_iSup, ENNReal.iSup_add]
  simp only [Set.mem_setOf_eq]
  refine iSup_le fun a => ?_
  by_cases ha : ∀ᶠ m in atTop, a ≤ f m
  · rw [ciSup_pos ha, ENNReal.add_iSup]
    refine iSup_le fun b => ?_
    by_cases hb : ∀ᶠ m in atTop, b ≤ g m
    · rw [ciSup_pos hb]
      refine le_sSup ?_
      filter_upwards [ha, hb] with m hfa hgb
      exact add_le_add hfa hgb
    · rw [ciSup_neg hb, sSup_empty, ENNReal.bot_eq_zero, add_zero]
      refine le_sSup ?_
      filter_upwards [ha] with m hfa
      exact hfa.trans le_self_add
  · rw [ciSup_neg ha, sSup_empty, ENNReal.bot_eq_zero, zero_add]
    refine iSup_le fun b => ?_
    by_cases hb : ∀ᶠ m in atTop, b ≤ g m
    · rw [ciSup_pos hb]
      refine le_sSup ?_
      filter_upwards [hb] with m hgb
      exact hgb.trans le_add_self
    · rw [ciSup_neg hb, sSup_empty, ENNReal.bot_eq_zero]
      exact zero_le _

private lemma sum_liminf_le_liminf_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ → ℝ≥0∞) :
    ∑ i ∈ s, Filter.liminf (f i) atTop ≤ Filter.liminf (fun m => ∑ i ∈ s, f i m) atTop := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have hfun : (fun m => ∑ i ∈ insert a t, f i m) = fun m => f a m + ∑ i ∈ t, f i m :=
      funext fun m => Finset.sum_insert ha
    rw [hfun]
    exact (add_le_add_left ih _).trans (add_liminf_le_liminf_add _ _)

/-- Restrict a `FloerMarkedSeq` to a strictly increasing subsequence. -/
def subSeq (S : FloerMarkedSeq D x) (φ : ℕ → ℕ) (hφ : StrictMono φ) : FloerMarkedSeq D x where
  idx := S.idx ∘ φ
  mono := S.mono.comp hφ
  rep := fun m => S.rep (φ m)
  rep_eq := fun m => S.rep_eq (φ m)
  r := S.r
  r_pos := S.r_pos
  L := fun m => S.L (φ m)
  C_lim := S.C_lim
  rigid := S.rigid
  conv := S.conv.comp hφ.tendsto_atTop

/-- Activity of the `m`-th term of `S` inside the `δ`-ball around `q` in the universal curve. -/
def ballActivity (S : FloerMarkedSeq D x) (q : DM.PointedClasses 0 (2 + S.r)) (δ : ℝ) (m : ℕ) :
    ℝ≥0∞ :=
  letI := D.curves.points 0 (2 + S.r)
  floerActivityOn σ (S.rep m).1.2.toData
    {p : (S.rep m).1.2.tree.Preimage | dist ((S.L m).point p) q < δ}

/-- Concentrating activity at `q ∈ PointedClasses 0 (2 + S.r)` along `S`. -/
def concentration (S : FloerMarkedSeq D x) (q : DM.PointedClasses 0 (2 + S.r)) : ℝ≥0∞ :=
  ⨅ (δ : ℝ) (_ : 0 < δ), Filter.liminf (fun m => ballActivity S q δ m) atTop

/-- Quantization of concentrating activity with quantum `h > 0`. -/
def ActivityQuantized (D : GraphMetric (GraphSpace X n)) (σ : AN.FloerHamiltonianSimplex M.symp n)
    (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n)) (x : ℕ → FloerModuli σ γm γp) (h : ℝ) : Prop :=
  ∀ (S : FloerMarkedSeq D x) (q : DM.PointedClasses 0 (2 + S.r)),
    concentration S q = 0 ∨ ENNReal.ofReal h ≤ concentration S q

/-- Concentration potential with quantum `h > 0` (mirroring `GW.Bubbling.Marked.potential`). -/
def potential (S : FloerMarkedSeq D x) (h : ℝ) : ℕ∞ :=
  ⨆ (φ : ℕ → ℕ) (_ : StrictMono φ) (Q : Finset (DM.PointedClasses 0 (2 + S.r))),
    ∑ q ∈ Q, ((2 * Nat.floor (2 * (concentration (subSeq S φ ‹_›) q).toReal / h) - 1 : ℕ) : ℕ∞)

lemma concentration_le_univ (S : FloerMarkedSeq D x) {Emax : ℝ≥0}
    (hE : ∀ (k : ℕ) (a : FloerTrajectory σ γm γp k), floerTotalEnergy σ a.toData ≤ Emax)
    (q : DM.PointedClasses 0 (2 + S.r)) :
    concentration S q ≤ (Emax : ℝ≥0∞) + n := by
  refine (iInf_le_of_le (1 : ℝ) (iInf_le_of_le zero_lt_one le_rfl)).trans ?_
  refine Filter.liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
  obtain ⟨m, hm⟩ := hb.exists
  exact hm.trans ((floerActivityOn_mono _ (Set.subset_univ _)).trans
    (floerActivityOn_univ_le (S.rep m).1.2.toData (hE _ (S.rep m).1.2)))

lemma concentration_lt_top (S : FloerMarkedSeq D x) {Emax : ℝ≥0}
    (hE : ∀ (k : ℕ) (a : FloerTrajectory σ γm γp k), floerTotalEnergy σ a.toData ≤ Emax)
    (q : DM.PointedClasses 0 (2 + S.r)) :
    concentration S q < ⊤ :=
  lt_of_le_of_lt (concentration_le_univ S hE q)
    (ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, ENNReal.natCast_lt_top n⟩)

omit [FiniteDimensional ℝ E] in
lemma concentration_mono_sub (S : FloerMarkedSeq D x) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (q : DM.PointedClasses 0 (2 + S.r)) :
    concentration S q ≤ concentration (subSeq S φ hφ) q := by
  refine le_iInf fun δ => le_iInf fun hδ => ?_
  exact (iInf_le_of_le δ (iInf_le_of_le hδ le_rfl)).trans
    (liminf_le_liminf_comp_nat (fun m => ballActivity S q δ m) hφ)

lemma continuous_auxMarks_point {k r : ℕ} {T : AN.FloerCylinderTree k}
    {C : DM.CurveMetrics} (hCF : GW.ContinuousFibres C) (L : FloerAuxMarks T r) :
    letI := C.points 0 (2 + r)
    Continuous L.point := by
  letI := C.points 0 (2 + r)
  exact (hCF 0 (2 + r) L.markedCurve).comp (L.presentation.curve.symm.continuous.comp continuous_quot_mk)

lemma sum_concentration_le_univ (hCF : GW.ContinuousFibres D.curves)
    (S : FloerMarkedSeq D x) {Emax : ℝ≥0}
    (hE : ∀ (k : ℕ) (a : FloerTrajectory σ γm γp k), floerTotalEnergy σ a.toData ≤ Emax)
    (Q : Finset (DM.PointedClasses 0 (2 + S.r))) :
    ∑ q ∈ Q, concentration S q ≤ (Emax : ℝ≥0∞) + n := by
  classical
  letI : MetricSpace (DM.PointedClasses 0 (2 + S.r)) := D.curves.points 0 (2 + S.r)
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → 2 * δ ≤ dist q₁ q₂ := by
    let pairs := (Q ×ˢ Q).filter fun p => p.1 ≠ p.2
    by_cases hp : pairs.Nonempty
    · let dmin := pairs.inf' hp fun p => dist p.1 p.2
      have hdpos : 0 < dmin := (Finset.lt_inf'_iff hp).2 fun p hp' =>
        dist_pos.2 (Finset.mem_filter.1 hp').2
      refine ⟨dmin / 2, half_pos hdpos, fun q₁ hq₁ q₂ hq₂ hne => ?_⟩
      have hmem : (q₁, q₂) ∈ pairs := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hq₁, hq₂⟩, hne⟩
      have hle : dmin ≤ dist q₁ q₂ := Finset.inf'_le (fun p => dist p.1 p.2) hmem
      linarith only [hle]
    · refine ⟨1, zero_lt_one, fun q₁ hq₁ q₂ hq₂ hne => ?_⟩
      exfalso
      have he := Finset.not_nonempty_iff_eq_empty.1 hp
      exact Finset.not_mem_empty (q₁, q₂) (he ▸ Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hq₁, hq₂⟩, hne⟩)
  obtain ⟨δ, hδ, hsep⟩ := hex_δ
  have hsum_le : ∀ m : ℕ, ∑ q ∈ Q, ballActivity S q δ m ≤ (Emax : ℝ≥0∞) + n := by
    intro m
    letI : MeasurableSpace (S.rep m).1.2.tree.Preimage := borel (S.rep m).1.2.tree.Preimage
    haveI : BorelSpace (S.rep m).1.2.tree.Preimage := ⟨rfl⟩
    let B : DM.PointedClasses 0 (2 + S.r) → Set (S.rep m).1.2.tree.Preimage := fun q =>
      {p | dist ((S.L m).point p) q < δ}
    have hcont : Continuous (S.L m).point := continuous_auxMarks_point hCF (S.L m)
    have hmeas : ∀ q, MeasurableSet (B q) := fun q => (Metric.isOpen_ball.preimage hcont).measurableSet
    have hdisj : (Q : Set (DM.PointedClasses 0 (2 + S.r))).PairwiseDisjoint B := by
      intro q₁ hq₁ q₂ hq₂ hne
      show Disjoint (B q₁) (B q₂)
      rw [Set.disjoint_left]
      intro p hp₁ hp₂
      have htri := dist_triangle q₁ ((S.L m).point p) q₂
      have hsym : dist q₁ ((S.L m).point p) = dist ((S.L m).point p) q₁ := dist_comm _ _
      have h2 := hsep q₁ hq₁ q₂ hq₂ hne
      have hp₁' : dist ((S.L m).point p) q₁ < δ := hp₁
      have hp₂' : dist ((S.L m).point p) q₂ < δ := hp₂
      linarith only [htri, hsym, hp₁', hp₂', h2]
    calc ∑ q ∈ Q, ballActivity S q δ m
        = ∑ q ∈ Q, floerActivityMeasure (S.rep m).1.2 (B q) :=
          Finset.sum_congr rfl fun q _ => (floerActivityMeasure_apply (S.rep m).1.2 (hmeas q)).symm
      _ = floerActivityMeasure (S.rep m).1.2 (⋃ q ∈ Q, B q) :=
          (measure_biUnion_finset hdisj fun q _ => hmeas q).symm
      _ ≤ floerActivityMeasure (S.rep m).1.2 Set.univ := measure_mono (Set.subset_univ _)
      _ = floerActivityOn σ (S.rep m).1.2.toData Set.univ :=
          floerActivityMeasure_apply (S.rep m).1.2 MeasurableSet.univ
      _ ≤ (Emax : ℝ≥0∞) + n := floerActivityOn_univ_le _ (hE _ (S.rep m).1.2)
  have hle_liminf : ∑ q ∈ Q, concentration S q ≤
      ∑ q ∈ Q, Filter.liminf (fun m => ballActivity S q δ m) atTop :=
    Finset.sum_le_sum fun q _ => iInf_le_of_le δ (iInf_le_of_le hδ le_rfl)
  have hsum_liminf : ∑ q ∈ Q, Filter.liminf (fun m => ballActivity S q δ m) atTop ≤
      Filter.liminf (fun m => ∑ q ∈ Q, ballActivity S q δ m) atTop :=
    sum_liminf_le_liminf_sum Q (fun q m => ballActivity S q δ m)
  have hlim_le : Filter.liminf (fun m => ∑ q ∈ Q, ballActivity S q δ m) atTop ≤ (Emax : ℝ≥0∞) + n :=
    Filter.liminf_le_of_le (by isBoundedDefault) fun b hb => by
      obtain ⟨m, hm⟩ := hb.exists
      exact hm.trans (hsum_le m)
  exact hle_liminf.trans (hsum_liminf.trans hlim_le)

omit [FiniteDimensional ℝ E] in
private lemma floerActivityOn_congr_rep
    {a b : StableTrajectory σ γm γp} (hab : a = b)
    (P : a.1.2.tree.Preimage → Prop) (Q : b.1.2.tree.Preimage → Prop)
    (hPQ : ∀ p : a.1.2.tree.Preimage,
      P p ↔ Q (cast (congrArg (fun c : StableTrajectory σ γm γp => c.1.2.tree.Preimage) hab) p)) :
    floerActivityOn σ a.1.2.toData {p | P p} = floerActivityOn σ b.1.2.toData {p | Q p} := by
  subst hab
  congr 1
  ext p
  exact hPQ p

/-- Fiberwise concentration bound under a continuous forgetful map `π` intertwining two
`FloerMarkedSeq`s on matching representatives. -/
theorem forget_fiber_concentration_le (hCF : GW.ContinuousFibres D.curves)
    {S₀ S' : FloerMarkedSeq D x}
    (φ_sub : ℕ → ℕ) (hφ_sub : StrictMono φ_sub)
    (hrep : ∀ m, S'.rep m = S₀.rep (φ_sub m))
    (π : DM.PointedClasses 0 (2 + S'.r) → DM.PointedClasses 0 (2 + S₀.r))
    (hπ_cont : letI := D.curves.points 0 (2 + S'.r); letI := D.curves.points 0 (2 + S₀.r);
      Continuous π)
    (hπ_eq : ∀ m (p : (S'.rep m).1.2.tree.Preimage),
      π ((S'.L m).point p) =
        (S₀.L (φ_sub m)).point (cast (congrArg (fun a => a.1.2.tree.Preimage) (hrep m)) p))
    (ψ : ℕ → ℕ) (hψ : StrictMono ψ)
    (q : DM.PointedClasses 0 (2 + S₀.r)) (F : Finset (DM.PointedClasses 0 (2 + S'.r)))
    (hF : ∀ p ∈ F, π p = q) :
    ∑ p ∈ F, concentration (subSeq S' ψ hψ) p ≤
      concentration (subSeq S₀ (φ_sub ∘ ψ) (hφ_sub.comp hψ)) q := by
  classical
  letI : MetricSpace (DM.PointedClasses 0 (2 + S'.r)) := D.curves.points 0 (2 + S'.r)
  letI : MetricSpace (DM.PointedClasses 0 (2 + S₀.r)) := D.curves.points 0 (2 + S₀.r)
  refine le_iInf fun δ₀ => le_iInf fun hδ₀ => ?_
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧
      (∀ p₁ ∈ F, ∀ p₂ ∈ F, p₁ ≠ p₂ → 2 * δ ≤ dist p₁ p₂) ∧
      (∀ p ∈ F, ∀ z : DM.PointedClasses 0 (2 + S'.r), dist z p < δ → dist (π z) q < δ₀) := by
    have hcont_at : ∀ p ∈ F, ∃ δp : ℝ, 0 < δp ∧
        ∀ z : DM.PointedClasses 0 (2 + S'.r), dist z p < δp → dist (π z) q < δ₀ := by
      intro p hp
      obtain ⟨δp, hδp, hmap⟩ := (Metric.continuousAt_iff (f := π) (a := p)).1 hπ_cont.continuousAt δ₀ hδ₀
      refine ⟨δp, hδp, fun z hz => ?_⟩
      rw [← hF p hp]
      exact hmap hz
    by_cases hFe : F.Nonempty
    · choose δp hδp_pos hδp_map using fun p : F => hcont_at p.1 p.2
      let d_cont := Finset.univ.inf' (Finset.univ_nonempty_iff.2 hFe.to_subtype) δp
      have hd_cont_pos : 0 < d_cont := (Finset.lt_inf'_iff _).2 fun p _ => hδp_pos p
      let pairs := (F ×ˢ F).filter fun uv => uv.1 ≠ uv.2
      by_cases hp : pairs.Nonempty
      · let d_sep := (pairs.inf' hp fun uv => dist uv.1 uv.2) / 2
        have hd_sep_pos : 0 < d_sep := half_pos ((Finset.lt_inf'_iff hp).2 fun uv huv =>
          dist_pos.2 (Finset.mem_filter.1 huv).2)
        refine ⟨min d_cont d_sep, lt_min hd_cont_pos hd_sep_pos, ?_, ?_⟩
        · intro p₁ hp₁ p₂ hp₂ hne
          have hmem : (p₁, p₂) ∈ pairs := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp₁, hp₂⟩, hne⟩
          have hle : d_sep * 2 ≤ dist p₁ p₂ := by
            have h1 := Finset.inf'_le (fun uv => dist uv.1 uv.2) hmem
            show (pairs.inf' hp fun uv => dist uv.1 uv.2) / 2 * 2 ≤ dist p₁ p₂
            linarith only [h1]
          have hmin : min d_cont d_sep ≤ d_sep := min_le_right _ _
          linarith only [hle, hmin]
        · intro p hp z hz
          have hle : min d_cont d_sep ≤ δp ⟨p, hp⟩ :=
            (min_le_left _ _).trans (Finset.inf'_le δp (Finset.mem_univ _))
          exact hδp_map ⟨p, hp⟩ z (lt_of_lt_of_le hz hle)
      · refine ⟨d_cont, hd_cont_pos, fun p₁ hp₁ p₂ hp₂ hne => ?_, fun p hp z hz => ?_⟩
        · exfalso
          have he := Finset.not_nonempty_iff_eq_empty.1 hp
          exact Finset.not_mem_empty (p₁, p₂) (he ▸ Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp₁, hp₂⟩, hne⟩)
        · exact hδp_map ⟨p, hp⟩ z (lt_of_lt_of_le hz (Finset.inf'_le δp (Finset.mem_univ _)))
    · refine ⟨1, zero_lt_one, fun p₁ hp₁ => absurd hp₁ (by simp [Finset.not_nonempty_iff_eq_empty.1 hFe]),
        fun p hp => absurd hp (by simp [Finset.not_nonempty_iff_eq_empty.1 hFe])⟩
  obtain ⟨δ, hδ, hsep, hmap⟩ := hex_δ
  have hterm : ∀ m : ℕ,
      ∑ p ∈ F, ballActivity (subSeq S' ψ hψ) p δ m ≤
        ballActivity (subSeq S₀ (φ_sub ∘ ψ) (hφ_sub.comp hψ)) q δ₀ m := by
    intro m
    let k' := ψ m
    have hrep_eq : S'.rep k' = S₀.rep (φ_sub k') := hrep k'
    letI : MeasurableSpace (S'.rep k').1.2.tree.Preimage := borel (S'.rep k').1.2.tree.Preimage
    haveI : BorelSpace (S'.rep k').1.2.tree.Preimage := ⟨rfl⟩
    let B : DM.PointedClasses 0 (2 + S'.r) → Set (S'.rep k').1.2.tree.Preimage := fun p =>
      {z | dist ((S'.L k').point z) p < δ}
    have hcont : Continuous (S'.L k').point := continuous_auxMarks_point hCF (S'.L k')
    have hmeas : ∀ p, MeasurableSet (B p) := fun p => (Metric.isOpen_ball.preimage hcont).measurableSet
    have hdisj : (F : Set (DM.PointedClasses 0 (2 + S'.r))).PairwiseDisjoint B := by
      intro p₁ hp₁ p₂ hp₂ hne
      show Disjoint (B p₁) (B p₂)
      rw [Set.disjoint_left]
      intro z hz₁ hz₂
      have htri := dist_triangle p₁ ((S'.L k').point z) p₂
      have hsym : dist p₁ ((S'.L k').point z) = dist ((S'.L k').point z) p₁ := dist_comm _ _
      have h2 := hsep p₁ hp₁ p₂ hp₂ hne
      have hz₁' : dist ((S'.L k').point z) p₁ < δ := hz₁
      have hz₂' : dist ((S'.L k').point z) p₂ < δ := hz₂
      linarith only [htri, hsym, hz₁', hz₂', h2]
    have hsub : (⋃ p ∈ F, B p) ⊆
        {z : (S'.rep k').1.2.tree.Preimage |
          dist ((S₀.L (φ_sub k')).point (cast (congrArg (fun a => a.1.2.tree.Preimage) hrep_eq) z)) q < δ₀} := by
      intro z hz
      obtain ⟨p, hpF, hzp⟩ := Set.mem_iUnion₂.1 hz
      show dist ((S₀.L (φ_sub k')).point (cast (congrArg (fun a => a.1.2.tree.Preimage) hrep_eq) z)) q < δ₀
      rw [← hπ_eq k' z]
      exact hmap p hpF _ hzp
    have hmeas_union : MeasurableSet (⋃ p ∈ F, B p) :=
      Finset.measurableSet_biUnion F fun p _ => hmeas p
    calc ∑ p ∈ F, ballActivity (subSeq S' ψ hψ) p δ m
        = ∑ p ∈ F, floerActivityMeasure (S'.rep k').1.2 (B p) :=
          Finset.sum_congr rfl fun p _ => (floerActivityMeasure_apply (S'.rep k').1.2 (hmeas p)).symm
      _ = floerActivityMeasure (S'.rep k').1.2 (⋃ p ∈ F, B p) :=
          (measure_biUnion_finset hdisj fun p _ => hmeas p).symm
      _ = floerActivityOn σ (S'.rep k').1.2.toData (⋃ p ∈ F, B p) :=
          floerActivityMeasure_apply (S'.rep k').1.2 hmeas_union
      _ ≤ floerActivityOn σ (S'.rep k').1.2.toData
            {z | dist ((S₀.L (φ_sub k')).point (cast (congrArg (fun a => a.1.2.tree.Preimage) hrep_eq) z)) q < δ₀} :=
          floerActivityOn_mono _ hsub
      _ = ballActivity (subSeq S₀ (φ_sub ∘ ψ) (hφ_sub.comp hψ)) q δ₀ m :=
          floerActivityOn_congr_rep hrep_eq _ _ (fun _ => Iff.rfl)
  have hle_liminf : ∑ p ∈ F, concentration (subSeq S' ψ hψ) p ≤
      ∑ p ∈ F, Filter.liminf (fun m => ballActivity (subSeq S' ψ hψ) p δ m) atTop :=
    Finset.sum_le_sum fun p _ => iInf_le_of_le δ (iInf_le_of_le hδ le_rfl)
  have hsum_liminf : ∑ p ∈ F, Filter.liminf (fun m => ballActivity (subSeq S' ψ hψ) p δ m) atTop ≤
      Filter.liminf (fun m => ∑ p ∈ F, ballActivity (subSeq S' ψ hψ) p δ m) atTop :=
    sum_liminf_le_liminf_sum F (fun p m => ballActivity (subSeq S' ψ hψ) p δ m)
  have hlim_mono : Filter.liminf (fun m => ∑ p ∈ F, ballActivity (subSeq S' ψ hψ) p δ m) atTop ≤
      Filter.liminf (fun m => ballActivity (subSeq S₀ (φ_sub ∘ ψ) (hφ_sub.comp hψ)) q δ₀ m) atTop :=
    Filter.liminf_le_liminf (Filter.Eventually.of_forall hterm) (by isBoundedDefault) (by isBoundedDefault)
  exact hle_liminf.trans (hsum_liminf.trans hlim_mono)

/-- If `¬ S.NoConcentration`, then on some subsequence `φ` there is a point `q₁` with
`ENNReal.ofReal h ≤ concentration (subSeq S φ hφ) q₁`. -/
theorem exists_concentration_of_not_noConcentration
    {C : DM.CurveMetrics} {A : DM.CurveCharts} (hData : Genus0DMData C A) (hD : D.curves = C)
    {h : ℝ} (_hh : 0 < h) (hQ : ActivityQuantized D σ γm γp x h)
    (S : FloerMarkedSeq D x) (hconc : ¬ S.NoConcentration) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (q₁ : DM.PointedClasses 0 (2 + S.r)),
      ENNReal.ofReal h ≤ concentration (subSeq S φ hφ) q₁ := by
  classical
  have hsr : DM.stableRange 0 (2 + S.r) := by unfold DM.stableRange; have := S.r_pos; omega
  have hsr1 : DM.stableRange 0 (2 + (S.r + 1)) := by unfold DM.stableRange; have := S.r_pos; omega
  have hcomp_pt : @CompactSpace (DM.PointedClasses 0 (2 + S.r))
      (D.curves.points 0 (2 + S.r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
    rw [hD]
    obtain ⟨ek, _⟩ := hData.lastSection S.r hsr
    letI : MetricSpace (DM.StableClasses 0 (2 + S.r + 1)) := C.curves 0 (2 + S.r + 1)
    letI : MetricSpace (DM.PointedClasses 0 (2 + S.r)) := C.points 0 (2 + S.r)
    haveI : CompactSpace (DM.StableClasses 0 (2 + S.r + 1)) := by
      simpa only [Nat.add_assoc] using (hData.atlas (S.r + 1) hsr1).1
    exact ek.compactSpace
  letI : MetricSpace (DM.PointedClasses 0 (2 + S.r)) := D.curves.points 0 (2 + S.r)
  haveI : CompactSpace (DM.PointedClasses 0 (2 + S.r)) := hcomp_pt
  unfold FloerMarkedSeq.NoConcentration at hconc
  push_neg at hconc
  obtain ⟨η, hη_pos, hfail⟩ := hconc
  have hex_step : ∀ j prev : ℕ, ∃ p : ℕ × DM.PointedClasses 0 (2 + S.r),
      prev < p.1 ∧ η < ballActivity S p.2 (1 / ((j : ℝ) + 1)) p.1 := by
    intro j prev
    have hδ : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    have hfreq := hfail (1 / ((j : ℝ) + 1)) hδ
    rw [Filter.not_eventually, Filter.frequently_atTop] at hfreq
    obtain ⟨m, hm, hnot⟩ := hfreq (prev + 1)
    push_neg at hnot
    obtain ⟨z, hz⟩ := hnot
    exact ⟨(m, z), by omega, hz⟩
  let build : ℕ → ℕ × DM.PointedClasses 0 (2 + S.r) :=
    Nat.rec (Classical.choose (hex_step 0 0)) fun j prev =>
      Classical.choose (hex_step (j + 1) prev.1)
  let φ₀ : ℕ → ℕ := fun j => (build j).1
  let zseq : ℕ → DM.PointedClasses 0 (2 + S.r) := fun j => (build j).2
  have hφ₀_mono : StrictMono φ₀ := strictMono_nat_of_lt_succ fun j =>
    (Classical.choose_spec (hex_step (j + 1) (build j).1)).1
  have hz_gt : ∀ j : ℕ, η < ballActivity S (zseq j) (1 / ((j : ℝ) + 1)) (φ₀ j) := by
    intro j
    cases j with
    | zero => exact (Classical.choose_spec (hex_step 0 0)).2
    | succ j => exact (Classical.choose_spec (hex_step (j + 1) (build j).1)).2
  obtain ⟨q₁, ψ, hψ, hlim⟩ := CompactSpace.tendsto_subseq zseq
  refine ⟨φ₀ ∘ ψ, hφ₀_mono.comp hψ, q₁, ?_⟩
  have hge_η : η ≤ concentration (subSeq S (φ₀ ∘ ψ) (hφ₀_mono.comp hψ)) q₁ := by
    refine le_iInf fun δ => le_iInf fun hδ => ?_
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    have hclose : ∀ᶠ j in atTop, dist (zseq (ψ j)) q₁ < δ / 2 :=
      Filter.eventually_atTop.2 (Metric.tendsto_atTop.1 hlim (δ / 2) (half_pos hδ))
    have hsmall : ∀ᶠ j in atTop, 1 / (((ψ j : ℕ) : ℝ) + 1) < δ / 2 :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop).eventually (gt_mem_nhds (half_pos hδ))
    filter_upwards [hclose, hsmall] with j hcj hsj
    refine (hz_gt (ψ j)).le.trans ?_
    refine floerActivityOn_mono _ fun p hp => ?_
    have htri := dist_triangle ((S.L (φ₀ (ψ j))).point p) (zseq (ψ j)) q₁
    have hp' : dist ((S.L (φ₀ (ψ j))).point p) (zseq (ψ j)) < 1 / (((ψ j : ℕ) : ℝ) + 1) := hp
    change dist ((S.L (φ₀ (ψ j))).point p) q₁ < δ
    linarith only [htri, hp', hcj, hsj]
  rcases hQ (subSeq S (φ₀ ∘ ψ) (hφ₀_mono.comp hψ)) q₁ with h0 | hge
  · rw [h0] at hge_η
    exact absurd hge_η (not_le.2 hη_pos)
  · exact hge

theorem potential_lt_top (hCF : GW.ContinuousFibres D.curves)
    {Emax : ℝ≥0} (hE : ∀ (k : ℕ) (a : FloerTrajectory σ γm γp k), floerTotalEnergy σ a.toData ≤ Emax)
    {h : ℝ} (hh : 0 < h) (S : FloerMarkedSeq D x) :
    potential S h < ⊤ := by
  let M : ℕ := 2 * Nat.floor (2 * ((Emax : ℝ) + (n : ℝ)) / h)
  have hle : potential S h ≤ (M : ℕ∞) := by
    refine iSup_le fun φ => iSup_le fun hφ => iSup_le fun Q => ?_
    have hsum_enn : ∑ q ∈ Q, concentration (subSeq S φ hφ) q ≤ (Emax : ℝ≥0∞) + n :=
      sum_concentration_le_univ hCF (subSeq S φ hφ) hE Q
    have hfin : ∀ q ∈ Q, concentration (subSeq S φ hφ) q ≠ ⊤ := fun q _ =>
      (concentration_lt_top (subSeq S φ hφ) hE q).ne
    have hsum_real : ∑ q ∈ Q, (concentration (subSeq S φ hφ) q).toReal ≤ (Emax : ℝ) + n := by
      rw [← ENNReal.toReal_sum hfin]
      have h1 := ENNReal.toReal_mono
        (ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, ENNReal.natCast_lt_top n⟩).ne hsum_enn
      simpa [ENNReal.toReal_add ENNReal.coe_ne_top (ENNReal.natCast_ne_top n)] using h1
    have hnat : ∑ q ∈ Q, (2 * Nat.floor (2 * (concentration (subSeq S φ hφ) q).toReal / h) - 1) ≤ M := by
      calc ∑ q ∈ Q, (2 * Nat.floor (2 * (concentration (subSeq S φ hφ) q).toReal / h) - 1)
          ≤ ∑ q ∈ Q, (2 * Nat.floor (2 * (concentration (subSeq S φ hφ) q).toReal / h)) :=
            Finset.sum_le_sum fun q _ => Nat.sub_le _ _
        _ = 2 * ∑ q ∈ Q, Nat.floor (2 * (concentration (subSeq S φ hφ) q).toReal / h) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * Nat.floor (∑ q ∈ Q, (2 * (concentration (subSeq S φ hφ) q).toReal / h)) :=
            Nat.mul_le_mul_left 2 (sum_floor_le_floor_sum Q _ fun q _ =>
              div_nonneg (by positivity) hh.le)
        _ = 2 * Nat.floor (2 * (∑ q ∈ Q, (concentration (subSeq S φ hφ) q).toReal) / h) := by
            rw [← Finset.sum_div, ← Finset.mul_sum]
        _ ≤ M := Nat.mul_le_mul_left 2 (Nat.floor_mono (div_le_div_of_nonneg_right
            (by linarith only [hsum_real]) hh.le))
    rw [← Nat.cast_sum]
    exact_mod_cast hnat
  exact lt_of_le_of_lt hle (ENat.coe_lt_top M)

theorem potential_pos_of_not_noConcentration
    {C : DM.CurveMetrics} {A : DM.CurveCharts} (hData : Genus0DMData C A) (hD : D.curves = C)
    {Emax : ℝ≥0} (hE : ∀ (k : ℕ) (a : FloerTrajectory σ γm γp k), floerTotalEnergy σ a.toData ≤ Emax)
    {h : ℝ} (hh : 0 < h) (hQ : ActivityQuantized D σ γm γp x h)
    (S : FloerMarkedSeq D x) (hconc : ¬ S.NoConcentration) :
    0 < potential S h := by
  obtain ⟨φ, hφ, q₁, hq₁⟩ := exists_concentration_of_not_noConcentration hData hD hh hQ S hconc
  have hreal : h ≤ (concentration (subSeq S φ hφ) q₁).toReal :=
    toReal_ge_of_ofReal_le (concentration_lt_top (subSeq S φ hφ) hE q₁) hq₁
  have hfl : 2 ≤ Nat.floor (2 * (concentration (subSeq S φ hφ) q₁).toReal / h) :=
    two_le_floor_two_mul_div hh hreal
  have hle : ((2 * Nat.floor (2 * (concentration (subSeq S φ hφ) q₁).toReal / h) - 1 : ℕ) : ℕ∞) ≤
      potential S h := by
    unfold potential
    have h1 : (∑ q ∈ ({q₁} : Finset (DM.PointedClasses 0 (2 + S.r))),
        ((2 * Nat.floor (2 * (concentration (subSeq S φ hφ) q).toReal / h) - 1 : ℕ) : ℕ∞)) ≤
        ⨆ (φ' : ℕ → ℕ) (hφ' : StrictMono φ') (Q : Finset (DM.PointedClasses 0 (2 + S.r))),
          ∑ q ∈ Q, ((2 * Nat.floor (2 * (concentration (subSeq S φ' hφ') q).toReal / h) - 1 : ℕ) : ℕ∞) :=
      le_iSup_of_le φ (le_iSup_of_le hφ (le_iSup_of_le ({q₁} : Finset _) le_rfl))
    simpa only [Finset.sum_singleton] using h1
  have hpos_nat : 0 < 2 * Nat.floor (2 * (concentration (subSeq S φ hφ) q₁).toReal / h) - 1 :=
    Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2 * 2) (Nat.mul_le_mul_left 2 hfl))
  exact lt_of_lt_of_le (Nat.cast_lt.2 hpos_nat) hle

/-- Extract a potential-maximizing subsequence `φ` and finite concentration set `Q` (`q₀ ∈ Q`). -/
theorem exists_maximizer
    {C : DM.CurveMetrics} {A : DM.CurveCharts} (hData : Genus0DMData C A) (hD : D.curves = C)
    (hCF : GW.ContinuousFibres D.curves)
    {Emax : ℝ≥0} (hE : ∀ (k : ℕ) (a : FloerTrajectory σ γm γp k), floerTotalEnergy σ a.toData ≤ Emax)
    {h : ℝ} (hh : 0 < h) (hQ : ActivityQuantized D σ γm γp x h)
    (S : FloerMarkedSeq D x) (hconc : ¬ S.NoConcentration) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (Q : Finset (DM.PointedClasses 0 (2 + S.r)))
      (q₀ : DM.PointedClasses 0 (2 + S.r)),
      q₀ ∈ Q ∧
      potential S h = ∑ q ∈ Q, ((2 * Nat.floor (2 * (concentration (subSeq S φ hφ) q).toReal / h) - 1 : ℕ) : ℕ∞) ∧
      (∀ q ∈ Q, ENNReal.ofReal h ≤ concentration (subSeq S φ hφ) q) ∧
      (∀ (ψ : ℕ → ℕ) (hψ : StrictMono ψ),
        (∀ q ∉ Q, concentration (subSeq (subSeq S φ hφ) ψ hψ) q = 0) ∧
        (∀ q ∈ Q,
          Nat.floor (2 * (concentration (subSeq (subSeq S φ hφ) ψ hψ) q).toReal / h) =
            Nat.floor (2 * (concentration (subSeq S φ hφ) q).toReal / h))) := by
  classical
  have hlt : potential S h < ⊤ := potential_lt_top hCF hE hh S
  have hpos : 0 < potential S h := potential_pos_of_not_noConcentration hData hD hE hh hQ S hconc
  obtain ⟨P, hP⟩ := WithTop.ne_top_iff_exists.1 hlt.ne
  have hatt : ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (Q₀ : Finset (DM.PointedClasses 0 (2 + S.r))),
      potential S h = ∑ q ∈ Q₀, ((2 * Nat.floor (2 * (concentration (subSeq S φ hφ) q).toReal / h) - 1 : ℕ) : ℕ∞) := by
    by_contra hnone
    have hle_pred : potential S h ≤ ((P - 1 : ℕ) : ℕ∞) := by
      refine iSup_le fun φ => iSup_le fun hφ => iSup_le fun Q₀ => ?_
      have hleP : (∑ q ∈ Q₀, ((2 * Nat.floor (2 * (concentration (subSeq S φ hφ) q).toReal / h) - 1 : ℕ) : ℕ∞)) ≤
          (P : ℕ∞) := by
        rw [show (P : ℕ∞) = potential S h from hP]
        unfold potential
        exact le_iSup_of_le φ (le_iSup_of_le hφ (le_iSup_of_le Q₀ le_rfl))
      have hneP : (∑ q ∈ Q₀, ((2 * Nat.floor (2 * (concentration (subSeq S φ hφ) q).toReal / h) - 1 : ℕ) : ℕ∞)) ≠
          (P : ℕ∞) := fun heq => hnone ⟨φ, hφ, Q₀, hP.symm.trans heq.symm⟩
      set s : ℕ := ∑ q ∈ Q₀, (2 * Nat.floor (2 * (concentration (subSeq S φ hφ) q).toReal / h) - 1)
      have hs_eq : (∑ q ∈ Q₀, ((2 * Nat.floor (2 * (concentration (subSeq S φ hφ) q).toReal / h) - 1 : ℕ) : ℕ∞)) = (s : ℕ∞) :=
        (Nat.cast_sum Q₀ _).symm
      rw [hs_eq] at hleP hneP ⊢
      have hs_le : s ≤ P := Nat.cast_le.1 hleP
      have hs_ne : s ≠ P := fun he => hneP (congrArg Nat.cast he)
      exact_mod_cast (by omega : s ≤ P - 1)
    rw [← hP] at hle_pred hpos
    have hPpos : 0 < P := Nat.cast_lt.1 hpos
    have hP_le : P ≤ P - 1 := Nat.cast_le.1 hle_pred
    omega
  obtain ⟨φ, hφ, Q₀, hQ₀_eq⟩ := hatt
  let Q : Finset (DM.PointedClasses 0 (2 + S.r)) :=
    Q₀.filter fun q => ENNReal.ofReal h ≤ concentration (subSeq S φ hφ) q
  have hQ_ge : ∀ q ∈ Q, ENNReal.ofReal h ≤ concentration (subSeq S φ hφ) q :=
    fun q hq => (Finset.mem_filter.1 hq).2
  have hQ_eq : potential S h =
      ∑ q ∈ Q, ((2 * Nat.floor (2 * (concentration (subSeq S φ hφ) q).toReal / h) - 1 : ℕ) : ℕ∞) := by
    rw [hQ₀_eq]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ Q₀) fun q hq hqnot => ?_
    have hnot : ¬ ENNReal.ofReal h ≤ concentration (subSeq S φ hφ) q := fun hle =>
      hqnot (Finset.mem_filter.2 ⟨hq, hle⟩)
    rcases hQ (subSeq S φ hφ) q with h0 | hge
    · simp [h0]
    · exact absurd hge hnot
  have hQ_ne : Q.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.1 hemp, Finset.sum_empty] at hQ_eq
    rw [hQ_eq] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨q₀, hq₀⟩ := hQ_ne
  refine ⟨φ, hφ, Q, q₀, hq₀, hQ_eq, hQ_ge, fun ψ hψ => ?_⟩
  let S' := subSeq (subSeq S φ hφ) ψ hψ
  have hmono_fl : ∀ q ∈ Q,
      Nat.floor (2 * (concentration (subSeq S φ hφ) q).toReal / h) ≤
        Nat.floor (2 * (concentration S' q).toReal / h) := by
    intro q _
    refine Nat.floor_mono (div_le_div_of_nonneg_right ?_ hh.le)
    have hle := concentration_mono_sub (subSeq S φ hφ) ψ hψ q
    have htr := ENNReal.toReal_mono (concentration_lt_top S' hE q).ne hle
    linarith only [htr]
  have hsum_le_pot :
      ∀ R : Finset (DM.PointedClasses 0 (2 + S.r)),
        ∑ q ∈ R, ((2 * Nat.floor (2 * (concentration S' q).toReal / h) - 1 : ℕ) : ℕ∞) ≤
          potential S h := fun R =>
    le_iSup_of_le (φ ∘ ψ) (le_iSup_of_le (hφ.comp hψ) (le_iSup_of_le R le_rfl))
  constructor
  · intro q hqnot
    rcases hQ S' q with h0 | hge
    · exact h0
    · exfalso
      have hreal : h ≤ (concentration S' q).toReal :=
        toReal_ge_of_ofReal_le (concentration_lt_top S' hE q) hge
      have hflq : 2 ≤ Nat.floor (2 * (concentration S' q).toReal / h) :=
        two_le_floor_two_mul_div hh hreal
      have hle_ins := hsum_le_pot (insert q Q)
      rw [Finset.sum_insert hqnot, hQ_eq] at hle_ins
      have hQ_le :
          ∑ p ∈ Q, ((2 * Nat.floor (2 * (concentration (subSeq S φ hφ) p).toReal / h) - 1 : ℕ) : ℕ∞) ≤
          ∑ p ∈ Q, ((2 * Nat.floor (2 * (concentration S' p).toReal / h) - 1 : ℕ) : ℕ∞) :=
        Finset.sum_le_sum fun p hp => by
          have hmf := hmono_fl p hp
          exact_mod_cast (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 hmf) 1)
      set a := 2 * Nat.floor (2 * (concentration S' q).toReal / h) - 1
      set b := ∑ p ∈ Q, (2 * Nat.floor (2 * (concentration (subSeq S φ hφ) p).toReal / h) - 1)
      have hlt_a : 0 < a :=
        Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2 * 2) (Nat.mul_le_mul_left 2 hflq))
      have hb1 : (∑ p ∈ Q, ((2 * Nat.floor (2 * (concentration (subSeq S φ hφ) p).toReal / h) - 1 : ℕ) : ℕ∞)) = (b : ℕ∞) :=
        (Nat.cast_sum Q _).symm
      have h1 : ((a + b : ℕ) : ℕ∞) ≤ (b : ℕ∞) := by
        rw [Nat.cast_add, ← hb1]
        exact (add_le_add_left hQ_le _).trans hle_ins
      have h2 : a + b ≤ b := Nat.cast_le.1 h1
      exact Nat.not_lt.2 h2 (Nat.lt_add_of_pos_left hlt_a)
  · intro q hq
    apply le_antisymm _ (hmono_fl q hq)
    by_contra hlt_fl
    push_neg at hlt_fl
    have hleQ := hsum_le_pot Q
    rw [hQ_eq] at hleQ
    have hstrict :
        ∑ p ∈ Q, (2 * Nat.floor (2 * (concentration (subSeq S φ hφ) p).toReal / h) - 1) <
        ∑ p ∈ Q, (2 * Nat.floor (2 * (concentration S' p).toReal / h) - 1) := by
      refine Finset.sum_lt_sum (fun p hp => Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 (hmono_fl p hp)) 1) ?_
      refine ⟨q, hq, ?_⟩
      have hge_q : 2 ≤ Nat.floor (2 * (concentration (subSeq S φ hφ) q).toReal / h) :=
        two_le_floor_two_mul_div hh
          (toReal_ge_of_ofReal_le (concentration_lt_top (subSeq S φ hφ) hE q) (hQ_ge q hq))
      set u := Nat.floor (2 * (concentration (subSeq S φ hφ) q).toReal / h)
      set v := Nat.floor (2 * (concentration S' q).toReal / h)
      have h2u_ge : 1 ≤ 2 * u := Nat.le_trans (by decide : 1 ≤ 2 * 2) (Nat.mul_le_mul_left 2 hge_q)
      have h2uv : 2 * u < 2 * v := Nat.mul_lt_mul_of_pos_left hlt_fl (by decide : 0 < 2)
      exact Nat.sub_lt_sub_right h2u_ge h2uv
    rw [← Nat.cast_sum, ← Nat.cast_sum] at hleQ
    have hle_nat :
        ∑ p ∈ Q, (2 * Nat.floor (2 * (concentration S' p).toReal / h) - 1) ≤
        ∑ p ∈ Q, (2 * Nat.floor (2 * (concentration (subSeq S φ hφ) p).toReal / h) - 1) := by
      exact_mod_cast hleQ
    exact not_le.2 hstrict hle_nat

/-- Diagonal subsequence stabilizing `concentration S q₀` across all further subsequences. -/
theorem exists_concentration_stable_subseq
    {Emax : ℝ≥0} (hE : ∀ (k : ℕ) (a : FloerTrajectory σ γm γp k), floerTotalEnergy σ a.toData ≤ Emax)
    (S : FloerMarkedSeq D x) (q₀ : DM.PointedClasses 0 (2 + S.r)) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ),
      ∀ (ψ : ℕ → ℕ) (hψ : StrictMono ψ),
        concentration (subSeq (subSeq S φ hφ) ψ hψ) q₀ = concentration (subSeq S φ hφ) q₀ := by
  classical
  let supC : ℝ≥0∞ := ⨆ (φ : ℕ → ℕ) (_ : StrictMono φ), concentration (subSeq S φ ‹_›) q₀
  have hsup_lt : supC < ⊤ :=
    lt_of_le_of_lt (iSup_le fun φ => iSup_le fun hφ => concentration_le_univ (subSeq S φ hφ) hE q₀)
      (ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, ENNReal.natCast_lt_top n⟩)
  have hstep : ∀ (j : ℕ) (prev : ℕ),
      ∃ m : ℕ, prev < m ∧ ENNReal.ofReal (supC.toReal - 1 / ((j : ℝ) + 1)) ≤
        ballActivity S q₀ (1 / ((j : ℝ) + 1)) m := by
    intro j prev
    by_cases hs0 : supC = 0
    · refine ⟨prev + 1, by omega, ?_⟩
      rw [hs0, ENNReal.zero_toReal]
      have hneg : 0 - 1 / ((j : ℝ) + 1) ≤ 0 := by
        have hpos : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) := by positivity
        linarith only [hpos]
      rw [ENNReal.ofReal_of_nonpos hneg]
      exact zero_le _
    · have hpos : 0 < supC.toReal := ENNReal.toReal_pos hs0 hsup_lt.ne
      have hlt : ENNReal.ofReal (supC.toReal - 1 / ((j : ℝ) + 1)) < supC := by
        have h1 : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
        have hsub : supC.toReal - 1 / ((j : ℝ) + 1) < supC.toReal := by linarith only [h1]
        conv_rhs => rw [← ENNReal.ofReal_toReal hsup_lt.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 hsub
      have hex_φ : ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ),
          ENNReal.ofReal (supC.toReal - 1 / ((j : ℝ) + 1)) < concentration (subSeq S φ hφ) q₀ := by
        by_contra hno
        push_neg at hno
        exact not_lt.2 (iSup_le fun φ => iSup_le fun hφ => hno φ hφ) hlt
      obtain ⟨φ, hφ, hφ_gt⟩ := hex_φ
      have hδ : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      have hlim_gt : ENNReal.ofReal (supC.toReal - 1 / ((j : ℝ) + 1)) <
          Filter.liminf (fun m => ballActivity S q₀ (1 / ((j : ℝ) + 1)) (φ m)) atTop :=
        lt_of_lt_of_le hφ_gt (iInf_le_of_le (1 / ((j : ℝ) + 1)) (iInf_le_of_le hδ le_rfl))
      have hev := Filter.eventually_lt_of_lt_liminf hlim_gt (by isBoundedDefault)
      rw [Filter.eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      let k := max N (prev + 1)
      have hφk_gt : prev < φ k := lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_succ_self prev) (le_max_right N _)) (hφ.id_le k)
      exact ⟨φ k, hφk_gt, (hN k (le_max_left _ _)).le⟩
  let diag : ℕ → ℕ :=
    Nat.rec (Classical.choose (hstep 0 0)) fun j prev => Classical.choose (hstep (j + 1) prev)
  have hdiag_mono : StrictMono diag := strictMono_nat_of_lt_succ fun j =>
    (Classical.choose_spec (hstep (j + 1) (diag j))).1
  have hdiag_ge : ∀ j : ℕ, ENNReal.ofReal (supC.toReal - 1 / ((j : ℝ) + 1)) ≤
      ballActivity S q₀ (1 / ((j : ℝ) + 1)) (diag j) := fun j => by
    cases j with
    | zero => exact (Classical.choose_spec (hstep 0 0)).2
    | succ j => exact (Classical.choose_spec (hstep (j + 1) (diag j))).2
  have hdiag_eq : concentration (subSeq S diag hdiag_mono) q₀ = supC := by
    apply le_antisymm
    · exact le_iSup_of_le diag (le_iSup_of_le hdiag_mono le_rfl)
    · refine le_iInf fun δ => le_iInf fun hδ => ?_
      rw [← ENNReal.ofReal_toReal hsup_lt.ne]
      have hlim_le : Filter.liminf (fun j => ballActivity S q₀ δ (diag j)) atTop ≤ (Emax : ℝ≥0∞) + n :=
        Filter.liminf_le_of_le (by isBoundedDefault) fun b hb => by
          obtain ⟨m, hm⟩ := hb.exists
          exact hm.trans ((floerActivityOn_mono _ (Set.subset_univ _)).trans
            (floerActivityOn_univ_le _ (hE _ (S.rep (diag m)).1.2)))
      have hlim_ne_top : Filter.liminf (fun j => ballActivity S q₀ δ (diag j)) atTop ≠ ⊤ :=
        (hlim_le.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, ENNReal.natCast_lt_top n⟩)).ne
      refine (ENNReal.ofReal_le_iff_le_toReal hlim_ne_top).2 ?_
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hε hδ)
      have hev : ∀ᶠ j in atTop, ENNReal.ofReal (supC.toReal - ε) ≤
          ballActivity S q₀ δ (diag j) := by
        rw [Filter.eventually_atTop]
        refine ⟨N, fun j hj => ?_⟩
        have hj_lt : 1 / ((j : ℝ) + 1) < min ε δ :=
          lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hj 1)) hN
        have h1 : ENNReal.ofReal (supC.toReal - ε) ≤ ENNReal.ofReal (supC.toReal - 1 / ((j : ℝ) + 1)) :=
          ENNReal.ofReal_le_ofReal (by linarith only [(lt_min_iff.1 hj_lt).1])
        have h2 : ballActivity S q₀ (1 / ((j : ℝ) + 1)) (diag j) ≤ ballActivity S q₀ δ (diag j) :=
          floerActivityOn_mono _ fun p hp => lt_trans hp (lt_min_iff.1 hj_lt).2
        exact h1.trans ((hdiag_ge j).trans h2)
      have hlim_ge : ENNReal.ofReal (supC.toReal - ε) ≤
          Filter.liminf (fun j => ballActivity S q₀ δ (diag j)) atTop :=
        Filter.le_liminf_of_le (by isBoundedDefault) hev
      have htr := ENNReal.toReal_mono hlim_ne_top hlim_ge
      by_cases hsub : 0 ≤ supC.toReal - ε
      · rw [ENNReal.toReal_ofReal hsub] at htr
        linarith only [htr]
      · linarith only [hsub, ENNReal.toReal_nonneg (a := Filter.liminf (fun j => ballActivity S q₀ δ (diag j)) atTop)]
  refine ⟨diag, hdiag_mono, fun ψ hψ => ?_⟩
  apply le_antisymm
  · rw [hdiag_eq]
    exact le_iSup_of_le (diag ∘ ψ) (le_iSup_of_le (hdiag_mono.comp hψ) le_rfl)
  · exact concentration_mono_sub (subSeq S diag hdiag_mono) ψ hψ q₀

open Classical in
/-- Arithmetic potential drop for `FloerMarkedSeq`, mirroring `PotentialDrop.potential_lt_of_bubble_data`. -/
theorem potential_lt_of_bubble_data
    {S S₀ S' : FloerMarkedSeq D x} {h : ℝ} (hh : 0 < h)
    (hQ : ActivityQuantized D σ γm γp x h)
    {Emax : ℝ≥0} (hE : ∀ (k : ℕ) (a : FloerTrajectory σ γm γp k), floerTotalEnergy σ a.toData ≤ Emax)
    (Q : Finset (DM.PointedClasses 0 (2 + S₀.r)))
    (q₀ : DM.PointedClasses 0 (2 + S₀.r)) (hq₀ : q₀ ∈ Q)
    (hQ_eq : potential S h = ∑ q ∈ Q, ((2 * Nat.floor (2 * (concentration S₀ q).toReal / h) - 1 : ℕ) : ℕ∞))
    (hQ_ge : ∀ q ∈ Q, ENNReal.ofReal h ≤ concentration S₀ q)
    (hmax : ∀ (ψ : ℕ → ℕ) (hψ : StrictMono ψ),
      (∀ q ∉ Q, concentration (subSeq S₀ ψ hψ) q = 0) ∧
      (∀ q ∈ Q, Nat.floor (2 * (concentration (subSeq S₀ ψ hψ) q).toReal / h) =
        Nat.floor (2 * (concentration S₀ q).toReal / h)))
    (π : DM.PointedClasses 0 (2 + S'.r) → DM.PointedClasses 0 (2 + S₀.r))
    (hfib : ∀ (ψ : ℕ → ℕ) (hψ : StrictMono ψ),
      ∃ (ψ₀ : ℕ → ℕ) (hψ₀ : StrictMono ψ₀),
        ∀ Q' : Finset (DM.PointedClasses 0 (2 + S'.r)),
          (∀ p ∈ Q', ENNReal.ofReal h ≤ concentration (subSeq S' ψ hψ) p) →
          (∀ p ∈ Q', π p ∈ Q) ∧
          (∀ q ∈ Q, q ≠ q₀ →
            ∑ p ∈ Q'.filter (fun p => π p = q), (concentration (subSeq S' ψ hψ) p).toReal ≤
              (concentration (subSeq S₀ ψ₀ hψ₀) q).toReal) ∧
          ((2 ≤ (Q'.filter (fun p => π p = q₀)).card ∧
              ∑ p ∈ Q'.filter (fun p => π p = q₀), (concentration (subSeq S' ψ hψ) p).toReal ≤
                (concentration (subSeq S₀ ψ₀ hψ₀) q₀).toReal) ∨
           ∑ p ∈ Q'.filter (fun p => π p = q₀), (concentration (subSeq S' ψ hψ) p).toReal ≤
              (concentration (subSeq S₀ ψ₀ hψ₀) q₀).toReal - h / 2)) :
    potential S' h < potential S h := by
  classical
  let pot_nat : ℕ := ∑ q ∈ Q, (2 * Nat.floor (2 * (concentration S₀ q).toReal / h) - 1)
  have hpot_eq : potential S h = (pot_nat : ℕ∞) :=
    hQ_eq.trans (Nat.cast_sum Q _).symm
  have hpot_pos : 0 < pot_nat := by
    have h1 := two_le_floor_two_mul_div hh
      (toReal_ge_of_ofReal_le (concentration_lt_top S₀ hE q₀) (hQ_ge q₀ hq₀))
    have h2 : 2 * Nat.floor (2 * (concentration S₀ q₀).toReal / h) - 1 ≤ pot_nat :=
      Finset.single_le_sum (f := fun q => 2 * Nat.floor (2 * (concentration S₀ q).toReal / h) - 1)
        (fun _ _ => Nat.zero_le _) hq₀
    have h3 : 0 < 2 * Nat.floor (2 * (concentration S₀ q₀).toReal / h) - 1 :=
      Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2 * 2) (Nat.mul_le_mul_left 2 h1))
    exact Nat.lt_of_lt_of_le h3 h2
  have hle_pred : potential S' h ≤ ((pot_nat - 1 : ℕ) : ℕ∞) := by
    refine iSup_le fun ψ => iSup_le fun hψ => iSup_le fun Q_raw => ?_
    let Q' := Q_raw.filter fun p => ENNReal.ofReal h ≤ concentration (subSeq S' ψ hψ) p
    have hQ'_sum :
        ∑ p ∈ Q_raw, ((2 * Nat.floor (2 * (concentration (subSeq S' ψ hψ) p).toReal / h) - 1 : ℕ) : ℕ∞) =
        ∑ p ∈ Q', ((2 * Nat.floor (2 * (concentration (subSeq S' ψ hψ) p).toReal / h) - 1 : ℕ) : ℕ∞) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ Q_raw) fun p hp hpnot => ?_
      have hnot : ¬ ENNReal.ofReal h ≤ concentration (subSeq S' ψ hψ) p := fun hle =>
        hpnot (Finset.mem_filter.2 ⟨hp, hle⟩)
      rcases hQ (subSeq S' ψ hψ) p with h0 | hge
      · simp [h0]
      · exact absurd hge hnot
    rw [hQ'_sum, ← Nat.cast_sum]
    have hQ'_ge : ∀ p ∈ Q', ENNReal.ofReal h ≤ concentration (subSeq S' ψ hψ) p :=
      fun p hp => (Finset.mem_filter.1 hp).2
    obtain ⟨ψ₀, hψ₀, hall⟩ := hfib ψ hψ
    obtain ⟨hmaps, hother, hq0_case⟩ := hall Q' hQ'_ge
    have hm_ge : ∀ p ∈ Q', h ≤ (concentration (subSeq S' ψ hψ) p).toReal := fun p hp =>
      toReal_ge_of_ofReal_le (concentration_lt_top (subSeq S' ψ hψ) hE p) (hQ'_ge p hp)
    have hM_ge : ∀ q ∈ Q, h ≤ (concentration (subSeq S₀ ψ₀ hψ₀) q).toReal := fun q hq =>
      toReal_ge_of_ofReal_le (concentration_lt_top (subSeq S₀ ψ₀ hψ₀) hE q)
        ((hQ_ge q hq).trans (concentration_mono_sub S₀ ψ₀ hψ₀ q))
    have hfl_eq : ∀ q ∈ Q,
        Nat.floor (2 * (concentration (subSeq S₀ ψ₀ hψ₀) q).toReal / h) =
          Nat.floor (2 * (concentration S₀ q).toReal / h) := (hmax ψ₀ hψ₀).2
    have hpart : ∑ p ∈ Q', (2 * Nat.floor (2 * (concentration (subSeq S' ψ hψ) p).toReal / h) - 1) =
        ∑ q ∈ Q, ∑ p ∈ Q'.filter (fun p => π p = q),
          (2 * Nat.floor (2 * (concentration (subSeq S' ψ hψ) p).toReal / h) - 1) :=
      (Finset.sum_fiberwise_of_maps_to (s := Q') (t := Q) (g := π) (fun p hp => hmaps p hp) _).symm
    have hother_le : ∀ q ∈ Q, q ≠ q₀ →
        ∑ p ∈ Q'.filter (fun p => π p = q),
          (2 * Nat.floor (2 * (concentration (subSeq S' ψ hψ) p).toReal / h) - 1) ≤
        2 * Nat.floor (2 * (concentration S₀ q).toReal / h) - 1 := by
      intro q hq hne
      rw [← hfl_eq q hq]
      exact fiber_sum_le (Q'.filter fun p => π p = q)
        (fun p => (concentration (subSeq S' ψ hψ) p).toReal) hh
        (fun p hp => hm_ge p (Finset.mem_filter.1 hp).1)
        (hother q hq hne) (hM_ge q hq)
    have hq0_lt :
        ∑ p ∈ Q'.filter (fun p => π p = q₀),
          (2 * Nat.floor (2 * (concentration (subSeq S' ψ hψ) p).toReal / h) - 1) + 1 ≤
        2 * Nat.floor (2 * (concentration S₀ q₀).toReal / h) - 1 := by
      rw [← hfl_eq q₀ hq₀]
      rcases hq0_case with ⟨hcard2, hsum⟩ | hdrop
      · exact fiber_sum_lt_of_two (Q'.filter fun p => π p = q₀)
          (fun p => (concentration (subSeq S' ψ hψ) p).toReal) hh
          (fun p hp => hm_ge p (Finset.mem_filter.1 hp).1) hcard2 hsum (hM_ge q₀ hq₀)
      · exact fiber_sum_lt_of_drop (Q'.filter fun p => π p = q₀)
          (fun p => (concentration (subSeq S' ψ hψ) p).toReal) hh
          (fun p hp => hm_ge p (Finset.mem_filter.1 hp).1) hdrop (hM_ge q₀ hq₀)
    have hsum_nat :
        ∑ p ∈ Q', (2 * Nat.floor (2 * (concentration (subSeq S' ψ hψ) p).toReal / h) - 1) ≤
          pot_nat - 1 := by
      have h1 : ∑ q ∈ Q, ∑ p ∈ Q'.filter (fun p => π p = q),
            (2 * Nat.floor (2 * (concentration (subSeq S' ψ hψ) p).toReal / h) - 1) + 1 ≤
          pot_nat := by
        rw [← Finset.add_sum_erase _ _ hq₀]
        have h2 : pot_nat = (2 * Nat.floor (2 * (concentration S₀ q₀).toReal / h) - 1) +
            ∑ q ∈ Q.erase q₀, (2 * Nat.floor (2 * (concentration S₀ q).toReal / h) - 1) :=
          (Finset.add_sum_erase _ _ hq₀).symm
        rw [h2]
        have herase :
            ∑ q ∈ Q.erase q₀, ∑ p ∈ Q'.filter (fun p => π p = q),
              (2 * Nat.floor (2 * (concentration (subSeq S' ψ hψ) p).toReal / h) - 1) ≤
            ∑ q ∈ Q.erase q₀, (2 * Nat.floor (2 * (concentration S₀ q).toReal / h) - 1) :=
          Finset.sum_le_sum fun q hq =>
            hother_le q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)
        calc (∑ p ∈ Q'.filter (fun p => π p = q₀),
                (2 * Nat.floor (2 * (concentration (subSeq S' ψ hψ) p).toReal / h) - 1) +
              ∑ q ∈ Q.erase q₀, ∑ p ∈ Q'.filter (fun p => π p = q),
                (2 * Nat.floor (2 * (concentration (subSeq S' ψ hψ) p).toReal / h) - 1)) + 1
            = (∑ p ∈ Q'.filter (fun p => π p = q₀),
                (2 * Nat.floor (2 * (concentration (subSeq S' ψ hψ) p).toReal / h) - 1) + 1) +
              ∑ q ∈ Q.erase q₀, ∑ p ∈ Q'.filter (fun p => π p = q),
                (2 * Nat.floor (2 * (concentration (subSeq S' ψ hψ) p).toReal / h) - 1) := by
              rw [Nat.add_right_comm]
          _ ≤ (2 * Nat.floor (2 * (concentration S₀ q₀).toReal / h) - 1) +
              ∑ q ∈ Q.erase q₀, (2 * Nat.floor (2 * (concentration S₀ q).toReal / h) - 1) :=
              Nat.add_le_add hq0_lt herase
      rw [hpart]
      exact Nat.le_sub_of_add_le h1
    exact Nat.cast_le.2 hsum_nat
  rw [hpot_eq]
  exact lt_of_le_of_lt hle_pred (Nat.cast_lt.2 (Nat.sub_lt hpot_pos Nat.zero_lt_one))

end Concentration

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.ActivityMeasure
end
