import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex.RealizeAux

/-!
Realization of `M.U` as a `SobolevRealization B.S B.T k 2 M.U` when the curve has no nodes
(`a.domain.curve.nodes = ∅`) and `IsStandingOrder k`.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Manifold ContDiff BigOperators
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionPoint

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex

set_option maxHeartbeats 1200000

section PointValueHelpers

/-- Patching a.e. equality on an open subset of `PlaneCoord` from open neighborhoods. -/
theorem ae_eq_of_local_ae_eq {α : Type*} {U : Set PlaneCoord} {f g : PlaneCoord → α}
    (hloc : ∀ y ∈ U, ∃ V : Set PlaneCoord, IsOpen V ∧ y ∈ V ∧ V ⊆ U ∧
      f =ᵐ[volume.restrict V] g) :
    f =ᵐ[volume.restrict U] g := by
  classical
  choose V hVo hyV hVU hae using fun y : U => hloc y.1 y.2
  have hcov : U ⊆ ⋃ y : U, V y := fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hyV ⟨y, hy⟩⟩
  obtain ⟨t, ht, htcov⟩ := TopologicalSpace.isOpen_iUnion_countable V hVo
  have hsub : {x ∈ U | f x ≠ g x} ⊆ ⋃ y ∈ t, {x ∈ V y | f x ≠ g x} := by
    intro x ⟨hxU, hne⟩
    have hx' : x ∈ ⋃ y ∈ t, V y := htcov.symm ▸ hcov hxU
    obtain ⟨y, hy, hxV⟩ := mem_iUnion₂.1 hx'
    exact mem_iUnion₂.2 ⟨y, hy, hxV, hne⟩
  have hUo : IsOpen U := isOpen_iff_mem_nhds.2 fun y hy =>
    Filter.mem_of_superset ((hVo ⟨y, hy⟩).mem_nhds (hyV ⟨y, hy⟩)) (hVU ⟨y, hy⟩)
  rw [EventuallyEq, ae_restrict_iff' hUo.measurableSet, ae_iff]
  have hsetU : {x : PlaneCoord | ¬(x ∈ U → f x = g x)} = {x ∈ U | f x ≠ g x} := by
    ext x; simp
  rw [hsetU]
  refine measure_mono_null hsub ((measure_biUnion_null_iff ht).2 fun y _ => ?_)
  have h := hae y
  rw [EventuallyEq, ae_restrict_iff' (hVo y).measurableSet, ae_iff] at h
  have hsetV : {x : PlaneCoord | ¬(x ∈ V y → f x = g x)} = {x ∈ V y | f x ≠ g x} := by
    ext x; simp
  rwa [hsetV] at h

/-- Continuous pointwise representatives of a Sobolev section from `SectionValueLaws`. -/
theorem exists_continuous_section_rep {Surf A ι : Type} [Fintype ι] [DecidableEq ι]
    {S : ChartSystem Surf A} {T : BundleCocycle S ι} {k : ℕ}
    (hlaws : SectionValueLaws S T k 2) {s : SectionFamily A ι}
    (hs : s ∈ sobolevSections S T k 2) :
    ∃ val : A → Surf → ι → ℝ,
      (∀ a z, z ∈ (S.chart a).source → IsPointValue S s a z (val a z)) ∧
      (∀ a b z, z ∈ (S.chart a).source → z ∈ (S.chart b).source →
        val b z = (T.trans a b z).mulVec (val a z)) ∧
      (∀ a, ContinuousOn (fun y => val a ((S.chart a).symm y)) (S.chart a).target) ∧
      (∀ a, (fun y => val a ((S.chart a).symm y)) =ᵐ[volume.restrict (S.core a)] s a) := by
  classical
  let val : A → Surf → ι → ℝ := fun a z =>
    if hz : z ∈ (S.chart a).source then Classical.choose (hlaws.1 s hs a z hz).exists else 0
  have hval : ∀ a z, z ∈ (S.chart a).source → IsPointValue S s a z (val a z) := by
    intro a z hz
    simp only [val, dif_pos hz]
    exact Classical.choose_spec (hlaws.1 s hs a z hz).exists
  have hcompat : ∀ a b z, z ∈ (S.chart a).source → z ∈ (S.chart b).source →
      val b z = (T.trans a b z).mulVec (val a z) := by
    intro a b z ha hb
    exact pointValue_unique (hval b z hb) (hlaws.2.2 s hs a b z (val a z) (hval a z ha) hb)
  have hloc : ∀ a, ∀ y ∈ (S.chart a).target,
      ∃ U : Set PlaneCoord, IsOpen U ∧ y ∈ U ∧ U ⊆ (S.chart a).target ∧
        ContinuousOn (fun x => val a ((S.chart a).symm x)) U ∧
        (fun x => val a ((S.chart a).symm x)) =ᵐ[volume.restrict U] s a := by
    intro a y hy
    have hz : (S.chart a).symm y ∈ (S.chart a).source := (S.chart a).map_target hy
    obtain ⟨_, F, U, hUo, hyU, hUt, hFc, hsF, _⟩ := hval a ((S.chart a).symm y) hz
    rw [(S.chart a).right_inv hy] at hyU
    have heq : ∀ x ∈ U, val a ((S.chart a).symm x) = F x := by
      intro x hx
      have hzx : (S.chart a).symm x ∈ (S.chart a).source := (S.chart a).map_target (hUt hx)
      have hFpt : IsPointValue S s a ((S.chart a).symm x) (F x) := by
        refine ⟨hzx, F, U, hUo, ?_, hUt, hFc, hsF, ?_⟩
        · rwa [(S.chart a).right_inv (hUt hx)]
        · rw [(S.chart a).right_inv (hUt hx)]
      exact pointValue_unique (hval a ((S.chart a).symm x) hzx) hFpt
    refine ⟨U, hUo, hyU, hUt, hFc.congr heq, ?_⟩
    exact Filter.EventuallyEq.trans (ae_restrict_of_forall_mem hUo.measurableSet heq) hsF.symm
  refine ⟨val, hval, hcompat, fun a y hy => ?_, fun a => ?_⟩
  · obtain ⟨U, hUo, hyU, hUt, hUc, _⟩ := hloc a y hy
    exact (hUc.continuousAt (hUo.mem_nhds hyU)).continuousWithinAt
  · refine ae_eq_of_local_ae_eq fun y hy => ?_
    have hyt : y ∈ (S.chart a).target := (S.relCompact_core a).2 (subset_closure hy)
    obtain ⟨U, hUo, hyU, _, _, hae⟩ := hloc a y hyt
    refine ⟨U ∩ S.core a, hUo.inter (S.isOpen_core a), ⟨hyU, hy⟩, inter_subset_right, ?_⟩
    exact hae.filter_mono (ae_mono (Measure.restrict_mono_set volume inter_subset_left))

end PointValueHelpers

section RealizeSource

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X]
  {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

theorem ν_bijective_of_nodes_empty (h : a.domain.curve.nodes = ∅) :
    Function.Bijective a.domain.curve.ν := by
  refine ⟨fun x y hxy => ?_, a.domain.curve.ν_surjective⟩
  by_contra hne
  have hm : a.domain.curve.ν x ∈ a.domain.curve.nodes := ⟨x, y, hne, rfl, hxy.symm⟩
  rw [h] at hm
  exact hm

/-- Local section family on `B.S` induced by `ξ : M.U`. -/
def sourceSec {k : ℕ} (M : Model a k 2) {A : Type} [Fintype A]
    (B : CompactNormalizedBundle a.domain.curve.N A (Fin (Module.finrank ℝ V)))
    (e : ∀ (_ : A) (z : a.domain.curve.N),
      (Fin (Module.finrank ℝ V) → ℝ) ≃L[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z))) :
    M.U →ₗ[ℝ] SectionFamily A (Fin (Module.finrank ℝ V)) where
  toFun ξ b y := (e b ((B.S.chart b).symm y)).symm (M.ξ ξ (a.domain.curve.ν ((B.S.chart b).symm y)))
  map_add' ξ₁ ξ₂ := by ext b y i; simp
  map_smul' r ξ := by ext b y i; simp

theorem sourceSec_compatible {k : ℕ} (M : Model a k 2) {A : Type} [Fintype A]
    (B : CompactNormalizedBundle a.domain.curve.N A (Fin (Module.finrank ℝ V)))
    (e : ∀ (_ : A) (z : a.domain.curve.N),
      (Fin (Module.finrank ℝ V) → ℝ) ≃L[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)))
    (htrans : ∀ b₁ b₂ z, z ∈ (B.S.chart b₁).source → z ∈ (B.S.chart b₂).source →
      ∀ v, e b₂ z (Matrix.mulVec (B.T.trans b₁ b₂ z) v) = e b₁ z v)
    (ξ : M.U) :
    IsCompatibleFamily B.S B.T (sourceSec M B e ξ) := by
  intro b₁ b₂
  filter_upwards [ae_restrict_mem (B.hasOpenOverlaps b₁ b₂).measurableSet] with y hy
  have hz₁ : (B.S.chart b₁).symm y ∈ (B.S.chart b₁).source := (B.S.chart b₁).map_target hy.1
  have hz₂ : (B.S.chart b₁).symm y ∈ (B.S.chart b₂).source := hy.2
  set z := (B.S.chart b₁).symm y
  have hinv : (B.S.chart b₂).symm (B.S.chart b₂ z) = z := (B.S.chart b₂).left_inv hz₂
  show (e b₂ ((B.S.chart b₂).symm (B.S.chart b₂ z))).symm _ = _
  rw [hinv]
  apply (e b₂ z).injective
  rw [(e b₂ z).apply_symm_apply, htrans b₁ b₂ z hz₁ hz₂]
  exact ((e b₁ z).apply_symm_apply _).symm

/-- Bound `sobolevNorm B.S k 2 (sourceSec M B e ξ) ≤ C * ‖ξ‖` and membership in `W^{k,2}`. -/
theorem source_to_bundle_bound {k : ℕ} (M : Model a k 2) {A : Type} [Fintype A]
    (B : CompactNormalizedBundle a.domain.curve.N A (Fin (Module.finrank ℝ V)))
    (e : ∀ (_ : A) (z : a.domain.curve.N),
      (Fin (Module.finrank ℝ V) → ℝ) ≃L[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)))
    (center : A → X)
    (hchart : ∀ b : A, IsOpen (B.S.chart b).source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (B.S.chart b) (B.S.chart b).source ∧
      ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (B.S.chart b).symm (B.S.chart b).target)
    (hframe : ∀ b z, z ∈ (B.S.chart b).source →
      a.u (a.domain.curve.ν z) ∈ (chartAt V (center b)).source ∧
      ∀ v, e b z v = cc (V := V) (center b) (a.u (a.domain.curve.ν z))
        (a.u (a.domain.curve.ν z)) ((fr V).symm v)) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : M.U,
      (∀ b, IsChartSobolevVec (B.S.core b) k 2 (sourceSec M B e ξ b)) ∧
      sobolevNorm B.S k 2 (sourceSec M B e ξ) ≤ C * ‖ξ‖ := by
  classical
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  let H := M.H
  have hdim : H.dim = Module.finrank ℝ V := by
    have h1 : Module.finrank ℝ V = Module.finrank ℝ (Fin H.dim → ℝ) :=
      H.frame.toLinearEquiv.finrank_eq
    simpa [Module.finrank_pi] using h1.symm
  let F_H : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
    H.frame.trans (LinearEquiv.piCongrLeft' ℝ (fun _ => ℝ) (finCongr hdim)).toContinuousLinearEquiv
  let uν : a.domain.curve.N → X := a.u ∘ a.domain.curve.ν
  have huν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ uν := a.smooth
  have hchart_b : ∀ b : A, ∃ C_b : ℝ, 0 < C_b ∧ ∀ ξ : M.U,
      IsChartSobolevVec (B.S.core b) k 2 (sourceSec M B e ξ b) ∧
      chartSobolevNormVec (B.S.core b) k 2 (sourceSec M B e ξ b) ≤ C_b * ‖ξ‖ := by
    intro b
    let ph := chartToPartialHomeomorph (B.S.chart b) (hchart b).1 (B.S.isOpen_target b)
      (hchart b).2.1.continuousOn (hchart b).2.2.continuousOn
    have hpt : ∀ x ∈ closure (B.S.core b),
        ∃ (ic : Fin H.count) (Ω Bv V' : Set PlaneCoord) (Φ : PlaneCoord → PlaneCoord)
          (Mat : PlaneCoord → Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ),
          IsOpen Ω ∧ IsOpen Bv ∧ x ∈ Bv ∧ IsChartRelCompact Bv Ω ∧
          IsOpen V' ∧ IsChartRelCompact V' (H.core ic) ∧
          (∀ r : ℕ, ContDiffOn ℝ r Φ Ω) ∧ HasSmoothChartInverse Ω Φ ∧
          MapsTo Φ Ω V' ∧
          (∀ r : ℕ, ContDiffOn ℝ r (fun y i j => Mat y i j) Ω) ∧
          ∀ (ξ : M.U) (j : Fin (Module.finrank ℝ V)),
            (fun y => sourceSec M B e ξ b y j) =ᵐ[volume.restrict Bv]
              (fun y => (Mat y).mulVec
                (fun j' => H.source (M.ξ ξ) ic ((finCongr hdim).symm j') (Φ y)) j) := by
      intro x hx
      have hxt : x ∈ ph.target := (B.S.relCompact_core b).2 hx
      set z := ph.symm x
      obtain ⟨ic, hzs, hzc⟩ := H.covers z
      let tr := ph.symm.trans (H.coord ic)
      have hxtr : x ∈ tr.source := ⟨hxt, hzs⟩
      obtain ⟨V', hV'o, hV'mem, hV'sub, hV'c⟩ :=
        exists_open_between_and_isCompact_closure isCompact_singleton (H.isOpen ic)
          (singleton_subset_iff.2 hzc)
      let S_u : Set a.domain.curve.N := uν ⁻¹' (chartAt V (H.center ic)).source
      have hSu_o : IsOpen S_u := (chartAt V (H.center ic)).open_source.preimage huν.continuous
      have hz_Su : z ∈ S_u := by
        have h1 := H.fits ic (H.coord ic z) (subset_closure hzc)
        rwa [(H.coord ic).left_inv hzs] at h1
      let Ω : Set PlaneCoord := (tr.source ∩ tr ⁻¹' V') ∩ (ph.target ∩ ph.symm ⁻¹' S_u)
      have hΩo : IsOpen Ω :=
        (tr.continuousOn.isOpen_inter_preimage tr.open_source hV'o).inter
          (ph.symm.continuousOn.isOpen_inter_preimage ph.open_target hSu_o)
      have hxΩ : x ∈ Ω := ⟨⟨hxtr, hV'mem rfl⟩, ⟨hxt, hz_Su⟩⟩
      obtain ⟨Bv, hBvo, hBvx, hBvΩ, hBvc⟩ :=
        exists_open_between_and_isCompact_closure isCompact_singleton hΩo
          (singleton_subset_iff.2 hxΩ)
      obtain ⟨hΦsm, hΦinv⟩ := coord_change_smooth ph (H.coord ic) (hchart b).2.2 (H.smooth ic)
        (H.inv ic) (hchart b).2.1 hΩo (fun y hy => hy.1.1)
      obtain ⟨Mat, hMat_sm, hMat_eq⟩ := exists_frame_transition_matrix (Ω := Ω) uν huν
        (center b) (H.center ic) (fr V) F_H ph (hchart b).2.2 (fun y hy => hy.2.1)
        (fun y hy => (hframe b (ph.symm y) (ph.map_target hy.2.1)).1) (fun y hy => hy.2.2)
      refine ⟨ic, Ω, Bv, V', tr, Mat, hΩo, hBvo, hBvx rfl, ⟨hBvc, hBvΩ⟩, hV'o, ⟨hV'c, hV'sub⟩,
        hΦsm, hΦinv, fun y hy => hy.1.2, hMat_sm, fun ξ j => ?_⟩
      filter_upwards [ae_restrict_mem hBvo.measurableSet] with y hyB
      have hyΩ : y ∈ Ω := hBvΩ (subset_closure hyB)
      have hz_b : (B.S.chart b).symm y ∈ (B.S.chart b).source := (B.S.chart b).map_target hyΩ.2.1
      have htr_inv : (H.coord ic).symm (tr y) = (B.S.chart b).symm y :=
        (H.coord ic).left_inv hyΩ.1.1.2
      have hLHS : sourceSec M B e ξ b y =
          fr V (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (center b)) (uν (ph.symm y))
            (M.ξ ξ (a.domain.curve.ν (ph.symm y)))) :=
        frame_symm_eq_fr_mfderiv (hframe b _ hz_b).1 (e b _) (hframe b _ hz_b).2 _
      have hRHS : F_H (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center ic)) (uν (ph.symm y))
            (M.ξ ξ (a.domain.curve.ν (ph.symm y)))) =
          fun j' => H.source (M.ξ ξ) ic ((finCongr hdim).symm j') (tr y) := by
        ext j'
        have htr_inv' : (M.H.coord ic).symm (tr y) = ph.symm y := htr_inv
        have hgen : ∀ z' : a.domain.curve.N, z' = ph.symm y →
            F_H (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center ic)) (uν (ph.symm y))
              (M.ξ ξ (a.domain.curve.ν (ph.symm y)))) j' =
            M.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center ic)) (a.u (a.domain.curve.ν z'))
              (M.ξ ξ (a.domain.curve.ν z'))) ((finCongr hdim).symm j') := by
          intro z' hz'; subst hz'; rfl
        exact hgen _ htr_inv'
      have hEq := hMat_eq y hyΩ (M.ξ ξ (a.domain.curve.ν (ph.symm y)))
      rw [← hLHS, hRHS] at hEq
      exact congrFun hEq j
    choose ic Ω Bv V' Φ Mat hΩo hBvo hBvx hBvΩ hV'o hV'c hΦsm hΦinv hmaps hMat hag using
      fun x : closure (B.S.core b) => hpt x.1 x.2
    obtain ⟨t, ht⟩ := (B.S.relCompact_core b).1.elim_finite_subcover
      (fun x : closure (B.S.core b) => Bv x) hBvo
      (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hBvx ⟨y, hy⟩⟩)
    have hcov : B.S.core b ⊆ ⋃ l : t, Bv l.1 := fun y hy => by
      obtain ⟨x, hx, hyB⟩ := mem_iUnion₂.1 (ht (subset_closure hy))
      exact mem_iUnion.2 ⟨⟨x, hx⟩, hyB⟩
    obtain ⟨C_g, hCg, hglue⟩ := localPieces_sobolev (κ := t) (ι := Fin (Module.finrank ℝ V)) k
      (B.S.core b) (B.S.isOpen_core b) (fun l => Ω l.1) (fun l => hΩo l.1)
      (fun l => Φ l.1) (fun l => hΦsm l.1) (fun l => hΦinv l.1)
      (fun l => V' l.1) (fun l => hV'o l.1) (fun l => hmaps l.1)
      (fun l => Bv l.1) (fun l => ⟨hBvo l.1, hBvΩ l.1⟩)
      (fun l => Mat l.1) (fun l => hMat l.1) hcov
    refine ⟨C_g * (Fintype.card t + 1), by positivity, fun ξ => ?_⟩
    have hfV : ∀ l : t, IsChartSobolevVec (V' l.1) k 2
        (fun y j' => H.source (M.ξ ξ) (ic l.1) ((finCongr hdim).symm j') y) := by
      intro l j'
      have h1 := ((M.source (M.ξ ξ)).mp ⟨ξ, rfl⟩ (ic l.1) ((finCongr hdim).symm j')).1
      rw [ofReal_two] at h1
      exact isChartSobolevVec_restrict (H.core (ic l.1)) (V' l.1) (hV'o l.1)
        (subset_closure.trans (hV'c l.1).2) k 2 (fun _ => h1) j'
    obtain ⟨hsob, hbd⟩ := hglue (fun l y j' => H.source (M.ξ ξ) (ic l.1) ((finCongr hdim).symm j') y)
      hfV (sourceSec M B e ξ b) (fun l j => hag l.1 ξ j)
    refine ⟨hsob, hbd.trans ?_⟩
    have hsum : ∑ l : t, chartSobolevNormVec (V' l.1) k 2
          (fun y j' => H.source (M.ξ ξ) (ic l.1) ((finCongr hdim).symm j') y) ≤
        (Fintype.card t : ℝ) * ‖ξ‖ := by
      calc _ ≤ ∑ _l : t, ‖ξ‖ := Finset.sum_le_sum fun l _ => ?_
        _ = (Fintype.card t : ℝ) * ‖ξ‖ := by simp
      have hsub : V' l.1 ⊆ H.core (ic l.1) := subset_closure.trans (hV'c l.1).2
      have h1 : chartSobolevNormVec (V' l.1) k 2
            (fun y j' => H.source (M.ξ ξ) (ic l.1) ((finCongr hdim).symm j') y) ≤
          chartSobolevNormVec (H.core (ic l.1)) k 2
            (fun y j' => H.source (M.ξ ξ) (ic l.1) ((finCongr hdim).symm j') y) :=
        chartSobolevNormVec_restrict (H.core (ic l.1)) (V' l.1) (hV'o l.1) hsub k 2 fun j' => by
          have := ((M.source (M.ξ ξ)).mp ⟨ξ, rfl⟩ (ic l.1) ((finCongr hdim).symm j')).1
          rwa [ofReal_two] at this
      have h2 : chartSobolevNormVec (H.core (ic l.1)) k 2
            (fun y j' => H.source (M.ξ ξ) (ic l.1) ((finCongr hdim).symm j') y) =
          ∑ j : Fin H.dim, chartSobolevNorm (H.core (ic l.1)) k (ENNReal.ofReal 2)
            (H.source (M.ξ ξ) (ic l.1) j) := by
        rw [ofReal_two]
        exact Equiv.sum_comp (finCongr hdim).symm
          (fun j => chartSobolevNorm (H.core (ic l.1)) k 2 (H.source (M.ξ ξ) (ic l.1) j))
      have h3 : ∑ j : Fin H.dim, chartSobolevNorm (H.core (ic l.1)) k (ENNReal.ofReal 2)
            (H.source (M.ξ ξ) (ic l.1) j) ≤ M.H.norm k 2 (M.H.source (M.ξ ξ)) :=
        Finset.single_le_sum
          (f := fun i => ∑ j : Fin M.H.dim,
            chartSobolevNorm (M.H.core i) k (ENNReal.ofReal 2) (M.H.source (M.ξ ξ) i j))
          (fun i _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ (ic l.1))
      rw [M.snorm]
      exact h1.trans (h2.le.trans h3)
    have hnn : 0 ≤ ‖ξ‖ := norm_nonneg ξ
    have hle : (Fintype.card t : ℝ) * ‖ξ‖ ≤ ((Fintype.card t : ℝ) + 1) * ‖ξ‖ := by nlinarith
    calc C_g * _ ≤ C_g * ((Fintype.card t : ℝ) * ‖ξ‖) := mul_le_mul_of_nonneg_left hsum hCg.le
      _ ≤ C_g * (((Fintype.card t : ℝ) + 1) * ‖ξ‖) := mul_le_mul_of_nonneg_left hle hCg.le
      _ = C_g * (Fintype.card t + 1) * ‖ξ‖ := by ring
  choose C_b hCb hbd_b using hchart_b
  refine ⟨(∑ b : A, C_b b) + 1, by
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun b _ => (hCb b).le) zero_lt_one,
    fun ξ => ⟨fun b => (hbd_b b ξ).1, ?_⟩⟩
  calc sobolevNorm B.S k 2 (sourceSec M B e ξ)
      ≤ ∑ b : A, C_b b * ‖ξ‖ := Finset.sum_le_sum fun b _ => (hbd_b b ξ).2
    _ = (∑ b : A, C_b b) * ‖ξ‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ ((∑ b : A, C_b b) + 1) * ‖ξ‖ := by nlinarith [norm_nonneg ξ]

/-- Converse Sobolev and continuity transfer from `B.S` frames to `M.H` charts. -/
theorem bundle_to_source_bound {k : ℕ} (M : Model a k 2) {A : Type} [Fintype A]
    (B : CompactNormalizedBundle a.domain.curve.N A (Fin (Module.finrank ℝ V)))
    (e : ∀ (_ : A) (z : a.domain.curve.N),
      (Fin (Module.finrank ℝ V) → ℝ) ≃L[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)))
    (center : A → X)
    (hchart : ∀ b : A, IsOpen (B.S.chart b).source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (B.S.chart b) (B.S.chart b).source ∧
      ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (B.S.chart b).symm (B.S.chart b).target)
    (hframe : ∀ b z, z ∈ (B.S.chart b).source →
      a.u (a.domain.curve.ν z) ∈ (chartAt V (center b)).source ∧
      ∀ v, e b z v = cc (V := V) (center b) (a.u (a.domain.curve.ν z))
        (a.u (a.domain.curve.ν z)) ((fr V).symm v)) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Directions a,
      let vf : SectionFamily A (Fin (Module.finrank ℝ V)) :=
        fun b y => (e b ((B.S.chart b).symm y)).symm (v (a.domain.curve.ν ((B.S.chart b).symm y)))
      (∀ b, IsChartSobolevVec (B.S.core b) k 2 (vf b)) →
      (∀ ic j, IsChartSobolev (M.H.core ic) k 2 (M.H.source v ic j)) ∧
      M.H.norm k 2 (M.H.source v) ≤ C * sobolevNorm B.S k 2 vf ∧
      ((∀ b, ContinuousOn (vf b) (B.S.chart b).target) →
        ∀ ic j, ContinuousOn (M.H.source v ic j) (M.H.core ic)) := by
  classical
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  let H := M.H
  have hdim : H.dim = Module.finrank ℝ V := by
    have h1 : Module.finrank ℝ V = Module.finrank ℝ (Fin H.dim → ℝ) :=
      H.frame.toLinearEquiv.finrank_eq
    simpa [Module.finrank_pi] using h1.symm
  let F_H : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
    H.frame.trans (LinearEquiv.piCongrLeft' ℝ (fun _ => ℝ) (finCongr hdim)).toContinuousLinearEquiv
  let uν : a.domain.curve.N → X := a.u ∘ a.domain.curve.ν
  have huν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ uν := a.smooth
  have hchart_ic : ∀ ic : Fin H.count, ∃ C_ic : ℝ, 0 < C_ic ∧ ∀ v : Directions a,
      let vf : SectionFamily A (Fin (Module.finrank ℝ V)) :=
        fun b y => (e b ((B.S.chart b).symm y)).symm (v (a.domain.curve.ν ((B.S.chart b).symm y)))
      (∀ b, IsChartSobolevVec (B.S.core b) k 2 (vf b)) →
      (∀ j, IsChartSobolev (H.core ic) k 2 (H.source v ic j)) ∧
      (∑ j : Fin H.dim, chartSobolevNorm (H.core ic) k 2 (H.source v ic j)) ≤
        C_ic * sobolevNorm B.S k 2 vf ∧
      ((∀ b, ContinuousOn (vf b) (B.S.chart b).target) →
        ∀ j, ContinuousOn (H.source v ic j) (H.core ic)) := by
    intro ic
    have hpt : ∀ x ∈ closure (H.core ic),
        ∃ (b : A) (Ω Bv V' : Set PlaneCoord) (Φ : PlaneCoord → PlaneCoord)
          (Mat : PlaneCoord → Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ),
          IsOpen Ω ∧ IsOpen Bv ∧ x ∈ Bv ∧ IsChartRelCompact Bv Ω ∧
          IsOpen V' ∧ IsChartRelCompact V' (B.S.core b) ∧
          (∀ r : ℕ, ContDiffOn ℝ r Φ Ω) ∧ HasSmoothChartInverse Ω Φ ∧
          MapsTo Φ Ω V' ∧
          (∀ r : ℕ, ContDiffOn ℝ r (fun y i j => Mat y i j) Ω) ∧
          ∀ (v : Directions a) (y : PlaneCoord), y ∈ Bv →
            (fun j' => H.source v ic ((finCongr hdim).symm j') y) =
              (Mat y).mulVec
                ((e b ((B.S.chart b).symm (Φ y))).symm
                  (v (a.domain.curve.ν ((B.S.chart b).symm (Φ y))))) := by
      intro x hx
      have hxt : x ∈ (H.coord ic).target := (H.compact ic).2 hx
      set z := (H.coord ic).symm x
      obtain ⟨b, hzs, hzc⟩ := B.S.core_cover z
      let ph := chartToPartialHomeomorph (B.S.chart b) (hchart b).1 (B.S.isOpen_target b)
        (hchart b).2.1.continuousOn (hchart b).2.2.continuousOn
      let tr := (H.coord ic).symm.trans ph
      have hxtr : x ∈ tr.source := ⟨hxt, hzs⟩
      obtain ⟨V', hV'o, hV'mem, hV'sub, hV'c⟩ :=
        exists_open_between_and_isCompact_closure isCompact_singleton (B.S.isOpen_core b)
          (singleton_subset_iff.2 hzc)
      let S_u : Set a.domain.curve.N := uν ⁻¹' (chartAt V (H.center ic)).source
      have hSu_o : IsOpen S_u := (chartAt V (H.center ic)).open_source.preimage huν.continuous
      have hz_Su : z ∈ S_u := H.fits ic x hx
      let Ω : Set PlaneCoord := (tr.source ∩ tr ⁻¹' V') ∩ ((H.coord ic).target ∩ (H.coord ic).symm ⁻¹' S_u)
      have hΩo : IsOpen Ω :=
        (tr.continuousOn.isOpen_inter_preimage tr.open_source hV'o).inter
          ((H.coord ic).symm.continuousOn.isOpen_inter_preimage (H.coord ic).open_target hSu_o)
      have hxΩ : x ∈ Ω := ⟨⟨hxtr, hV'mem rfl⟩, ⟨hxt, hz_Su⟩⟩
      obtain ⟨Bv, hBvo, hBvx, hBvΩ, hBvc⟩ :=
        exists_open_between_and_isCompact_closure isCompact_singleton hΩo
          (singleton_subset_iff.2 hxΩ)
      obtain ⟨hΦsm, hΦinv⟩ := coord_change_smooth (H.coord ic) ph (H.inv ic) (hchart b).2.1
        (hchart b).2.2 (H.smooth ic) hΩo (fun y hy => hy.1.1)
      obtain ⟨Mat, hMat_sm, hMat_eq⟩ := exists_frame_transition_matrix (Ω := Ω) uν huν
        (H.center ic) (center b) F_H (fr V) (H.coord ic) (H.inv ic) (fun y hy => hy.2.1)
        (fun y hy => hy.2.2) (fun y hy => (hframe b _ hy.1.1.2).1)
      refine ⟨b, Ω, Bv, V', tr, Mat, hΩo, hBvo, hBvx rfl, ⟨hBvc, hBvΩ⟩, hV'o, ⟨hV'c, hV'sub⟩,
        hΦsm, hΦinv, fun y hy => hy.1.2, hMat_sm, fun v y hyB => ?_⟩
      have hyΩ : y ∈ Ω := hBvΩ (subset_closure hyB)
      have htr_inv : (B.S.chart b).symm (tr y) = (H.coord ic).symm y :=
        (B.S.chart b).left_inv hyΩ.1.1.2
      rw [htr_inv]
      have hRHS : (e b ((H.coord ic).symm y)).symm (v (a.domain.curve.ν ((H.coord ic).symm y))) =
          fr V (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (center b)) (uν ((H.coord ic).symm y))
            (v (a.domain.curve.ν ((H.coord ic).symm y)))) :=
        frame_symm_eq_fr_mfderiv (hframe b _ hyΩ.1.1.2).1 (e b _) (hframe b _ hyΩ.1.1.2).2 _
      rw [hRHS, ← hMat_eq y hyΩ (v (a.domain.curve.ν ((H.coord ic).symm y)))]
      ext j'
      simp only [F_H, H, Cover.source, Cover.components, ContinuousLinearEquiv.trans_apply,
        LinearEquiv.coe_toContinuousLinearEquiv, LinearEquiv.piCongrLeft'_apply]
      rfl
    choose b Ω Bv V' Φ Mat hΩo hBvo hBvx hBvΩ hV'o hV'c hΦsm hΦinv hmaps hMat hpw using
      fun x : closure (H.core ic) => hpt x.1 x.2
    obtain ⟨t, ht⟩ := (H.compact ic).1.elim_finite_subcover
      (fun x : closure (H.core ic) => Bv x) hBvo
      (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hBvx ⟨y, hy⟩⟩)
    have hcov : H.core ic ⊆ ⋃ l : t, Bv l.1 := fun y hy => by
      obtain ⟨x, hx, hyB⟩ := mem_iUnion₂.1 (ht (subset_closure hy))
      exact mem_iUnion.2 ⟨⟨x, hx⟩, hyB⟩
    obtain ⟨C_g, hCg, hglue⟩ := localPieces_sobolev (κ := t) (ι := Fin (Module.finrank ℝ V)) k
      (H.core ic) (H.isOpen ic) (fun l => Ω l.1) (fun l => hΩo l.1)
      (fun l => Φ l.1) (fun l => hΦsm l.1) (fun l => hΦinv l.1)
      (fun l => V' l.1) (fun l => hV'o l.1) (fun l => hmaps l.1)
      (fun l => Bv l.1) (fun l => ⟨hBvo l.1, hBvΩ l.1⟩)
      (fun l => Mat l.1) (fun l => hMat l.1) hcov
    refine ⟨C_g * (Fintype.card t + 1), by positivity, fun v hvf => ?_⟩
    set vf : SectionFamily A (Fin (Module.finrank ℝ V)) :=
      fun b y => (e b ((B.S.chart b).symm y)).symm (v (a.domain.curve.ν ((B.S.chart b).symm y)))
    have hfV : ∀ l : t, IsChartSobolevVec (V' l.1) k 2 (vf (b l.1)) := fun l =>
      isChartSobolevVec_restrict (B.S.core (b l.1)) (V' l.1) (hV'o l.1)
        (subset_closure.trans (hV'c l.1).2) k 2 (hvf (b l.1))
    obtain ⟨hsob, hbd⟩ := hglue (fun l => vf (b l.1)) hfV
      (fun y j' => H.source v ic ((finCongr hdim).symm j') y)
      (fun l j' => ae_restrict_of_forall_mem (hBvo l.1).measurableSet fun y hy =>
        congrFun (hpw l.1 v y hy) j')
    refine ⟨fun j => ?_, ?_, fun hcont j y hy => ?_⟩
    · simpa using hsob (finCongr hdim j)
    · have hEqSum : ∑ j : Fin H.dim, chartSobolevNorm (H.core ic) k 2 (H.source v ic j) =
          chartSobolevNormVec (H.core ic) k 2
            (fun y j' => H.source v ic ((finCongr hdim).symm j') y) :=
        (Equiv.sum_comp (finCongr hdim).symm
          (fun j => chartSobolevNorm (H.core ic) k 2 (H.source v ic j))).symm
      rw [hEqSum]
      have hsum : ∑ l : t, chartSobolevNormVec (V' l.1) k 2 (vf (b l.1)) ≤
          (Fintype.card t : ℝ) * sobolevNorm B.S k 2 vf := by
        calc _ ≤ ∑ _l : t, sobolevNorm B.S k 2 vf := Finset.sum_le_sum fun l _ => ?_
          _ = (Fintype.card t : ℝ) * sobolevNorm B.S k 2 vf := by simp
        have h1 := chartSobolevNormVec_restrict (B.S.core (b l.1)) (V' l.1) (hV'o l.1)
          (subset_closure.trans (hV'c l.1).2) k 2 (hvf (b l.1))
        exact h1.trans (Finset.single_le_sum
          (f := fun a => chartSobolevNormVec (B.S.core a) k 2 (vf a))
          (fun a _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ (b l.1)))
      have hnn : 0 ≤ sobolevNorm B.S k 2 vf :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
      have hle : (Fintype.card t : ℝ) * sobolevNorm B.S k 2 vf ≤
          ((Fintype.card t : ℝ) + 1) * sobolevNorm B.S k 2 vf := by nlinarith
      exact hbd.trans ((mul_le_mul_of_nonneg_left hsum hCg.le).trans
        ((mul_le_mul_of_nonneg_left hle hCg.le).trans (by ring_nf; rfl)))
    · obtain ⟨l, hyB⟩ := mem_iUnion.1 (hcov hy)
      have hMat_c : ContinuousOn (fun x => (Mat l.1 x) (finCongr hdim j)) (Bv l.1) := by
        have h1 := (hMat l.1 0).continuousOn.mono (subset_closure.trans (hBvΩ l.1).2)
        exact (continuous_apply (finCongr hdim j)).comp_continuousOn h1
      have hΦ_c : ContinuousOn (Φ l.1) (Bv l.1) :=
        (hΦsm l.1 0).continuousOn.mono (subset_closure.trans (hBvΩ l.1).2)
      have hΦ_maps : MapsTo (Φ l.1) (Bv l.1) (B.S.chart (b l.1)).target := fun x hx =>
        (B.S.relCompact_core (b l.1)).2 (subset_closure ((hV'c l.1).2
          (subset_closure (hmaps l.1 ((hBvΩ l.1).2 (subset_closure hx))))))
      have hvf_c : ContinuousOn (fun x => vf (b l.1) (Φ l.1 x)) (Bv l.1) :=
        (hcont (b l.1)).comp hΦ_c hΦ_maps
      have hprod_c : ContinuousOn
          (fun x => ∑ k' : Fin (Module.finrank ℝ V),
            Mat l.1 x (finCongr hdim j) k' * vf (b l.1) (Φ l.1 x) k') (Bv l.1) :=
        continuousOn_finset_sum _ fun k' _ =>
          ((continuous_apply k').comp_continuousOn hMat_c).mul
            ((continuous_apply k').comp_continuousOn hvf_c)
      have hcongr : ContinuousOn (H.source v ic j) (Bv l.1) := hprod_c.congr fun x hx => by
        have h1 := congrFun (hpw l.1 v x hx) (finCongr hdim j)
        simpa [Matrix.mulVec, dotProduct] using h1
      exact (hcongr.continuousAt ((hBvo l.1).mem_nhds hyB)).continuousWithinAt
  choose C_ic hCic hbd_ic using hchart_ic
  refine ⟨(∑ ic : Fin H.count, C_ic ic) + 1,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun ic _ => (hCic ic).le) zero_lt_one,
    fun v hvf => ⟨fun ic j => (hbd_ic ic v hvf).1 j, ?_,
      fun hcont ic j => (hbd_ic ic v hvf).2.2 hcont j⟩⟩
  set vf : SectionFamily A (Fin (Module.finrank ℝ V)) :=
    fun b y => (e b ((B.S.chart b).symm y)).symm (v (a.domain.curve.ν ((B.S.chart b).symm y)))
  have hnn : 0 ≤ sobolevNorm B.S k 2 vf :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  calc M.H.norm k 2 (M.H.source v)
      = ∑ ic : Fin H.count, ∑ j : Fin H.dim,
          chartSobolevNorm (H.core ic) k 2 (H.source v ic j) := by
        simp only [Cover.norm, ofReal_two, H]
    _ ≤ ∑ ic : Fin H.count, C_ic ic * sobolevNorm B.S k 2 vf :=
        Finset.sum_le_sum fun ic _ => (hbd_ic ic v hvf).2.1
    _ = (∑ ic : Fin H.count, C_ic ic) * sobolevNorm B.S k 2 vf := (Finset.sum_mul _ _ _).symm
    _ ≤ ((∑ ic : Fin H.count, C_ic ic) + 1) * sobolevNorm B.S k 2 vf := by nlinarith

/-- Direct `SobolevRealization` of `M.U` on the pullback bundle `B` when `nodes = ∅`. -/
def realizeSource {k : ℕ} (hk : IsStandingOrder k) (hnodes : a.domain.curve.nodes = ∅)
    (M : Model a k 2) {A : Type} [Fintype A]
    (B : CompactNormalizedBundle a.domain.curve.N A (Fin (Module.finrank ℝ V)))
    (e : ∀ (_ : A) (z : a.domain.curve.N),
      (Fin (Module.finrank ℝ V) → ℝ) ≃L[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)))
    (center : A → X) (hFsm : B.F.IsSmooth)
    (hchart : ∀ b : A, IsOpen (B.S.chart b).source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (B.S.chart b) (B.S.chart b).source ∧
      ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (B.S.chart b).symm (B.S.chart b).target)
    (hframe : ∀ b z, z ∈ (B.S.chart b).source →
      a.u (a.domain.curve.ν z) ∈ (chartAt V (center b)).source ∧
      ∀ v, e b z v = cc (V := V) (center b) (a.u (a.domain.curve.ν z))
        (a.u (a.domain.curve.ν z)) ((fr V).symm v))
    (htrans : ∀ b₁ b₂ z, z ∈ (B.S.chart b₁).source → z ∈ (B.S.chart b₂).source →
      ∀ v, e b₂ z (Matrix.mulVec (B.T.trans b₁ b₂ z) v) = e b₁ z v) :
    SobolevRealization B.S B.T k 2 M.U := by
  classical
  have hup := source_to_bundle_bound M B e center hchart hframe
  have hdn := bundle_to_source_bound M B e center hchart hframe
  have hsn : SmoothNormalizedAtlas B.S B.T :=
    (smoothNormalizedAtlas_of_bundle B hFsm fun b =>
      ⟨(hchart b).1, (hchart b).2.1.continuousOn, (hchart b).2.2.continuousOn⟩).1
  have hlaws : SectionValueLaws B.S B.T k 2 :=
    (sectionPointAnalysis B.S B.T hsn k 2 isSobolevExponent_two (pointwise_of_standing hk).1).1
  exact
    { sec := sourceSec M B e
      mem := fun ξ => ⟨sourceSec_compatible M B e htrans ξ, (hup.choose_spec.2 ξ).1⟩
      inj := fun ξ hzero => by
        obtain ⟨C₁, hC₁, hbd⟩ := hdn
        have h1 := (hbd (M.ξ ξ) (hup.choose_spec.2 ξ).1).2.1
        have hsn_eq : sobolevNorm B.S k 2 (sourceSec M B e ξ) =
            sobolevNorm B.S k 2 (sourceSec M B e 0) := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
          have hj : (fun y => sourceSec M B e ξ b y j) =ᵐ[volume.restrict (B.S.core b)]
              (fun y => sourceSec M B e 0 b y j) := by
            filter_upwards [hzero b] with y hy
            simp [congrFun hy j]
          exact (chartCalculus.1 (B.S.core b) (B.S.isOpen_core b) k 2 isSobolevExponent_two _ _
            hj ((hup.choose_spec.2 ξ).1 b j)).2.2
        have hsn0 : sobolevNorm B.S k 2 (sourceSec M B e 0) ≤ 0 := by
          have h0 := (hup.choose_spec.2 0).2
          simpa using h0
        rw [← M.snorm] at h1
        change ‖ξ‖ ≤ C₁ * sobolevNorm B.S k 2 (sourceSec M B e ξ) at h1
        rw [hsn_eq] at h1
        exact norm_le_zero_iff.mp (h1.trans (mul_nonpos_of_nonneg_of_nonpos hC₁.le hsn0))
      surj := fun s hs => by
        obtain ⟨val, _, hcompat, hcont, hae⟩ := exists_continuous_section_rep hlaws hs
        let νEquiv : a.domain.curve.N ≃ a.domain.curve.C :=
          Equiv.ofBijective a.domain.curve.ν (ν_bijective_of_nodes_empty hnodes)
        let evalN : ∀ z : a.domain.curve.N, TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)) :=
          fun z => e (Classical.choose (B.S.cover z)) z (val (Classical.choose (B.S.cover z)) z)
        let v : Directions a := fun c =>
          cast (congrArg (fun c' => TangentSpace 𝓘(ℝ, V) (a.u c')) (νEquiv.apply_symm_apply c))
            (evalN (νEquiv.symm c))
        have hv_eq : ∀ b z, z ∈ (B.S.chart b).source →
            (e b z).symm (v (a.domain.curve.ν z)) = val b z := by
          intro b z hz
          have hv1 : v (a.domain.curve.ν z) = evalN z := by
            dsimp only [v]
            have hcast : ∀ (z' : a.domain.curve.N) (hz' : z' = z)
                (hpf : TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z')) =
                  TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z))),
                cast hpf (evalN z') = evalN z := by
              intro z' hz' hpf; subst hz'; rfl
            exact hcast (νEquiv.symm (a.domain.curve.ν z)) (νEquiv.symm_apply_apply z) _
          rw [hv1]
          have hb0 := Classical.choose_spec (B.S.cover z)
          dsimp only [evalN]
          rw [← htrans _ b z hb0 hz, (e b z).symm_apply_apply]
          exact (hcompat _ b z hb0 hz).symm
        let vf : SectionFamily A (Fin (Module.finrank ℝ V)) :=
          fun b y => (e b ((B.S.chart b).symm y)).symm
            (v (a.domain.curve.ν ((B.S.chart b).symm y)))
        have hvf_eq : ∀ b, ∀ y ∈ (B.S.chart b).target,
            vf b y = val b ((B.S.chart b).symm y) := fun b y hy =>
          hv_eq b ((B.S.chart b).symm y) ((B.S.chart b).map_target hy)
        have hvf_ae : ∀ b, vf b =ᵐ[volume.restrict (B.S.core b)] s b := fun b =>
          Filter.EventuallyEq.trans
            (ae_restrict_of_forall_mem (B.S.isOpen_core b).measurableSet fun y hy =>
              hvf_eq b y ((B.S.relCompact_core b).2 (subset_closure hy)))
            (hae b)
        have hvf_sob : ∀ b, IsChartSobolevVec (B.S.core b) k 2 (vf b) := fun b j =>
          (chartCalculus.1 (B.S.core b) (B.S.isOpen_core b) k 2 isSobolevExponent_two
            (fun y => s b y j) (fun y => vf b y j)
            (by filter_upwards [(hvf_ae b).symm] with y hy; exact congrFun hy j) (hs.2 b j)).1
        have hvf_cont : ∀ b, ContinuousOn (vf b) (B.S.chart b).target := fun b =>
          (hcont b).congr (hvf_eq b)
        obtain ⟨_, _, hbd⟩ := hdn
        have hH_sob : M.H.sobolev k 2 (M.H.source v) := fun ic j => by
          rw [ofReal_two]
          exact ⟨(hbd v hvf_sob).1 ic j, (hbd v hvf_sob).2.2 hvf_cont ic j⟩
        obtain ⟨ξ, hξ⟩ := (M.source v).2 hH_sob
        refine ⟨ξ, fun b => ?_⟩
        have hsec : sourceSec M B e ξ b = vf b := by
          ext y j
          simp only [sourceSec, LinearMap.coe_mk, AddHom.coe_mk, vf, hξ]
        rw [hsec]
        exact hvf_ae b
      norm_equiv := by
        obtain ⟨C₂, hC₂, hup'⟩ := hup
        obtain ⟨C₁, hC₁, hdn'⟩ := hdn
        refine ⟨C₁⁻¹, C₂, inv_pos.mpr hC₁, hC₂, fun ξ => ⟨?_, (hup' ξ).2⟩⟩
        have h1 := (hdn' (M.ξ ξ) (hup' ξ).1).2.1
        rw [← M.snorm] at h1
        rw [inv_mul_le_iff₀ hC₁]
        exact h1 }

end RealizeSource

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex
end
