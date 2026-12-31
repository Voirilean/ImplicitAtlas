import ImplicitAtlas.Specs.Full.GW.AtlasRegularityHighOrder
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.ChartSpace
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalNem
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.HoloJet
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.Partition
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.VertProj
import ImplicitAtlas.Impl.Full.GW.ChartEquivariance.Regular
import ImplicitAtlas.Impl.Full.GW.VerticalCoords.Main
import ImplicitAtlas.Impl.Full.GW.VerticalModel.Main

/-!
# Local `ChartW` smoothness of single-index perturbation components

Proves `exists_pertComp_chartW`: for fixed index `i`, parameter `e : (α i).E`, direction `l_dir`,
chart `ic`, and frame coordinate `j_dim`, the chart component `pertComp c φ i e l_dir ic j_dim`
lifts to a `C^{max 1 l}` map `M.U → ChartW (M.H.core ic) _ (k - 1) (ENNReal.ofReal p) hp` on a
shrunken open neighborhood `R' ⊆ R` of `0`.
-/

noncomputable section

set_option maxHeartbeats 1200000

open scoped Manifold ContDiff ENNReal Topology
open MeasureTheory Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Impl.Full.GW.ChartEquivariance
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalNem
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.HoloJet
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.Partition
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.VertProj

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalPert

section Helpers

/-- `PlaneCoord` and `ℂ` as continuous linear equivalence, inverse to `HoloJet.complexOfPlaneCLM`. -/
def planeOfComplexCLM : ℂ →L[ℝ] PlaneCoord :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => if i = 0 then Complex.reCLM else Complex.imCLM)

def planeOfComplex (w : ℂ) : PlaneCoord := planeOfComplexCLM w

lemma complexOfPlane_planeOfComplex (w : ℂ) : complexOfPlane (planeOfComplex w) = w := by
  apply Complex.ext <;> simp [complexOfPlane, complexOfPlaneCLM, planeOfComplex, planeOfComplexCLM]

lemma planeOfComplex_complexOfPlane (y : PlaneCoord) : planeOfComplex (complexOfPlane y) = y := by
  ext i
  fin_cases i <;> simp [complexOfPlane, complexOfPlaneCLM, planeOfComplex, planeOfComplexCLM]

/-- `ℂ ≃L[ℝ] PlaneCoord`. -/
def complexPlaneEquiv : ℂ ≃L[ℝ] PlaneCoord :=
  ContinuousLinearEquiv.equivOfInverse planeOfComplexCLM complexOfPlaneCLM
    complexOfPlane_planeOfComplex planeOfComplex_complexOfPlane

/-- A `PartialHomeomorph PlaneCoord PlaneCoord` with `C^∞` inverse satisfies
`HasSmoothChartInverse` on any open subset of its source. -/
lemma hasSmoothChartInverse_of_partialHomeomorph
    (e : PartialHomeomorph PlaneCoord PlaneCoord) {U₀ : Set PlaneCoord}
    (hU₀ : IsOpen U₀) (hsub : U₀ ⊆ e.source)
    (hinv : ContDiffOn ℝ ∞ e.symm e.target) :
    EL.Impl.SobolevChartCalculus.HasSmoothChartInverse U₀ e := by
  refine ⟨e.isOpen_image_of_subset_source hU₀ hsub, e.symm, fun r => ?_, e.leftInvOn.mono hsub⟩
  refine (hinv.of_le (by exact_mod_cast (le_top : (r : ℕ∞) ≤ ⊤))).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact e.map_source (hsub hx)

/-- `ChartSobolevPointwiseCondition (k - 1) 0 (ENNReal.ofReal p)` follows from `M.order`. -/
theorem pointwise_pred {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    {a : ThickenedMap J β α} {k : ℕ} {p : ℝ} (M : Model a k p) :
    ChartSobolevPointwiseCondition (k - 1) 0 (ENNReal.ofReal p) := by
  have h1 := Coords.pointwise_one M
  unfold ChartSobolevPointwiseCondition at h1 ⊢
  have hk1 : 1 ≤ k := by
    by_contra hk0
    push_neg at hk0
    interval_cases k
    simp only [Nat.cast_zero, Nat.cast_one, zero_sub, neg_mul, one_mul] at h1
    have hp0 : 0 ≤ (ENNReal.ofReal p).toReal := ENNReal.toReal_nonneg
    linarith
  rw [Nat.cast_sub hk1, Nat.cast_one]
  simpa using h1

/-- Lowering Sobolev order `k → k - 1` on a single `Cover` component as a CLM into `ChartW`. -/
theorem isChartSobolev_pred {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} {p : ℝ≥0∞}
    (hp : IsSobolevExponent p) {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k p f) :
    IsChartSobolev U (k - 1) p f ∧
      chartSobolevNorm U (k - 1) p f ≤ chartSobolevNorm U k p f := by
  obtain ⟨G, hG⟩ := hf
  have hsub : chartMultiIndices (k - 1) ⊆ chartMultiIndices k := by
    intro ab hab
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
    omega
  have hG' : HasChartWeakJet U (k - 1) p f G := fun ab hab => hG ab (hsub hab)
  refine ⟨⟨G, hG'⟩, ?_⟩
  unfold chartSobolevNorm chartSobolevENorm
  rw [weakJetNormAgreement_ae U hU (k - 1) p f G hG',
    weakJetNormAgreement_ae U hU k p f G hG]
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp.1).ne' hp.2.ne
  have hq1 : 0 < 1 / p.toReal := div_pos one_pos hq
  have hle : chartJetNormPow U (k - 1) p G ≤ chartJetNormPow U k p G :=
    Finset.sum_le_sum_of_subset hsub
  have htop : chartJetNormPow U k p G ^ (1 / p.toReal) ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg hq1.le ?_
    unfold chartJetNormPow
    refine ENNReal.sum_ne_top.2 fun ab hab => ?_
    have hm := (hG ab hab).2
    have hlt := hm.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm (zero_lt_one.trans hp.1).ne' hp.2.ne] at hlt
    have h1 := ENNReal.rpow_lt_top_iff_of_pos hq1 |>.1 hlt
    have hfin : (∫⁻ x in U, (‖G ab x‖₊ : ℝ≥0∞) ^ p.toReal) =
        ∫⁻ x in U, ‖G ab x‖ₑ ^ p.toReal := rfl
    rw [hfin]
    exact h1.ne
  exact ENNReal.toReal_mono htop (ENNReal.rpow_le_rpow hle hq1.le)

/-- Continuous linear map `M.U →L[ℝ] ChartW (M.H.core ic') _ (k - 1) _ _` sending `t` to
`M.H.source (M.ξ t) ic' j`. -/
def sourceCompCLM {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    {a : ThickenedMap J β α} {k : ℕ} {p : ℝ} (M : Model a k p)
    (ic' : Fin M.H.count) (j : Fin M.H.dim) :
    M.U →L[ℝ] ChartW (M.H.core ic') (M.H.isOpen ic') (k - 1) (ENNReal.ofReal p)
      (Coords.sobolevExponent M) :=
  let hp := Coords.sobolevExponent M
  let hk := pointwise_pred M
  have hmem : ∀ t : M.U, IsChartSobolev (M.H.core ic') (k - 1) (ENNReal.ofReal p)
      (M.H.source (M.ξ t) ic' j) := fun t =>
    (isChartSobolev_pred (M.H.isOpen ic') hp ((M.source (M.ξ t)).1 ⟨t, rfl⟩ ic' j).1).1
  LinearMap.mkContinuous
    { toFun := fun t => ChartW.ofFun (hU := M.H.isOpen ic') (hp := hp)
        (M.H.source (M.ξ t) ic' j) (hmem t)
      map_add' := fun t₁ t₂ => by
        refine ext_rep hk fun y hy => ?_
        rw [rep_ofFun hk ((M.source (M.ξ (t₁ + t₂))).1 ⟨t₁ + t₂, rfl⟩ ic' j).2 (hmem (t₁ + t₂)) hy,
          rep_add hk _ _ hy,
          rep_ofFun hk ((M.source (M.ξ t₁)).1 ⟨t₁, rfl⟩ ic' j).2 (hmem t₁) hy,
          rep_ofFun hk ((M.source (M.ξ t₂)).1 ⟨t₂, rfl⟩ ic' j).2 (hmem t₂) hy]
        unfold Cover.source
        rw [map_add]
        exact Impl.components_add M.H (fun z => M.ξ t₁ (a.domain.curve.ν z))
          (fun z => M.ξ t₂ (a.domain.curve.ν z)) ic' j y
      map_smul' := fun r t => by
        refine ext_rep hk fun y hy => ?_
        simp only [RingHom.id_apply]
        rw [rep_ofFun hk ((M.source (M.ξ (r • t))).1 ⟨r • t, rfl⟩ ic' j).2 (hmem (r • t)) hy,
          rep_smul hk r _ hy,
          rep_ofFun hk ((M.source (M.ξ t)).1 ⟨t, rfl⟩ ic' j).2 (hmem t) hy]
        unfold Cover.source
        rw [_root_.map_smul]
        exact Impl.components_smul M.H r (fun z => M.ξ t (a.domain.curve.ν z)) ic' j y }
    1
    (fun t => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ChartW.norm_ofFun, one_mul]
      exact (isChartSobolev_pred (M.H.isOpen ic') hp
        ((M.source (M.ξ t)).1 ⟨t, rfl⟩ ic' j).1).2.trans (Coords.norm_component_le M t ic' j))

lemma rep_sourceCompCLM {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    {a : ThickenedMap J β α} {k : ℕ} {p : ℝ} (M : Model a k p)
    (ic' : Fin M.H.count) (j : Fin M.H.dim) (t : M.U) {y : PlaneCoord} (hy : y ∈ M.H.core ic') :
    rep (pointwise_pred M) (sourceCompCLM M ic' j t) y = M.H.source (M.ξ t) ic' j y := by
  unfold sourceCompCLM
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact rep_ofFun (pointwise_pred M) ((M.source (M.ξ t)).1 ⟨t, rfl⟩ ic' j).2 _ hy

end Helpers

section PertComponent

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}

/-- Single-index chart component of the parallel-transported perturbation term. -/
def pertComp {M : Model a k p} (c : Coordinates M) (φ : M.U → Lifts a)
    (i : ι) (e : (α i).E) (l_dir : Fin 2) (ic : Fin M.H.count) (j_dim : Fin M.H.dim)
    (t : M.U) (y : PlaneCoord) : ℝ :=
  M.H.target
    (fun z v =>
      c.transport (a.u (a.domain.curve.ν z)) (M.ξ t (a.domain.curve.ν z))
        ((α i).pulledForm a.domain (vary c t) (φ t i) e z v))
    l_dir ic j_dim y

/-- Holomorphic local chart around `c₀ = a.φ i (ν z₀)` on `(α i).C` via `atlas.Holomorphic` and
`(α i).presentation`. -/
lemma exists_holo_local_chart
    (hholo : atlas.Holomorphic)
    {M : Model a k p} {c : Coordinates M}
    {R : Set M.U} (hR : IsOpen R) (h0R : (0 : M.U) ∈ R)
    {φ : M.U → Lifts a} (hext : ExtendsOn c R φ)
    (i : ι) (z₀ : a.domain.curve.N) :
    let P := (α i).family
    let ET := DM.TotalModel g (n + (α i).r)
    letI : IsManifold 𝓘(ℝ, ET) ∞ (α i).C := P.geom.total
    ∃ (Q : DM.CurvePatch g (n + (α i).r))
      (u_loc : PartialHomeomorph (α i).C Q.T),
      letI : IsManifold 𝓘(ℝ, ET) ∞ Q.T := Q.geom.total
      a.φ i (a.domain.curve.ν z₀) ∈ u_loc.source ∧
      ContMDiffOn 𝓘(ℝ, ET) 𝓘(ℝ, ET) ∞ u_loc u_loc.source ∧
      ContMDiffOn 𝓘(ℝ, ET) 𝓘(ℝ, ET) ∞ u_loc.symm u_loc.target ∧
      ∃ R₁ : Set M.U, IsOpen R₁ ∧ (0 : M.U) ∈ R₁ ∧ R₁ ⊆ R ∧
        (∀ t ∈ R₁, ∀ z : a.domain.curve.N, φ t i (a.domain.curve.ν z) ∈ u_loc.source) ∧
        (∀ t ∈ R₁, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ET) ω
          (fun z : a.domain.curve.N => u_loc (φ t i (a.domain.curve.ν z)))) := by
  let P := (α i).family
  let ET := DM.TotalModel g (n + (α i).r)
  letI : IsManifold 𝓘(ℝ, ET) ∞ (α i).C := P.geom.total
  letI : IsManifold 𝓘(ℂ, ℂ) ω a.domain.curve.N := a.domain.curve.surface.analytic
  have hmov0 : movingIdentification (α i) a.domain (vary c 0) (a.φ i) := by
    have h := (hext.2 i).2 0 h0R
    rwa [hext.1] at h
  obtain ⟨_, _, m₀, f₀, hf₀, _⟩ := hmov0
  have hrange : DM.stableRange g (n + (α i).r) := markedRange_iff.mp (α i).range_ok
  let x_cls : DM.StableClasses g (n + (α i).r) := DM.DMcoarsePoint _ (P.obj m₀)
  let Q : DM.CurvePatch g (n + (α i).r) := atlas.charts g (n + (α i).r) hrange x_cls
  letI : IsManifold 𝓘(ℝ, ET) ∞ Q.T := Q.geom.total
  obtain ⟨b₀, hb₀⟩ := atlas.covers g (n + (α i).r) hrange x_cls
  have hiso_ne : Nonempty (MarkedCurve.Iso (P.obj m₀).val (Q.obj b₀).val) := by
    obtain ⟨f, hf, _⟩ := (DM.DMcoarsePoint_eq _ (P.obj m₀) (Q.obj b₀)).1 hb₀.symm
    obtain ⟨e, _⟩ := DM.iso_mem_iff.1 hf
    exact ⟨e⟩
  obtain ⟨e₀⟩ := hiso_ne
  let e_aux : AuxiliaryIso (n := n) (P.obj m₀) (Q.obj b₀) (1 : Equiv.Perm (Fin (α i).r)) :=
    { lift := e₀.lift
      hom := e₀.hom
      hom_ν := e₀.hom_ν
      hom_mark := fun j => by
        refine (e₀.hom_mark j).trans ?_
        show (Q.obj b₀).val.mark j = (Q.obj b₀).val.mark (DM.auxIndex n 1 j)
        congr 1
        obtain ⟨k_l | k_r, rfl⟩ := (finSumFinEquiv (m := n) (n := (α i).r)).surjective j
        · rw [DM.auxIndex_apply]; rfl
        · rw [DM.auxIndex_apply]; rfl }
  obtain ⟨f_loc, u_loc, hm₀_src, hfm₀, hu_src, hu_tgt, _, _, hu_sm, hu_symm_sm, _, hu_fam⟩ :=
    ((α i).presentation x_cls).1 m₀ b₀ 1 e_aux
  have hc₀_src : a.φ i (a.domain.curve.ν z₀) ∈ u_loc.source := by
    rw [hu_src, mem_preimage, hf₀, (P.realise m₀ (f₀.hom (a.domain.curve.ν z₀))).2]
    exact hm₀_src
  -- Open R₁ ∋ 0 where φ t i (ν z₀) ∈ u_loc.source
  have hcont_t : ContinuousOn (fun t : M.U => φ t i (a.domain.curve.ν z₀)) R := by
    have h1 := (hext.2 i).1
    have h2 : ContinuousOn (fun t : M.U => (a.domain.curve.ν z₀, t)) R :=
      continuousOn_const.prod continuousOn_id
    exact h1.comp h2 fun t ht => ⟨mem_univ _, ht⟩
  have hR₁_open : IsOpen (R ∩ (fun t : M.U => φ t i (a.domain.curve.ν z₀)) ⁻¹' u_loc.source) :=
    hcont_t.isOpen_inter_preimage hR u_loc.open_source
  let R₁ := R ∩ (fun t : M.U => φ t i (a.domain.curve.ν z₀)) ⁻¹' u_loc.source
  have h0R₁ : (0 : M.U) ∈ R₁ := ⟨h0R, by simpa [hext.1] using hc₀_src⟩
  refine ⟨Q, u_loc, hc₀_src, hu_sm, hu_symm_sm, R₁, hR₁_open, h0R₁, inter_subset_left, ?_, ?_⟩
  · intro t ht z
    obtain ⟨_, _, m_t, f_t, hf_t, _⟩ := (hext.2 i).2 t ht.1
    have hm_t_src : m_t ∈ f_loc.source := by
      have hmem : φ t i (a.domain.curve.ν z₀) ∈ u_loc.source := ht.2
      rw [hu_src, mem_preimage, hf_t] at hmem
      rwa [(P.realise m_t (f_t.hom (a.domain.curve.ν z₀))).2] at hmem
    rw [hu_src, mem_preimage, hf_t]
    rwa [(P.realise m_t (f_t.hom (a.domain.curve.ν z))).2]
  · intro t ht
    obtain ⟨_, _, m_t, f_t, hf_t, _⟩ := (hext.2 i).2 t ht.1
    have hm_t_src : m_t ∈ f_loc.source := by
      have hmem : φ t i (a.domain.curve.ν z₀) ∈ u_loc.source := ht.2
      rw [hu_src, mem_preimage, hf_t] at hmem
      rwa [(P.realise m_t (f_t.hom (a.domain.curve.ν z₀))).2] at hmem
    obtain ⟨τ_t, iso_t, hiso_t⟩ := hu_fam m_t hm_t_src
    have heq_fn : (fun z : a.domain.curve.N => u_loc (φ t i (a.domain.curve.ν z))) =
        fun z : a.domain.curve.N =>
          ((Q.geom.norm (f_loc m_t)).ν (Q.norm (f_loc m_t) (iso_t.lift (f_t.lift z)))).val := by
      funext z
      rw [hf_t, hiso_t, f_t.hom_ν]
      dsimp only [DM.dropAux]
      rw [iso_t.hom_ν]
      exact congrArg Subtype.val (Q.descent (f_loc m_t) _)
    rw [heq_fn]
    have h1 : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ET) ω
        (fun z' => ((Q.geom.norm (f_loc m_t)).ν z').val) :=
      hholo g (n + (α i).r) hrange x_cls (f_loc m_t)
    have h2 : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun z : a.domain.curve.N => Q.norm (f_loc m_t) (iso_t.lift (f_t.lift z))) :=
      (Q.norm (f_loc m_t)).contMDiff.comp (iso_t.lift.contMDiff.comp f_t.lift.contMDiff)
    exact h1.comp h2

/-- Case 1: around `y₀ ∈ closure (M.H.core ic)` with `a.φ i (ν z₀) ∉ (α i).family.regular`,
`pertComp` vanishes locally and is represented by `0 : ChartW`. -/
lemma exists_local_pertComp_case1
    {M : Model a k p} {c : Coordinates M}
    {R : Set M.U} (hR : IsOpen R) (h0R : (0 : M.U) ∈ R)
    {φ : M.U → Lifts a} (hext : ExtendsOn c R φ)
    (l : ℕ) (i : ι) (e : (α i).E) (l_dir : Fin 2) (ic : Fin M.H.count) (j_dim : Fin M.H.dim)
    {y₀ : PlaneCoord} (hy₀ : y₀ ∈ closure (M.H.core ic))
    (hnotreg : a.φ i (a.domain.curve.ν ((M.H.coord ic).symm y₀)) ∉ (α i).family.regular) :
    let hp := Coords.sobolevExponent M
    let hk := pointwise_pred M
    ∃ (W : Set PlaneCoord) (hW : IsOpen W) (R₀ : Set M.U),
      y₀ ∈ W ∧ IsOpen R₀ ∧ (0 : M.U) ∈ R₀ ∧ R₀ ⊆ R ∧
      ∃ F_loc : M.U → ChartW W hW (k - 1) (ENNReal.ofReal p) hp,
        ContDiffOn ℝ (max 1 l : ℕ) F_loc R₀ ∧
        ∀ t ∈ R₀, ∀ y ∈ W ∩ M.H.core ic,
          rep hk (F_loc t) y = pertComp c φ i e l_dir ic j_dim t y := by
  let hp := Coords.sobolevExponent M
  let hk := pointwise_pred M
  obtain ⟨U_away, hU_open, hU_sub, hU_zero⟩ := (α i).perturbation.away
  have hc₀_away : a.φ i (a.domain.curve.ν ((M.H.coord ic).symm y₀)) ∈ U_away :=
    hU_sub (Or.inl hnotreg)
  have hcont_pair : ContinuousOn
      (fun q : PlaneCoord × M.U => φ q.2 i (a.domain.curve.ν ((M.H.coord ic).symm q.1)))
      ((M.H.coord ic).target ×ˢ R) := by
    have h1 : ContinuousOn (fun y : PlaneCoord => a.domain.curve.ν ((M.H.coord ic).symm y))
        (M.H.coord ic).target :=
      a.domain.curve.isQuotientMap.continuous.comp_continuousOn (M.H.coord ic).continuousOn_symm
    have h2 : ContinuousOn (fun q : PlaneCoord × M.U => (a.domain.curve.ν ((M.H.coord ic).symm q.1), q.2))
        ((M.H.coord ic).target ×ˢ R) :=
      (h1.comp continuousOn_fst fun _ h => h.1).prod continuousOn_snd
    exact (hext.2 i).1.comp h2 fun _ h => ⟨mem_univ _, h.2⟩
  have hy₀_tgt : y₀ ∈ (M.H.coord ic).target := (M.H.compact ic).2 hy₀
  have hpre_open : IsOpen (((M.H.coord ic).target ×ˢ R) ∩
      (fun q : PlaneCoord × M.U => φ q.2 i (a.domain.curve.ν ((M.H.coord ic).symm q.1))) ⁻¹' U_away) :=
    hcont_pair.isOpen_inter_preimage ((M.H.coord ic).open_target.prod hR) hU_open
  have hmem0 : (y₀, (0 : M.U)) ∈ ((M.H.coord ic).target ×ˢ R) ∩
      (fun q : PlaneCoord × M.U => φ q.2 i (a.domain.curve.ν ((M.H.coord ic).symm q.1))) ⁻¹' U_away :=
    ⟨⟨hy₀_tgt, h0R⟩, by simpa [hext.1] using hc₀_away⟩
  rw [isOpen_prod_iff] at hpre_open
  obtain ⟨W, R₀, hW, hR₀, hy₀W, h0R₀, hWR₀⟩ := hpre_open y₀ 0 hmem0
  have hR₀R : R₀ ⊆ R := fun t ht => (hWR₀ (mk_mem_prod hy₀W ht)).1.2
  refine ⟨W, hW, R₀, hy₀W, hR₀, h0R₀, hR₀R, fun _ => 0, contDiffOn_const, fun t ht y hy => ?_⟩
  rw [rep_zero hk hy.1]
  have haway : φ t i (a.domain.curve.ν ((M.H.coord ic).symm y)) ∈ U_away :=
    (hWR₀ (mk_mem_prod hy.1 ht)).2
  unfold pertComp Cover.target Cover.components
  dsimp only
  have hpf0 : (α i).pulledForm a.domain (vary c t) (φ t i) e ((M.H.coord ic).symm y)
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l_dir)) = 0 := by
    unfold ThickeningDatum.pulledForm
    dsimp only
    split_ifs with hc
    · have h0 := hU_zero e _ hc.1 haway (vary c t (a.domain.curve.ν ((M.H.coord ic).symm y)))
      exact congrArg (fun L => L ⟨_, hc.2⟩) h0
    · rfl
  rw [hpf0, map_zero, map_zero, map_zero, Pi.zero_apply]

/-- Case 2: around `y₀ ∈ closure (M.H.core ic)` with `a.φ i (ν z₀) ∈ (α i).family.regular`,
build a local `C^{max 1 l}` representation in `ChartW W` using `HoloJet`, `VertProj`,
`ChartW.exists_pullbackCLM`, and `LocalNem.contDiffOn_localNem`. -/
lemma exists_local_pertComp_case2
    (hholo : atlas.Holomorphic)
    {M : Model a k p} {c : Coordinates M} :
    letI := J.ac.manifold
    ∀ {O : Set (TangentBundle 𝓘(ℝ, V) X)} (_hO_open : IsOpen O)
      (_hO_zero : ∀ x : X, (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ O)
      (_hexp : ContMDiffOn 𝓘(ℝ, V).tangent 𝓘(ℝ, V) ∞
        (fun t : TangentBundle 𝓘(ℝ, V) X => c.exp t.1 t.2) O)
      {R : Set M.U} (_hR : IsOpen R) (_h0R : (0 : M.U) ∈ R)
      {φ : M.U → Lifts a} (_hext : ExtendsOn c R φ)
      (l : ℕ)
      (_hφ_smooth : ∀ i, ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M.U))
        𝓘(ℝ, DM.TotalModel g (n + (α i).r)) (max 1 l : ℕ)
        (fun q : a.domain.curve.N × M.U => φ q.2 i (a.domain.curve.ν q.1))
        (Set.univ ×ˢ R))
      (i : ι) (e : (α i).E) (l_dir : Fin 2) (ic : Fin M.H.count) (j_dim : Fin M.H.dim)
      {y₀ : PlaneCoord} (_hy₀ : y₀ ∈ closure (M.H.core ic))
      (_hreg : a.φ i (a.domain.curve.ν ((M.H.coord ic).symm y₀)) ∈ (α i).family.regular),
    let hp := Coords.sobolevExponent M
    let hk := pointwise_pred M
    ∃ (W : Set PlaneCoord) (hW : IsOpen W) (R₀ : Set M.U),
      y₀ ∈ W ∧ IsOpen R₀ ∧ (0 : M.U) ∈ R₀ ∧ R₀ ⊆ R ∧
      ∃ F_loc : M.U → ChartW W hW (k - 1) (ENNReal.ofReal p) hp,
        ContDiffOn ℝ (max 1 l : ℕ) F_loc R₀ ∧
        ∀ t ∈ R₀, ∀ y ∈ W ∩ M.H.core ic,
          rep hk (F_loc t) y = pertComp c φ i e l_dir ic j_dim t y := by
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  intro O hO_open hO_zero hexp R hR h0R φ hext l hφ_smooth i e l_dir ic j_dim y₀ hy₀ hreg
  let hp := Coords.sobolevExponent M
  let hk := pointwise_pred M
  let P := (α i).family
  let ET := DM.TotalModel g (n + (α i).r)
  let D_tot := 3 * g + (n + (α i).r) - 3 + 1
  letI : IsManifold 𝓘(ℝ, ET) ∞ (α i).C := P.geom.total
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  letI : IsManifold 𝓘(ℂ, ℂ) ω a.domain.curve.N := a.domain.curve.surface.analytic
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  let z₀ : a.domain.curve.N := (M.H.coord ic).symm y₀
  let c₀ : (α i).C := a.φ i (a.domain.curve.ν z₀)
  let x₀ : X := a.u (a.domain.curve.ν z₀)
  have hy₀_tgt : y₀ ∈ (M.H.coord ic).target := (M.H.compact ic).2 hy₀
  have hz₀_src : z₀ ∈ (M.H.coord ic).source := (M.H.coord ic).map_target hy₀_tgt
  have hy₀_eq : M.H.coord ic z₀ = y₀ := (M.H.coord ic).right_inv hy₀_tgt
  -- 1. Cover z₀ by an interior chart ic' (so Ψ_ch y₀ ∈ M.H.core ic' is OPEN!)
  obtain ⟨ic', hz₀_src', hy₀'_core⟩ := M.H.covers z₀
  let e_ch : PartialHomeomorph PlaneCoord PlaneCoord := (M.H.coord ic).symm.trans (M.H.coord ic')
  have hy₀_ech : y₀ ∈ e_ch.source := ⟨hy₀_tgt, hz₀_src'⟩
  have hech_sm : ContDiffOn ℝ ∞ e_ch e_ch.source := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (M.H.smooth ic').comp ((M.H.inv ic).mono (fun _ hy => hy.1)) (fun _ hy => hy.2)
  have hech_symm_sm : ContDiffOn ℝ ∞ e_ch.symm e_ch.target := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (M.H.smooth ic).comp ((M.H.inv ic').mono (fun _ hy => hy.1)) (fun _ hy => hy.2)
  -- 2. Smooth vertical projection + lam extension near c₀
  obtain ⟨U_c, hU_reg, hU_open, hc₀_Uc, g_ext, hg_cd, hg_eq⟩ :=
    exists_smooth_lam_ext (α i) e hreg
  -- 3. Holomorphic local chart Q, u_loc near c₀
  obtain ⟨Q, u_loc, hc₀_uloc, hu_sm, hu_symm_sm, R₁, hR₁_open, h0R₁, hR₁R, hR₁_uloc, hR₁_holo⟩ :=
    exists_holo_local_chart hholo hR h0R hext i z₀
  letI : IsManifold 𝓘(ℝ, ET) ∞ Q.T := Q.geom.total
  let e_z := chartAt ℂ z₀
  let e_Q := chartAt ET (u_loc c₀)
  let w₀ : ℂ := e_z z₀
  let q₀ : ET := e_Q (u_loc c₀)
  -- Transition e_tr : PlaneCoord → PlaneCoord = planeOfComplex ∘ e_z ∘ (coord ic).symm
  let e_tr : PartialHomeomorph PlaneCoord PlaneCoord :=
    ((M.H.coord ic).symm.trans e_z).trans
      complexPlaneEquiv.toHomeomorph.toPartialHomeomorph
  have hy₀_etr : y₀ ∈ e_tr.source := by
    refine ⟨⟨hy₀_tgt, mem_chart_source ℂ z₀⟩, trivial⟩
  have hetr_sm : ContDiffOn ℝ ∞ e_tr e_tr.source := by
    rw [← contMDiffOn_iff_contDiffOn]
    have h1 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (e_z ∘ (M.H.coord ic).symm) e_tr.source :=
      (contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞)).comp
        ((M.H.inv ic).mono (fun _ hy => hy.1.1)) (fun _ hy => hy.1.2)
    exact complexPlaneEquiv.contDiff.contMDiff.comp_contMDiffOn h1
  have hetr_symm_sm : ContDiffOn ℝ ∞ e_tr.symm e_tr.target := by
    rw [← contMDiffOn_iff_contDiffOn]
    have h1 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞
        (fun y => e_z.symm (complexOfPlane y)) e_tr.target :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞)).comp
        complexOfPlaneCLM.contDiff.contMDiff.contMDiffOn
        (fun y hy => by
          have := hy.2.1
          simpa [e_tr, complexPlaneEquiv, complexOfPlane] using this)
    have h2 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) ∞
        (fun y => M.H.coord ic (e_z.symm (complexOfPlane y))) e_tr.target :=
      (M.H.smooth ic).comp h1 (fun y hy => by
        have := hy.2.2
        simpa [e_tr, complexPlaneEquiv, complexOfPlane] using this)
    exact h2.congr fun y _ => by
      simp [e_tr, complexPlaneEquiv, complexOfPlane]
  -- 4. Find ρ > 0 and open R₂ ⊆ R₁ (0 ∈ R₂) such that:
  --    ball w₀ (2*ρ) ⊆ e_z.target and for (w, t) ∈ ball w₀ (2*ρ) ×ˢ R₂,
  --    u_loc (φ t i (ν (e_z.symm w))) ∈ e_Q.source
  let ψ_loc : ℂ × M.U → ET := fun p => e_Q (u_loc (φ p.2 i (a.domain.curve.ν (e_z.symm p.1))))
  have hcont_uφ : ContinuousOn
      (fun p : ℂ × M.U => u_loc (φ p.2 i (a.domain.curve.ν (e_z.symm p.1))))
      (e_z.target ×ˢ R₁) := by
    have h1 : ContinuousOn (fun p : ℂ × M.U => φ p.2 i (a.domain.curve.ν (e_z.symm p.1)))
        (e_z.target ×ˢ R₁) := by
      have ha : ContinuousOn (fun w : ℂ => a.domain.curve.ν (e_z.symm w)) e_z.target :=
        a.domain.curve.isQuotientMap.continuous.comp_continuousOn e_z.continuousOn_symm
      exact (hext.2 i).1.comp
        ((ha.comp continuousOn_fst fun _ h => h.1).prod continuousOn_snd)
        (fun _ h => ⟨mem_univ _, hR₁R h.2⟩)
    exact u_loc.continuousOn.comp h1 (fun p hp => hR₁_uloc p.2 hp.2 (e_z.symm p.1))
  have hpre_Q : IsOpen ((e_z.target ×ˢ R₁) ∩
      (fun p : ℂ × M.U => u_loc (φ p.2 i (a.domain.curve.ν (e_z.symm p.1)))) ⁻¹' e_Q.source) :=
    hcont_uφ.isOpen_inter_preimage (e_z.open_target.prod hR₁_open) e_Q.open_source
  have hmem_Q0 : (w₀, (0 : M.U)) ∈ (e_z.target ×ˢ R₁) ∩
      (fun p : ℂ × M.U => u_loc (φ p.2 i (a.domain.curve.ν (e_z.symm p.1)))) ⁻¹' e_Q.source := by
    refine ⟨⟨mem_chart_target ℂ z₀, h0R₁⟩, ?_⟩
    show u_loc (φ 0 i (a.domain.curve.ν (e_z.symm (e_z z₀)))) ∈ e_Q.source
    rw [e_z.left_inv (mem_chart_source ℂ z₀), hext.1]
    exact mem_chart_source ET (u_loc c₀)
  rw [isOpen_prod_iff] at hpre_Q
  obtain ⟨U_w, R₂, hUw_open, hR₂_open, hw₀_Uw, h0R₂, hUwR₂⟩ := hpre_Q w₀ 0 hmem_Q0
  have hR₂R₁ : R₂ ⊆ R₁ := fun t ht => (hUwR₂ (mk_mem_prod hw₀_Uw ht)).1.2
  have hR₂R : R₂ ⊆ R := hR₂R₁.trans hR₁R
  obtain ⟨δ_w, hδ_w, hball_Uw⟩ := Metric.isOpen_iff.1 hUw_open w₀ hw₀_Uw
  let ρ : ℝ := δ_w / 2
  have hρ : 0 < ρ := half_pos hδ_w
  have h2ρ_Uw : Metric.ball w₀ (2 * ρ) ⊆ U_w := by
    have : 2 * ρ = δ_w := by ring
    rw [this]; exact hball_Uw
  have h2ρ_ez : Metric.ball w₀ (2 * ρ) ⊆ e_z.target :=
    fun w hw => (hUwR₂ (mk_mem_prod (h2ρ_Uw hw) h0R₂)).1.1
  -- Joint C^{max 1 l} smoothness of ψ_loc on ball w₀ (2*ρ) ×ˢ R₂
  have hψ_smooth : ContDiffOn ℝ (max 1 l : ℕ) ψ_loc (Metric.ball w₀ (2 * ρ) ×ˢ R₂) := by
    rw [← contMDiffOn_iff_contDiffOn]
    have h_pair : ContMDiffOn 𝓘(ℝ, ℂ × M.U) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M.U)) ∞
        (fun p : ℂ × M.U => (e_z.symm p.1, p.2)) (Metric.ball w₀ (2 * ρ) ×ˢ R₂) := by
      have h1 : ContMDiffOn 𝓘(ℝ, ℂ × M.U) 𝓘(ℝ, ℂ) ∞
          (fun p : ℂ × M.U => e_z.symm p.1) (Metric.ball w₀ (2 * ρ) ×ˢ R₂) :=
        (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞)).comp
          (contDiff_fst.contMDiff.contMDiffOn) (fun p hp => h2ρ_ez hp.1)
      have h2 : ContMDiffOn 𝓘(ℝ, ℂ × M.U) 𝓘(ℝ, M.U) ∞
          (fun p : ℂ × M.U => p.2) (Metric.ball w₀ (2 * ρ) ×ˢ R₂) :=
        contDiff_snd.contMDiff.contMDiffOn
      exact h1.prod_mk h2
    have h_phi : ContMDiffOn 𝓘(ℝ, ℂ × M.U) 𝓘(ℝ, ET) (max 1 l : ℕ)
        (fun p : ℂ × M.U => φ p.2 i (a.domain.curve.ν (e_z.symm p.1)))
        (Metric.ball w₀ (2 * ρ) ×ˢ R₂) :=
      (hφ_smooth i).comp (h_pair.of_le (by exact_mod_cast (le_top : ((max 1 l : ℕ) : ℕ∞) ≤ ⊤)))
        (fun p hp => ⟨mem_univ _, hR₂R hp.2⟩)
    have h_u : ContMDiffOn 𝓘(ℝ, ℂ × M.U) 𝓘(ℝ, ET) (max 1 l : ℕ)
        (fun p : ℂ × M.U => u_loc (φ p.2 i (a.domain.curve.ν (e_z.symm p.1))))
        (Metric.ball w₀ (2 * ρ) ×ˢ R₂) :=
      (hu_sm.of_le (by exact_mod_cast (le_top : ((max 1 l : ℕ) : ℕ∞) ≤ ⊤))).comp h_phi
        (fun p hp => hR₁_uloc p.2 (hR₂R₁ hp.2) (e_z.symm p.1))
    exact ((contMDiffOn_chart (I := 𝓘(ℝ, ET)) (n := ∞)).of_le
      (by exact_mod_cast (le_top : ((max 1 l : ℕ) : ℕ∞) ≤ ⊤))).comp h_u
      (fun p hp => (hUwR₂ (mk_mem_prod (h2ρ_Uw hp.1) hp.2)).2)
  -- Holomorphicity of w ↦ ψ_loc (w, t) on ball w₀ (2*ρ) for each t ∈ R₂
  have hψ_holo : ∀ t ∈ R₂, DifferentiableOn ℂ (fun w => ψ_loc (w, t)) (Metric.ball w₀ (2 * ρ)) := by
    intro t ht
    have hcm : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ET) ω (fun w => ψ_loc (w, t)) (Metric.ball w₀ (2 * ρ)) := by
      have h1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e_z.symm (Metric.ball w₀ (2 * ρ)) :=
        (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω)).mono h2ρ_ez
      have h2 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ET) ω
          (fun w => u_loc (φ t i (a.domain.curve.ν (e_z.symm w)))) (Metric.ball w₀ (2 * ρ)) :=
        (hR₁_holo t (hR₂R₁ ht)).comp_contMDiffOn h1
      exact (contMDiffOn_chart (I := 𝓘(ℂ, ET)) (n := ω)).comp h2
        (fun w hw => (hUwR₂ (mk_mem_prod (h2ρ_Uw hw) ht)).2)
    exact (contMDiffOn_iff_contDiffOn.1 hcm).differentiableOn (by simp)
  -- 5. Choose open U_ch ∋ y₀ small enough for BOTH chart pullbacks (e_ch and e_tr)
  let U_both : Set PlaneCoord :=
    e_ch.source ∩ (e_ch ⁻¹' M.H.core ic') ∩
    e_tr.source ∩ (e_tr ⁻¹' (complexOfPlane ⁻¹' Metric.ball w₀ ρ))
  have hUboth_open : IsOpen U_both := by
    have h1 : IsOpen (e_ch.source ∩ e_ch ⁻¹' M.H.core ic') :=
      e_ch.continuousOn.isOpen_inter_preimage e_ch.open_source (M.H.isOpen ic')
    have h2 : IsOpen (e_tr.source ∩ e_tr ⁻¹' (complexOfPlane ⁻¹' Metric.ball w₀ ρ)) :=
      e_tr.continuousOn.isOpen_inter_preimage e_tr.open_source
        (isOpen_ball.preimage complexOfPlaneCLM.continuous)
    simpa [U_both, Set.inter_assoc] using h1.inter h2
  have hy₀_Uboth : y₀ ∈ U_both := by
    refine ⟨⟨⟨hy₀_ech, ?_⟩, hy₀_etr⟩, ?_⟩
    · change M.H.coord ic' ((M.H.coord ic).symm y₀) ∈ M.H.core ic'
      exact hy₀'_core
    · change complexOfPlane (planeOfComplex (e_z ((M.H.coord ic).symm y₀))) ∈ Metric.ball w₀ ρ
      rw [complexOfPlane_planeOfComplex]
      exact Metric.mem_ball_self hρ
  obtain ⟨δ_y, hδ_y, hball_Uboth⟩ := Metric.isOpen_iff.1 hUboth_open y₀ hy₀_Uboth
  let U_in : Set PlaneCoord := Metric.ball y₀ (δ_y / 2)
  have hUin_open : IsOpen U_in := isOpen_ball
  have hy₀_Uin : y₀ ∈ U_in := Metric.mem_ball_self (half_pos hδ_y)
  have hUin_rc : IsChartRelCompact U_in U_both :=
    ⟨(isCompact_closedBall y₀ (δ_y / 2)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      closure_ball_subset_closedBall.trans
        ((Metric.closedBall_subset_ball (by linarith)).trans hball_Uboth)⟩
  -- 6. Pull back sourceCompCLM along e_ch onto U_in
  have hch_inv := hasSmoothChartInverse_of_partialHomeomorph e_ch hUboth_open
    (fun _ hy => hy.1.1.1) hech_symm_sm
  have hch_sm : ∀ r : ℕ, ContDiffOn ℝ r e_ch U_both := fun r =>
    (hech_sm.of_le (by exact_mod_cast (le_top : (r : ℕ∞) ≤ ⊤))).mono (fun _ hy => hy.1.1.1)
  have hch_maps : MapsTo e_ch U_both (M.H.core ic') := fun _ hy => hy.1.1.2
  obtain ⟨V'_ch, hV'_ch, hV'ch_rc, hch_cl_maps, T_ch, hT_ch⟩ :=
    ChartW.exists_pullbackCLM (k := k - 1) (p := ENNReal.ofReal p) (hp := hp)
      hUboth_open (M.H.isOpen ic') hUin_open hUin_rc e_ch hch_sm hch_maps hch_inv
  have hV'ch_sub : V'_ch ⊆ M.H.core ic' := subset_closure.trans hV'ch_rc.2
  let ξ_pb : Fin M.H.dim → M.U →L[ℝ] ChartW U_in hUin_open (k - 1) (ENNReal.ofReal p) hp :=
    fun j => T_ch.comp ((ChartW.restrictCLM hV'_ch hV'ch_sub).comp (sourceCompCLM M ic' j))
  have hξ_pb_rep : ∀ (j : Fin M.H.dim) (t : M.U), ∀ y ∈ U_in,
      rep hk (ξ_pb j t) y = M.H.source (M.ξ t) ic' j (e_ch y) := by
    intro j t y hy
    let u := ChartW.restrictCLM hV'_ch hV'ch_sub (sourceCompCLM M ic' j t)
    have hu_eq : ChartW.ofFun (hU := hV'_ch) (hp := hp) (rep hk u) (rep_isChartSobolev hk u) = u :=
      ext_rep hk (rep_ofFun hk (rep_continuousOn hk u) (rep_isChartSobolev hk u))
    have hcont : ContinuousOn (fun x => rep hk u (e_ch x)) U_in :=
      (rep_continuousOn hk u).comp
        (e_ch.continuousOn.mono ((subset_closure.trans hUin_rc.2).trans (fun _ h => h.1.1.1)))
        (fun x hx => hch_cl_maps (subset_closure hx))
    have hae : ((ξ_pb j t).val : PlaneCoord → ℝ) =ᵐ[volume.restrict U_in]
        fun x => rep hk u (e_ch x) := by
      change ((T_ch u).val : PlaneCoord → ℝ) =ᵐ[volume.restrict U_in] _
      conv_lhs => rw [← hu_eq]
      exact hT_ch (rep hk u) (rep_isChartSobolev hk u)
    rw [rep_eqOn hk (ξ_pb j t) hcont hae.symm hy]
    have hy_V' : e_ch y ∈ V'_ch := hch_cl_maps (subset_closure hy)
    dsimp only [u]
    rw [rep_restrictCLM hk hV'_ch hV'ch_sub _ hy_V', rep_sourceCompCLM M ic' j t (hV'ch_sub hy_V')]
  -- 7. Pull back HoloJet outputs along e_tr onto U_in
  have htr_inv := hasSmoothChartInverse_of_partialHomeomorph e_tr hUboth_open
    (fun _ hy => hy.1.2) hetr_symm_sm
  have htr_sm : ∀ r : ℕ, ContDiffOn ℝ r e_tr U_both := fun r =>
    (hetr_sm.of_le (by exact_mod_cast (le_top : (r : ℕ∞) ≤ ⊤))).mono (fun _ hy => hy.1.2)
  have htr_maps : MapsTo e_tr U_both (complexOfPlane ⁻¹' Metric.ball w₀ ρ) := fun _ hy => hy.2
  obtain ⟨V'_tr, hV'_tr, hV'tr_rc, htr_cl_maps, T_tr, hT_tr⟩ :=
    ChartW.exists_pullbackCLM (k := k - 1) (p := ENNReal.ofReal p) (hp := hp)
      hUboth_open (isOpen_ball.preimage complexOfPlaneCLM.continuous) hUin_open hUin_rc
      e_tr htr_sm htr_maps htr_inv
  have hholo_coord : ∀ d : Fin D_tot,
      ∃ (G : Fin 4 → M.U → ChartW U_in hUin_open (k - 1) (ENNReal.ofReal p) hp),
        (∀ s, ContDiffOn ℝ (max 1 l : ℕ) (G s) R₂) ∧
        ∀ t ∈ R₂, ∀ y ∈ U_in,
          rep hk (G 0 t) y = (ψ_loc (e_z ((M.H.coord ic).symm y), t) d).re ∧
          rep hk (G 1 t) y = (ψ_loc (e_z ((M.H.coord ic).symm y), t) d).im ∧
          rep hk (G 2 t) y = (deriv (fun w => ψ_loc (w, t) d) (e_z ((M.H.coord ic).symm y))).re ∧
          rep hk (G 3 t) y = (deriv (fun w => ψ_loc (w, t) d) (e_z ((M.H.coord ic).symm y))).im := by
    intro d
    have hf_sm_d : ContDiffOn ℝ (max 1 l : ℕ) (fun p : ℂ × M.U => ψ_loc p d)
        (Metric.ball w₀ (2 * ρ) ×ˢ R₂) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D_tot => ℂ) d).contDiff.comp_contDiffOn hψ_smooth
    have hf_holo_d : ∀ t ∈ R₂, DifferentiableOn ℂ (fun w => ψ_loc (w, t) d) (Metric.ball w₀ (2 * ρ)) :=
      fun t ht => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin D_tot => ℂ) d).differentiable.comp_differentiableOn (hψ_holo t ht)
    obtain ⟨⟨F_re, F_im, hFre_cd, hFim_cd, hF_rep⟩, ⟨DF_re, DF_im, hDFre_cd, hDFim_cd, hDF_rep⟩⟩ :=
      holo_chartW_contDiffOn hρ hR₂_open hf_sm_d hf_holo_d hV'_tr hV'tr_rc.1
        (fun x hx => hV'tr_rc.2 hx) hp hk
    let G : Fin 4 → M.U → ChartW U_in hUin_open (k - 1) (ENNReal.ofReal p) hp := fun s t =>
      match s with
      | 0 => T_tr (F_re t)
      | 1 => T_tr (F_im t)
      | 2 => T_tr (DF_re t)
      | 3 => T_tr (DF_im t)
    have hpb_rep : ∀ (u : ChartW V'_tr hV'_tr (k - 1) (ENNReal.ofReal p) hp) (y : PlaneCoord),
        y ∈ U_in → rep hk (T_tr u) y = rep hk u (e_tr y) := by
      intro u y hy
      have hu_eq : ChartW.ofFun (hU := hV'_tr) (hp := hp) (rep hk u) (rep_isChartSobolev hk u) = u :=
        ext_rep hk (rep_ofFun hk (rep_continuousOn hk u) (rep_isChartSobolev hk u))
      have hae : ((T_tr u).val : PlaneCoord → ℝ) =ᵐ[volume.restrict U_in]
          fun x => rep hk u (e_tr x) := by
        conv_lhs => rw [← hu_eq]
        exact hT_tr (rep hk u) (rep_isChartSobolev hk u)
      have hcont : ContinuousOn (fun x => rep hk u (e_tr x)) U_in :=
        (rep_continuousOn hk u).comp
          (e_tr.continuousOn.mono ((subset_closure.trans hUin_rc.2).trans (fun _ h => h.1.2)))
          (fun x hx => htr_cl_maps (subset_closure hx))
      exact rep_eqOn hk (T_tr u) hcont hae.symm hy
    have hce : ∀ y ∈ U_in, complexOfPlane (e_tr y) = e_z ((M.H.coord ic).symm y) := fun y _ =>
      complexOfPlane_planeOfComplex _
    refine ⟨G, fun s => ?_, fun t ht y hy => ?_⟩
    · fin_cases s
      · exact T_tr.contDiff.comp_contDiffOn hFre_cd
      · exact T_tr.contDiff.comp_contDiffOn hFim_cd
      · exact T_tr.contDiff.comp_contDiffOn hDFre_cd
      · exact T_tr.contDiff.comp_contDiffOn hDFim_cd
    · have hy_V' : e_tr y ∈ V'_tr := htr_cl_maps (subset_closure hy)
      refine ⟨?_, ?_, ?_, ?_⟩
      · change rep hk (T_tr (F_re t)) y = _
        rw [hpb_rep _ y hy, (hF_rep t ht _ hy_V').1, hce y hy]
      · change rep hk (T_tr (F_im t)) y = _
        rw [hpb_rep _ y hy, (hF_rep t ht _ hy_V').2, hce y hy]
      · change rep hk (T_tr (DF_re t)) y = _
        rw [hpb_rep _ y hy, (hDF_rep t ht _ hy_V').1, hce y hy]
      · change rep hk (T_tr (DF_im t)) y = _
        rw [hpb_rep _ y hy, (hDF_rep t ht _ hy_V').2, hce y hy]
  choose G_holo hG_cd hG_rep using hholo_coord
  -- 8. Define the smooth Nemytskii function Φ : (κ → ℝ) → ℝ
  let κ := Fin 2 ⊕ Fin M.H.dim ⊕ (Fin D_tot × Fin 4)
  let unpackY : (κ → ℝ) → PlaneCoord := fun x =>
    (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun a => x (Sum.inl a))
  let unpackXi : (κ → ℝ) → (Fin M.H.dim → ℝ) := fun x j => x (Sum.inr (Sum.inl j))
  let unpackQ : (κ → ℝ) → ET := fun x d =>
    ⟨x (Sum.inr (Sum.inr (d, 0))), x (Sum.inr (Sum.inr (d, 1)))⟩
  let unpackDQ : (κ → ℝ) → ET := fun x d =>
    ⟨x (Sum.inr (Sum.inr (d, 2))), x (Sum.inr (Sum.inr (d, 3)))⟩
  let vC_fn : PlaneCoord → ℂ := fun y =>
    fderiv ℝ (fun y' => e_z ((M.H.coord ic).symm y')) y (planeDir l_dir)
  let trivQ := trivializationAt ET (TangentSpace 𝓘(ℝ, ET) : Q.T → Type) (u_loc c₀)
  let trivX0 := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) x₀
  let trivIc := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) (M.H.center ic)
  let tbC_fn : (κ → ℝ) → TangentBundle 𝓘(ℝ, ET) (α i).C := fun x =>
    tangentMap 𝓘(ℝ, ET) 𝓘(ℝ, ET) u_loc.symm
      (trivQ.toPartialHomeomorph.symm
        (e_Q.symm (unpackQ x), fun d => unpackDQ x d * vC_fn (unpackY x)))
  let lp_fn : (κ → ℝ) → TangentBundle 𝓘(ℝ, V) X := fun x =>
    Coords.liftPoint M ic' (e_ch (unpackY x), unpackXi x)
  let exp_fn : (κ → ℝ) → X := fun x => c.exp (lp_fn x).1 (lp_fn x).2
  let lam_fn : (κ → ℝ) → TangentBundle 𝓘(ℝ, V) X := fun x => g_ext (tbC_fn x, exp_fn x)
  let w_fn : (κ → ℝ) → V := fun x => (trivX0 (lam_fn x)).2
  let trans_fn : (κ → ℝ) → TangentBundle 𝓘(ℝ, V) X := fun x =>
    ⟨(lp_fn x).1, c.transport (lp_fn x).1 (lp_fn x).2
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm ((chartAt V x₀) (exp_fn x)) (w_fn x))⟩
  let Φ : (κ → ℝ) → ℝ := fun x => M.H.frame (trivIc (trans_fn x)).2 j_dim
  -- Coordinate functions on U_in as ChartW elements
  have hy_sobolev : ∀ a : Fin 2, IsChartSobolev U_in (k - 1) (ENNReal.ofReal p) (fun y => y a) := by
    intro a
    have hcd : ContDiffOn ℝ ((k - 1 : ℕ) : WithTop ℕ∞) (fun y : PlaneCoord => y a) U_both :=
      (EuclideanSpace.proj a : PlaneCoord →L[ℝ] ℝ).contDiff.contDiffOn
    exact ⟨_, ChartW.hasChartWeakJet_of_contDiffOn hUin_open hUboth_open hUin_rc hcd⟩
  let coordW : Fin 2 → ChartW U_in hUin_open (k - 1) (ENNReal.ofReal p) hp := fun a =>
    ChartW.ofFun (hU := hUin_open) (hp := hp) (fun y => y a) (hy_sobolev a)
  let inputMap : M.U → (κ → ChartW U_in hUin_open (k - 1) (ENNReal.ofReal p) hp) := fun t idx =>
    match idx with
    | Sum.inl a => coordW a
    | Sum.inr (Sum.inl j) => ξ_pb j t
    | Sum.inr (Sum.inr (d, s)) => G_holo d s t
  have hinput_cd : ContDiffOn ℝ (max 1 l : ℕ) inputMap R₂ := by
    rw [contDiffOn_pi]
    rintro (a | (j | ⟨d, s⟩))
    · exact contDiffOn_const
    · exact (ξ_pb j).contDiff.contDiffOn
    · exact hG_cd d s
  -- Base point x_base := fun idx => rep hk (inputMap 0 idx) y₀
  let x_base : κ → ℝ := fun idx => rep hk (inputMap 0 idx) y₀
  have hbase_Y : unpackY x_base = y₀ := by
    ext a
    simp only [unpackY, x_base, inputMap, coordW, WithLp.equiv_symm_pi_apply]
    exact rep_ofFun hk (EuclideanSpace.proj a).continuous.continuousOn (hy_sobolev a) hy₀_Uin
  have hbase_Xi : unpackXi x_base = 0 := by
    funext j
    simp only [unpackXi, x_base, inputMap]
    rw [hξ_pb_rep j 0 y₀ hy₀_Uin, map_zero]
    exact Impl.components_zero M.H ic' j (e_ch y₀)
  have hbase_Q : unpackQ x_base = q₀ := by
    funext d
    apply Complex.ext
    · simp only [unpackQ, x_base, inputMap]
      rw [(hG_rep d 0 h0R₂ y₀ hy₀_Uin).1]
      simp [ψ_loc, q₀, c₀, z₀, e_z.left_inv (mem_chart_source ℂ z₀), hext.1]
    · simp only [unpackQ, x_base, inputMap]
      rw [(hG_rep d 0 h0R₂ y₀ hy₀_Uin).2.1]
      simp [ψ_loc, q₀, c₀, z₀, e_z.left_inv (mem_chart_source ℂ z₀), hext.1]
  have hbase_lp : lp_fn x_base = ⟨x₀, 0⟩ := by
    change Coords.liftPoint M ic' (e_ch (unpackY x_base), unpackXi x_base) = ⟨x₀, 0⟩
    rw [hbase_Y, hbase_Xi]
    change Coords.liftPoint M ic' (M.H.coord ic' z₀, 0) = ⟨x₀, 0⟩
    rw [Coords.liftPoint_zero M ic' hy₀'_core]
    change (⟨a.u (a.domain.curve.ν ((M.H.coord ic').symm (M.H.coord ic' z₀))), 0⟩ :
      TangentBundle 𝓘(ℝ, V) X) = ⟨x₀, 0⟩
    rw [(M.H.coord ic').left_inv hz₀_src']
  have hbase_exp : exp_fn x_base = x₀ := by
    change c.exp (lp_fn x_base).1 (lp_fn x_base).2 = x₀
    rw [hbase_lp]
    exact c.based x₀
  have hbase_tbC_proj : (tbC_fn x_base).proj = c₀ := by
    change u_loc.symm (trivQ.toPartialHomeomorph.symm (e_Q.symm (unpackQ x_base), _)).proj = c₀
    rw [hbase_Q, e_Q.left_inv (mem_chart_source ET (u_loc c₀))]
    have hmem : u_loc c₀ ∈ trivQ.baseSet := mem_chart_source ET (u_loc c₀)
    have hproj : (trivQ.toPartialHomeomorph.symm (u_loc c₀,
        fun d => unpackDQ x_base d * vC_fn (unpackY x_base))).proj = u_loc c₀ := by
      rw [← trivQ.mk_symm hmem]
    rw [hproj, u_loc.left_inv hc₀_uloc]
  -- Helper: identify `tbC_fn (fun idx => rep hk (inputMap t idx) y)` for any `t ∈ R₂`, `y ∈ U_in`
  have htbC_eq_gen : ∀ (t : M.U) (ht_R₂ : t ∈ R₂) (y : PlaneCoord) (hy_Uin : y ∈ U_in),
      let z : a.domain.curve.N := (M.H.coord ic).symm y
      tbC_fn (fun idx => rep hk (inputMap t idx) y) =
        ⟨φ t i (a.domain.curve.ν z),
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun z' : a.domain.curve.N => φ t i (a.domain.curve.ν z')) z
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l_dir))⟩ := by
    intro t ht_R₂ y hy_Uin
    let x_pt : κ → ℝ := fun idx => rep hk (inputMap t idx) y
    let z : a.domain.curve.N := (M.H.coord ic).symm y
    let w : ℂ := e_z z
    have hy_Uboth : y ∈ U_both := (subset_closure.trans hUin_rc.2) hy_Uin
    have hy_tgt : y ∈ (M.H.coord ic).target := hy_Uboth.1.1.1.1
    have hz_ez : z ∈ e_z.source := hy_Uboth.1.2.1.2
    have hw_ball : w ∈ Metric.ball w₀ ρ := by
      have h1 := hy_Uboth.2
      change complexOfPlane (planeOfComplex (e_z z)) ∈ Metric.ball w₀ ρ at h1
      rwa [complexOfPlane_planeOfComplex] at h1
    have hw_2ρ : w ∈ Metric.ball w₀ (2 * ρ) := Metric.ball_subset_ball (by linarith) hw_ball
    have hq_src : u_loc (φ t i (a.domain.curve.ν z)) ∈ e_Q.source := by
      have h1 := (hUwR₂ (mk_mem_prod (h2ρ_Uw hw_2ρ) ht_R₂)).2
      simpa [w, e_z.left_inv hz_ez] using h1
    have hc_uloc : φ t i (a.domain.curve.ν z) ∈ u_loc.source := hR₁_uloc t (hR₂R₁ ht_R₂) z
    have hx_Y : unpackY x_pt = y := by
      ext a
      simp only [unpackY, x_pt, inputMap, coordW, WithLp.equiv_symm_pi_apply]
      exact rep_ofFun hk (EuclideanSpace.proj a).continuous.continuousOn (hy_sobolev a) hy_Uin
    have hx_Q : unpackQ x_pt = ψ_loc (w, t) := by
      funext d
      apply Complex.ext
      · simp only [unpackQ, x_pt, inputMap]
        exact (hG_rep d t ht_R₂ y hy_Uin).1
      · simp only [unpackQ, x_pt, inputMap]
        exact (hG_rep d t ht_R₂ y hy_Uin).2.1
    have hx_DQ : unpackDQ x_pt = fun d => deriv (fun w' => ψ_loc (w', t) d) w := by
      funext d
      apply Complex.ext
      · simp only [unpackDQ, x_pt, inputMap]
        exact (hG_rep d t ht_R₂ y hy_Uin).2.2.1
      · simp only [unpackDQ, x_pt, inputMap]
        exact (hG_rep d t ht_R₂ y hy_Uin).2.2.2
    have hψ_w : e_Q.symm (ψ_loc (w, t)) = u_loc (φ t i (a.domain.curve.ν z)) := by
      change e_Q.symm (e_Q (u_loc (φ t i (a.domain.curve.ν (e_z.symm (e_z z)))))) = _
      rw [e_z.left_inv hz_ez, e_Q.left_inv hq_src]
    have hv_pi : (fun d => unpackDQ x_pt d * vC_fn (unpackY x_pt)) =
        fderiv ℝ (fun w' => ψ_loc (w', t)) w (vC_fn y) := by
      rw [hx_Y, hx_DQ]
      have hdiff_ψ : DifferentiableAt ℂ (fun w' => ψ_loc (w', t)) w :=
        (hψ_holo t ht_R₂ w hw_2ρ).differentiableAt (isOpen_ball.mem_nhds hw_2ρ)
      have hfd_eq : fderiv ℝ (fun w' => ψ_loc (w', t)) w =
          (fderiv ℂ (fun w' => ψ_loc (w', t)) w).restrictScalars ℝ :=
        (hdiff_ψ.hasFDerivAt.restrictScalars ℝ).fderiv
      rw [hfd_eq]
      funext d
      have hd_diff : DifferentiableAt ℂ (fun w' => ψ_loc (w', t) d) w :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin D_tot => ℂ) d).differentiableAt.comp w hdiff_ψ
      have h1 : fderiv ℂ (fun w' => ψ_loc (w', t)) w (vC_fn y) d =
          fderiv ℂ (fun w' => ψ_loc (w', t) d) w (vC_fn y) := by
        have hcomp := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin D_tot => ℂ) d).hasFDerivAt.comp
          w hdiff_ψ.hasFDerivAt
        exact (congrArg (fun L => L (vC_fn y)) hcomp.fderiv).symm
      change _ = fderiv ℂ (fun w' => ψ_loc (w', t)) w (vC_fn y) d
      rw [h1]
      have h2 : fderiv ℂ (fun w' => ψ_loc (w', t) d) w (vC_fn y) =
          deriv (fun w' => ψ_loc (w', t) d) w * vC_fn y := by
        rw [hd_diff.hasDerivAt.hasFDerivAt.fderiv]
        simp [ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_comm]
      exact h2.symm
    have hmd_coord : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y :=
      ((M.H.inv ic).mdifferentiableOn (by simp)).mdifferentiableAt
        ((M.H.coord ic).open_target.mem_nhds hy_tgt)
    have hmd_ez : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e_z z :=
      (contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞) |>.mdifferentiableOn (by simp)).mdifferentiableAt
        (e_z.open_source.mem_nhds hz_ez)
    have hmd_ez_symm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e_z.symm w :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) |>.mdifferentiableOn (by simp)).mdifferentiableAt
        (e_z.open_target.mem_nhds (e_z.map_source hz_ez))
    have hmd_phi : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ET)
        (fun z' : a.domain.curve.N => φ t i (a.domain.curve.ν z')) z :=
      (movingIdentification_contMDiff_comp ((hext.2 i).2 t (hR₂R ht_R₂))).mdifferentiableAt (by simp)
    have hmd_uloc : MDifferentiableAt 𝓘(ℝ, ET) 𝓘(ℝ, ET) u_loc (φ t i (a.domain.curve.ν z)) :=
      (hu_sm.mdifferentiableOn (by simp)).mdifferentiableAt (u_loc.open_source.mem_nhds hc_uloc)
    have hmd_uloc_symm : MDifferentiableAt 𝓘(ℝ, ET) 𝓘(ℝ, ET) u_loc.symm
        (u_loc (φ t i (a.domain.curve.ν z))) :=
      (hu_symm_sm.mdifferentiableOn (by simp)).mdifferentiableAt
        (u_loc.open_target.mem_nhds (u_loc.map_source hc_uloc))
    have hmd_eQ : MDifferentiableAt 𝓘(ℝ, ET) 𝓘(ℝ, ET) e_Q (u_loc (φ t i (a.domain.curve.ν z))) :=
      (contMDiffOn_chart (I := 𝓘(ℝ, ET)) (n := ∞) |>.mdifferentiableOn (by simp)).mdifferentiableAt
        (e_Q.open_source.mem_nhds hq_src)
    have hvC_eq : vC_fn y = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e_z z
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l_dir)) := by
      unfold vC_fn
      rw [← mfderiv_eq_fderiv]
      exact congrArg (fun L => L (planeDir l_dir))
        (mfderiv_comp (I := 𝓘(ℝ, PlaneCoord)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) y hmd_ez hmd_coord)
    have hfd_ψ : fderiv ℝ (fun w' => ψ_loc (w', t)) w (vC_fn y) =
        mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ET) e_Q (u_loc (φ t i (a.domain.curve.ν z)))
          (mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ET) u_loc (φ t i (a.domain.curve.ν z))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun z' => φ t i (a.domain.curve.ν z')) z
              (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l_dir)))) := by
      rw [← mfderiv_eq_fderiv, hvC_eq]
      have hcomp1 := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ET)) (I'' := 𝓘(ℝ, ET)) w
        (g := e_Q) (f := fun w' => u_loc (φ t i (a.domain.curve.ν (e_z.symm w'))))
        (by simpa [w, e_z.left_inv hz_ez] using hmd_eQ)
        (by
          have h1 := hmd_uloc.comp z hmd_phi
          have h2 := (by simpa [w, e_z.left_inv hz_ez] using h1 :
            MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ET)
              (fun z' => u_loc (φ t i (a.domain.curve.ν z'))) (e_z.symm w))
          exact h2.comp w hmd_ez_symm)
      have hcomp2 := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ET)) w
        (g := fun z' => u_loc (φ t i (a.domain.curve.ν z'))) (f := e_z.symm)
        (by simpa [w, e_z.left_inv hz_ez] using hmd_uloc.comp z hmd_phi) hmd_ez_symm
      have hcomp3 := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ET)) (I'' := 𝓘(ℝ, ET)) z
        (g := u_loc) (f := fun z' => φ t i (a.domain.curve.ν z')) hmd_uloc hmd_phi
      have hinv_ez : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e_z.symm : ℂ → a.domain.curve.N) (e_z z)).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e_z : a.domain.curve.N → ℂ) z) = ContinuousLinearMap.id ℝ _ := by
        have hc : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((e_z.symm : ℂ → a.domain.curve.N) ∘ (e_z : a.domain.curve.N → ℂ)) z =
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e_z.symm : ℂ → a.domain.curve.N) (e_z z)).comp
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e_z : a.domain.curve.N → ℂ) z) :=
          mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) z hmd_ez_symm hmd_ez
        have hloc : ((e_z.symm : ℂ → a.domain.curve.N) ∘ (e_z : a.domain.curve.N → ℂ)) =ᶠ[𝓝 z] id :=
          Filter.eventually_of_mem (e_z.open_source.mem_nhds hz_ez) fun z' hz' => e_z.left_inv hz'
        rw [← hc, hloc.mfderiv_eq, mfderiv_id]
      change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET)
        (e_Q ∘ (fun w' => u_loc (φ t i (a.domain.curve.ν (e_z.symm w'))))) w) _ = _
      rw [hcomp1]
      change (mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ET) e_Q (u_loc (φ t i (a.domain.curve.ν (e_z.symm w)))))
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) ((fun z' => u_loc (φ t i (a.domain.curve.ν z'))) ∘ e_z.symm) w) _) = _
      rw [hcomp2]
      dsimp only [w]
      rw [e_z.left_inv hz_ez]
      have hcancel : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e_z.symm : ℂ → a.domain.curve.N) (e_z z))
          ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e_z : a.domain.curve.N → ℂ) z)
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l_dir))) =
          mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l_dir) := by
        have := congrArg (fun L => L (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l_dir)))
          hinv_ez
        simpa using this
      show (mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ET) e_Q (u_loc (φ t i (a.domain.curve.ν z))))
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun z' => u_loc (φ t i (a.domain.curve.ν z'))) z)
          ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e_z.symm : ℂ → a.domain.curve.N) (e_z z))
            ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e_z : a.domain.curve.N → ℂ) z)
              (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l_dir))))) = _
      rw [hcancel]
      change (mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ET) e_Q (u_loc (φ t i (a.domain.curve.ν z))))
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (u_loc ∘ (fun z' => φ t i (a.domain.curve.ν z'))) z) _) = _
      rw [hcomp3]
      rfl
    have htriv_eq : trivQ.toPartialHomeomorph.symm
        (e_Q.symm (unpackQ x_pt), fun d => unpackDQ x_pt d * vC_fn (unpackY x_pt)) =
        ⟨u_loc (φ t i (a.domain.curve.ν z)),
          mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ET) u_loc (φ t i (a.domain.curve.ν z))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun z' => φ t i (a.domain.curve.ν z')) z
              (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l_dir)))⟩ := by
      rw [hx_Q, hψ_w, hv_pi, hfd_ψ]
      let v_q : TangentSpace 𝓘(ℝ, ET) (u_loc (φ t i (a.domain.curve.ν z))) :=
        mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ET) u_loc (φ t i (a.domain.curve.ν z))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun z' => φ t i (a.domain.curve.ν z')) z
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l_dir)))
      have hsrc_triv : (⟨u_loc (φ t i (a.domain.curve.ν z)), v_q⟩ :
          TangentBundle 𝓘(ℝ, ET) Q.T) ∈ trivQ.source :=
        trivQ.mem_source.2 hq_src
      have hpair : (u_loc (φ t i (a.domain.curve.ν z)),
          mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ET) e_Q (u_loc (φ t i (a.domain.curve.ν z))) v_q) =
          trivQ ⟨u_loc (φ t i (a.domain.curve.ν z)), v_q⟩ := by
        ext
        · exact (trivQ.coe_fst hsrc_triv).symm
        · have hbase : u_loc (φ t i (a.domain.curve.ν z)) ∈ trivQ.baseSet := hq_src
          have hmf : mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ET) e_Q (u_loc (φ t i (a.domain.curve.ν z))) =
              trivQ.continuousLinearMapAt ℝ (u_loc (φ t i (a.domain.curve.ν z))) := by
            rw [mfderiv_chartAt_eq_tangentCoordChange hq_src]
            exact (TangentBundle.trivializationAt_continuousLinearMapAt hbase).symm
          rw [hmf]
          exact congrFun (trivQ.coe_linearMapAt_of_mem (R := ℝ) hbase) v_q
      rw [hpair]
      exact trivQ.left_inv hsrc_triv
    change tangentMap 𝓘(ℝ, ET) 𝓘(ℝ, ET) u_loc.symm _ = _
    rw [htriv_eq]
    have hinv_u : (mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ET) u_loc.symm (u_loc (φ t i (a.domain.curve.ν z)))).comp
        (mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ET) u_loc (φ t i (a.domain.curve.ν z))) = ContinuousLinearMap.id ℝ _ := by
      have hc := mfderiv_comp (I := 𝓘(ℝ, ET)) (I' := 𝓘(ℝ, ET)) (I'' := 𝓘(ℝ, ET))
        (φ t i (a.domain.curve.ν z)) hmd_uloc_symm hmd_uloc
      have hloc : (u_loc.symm ∘ u_loc) =ᶠ[𝓝 (φ t i (a.domain.curve.ν z))] id :=
        Filter.eventually_of_mem (u_loc.open_source.mem_nhds hc_uloc) fun c' hc' => u_loc.left_inv hc'
      rw [← hc, hloc.mfderiv_eq, mfderiv_id]
    have hcancel : (mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ET) u_loc.symm (u_loc (φ t i (a.domain.curve.ν z))))
        ((mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ET) u_loc (φ t i (a.domain.curve.ν z)))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun z' => φ t i (a.domain.curve.ν z')) z
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l_dir)))) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun z' => φ t i (a.domain.curve.ν z')) z
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l_dir)) := by
      have := congrArg (fun L => L
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun z' => φ t i (a.domain.curve.ν z')) z
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l_dir)))) hinv_u
      simpa using this
    exact Bundle.TotalSpace.ext (u_loc.left_inv hc_uloc) (heq_of_eq hcancel)
  -- 9. Smoothness of Φ at x_base → ContDiffOn ℝ M_ord Φ Ω on an open Ω ∋ x_base
  have hΦ_at : ContMDiffAt 𝓘(ℝ, κ → ℝ) 𝓘(ℝ, ℝ) ∞ Φ x_base := by
    have hY_sm : ContMDiffAt 𝓘(ℝ, κ → ℝ) 𝓘(ℝ, PlaneCoord) ∞ unpackY x_base := by
      have hlin : ContDiff ℝ ∞ unpackY :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp
          (contDiff_pi.2 fun a => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) (Sum.inl a)).contDiff)
      exact hlin.contMDiff.contMDiffAt
    have hXi_sm : ContMDiffAt 𝓘(ℝ, κ → ℝ) 𝓘(ℝ, Fin M.H.dim → ℝ) ∞ unpackXi x_base := by
      have h1 : ContDiff ℝ ∞ unpackXi :=
        contDiff_pi.2 fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) (Sum.inr (Sum.inl j))).contDiff
      exact h1.contMDiff.contMDiffAt
    have hQ_sm : ContMDiffAt 𝓘(ℝ, κ → ℝ) 𝓘(ℝ, ET) ∞ unpackQ x_base := by
      have h1 : ContDiff ℝ ∞ unpackQ := contDiff_pi.2 fun d => by
        have hre : ContDiff ℝ ∞ (fun x : κ → ℝ => x (Sum.inr (Sum.inr (d, 0)))) :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) (Sum.inr (Sum.inr (d, 0)))).contDiff
        have him : ContDiff ℝ ∞ (fun x : κ → ℝ => x (Sum.inr (Sum.inr (d, 1)))) :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) (Sum.inr (Sum.inr (d, 1)))).contDiff
        have heq : (fun x : κ → ℝ => unpackQ x d) = fun x =>
            Complex.ofRealCLM (x (Sum.inr (Sum.inr (d, 0)))) +
              Complex.ofRealCLM (x (Sum.inr (Sum.inr (d, 1)))) * Complex.I := by
          funext x; apply Complex.ext <;> simp [unpackQ]
        rw [heq]
        exact (Complex.ofRealCLM.contDiff.comp hre).add
          ((Complex.ofRealCLM.contDiff.comp him).mul contDiff_const)
      exact h1.contMDiff.contMDiffAt
    have hDQ_sm : ContMDiffAt 𝓘(ℝ, κ → ℝ) 𝓘(ℝ, ET) ∞ unpackDQ x_base := by
      have h1 : ContDiff ℝ ∞ unpackDQ := contDiff_pi.2 fun d => by
        have hre : ContDiff ℝ ∞ (fun x : κ → ℝ => x (Sum.inr (Sum.inr (d, 2)))) :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) (Sum.inr (Sum.inr (d, 2)))).contDiff
        have him : ContDiff ℝ ∞ (fun x : κ → ℝ => x (Sum.inr (Sum.inr (d, 3)))) :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) (Sum.inr (Sum.inr (d, 3)))).contDiff
        have heq : (fun x : κ → ℝ => unpackDQ x d) = fun x =>
            Complex.ofRealCLM (x (Sum.inr (Sum.inr (d, 2)))) +
              Complex.ofRealCLM (x (Sum.inr (Sum.inr (d, 3)))) * Complex.I := by
          funext x; apply Complex.ext <;> simp [unpackDQ]
        rw [heq]
        exact (Complex.ofRealCLM.contDiff.comp hre).add
          ((Complex.ofRealCLM.contDiff.comp him).mul contDiff_const)
      exact h1.contMDiff.contMDiffAt
    have hvC_sm : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ vC_fn y₀ := by
      have hcd : ContDiffOn ℝ ∞ (fun y' : PlaneCoord => e_z ((M.H.coord ic).symm y')) e_tr.source := by
        rw [← contMDiffOn_iff_contDiffOn]
        exact (contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞)).comp
          ((M.H.inv ic).mono (fun _ hy => hy.1.1)) (fun _ hy => hy.1.2)
      have hfd : ContDiffAt ℝ ∞ vC_fn y₀ :=
        ((hcd.contDiffAt (e_tr.open_source.mem_nhds hy₀_etr)).fderiv_right (by simp)).clm_apply
          contDiffAt_const
      exact hfd.contMDiffAt
    have hvQ_sm : ContMDiffAt 𝓘(ℝ, κ → ℝ) 𝓘(ℝ, ET) ∞
        (fun x => fun d => unpackDQ x d * vC_fn (unpackY x)) x_base := by
      have hvC_x : ContMDiffAt 𝓘(ℝ, κ → ℝ) 𝓘(ℝ, ℂ) ∞ (fun x => vC_fn (unpackY x)) x_base :=
        (by rwa [hbase_Y] : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ vC_fn (unpackY x_base)).comp
          x_base hY_sm
      rw [contMDiffAt_iff_contDiffAt] at hDQ_sm hvC_x ⊢
      exact contDiffAt_pi.2 fun d =>
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D_tot => ℂ) d).contDiff.contDiffAt.comp
          x_base hDQ_sm).mul hvC_x
    have hq_sm : ContMDiffAt 𝓘(ℝ, κ → ℝ) 𝓘(ℝ, ET) ∞ (fun x => e_Q.symm (unpackQ x)) x_base := by
      have h1 : ContMDiffAt 𝓘(ℝ, ET) 𝓘(ℝ, ET) ∞ e_Q.symm (unpackQ x_base) := by
        rw [hbase_Q]
        exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, ET)) (n := ∞)).contMDiffAt
          (e_Q.open_target.mem_nhds (mem_chart_target ET (u_loc c₀)))
      exact h1.comp x_base hQ_sm
    have htbQ_sm : ContMDiffAt 𝓘(ℝ, κ → ℝ) 𝓘(ℝ, ET).tangent ∞
        (fun x => trivQ.toPartialHomeomorph.symm
          (e_Q.symm (unpackQ x), fun d => unpackDQ x d * vC_fn (unpackY x))) x_base := by
      have hmem : (e_Q.symm (unpackQ x_base), fun d => unpackDQ x_base d * vC_fn (unpackY x_base)) ∈
          trivQ.target := by
        rw [trivQ.mem_target, hbase_Q, e_Q.left_inv (mem_chart_source ET (u_loc c₀))]
        exact mem_chart_source ET (u_loc c₀)
      exact (Trivialization.contMDiffOn_symm (IB := 𝓘(ℝ, ET)) (n := ∞) trivQ).contMDiffAt
        (trivQ.open_target.mem_nhds hmem) |>.comp x_base (hq_sm.prod_mk hvQ_sm)
    have htbC_sm : ContMDiffAt 𝓘(ℝ, κ → ℝ) 𝓘(ℝ, ET).tangent ∞ tbC_fn x_base := by
      have htm : ContMDiffOn 𝓘(ℝ, ET).tangent 𝓘(ℝ, ET).tangent ∞
          (tangentMap 𝓘(ℝ, ET) 𝓘(ℝ, ET) u_loc.symm)
          (Bundle.TotalSpace.proj ⁻¹' u_loc.target) := by
        have h1 := hu_symm_sm.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
          u_loc.open_target.uniqueMDiffOn
        refine h1.congr fun p hp => ?_
        change (⟨u_loc.symm p.proj, mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ET) u_loc.symm p.proj p.snd⟩ :
            TangentBundle 𝓘(ℝ, ET) (α i).C) =
          ⟨u_loc.symm p.proj, mfderivWithin 𝓘(ℝ, ET) 𝓘(ℝ, ET) u_loc.symm u_loc.target p.proj p.snd⟩
        rw [mfderivWithin_eq_mfderiv (u_loc.open_target.uniqueMDiffOn _ hp)
          ((hu_symm_sm.contMDiffAt (u_loc.open_target.mem_nhds hp)).mdifferentiableAt (by simp))]
      have hmem : (trivQ.toPartialHomeomorph.symm
          (e_Q.symm (unpackQ x_base), fun d => unpackDQ x_base d * vC_fn (unpackY x_base))) ∈
          Bundle.TotalSpace.proj ⁻¹' u_loc.target := by
        change (trivQ.toPartialHomeomorph.symm (e_Q.symm (unpackQ x_base), _)).proj ∈ u_loc.target
        rw [hbase_Q, e_Q.left_inv (mem_chart_source ET (u_loc c₀))]
        have hmemQ : u_loc c₀ ∈ trivQ.baseSet := mem_chart_source ET (u_loc c₀)
        rw [← trivQ.mk_symm hmemQ]
        exact u_loc.map_source hc₀_uloc
      exact (htm.contMDiffAt ((u_loc.open_target.preimage
        (FiberBundle.continuous_proj ET (TangentSpace 𝓘(ℝ, ET) : Q.T → Type))).mem_nhds hmem)).comp
        x_base htbQ_sm
    have hlp_sm : ContMDiffAt 𝓘(ℝ, κ → ℝ) 𝓘(ℝ, V).tangent ∞ lp_fn x_base := by
      have hech_at : ContMDiffAt 𝓘(ℝ, κ → ℝ) 𝓘(ℝ, PlaneCoord) ∞
          (fun x => e_ch (unpackY x)) x_base := by
        have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) ∞ e_ch (unpackY x_base) := by
          rw [hbase_Y]
          exact (hech_sm.contDiffAt (e_ch.open_source.mem_nhds hy₀_ech)).contMDiffAt
        exact h1.comp x_base hY_sm
      have hpair : ContMDiffAt 𝓘(ℝ, κ → ℝ) 𝓘(ℝ, PlaneCoord × (Fin M.H.dim → ℝ)) ∞
          (fun x => (e_ch (unpackY x), unpackXi x)) x_base :=
        contMDiffAt_iff_contDiffAt.2
          ((contMDiffAt_iff_contDiffAt.1 hech_at).prod (contMDiffAt_iff_contDiffAt.1 hXi_sm))
      have hmem : (e_ch (unpackY x_base), unpackXi x_base) ∈ M.H.core ic' ×ˢ Set.univ := by
        refine ⟨?_, trivial⟩
        rw [hbase_Y]
        exact hy₀'_core
      exact ContMDiffAt.comp (g := Coords.liftPoint M ic')
        (f := fun x => (e_ch (unpackY x), unpackXi x)) x_base
        ((Coords.contMDiffOn_liftPoint M ic').contMDiffAt
          (((M.H.isOpen ic').prod isOpen_univ).mem_nhds hmem)) hpair
    have hexp_sm : ContMDiffAt 𝓘(ℝ, κ → ℝ) 𝓘(ℝ, V) ∞ exp_fn x_base := by
      have hmem : lp_fn x_base ∈ O := by rw [hbase_lp]; exact hO_zero x₀
      exact (hexp.contMDiffAt (hO_open.mem_nhds hmem)).comp x_base hlp_sm
    have hlam_sm : ContMDiffAt 𝓘(ℝ, κ → ℝ) 𝓘(ℝ, V).tangent ∞ lam_fn x_base := by
      have hmem : (tbC_fn x_base, exp_fn x_base) ∈ (Bundle.TotalSpace.proj ⁻¹' U_c) ×ˢ Set.univ :=
        ⟨by change (tbC_fn x_base).proj ∈ U_c; rw [hbase_tbC_proj]; exact hc₀_Uc, trivial⟩
      exact (hg_cd.contMDiffAt (((hU_open.preimage
        (FiberBundle.continuous_proj ET (TangentSpace 𝓘(ℝ, ET) : (α i).C → Type))).prod
        isOpen_univ).mem_nhds hmem)).comp x_base (htbC_sm.prod_mk hexp_sm)
    have hw_sm : ContMDiffAt 𝓘(ℝ, κ → ℝ) 𝓘(ℝ, V) ∞ w_fn x_base := by
      have hproj_lam : (lam_fn x_base).proj = x₀ := by
        have htb0 := htbC_eq_gen 0 h0R₂ y₀ hy₀_Uin
        have hv0 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET)
            (fun z' : a.domain.curve.N => φ 0 i (a.domain.curve.ν z')) z₀
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y₀ (planeDir l_dir)) ∈
            P.vertical (φ 0 i (a.domain.curve.ν z₀)) :=
          movingIdentification_deriv_mem_vertical ((hext.2 i).2 0 h0R) z₀ _
        have hc0_Uc : φ 0 i (a.domain.curve.ν z₀) ∈ U_c := by simpa [hext.1] using hc₀_Uc
        have hlam0 : lam_fn x_base =
            ⟨x₀, (α i).lam e (P.atRegular _ (hU_reg hc0_Uc)) x₀ ⟨_, hv0⟩⟩ := by
          change g_ext (tbC_fn x_base, exp_fn x_base) = _
          rw [htb0, hbase_exp]
          exact hg_eq _ hc0_Uc _ hv0 x₀
        rw [hlam0]
      have hmem : lam_fn x_base ∈ trivX0.source := by
        rw [trivX0.mem_source, hproj_lam]
        exact mem_chart_source V x₀
      have htr := (Trivialization.contMDiffOn (IB := 𝓘(ℝ, V)) (n := ∞) trivX0).contMDiffAt
        (trivX0.open_source.mem_nhds hmem)
      exact contMDiff_snd.contMDiffAt.comp _ (htr.comp x_base hlam_sm)
    have htrans_sm : ContMDiffAt 𝓘(ℝ, κ → ℝ) 𝓘(ℝ, V).tangent ∞ trans_fn x_base := by
      have hst := c.smoothTransport x₀ (w_fn x_base)
      have hbase_pair : (lp_fn x_base, w_fn x_base) = (⟨x₀, 0⟩, w_fn x_base) := by
        rw [hbase_lp]
      rw [← hbase_pair] at hst
      exact hst.comp x_base (hlp_sm.prod_mk hw_sm)
    have htrivIc_sm : ContMDiffAt 𝓘(ℝ, κ → ℝ) 𝓘(ℝ, V) ∞ (fun x => (trivIc (trans_fn x)).2) x_base := by
      have hmem : trans_fn x_base ∈ trivIc.source := by
        rw [trivIc.mem_source]
        change (lp_fn x_base).1 ∈ (chartAt V (M.H.center ic)).source
        rw [hbase_lp]
        exact M.H.fits ic y₀ hy₀
      have htr := (Trivialization.contMDiffOn (IB := 𝓘(ℝ, V)) (n := ∞) trivIc).contMDiffAt
        (trivIc.open_source.mem_nhds hmem)
      exact contMDiff_snd.contMDiffAt.comp _ (htr.comp x_base htrans_sm)
    have hframe_sm : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (fun v : V => M.H.frame v j_dim)
        (trivIc (trans_fn x_base)).2 :=
      ((ContinuousLinearMap.proj (R := ℝ) j_dim).comp M.H.frame.toContinuousLinearMap).contDiff.contMDiff.contMDiffAt
    exact hframe_sm.comp x_base htrivIc_sm
  -- Extract open Ω ∋ x_base where Φ is ContDiffOn ℝ (max 1 l + (k - 1) + 2)
  have hΦ_cd_at : ContDiffAt ℝ ∞ Φ x_base := contMDiffAt_iff_contDiffAt.1 hΦ_at
  obtain ⟨Ω₀, hΩ₀_nhds, hΦ_Ω₀⟩ :=
    hΦ_cd_at.contDiffOn (m := ((max 1 l + (k - 1) + 2 : ℕ) : WithTop ℕ∞))
      (WithTop.coe_le_coe.2 le_top)
      (fun h => by
        have h' : ((max 1 l + (k - 1) + 2 : ℕ) : ℕ∞) = ⊤ :=
          WithTop.coe_injective (by simpa [WithTop.coe_natCast] using h)
        exact absurd h' (ENat.coe_ne_top _))
  obtain ⟨Ω, hΩ_sub, hΩ_open, hxbase_Ω⟩ := _root_.mem_nhds_iff.1 hΩ₀_nhds
  have hΦ_Ω : ContDiffOn ℝ ((max 1 l + (k - 1) + 2 : ℕ) : WithTop ℕ∞) Φ Ω :=
    hΦ_Ω₀.mono hΩ_sub
  -- 10. Choose W_y ⊂⊂ U_mid ⊂⊂ U_in around y₀ and R₀ ⊆ R₂ around 0 so inputMap t ∈ valSet U_mid Ω
  have hcont_in0 : ContinuousOn (fun y => fun idx => rep hk (inputMap 0 idx) y) U_in :=
    continuousOn_pi.2 fun idx => rep_continuousOn hk (inputMap 0 idx)
  have hpre_Ω : IsOpen (U_in ∩ (fun y => fun idx => rep hk (inputMap 0 idx) y) ⁻¹' Ω) :=
    hcont_in0.isOpen_inter_preimage hUin_open hΩ_open
  obtain ⟨ε_m, hε_m, hball_Ω⟩ := Metric.isOpen_iff.1 hpre_Ω y₀ ⟨hy₀_Uin, hxbase_Ω⟩
  let U_mid : Set PlaneCoord := Metric.ball y₀ (ε_m / 2)
  let W_y : Set PlaneCoord := Metric.ball y₀ (ε_m / 4)
  have hUmid_open : IsOpen U_mid := isOpen_ball
  have hWy_open : IsOpen W_y := isOpen_ball
  have hy₀_Wy : y₀ ∈ W_y := Metric.mem_ball_self (by positivity)
  have hUmid_rc : IsChartRelCompact U_mid U_in :=
    ⟨(isCompact_closedBall y₀ (ε_m / 2)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      closure_ball_subset_closedBall.trans
        ((Metric.closedBall_subset_ball (by linarith)).trans (hball_Ω.trans inter_subset_left))⟩
  have hWy_rc : IsChartRelCompact W_y U_mid :=
    ⟨(isCompact_closedBall y₀ (ε_m / 4)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith))⟩
  have h0_valSet : inputMap 0 ∈ valSet (U := U_in) (hU := hUin_open) (hp := hp) hk U_mid Ω := by
    intro y hy
    have hy' : y ∈ Metric.ball y₀ ε_m :=
      Metric.closedBall_subset_ball (by linarith) (closure_ball_subset_closedBall hy)
    exact (hball_Ω hy').2
  have hval_open : IsOpen (valSet (U := U_in) (hU := hUin_open) (hp := hp) hk U_mid Ω) :=
    isOpen_valSet hk hUmid_open hUmid_rc hΩ_open
  -- Open R_val ⊆ R₂ where inputMap t ∈ valSet U_mid Ω
  let R_val : Set M.U := R₂ ∩ inputMap ⁻¹' valSet (U := U_in) (hU := hUin_open) (hp := hp) hk U_mid Ω
  have hRval_open : IsOpen R_val :=
    hinput_cd.continuousOn.isOpen_inter_preimage hR₂_open hval_open
  have h0Rval : (0 : M.U) ∈ R_val := ⟨h0R₂, h0_valSet⟩
  have hcont_phi_U : ContinuousOn
      (fun q : PlaneCoord × M.U => φ q.2 i (a.domain.curve.ν ((M.H.coord ic).symm q.1)))
      (W_y ×ˢ R_val) := by
    have h1 : ContinuousOn (fun y : PlaneCoord => a.domain.curve.ν ((M.H.coord ic).symm y)) W_y :=
      a.domain.curve.isQuotientMap.continuous.comp_continuousOn
        ((M.H.coord ic).continuousOn_symm.mono
          (((subset_closure.trans hWy_rc.2).trans (subset_closure.trans hUmid_rc.2)).trans
            ((subset_closure.trans hUin_rc.2).trans (fun _ h => h.1.1.1.1))))
    exact (hext.2 i).1.comp
      ((h1.comp continuousOn_fst fun _ h => h.1).prod continuousOn_snd)
      (fun _ h => ⟨mem_univ _, hR₂R h.2.1⟩)
  have hpre_Uc : IsOpen ((W_y ×ˢ R_val) ∩
      (fun q : PlaneCoord × M.U => φ q.2 i (a.domain.curve.ν ((M.H.coord ic).symm q.1))) ⁻¹' U_c) :=
    hcont_phi_U.isOpen_inter_preimage (hWy_open.prod hRval_open) hU_open
  have hcont_in_pair : ContinuousOn
      (fun q : PlaneCoord × M.U => fun idx => rep hk (inputMap q.2 idx) q.1) (W_y ×ˢ R_val) := by
    rw [continuousOn_pi]
    intro idx
    obtain ⟨C_s, hCs, hsup⟩ := exists_sup_bound (U := U_in) (hU := hUin_open) (hp := hp) hk hWy_open
      ⟨hWy_rc.1, hWy_rc.2.trans (subset_closure.trans hUmid_rc.2)⟩
    have hcont_t : ContinuousOn (fun t => inputMap t idx) R_val :=
      (continuousOn_pi.1 (hinput_cd.continuousOn.mono inter_subset_left)) idx
    intro ⟨y₁, t₁⟩ h1
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hcont_y : ContinuousAt (fun y => rep hk (inputMap t₁ idx) y) y₁ :=
      ((rep_continuousOn hk (inputMap t₁ idx)).continuousWithinAt
        ((subset_closure.trans hWy_rc.2).trans (subset_closure.trans hUmid_rc.2) h1.1)).continuousAt
        (hUin_open.mem_nhds ((subset_closure.trans hWy_rc.2).trans (subset_closure.trans hUmid_rc.2) h1.1))
    obtain ⟨δ₁, hδ₁, hdy⟩ := Metric.continuousAt_iff.1 hcont_y (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hdt⟩ := Metric.continuousWithinAt_iff.1 (hcont_t t₁ h1.2)
      (ε / (2 * C_s)) (div_pos hε (by positivity))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨y₂, t₂⟩ h2 hdist => ?_⟩
    have hy_d : dist y₂ y₁ < δ₁ := (lt_of_le_of_lt (le_max_left _ _) hdist).trans_le (min_le_left _ _)
    have ht_d : dist t₂ t₁ < δ₂ := (lt_of_le_of_lt (le_max_right _ _) hdist).trans_le (min_le_right _ _)
    have h1_est : dist (rep hk (inputMap t₂ idx) y₂) (rep hk (inputMap t₁ idx) y₂) < ε / 2 := by
      rw [Real.dist_eq, ← rep_sub hk (inputMap t₂ idx) (inputMap t₁ idx)
        ((subset_closure.trans hWy_rc.2).trans (subset_closure.trans hUmid_rc.2) h2.1)]
      calc |rep hk (inputMap t₂ idx - inputMap t₁ idx) y₂|
          ≤ C_s * ‖inputMap t₂ idx - inputMap t₁ idx‖ := hsup _ y₂ (subset_closure h2.1)
        _ = C_s * dist (inputMap t₂ idx) (inputMap t₁ idx) := by rw [dist_eq_norm]
        _ < C_s * (ε / (2 * C_s)) := mul_lt_mul_of_pos_left (hdt h2.2 ht_d) hCs
        _ = ε / 2 := by field_simp; ring
    calc dist (rep hk (inputMap t₂ idx) y₂) (rep hk (inputMap t₁ idx) y₁)
        ≤ dist (rep hk (inputMap t₂ idx) y₂) (rep hk (inputMap t₁ idx) y₂) +
          dist (rep hk (inputMap t₁ idx) y₂) (rep hk (inputMap t₁ idx) y₁) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1_est (hdy hy_d)
      _ = ε := add_halves ε
  -- Shrink to open W_y' ⊆ W_y and R₀ ⊆ R_val where φ ∈ U_c and exp_fn ∈ (chartAt V x₀).source
  have hexp_cont_at : ContinuousAt exp_fn x_base := by
    have hlp_cont : ContinuousAt lp_fn x_base := by
      have hY_c : ContinuousAt unpackY x_base :=
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
          (continuous_pi fun a => continuous_apply (Sum.inl a))).continuousAt
      have hXi_c : ContinuousAt unpackXi x_base :=
        (continuous_pi fun j => continuous_apply (Sum.inr (Sum.inl j))).continuousAt
      have hech_c : ContinuousAt (fun x => e_ch (unpackY x)) x_base :=
        ((e_ch.continuousOn.continuousWithinAt (by rwa [hbase_Y])).continuousAt
          (e_ch.open_source.mem_nhds (by rwa [hbase_Y]))).comp hY_c
      have hmem : (e_ch (unpackY x_base), unpackXi x_base) ∈ M.H.core ic' ×ˢ Set.univ :=
        ⟨by rw [hbase_Y]; exact hy₀'_core, trivial⟩
      have hlp_at := ((Coords.contMDiffOn_liftPoint M ic').continuousOn.continuousWithinAt hmem).continuousAt
        (((M.H.isOpen ic').prod isOpen_univ).mem_nhds hmem)
      exact ContinuousAt.comp (g := Coords.liftPoint M ic')
        (f := fun x => (e_ch (unpackY x), unpackXi x)) hlp_at (hech_c.prod hXi_c)
    have hmemO : lp_fn x_base ∈ O := by rw [hbase_lp]; exact hO_zero x₀
    exact (hexp.contMDiffAt (hO_open.mem_nhds hmemO)).continuousAt.comp hlp_cont
  have hpre_x0 : (fun q : PlaneCoord × M.U => exp_fn (fun idx => rep hk (inputMap q.2 idx) q.1)) ⁻¹'
      (chartAt V x₀).source ∈ 𝓝 (y₀, (0 : M.U)) := by
    have h1 : ContinuousAt (fun q : PlaneCoord × M.U => fun idx => rep hk (inputMap q.2 idx) q.1)
        (y₀, (0 : M.U)) :=
      (hcont_in_pair (y₀, 0) ⟨hy₀_Wy, h0Rval⟩).continuousAt
        ((hWy_open.prod hRval_open).mem_nhds ⟨hy₀_Wy, h0Rval⟩)
    exact (hexp_cont_at.comp h1).preimage_mem_nhds
      ((chartAt V x₀).open_source.mem_nhds
        (by change exp_fn x_base ∈ (chartAt V x₀).source; rw [hbase_exp]; exact mem_chart_source V x₀))
  have hnhds_both : ((W_y ×ˢ R_val) ∩
      (fun q : PlaneCoord × M.U => φ q.2 i (a.domain.curve.ν ((M.H.coord ic).symm q.1))) ⁻¹' U_c) ∩
      (fun q : PlaneCoord × M.U => exp_fn (fun idx => rep hk (inputMap q.2 idx) q.1)) ⁻¹'
        (chartAt V x₀).source ∈ 𝓝 (y₀, (0 : M.U)) :=
    Filter.inter_mem (hpre_Uc.mem_nhds ⟨⟨hy₀_Wy, h0Rval⟩, by simpa [hext.1] using hc₀_Uc⟩) hpre_x0
  obtain ⟨W_y', hWy'_nhds, R₀, hR₀_nhds, hprod_sub⟩ := mem_nhds_prod_iff.1 hnhds_both
  obtain ⟨W_fin, hWfin_sub, hWfin_open, hy₀_Wfin⟩ := _root_.mem_nhds_iff.1 hWy'_nhds
  obtain ⟨R_fin, hRfin_sub, hRfin_open, h0_Rfin⟩ := _root_.mem_nhds_iff.1 hR₀_nhds
  have hWfin_Wy : W_fin ⊆ W_y := fun y hy => (hprod_sub (mk_mem_prod (hWfin_sub hy) (hRfin_sub h0_Rfin))).1.1.1
  have hRfin_Rval : R_fin ⊆ R_val := fun t ht => (hprod_sub (mk_mem_prod (hWfin_sub hy₀_Wfin) (hRfin_sub ht))).1.1.2
  have hRfin_R : R_fin ⊆ R := hRfin_Rval.trans (inter_subset_left.trans hR₂R)
  -- 11. Define F_loc := restrictCLM W_fin ∘ localNem W_y Φ ∘ inputMap
  let F_loc : M.U → ChartW W_fin hWfin_open (k - 1) (ENNReal.ofReal p) hp := fun t =>
    ChartW.restrictCLM hWfin_open hWfin_Wy
      (localNem (U := U_in) (hU := hUin_open) (hp := hp) hk hWy_open Φ (inputMap t))
  refine ⟨W_fin, hWfin_open, R_fin, hy₀_Wfin, hRfin_open, h0_Rfin, hRfin_R, F_loc, ?_, ?_⟩
  · have hnem := contDiffOn_localNem (U := U_in) (U₀ := U_mid) (hU := hUin_open) (hp := hp)
      hk hUmid_open hUmid_rc hΩ_open (max 1 l) W_y hWy_open hWy_rc Φ hΦ_Ω
    exact (ChartW.restrictCLM hWfin_open hWfin_Wy).contDiff.comp_contDiffOn
      (hnem.comp (hinput_cd.mono (hRfin_Rval.trans inter_subset_left)) fun t ht => (hRfin_Rval ht).2)
  · -- Pointwise equality rep hk (F_loc t) y = pertComp c φ i e l_dir ic j_dim t y
    intro t ht y hy
    have hy_Wy : y ∈ W_y := hWfin_Wy hy.1
    have hy_Uin : y ∈ U_in :=
      (subset_closure.trans hWy_rc.2).trans (subset_closure.trans hUmid_rc.2) hy_Wy
    have hy_Uboth : y ∈ U_both := (subset_closure.trans hUin_rc.2) hy_Uin
    have ht_Rval : t ∈ R_val := hRfin_Rval ht
    have ht_R₂ : t ∈ R₂ := ht_Rval.1
    have hprod_mem := hprod_sub (mk_mem_prod (hWfin_sub hy.1) (hRfin_sub ht))
    have hc_Uc : φ t i (a.domain.curve.ν ((M.H.coord ic).symm y)) ∈ U_c := hprod_mem.1.2
    have hexp_x0 : exp_fn (fun idx => rep hk (inputMap t idx) y) ∈ (chartAt V x₀).source := hprod_mem.2
    rw [show F_loc t = ChartW.restrictCLM hWfin_open hWfin_Wy
        (localNem (U := U_in) (hU := hUin_open) (hp := hp) hk hWy_open Φ (inputMap t)) from rfl,
      rep_restrictCLM hk hWfin_open hWfin_Wy _ hy.1,
      rep_localNem hk hUmid_open hUmid_rc hWy_open hWy_rc hΩ_open
        (hΦ_Ω.of_le (by exact_mod_cast (show k - 1 ≤ max 1 l + (k - 1) + 2 by omega)))
        ht_Rval.2 hy_Wy]
    -- Now show Φ (fun idx => rep hk (inputMap t idx) y) = pertComp c φ i e l_dir ic j_dim t y!
    let x_pt : κ → ℝ := fun idx => rep hk (inputMap t idx) y
    let z : a.domain.curve.N := (M.H.coord ic).symm y
    have hz_src' : z ∈ (M.H.coord ic').source := hy_Uboth.1.1.1.2
    have hy'_core : M.H.coord ic' z ∈ M.H.core ic' := hy_Uboth.1.1.2
    have hx_Y : unpackY x_pt = y := by
      ext a
      simp only [unpackY, x_pt, inputMap, coordW, WithLp.equiv_symm_pi_apply]
      exact rep_ofFun hk (EuclideanSpace.proj a).continuous.continuousOn (hy_sobolev a) hy_Uin
    have hx_Xi : unpackXi x_pt = fun j => M.H.source (M.ξ t) ic' j (M.H.coord ic' z) := by
      funext j
      simp only [unpackXi, x_pt, inputMap]
      exact hξ_pb_rep j t y hy_Uin
    have hx_lp : lp_fn x_pt = ⟨a.u (a.domain.curve.ν z), M.ξ t (a.domain.curve.ν z)⟩ := by
      simp only [lp_fn, hx_Y, hx_Xi]
      exact Coords.liftPoint_eq M ic' (fun z' => M.ξ t (a.domain.curve.ν z')) hz_src' hy'_core
    have hx_exp : exp_fn x_pt = vary c t (a.domain.curve.ν z) := by
      change c.exp (lp_fn x_pt).proj (lp_fn x_pt).snd = c.exp (a.u (a.domain.curve.ν z)) (M.ξ t (a.domain.curve.ν z))
      rw [hx_lp]
    have htbC_eq : tbC_fn x_pt =
        ⟨φ t i (a.domain.curve.ν z),
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun z' : a.domain.curve.N => φ t i (a.domain.curve.ν z')) z
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l_dir))⟩ :=
      htbC_eq_gen t ht_R₂ y hy_Uin
    -- Now evaluate lam_fn, w_fn, trans_fn, Φ!
    have hv_vert : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET)
        (fun z' : a.domain.curve.N => φ t i (a.domain.curve.ν z')) z
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l_dir)) ∈
        P.vertical (φ t i (a.domain.curve.ν z)) :=
      movingIdentification_deriv_mem_vertical ((hext.2 i).2 t (hR₂R ht_R₂)) z _
    have hlam_eq : lam_fn x_pt =
        ⟨vary c t (a.domain.curve.ν z),
          (α i).pulledForm a.domain (vary c t) (φ t i) e z
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l_dir))⟩ := by
      change g_ext (tbC_fn x_pt, exp_fn x_pt) = _
      rw [htbC_eq, hx_exp, hg_eq _ hc_Uc _ hv_vert _]
      congr 1
      exact (pulledForm_of_regular_of_moving ((hext.2 i).2 t (hR₂R ht_R₂)) e z _ (hU_reg hc_Uc)).symm
    have hw_recover : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm
        ((chartAt V x₀) (exp_fn x_pt)) (w_fn x_pt) =
        (α i).pulledForm a.domain (vary c t) (φ t i) e z
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l_dir)) := by
      have hsrc0 : vary c t (a.domain.curve.ν z) ∈ (chartAt V x₀).source := by
        rwa [← hx_exp]
      have hmd0 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) (vary c t (a.domain.curve.ν z)) :=
        (contMDiffOn_chart (I := 𝓘(ℝ, V)) (n := ∞) |>.mdifferentiableOn (by simp)).mdifferentiableAt
          ((chartAt V x₀).open_source.mem_nhds hsrc0)
      have hmd0_s : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm
          ((chartAt V x₀) (vary c t (a.domain.curve.ν z))) :=
        (contMDiffOn_chart_symm (I := 𝓘(ℝ, V)) (n := ∞) |>.mdifferentiableOn (by simp)).mdifferentiableAt
          ((chartAt V x₀).open_target.mem_nhds ((chartAt V x₀).map_source hsrc0))
      have hinv0 : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm
            ((chartAt V x₀) (vary c t (a.domain.curve.ν z)))).comp
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) (vary c t (a.domain.curve.ν z))) =
          ContinuousLinearMap.id ℝ _ := by
        have hc := mfderiv_comp (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, V))
          (vary c t (a.domain.curve.ν z)) hmd0_s hmd0
        have hloc : ((chartAt V x₀).symm ∘ chartAt V x₀) =ᶠ[𝓝 (vary c t (a.domain.curve.ν z))] id :=
          Filter.eventually_of_mem ((chartAt V x₀).open_source.mem_nhds hsrc0) fun x' hx' =>
            (chartAt V x₀).left_inv hx'
        rw [← hc, hloc.mfderiv_eq, mfderiv_id]
      have hw_triv : w_fn x_pt =
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) (vary c t (a.domain.curve.ν z))
            ((α i).pulledForm a.domain (vary c t) (φ t i) e z
              (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l_dir))) := by
        change (trivX0 (lam_fn x_pt)).2 = _
        rw [hlam_eq]
        have hbase : vary c t (a.domain.curve.ν z) ∈ trivX0.baseSet := hsrc0
        have hmf : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) (vary c t (a.domain.curve.ν z)) =
            trivX0.continuousLinearMapAt ℝ (vary c t (a.domain.curve.ν z)) := by
          rw [mfderiv_chartAt_eq_tangentCoordChange hsrc0]
          exact (TangentBundle.trivializationAt_continuousLinearMapAt hbase).symm
        rw [hmf]
        exact (congrFun (trivX0.coe_linearMapAt_of_mem (R := ℝ) hbase) _).symm
      rw [hx_exp, hw_triv]
      exact congrArg (fun L : TangentSpace 𝓘(ℝ, V) (vary c t (a.domain.curve.ν z)) →L[ℝ]
        TangentSpace 𝓘(ℝ, V) (vary c t (a.domain.curve.ν z)) => L _) hinv0
    change M.H.frame (trivIc (trans_fn x_pt)).2 j_dim = _
    have htrans_eq : trans_fn x_pt =
        ⟨a.u (a.domain.curve.ν z),
          c.transport (a.u (a.domain.curve.ν z)) (M.ξ t (a.domain.curve.ν z))
            ((α i).pulledForm a.domain (vary c t) (φ t i) e z
              (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l_dir)))⟩ := by
      change (⟨(lp_fn x_pt).proj, c.transport (lp_fn x_pt).proj (lp_fn x_pt).snd
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm ((chartAt V x₀) (exp_fn x_pt)) (w_fn x_pt))⟩ :
          TangentBundle 𝓘(ℝ, V) X) = _
      rw [hw_recover, hx_lp]
    rw [htrans_eq]
    unfold pertComp Cover.target Cover.components
    dsimp only
    have hau_src : a.u (a.domain.curve.ν z) ∈ (chartAt V (M.H.center ic)).source :=
      M.H.fits ic y (subset_closure hy.2)
    have hbase : a.u (a.domain.curve.ν z) ∈ trivIc.baseSet := hau_src
    have hmf : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center ic)) (a.u (a.domain.curve.ν z)) =
        trivIc.continuousLinearMapAt ℝ (a.u (a.domain.curve.ν z)) := by
      rw [mfderiv_chartAt_eq_tangentCoordChange hau_src]
      exact (TangentBundle.trivializationAt_continuousLinearMapAt hbase).symm
    rw [hmf]
    exact congrArg (fun v : V => M.H.frame v j_dim)
      (congrFun (trivIc.coe_linearMapAt_of_mem (R := ℝ) hbase) _).symm

/-- Global `ChartW` smoothness of `pertComp c φ i e l_dir ic j_dim` on `M.H.core ic`. -/
theorem exists_pertComp_chartW
    (hholo : atlas.Holomorphic)
    (M : Model a k p) (c : Coordinates M) :
    letI := J.ac.manifold
    ∀ (O : Set (TangentBundle 𝓘(ℝ, V) X)) (_hO_open : IsOpen O)
      (_hO_zero : ∀ x : X, (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ O)
      (_hexp : ContMDiffOn 𝓘(ℝ, V).tangent 𝓘(ℝ, V) ∞
        (fun t : TangentBundle 𝓘(ℝ, V) X => c.exp t.1 t.2) O)
      {R : Set M.U} (_hR : IsOpen R) (_h0R : (0 : M.U) ∈ R)
      {φ : M.U → Lifts a} (_hext : ExtendsOn c R φ)
      (l : ℕ)
      (_hφ_smooth : ∀ i, ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M.U))
        𝓘(ℝ, DM.TotalModel g (n + (α i).r)) (max 1 l : ℕ)
        (fun q : a.domain.curve.N × M.U => φ q.2 i (a.domain.curve.ν q.1))
        (Set.univ ×ˢ R))
      (i : ι) (e : (α i).E) (l_dir : Fin 2) (ic : Fin M.H.count) (j_dim : Fin M.H.dim),
      let hp := Coords.sobolevExponent M
      let hk := pointwise_pred M
      ∃ R' : Set M.U, IsOpen R' ∧ (0 : M.U) ∈ R' ∧ R' ⊆ R ∧
        ∃ F : M.U → ChartW (M.H.core ic) (M.H.isOpen ic) (k - 1) (ENNReal.ofReal p) hp,
          ContDiffOn ℝ (max 1 l : ℕ) F R' ∧
          ∀ t ∈ R', ∀ y ∈ M.H.core ic,
            rep hk (F t) y = pertComp c φ i e l_dir ic j_dim t y := by
  classical
  letI := J.ac.manifold
  intro O hO_open hO_zero hexp R hR h0R φ hext l hφ_smooth i e l_dir ic j_dim
  let hp := Coords.sobolevExponent M
  let hk := pointwise_pred M
  have hloc : ∀ y₀ ∈ closure (M.H.core ic),
      ∃ (W : Set PlaneCoord) (hW : IsOpen W) (R₀ : Set M.U),
        y₀ ∈ W ∧ IsOpen R₀ ∧ (0 : M.U) ∈ R₀ ∧ R₀ ⊆ R ∧
        ∃ F_loc : M.U → ChartW W hW (k - 1) (ENNReal.ofReal p) hp,
          ContDiffOn ℝ (max 1 l : ℕ) F_loc R₀ ∧
          ∀ t ∈ R₀, ∀ y ∈ W ∩ M.H.core ic,
            rep hk (F_loc t) y = pertComp c φ i e l_dir ic j_dim t y := by
    intro y₀ hy₀
    by_cases hreg : a.φ i (a.domain.curve.ν ((M.H.coord ic).symm y₀)) ∈ (α i).family.regular
    · exact exists_local_pertComp_case2 hholo hO_open hO_zero hexp hR h0R hext l hφ_smooth
        i e l_dir ic j_dim hy₀ hreg
    · exact exists_local_pertComp_case1 hR h0R hext l i e l_dir ic j_dim hy₀ hreg
  -- Extract a finite subcover of closure (M.H.core ic) to get a common R₁ where pertComp is continuousOn
  have hloc' : ∀ y₀ : closure (M.H.core ic),
      ∃ (W : Set PlaneCoord) (hW : IsOpen W) (R₀ : Set M.U),
        y₀.1 ∈ W ∧ IsOpen R₀ ∧ (0 : M.U) ∈ R₀ ∧ R₀ ⊆ R ∧
        ∃ F_loc : M.U → ChartW W hW (k - 1) (ENNReal.ofReal p) hp,
          ContDiffOn ℝ (max 1 l : ℕ) F_loc R₀ ∧
          ∀ t ∈ R₀, ∀ y ∈ W ∩ M.H.core ic,
            rep hk (F_loc t) y = pertComp c φ i e l_dir ic j_dim t y :=
    fun ⟨y₀, hy₀⟩ => hloc y₀ hy₀
  choose W_cov hW_cov R_cov hy_cov hR_cov h0_cov hRR_cov F_cov hFcd_cov hFeq_cov using hloc'
  obtain ⟨s, hs⟩ := (M.H.compact ic).1.elim_finite_subcover
    (fun y₀ : closure (M.H.core ic) => W_cov y₀) hW_cov
    (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hy_cov ⟨y, hy⟩⟩)
  let R₁ : Set M.U := R ∩ ⋂ y₀ ∈ s, R_cov y₀
  have hR₁_open : IsOpen R₁ :=
    hR.inter (isOpen_biInter_finset fun y₀ _ => hR_cov y₀)
  have h0R₁ : (0 : M.U) ∈ R₁ := ⟨h0R, mem_iInter₂.2 fun y₀ _ => h0_cov y₀⟩
  have hR₁R : R₁ ⊆ R := inter_subset_left
  have hf_cont : ∀ t ∈ R₁, ContinuousOn (pertComp c φ i e l_dir ic j_dim t) (M.H.core ic) := by
    intro t ht y hy
    have hmem := hs (subset_closure hy)
    simp only [mem_iUnion] at hmem
    obtain ⟨y₀, hy₀s, hyW⟩ := hmem
    have ht0 : t ∈ R_cov y₀ := (mem_iInter₂.1 ht.2) y₀ hy₀s
    have hopen : IsOpen (W_cov y₀ ∩ M.H.core ic) := (hW_cov y₀).inter (M.H.isOpen ic)
    have hc_rep : ContinuousAt (rep hk (F_cov y₀ t)) y :=
      ((rep_continuousOn hk (F_cov y₀ t)).continuousWithinAt hyW).continuousAt
        ((hW_cov y₀).mem_nhds hyW)
    have heq_nhds : rep hk (F_cov y₀ t) =ᶠ[𝓝 y] pertComp c φ i e l_dir ic j_dim t :=
      Filter.eventually_of_mem (hopen.mem_nhds ⟨hyW, hy⟩) fun y' hy' => hFeq_cov y₀ t ht0 y' hy'
    exact (hc_rep.congr heq_nhds).continuousWithinAt
  obtain ⟨R', hR'_open, h0R', hR'R₁, F, hF_cd, hF_eq⟩ :=
    glue_chartW_contDiffOn hR₁_open h0R₁ (M.H.isOpen ic) (M.H.compact ic).1 hp hk hf_cont
      (fun y₀ hy₀ => by
        obtain ⟨W, hW, R₀, hyW, hR₀, h0R₀, _, F_loc, hF_cd, hF_eq⟩ := hloc y₀ hy₀
        exact ⟨W, hW, R₀ ∩ R₁, hyW, hR₀.inter hR₁_open, ⟨h0R₀, h0R₁⟩, inter_subset_right,
          F_loc, hF_cd.mono inter_subset_left, fun t ht y hy => hF_eq t ht.1 y hy⟩)
  exact ⟨R', hR'_open, h0R', hR'R₁.trans hR₁R, F, hF_cd, hF_eq⟩

end PertComponent

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalPert
