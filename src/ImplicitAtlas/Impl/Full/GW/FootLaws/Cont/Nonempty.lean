import ImplicitAtlas.Impl.Full.GW.AtlasCoverage.Atlas
import ImplicitAtlas.Impl.Full.GW.ChartSeparated.Basic
import ImplicitAtlas.Specs.Full.GW.GromovWitten

/-!
# Continuity of GW Footprint Maps (`I = K` and `I ≠ ∅`)

Handles the cases `I = K` (where `forget` is the identity on `zeroLocus`) and `I.Nonempty`
(where both `τ I` and `τ K` are `thickenedTopology` for `AN.GraphMetric`s, so continuity
reduces to Hausdorff continuity of the coordinate projection on compact graphs and continuity
of parameter restriction).
-/
noncomputable section

open scoped Manifold ContDiff Topology ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.GW.FootLaws.Cont

section HausdorffMap

/-- A continuous map between metric spaces induces a map on subsets that is continuous at every
compact set with respect to the Hausdorff extended metric. -/
theorem hausdorffEdist_image_lt_of_isCompact_map {Y₁ Y₂ : Type} [MetricSpace Y₁] [MetricSpace Y₂]
    {h : Y₁ → Y₂} (hh : Continuous h) {K : Set Y₁} (hK : IsCompact K)
    {ε : ENNReal} (hε : 0 < ε) :
    ∃ δ : ENNReal, 0 < δ ∧
      ∀ A : Set Y₁, EMetric.hausdorffEdist A K < δ →
        EMetric.hausdorffEdist (h '' A) (h '' K) < ε := by
  by_cases hKne : K.Nonempty
  · let r : ENNReal := min (ε / 2 / 2) 1
    have hε2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by simp)
    have hr : 0 < r := lt_min (ENNReal.div_pos hε2.ne' (by simp)) zero_lt_one
    have hr2_lt : r + r < ε := by
      by_cases htop : ε = ⊤
      · subst htop
        exact (add_le_add (min_le_right _ _) (min_le_right _ _)).trans_lt (by norm_num)
      · have h1 : r + r ≤ ε / 2 / 2 + ε / 2 / 2 :=
          add_le_add (min_le_left _ _) (min_le_left _ _)
        rw [ENNReal.add_halves] at h1
        exact h1.trans_lt (ENNReal.half_lt_self hε.ne' htop)
    have hloc : ∀ y : Y₁, ∃ d : ENNReal, 0 < d ∧
        ∀ z : Y₁, edist z y < d → edist (h z) (h y) < r :=
      fun y => EMetric.mem_nhds_iff.mp (EMetric.tendsto_nhds.mp hh.continuousAt r hr)
    choose d hd_pos hd_map using hloc
    let δy : Y₁ → ENNReal := fun y => d y / 2
    have hδy_pos : ∀ y, 0 < δy y := fun y => ENNReal.div_pos (hd_pos y).ne' (by simp)
    have hcov : K ⊆ ⋃ y ∈ K, EMetric.ball y (δy y) := fun y hy =>
      Set.mem_biUnion hy (EMetric.mem_ball_self (hδy_pos y))
    obtain ⟨F, hFK, hFfin, hFcov⟩ :=
      hK.elim_finite_subcover_image (fun y _ => EMetric.isOpen_ball) hcov
    have hFne : hFfin.toFinset.Nonempty := by
      obtain ⟨x, hx⟩ := hKne
      obtain ⟨y, hyF, _⟩ := Set.mem_iUnion₂.mp (hFcov hx)
      exact ⟨y, hFfin.mem_toFinset.mpr hyF⟩
    let δ : ENNReal := hFfin.toFinset.inf' hFne δy
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hFne).mpr fun y _ => hδy_pos y
    have hclose : ∀ x ∈ K, ∀ z : Y₁, edist x z < δ → edist (h x) (h z) < r + r := by
      intro x hx z hxz
      obtain ⟨y, hyF, hxy⟩ := Set.mem_iUnion₂.mp (hFcov hx)
      have hxy' : edist x y < δy y := hxy
      have hδle : δ ≤ δy y := Finset.inf'_le δy (hFfin.mem_toFinset.mpr hyF)
      have hhalf : δy y + δy y = d y := ENNReal.add_halves (d y)
      have hxy_d : edist x y < d y := hxy'.trans_le (hhalf ▸ le_self_add)
      have hzy_d : edist z y < d y := by
        calc edist z y ≤ edist z x + edist x y := edist_triangle z x y
          _ = edist x z + edist x y := by rw [edist_comm z x]
          _ < δ + δy y := ENNReal.add_lt_add hxz hxy'
          _ ≤ δy y + δy y := add_le_add_right hδle _
          _ = d y := hhalf
      calc edist (h x) (h z) ≤ edist (h x) (h y) + edist (h y) (h z) := edist_triangle _ _ _
        _ = edist (h x) (h y) + edist (h z) (h y) := by rw [edist_comm (h y) (h z)]
        _ < r + r := ENNReal.add_lt_add (hd_map y x hxy_d) (hd_map y z hzy_d)
    refine ⟨δ, hδ_pos, fun A hAK => ?_⟩
    have hle : EMetric.hausdorffEdist (h '' A) (h '' K) ≤ r + r := by
      rw [EMetric.hausdorffEdist_def]
      refine max_le (iSup₂_le fun u hu => ?_) (iSup₂_le fun v hv => ?_)
      · rcases hu with ⟨z, hzA, rfl⟩
        obtain ⟨x, hxK, hzx⟩ := EMetric.exists_edist_lt_of_hausdorffEdist_lt hzA hAK
        rw [edist_comm] at hzx
        have hdist : edist (h z) (h x) ≤ r + r := by
          rw [edist_comm]
          exact (hclose x hxK z hzx).le
        exact (EMetric.infEdist_le_edist_of_mem (Set.mem_image_of_mem h hxK)).trans hdist
      · rcases hv with ⟨x, hxK, rfl⟩
        have hKA : EMetric.hausdorffEdist K A < δ := by rwa [EMetric.hausdorffEdist_comm]
        obtain ⟨z, hzA, hxz⟩ := EMetric.exists_edist_lt_of_hausdorffEdist_lt hxK hKA
        exact (EMetric.infEdist_le_edist_of_mem (Set.mem_image_of_mem h hzA)).trans
          (hclose x hxK z hxz).le
    exact hle.trans_lt hr2_lt
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    refine ⟨1, zero_lt_one, fun A hA => ?_⟩
    have hAempty : A = ∅ := by
      by_contra hAne
      obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr hAne
      have htop : (⊤ : ENNReal) ≤ EMetric.hausdorffEdist A ∅ := by
        simpa [EMetric.infEdist_empty] using
          EMetric.infEdist_le_hausdorffEdist_of_mem (t := (∅ : Set Y₁)) ha
      exact not_lt_of_ge htop (hA.trans (by norm_num))
    subst hAempty
    simpa [EMetric.hausdorffEdist_self] using hε

theorem continuousAt_image_hausdorff_map {C₁ C₂ X : Type}
    [TopologicalSpace C₁] [TopologicalSpace C₂] [TopologicalSpace X]
    (gm₁ : AN.GraphMetric C₁ X) (gm₂ : AN.GraphMetric C₂ X)
    {h : C₁ × X → C₂ × X} (hh : Continuous h)
    {K : Set (C₁ × X)} (hK : IsCompact K) :
    @ContinuousAt _ _ gm₁.hausdorffTopology gm₂.hausdorffTopology (fun A => h '' A) K := by
  change Filter.Tendsto (fun A : Set (C₁ × X) => h '' A)
    (@nhds _ gm₁.hausdorffTopology K) (@nhds _ gm₂.hausdorffTopology (h '' K))
  rw [@EMetric.tendsto_nhds _ _ gm₂.setPseudoEMetric]
  intro ε hε
  rw [Filter.Eventually, @EMetric.mem_nhds_iff _ gm₁.setPseudoEMetric]
  have hcomp₁ := gm₁.compatible
  have hcomp₂ := gm₂.compatible
  have hh' : @Continuous _ _ gm₁.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      gm₂.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace h := by
    rwa [hcomp₁, hcomp₂]
  have hK' : @IsCompact _ gm₁.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace K := by
    rwa [hcomp₁]
  exact @hausdorffEdist_image_lt_of_isCompact_map (C₁ × X) (C₂ × X)
    gm₁.metric gm₂.metric h hh' K hK' ε hε

end HausdorffMap

section ForgetNonempty

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {D : GraphMetrics X} {atlas : ThickeningAtlas} {J : TameJ W}
  {β : H₂ X} {g n : ℕ} {Idx : Type} [DecidableEq Idx]
  {data : Idx → ThickeningDatum g n atlas J}
  {τ : ∀ I : Finset Idx, TopologicalSpace (GWSpace data β I)}

omit [DecidableEq Idx] in
theorem imageOf_forget {I K : Finset Idx} {hIK : I ⊆ K}
    (hst : ForgetStable (data := data) β I K hIK)
    (x : GWSpace data β K) (hx : x ∈ zeroLocus data β I K) :
    imageOf (forget hst x hx) =
      (fun p : (∀ k : ↥K, (FinFam data K k).C) × X =>
        (fun i : ↥I => p.1 (inclEmb hIK i), p.2)) '' imageOf x := by
  induction x using Quotient.inductionOn with
  | _ a =>
    have hz : ∀ k : ↥K, k.1 ∉ I → a.1.param k = 0 := hx
    change imageOf (forget hst a.classOf hx) = _
    rw [forget_mk hst a hz hx]
    ext p
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨((fun k => a.1.φ k z), a.1.u z), ⟨z, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, rfl⟩

omit [DecidableEq Idx] in
theorem continuous_forget_eq {I : Finset Idx} (hII : I ⊆ I)
    (hst : ForgetStable (data := data) β I I hII) :
    @Continuous ↥(zeroLocus data β I I) (GWSpace data β I)
      (@instTopologicalSpaceSubtype _ _ (τ I)) (τ I)
      (fun y => forget hst y.val y.property) := by
  have heq : (fun y : ↥(zeroLocus data β I I) => forget hst y.val y.property) = Subtype.val := by
    funext ⟨x, hx⟩
    induction x using Quotient.inductionOn with
    | _ a =>
      have hz : ∀ k : ↥I, k.1 ∉ I → a.1.param k = 0 := hx
      change forget hst a.classOf hx = a.classOf
      rw [forget_mk hst a hz hx]
      exact Quotient.sound (s := thickenedSetoid J β (FinFam data I)) ⟨{
        hom := MarkedCurve.Iso.refl _
        u_eq := fun _ => rfl
        φ_eq := fun _ _ => rfl
        param_eq := fun _ => rfl }⟩
  rw [heq]
  letI := τ I
  exact continuous_subtype_val

omit [DecidableEq Idx] in
theorem continuous_forget_nonempty (hτ : ∀ I, Vertical.TopologyFor D (τ I))
    {I K : Finset Idx} (hIK : I ⊆ K) (hI : I.Nonempty)
    (hst : ForgetStable (data := data) β I K hIK) :
    @Continuous ↥(zeroLocus data β I K) (GWSpace data β I)
      (@instTopologicalSpaceSubtype _ _ (τ K)) (τ I)
      (fun y => forget hst y.val y.property) := by
  obtain ⟨i₀, hi₀⟩ := hI
  obtain ⟨gmI, hgmI⟩ := (hτ I).1 ⟨⟨i₀, hi₀⟩⟩
  obtain ⟨gmK, hgmK⟩ := (hτ K).1 ⟨⟨i₀, hIK hi₀⟩⟩
  rw [hgmI, hgmK]
  let tK : TopologicalSpace ↥(zeroLocus data β I K) :=
    @instTopologicalSpaceSubtype _ _ (thickenedTopology (β := β) (α := FinFam data K) gmK)
  refine (@continuous_inf_rng _ _ (fun y : ↥(zeroLocus data β I K) => forget hst y.val y.property)
    tK (TopologicalSpace.induced imageOf gmI.hausdorffTopology)
    (TopologicalSpace.induced sAll (paramTopology (FinFam data I)))).mpr ⟨?_, ?_⟩
  · rw [continuous_induced_rng]
    let proj : ((∀ k : ↥K, (FinFam data K k).C) × X) →
        ((∀ i : ↥I, (FinFam data I i).C) × X) :=
      fun p => (fun i => p.1 (inclEmb hIK i), p.2)
    have hproj : Continuous proj :=
      (continuous_pi fun i => (continuous_apply (inclEmb hIK i)).comp continuous_fst).prod_mk
        continuous_snd
    have himg : (imageOf ∘ fun y : ↥(zeroLocus data β I K) => forget hst y.val y.property) =
        (fun A => proj '' A) ∘ (imageOf ∘ Subtype.val) := by
      funext y
      exact imageOf_forget hst y.val y.property
    rw [himg, @continuous_iff_continuousAt _ _ tK gmI.hausdorffTopology]
    intro y₀
    have h_at : @ContinuousAt _ _ gmK.hausdorffTopology gmI.hausdorffTopology
        (fun A => proj '' A) (imageOf y₀.val) :=
      continuousAt_image_hausdorff_map gmK gmI hproj
        (ChartSeparated.Basic.isCompact_imageOf y₀.val)
    have himgK : @Continuous _ _ (thickenedTopology (β := β) (α := FinFam data K) gmK)
        gmK.hausdorffTopology imageOf := by
      rw [continuous_iff_le_induced]
      exact inf_le_left
    have hsub : @Continuous _ _ tK (thickenedTopology (β := β) (α := FinFam data K) gmK)
        (Subtype.val : ↥(zeroLocus data β I K) → GWSpace data β K) := by
      letI := thickenedTopology (β := β) (α := FinFam data K) gmK
      exact continuous_subtype_val
    exact @ContinuousAt.comp _ _ _ tK gmK.hausdorffTopology gmI.hausdorffTopology _ _ _
      h_at (@Continuous.continuousAt _ _ tK gmK.hausdorffTopology _ _
        (@Continuous.comp _ _ _ tK (thickenedTopology (β := β) (α := FinFam data K) gmK)
          gmK.hausdorffTopology _ _ himgK hsub))
  · rw [continuous_induced_rng]
    let res : (∀ k : ↥K, (FinFam data K k).E) → (∀ i : ↥I, (FinFam data I i).E) :=
      fun v i => v (inclEmb hIK i)
    have hsAll_eq : (sAll ∘ fun y : ↥(zeroLocus data β I K) => forget hst y.val y.property) =
        res ∘ (sAll ∘ Subtype.val) := by
      funext y i
      exact sParam_forget hst y.val y.property i
    rw [hsAll_eq]
    have hres : @Continuous _ _ (paramTopology (FinFam data K)) (paramTopology (FinFam data I))
        res := by
      letI : ∀ k : ↥K, TopologicalSpace (FinFam data K k).E :=
        fun k => moduleTopology ℝ (FinFam data K k).E
      letI : ∀ i : ↥I, TopologicalSpace (FinFam data I i).E :=
        fun i => moduleTopology ℝ (FinFam data I i).E
      exact continuous_pi fun i => continuous_apply (inclEmb hIK i)
    have hsAllK : @Continuous _ _ (thickenedTopology (β := β) (α := FinFam data K) gmK)
        (paramTopology (FinFam data K)) sAll := by
      rw [continuous_iff_le_induced]
      exact inf_le_right
    have hsub : @Continuous _ _ tK (thickenedTopology (β := β) (α := FinFam data K) gmK)
        (Subtype.val : ↥(zeroLocus data β I K) → GWSpace data β K) := by
      letI := thickenedTopology (β := β) (α := FinFam data K) gmK
      exact continuous_subtype_val
    exact @Continuous.comp _ _ _ tK (paramTopology (FinFam data K)) (paramTopology (FinFam data I))
      _ _ hres (@Continuous.comp _ _ _ tK (thickenedTopology (β := β) (α := FinFam data K) gmK)
        (paramTopology (FinFam data K)) _ _ hsAllK hsub)

end ForgetNonempty

end ImplicitAtlas.Impl.Full.GW.FootLaws.Cont
