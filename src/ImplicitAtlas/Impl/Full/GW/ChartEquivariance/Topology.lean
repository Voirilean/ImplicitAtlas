import ImplicitAtlas.Impl.Full.GW.AtlasCoverage.Atlas
import ImplicitAtlas.Impl.Full.GW.ChartSeparated.Basic
import ImplicitAtlas.Specs.Full.GW.GromovWitten

/-!
# Continuity of group action and coordinates on GW charts

Pardon, arXiv:1309.2370v6, Definition 9.2.4:
* `coord_continuous`: each obstruction coordinate `chartCoord` is continuous on `chartTop`.
* `act_continuous`: the action `chartAct` of `Γ_I` on `ChartSpace` is continuous on `chartTop`.
-/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.GW.ChartEquivariance

section HausdorffImage

/-- A continuous self-map of a metric space induces a map on subsets that is continuous at every
compact set with respect to the Hausdorff extended metric. -/
theorem hausdorffEdist_image_lt_of_isCompact {Y : Type} [MetricSpace Y]
    {h : Y → Y} (hh : Continuous h) {K : Set Y} (hK : IsCompact K)
    {ε : ENNReal} (hε : 0 < ε) :
    ∃ δ : ENNReal, 0 < δ ∧
      ∀ A : Set Y, EMetric.hausdorffEdist A K < δ →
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
    have hloc : ∀ y : Y, ∃ d : ENNReal, 0 < d ∧ ∀ z : Y, edist z y < d → edist (h z) (h y) < r :=
      fun y => EMetric.mem_nhds_iff.mp (EMetric.tendsto_nhds.mp hh.continuousAt r hr)
    choose d hd_pos hd_map using hloc
    let δy : Y → ENNReal := fun y => d y / 2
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
    have hclose : ∀ x ∈ K, ∀ z : Y, edist x z < δ → edist (h x) (h z) < r + r := by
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
          EMetric.infEdist_le_hausdorffEdist_of_mem (t := (∅ : Set Y)) ha
      exact not_lt_of_ge htop (hA.trans (by norm_num))
    subst hAempty
    simpa [EMetric.hausdorffEdist_self] using hε

theorem continuousAt_image_hausdorff {C X : Type} [TopologicalSpace C] [TopologicalSpace X]
    (gm : AN.GraphMetric C X) {h : C × X → C × X} (hh : Continuous h)
    {K : Set (C × X)} (hK : IsCompact K) :
    @ContinuousAt _ _ gm.hausdorffTopology gm.hausdorffTopology (fun A => h '' A) K := by
  change Filter.Tendsto (fun A : Set (C × X) => h '' A)
    (@nhds _ gm.hausdorffTopology K) (@nhds _ gm.hausdorffTopology (h '' K))
  rw [@EMetric.tendsto_nhds _ _ gm.setPseudoEMetric]
  intro ε hε
  rw [Filter.Eventually, @EMetric.mem_nhds_iff _ gm.setPseudoEMetric]
  have hcomp := gm.compatible
  have hh' : @Continuous _ _ gm.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      gm.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace h := by
    rwa [hcomp]
  have hK' : @IsCompact _ gm.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace K := by
    rwa [hcomp]
  exact @hausdorffEdist_image_lt_of_isCompact (C × X) gm.metric h hh' K hK' ε hε

end HausdorffImage

section Continuity

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {D : GraphMetrics X} {atlas : ThickeningAtlas} {J : TameJ W}
  {β : H₂ X} {Idx : Type} [DecidableEq Idx]
  {data : Idx → ThickeningDatum g n atlas J}
  {hs : ∀ I : Finset Idx, Small.{0} (GWSpace data β I)}
  {τ : ∀ I : Finset Idx, TopologicalSpace (GWSpace data β I)}

omit [DecidableEq Idx] in
theorem coord_continuous (hτ : ∀ I, Vertical.TopologyFor D (τ I))
    (I : Finset Idx) (a : ↥I) :
    @Continuous _ _ (chartTop data β hs τ I)
      (inferInstanceAs (TopologicalSpace
        (EuclideanSpace ℝ (Fin (Module.finrank ℝ (data a.val).obstruction.E)))))
      (chartCoord data β hs I a) := by
  obtain ⟨gm, hgm⟩ := (hτ I).1 ⟨a⟩
  have hsAll : @Continuous _ _ (τ I) (paramTopology (FinFam data I))
      (sAll (J := J) (β := β) (α := FinFam data I)) := by
    rw [continuous_iff_le_induced, hgm]
    exact inf_le_right
  letI : TopologicalSpace (GWSpace data β I) := τ I
  letI : TopologicalSpace (ChartSpace data β hs I) := chartTop data β hs τ I
  letI : TopologicalSpace (∀ i : ↥I, (FinFam data I i).E) := paramTopology (FinFam data I)
  letI : TopologicalSpace (data a.val).obstruction.E :=
    moduleTopology ℝ (data a.val).obstruction.E
  haveI : IsModuleTopology ℝ (data a.val).obstruction.E := ⟨rfl⟩
  have hpt : Continuous (chartPt data β hs I) := continuous_induced_dom
  have happ : @Continuous _ _ (paramTopology (FinFam data I))
      (moduleTopology ℝ (data a.val).obstruction.E)
      (fun f : ∀ i : ↥I, (FinFam data I i).E => f a) :=
    @continuous_apply (↥I) (fun i => (FinFam data I i).E)
      (fun i => moduleTopology ℝ (FinFam data I i).E) a
  have hcoords : Continuous (data a.val).obstruction.coords.toLinearMap :=
    IsModuleTopology.continuous_of_linearMap (data a.val).obstruction.coords.toLinearMap
  exact hcoords.comp (happ.comp (hsAll.comp hpt))

theorem imageOf_smul {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    (γ : ThickenedMap.Gamma α) (x : ThickenedMapSpace J β α) :
    imageOf (γ • x) =
      (fun p : (∀ i, (α i).C) × X => (fun i => γ i • p.1 i, p.2)) '' imageOf x := by
  induction x using Quotient.inductionOn with
  | _ a =>
    ext p
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨((fun i => a.1.φ i z), a.1.u z), ⟨z, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, rfl⟩

omit [DecidableEq Idx] in
theorem act_continuous (hτ : ∀ I, Vertical.TopologyFor D (τ I))
    (I : Finset Idx) (γ : GA.Gamma (gwLabels data) I) :
    @Continuous _ _ (chartTop data β hs τ I) (chartTop data β hs τ I)
      (chartAct data β hs I γ) := by
  let γ' : ThickenedMap.Gamma (FinFam data I) := γ
  have hact : @Continuous _ _ (τ I) (τ I) (fun x : GWSpace data β I => γ' • x) := by
    cases isEmpty_or_nonempty ↥I with
    | inl hempty =>
      have hγ1 : γ' = 1 := funext fun i => isEmptyElim i
      have hid : (fun x : GWSpace data β I => γ' • x) = id := by
        funext x
        rw [hγ1, one_smul]
        rfl
      rw [hid]
      exact continuous_id
    | inr hne =>
      obtain ⟨gm, hgm⟩ := (hτ I).1 hne
      rw [hgm]
      refine (@continuous_inf_rng _ _ (fun x : GWSpace data β I => γ' • x)
        (thickenedTopology (β := β) (α := FinFam data I) gm)
        (TopologicalSpace.induced imageOf gm.hausdorffTopology)
        (TopologicalSpace.induced sAll (paramTopology (FinFam data I)))).mpr ⟨?_, ?_⟩
      · rw [continuous_induced_rng]
        let h : (∀ i : ↥I, (FinFam data I i).C) × X → (∀ i : ↥I, (FinFam data I i).C) × X :=
          fun p => (fun i => γ' i • p.1 i, p.2)
        have hh : Continuous h := by
          have h1 : Continuous (fun c : ∀ i : ↥I, (FinFam data I i).C => fun i => γ' i • c i) :=
            continuous_pi fun i =>
              ((FinFam data I i).family.actC (γ' i)).continuous.comp (continuous_apply i)
          exact (h1.comp continuous_fst).prod_mk continuous_snd
        have himg : imageOf ∘ (fun x : GWSpace data β I => γ' • x) =
            (fun A => h '' A) ∘ imageOf := by
          funext x
          exact imageOf_smul γ' x
        rw [himg, @continuous_iff_continuousAt _ _
          (thickenedTopology (β := β) (α := FinFam data I) gm) gm.hausdorffTopology]
        intro x₀
        have h_at : @ContinuousAt _ _ gm.hausdorffTopology gm.hausdorffTopology
            (fun A => h '' A) (imageOf x₀) :=
          continuousAt_image_hausdorff gm hh (ChartSeparated.Basic.isCompact_imageOf x₀)
        have himg_cont : @Continuous _ _ (thickenedTopology (β := β) (α := FinFam data I) gm)
            gm.hausdorffTopology imageOf := by
          rw [continuous_iff_le_induced]
          exact inf_le_left
        exact @ContinuousAt.comp _ _ _
          (thickenedTopology (β := β) (α := FinFam data I) gm)
          gm.hausdorffTopology gm.hausdorffTopology _ _ _ h_at
          (@Continuous.continuousAt _ _
            (thickenedTopology (β := β) (α := FinFam data I) gm)
            gm.hausdorffTopology _ _ himg_cont)
      · rw [continuous_induced_rng]
        have hsAll_smul : sAll ∘ (fun x : GWSpace data β I => γ' • x) =
            (fun v : ∀ i : ↥I, (FinFam data I i).E =>
              fun i => (FinFam data I i).obstruction.actLin (γ' i) (v i)) ∘ sAll := by
          funext x i
          exact sParam_smul γ' i x
        rw [hsAll_smul]
        have hlin : @Continuous _ _ (paramTopology (FinFam data I)) (paramTopology (FinFam data I))
            (fun v : ∀ i : ↥I, (FinFam data I i).E =>
              fun i => (FinFam data I i).obstruction.actLin (γ' i) (v i)) := by
          letI : ∀ i : ↥I, TopologicalSpace (FinFam data I i).E :=
            fun i => moduleTopology ℝ (FinFam data I i).E
          refine continuous_pi fun i => ?_
          letI : TopologicalSpace (FinFam data I i).obstruction.E :=
            moduleTopology ℝ (FinFam data I i).obstruction.E
          haveI : IsModuleTopology ℝ (FinFam data I i).obstruction.E := ⟨rfl⟩
          haveI : ContinuousAdd (FinFam data I i).obstruction.E :=
            IsModuleTopology.toContinuousAdd ℝ _
          haveI : ContinuousSMul ℝ (FinFam data I i).obstruction.E :=
            IsModuleTopology.toContinuousSMul ℝ _
          exact @Continuous.comp _ _ _ (paramTopology (FinFam data I))
            (moduleTopology ℝ (FinFam data I i).obstruction.E)
            (moduleTopology ℝ (FinFam data I i).obstruction.E) _ _
            (IsModuleTopology.continuous_of_linearMap
              ((FinFam data I i).obstruction.actLin (γ' i)))
            (@continuous_apply (↥I) (fun j => (FinFam data I j).E)
              (fun j => moduleTopology ℝ (FinFam data I j).E) i)
        have hsAll_cont : @Continuous _ _ (thickenedTopology (β := β) (α := FinFam data I) gm)
            (paramTopology (FinFam data I)) sAll := by
          rw [continuous_iff_le_induced]
          exact inf_le_right
        exact @Continuous.comp _ _ _
          (thickenedTopology (β := β) (α := FinFam data I) gm)
          (paramTopology (FinFam data I)) (paramTopology (FinFam data I)) _ _ hlin hsAll_cont
  letI : TopologicalSpace (GWSpace data β I) := τ I
  letI : TopologicalSpace (ChartSpace data β hs I) := chartTop data β hs τ I
  rw [continuous_induced_rng]
  have hcomp_eq : (chartPt data β hs I ∘ chartAct data β hs I γ) =
      (fun x : GWSpace data β I => γ' • x) ∘ chartPt data β hs I := by
    funext y
    change chartPt data β hs I ((chartPt data β hs I).symm _) = _
    rw [Equiv.apply_symm_apply]
    rfl
  rw [hcomp_eq]
  exact hact.comp continuous_induced_dom

end Continuity

end ImplicitAtlas.Impl.Full.GW.ChartEquivariance
