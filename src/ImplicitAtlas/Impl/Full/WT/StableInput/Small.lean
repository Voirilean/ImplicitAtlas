import ImplicitAtlas.Specs.Full.DM.GromovBasis

/-!
# WT01: the Deligne–Mumford coarse space is small

A marked nodal curve is compact and locally modelled on `ℂ`, so its underlying sets have at most
the cardinality of the continuum. Transporting all its structure to subsets of `ℝ` shows that the
isomorphism classes of stable curves form a set of the base universe. This is what allows the
singular chains of the coarse space to be taken.
-/

open CategoryTheory
open scoped Manifold ContDiff Cardinal

noncomputable section

namespace ImplicitAtlas.Full.WT

open GW

section Transport

variable (Γ : NodalCurve) {N' C' : Type} (eN : Γ.N ≃ N') (eC : Γ.C ≃ C')

/-- The topology on `N'` making `eN` a homeomorphism. -/
def topN : TopologicalSpace N' := TopologicalSpace.induced eN.symm inferInstance

/-- The topology on `C'` making `eC` a homeomorphism. -/
def topC : TopologicalSpace C' := TopologicalSpace.induced eC.symm inferInstance

/-- `eN⁻¹` as a homeomorphism. -/
def homN : @Homeomorph N' Γ.N (topN Γ eN) Γ.instTopN :=
  letI := topN Γ eN
  { toEquiv := eN.symm
    continuous_toFun := continuous_induced_dom
    continuous_invFun := by
      refine continuous_induced_rng.2 ?_
      have h : (eN.symm ∘ eN.symm.invFun) = id := funext fun x => eN.symm_apply_apply x
      rw [h]
      exact continuous_id }

/-- `eC⁻¹` as a homeomorphism. -/
def homC : @Homeomorph C' Γ.C (topC Γ eC) Γ.instTopC :=
  letI := topC Γ eC
  { toEquiv := eC.symm
    continuous_toFun := continuous_induced_dom
    continuous_invFun := by
      refine continuous_induced_rng.2 ?_
      have h : (eC.symm ∘ eC.symm.invFun) = id := funext fun x => eC.symm_apply_apply x
      rw [h]
      exact continuous_id }

/-- Charts of a complex curve pulled back along a homeomorphism. -/
def pullCharts {N N' : Type} [TopologicalSpace N] [TopologicalSpace N'] [ChartedSpace ℂ N]
    (h : N' ≃ₜ N) : ChartedSpace ℂ N' where
  atlas := (fun e => h.toPartialHomeomorph.trans e) '' atlas ℂ N
  chartAt x := h.toPartialHomeomorph.trans (chartAt ℂ (h x))
  mem_chart_source x := by simp
  chart_mem_atlas x := ⟨_, chart_mem_atlas ℂ (h x), rfl⟩

theorem pullCharts_manifold {N N' : Type} [TopologicalSpace N] [TopologicalSpace N']
    [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N] (h : N' ≃ₜ N) :
    letI := pullCharts h
    IsManifold 𝓘(ℂ, ℂ) ω N' := by
  letI := pullCharts h
  have key : HasGroupoid N' (contDiffGroupoid ω 𝓘(ℂ, ℂ)) := by
    refine ⟨fun {e e'} he he' => ?_⟩
    obtain ⟨a, ha, rfl⟩ := he
    obtain ⟨b, hb, rfl⟩ := he'
    have hab : a.symm.trans b ∈ contDiffGroupoid ω 𝓘(ℂ, ℂ) :=
      HasGroupoid.compatible ha hb
    refine (contDiffGroupoid ω 𝓘(ℂ, ℂ)).mem_of_eqOnSource hab ⟨?_, fun z _ => ?_⟩
    · ext z
      simp
    · simp
  exact { key with }

theorem pullCharts_contMDiff {N N' : Type} [TopologicalSpace N] [TopologicalSpace N']
    [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N] (h : N' ≃ₜ N) :
    letI := pullCharts h
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h ∧ ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h.symm := by
  letI := pullCharts h
  constructor
  · intro y
    refine contMDiffAt_iff.2 ⟨h.continuous.continuousAt, ?_⟩
    refine contDiffWithinAt_id.congr_of_eventuallyEq ?_ ?_
    · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℂ, ℂ)) y] with z hz
      have hz' : z ∈ (chartAt ℂ (h y)).target := by
        have : z ∈ (h.toPartialHomeomorph.trans (chartAt ℂ (h y))).target := by
          simpa only [extChartAt, PartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
            PartialEquiv.trans_refl] using hz
        simpa using this
      change chartAt ℂ (h y) (h (h.symm ((chartAt ℂ (h y)).symm z))) = z
      rw [h.apply_symm_apply]
      exact (chartAt ℂ (h y)).right_inv hz'
    · change chartAt ℂ (h y) (h (h.symm ((chartAt ℂ (h y)).symm (chartAt ℂ (h y) (h y))))) =
        chartAt ℂ (h y) (h y)
      rw [h.apply_symm_apply, (chartAt ℂ (h y)).left_inv (mem_chart_source ℂ (h y))]
  · intro x
    refine contMDiffAt_iff.2 ⟨h.symm.continuous.continuousAt, ?_⟩
    refine contDiffWithinAt_id.congr_of_eventuallyEq ?_ ?_
    · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℂ, ℂ)) x] with z hz
      have hz' : z ∈ (chartAt ℂ x).target := by
        simpa only [extChartAt, PartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
          PartialEquiv.trans_refl] using hz
      change chartAt ℂ (h (h.symm x)) (h (h.symm ((chartAt ℂ x).symm z))) = z
      rw [h.apply_symm_apply, h.apply_symm_apply]
      exact (chartAt ℂ x).right_inv hz'
    · change chartAt ℂ (h (h.symm x)) (h (h.symm ((chartAt ℂ x).symm (chartAt ℂ x x)))) =
        chartAt ℂ x x
      rw [h.apply_symm_apply, h.apply_symm_apply,
        (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]

/-- Transport of a nodal curve along equivalences of its underlying sets. -/
def transportCurve : NodalCurve :=
  letI := topN Γ eN
  letI := topC Γ eC
  letI : T2Space N' := (homN Γ eN).symm.t2Space
  letI : CompactSpace N' := (homN Γ eN).symm.compactSpace
  letI := pullCharts (homN Γ eN)
  letI := pullCharts_manifold (homN Γ eN)
  { N := N'
    C := C'
    ν := fun x => eC (Γ.ν (eN.symm x))
    isQuotientMap :=
      ((homC Γ eC).symm.isQuotientMap.comp Γ.isQuotientMap).comp (homN Γ eN).isQuotientMap
    fibre_le_two := fun a b c hab hac => by
      rcases Γ.fibre_le_two _ _ _ (eC.injective hab) (eC.injective hac) with h | h | h
      · exact Or.inl (eN.symm.injective h)
      · exact Or.inr (Or.inl (eN.symm.injective h))
      · exact Or.inr (Or.inr (eN.symm.injective h))
    nodes_finite := by
      refine (Γ.nodes_finite.image eC).subset ?_
      rintro c ⟨a, b, hne, ha, hb⟩
      refine ⟨eC.symm c, ⟨eN.symm a, eN.symm b, fun h => hne (eN.symm.injective h), ?_, ?_⟩,
        eC.apply_symm_apply c⟩
      · exact eC.injective (by rw [eC.apply_symm_apply]; exact ha)
      · exact eC.injective (by rw [eC.apply_symm_apply]; exact hb)
    connected :=
      haveI := Γ.connected
      (homC Γ eC).symm.surjective.connectedSpace (homC Γ eC).symm.continuous }

theorem transport_nodes :
    (transportCurve Γ eN eC).nodes = eC '' Γ.nodes := by
  ext c
  constructor
  · rintro ⟨a, b, hne, ha, hb⟩
    refine ⟨eC.symm c, ⟨eN.symm a, eN.symm b, fun h => hne (eN.symm.injective h), ?_, ?_⟩,
      eC.apply_symm_apply c⟩
    · exact eC.injective (by rw [eC.apply_symm_apply]; exact ha)
    · exact eC.injective (by rw [eC.apply_symm_apply]; exact hb)
  · rintro ⟨d, ⟨a, b, hne, ha, hb⟩, rfl⟩
    refine ⟨eN a, eN b, fun h => hne (eN.injective h), ?_, ?_⟩
    · change eC (Γ.ν (eN.symm (eN a))) = eC d
      rw [eN.symm_apply_apply, ha]
    · change eC (Γ.ν (eN.symm (eN b))) = eC d
      rw [eN.symm_apply_apply, hb]

end Transport

section Components

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (h : A ≃ₜ B)

theorem image_component (a : A) : h '' connectedComponent a = connectedComponent (h a) := by
  refine Set.Subset.antisymm (h.continuous.image_connectedComponent_subset a) fun y hy => ?_
  have := h.symm.continuous.image_connectedComponent_subset (h a) ⟨y, hy, rfl⟩
  rw [h.symm_apply_apply] at this
  exact ⟨h.symm y, this, h.apply_symm_apply y⟩

/-- Connected components of homeomorphic spaces correspond. -/
def componentsEquiv : ConnectedComponents A ≃ ConnectedComponents B :=
  Quotient.congr h.toEquiv fun a b => by
    change connectedComponent a = connectedComponent b ↔
      connectedComponent (h a) = connectedComponent (h b)
    rw [← image_component h a, ← image_component h b]
    exact (h.injective.image_injective.eq_iff).symm

theorem componentsEquiv_mk (a : A) :
    componentsEquiv h (ConnectedComponents.mk a) = ConnectedComponents.mk (h a) := rfl

/-- The components themselves are homeomorphic. -/
def componentHomeo (K : ConnectedComponents A) :
    (ConnectedComponents.mk ⁻¹' {K} : Set A) ≃ₜ
      (ConnectedComponents.mk ⁻¹' {componentsEquiv h K} : Set B) :=
  have hiff : ∀ a : A, a ∈ (ConnectedComponents.mk ⁻¹' {K} : Set A) ↔
      h a ∈ (ConnectedComponents.mk ⁻¹' {componentsEquiv h K} : Set B) := fun a => by
    change ConnectedComponents.mk a = K ↔ ConnectedComponents.mk (h a) = componentsEquiv h K
    rw [← componentsEquiv_mk h a]
    exact (componentsEquiv h).injective.eq_iff.symm
  { toEquiv := h.toEquiv.subtypeEquiv hiff
    continuous_toFun := (h.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (h.symm.continuous.comp continuous_subtype_val).subtype_mk _ }

theorem finrank_HQ_congr {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (h : A ≃ₜ B) :
    Module.finrank ℚ (VFC.HQ 1 A) = Module.finrank ℚ (VFC.HQ 1 B) :=
  ((VFC.rationalH 1).mapIso (TopCat.isoOfHomeo (X := TopCat.of A) (Y := TopCat.of B)
    h)).toLinearEquiv.finrank_eq

end Components

section Genus

variable (Γ : NodalCurve) {N' C' : Type} (eN : Γ.N ≃ N') (eC : Γ.C ≃ C')

theorem transport_genus :
    (transportCurve Γ eN eC).arithmeticGenus = Γ.arithmeticGenus := by
  letI := topN Γ eN
  let h : @Homeomorph Γ.N (transportCurve Γ eN eC).N Γ.instTopN
      (transportCurve Γ eN eC).instTopN := (homN Γ eN).symm
  have hg : ∀ K : ConnectedComponents Γ.N,
      (transportCurve Γ eN eC).componentGenus (componentsEquiv h K) = Γ.componentGenus K :=
    fun K => congrArg (· / 2) (finrank_HQ_congr (componentHomeo h K)).symm
  have h1 : (∑ᶠ K : ConnectedComponents (transportCurve Γ eN eC).N,
        ((transportCurve Γ eN eC).componentGenus K : ℤ)) =
      ∑ᶠ K : ConnectedComponents Γ.N, (Γ.componentGenus K : ℤ) := by
    rw [← finsum_comp_equiv (componentsEquiv h)]
    exact finsum_congr fun K => by rw [hg]
  have h2 : (transportCurve Γ eN eC).numNodes = Γ.numNodes := by
    unfold NodalCurve.numNodes
    rw [transport_nodes]
    exact Set.ncard_image_of_injective _ eC.injective
  have h3 : (transportCurve Γ eN eC).numComponents = Γ.numComponents :=
    (Nat.card_congr (componentsEquiv h)).symm
  unfold NodalCurve.arithmeticGenus
  rw [h1, h2, h3]

end Genus

section Marked

variable {g n : ℕ} (A : MarkedCurve g n) {N' C' : Type} (eN : A.curve.N ≃ N')
  (eC : A.curve.C ≃ C')

/-- Transport of a marked curve. -/
def transportMarked : MarkedCurve g n where
  curve := transportCurve A.curve eN eC
  mark i := eC (A.mark i)
  legal := by
    refine ⟨eC.injective.comp A.legal.1, fun i ⟨a, b, hne, ha, hb⟩ => A.legal.2 i ?_⟩
    refine ⟨eN.symm a, eN.symm b, fun h => hne (eN.symm.injective h), ?_, ?_⟩
    · exact eC.injective ha
    · exact eC.injective hb
  genus_eq := (transport_genus A.curve eN eC).trans A.genus_eq

/-- The transported curve is isomorphic to the original one. -/
def transportIso : MarkedCurve.Iso A (transportMarked A eN eC) where
  lift :=
    letI := topN A.curve eN
    letI := pullCharts (homN A.curve eN)
    { toEquiv := eN
      contMDiff_toFun := (pullCharts_contMDiff (homN A.curve eN)).2
      contMDiff_invFun := (pullCharts_contMDiff (homN A.curve eN)).1 }
  hom := eC
  hom_ν a := by
    change eC (A.curve.ν a) = eC (A.curve.ν (eN.symm (eN a)))
    rw [eN.symm_apply_apply]
  hom_mark _ := rfl

end Marked

/-! ### Smallness -/

theorem continuum_embedding (N : Type) [TopologicalSpace N] [CompactSpace N]
    [ChartedSpace ℂ N] : Nonempty (N ↪ ℝ) := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : N => (chartAt ℂ x).source)
    (fun x => (chartAt ℂ x).open_source)
    (fun x _ => Set.mem_iUnion.2 ⟨x, mem_chart_source ℂ x⟩)
  have hc : ∀ y : N, ∃ x : t, y ∈ (chartAt ℂ x.1).source := fun y => by
    obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
    exact ⟨⟨x, hx⟩, hy⟩
  choose c hc using hc
  let k : t ≃ Fin t.card := t.equivFin
  have h1 : Function.Injective fun y => (((k (c y)).val : ℂ), chartAt ℂ (c y).1 y) := by
    intro y z h
    have hk : c y = c z := k.injective (Fin.ext (Nat.cast_injective (congrArg Prod.fst h)))
    have h2 := congrArg Prod.snd h
    change chartAt ℂ (c y).1 y = chartAt ℂ (c z).1 z at h2
    rw [← hk] at h2
    exact (chartAt ℂ (c y).1).injOn (hc y) (hk ▸ hc z) h2
  have h3 : Nonempty (ℂ × ℂ ↪ ℝ) := by
    refine Cardinal.le_def _ _ |>.1 (le_of_eq ?_)
    have hℂ : #ℂ = 𝔠 := by
      rw [Cardinal.mk_congr Complex.equivRealProd, Cardinal.mk_prod, Cardinal.mk_real,
        Cardinal.lift_continuum, Cardinal.continuum_mul_self]
    rw [Cardinal.mk_prod, hℂ, Cardinal.mk_real, Cardinal.lift_continuum,
      Cardinal.continuum_mul_self]
  obtain ⟨f⟩ := h3
  exact ⟨⟨fun y => f (((k (c y)).val : ℂ), chartAt ℂ (c y).1 y), f.injective.comp h1⟩⟩

/-- A marked curve whose underlying sets are subsets of `ℝ`, with all its structure. -/
structure CurveCode (g n : ℕ) : Type where
  S : Set ℝ
  T : Set ℝ
  topN : TopologicalSpace S
  t2N : @T2Space S topN
  compactN : @CompactSpace S topN
  chartedN : @ChartedSpace ℂ _ S topN
  manifoldN : @IsManifold ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ, ℂ) ω S topN chartedN
  topC : TopologicalSpace T
  ν : S → T
  isQuotientMap : @Topology.IsQuotientMap S T topN topC ν
  fibre_le_two : ∀ a b c : S, ν a = ν b → ν a = ν c → a = b ∨ a = c ∨ b = c
  nodes_finite : {c : T | ∃ a b : S, a ≠ b ∧ ν a = c ∧ ν b = c}.Finite
  connected : @ConnectedSpace T topC
  mark : Fin n → T
  legal : legalMarks ν mark
  genus_eq : ({ N := S, instTopN := topN, instT2N := t2N, instCompactN := compactN,
                instChartedN := chartedN, instManifoldN := manifoldN, C := T, instTopC := topC,
                ν := ν, isQuotientMap := isQuotientMap, fibre_le_two := fibre_le_two,
                nodes_finite := nodes_finite, connected := connected } : NodalCurve).arithmeticGenus
      = g

/-- The marked curve described by a code. -/
def CurveCode.curve {g n : ℕ} (c : CurveCode g n) : MarkedCurve g n where
  curve :=
    { N := c.S, instTopN := c.topN, instT2N := c.t2N, instCompactN := c.compactN,
      instChartedN := c.chartedN, instManifoldN := c.manifoldN, C := c.T, instTopC := c.topC,
      ν := c.ν, isQuotientMap := c.isQuotientMap, fibre_le_two := c.fibre_le_two,
      nodes_finite := c.nodes_finite, connected := c.connected }
  mark := c.mark
  legal := c.legal
  genus_eq := c.genus_eq

/-- Every marked curve is isomorphic to one described by a code. -/
theorem exists_code {g n : ℕ} (A : MarkedCurve g n) :
    ∃ c : CurveCode g n, Nonempty (MarkedCurve.Iso A c.curve) := by
  obtain ⟨f⟩ := continuum_embedding A.curve.N
  have hC : Nonempty (A.curve.C ↪ ℝ) :=
    ⟨(Function.Embedding.mk _ (Function.injective_surjInv A.curve.ν_surjective)).trans f⟩
  obtain ⟨f'⟩ := hC
  let A' := transportMarked A (Equiv.ofInjective f f.injective) (Equiv.ofInjective f' f'.injective)
  exact ⟨⟨Set.range f, Set.range f', A'.curve.instTopN, A'.curve.instT2N, A'.curve.instCompactN,
    A'.curve.instChartedN, A'.curve.instManifoldN, A'.curve.instTopC, A'.curve.ν,
    A'.curve.isQuotientMap, A'.curve.fibre_le_two, A'.curve.nodes_finite, A'.curve.connected,
    A'.mark, A'.legal, A'.genus_eq⟩,
    ⟨transportIso A _ _⟩⟩

/-- **The Deligne–Mumford coarse space is small.** -/
instance small_stableClasses (g n : ℕ) : Small.{0} (DM.StableClasses g n) := by
  classical
  let Code := {c : CurveCode g n // DM.IsStable (DM.markedRelation g n) c.curve}
  let q : Code → DM.StableClasses g n := fun c =>
    DM.DMcoarsePoint (DM.markedRelation g n) ⟨c.1.curve, c.2⟩
  refine small_of_surjective (f := q) fun x => ?_
  induction x using Quotient.inductionOn with
  | h A =>
    obtain ⟨c, ⟨e⟩⟩ := exists_code A.1
    have hA : Finite (DM.automorphismGroup (DM.markedRelation g n) A.1) := A.2
    have hc : DM.IsStable (DM.markedRelation g n) c.curve :=
      Finite.of_surjective _ (DM.conjugateWith_surjective (DM.markedRelation g n)
        (a := A.1) (b := c.curve) e.hom (Set.mem_range.2 ⟨e, rfl⟩) e.hom_mark)
    refine ⟨⟨c, hc⟩, Quotient.sound ?_⟩
    exact ⟨e.symm.hom, Set.mem_range.2 ⟨e.symm, rfl⟩, e.symm.hom_mark⟩

end ImplicitAtlas.Full.WT

end
