import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness.Cover

/-!
# Node covers with margin for a nodal fibre

Deligne–Mumford 1969, §1, Lemma 1.4; Pardon, arXiv:1309.2370, Appendix B.1.3.

The central fibre is compact.  At a point of the smooth locus the projection is a holomorphic
submersion and there is a product chart; at a node there is a chart in which the projection reads
`(x, y, s) ↦ (x y, s)`.  Both kinds of charts are scaled so that they contain the disc of radius
`3` and finitely many of the unit discs cover all neighbouring fibres.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Limit

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness

variable {g n : ℕ}

/-- A holomorphic chart of a node, in which the family reads `(x, y, s) ↦ (x y, s)`. -/
structure NodeChart (F : CurveFamilyData g n) (b : F.B) (U : Set F.B) where
  k : ℕ
  a : PartialHomeomorph F.T (ℂ × ℂ × (Fin k → ℂ))
  β : PartialHomeomorph F.B (ℂ × (Fin k → ℂ))
  holo : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin k → ℂ)) ω a a.source
  holo_symm : ContMDiffOn 𝓘(ℂ, ℂ × ℂ × (Fin k → ℂ)) 𝓘(ℂ, TotalModel g n) ω a.symm a.target
  holo_β : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × (Fin k → ℂ)) ω β β.source
  holo_β_symm : ContMDiffOn 𝓘(ℂ, ℂ × (Fin k → ℂ)) 𝓘(ℂ, BaseModel g n) ω β.symm β.target
  base : ∀ y ∈ a.source, F.F.proj y ∈ β.source ∧
    β (F.F.proj y) = ((a y).1 * (a y).2.1, (a y).2.2)
  subset_source : U ⊆ β.source
  mem_b : β b = 0
  base_small : ∀ a' ∈ U, ‖(β a').1‖ < 1 ∧ ‖(β a').2‖ < 1
  mem_target : ∀ p : ℂ × ℂ × (Fin k → ℂ), ‖p.1‖ < 3 → ‖p.2.1‖ < 3 → ‖p.2.2‖ < 3 → p ∈ a.target

/-- Finitely many product charts and node charts over one neighbourhood of `b`. -/
structure NodeCover (F : CurveFamilyData g n) (b : F.B) where
  U : Set F.B
  isOpen : IsOpen U
  mem : b ∈ U
  subset_source : U ⊆ (chartAt (BaseModel g n) b).source
  ι : Type
  [finite : Finite ι]
  chart : ι → PartialHomeomorph F.T (BaseModel g n × ℂ)
  holo : ∀ i, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) ω (chart i) (chart i).source
  holo_symm : ∀ i, ContMDiffOn 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) ω
    (chart i).symm (chart i).target
  base : ∀ i, ∀ x ∈ (chart i).source, F.F.proj x ∈ (chartAt (BaseModel g n) b).source ∧
    (chart i x).1 = chartAt (BaseModel g n) b (F.F.proj x)
  mem_target : ∀ i, ∀ a ∈ U, ∀ w ∈ ball (0 : ℂ) 3,
    (chartAt (BaseModel g n) b a, w) ∈ (chart i).target
  κ : Type
  [finiteκ : Finite κ]
  node : κ → NodeChart F b U
  cover : ∀ x : F.T, F.F.proj x ∈ U →
    (∃ i, x ∈ (chart i).source ∧ ‖(chart i x).2‖ < 1) ∨
    (∃ j, x ∈ (node j).a.source ∧ ‖((node j).a x).1‖ < 1 ∧ ‖((node j).a x).2.1‖ < 1)

attribute [instance] NodeCover.finite NodeCover.finiteκ

namespace NodeCover

variable {F : CurveFamilyData g n} {b : F.B}

/-- A lift over `a` read in the `i`-th product chart. -/
def coeff (D : NodeCover F b) (i : D.ι) (a : F.B) (ξ : LiftVec F a)
    (z : (F.geom.norm a).surface.carrier) : BaseModel g n × ℂ :=
  mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (D.chart i)
    ((F.geom.norm a).ν z).val (ξ z)

/-- A lift over `a` read in the `j`-th node chart. -/
def ncoeff (D : NodeCover F b) (j : D.κ) (a : F.B) (ξ : LiftVec F a)
    (z : (F.geom.norm a).surface.carrier) : ℂ × ℂ × (Fin (D.node j).k → ℂ) :=
  mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin (D.node j).k → ℂ)) (D.node j).a
    ((F.geom.norm a).ν z).val (ξ z)

/-- The lift has size at most `M` on the outer discs of radius `2`. -/
def Bound (D : NodeCover F b) (a : F.B) (ξ : LiftVec F a) (M : ℝ) : Prop :=
  (∀ i z, ((F.geom.norm a).ν z).val ∈ (D.chart i).source →
    ‖(D.chart i ((F.geom.norm a).ν z).val).2‖ ≤ 2 → ‖D.coeff i a ξ z‖ ≤ M) ∧
  (∀ j z, ((F.geom.norm a).ν z).val ∈ (D.node j).a.source →
    ‖((D.node j).a ((F.geom.norm a).ν z).val).1‖ ≤ 2 →
    ‖((D.node j).a ((F.geom.norm a).ν z).val).2.1‖ ≤ 2 → ‖D.ncoeff j a ξ z‖ ≤ M)

/-- The lift has size exactly `1` somewhere away from the necks. -/
def UnitWitness (D : NodeCover F b) (a : F.B) (ξ : LiftVec F a) : Prop :=
  (∃ i z, ((F.geom.norm a).ν z).val ∈ (D.chart i).source ∧
    ‖(D.chart i ((F.geom.norm a).ν z).val).2‖ ≤ 1 ∧ ‖D.coeff i a ξ z‖ = 1) ∨
  (∃ j z, ((F.geom.norm a).ν z).val ∈ (D.node j).a.source ∧
    ‖((D.node j).a ((F.geom.norm a).ν z).val).1‖ ≤ 2 ∧
    ‖((D.node j).a ((F.geom.norm a).ν z).val).2.1‖ ≤ 2 ∧
    (1 ≤ ‖((D.node j).a ((F.geom.norm a).ν z).val).1‖ ∨
      1 ≤ ‖((D.node j).a ((F.geom.norm a).ν z).val).2.1‖) ∧
    ‖D.ncoeff j a ξ z‖ = 1)

end NodeCover

/-- A point of the smooth locus is a regular point of the complex projection. -/
theorem surjective_of_mem_smoothLocus (F : CurveFamilyData g n) (y : F.T)
    (hy : y ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) :
    Function.Surjective (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y) := by
  have hd : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y :=
    (F.hol y).mdifferentiableAt le_top
  have h1 := hd.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, BaseModel g n) F.F.proj y
      ((show TotalModel g n →L[ℂ] BaseModel g n from
        mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y).restrictScalars ℝ) := by
    refine ⟨h1.1, ?_⟩
    have h := h1.2
    simp only [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h ⊢
    exact h.restrictScalars ℝ
  have hr : Function.Surjective
      (mfderiv 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, BaseModel g n) F.F.proj y) := hy
  rw [h2.mfderiv] at hr
  exact hr

/-- A node chart at a node of the central fibre, rescaled to contain the polydisc of radius `3`. -/
theorem exists_scaled_node_chart (F : CurveFamilyData g n) (b : F.B) (c : F.T)
    (hc : F.F.proj c = b) (k : ℕ) (a : PartialHomeomorph F.T (ℂ × ℂ × (Fin k → ℂ)))
    (β : PartialHomeomorph F.B (ℂ × (Fin k → ℂ))) (hca : c ∈ a.source) (ha0 : a c = 0)
    (hmaps : MapsTo F.F.proj a.source β.source)
    (h1 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin k → ℂ)) ω a a.source)
    (h2 : ContMDiffOn 𝓘(ℂ, ℂ × ℂ × (Fin k → ℂ)) 𝓘(ℂ, TotalModel g n) ω a.symm a.target)
    (h3 : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × (Fin k → ℂ)) ω β β.source)
    (h4 : ContMDiffOn 𝓘(ℂ, ℂ × (Fin k → ℂ)) 𝓘(ℂ, BaseModel g n) ω β.symm β.target)
    (hrel : ∀ y ∈ a.source, β (F.F.proj y) = ((a y).1 * (a y).2.1, (a y).2.2)) :
    ∃ (a' : PartialHomeomorph F.T (ℂ × ℂ × (Fin k → ℂ)))
      (β' : PartialHomeomorph F.B (ℂ × (Fin k → ℂ))),
      c ∈ a'.source ∧ a' c = 0 ∧ b ∈ β'.source ∧ β' b = 0 ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin k → ℂ)) ω a' a'.source ∧
      ContMDiffOn 𝓘(ℂ, ℂ × ℂ × (Fin k → ℂ)) 𝓘(ℂ, TotalModel g n) ω a'.symm a'.target ∧
      ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × (Fin k → ℂ)) ω β' β'.source ∧
      ContMDiffOn 𝓘(ℂ, ℂ × (Fin k → ℂ)) 𝓘(ℂ, BaseModel g n) ω β'.symm β'.target ∧
      (∀ y ∈ a'.source, F.F.proj y ∈ β'.source ∧
        β' (F.F.proj y) = ((a' y).1 * (a' y).2.1, (a' y).2.2)) ∧
      (∀ p : ℂ × ℂ × (Fin k → ℂ), ‖p.1‖ < 3 → ‖p.2.1‖ < 3 → ‖p.2.2‖ < 3 →
        p ∈ a'.target) := by
  have h0 : (0 : ℂ × ℂ × (Fin k → ℂ)) ∈ a.target := ha0 ▸ a.map_source hca
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 a.open_target _ h0
  set r : ℂ := ((3 / δ : ℝ) : ℂ) with hr
  have hr0 : r ≠ 0 := by
    rw [hr, Ne, Complex.ofReal_eq_zero]
    positivity
  have hrn : ‖r⁻¹‖ = δ / 3 := by
    rw [norm_inv, hr, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_div]
  set S : (ℂ × ℂ × (Fin k → ℂ)) ≃ₜ (ℂ × ℂ × (Fin k → ℂ)) := Homeomorph.smulOfNeZero r hr0
    with hS
  set T : (ℂ × (Fin k → ℂ)) ≃ₜ (ℂ × (Fin k → ℂ)) :=
    (Homeomorph.smulOfNeZero (r ^ 2) (pow_ne_zero 2 hr0)).prodCongr
      (Homeomorph.smulOfNeZero r hr0) with hT
  have hbβ : b ∈ β.source := hc ▸ hmaps hca
  have hβ0 : β b = 0 := by
    rw [← hc, hrel c hca, ha0]
    simp
  refine ⟨a.transHomeomorph S, β.transHomeomorph T, hca, ?_, hbβ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show r • a c = 0
    rw [ha0, smul_zero]
  · show (r ^ 2 • (β b).1, r • (β b).2) = 0
    rw [hβ0]
    exact Prod.ext (smul_zero _) (smul_zero _)
  · have hm : ContMDiff 𝓘(ℂ, ℂ × ℂ × (Fin k → ℂ)) 𝓘(ℂ, ℂ × ℂ × (Fin k → ℂ)) ω
        (fun p : ℂ × ℂ × (Fin k → ℂ) => r • p) := (contDiff_const_smul r).contMDiff
    exact hm.comp_contMDiffOn h1
  · have hm : ContMDiff 𝓘(ℂ, ℂ × ℂ × (Fin k → ℂ)) 𝓘(ℂ, ℂ × ℂ × (Fin k → ℂ)) ω
        (fun p : ℂ × ℂ × (Fin k → ℂ) => r⁻¹ • p) := (contDiff_const_smul r⁻¹).contMDiff
    exact h2.comp hm.contMDiffOn fun p hp => hp
  · have hm : ContDiff ℂ ω (fun p : ℂ × (Fin k → ℂ) => (r ^ 2 • p.1, r • p.2)) :=
      (contDiff_fst.const_smul (r ^ 2)).prod (contDiff_snd.const_smul r)
    exact hm.contMDiff.comp_contMDiffOn h3
  · have hm : ContDiff ℂ ω (fun p : ℂ × (Fin k → ℂ) => ((r ^ 2)⁻¹ • p.1, r⁻¹ • p.2)) :=
      (contDiff_fst.const_smul (r ^ 2)⁻¹).prod (contDiff_snd.const_smul r⁻¹)
    exact h4.comp hm.contMDiff.contMDiffOn fun p hp => hp
  · intro y hy
    refine ⟨hmaps hy, ?_⟩
    show (r ^ 2 • (β (F.F.proj y)).1, r • (β (F.F.proj y)).2) =
      ((r • a y).1 * (r • a y).2.1, (r • a y).2.2)
    rw [hrel y hy]
    refine Prod.ext ?_ rfl
    show r ^ 2 * ((a y).1 * (a y).2.1) = r * (a y).1 * (r * (a y).2.1)
    ring
  · intro p hp1 hp2 hp3
    show r⁻¹ • p ∈ a.target
    apply hball
    rw [mem_ball_zero_iff, norm_smul, hrn]
    have hp : ‖p‖ < 3 := by
      rw [Prod.norm_def, Prod.norm_def]
      exact max_lt hp1 (max_lt hp2 hp3)
    exact lt_of_lt_of_eq (mul_lt_mul_of_pos_left hp (div_pos hδ three_pos))
      (div_mul_cancel₀ δ three_ne_zero)

/-- A nodal fibre has a finite cover by product charts and node charts. -/
theorem exists_node_cover (g n : ℕ) (_hg : stableRange g n) (F : CurveFamilyData g n) (b : F.B)
    (h : ∀ c : F.T, F.F.proj c = b →
      c ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
      ∃ (k : ℕ) (a : PartialHomeomorph F.T (ℂ × ℂ × (Fin k → ℂ)))
        (β : PartialHomeomorph F.B (ℂ × (Fin k → ℂ))),
        c ∈ a.source ∧ a c = 0 ∧ Set.MapsTo F.F.proj a.source β.source ∧
        ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin k → ℂ)) ω a a.source ∧
        ContMDiffOn 𝓘(ℂ, ℂ × ℂ × (Fin k → ℂ)) 𝓘(ℂ, TotalModel g n) ω a.symm a.target ∧
        ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × (Fin k → ℂ)) ω β β.source ∧
        ContMDiffOn 𝓘(ℂ, ℂ × (Fin k → ℂ)) 𝓘(ℂ, BaseModel g n) ω β.symm β.target ∧
        ∀ y ∈ a.source, β (F.F.proj y) = ((a y).1 * (a y).2.1, (a y).2.2)) :
    Nonempty (NodeCover F b) := by
  haveI := F.geom.total_hausdorff
  haveI := F.geom.base_hausdorff
  haveI : LocallyCompactSpace F.B := ChartedSpace.locallyCompactSpace (BaseModel g n) F.B
  set e := chartAt (BaseModel g n) b with he
  -- product charts at smooth points
  let Sm : Type := {y : F.T // F.F.proj y = b ∧
    y ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)}
  let Nd : Type := {y : F.T // F.F.proj y = b ∧
    y ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)}
  have hlocS := fun y : Sm =>
    exists_point_chart F b y.1 y.2.1 (surjective_of_mem_smoothLocus F y.1 y.2.2)
  choose Φ δ hδ hmem hzero hh hhs hbase htgt using hlocS
  -- node charts at the other points
  have hlocN : ∀ y : Nd, ∃ (k : ℕ) (a : PartialHomeomorph F.T (ℂ × ℂ × (Fin k → ℂ)))
      (β : PartialHomeomorph F.B (ℂ × (Fin k → ℂ))),
      y.1 ∈ a.source ∧ a y.1 = 0 ∧ b ∈ β.source ∧ β b = 0 ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin k → ℂ)) ω a a.source ∧
      ContMDiffOn 𝓘(ℂ, ℂ × ℂ × (Fin k → ℂ)) 𝓘(ℂ, TotalModel g n) ω a.symm a.target ∧
      ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × (Fin k → ℂ)) ω β β.source ∧
      ContMDiffOn 𝓘(ℂ, ℂ × (Fin k → ℂ)) 𝓘(ℂ, BaseModel g n) ω β.symm β.target ∧
      (∀ x ∈ a.source, F.F.proj x ∈ β.source ∧
        β (F.F.proj x) = ((a x).1 * (a x).2.1, (a x).2.2)) ∧
      (∀ p : ℂ × ℂ × (Fin k → ℂ), ‖p.1‖ < 3 → ‖p.2.1‖ < 3 → ‖p.2.2‖ < 3 →
        p ∈ a.target) := by
    intro y
    obtain ⟨k, a, β, h0, h1, h2, h3, h4, h5, h6, h7⟩ := h y.1 y.2.1 y.2.2
    exact ⟨k, exists_scaled_node_chart F b y.1 y.2.1 k a β h0 h1 h2 h3 h4 h5 h6 h7⟩
  choose k a β hmemN hzeroN hbβ hβ0 hha hhas hhβ hhβs hrel htgtN using hlocN
  have hfib : IsCompact (F.F.proj ⁻¹' {b}) := F.proper _ isCompact_singleton
  let W : (y : Nd) → Set (ℂ × ℂ × (Fin (k y) → ℂ)) := fun y => {p | ‖p.1‖ < 1 ∧ ‖p.2.1‖ < 1}
  have hW : ∀ y, IsOpen (W y) := fun y =>
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.fst.norm continuous_const)
  let V : Sm ⊕ Nd → Set F.T := Sum.elim
    (fun y => (Φ y).source ∩ (fun x => ‖(Φ y x).2‖) ⁻¹' Iio 1)
    (fun y => (a y).source ∩ a y ⁻¹' W y)
  have hV : ∀ y, IsOpen (V y) := by
    rintro (y | y)
    · exact ((Φ y).continuousOn.snd.norm).isOpen_inter_preimage (Φ y).open_source isOpen_Iio
    · exact (a y).continuousOn.isOpen_inter_preimage (a y).open_source (hW y)
  have hcov : F.F.proj ⁻¹' {b} ⊆ ⋃ y, V y := by
    intro x hx
    by_cases hs : x ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)
    · refine mem_iUnion.2 ⟨Sum.inl ⟨x, hx, hs⟩, hmem _, ?_⟩
      show ‖(Φ ⟨x, hx, hs⟩ x).2‖ < 1
      rw [hzero ⟨x, hx, hs⟩, norm_zero]
      exact zero_lt_one
    · refine mem_iUnion.2 ⟨Sum.inr ⟨x, hx, hs⟩, hmemN _, ?_⟩
      show ‖(a ⟨x, hx, hs⟩ x).1‖ < 1 ∧ ‖(a ⟨x, hx, hs⟩ x).2.1‖ < 1
      rw [hzeroN ⟨x, hx, hs⟩]
      simp
  obtain ⟨t, ht⟩ := hfib.elim_finite_subcover V hV hcov
  obtain ⟨K, hK, hbK⟩ := exists_compact_mem_nhds b
  set O : Set F.T := ⋃ y ∈ t, V y with hOdef
  have hO : IsOpen O := isOpen_biUnion fun y _ => hV y
  have hC : IsCompact (F.F.proj '' (F.F.proj ⁻¹' K ∩ Oᶜ)) :=
    ((F.proper K hK).inter_right hO.isClosed_compl).image F.F.proj_continuous
  have hbC : b ∉ F.F.proj '' (F.F.proj ⁻¹' K ∩ Oᶜ) := by
    rintro ⟨x, ⟨_, hxO⟩, hx⟩
    exact hxO (ht hx)
  have : Finite {y : Sm // Sum.inl y ∈ t} :=
    Finite.of_injective (β := t) (fun i => ⟨Sum.inl i.1, i.2⟩)
    (fun i j hij => Subtype.ext (Sum.inl_injective (congrArg Subtype.val hij)))
  have : Finite {y : Nd // Sum.inr y ∈ t} :=
    Finite.of_injective (β := t) (fun i => ⟨Sum.inr i.1, i.2⟩)
    (fun i j hij => Subtype.ext (Sum.inr_injective (congrArg Subtype.val hij)))
  let Z : (y : Nd) → Set (ℂ × (Fin (k y) → ℂ)) := fun y => {p | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1}
  have hZ : ∀ y, IsOpen (Z y) := fun y =>
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  set U : Set F.B := (interior K ∩ (F.F.proj '' (F.F.proj ⁻¹' K ∩ Oᶜ))ᶜ) ∩
    (e.source ∩ ((⋂ i : {y : Sm // Sum.inl y ∈ t}, e.source ∩ e ⁻¹' ball (e b) (δ i.1)) ∩
      (⋂ j : {y : Nd // Sum.inr y ∈ t}, (β j.1).source ∩ β j.1 ⁻¹' Z j.1))) with hUdef
  have hU : IsOpen U :=
    (isOpen_interior.inter hC.isClosed.isOpen_compl).inter
      (e.open_source.inter
        ((isOpen_iInter_of_finite fun i : {y : Sm // Sum.inl y ∈ t} => e.isOpen_inter_preimage isOpen_ball).inter
          (isOpen_iInter_of_finite fun j : {y : Nd // Sum.inr y ∈ t} =>
            (β j.1).continuousOn.isOpen_inter_preimage (β j.1).open_source (hZ j.1))))
  have hbU : b ∈ U := by
    refine ⟨⟨mem_interior_iff_mem_nhds.2 hbK, hbC⟩, mem_chart_source _ b, ?_, ?_⟩
    · exact mem_iInter.2 fun i => ⟨mem_chart_source _ b, mem_ball_self (hδ i.1)⟩
    · refine mem_iInter.2 fun j => ⟨hbβ j.1, ?_⟩
      show ‖(β j.1 b).1‖ < 1 ∧ ‖(β j.1 b).2‖ < 1
      rw [hβ0 j.1]
      simp
  have hUN : ∀ j : {y : Nd // Sum.inr y ∈ t}, ∀ a' ∈ U, a' ∈ (β j.1).source ∩ β j.1 ⁻¹' Z j.1 := by
    intro j a' ha'
    have h : a' ∈ ⋂ j : {y : Nd // Sum.inr y ∈ t}, (β j.1).source ∩ β j.1 ⁻¹' Z j.1 := ha'.2.2.2
    exact mem_iInter.1 h j
  refine ⟨{
    U := U
    isOpen := hU
    mem := hbU
    subset_source := fun a' ha' => ha'.2.1
    ι := {y : Sm // Sum.inl y ∈ t}
    chart := fun i => Φ i.1
    holo := fun i => hh i.1
    holo_symm := fun i => hhs i.1
    base := fun i => hbase i.1
    mem_target := fun i a' ha' w hw => htgt i.1 ⟨(mem_iInter.1 ha'.2.2.1 i).2, hw⟩
    κ := {y : Nd // Sum.inr y ∈ t}
    node := fun j => {
      k := k j.1
      a := a j.1
      β := β j.1
      holo := hha j.1
      holo_symm := hhas j.1
      holo_β := hhβ j.1
      holo_β_symm := hhβs j.1
      base := hrel j.1
      subset_source := fun a' ha' => (hUN j a' ha').1
      mem_b := hβ0 j.1
      base_small := fun a' ha' => (hUN j a' ha').2
      mem_target := htgtN j.1 }
    cover := ?_ }⟩
  intro x hx
  have hxO : x ∈ O := by
    by_contra hxO
    exact hx.1.2 ⟨x, ⟨interior_subset (s := K) hx.1.1, hxO⟩, rfl⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hxO
  rcases y with y | y
  · exact Or.inl ⟨⟨y, hy⟩, hxy.1, hxy.2⟩
  · exact Or.inr ⟨⟨y, hy⟩, hxy.1, hxy.2⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Limit
