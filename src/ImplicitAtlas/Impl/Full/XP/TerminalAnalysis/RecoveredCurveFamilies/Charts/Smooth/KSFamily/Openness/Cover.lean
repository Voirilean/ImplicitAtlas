import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness.Regular

/-!
# Finitely many product charts with margin around a fibre

Deligne–Mumford 1969, §1; Pardon, arXiv:1309.2370, Appendix B.1.3.

The projection of a node-free curve family is a holomorphic submersion, so the inverse function
theorem gives holomorphic product charts `(base coordinate, fibre coordinate)` at every point of a
fibre.  Fibre coordinates are scaled so that each chart contains the disc of radius `3` and the
discs of radius `1` cover.  Properness gives one base neighbourhood serving finitely many charts.

`ProductCover.coeff`, `Bound` and `UnitWitness` are the normalised size of a lift, shared by the
rescaling and limit arguments.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

variable {g n : ℕ}

/-- Finitely many holomorphic product charts over one neighbourhood of `b`. -/
structure ProductCover (F : CurveFamilyData g n) (b : F.B) where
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
  cover : ∀ x : F.T, F.F.proj x ∈ U → ∃ i, x ∈ (chart i).source ∧ ‖(chart i x).2‖ < 1

attribute [instance] ProductCover.finite

namespace ProductCover

variable {F : CurveFamilyData g n} {b : F.B}

/-- A lift over `a` read in the `i`-th product chart. -/
def coeff (D : ProductCover F b) (i : D.ι) (a : F.B) (ξ : LiftVec F a)
    (z : (F.geom.norm a).surface.carrier) : BaseModel g n × ℂ :=
  mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (D.chart i)
    ((F.geom.norm a).ν z).val (ξ z)

end ProductCover

/-- The lift has size at most `M` on the outer discs of radius `2`. -/
def Bound {F : CurveFamilyData g n} {b : F.B} (D : ProductCover F b) (a : F.B) (ξ : LiftVec F a)
    (M : ℝ) : Prop :=
  ∀ i z, ((F.geom.norm a).ν z).val ∈ (D.chart i).source →
    ‖(D.chart i ((F.geom.norm a).ν z).val).2‖ ≤ 2 → ‖D.coeff i a ξ z‖ ≤ M

/-- The lift has size exactly `1` somewhere on the inner discs of radius `1`. -/
def UnitWitness {F : CurveFamilyData g n} {b : F.B} (D : ProductCover F b) (a : F.B)
    (ξ : LiftVec F a) : Prop :=
  ∃ i z, ((F.geom.norm a).ν z).val ∈ (D.chart i).source ∧
    ‖(D.chart i ((F.geom.norm a).ν z).val).2‖ ≤ 1 ∧ ‖D.coeff i a ξ z‖ = 1

/-- One product chart at a regular point of the fibre over `b`. -/
theorem exists_point_chart (F : CurveFamilyData g n) (b : F.B) (y : F.T) (hy : F.F.proj y = b)
    (hsurj : Function.Surjective
      (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y)) :
    ∃ (Φ : PartialHomeomorph F.T (BaseModel g n × ℂ)) (δ : ℝ), 0 < δ ∧ y ∈ Φ.source ∧
      (Φ y).2 = 0 ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) ω Φ Φ.source ∧
      ContMDiffOn 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) ω Φ.symm Φ.target ∧
      (∀ x ∈ Φ.source, F.F.proj x ∈ (chartAt (BaseModel g n) b).source ∧
        (Φ x).1 = chartAt (BaseModel g n) b (F.F.proj x)) ∧
      ball (chartAt (BaseModel g n) b b) δ ×ˢ ball (0 : ℂ) 3 ⊆ Φ.target := by
  set φ := chartAt (TotalModel g n) y with hφ
  set e := chartAt (BaseModel g n) b with he
  set x0 := φ y with hx0def
  set f : TotalModel g n → BaseModel g n := fun z => e (F.F.proj (φ.symm z)) with hfdef
  set W0 : Set (TotalModel g n) := φ.target ∩ φ.symm ⁻¹' (F.F.proj ⁻¹' e.source) with hW0def
  have hW0 : IsOpen W0 :=
    φ.isOpen_inter_preimage_symm (e.open_source.preimage F.F.proj_continuous)
  have hysrc : y ∈ φ.source := mem_chart_source _ y
  have hbsrc : b ∈ e.source := mem_chart_source _ b
  have hx0 : x0 ∈ W0 := by
    refine ⟨φ.map_source hysrc, ?_⟩
    show F.F.proj (φ.symm (φ y)) ∈ e.source
    rw [φ.left_inv hysrc, hy]
    exact hbsrc
  have hf : ContDiffOn ℂ ω f W0 := by
    have h1 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) ω
        (fun z => F.F.proj (φ.symm z)) W0 :=
      (F.hol.comp_contMDiffOn (contMDiffOn_chart_symm (x := y))).mono inter_subset_left
    have h2 : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω e e.source :=
      contMDiffOn_chart
    exact (h2.comp h1 (fun z hz => hz.2)).contDiffOn
  have hfd : mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y = fderiv ℂ f x0 := by
    subst hy
    rw [((F.hol y).mdifferentiableAt le_top).mfderiv]
    simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    rfl
  set L0 : TotalModel g n →L[ℂ] BaseModel g n := fderiv ℂ f x0 with hL0
  have hL0s : Function.Surjective L0 := by
    rw [hfd] at hsurj
    exact hsurj
  have hker : Module.finrank ℂ (LinearMap.ker L0.toLinearMap) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker L0.toLinearMap
    have hrange : LinearMap.range L0.toLinearMap = ⊤ :=
      LinearMap.range_eq_top.2 (show Function.Surjective L0.toLinearMap from hL0s)
    rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
    omega
  have hkne : LinearMap.ker L0.toLinearMap ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hker
    exact zero_ne_one hker
  obtain ⟨k, hk, hk0⟩ := (Submodule.ne_bot_iff _).1 hkne
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hk0
  set lam : TotalModel g n →L[ℂ] ℂ := ContinuousLinearMap.proj j with hlam
  set L : TotalModel g n →L[ℂ] BaseModel g n × ℂ := L0.prod lam with hL
  have hinj : Function.Injective L.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hx1 : L0 x = 0 := congrArg Prod.fst hx
    have hx2 : x j = 0 := congrArg Prod.snd hx
    have hk' : (⟨k, hk⟩ : LinearMap.ker L0.toLinearMap) ≠ 0 := by
      intro h
      exact hk0 (congrArg Subtype.val h)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hk').1 hker ⟨x, hx1⟩
    have hc' : c • k = x := congrArg Subtype.val hc
    have : c * k j = 0 := by
      rw [← hx2, ← hc']
      rfl
    rcases mul_eq_zero.1 this with h | h
    · rw [← hc', h, zero_smul]
    · exact absurd h hj
  have hdim : Module.finrank ℂ (TotalModel g n) = Module.finrank ℂ (BaseModel g n × ℂ) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun, Module.finrank_self]
  set Le : TotalModel g n ≃L[ℂ] BaseModel g n × ℂ :=
    (LinearMap.linearEquivOfInjective L.toLinearMap hinj hdim).toContinuousLinearEquiv with hLe
  have hLeL : (Le : TotalModel g n →L[ℂ] BaseModel g n × ℂ) = L := by
    ext1 x
    rfl
  set G : TotalModel g n → BaseModel g n × ℂ := fun z => (f z, lam z - lam x0) with hGdef
  have hG : ContDiffOn ℂ ω G W0 :=
    hf.prod (lam.contDiff.sub contDiff_const).contDiffOn
  have hfs : HasStrictFDerivAt f L0 x0 :=
    (hf.contDiffAt (hW0.mem_nhds hx0)).hasStrictFDerivAt le_top
  have hGs : HasStrictFDerivAt G (Le : TotalModel g n →L[ℂ] BaseModel g n × ℂ) x0 := by
    rw [hLeL]
    exact hfs.prod (lam.hasStrictFDerivAt.sub_const _)
  set Θ0 : PartialHomeomorph (TotalModel g n) (BaseModel g n × ℂ) :=
    hGs.toPartialHomeomorph G with hΘ0
  set W : Set (TotalModel g n) := W0 ∩ fderiv ℂ G ⁻¹'
    range ((↑) : (TotalModel g n ≃L[ℂ] BaseModel g n × ℂ) →
      (TotalModel g n →L[ℂ] BaseModel g n × ℂ)) with hWdef
  have hW : IsOpen W :=
    (hG.continuousOn_fderiv_of_isOpen hW0 le_top).isOpen_inter_preimage hW0
      ContinuousLinearEquiv.isOpen
  have hx0W : x0 ∈ W := ⟨hx0, Le, (hGs.hasFDerivAt.fderiv).symm⟩
  set Θ := Θ0.restrOpen W hW with hΘ
  have hΘcoe : ∀ z, Θ z = G z := fun z => rfl
  have hx0Θ : x0 ∈ Θ.source := ⟨hGs.mem_toPartialHomeomorph_source, hx0W⟩
  have hsymm : ∀ p ∈ Θ.target, ContDiffAt ℂ ω Θ.symm p := by
    intro p hp
    have hq : Θ.symm p ∈ W := (Θ.map_target hp).2
    obtain ⟨A, hA⟩ := hq.2
    have hc : ContDiffAt ℂ ω G (Θ.symm p) := hG.contDiffAt (hW0.mem_nhds hq.1)
    refine Θ.contDiffAt_symm (f₀' := A) hp ?_ hc
    rw [hA]
    exact (hc.differentiableAt le_top).hasFDerivAt
  have hGx0 : G x0 = (e b, 0) := by
    have : f x0 = e b := by
      show e (F.F.proj (φ.symm (φ y))) = e b
      rw [φ.left_inv hysrc, hy]
    simp [hGdef, this]
  have htgt : (e b, (0 : ℂ)) ∈ Θ.target := by
    rw [← hGx0]
    exact Θ.map_source hx0Θ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 Θ.open_target _ htgt
  set r : ℂ := ((ε / 3 : ℝ) : ℂ) with hr
  have hr0 : r ≠ 0 := by
    rw [hr, Ne, Complex.ofReal_eq_zero]
    positivity
  have hrn : ‖r‖ = ε / 3 := by
    rw [hr, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  set S : (BaseModel g n × ℂ) ≃ₜ (BaseModel g n × ℂ) :=
    (Homeomorph.refl _).prodCongr (Homeomorph.mulRight₀ r⁻¹ (inv_ne_zero hr0)) with hS
  set Φ := (φ.trans Θ).trans S.toPartialHomeomorph with hΦ
  have hΦapp : ∀ x, Φ x = ((G (φ x)).1, (G (φ x)).2 * r⁻¹) := fun x => rfl
  have hΦsymm : ∀ p, Φ.symm p = φ.symm (Θ.symm (p.1, p.2 * r)) := by
    intro p
    have : S.symm p = (p.1, p.2 * r) := by
      apply S.injective
      rw [S.apply_symm_apply]
      show p = (p.1, p.2 * r * r⁻¹)
      rw [mul_inv_cancel_right₀ hr0]
    show φ.symm (Θ.symm (S.symm p)) = _
    rw [this]
  have hsrc : ∀ x ∈ Φ.source, x ∈ φ.source ∧ φ x ∈ Θ.source := fun x hx => hx.1
  have htarget : ∀ p ∈ Φ.target, (p.1, p.2 * r) ∈ Θ.target ∧ Θ.symm (p.1, p.2 * r) ∈ φ.target := by
    intro p hp
    have h2 : S.symm p = (p.1, p.2 * r) := by
      apply S.injective
      rw [S.apply_symm_apply]
      show p = (p.1, p.2 * r * r⁻¹)
      rw [mul_inv_cancel_right₀ hr0]
    have h : S.symm p ∈ (φ.trans Θ).target := hp.2
    rw [h2] at h
    exact h
  refine ⟨Φ, ε, hε, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨hysrc, hx0Θ⟩, trivial⟩
  · rw [hΦapp, show φ y = x0 from rfl, hGx0]
    exact zero_mul _
  · have h1 : ContDiffOn ℂ ω (fun z => ((G z).1, (G z).2 * r⁻¹)) W0 :=
      hG.fst.prod (hG.snd.mul contDiffOn_const)
    have h2 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω φ φ.source :=
      contMDiffOn_chart
    exact h1.contMDiffOn.comp (h2.mono fun x hx => (hsrc x hx).1) fun x hx => (hsrc x hx).2.2.1
  · have h1 : ContDiffOn ℂ ω (fun p : BaseModel g n × ℂ => Θ.symm (p.1, p.2 * r)) Φ.target := by
      intro p hp
      have hm : ContDiffAt ℂ ω (fun p : BaseModel g n × ℂ => (p.1, p.2 * r)) p :=
        contDiffAt_fst.prod (contDiffAt_snd.mul contDiffAt_const)
      exact ((hsymm _ (htarget p hp).1).comp p hm).contDiffWithinAt
    have h2 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω φ.symm φ.target :=
      contMDiffOn_chart_symm
    exact (h2.comp h1.contMDiffOn fun p hp => (htarget p hp).2).congr fun p _ => hΦsymm p
  · intro x hx
    obtain ⟨h1, h2⟩ := hsrc x hx
    have h3 : φ x ∈ W0 := h2.2.1
    have h4 : F.F.proj (φ.symm (φ x)) ∈ e.source := h3.2
    rw [φ.left_inv h1] at h4
    refine ⟨h4, ?_⟩
    show e (F.F.proj (φ.symm (φ x))) = _
    rw [φ.left_inv h1]
  · rintro ⟨u, w⟩ ⟨hu, hw⟩
    have hq : (u, w * r) ∈ Θ.target := by
      apply hball
      rw [← ball_prod_same]
      refine ⟨hu, ?_⟩
      rw [mem_ball_zero_iff] at hw ⊢
      rw [norm_mul, hrn]
      exact lt_of_lt_of_eq (mul_lt_mul_of_pos_right hw (div_pos hε three_pos))
        (mul_div_cancel₀ ε three_ne_zero)
    have h2 : S.symm (u, w) = (u, w * r) := by
      apply S.injective
      rw [S.apply_symm_apply]
      show (u, w) = (u, w * r * r⁻¹)
      rw [mul_inv_cancel_right₀ hr0]
    refine ⟨trivial, ?_⟩
    show S.symm (u, w) ∈ (φ.trans Θ).target
    rw [h2]
    exact ⟨hq, (Θ.map_target hq).2.1.1⟩

/-- A node-free family has a finite product cover around every fibre. -/
theorem exists_product_cover :
    ∀ (g n : ℕ) (_hg : stableRange g n) (F : CurveFamilyData g n)
      (_hnodes : ∀ x : F.B, (F.obj x).val.curve.nodes = ∅) (b : F.B),
      Nonempty (ProductCover F b) := by
  intro g n hg F hnodes b
  haveI := F.geom.total_hausdorff
  haveI := F.geom.base_hausdorff
  haveI : LocallyCompactSpace F.B := ChartedSpace.locallyCompactSpace (BaseModel g n) F.B
  set e := chartAt (BaseModel g n) b with he
  have hloc := fun y : F.F.fibre b =>
    exists_point_chart F b y.1 y.2 (regular_of_nodefree g n hg F hnodes y.1)
  choose Φ δ hδ hmem hzero hh hhs hbase htgt using hloc
  have hfib : IsCompact (F.F.proj ⁻¹' {b}) := F.proper _ isCompact_singleton
  let V : F.F.fibre b → Set F.T := fun y => (Φ y).source ∩ (fun x => ‖(Φ y x).2‖) ⁻¹' Iio 1
  have hV : ∀ y, IsOpen (V y) := fun y =>
    ((Φ y).continuousOn.snd.norm).isOpen_inter_preimage (Φ y).open_source isOpen_Iio
  have hcov : F.F.proj ⁻¹' {b} ⊆ ⋃ y, V y := by
    intro x hx
    refine mem_iUnion.2 ⟨⟨x, hx⟩, hmem _, ?_⟩
    show ‖(Φ ⟨x, hx⟩ x).2‖ < 1
    rw [hzero ⟨x, hx⟩, norm_zero]
    exact zero_lt_one
  obtain ⟨t, ht⟩ := hfib.elim_finite_subcover V hV hcov
  obtain ⟨K, hK, hbK⟩ := exists_compact_mem_nhds b
  set O : Set F.T := ⋃ y ∈ t, V y with hOdef
  have hO : IsOpen O := isOpen_biUnion fun y _ => hV y
  have hC : IsCompact (F.F.proj '' (F.F.proj ⁻¹' K ∩ Oᶜ)) :=
    ((F.proper K hK).inter_right hO.isClosed_compl).image F.F.proj_continuous
  have hbC : b ∉ F.F.proj '' (F.F.proj ⁻¹' K ∩ Oᶜ) := by
    rintro ⟨x, ⟨_, hxO⟩, hx⟩
    exact hxO (ht hx)
  set U : Set F.B := (interior K ∩ (F.F.proj '' (F.F.proj ⁻¹' K ∩ Oᶜ))ᶜ) ∩
    (e.source ∩ ⋂ y ∈ t, (e.source ∩ e ⁻¹' ball (e b) (δ y))) with hUdef
  have hU : IsOpen U :=
    (isOpen_interior.inter hC.isClosed.isOpen_compl).inter
      (e.open_source.inter (isOpen_biInter_finset fun y _ =>
        e.isOpen_inter_preimage isOpen_ball))
  have hbU : b ∈ U := by
    refine ⟨⟨mem_interior_iff_mem_nhds.2 hbK, hbC⟩, mem_chart_source _ b, ?_⟩
    exact mem_iInter₂.2 fun y _ => ⟨mem_chart_source _ b, mem_ball_self (hδ y)⟩
  refine ⟨{
    U := U
    isOpen := hU
    mem := hbU
    subset_source := fun a ha => ha.2.1
    ι := {y // y ∈ t}
    chart := fun i => Φ i.1
    holo := fun i => hh i.1
    holo_symm := fun i => hhs i.1
    base := fun i => hbase i.1
    mem_target := fun i a ha w hw => htgt i.1 ⟨(mem_iInter₂.1 ha.2.2 i.1 i.2).2, hw⟩
    cover := ?_ }⟩
  intro x hx
  have hxO : x ∈ O := by
    by_contra h
    exact hx.1.2 ⟨x, ⟨interior_subset (s := K) hx.1.1, h⟩, rfl⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hxO
  exact ⟨⟨y, hy⟩, hxy.1, hxy.2⟩

/-- Points of the closure of a subset of the cover's base are sequential limits. -/
theorem seq_in_cover :
    ∀ (g n : ℕ) (F : CurveFamilyData g n) (b : F.B) (D : ProductCover F b) (S : Set F.B),
      S ⊆ D.U → b ∈ closure S →
        ∃ a : ℕ → F.B, (∀ k, a k ∈ S) ∧ Tendsto a atTop (𝓝 b) := by
  intro g n F b _ S _ hb
  have hc : (𝓝 b).IsCountablyGenerated := by
    rw [← (chartAt (BaseModel g n) b).symm_map_nhds_eq (mem_chart_source _ b)]
    infer_instance
  have hne : (𝓝[S] b).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hb
  have : (𝓝[S] b).IsCountablyGenerated := by
    unfold nhdsWithin
    infer_instance
  obtain ⟨a, ha⟩ := exists_seq_tendsto (𝓝[S] b)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ha.eventually self_mem_nhdsWithin)
  exact ⟨fun k => a (k + N), fun k => hN _ (Nat.le_add_left N k),
    (tendsto_nhdsWithin_iff.1 ha).1.comp (tendsto_add_atTop_nat N)⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness
