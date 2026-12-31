import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg.ExpLog

/-!
# Smooth Flow Section from a Curve Automorphism Flow (`FlowSection`)

Patches `local_log_exp` over the compact target `X` to turn a smooth 1-parameter family of curve
automorphisms `Φ : ℝ → MarkedCurve.Iso a.domain a.domain` into a smooth family of tangent-vector
fields `v : ℝ → Directions a` satisfying `c.exp (a.u z) (v t z) = a.u ((Φ t).hom z)` for `|t| < ε`,
with joint `C^{k+2}` coordinate components and initial velocity `vdot`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Filter Set Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

private lemma tb_snd_eq_mfderiv_chart [IsManifold 𝓘(ℝ, V) ∞ X] {x₀ x : X}
    (hx : x ∈ (chartAt V x₀).source) (v : TangentSpace 𝓘(ℝ, V) x) :
    (chartAt (ModelProd V V) (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, V) X) ⟨x, v⟩).2 =
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) x v := by
  have hmd : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) x :=
    ((contMDiffOn_chart (I := 𝓘(ℝ, V)) (n := ∞) (x := x₀) x hx).mdifferentiableWithinAt
      (by simp)).mdifferentiableAt ((chartAt V x₀).open_source.mem_nhds hx)
  rw [mfderiv, if_pos hmd]
  change ((tangentBundleCore 𝓘(ℝ, V) X).localTrivAt x₀ ⟨x, v⟩).2 = _
  simp only [FiberBundleCore.localTrivAt, FiberBundleCore.localTriv_apply, hx, ↓reduceIte]; rfl

private lemma mem_tb_src [IsManifold 𝓘(ℝ, V) ∞ X] {x₀ x : X} (hx : x ∈ (chartAt V x₀).source)
    (v : TangentSpace 𝓘(ℝ, V) x) :
    (⟨x, v⟩ : TangentBundle 𝓘(ℝ, V) X) ∈
      (chartAt (ModelProd V V) (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, V) X)).source := by
  simp only [FiberBundle.chartedSpace_chartAt, PartialHomeomorph.trans_source, Set.mem_inter_iff, Set.mem_preimage]
  exact ⟨by simpa [Trivialization.source_eq] using hx, ⟨by simp [Trivialization.coe_fst, hx], trivial⟩⟩

private lemma mdiff_exp_zero {a : ThickenedMap J β α} {k : ℕ} {p : ℝ} {M : Model a k p}
    (c : Coordinates M) (x : X) :
    letI := J.ac.manifold
    MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (fun w : V => c.exp x w) (0 : V) := by
  letI := J.ac.manifold
  let tbz := chartAt (ModelProd V V) (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, V) X)
  have hbase : ∀ w : V, tbz ⟨x, w⟩ = (chartAt V x x, w) := fun w => by
    change (chartAt V x x, ((tangentBundleCore 𝓘(ℝ, V) X).localTrivAt x ⟨x, w⟩).2) = _
    congr 1
    simp only [FiberBundleCore.localTrivAt, FiberBundleCore.localTriv_apply, mem_chart_source V x]
    exact (tangentBundleCore 𝓘(ℝ, V) X).coordChange_self (achart V x) x (mem_chart_source V x) w
  have hsm2 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V).tangent ∞
      (fun w : V => (⟨x, w⟩ : TangentBundle 𝓘(ℝ, V) X)) (0 : V) := by
    rw [contMDiffAt_iff]; refine ⟨?_, ?_⟩
    · have hinv : (fun w : V => (⟨x, w⟩ : TangentBundle 𝓘(ℝ, V) X)) = fun w => tbz.symm (chartAt V x x, w) :=
        funext fun w => by rw [← hbase w, tbz.left_inv (mem_tb_src (mem_chart_source V x) w)]
      rw [hinv]
      exact (tbz.continuousOn_symm.comp_continuous (continuous_const.prod_mk continuous_id)
        fun w => by change (chartAt V x x, w) ∈ tbz.target; rw [← hbase w]; exact tbz.map_source (mem_tb_src (mem_chart_source V x) w)).continuousAt
    · have hfun2 : (extChartAt 𝓘(ℝ, V).tangent (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, V) X) ∘
          (fun w : V => (⟨x, w⟩ : TangentBundle 𝓘(ℝ, V) X)) ∘ (extChartAt 𝓘(ℝ, V) (0 : V)).symm) =
          fun w : V => (chartAt V x x, w) := funext fun w => by simpa [extChartAt, tbz] using hbase w
      rw [hfun2]; exact (contDiff_const.prod contDiff_id).contDiffWithinAt
  exact ((c.smooth x).comp (0 : V) hsm2).mdifferentiableAt (by simp)

private lemma exists_tube_pos {N : Type*} [TopologicalSpace N] {K : Set N} (hK : IsCompact K)
    {P : Set (ℝ × N)} (hP : IsOpen P) (hsub : ∀ z ∈ K, ((0 : ℝ), z) ∈ P) :
    ∃ ε : ℝ, 0 < ε ∧ Metric.ball (0 : ℝ) ε ×ˢ K ⊆ P := by
  obtain ⟨U, V', hU, _, h0U, hKV', hUV'⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ))) hK hP (by
      rintro ⟨t, z⟩ ⟨ht, hz⟩
      rw [show t = 0 from Set.mem_singleton_iff.mp ht]
      exact hsub z hz)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 (h0U rfl)
  exact ⟨ε, hε, fun q hq => hUV' ⟨hball hq.1, hKV' hq.2⟩⟩

/-- From a smooth 1-parameter family of curve automorphisms `Φ` with `Φ 0 = refl`, construct a
smooth family of sections `v : ℝ → Directions a` on `|t| < ε` with `c.exp (a.u z) (v t z) =
a.u ((Φ t).hom z)`, joint `C^{k+2}` coordinate components on open neighborhoods `O i` of
`closure (M.H.core i)`, and initial velocity `vdot`. -/
theorem flow_section_of_aut {a : ThickenedMap J β α} {k : ℕ} {p : ℝ} {M : Model a k p}
    (c : Coordinates M) (Φ : ℝ → MarkedCurve.Iso a.domain a.domain)
    (hΦ0 : Φ 0 = MarkedCurve.Iso.refl a.domain)
    (hΦsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × a.domain.curve.N => (Φ q.1).lift q.2)) :
    ∃ (ε : ℝ) (v : ℝ → Directions a) (vdot : Directions a) (O : Fin M.H.count → Set EL.PlaneCoord),
      0 < ε ∧
      v 0 = 0 ∧
      (∀ t, |t| < ε → ∀ z : a.domain.curve.C, c.exp (a.u z) (v t z) = a.u ((Φ t).hom z)) ∧
      (∀ z : a.domain.curve.N,
        vdot (a.domain.curve.ν z) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (a.u ∘ a.domain.curve.ν) z
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => (Φ t).lift z) 0 (1 : ℝ))) ∧
      (∀ i, IsOpen (O i) ∧ closure (M.H.core i) ⊆ O i ∧ O i ⊆ (M.H.coord i).target) ∧
      (∀ i j, ContDiffOn ℝ (k + 2)
        (fun q : ℝ × EL.PlaneCoord => M.H.source (v q.1) i j q.2) (Metric.ball 0 ε ×ˢ O i)) ∧
      (∀ i j, ∀ y ∈ O i,
        HasDerivAt (fun t : ℝ => M.H.source (v t) i j y) (M.H.source vdot i j y) 0) := by
  classical
  letI := J.ac.manifold
  letI : CompactSpace X := W.compact
  letI : T2Space X := W.hausdorff
  haveI : FiniteDimensional ℝ V := M.H.frame.symm.toLinearEquiv.finiteDimensional
  have hloc : ∀ x : X, ∃ (U V' : Set X) (L : ∀ y : X, X → TangentSpace 𝓘(ℝ, V) y) (δ : ℝ),
      IsOpen U ∧ IsOpen V' ∧ x ∈ V' ∧ closure V' ⊆ U ∧ U ⊆ (chartAt V x).source ∧ 0 < δ ∧
      (∀ y ∈ U, ∀ w ∈ U, c.exp y (L y w) = w) ∧ (∀ y ∈ U, L y y = 0) ∧
      ContMDiffOn (𝓘(ℝ, V).prod 𝓘(ℝ, V)) 𝓘(ℝ, V).tangent (k + 2 : ℕ)
        (fun q : X × X => (⟨q.1, L q.1 q.2⟩ : TangentBundle 𝓘(ℝ, V) X)) (U ×ˢ U) ∧
      (∀ y ∈ U, ∀ w ∈ U, ∀ u : TangentSpace 𝓘(ℝ, V) y,
        ‖(chartAt (ModelProd V V) (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, V) X) ⟨y, u⟩).2‖ < δ →
        c.exp y u = w → u = L y w) := by
    intro x
    obtain ⟨U, L, δ, hUo, hxU, hUsub, hδ, hexp, hdiag, hsm, huniq⟩ := local_log_exp c (k + 2) x
    let ex := chartAt V x
    obtain ⟨r, hr, hcb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp <|
      (ex.continuousOn_symm.isOpen_inter_preimage ex.open_target hUo).mem_nhds
        ⟨ex.map_source (mem_chart_source V x), by simpa [ex.left_inv (mem_chart_source V x)] using hxU⟩
    let V' : Set X := ex.source ∩ ex ⁻¹' Metric.ball (ex x) r
    have hcl : closure V' ⊆ U := by
      have hK : IsCompact (ex.symm '' Metric.closedBall (ex x) r) :=
        (isCompact_closedBall (ex x) r).image_of_continuousOn
          (ex.continuousOn_symm.mono fun _ hy => (hcb hy).1)
      exact (closure_minimal (t := ex.symm '' Metric.closedBall (ex x) r)
        (fun y hy => ⟨ex y, Metric.ball_subset_closedBall hy.2, ex.left_inv hy.1⟩)
        hK.isClosed).trans (by rintro _ ⟨p, hp, rfl⟩; exact (hcb hp).2)
    exact ⟨U, V', L, δ, hUo, ex.continuousOn_toFun.isOpen_inter_preimage ex.open_source Metric.isOpen_ball,
      ⟨mem_chart_source V x, Metric.mem_ball_self hr⟩, hcl, hUsub, hδ, hexp, hdiag, hsm, huniq⟩
  choose U V' L δ hUo hV'o hxV' hcl hUsub hδ hexp hdiag hsm huniq using hloc
  obtain ⟨S, hScov⟩ := isCompact_univ.elim_finite_subcover V' hV'o
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hxV' x⟩)
  let F : ℝ × a.domain.curve.N → X := fun q => a.u (a.domain.curve.ν ((Φ q.1).lift q.2))
  have hF_sm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, V) ∞ F := a.smooth.comp hΦsm
  have hF0 : ∀ z : a.domain.curve.N, F (0, z) = a.u (a.domain.curve.ν z) := fun z => by
    simp [F, hΦ0, MarkedCurve.Iso.refl]
  have hau_cont : Continuous (a.u ∘ a.domain.curve.ν) := a.smooth.continuous
  have hpair : ∀ p : X × X, ∃ εp : ℝ, 0 < εp ∧
      ∀ t : ℝ, |t| < εp → ∀ z : a.domain.curve.N,
        a.u (a.domain.curve.ν z) ∈ closure (V' p.1) ∩ closure (V' p.2) →
        F (t, z) ∈ U p.1 ∩ U p.2 ∧
        ‖(chartAt (ModelProd V V) (⟨p.2, 0⟩ : TangentBundle 𝓘(ℝ, V) X)
          ⟨a.u (a.domain.curve.ν z), L p.1 (a.u (a.domain.curve.ν z)) (F (t, z))⟩).2‖ < δ p.2 := by
    intro ⟨x₁, x₂⟩
    let K : Set a.domain.curve.N := (a.u ∘ a.domain.curve.ν) ⁻¹' (closure (V' x₁) ∩ closure (V' x₂))
    have hK_comp : IsCompact K :=
      ((isClosed_closure.inter isClosed_closure).preimage hau_cont).isCompact
    let G₁ : ℝ × a.domain.curve.N → X × X := fun q => (a.u (a.domain.curve.ν q.2), F q)
    have hG₁_cont : Continuous G₁ := (hau_cont.comp continuous_snd).prod_mk hF_sm.continuous
    let P₁ : Set (ℝ × a.domain.curve.N) := G₁ ⁻¹' ((U x₁ ∩ U x₂) ×ˢ (U x₁ ∩ U x₂))
    have hP₁_open : IsOpen P₁ :=
      (((hUo x₁).inter (hUo x₂)).prod ((hUo x₁).inter (hUo x₂))).preimage hG₁_cont
    let tb₂ := chartAt (ModelProd V V) (⟨x₂, 0⟩ : TangentBundle 𝓘(ℝ, V) X)
    let φ : ℝ × a.domain.curve.N → ℝ := fun q => ‖(tb₂ ⟨(G₁ q).1, L x₁ (G₁ q).1 (G₁ q).2⟩).2‖
    have hφ_cont : ContinuousOn φ P₁ := by
      have hcomp1 : ContinuousOn (fun q => (⟨(G₁ q).1, L x₁ (G₁ q).1 (G₁ q).2⟩ : TangentBundle 𝓘(ℝ, V) X)) P₁ :=
        (hsm x₁).continuousOn.comp hG₁_cont.continuousOn (by intro q hq; exact ⟨hq.1.1, hq.2.1⟩)
      exact (continuous_norm.comp continuous_snd).comp_continuousOn
        (tb₂.continuousOn_toFun.comp hcomp1 (by intro q hq; exact mem_tb_src (hUsub x₂ hq.1.2) _))
    have h0sub : ∀ z ∈ K, ((0 : ℝ), z) ∈ P₁ ∩ φ ⁻¹' Set.Iio (δ x₂) := by
      intro z hz
      have h1 : a.u (a.domain.curve.ν z) ∈ U x₁ := hcl x₁ hz.1; have h2 : a.u (a.domain.curve.ν z) ∈ U x₂ := hcl x₂ hz.2
      refine ⟨⟨⟨h1, h2⟩, by simpa [G₁, hF0] using ⟨h1, h2⟩⟩, ?_⟩
      change ‖(tb₂ ⟨a.u (a.domain.curve.ν z), L x₁ (a.u (a.domain.curve.ν z)) (F (0, z))⟩).2‖ < δ x₂
      rw [hF0 z, hdiag x₁ _ h1, tb_snd_eq_mfderiv_chart (hUsub x₂ h2), map_zero, norm_zero]; exact hδ x₂
    obtain ⟨εp, hεp, htube⟩ := exists_tube_pos hK_comp (hφ_cont.isOpen_inter_preimage hP₁_open isOpen_Iio) h0sub
    refine ⟨εp, hεp, fun t ht z hz => ?_⟩
    have hmem := htube (show (t, z) ∈ Metric.ball (0 : ℝ) εp ×ˢ K from ⟨by simpa [Metric.mem_ball, Real.dist_eq] using ht, hz⟩)
    exact ⟨hmem.1.2, hmem.2⟩
  choose εp hεp_pos hεp_spec using hpair
  let pairs : Finset (X × X) := S ×ˢ S
  let ε : ℝ := pairs.fold min 1 εp
  have hε_pos : 0 < ε := by
    suffices ∀ s : Finset (X × X), 0 < s.fold min 1 εp from this pairs
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s _ ih => rw [Finset.fold_insert_idem]; exact lt_min (hεp_pos a) ih
  have hε_le : ∀ p ∈ pairs, ε ≤ εp p := fun p hp => by
    suffices ∀ s : Finset (X × X), p ∈ s → s.fold min 1 εp ≤ εp p from this pairs hp
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s _ ih =>
      intro hm; rw [Finset.fold_insert_idem]
      rcases Finset.mem_insert.mp hm with rfl | hs
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (ih hs)
  have hcovC : ∀ z : a.domain.curve.C, ∃ x ∈ S, a.u z ∈ V' x := fun z => by
    simpa [Set.mem_iUnion] using hScov (Set.mem_univ (a.u z))
  choose idx hidxS hidxV using hcovC
  let v : ℝ → Directions a := fun t z => L (idx z) (a.u z) (a.u ((Φ t).hom z))
  have hv_eq : ∀ x ∈ S, ∀ t : ℝ, |t| < ε → ∀ z : a.domain.curve.N,
      a.u (a.domain.curve.ν z) ∈ V' x →
      v t (a.domain.curve.ν z) = L x (a.u (a.domain.curve.ν z)) (F (t, z)) := by
    intro x hxS t ht z hzV
    have ht' := lt_of_lt_of_le ht (hε_le (idx (a.domain.curve.ν z), x)
      (Finset.mem_product.mpr ⟨hidxS _, hxS⟩))
    obtain ⟨hFU, hnorm⟩ := hεp_spec (idx (a.domain.curve.ν z), x) t ht' z
      ⟨subset_closure (hidxV _), subset_closure hzV⟩
    have hcomm : a.u ((Φ t).hom (a.domain.curve.ν z)) = F (t, z) := by simp [F, (Φ t).hom_ν]
    change L (idx (a.domain.curve.ν z)) (a.u (a.domain.curve.ν z)) (a.u ((Φ t).hom (a.domain.curve.ν z))) = _
    rw [hcomm]
    exact huniq x _ (hcl x (subset_closure hzV)) (F (t, z)) hFU.2 _ hnorm
      (hexp (idx (a.domain.curve.ν z)) _ (hcl _ (subset_closure (hidxV _))) _ hFU.1)
  have hv0 : v 0 = 0 := funext fun z => by
    simp only [v, Pi.zero_apply, hΦ0, MarkedCurve.Iso.refl]
    exact hdiag (idx z) (a.u z) (hcl (idx z) (subset_closure (hidxV z)))
  have hv_exp : ∀ t, |t| < ε → ∀ z : a.domain.curve.C, c.exp (a.u z) (v t z) = a.u ((Φ t).hom z) := by
    intro t ht z; obtain ⟨z₀, rfl⟩ := a.domain.curve.isQuotientMap.surjective z
    have ht' := lt_of_lt_of_le ht (hε_le (idx (a.domain.curve.ν z₀), idx (a.domain.curve.ν z₀))
      (Finset.mem_product.mpr ⟨hidxS _, hidxS _⟩))
    have hFU := (hεp_spec _ t ht' z₀ ⟨subset_closure (hidxV _), subset_closure (hidxV _)⟩).1.1
    change c.exp (a.u (a.domain.curve.ν z₀))
      (L (idx (a.domain.curve.ν z₀)) (a.u (a.domain.curve.ν z₀)) (a.u ((Φ t).hom (a.domain.curve.ν z₀)))) = _
    rw [show a.u ((Φ t).hom (a.domain.curve.ν z₀)) = F (t, z₀) by simp [F, (Φ t).hom_ν]]
    exact hexp _ _ (hcl _ (subset_closure (hidxV _))) _ hFU
  let vdot : Directions a := fun z => deriv (fun t : ℝ => (v t z : V)) 0
  let O : Fin M.H.count → Set EL.PlaneCoord := fun i =>
    (M.H.coord i).target ∩
      (fun y => a.u (a.domain.curve.ν ((M.H.coord i).symm y))) ⁻¹' (chartAt V (M.H.center i)).source
  have hO_props : ∀ i, IsOpen (O i) ∧ closure (M.H.core i) ⊆ O i ∧ O i ⊆ (M.H.coord i).target := fun i =>
    ⟨(hau_cont.comp_continuousOn (M.H.coord i).continuousOn_symm).isOpen_inter_preimage
      (M.H.coord i).open_target (chartAt V (M.H.center i)).open_source,
     fun y hy => ⟨(M.H.compact i).2 hy, M.H.fits i y hy⟩, inter_subset_left⟩
  have hsrc_cd : ∀ i j, ContDiffOn ℝ (k + 2)
      (fun q : ℝ × EL.PlaneCoord => M.H.source (v q.1) i j q.2) (Metric.ball 0 ε ×ˢ O i) := by
    intro i j ⟨t₀, y₀⟩ ⟨ht₀, hy₀⟩
    let z₀ := (M.H.coord i).symm y₀; let x := idx (a.domain.curve.ν z₀)
    let W₀ : Set EL.PlaneCoord := O i ∩ (fun y => a.u (a.domain.curve.ν ((M.H.coord i).symm y))) ⁻¹' V' x
    have hW₀_open : IsOpen W₀ :=
      (hau_cont.comp_continuousOn ((M.H.coord i).continuousOn_symm.mono (hO_props i).2.2)).isOpen_inter_preimage
        (hO_props i).1 (hV'o x)
    have hy₀W : y₀ ∈ W₀ := ⟨hy₀, hidxV _⟩
    let g_tb : ℝ × EL.PlaneCoord → TangentBundle 𝓘(ℝ, V) X := fun q =>
      let z := (M.H.coord i).symm q.2; ⟨a.u (a.domain.curve.ν z), L x (a.u (a.domain.curve.ν z)) (F (q.1, z))⟩
    have hg_sm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EL.PlaneCoord)) 𝓘(ℝ, V).tangent (k + 2 : ℕ)
        g_tb (Metric.ball 0 ε ×ˢ W₀) := by
      have hcoord_sm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EL.PlaneCoord)) 𝓘(ℝ, ℂ) ∞
          (fun q : ℝ × EL.PlaneCoord => (M.H.coord i).symm q.2) (Metric.ball 0 ε ×ˢ W₀) :=
        (M.H.inv i).comp contMDiffOn_snd (fun q hq => (hO_props i).2.2 hq.2.1)
      have h12 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EL.PlaneCoord)) (𝓘(ℝ, V).prod 𝓘(ℝ, V)) (k + 2 : ℕ)
          (fun q : ℝ × EL.PlaneCoord =>
            (a.u (a.domain.curve.ν ((M.H.coord i).symm q.2)), F (q.1, (M.H.coord i).symm q.2)))
          (Metric.ball 0 ε ×ˢ W₀) :=
        ((a.smooth.comp_contMDiffOn hcoord_sm).prod_mk
          (hF_sm.comp_contMDiffOn (contMDiffOn_fst.prod_mk hcoord_sm))).of_le
            (WithTop.coe_le_coe.mpr le_top)
      refine (hsm x).comp h12 (fun q hq => ?_)
      have ht' := lt_of_lt_of_le (by simpa [Metric.mem_ball, Real.dist_eq] using hq.1)
        (hε_le (x, x) (Finset.mem_product.mpr ⟨hidxS _, hidxS _⟩))
      exact ⟨hcl x (subset_closure hq.2.2),
        (hεp_spec (x, x) q.1 ht' ((M.H.coord i).symm q.2)
          ⟨subset_closure hq.2.2, subset_closure hq.2.2⟩).1.1⟩
    let tb_i := chartAt (ModelProd V V) (⟨M.H.center i, 0⟩ : TangentBundle 𝓘(ℝ, V) X)
    have htb_sm : ContMDiffOn 𝓘(ℝ, V).tangent 𝓘(ℝ, V).tangent (k + 2 : ℕ) tb_i tb_i.source :=
      (contMDiffOn_chart (I := 𝓘(ℝ, V).tangent) (n := ∞)
        (x := (⟨M.H.center i, 0⟩ : TangentBundle 𝓘(ℝ, V) X))).of_le (WithTop.coe_le_coe.mpr le_top)
    have hcomp_tb := htb_sm.comp hg_sm (fun q hq => mem_tb_src hq.2.1.2 _)
    have hcd_all : ContDiffOn ℝ (k + 2) (fun q : ℝ × EL.PlaneCoord => ((tb_i (g_tb q)).1, (tb_i (g_tb q)).2))
        (Metric.ball 0 ε ×ˢ W₀) := fun q hq => by
      have hq' := (contMDiffWithinAt_iff.mp (hcomp_tb q hq)).2
      change ContDiffWithinAt ℝ (k + 2) (fun r : ℝ × EL.PlaneCoord => ((tb_i (g_tb r)).1, (tb_i (g_tb r)).2)) _ q at hq'
      exact hq'.mono (fun r hr => ⟨hr, Set.mem_range_self r⟩)
    let lin : V →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp M.H.frame.toContinuousLinearMap
    have hcd_lin := lin.contDiff.comp_contDiffOn (contDiff_snd.comp_contDiffOn hcd_all)
    have heq_on : ∀ q ∈ Metric.ball (0 : ℝ) ε ×ˢ W₀,
        M.H.source (v q.1) i j q.2 = lin (tb_i (g_tb q)).2 := fun q hq => by
      have hvq := hv_eq x (hidxS _) q.1 (by simpa [Metric.mem_ball, Real.dist_eq] using hq.1)
        ((M.H.coord i).symm q.2) hq.2.2
      simp only [Cover.source, Cover.components, lin, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe, g_tb]
      rw [hvq, tb_snd_eq_mfderiv_chart hq.2.1.2]
    exact (((hcd_lin (t₀, y₀) ⟨ht₀, hy₀W⟩).congr heq_on (heq_on (t₀, y₀) ⟨ht₀, hy₀W⟩)).contDiffAt
      ((Metric.isOpen_ball.prod hW₀_open).mem_nhds ⟨ht₀, hy₀W⟩)).contDiffWithinAt
  have hv_diff : ∀ z : a.domain.curve.N,
      DifferentiableAt ℝ (fun t : ℝ => (show V from v t (a.domain.curve.ν z))) 0 := by
    intro z
    obtain ⟨i, hzs, hzc⟩ := M.H.covers z
    have hyO : M.H.coord i z ∈ O i := (hO_props i).2.1 (subset_closure hzc)
    have hpi : DifferentiableAt ℝ (fun t : ℝ => fun j => M.H.source (v t) i j (M.H.coord i z)) 0 :=
      differentiableAt_pi.mpr fun j =>
        (((hsrc_cd i j (0, M.H.coord i z) ⟨Metric.mem_ball_self hε_pos, hyO⟩).contDiffAt
          ((Metric.isOpen_ball.prod (hO_props i).1).mem_nhds ⟨Metric.mem_ball_self hε_pos, hyO⟩)).comp
          0 (contDiffAt_id.prod contDiffAt_const)).differentiableAt (by exact_mod_cast (show 1 ≤ k + 2 by omega))
    let e_i := chartAt V (M.H.center i)
    have hz_src : a.u (a.domain.curve.ν z) ∈ e_i.source := by
      simpa [(M.H.coord i).left_inv hzs] using hyO.2
    let invL : (Fin M.H.dim → ℝ) →L[ℝ] V :=
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e_i.symm (e_i (a.u (a.domain.curve.ν z)))).comp
        M.H.frame.symm.toContinuousLinearMap
    have hrec : ∀ t : ℝ, invL (fun j => M.H.source (v t) i j (M.H.coord i z)) =
        (show V from v t (a.domain.curve.ν z)) := by
      intro t
      have hmd_e : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) e_i (a.u (a.domain.curve.ν z)) :=
        ((contMDiffOn_chart (I := 𝓘(ℝ, V)) (n := ∞) (x := M.H.center i) _ hz_src).mdifferentiableWithinAt
          (by simp)).mdifferentiableAt (e_i.open_source.mem_nhds hz_src)
      have hmd_es : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) e_i.symm (e_i (a.u (a.domain.curve.ν z))) :=
        ((contMDiffOn_chart_symm (I := 𝓘(ℝ, V)) (n := ∞) (x := M.H.center i) _
          (e_i.map_source hz_src)).mdifferentiableWithinAt (by simp)).mdifferentiableAt
          (e_i.open_target.mem_nhds (e_i.map_source hz_src))
      have hev_id : (e_i.symm ∘ e_i) =ᶠ[𝓝 (a.u (a.domain.curve.ν z))] id :=
        Filter.eventually_of_mem (e_i.open_source.mem_nhds hz_src) fun _ hw => e_i.left_inv hw
      have hcomp_id := mfderiv_comp (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, V))
        (a.u (a.domain.curve.ν z)) hmd_es hmd_e
      rw [hev_id.mfderiv_eq, mfderiv_id] at hcomp_id
      have hsrc_eq : (fun j => M.H.source (v t) i j (M.H.coord i z)) =
          M.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e_i (a.u (a.domain.curve.ν z)) (v t (a.domain.curve.ν z))) := by
        funext j; simp only [Cover.source, Cover.components, e_i]; rw [(M.H.coord i).left_inv hzs]
      rw [hsrc_eq]
      change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e_i.symm (e_i (a.u (a.domain.curve.ν z)))
          (M.H.frame.symm (M.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e_i (a.u (a.domain.curve.ν z))
            (v t (a.domain.curve.ν z))))) = v t (a.domain.curve.ν z)
      rw [M.H.frame.symm_apply_apply]; exact DFunLike.congr_fun hcomp_id.symm (v t (a.domain.curve.ν z))
    have hfun : (fun t : ℝ => (show V from v t (a.domain.curve.ν z))) =
        invL ∘ (fun t j => M.H.source (v t) i j (M.H.coord i z)) := funext fun t => (hrec t).symm
    rw [hfun]; exact invL.differentiableAt.comp 0 hpi
  have hvdot_eq : ∀ z : a.domain.curve.N,
      vdot (a.domain.curve.ν z) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (a.u ∘ a.domain.curve.ν) z
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => (Φ t).lift z) 0 (1 : ℝ)) := by
    intro z
    let vt : ℝ → V := fun t => v t (a.domain.curve.ν z)
    have hcomp_ev : (fun t : ℝ => c.exp (a.u (a.domain.curve.ν z)) (vt t)) =ᶠ[𝓝 (0 : ℝ)]
        (fun t : ℝ => F (t, z)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε_pos)] with t ht
      simpa [F, vt, (Φ t).hom_ν] using hv_exp t (by simpa [Metric.mem_ball, Real.dist_eq] using ht) (a.domain.curve.ν z)
    have h0v : vt 0 = 0 := congrFun hv0 _
    have hL := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, V))
      (f := vt) (g := fun w : V => c.exp (a.u (a.domain.curve.ν z)) w) 0
      (by rw [h0v]; exact mdiff_exp_zero c _) (hv_diff z).mdifferentiableAt
    have hmd_Φ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => (Φ t).lift z) 0 :=
      ((hΦsm.comp (contMDiff_id.prod_mk contMDiff_const)) 0).mdifferentiableAt (by simp)
    have hΦ0z : (Φ 0).lift z = z := by simp [hΦ0, MarkedCurve.Iso.refl]
    have hR := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, V)) 0
      ((a.smooth _).mdifferentiableAt (by simp)) hmd_Φ
    have heq := DFunLike.congr_fun (hL.symm.trans (hcomp_ev.mfderiv_eq.trans hR)) (1 : ℝ)
    have hmv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) vt 0 (1 : ℝ) = (show V from vdot (a.domain.curve.ν z)) := by
      rw [mfderiv_eq_fderiv, (hv_diff z).hasDerivAt.hasFDerivAt.fderiv]; change (1 : ℝ) • deriv vt 0 = _; rw [one_smul]
    change (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun w : V => c.exp (a.u (a.domain.curve.ν z)) w) (vt 0))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) vt 0 (1 : ℝ)) =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (a.u ∘ a.domain.curve.ν) ((Φ 0).lift z))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => (Φ t).lift z) 0 (1 : ℝ)) at heq
    erw [h0v, hmv, hΦ0z] at heq
    exact (c.linearization (a.u (a.domain.curve.ν z)) (vdot (a.domain.curve.ν z))).symm.trans heq
  have hsrc_deriv : ∀ i j, ∀ y ∈ O i, HasDerivAt (fun t : ℝ => M.H.source (v t) i j y) (M.H.source vdot i j y) 0 :=
    fun i j y _ => ((((ContinuousLinearMap.proj j).comp M.H.frame.toContinuousLinearMap).comp
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i))
        (a.u (a.domain.curve.ν ((M.H.coord i).symm y))))) : V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 (hv_diff _).hasDerivAt
  exact ⟨ε, v, vdot, O, hε_pos, hv0, hv_exp, hvdot_eq, hO_props, hsrc_cd, hsrc_deriv⟩
end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg
