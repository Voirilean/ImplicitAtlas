import ImplicitAtlas.Specs.Full.GW.AtlasFredholmInclusionsParts
import ImplicitAtlas.Specs.Full.EL.SectionMovingIntersection
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Source.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Target.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Dense.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.Basic

/-! Pardon arXiv:1309.2370v6, B.5.2: the canonical inclusions.
Reduction of `XT3_GW_REG_FAMILY_FREDHOLM_INDEX_FORMULA_INCLUSIONS` to the statements
`SourceLift`, `TargetLift` and `TargetDense` of `InclusionsParts`. -/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts.InclusionsParts
open Set Topology Filter MeasureTheory

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Basic
open AN EL DM NodalIndex
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
  (compactSq_unique hasPieceNormSq_unique sourceSq_unique)

/-! ### Point values are linear in the section -/

section PointValues
variable {Surf A ι : Type*} {S : ChartSystem Surf A}
  {s t : SectionFamily A ι} {a : A} {z : Surf} {v w : ι → ℝ}

theorem isPointValue_add (hv : IsPointValue S s a z v) (hw : IsPointValue S t a z w) :
    IsPointValue S (s + t) a z (v + w) := by
  obtain ⟨hz, F, V, hV, hzV, hVt, hF, hsF, hFv⟩ := hv
  obtain ⟨-, G, U, hU, hzU, -, hG, htG, hGw⟩ := hw
  refine ⟨hz, F + G, V ∩ U, hV.inter hU, ⟨hzV, hzU⟩, inter_subset_left.trans hVt,
    (hF.mono inter_subset_left).add (hG.mono inter_subset_right), ?_, ?_⟩
  · exact Filter.EventuallyEq.add (ae_restrict_of_ae_restrict_of_subset inter_subset_left hsF)
      (ae_restrict_of_ae_restrict_of_subset inter_subset_right htG)
  · simp [hFv, hGw]

theorem isPointValue_smul (c : ℝ) (hv : IsPointValue S s a z v) :
    IsPointValue S (c • s) a z (c • v) := by
  obtain ⟨hz, F, V, hV, hzV, hVt, hF, hsF, hFv⟩ := hv
  refine ⟨hz, c • F, V, hV, hzV, hVt, hF.const_smul c, ?_, by simp [hFv]⟩
  filter_upwards [hsF] with y hy
  show c • s a y = c • F y
  rw [hy]

end PointValues

section Realizations
variable {I : Context} {g : G I} {p : g.D.P} {B : BundleData I g p}

section Field
variable {Wsp : Type} [NormedAddCommGroup Wsp] [NormedSpace ℝ Wsp]
  {RW : SobolevRealization B.bundle.S B.bundle.T g.D.k 2 Wsp} {ξ ξ' : Wsp} {v v' : g.Field p}

theorem fieldRealizes_add (h : FieldRealizes B RW ξ v) (h' : FieldRealizes B RW ξ' v') :
    FieldRealizes B RW (ξ + ξ') (v + v') := by
  intro a z hz
  have e : (B.e a z).symm
        ((v + v') (g.D.S.P.realise (g.D.base p) ((fibCurve g p).ν z))) =
      (B.e a z).symm (v (g.D.S.P.realise (g.D.base p) ((fibCurve g p).ν z))) +
        (B.e a z).symm (v' (g.D.S.P.realise (g.D.base p) ((fibCurve g p).ν z))) :=
    (B.e a z).symm.map_add _ _
  rw [_root_.map_add, e]
  exact isPointValue_add (h a z hz) (h' a z hz)

theorem fieldRealizes_smul (c : ℝ) (h : FieldRealizes B RW ξ v) :
    FieldRealizes B RW (c • ξ) (c • v) := by
  intro a z hz
  have e : (B.e a z).symm
        ((c • v) (g.D.S.P.realise (g.D.base p) ((fibCurve g p).ν z))) =
      c • (B.e a z).symm (v (g.D.S.P.realise (g.D.base p) ((fibCurve g p).ν z))) :=
    (B.e a z).symm.map_smul c _
  rw [_root_.map_smul, e]
  exact isPointValue_smul c (h a z hz)

theorem fieldRealizes_unique (h : FieldRealizes B RW ξ v) (h' : FieldRealizes B RW ξ v') :
    v = v' := by
  funext x
  obtain ⟨y, hy⟩ := (g.D.S.P.realise (g.D.base p)).surjective x
  obtain ⟨z, hz⟩ := (fibCurve g p).ν_surjective y
  obtain ⟨a, ha⟩ := B.bundle.S.cover z
  have h1 := isPointValue_unique B.bundle.S (h a z ha) (h' a z ha)
  have h2 := (B.e a z).symm.injective h1
  subst hz hy
  exact h2

theorem eq_zero_of_fieldRealizes_zero (h : FieldRealizes B RW ξ 0) : ξ = 0 := by
  refine RW.inj ξ fun a => ?_
  have hpv : ∀ y ∈ (B.bundle.S.chart a).target,
      IsPointValue B.bundle.S (RW.sec ξ) a ((B.bundle.S.chart a).symm y) 0 := by
    intro y hy
    have h0 := h a _ ((B.bundle.S.chart a).map_target hy)
    have e : (B.e a ((B.bundle.S.chart a).symm y)).symm ((0 : g.Field p)
        (g.D.S.P.realise (g.D.base p) ((fibCurve g p).ν ((B.bundle.S.chart a).symm y)))) = 0 :=
      (B.e a ((B.bundle.S.chart a).symm y)).symm.map_zero
    rwa [e] at h0
  have hsub : B.bundle.S.core a ⊆ (B.bundle.S.chart a).target :=
    subset_closure.trans (B.bundle.S.relCompact_core a).2
  have hnull : volume {y | y ∈ B.bundle.S.core a ∧ RW.sec ξ a y ≠ 0} = 0 := by
    haveI : SecondCountableTopology PlaneCoord :=
      (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isInducing.secondCountableTopology
    refine measure_null_of_locally_null _ fun y hy => ?_
    obtain ⟨-, F, V, hV, hyV, hVt, hF, hsF, -⟩ := hpv y (hsub hy.1)
    rw [(B.bundle.S.chart a).right_inv (hsub hy.1)] at hyV
    have hF0 : ∀ y' ∈ V, F y' = 0 := by
      intro y' hy'
      have hr := (B.bundle.S.chart a).right_inv (hVt hy')
      have hz : IsPointValue B.bundle.S (RW.sec ξ) a ((B.bundle.S.chart a).symm y') (F y') :=
        ⟨(B.bundle.S.chart a).map_target (hVt hy'), F, V, hV, by rw [hr]; exact hy', hVt, hF, hsF,
          by rw [hr]⟩
      exact isPointValue_unique B.bundle.S hz (hpv y' (hVt hy'))
    have h0 : ∀ᵐ y' ∂volume.restrict V, RW.sec ξ a y' = 0 := by
      filter_upwards [hsF, ae_restrict_mem hV.measurableSet] with y' h1 h2
      rw [h1, hF0 y' h2]
    rw [ae_restrict_iff' hV.measurableSet, ae_iff] at h0
    refine ⟨_, inter_mem_nhdsWithin _ (hV.mem_nhds hyV), measure_mono_null (fun y' hy' => ?_) h0⟩
    exact fun h1 => hy'.1.2 (h1 hy'.2)
  rw [Filter.EventuallyEq, ae_restrict_iff' (B.bundle.S.isOpen_core a).measurableSet, ae_iff]
  refine measure_mono_null (fun y hy => ?_) hnull
  simp only [Set.mem_setOf_eq, Classical.not_imp] at hy
  exact ⟨hy.1, by simpa using hy.2⟩

end Field

section Form
variable {Ysp : Type} [NormedAddCommGroup Ysp] [NormedSpace ℝ Ysp]
  {RY : SobolevRealization B.bundle.S B.bundle.F (g.D.k - 1) 2 Ysp} {η η' : Ysp}
  {f f' : g.Form p}

set_option maxHeartbeats 1000000 in
theorem formRealizes_add (h : FormRealizes B RY η f) (h' : FormRealizes B RY η' f') :
    FormRealizes B RY (η + η') (f + f') := by
  intro a
  rw [_root_.map_add, Pi.add_apply]
  refine (Filter.EventuallyEq.add (h a) (h' a)).trans (Filter.Eventually.of_forall fun y => ?_)
  simp only [Pi.add_apply, _root_.map_add]

set_option maxHeartbeats 1000000 in
theorem formRealizes_smul (c : ℝ) (h : FormRealizes B RY η f) :
    FormRealizes B RY (c • η) (c • f) := by
  intro a
  rw [_root_.map_smul, Pi.smul_apply]
  refine Filter.EventuallyEq.trans (Filter.EventuallyEq.fun_comp (h a) (fun v => c • v))
    (Filter.Eventually.of_forall fun y => ?_)
  simp only [Function.comp_apply, Pi.smul_apply, _root_.map_smul]

theorem eq_zero_of_formRealizes_zero (h : FormRealizes B RY η 0) : η = 0 := by
  refine RY.inj η fun a => ?_
  filter_upwards [h a] with y h1
  dsimp only at h1 ⊢
  rw [h1]
  exact _root_.map_zero ((B.e a ((B.bundle.S.chart a).symm y)).symm)

end Form

end Realizations

/-! ### The weighted target energy is determined by the form -/

theorem cylSq_false_unique {ι : Type} [Fintype ι] {k : ℕ} {δ : ℝ} {a : ℂ}
    {f : Bool → PlaneCoord → ι → ℝ} {v : ι → ℝ} {r₁ r₂ : ℝ}
    (h₁ : CylSq false k δ a f v r₁) (h₂ : CylSq false k δ a f v r₂) : r₁ = r₂ := by
  unfold CylSq at h₁ h₂
  by_cases ha : a = 0
  · simp only [ha, ↓reduceIte, Bool.false_eq_true] at h₁ h₂
    obtain ⟨x₁, y₁, hx₁, hy₁, rfl⟩ := h₁
    obtain ⟨x₂, y₂, hx₂, hy₂, rfl⟩ := h₂
    rw [hasPieceNormSq_unique hx₁.2.2.2 hx₂.2.2.2, hasPieceNormSq_unique hy₁.2.2.2 hy₂.2.2.2]
  · simp only [ha, ↓reduceIte, Bool.false_eq_true] at h₁ h₂
    obtain ⟨c₁, _, _, hc₁, hn₁⟩ := h₁
    obtain ⟨c₂, _, _, hc₂, hn₂⟩ := h₂
    obtain rfl : c₁ = c₂ := hc₁.trans hc₂.symm
    exact hasPieceNormSq_unique hn₁ hn₂

theorem targetSq_unique {I : Context} {g : G I} {p : g.D.P} {h : g.Form p} {r₁ r₂ : ℝ}
    (h₁ : g.TargetSq p h r₁) (h₂ : g.TargetSq p h r₂) : r₁ = r₂ := by
  obtain ⟨_, a₁, b₁, ha₁, hb₁, rfl⟩ := h₁
  obtain ⟨_, a₂, b₂, ha₂, hb₂, rfl⟩ := h₂
  have ha : a₁ = a₂ := funext fun i => compactSq_unique (ha₁ i) (ha₂ i)
  have hb : b₁ = b₂ := funext fun j => cylSq_false_unique (hb₁ j) (hb₂ j)
  rw [ha, hb]

theorem le_sqrt_mul {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (h : a ^ 2 ≤ C * b ^ 2) : a ≤ Real.sqrt C * b := by
  have h' := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq ha, Real.sqrt_mul hC, Real.sqrt_sq hb] at h'

/-! ### Assembly -/

theorem inclusions_of (hS : SourceLift) (hT : TargetLift) (hD : TargetDense) :
    InclusionsExist := by
  intro I g w hg hw
  have hsp : ∀ᶠ p in 𝓝 (0 : g.D.P), w.SpacesAt p := hw.2.2.2.2.2.mono fun _ h => h.1
  filter_upwards [hsp, hS I g hg, hT I g hg, hD I g hg] with p hp hSp hTp hDp
  intro B Wsp Ysp _ _ _ _ _ _ RW RY evP evM evQ hP hM hQ
  obtain ⟨C1, hC1⟩ := hSp B Wsp RW evP evM evQ hP hM hQ
  obtain ⟨C2, hC2⟩ := hTp B Ysp RY
  -- the source inclusion
  have hsrc : ∀ x : ↥(continuousNodalSubspace B.pNode evP evM evQ B.TSub) × g.D.S.E,
      ∃ y : (w.f p).X, FieldRealizes B RW x.1.val (w.fld p y) ∧ w.coeff p y = x.2 ∧
        ‖y‖ ^ 2 ≤ C1 * ‖x.1.val‖ ^ 2 + ‖x.2‖ ^ 2 := by
    intro x
    obtain ⟨v, hv, r, hr, hsq⟩ := hC1 x.1.val x.1.2
    have hsq' : g.SourceSq p v x.2 (‖x.2‖ ^ 2 + r) := by
      obtain ⟨ht, a, b, ha, hb, e⟩ := hsq
      refine ⟨ht, a, b, ha, hb, ?_⟩
      rw [e, norm_zero]; ring
    obtain ⟨y, hy1, hy2⟩ := (hp.1 v x.2).2 ⟨_, hsq'⟩
    have h3 := hp.2.2.1 y
    rw [hy1, hy2] at h3
    have hn := sourceSq_unique h3 hsq'
    refine ⟨y, ?_, hy2, ?_⟩
    · rw [hy1]; exact hv
    · rw [hn]; linarith
  choose y hy1 hy2 hy3 using hsrc
  have hy : ∀ x u, FieldRealizes B RW x.1.val (w.fld p u) → w.coeff p u = x.2 → u = y x := by
    intro x u h1 h2
    apply hp.2.2.2.2.1
    exact Prod.ext (fieldRealizes_unique h1 (hy1 x)) (h2.trans (hy2 x).symm)
  let i0 : (↥(continuousNodalSubspace B.pNode evP evM evQ B.TSub) × g.D.S.E) →ₗ[ℝ] (w.f p).X :=
    { toFun := y
      map_add' := fun x x' => by
        refine (hy (x + x') (y x + y x') ?_ ?_).symm
        · rw [_root_.map_add]; exact fieldRealizes_add (hy1 x) (hy1 x')
        · rw [_root_.map_add, hy2, hy2]; rfl
      map_smul' := fun c x => by
        refine (hy (c • x) (c • y x) ?_ ?_).symm
        · rw [_root_.map_smul]; exact fieldRealizes_smul c (hy1 x)
        · rw [_root_.map_smul, hy2]; rfl }
  have hib : ∀ x, ‖i0 x‖ ≤ Real.sqrt (max C1 0 + 1) * ‖x‖ := by
    intro x
    have h1 : ‖x.1.val‖ ≤ ‖x‖ := norm_fst_le x
    have h2 : ‖x.2‖ ≤ ‖x‖ := norm_snd_le x
    refine le_sqrt_mul (norm_nonneg _) (norm_nonneg _)
      (add_nonneg (le_max_right _ _) zero_le_one) ?_
    calc ‖y x‖ ^ 2 ≤ C1 * ‖x.1.val‖ ^ 2 + ‖x.2‖ ^ 2 := hy3 x
      _ ≤ max C1 0 * ‖x‖ ^ 2 + ‖x‖ ^ 2 :=
          add_le_add (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (norm_nonneg _) h1 2)
              (sq_nonneg _) (le_max_right _ _))
            (pow_le_pow_left₀ (norm_nonneg _) h2 2)
      _ = (max C1 0 + 1) * ‖x‖ ^ 2 := by ring
  have i_inj : Function.Injective i0 := by
    refine (injective_iff_map_eq_zero i0).2 fun x hx => ?_
    change y x = 0 at hx
    have h2 : x.2 = 0 := by rw [← hy2 x, hx, _root_.map_zero]
    have h1 := hy1 x
    rw [hx, _root_.map_zero] at h1
    exact Prod.ext (Subtype.ext (eq_zero_of_fieldRealizes_zero h1)) h2
  -- the target inclusion
  have htgt : ∀ η : Ysp, ∃ u : (w.f p).H,
      FormRealizes B RY η (w.form p u) ∧ ‖u‖ ^ 2 ≤ C2 * ‖η‖ ^ 2 := by
    intro η
    obtain ⟨h, ⟨hR, r, hr, hsq⟩, -⟩ := hC2 η
    obtain ⟨u, hu⟩ := (hp.2.1 h).2 ⟨r, hsq⟩
    subst hu
    exact ⟨u, hR, (targetSq_unique (hp.2.2.2.1 u) hsq).trans_le hr⟩
  choose u hu1 hu2 using htgt
  have hu : ∀ η (v : (w.f p).H), FormRealizes B RY η (w.form p v) → v = u η := by
    intro η v hv
    obtain ⟨h, -, huniq⟩ := hC2 η
    apply hp.2.2.2.2.2
    rw [huniq _ hv ⟨_, hp.2.2.2.1 v⟩, huniq _ (hu1 η) ⟨_, hp.2.2.2.1 (u η)⟩]
  let j0 : Ysp →ₗ[ℝ] (w.f p).H :=
    { toFun := u
      map_add' := fun η η' => by
        refine (hu (η + η') (u η + u η') ?_).symm
        rw [_root_.map_add]; exact formRealizes_add (hu1 η) (hu1 η')
      map_smul' := fun c η => by
        refine (hu (c • η) (c • u η) ?_).symm
        rw [_root_.map_smul]; exact formRealizes_smul c (hu1 η) }
  have hjb : ∀ η, ‖j0 η‖ ≤ Real.sqrt (max C2 0) * ‖η‖ := by
    intro η
    refine le_sqrt_mul (norm_nonneg _) (norm_nonneg _) (le_max_right _ _) ?_
    exact (hu2 η).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have j_inj : Function.Injective j0 := by
    refine (injective_iff_map_eq_zero j0).2 fun η h => ?_
    change u η = 0 at h
    have h1 := hu1 η
    rw [h, _root_.map_zero] at h1
    exact eq_zero_of_formRealizes_zero h1
  have j_dense : DenseRange j0 := by
    rw [Metric.denseRange_iff]
    intro x r hr
    obtain ⟨η, h', hR, ⟨r', hsq'⟩, s, hs, hsq⟩ :=
      hDp B Ysp RY (w.form p x) (‖x‖ ^ 2) (hp.2.2.2.1 x) (r ^ 2) (by positivity)
    obtain ⟨h, -, huniq⟩ := hC2 η
    have e : h' = w.form p (u η) := by
      rw [huniq h' hR ⟨r', hsq'⟩, huniq _ (hu1 η) ⟨_, hp.2.2.2.1 (u η)⟩]
    rw [e, ← _root_.map_sub] at hsq
    have hn := targetSq_unique (hp.2.2.2.1 (x - u η)) hsq
    refine ⟨η, ?_⟩
    rw [dist_eq_norm]
    show ‖x - u η‖ < r
    exact lt_of_pow_lt_pow_left₀ 2 hr.le (hn ▸ hs)
  exact ⟨{ i := i0.mkContinuous _ hib
           j := j0.mkContinuous _ hjb
           i_inj := i_inj
           j_inj := j_inj
           j_dense := j_dense
           i_coeff := fun ξ e => hy2 (ξ, e)
           i_fld := fun ξ e a z hz => hy1 (ξ, e) a z hz
           j_form := fun η a => hu1 η a }⟩

theorem proved : InclusionsExist :=
  inclusions_of ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Source.Basic.proved
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Target.Basic.proved
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Dense.Basic.proved

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Basic
end
