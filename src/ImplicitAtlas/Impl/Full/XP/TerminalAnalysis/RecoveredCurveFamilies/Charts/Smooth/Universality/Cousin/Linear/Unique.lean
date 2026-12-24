import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin.Linear.Setup
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness.Regular
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Uniqueness.Field

/-!
# Injectivity of the linearised Cousin operator

If `KS v + δ w = 0` then the vectors `Dψ i (-w i, v)` glue to a holomorphic lift of `v` along the
central fibre, so `v = 0` by injectivity of the Kodaira–Spencer map.  Then `w` is a holomorphic
vector field on the fibre vanishing at the marks, so `w = 0` by stability.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.CousinLinear

open KSFamily.Openness

variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B}

/-- The normalisation of the central fibre, mapped to the total space. -/
def iota (F : CurveFamilyData g n) (b : F.B) (a : (F.obj b).val.curve.N) : F.T :=
  ((F.geom.norm b).ν (F.norm b a)).val

theorem iota_smooth :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (iota F b) :=
  (F.holNorm b).comp (F.norm b).contMDiff

theorem iota_mdiff (a : (F.obj b).val.curve.N) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) (iota F b) a :=
  (iota_smooth a).mdifferentiableAt le_top

theorem iota_proj (a : (F.obj b).val.curve.N) : F.F.proj (iota F b a) = b :=
  ((F.geom.norm b).ν (F.norm b a)).2

theorem iota_injective (hb : (F.obj b).val.curve.nodes = ∅) :
    Function.Injective (iota F b) := fun _ _ h =>
  (F.norm b).injective (normalization_injective F b hb (Subtype.ext h))

theorem iota_surj {y : F.T} (hy : F.F.proj y = b) : ∃ a, iota F b a = y := by
  obtain ⟨a, ha⟩ := (F.obj b).val.curve.ν_surjective ((F.realise b).symm ⟨y, hy⟩)
  refine ⟨a, ?_⟩
  have h := F.descent b a
  rw [ha, (F.realise b).apply_symm_apply] at h
  exact (congrArg Subtype.val h).symm

theorem iota_mark (a : (F.obj b).val.curve.N) (k : Fin n)
    (h : (F.obj b).val.curve.ν a = (F.obj b).val.mark k) : iota F b a = F.F.mark k b := by
  unfold iota
  rw [← F.descent, h]
  exact F.mark b k

theorem exists_mark_preimage (k : Fin n) :
    ∃ a : (F.obj b).val.curve.N, (F.obj b).val.curve.ν a = (F.obj b).val.mark k :=
  (F.obj b).val.curve.ν_surjective _

private lemma hasMFDerivAt_restrict {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] {M M' : Type} [TopologicalSpace M]
    [ChartedSpace E M] [TopologicalSpace M'] [ChartedSpace E' M'] {f : M → M'} {x : M}
    (h : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E') f x) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E') f x
      ((show E →L[ℂ] E' from mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') f x).restrictScalars ℝ) := by
  have h1 := h.hasMFDerivAt
  refine ⟨h1.1, ?_⟩
  have h2 := h1.2
  simp only [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h2 ⊢
  exact h2.restrictScalars ℝ

theorem iota_deriv_ne (a : (F.obj b).val.curve.N) :
    (show TotalModel g n from
      mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) (iota F b) a (1 : ℂ)) ≠ 0 := by
  intro h0
  let ν0 : (F.geom.norm b).surface.carrier → F.T := fun z => ((F.geom.norm b).ν z).val
  have hν0 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ν0 (F.norm b a) :=
    (F.holNorm b _).mdifferentiableAt le_top
  have hN : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (F.norm b) a :=
    ((F.norm b).contMDiff a).mdifferentiableAt le_top
  have hinj : Function.Injective
      (show ℂ →L[ℂ] TotalModel g n from
        mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ν0 (F.norm b a)) := by
    intro u v huv
    refine (F.geom.norm b).immersion (F.norm b a) ?_
    show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) ν0 (F.norm b a) u =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) ν0 (F.norm b a) v
    rw [(hasMFDerivAt_restrict hν0).mfderiv]
    exact huv
  have h1 : (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (F.norm b) a (1 : ℂ)) = 0 := by
    apply hinj
    refine Eq.trans ?_ (map_zero _).symm
    rw [show iota F b = ν0 ∘ (F.norm b) from rfl, mfderiv_comp a hν0 hN] at h0
    exact h0
  have hS : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (F.norm b).symm (F.norm b a) :=
    ((F.norm b).symm.contMDiff _).mdifferentiableAt le_top
  have h2 := mfderiv_comp a hS hN
  have h3 : ((F.norm b).symm ∘ (F.norm b)) = id := by
    funext x
    exact (F.norm b).symm_apply_apply x
  rw [h3, mfderiv_id] at h2
  have h4 := DFunLike.congr_fun h2 (1 : ℂ)
  have h5 : (1 : ℂ) = (show ℂ →L[ℂ] ℂ from
        mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (F.norm b).symm (F.norm b a))
      (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (F.norm b) a (1 : ℂ)) := h4
  rw [h1, map_zero] at h5
  exact one_ne_zero h5

theorem connected_normalisation (hb : (F.obj b).val.curve.nodes = ∅) :
    ConnectedSpace (F.obj b).val.curve.N := by
  set A := (F.obj b).val with hA
  have hνinj : Function.Injective A.curve.ν := by
    intro a c h
    by_contra hne
    have hm : A.curve.ν a ∈ A.curve.nodes := ⟨a, c, hne, rfl, h.symm⟩
    rw [hb] at hm
    exact hm
  let eν : A.curve.N ≃ₜ A.curve.C :=
    { Equiv.ofBijective A.curve.ν ⟨hνinj, A.curve.ν_surjective⟩ with
      continuous_toFun := A.curve.isQuotientMap.continuous
      continuous_invFun := by
        rw [A.curve.isQuotientMap.continuous_iff]
        convert continuous_id
        funext x
        exact (Equiv.ofBijective A.curve.ν ⟨hνinj, A.curve.ν_surjective⟩).symm_apply_apply x }
  have hCconn : ConnectedSpace A.curve.C := A.curve.connected
  exact eν.symm.surjective.connectedSpace eν.symm.continuous

/-! ## Charts of the normalisation -/

namespace Cover

variable (D : Cover F b)

/-- The point of the normalisation lies in the central disc of the chart `i`. -/
def Near (i : Fin D.m) (a : (F.obj b).val.curve.N) : Prop :=
  iota F b a ∈ D.W i ∧ D.φ i (iota F b a) ∈ Metric.ball (0 : ℂ) D.r

/-- The chart coordinate of a point of the normalisation. -/
def zc (i : Fin D.m) (a : (F.obj b).val.curve.N) : ℂ := D.φ i (iota F b a)

theorem psi_zc {i : Fin D.m} {a : (F.obj b).val.curve.N} (h : iota F b a ∈ D.W i) :
    D.ψ i (D.zc i a) b = iota F b a := by
  have h1 := (D.chart_mem i h).2
  rwa [iota_proj] at h1

theorem zc_ball {i : Fin D.m} {a : (F.obj b).val.curve.N} (h : iota F b a ∈ D.W i) :
    D.zc i a ∈ Metric.ball (0 : ℂ) 1 := (D.chart_mem i h).1

theorem near_psi {i : Fin D.m} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) D.r)
    {a : (F.obj b).val.curve.N} (h : iota F b a = D.ψ i z b) : D.Near i a ∧ D.zc i a = z := by
  have h1 := D.psi_mem i (D.ball_sub hz)
  have h2 : D.zc i a = z := by
    unfold zc
    rw [h, h1.2.2]
  refine ⟨⟨h ▸ h1.1, ?_⟩, h2⟩
  show D.zc i a ∈ _
  rw [h2]; exact hz

theorem near_exists (a : (F.obj b).val.curve.N) : ∃ i, D.Near i a := by
  obtain ⟨i, z, hz, h⟩ := D.cov _ (iota_proj a)
  exact ⟨i, (D.near_psi (D.half_sub (Metric.ball_subset_closedBall hz)) h.symm).1⟩

theorem isOpen_mem (i : Fin D.m) : IsOpen {a : (F.obj b).val.curve.N | iota F b a ∈ D.W i} :=
  (D.hW i).1.preimage iota_smooth.continuous

theorem zc_smooth {i : Fin D.m} {a : (F.obj b).val.curve.N} (h : iota F b a ∈ D.W i) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (D.zc i) a :=
  ((D.hW i).2.2.1.contMDiffAt ((D.hW i).1.mem_nhds h)).comp a (iota_smooth a)

theorem zc_mdiff {i : Fin D.m} {a : (F.obj b).val.curve.N} (h : iota F b a ∈ D.W i) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (D.zc i) a :=
  (D.zc_smooth h).mdifferentiableAt le_top

theorem isOpen_near (i : Fin D.m) : IsOpen {a : (F.obj b).val.curve.N | D.Near i a} := by
  have h : ContinuousOn (D.zc i) {a | iota F b a ∈ D.W i} := fun a ha =>
    (D.zc_smooth ha).continuousAt.continuousWithinAt
  exact h.isOpen_inter_preimage (D.isOpen_mem i) Metric.isOpen_ball

/-- The derivative of the chart coordinate. -/
def cz (i : Fin D.m) (a : (F.obj b).val.curve.N) : ℂ :=
  mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (D.zc i) a (1 : ℂ)

theorem cz_ne {i : Fin D.m} {a : (F.obj b).val.curve.N} (h : iota F b a ∈ D.W i) :
    D.cz i a ≠ 0 := by
  intro h0
  apply iota_deriv_ne (F := F) (b := b) a
  have hz := D.zc_ball h
  have hψ : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) (fun z => D.ψ i z b) (D.zc i a) := by
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × BaseModel g n) ω
        (fun z : ℂ => (z, D.s0)) (D.zc i a) :=
      (contDiff_id.prod contDiff_const).contMDiff.contMDiffAt
    have h2 := (D.Ψ_mdiff i (D.mem_good hz)).comp (D.zc i a) (h1.mdifferentiableAt le_top)
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    exact (D.Ψ_s0 i w).symm
  have he : iota F b =ᶠ[𝓝 a] (fun z => D.ψ i z b) ∘ D.zc i := by
    filter_upwards [(D.isOpen_mem i).mem_nhds h] with a' ha'
    exact (D.psi_zc ha').symm
  rw [he.mfderiv_eq, mfderiv_comp a hψ (D.zc_mdiff h)]
  have h3 : (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (D.zc i) a (1 : ℂ)) = 0 := h0
  show mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) (fun z => D.ψ i z b) (D.zc i a)
    (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (D.zc i) a (1 : ℂ)) = 0
  rw [show mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (D.zc i) a (1 : ℂ) = (0 : ℂ) from h3]
  exact map_zero _

theorem near_overlap {i j : Fin D.m} {a : (F.obj b).val.curve.N} (hi : D.Near i a)
    (hj : D.Near j a) : D.zc i a ∈ D.O i j ∧ D.G i j (D.zc i a) = D.zc j a := by
  have h1 : D.G i j (D.zc i a) = D.zc j a := by
    show D.φ j (D.ψ i (D.zc i a) b) = _
    rw [D.psi_zc hi.1]; rfl
  refine ⟨D.mem_O_iff.2 ⟨hi.2, ?_, ?_⟩, h1⟩
  · rw [D.psi_zc hi.1]; exact hj.1
  · rw [h1]; exact hj.2

theorem cz_overlap {i j : Fin D.m} {a : (F.obj b).val.curve.N} (hi : iota F b a ∈ D.W i)
    (hj : iota F b a ∈ D.W j) : D.cz j a = deriv (D.G i j) (D.zc i a) * D.cz i a := by
  have hdom : D.zc i a ∈ D.Dom i j := ⟨D.zc_ball hi, by rw [D.psi_zc hi]; exact hj⟩
  have he : D.zc j =ᶠ[𝓝 a] D.G i j ∘ D.zc i := by
    filter_upwards [(D.isOpen_mem i).mem_nhds hi] with a' ha'
    show D.zc j a' = D.φ j (D.ψ i (D.zc i a') b)
    rw [D.psi_zc ha']; rfl
  have hG : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (D.G i j) (D.zc i a) :=
    (D.G_analytic hdom).differentiableAt.mdifferentiableAt
  unfold cz
  rw [he.mfderiv_eq, mfderiv_comp a hG (D.zc_mdiff hi), mfderiv_eq_fderiv]
  set c : ℂ := mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (D.zc i) a (1 : ℂ)
  show fderiv ℂ (D.G i j) (D.zc i a) c = deriv (D.G i j) (D.zc i a) * c
  have hc : c = c • (1 : ℂ) := by simp
  rw [hc, map_smul, fderiv_deriv, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]

/-! ## Base chart derivatives -/

theorem hasMFDerivAt_base :
    HasMFDerivAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) (chartAt (BaseModel g n) b) b
      (ContinuousLinearMap.id ℂ (BaseModel g n)) := by
  refine ⟨(chartAt (BaseModel g n) b).continuousAt (mem_chart_source _ b), ?_⟩
  simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
    modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
    range_id, hasFDerivWithinAt_univ]
  refine (hasFDerivAt_id (𝕜 := ℂ) (chartAt (BaseModel g n) b b)).congr_of_eventuallyEq ?_
  have hm : chartAt (BaseModel g n) b b ∈ (chartAt (BaseModel g n) b).target :=
    (chartAt (BaseModel g n) b).map_source (mem_chart_source _ b)
  filter_upwards [(chartAt (BaseModel g n) b).open_target.mem_nhds hm] with s hs
  exact (chartAt (BaseModel g n) b).right_inv hs

theorem hasMFDerivAt_base_symm :
    HasMFDerivAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n)
      (chartAt (BaseModel g n) b).symm D.s0 (ContinuousLinearMap.id ℂ (BaseModel g n)) := by
  refine ⟨(chartAt (BaseModel g n) b).continuousAt_symm D.s0_mem, ?_⟩
  simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
    modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
    range_id, hasFDerivWithinAt_univ, D.symm_s0]
  refine (hasFDerivAt_id (𝕜 := ℂ) D.s0).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (BaseModel g n) b).open_target.mem_nhds D.s0_mem] with s hs
  exact (chartAt (BaseModel g n) b).right_inv hs

theorem proj_tang {i : Fin D.m} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (u : ℂ)
    (v : BaseModel g n) :
    (show BaseModel g n from
      mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj (D.ψ i z b)
        (D.tang i z (u, v))) = v := by
  have hg := D.mem_good hz
  have hp : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj
      (D.Ψ i (z, D.s0)) := (F.hol _).mdifferentiableAt le_top
  have h1 := hp.hasMFDerivAt.comp (z, D.s0) (D.Ψ_mdiff i hg).hasMFDerivAt
  have hsnd : HasMFDerivAt 𝓘(ℂ, ℂ × BaseModel g n) 𝓘(ℂ, BaseModel g n)
      (Prod.snd : ℂ × BaseModel g n → BaseModel g n) (z, D.s0)
      (ContinuousLinearMap.snd ℂ ℂ (BaseModel g n)) :=
    hasFDerivAt_snd.hasMFDerivAt
  have h2 := (D.hasMFDerivAt_base_symm).comp (z, D.s0) hsnd
  have he : (F.F.proj ∘ D.Ψ i) =ᶠ[𝓝 (z, D.s0)]
      ((chartAt (BaseModel g n) b).symm ∘ Prod.snd) := by
    filter_upwards [D.isOpen_good.mem_nhds hg] with p hp
    exact ((D.hW i).2.2.2.2.1 p.1 hp.1 _ hp.2.2).2.1
  have h3 := h1.mfderiv
  rw [he.mfderiv_eq, h2.mfderiv] at h3
  have h4 := DFunLike.congr_fun h3 (u, v)
  rw [D.Ψ_s0] at h4
  exact h4.symm

theorem mark_tang {i : Fin D.m} {k : Fin n} (hk : ∀ t ∈ D.V, D.ψ i 0 t = F.F.mark k t)
    (v : BaseModel g n) :
    (show TotalModel g n from
      mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (F.F.mark k) b v)
      = D.tang i 0 ((0 : ℂ), v) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := D.ball_sub D.zero_mem
  have hpair : HasMFDerivAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × BaseModel g n)
      (fun s : BaseModel g n => ((0 : ℂ), s)) D.s0
      (ContinuousLinearMap.inr ℂ ℂ (BaseModel g n)) :=
    (hasFDerivAt_prod_mk_right (0 : ℂ) D.s0).hasMFDerivAt
  have hpt : chartAt (BaseModel g n) b b = D.s0 := rfl
  have hΨ : MDifferentiableAt 𝓘(ℂ, ℂ × BaseModel g n) 𝓘(ℂ, TotalModel g n) (D.Ψ i)
      ((0 : ℂ), D.s0) := D.Ψ_mdiff i (D.mem_good h0)
  have h1 : HasMFDerivAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n)
      (D.Ψ i ∘ fun s => ((0 : ℂ), s)) D.s0
      ((D.tang i 0).comp (ContinuousLinearMap.inr ℂ ℂ (BaseModel g n))) :=
    hΨ.hasMFDerivAt.comp D.s0 hpair
  rw [← hpt] at h1
  have h2 := h1.comp b (hasMFDerivAt_base (F := F) (b := b))
  have he : F.F.mark k =ᶠ[𝓝 b]
      ((D.Ψ i ∘ fun s => ((0 : ℂ), s)) ∘ chartAt (BaseModel g n) b) := by
    filter_upwards [(chartAt (BaseModel g n) b).open_source.mem_nhds (mem_chart_source _ b),
      D.hV.mem_nhds D.hb] with t ht htV
    show F.F.mark k t =
      D.ψ i 0 ((chartAt (BaseModel g n) b).symm (chartAt (BaseModel g n) b t))
    rw [(chartAt (BaseModel g n) b).left_inv ht]
    exact (hk t htV).symm
  have h3 := (h2.congr_of_eventuallyEq he).mfderiv
  exact DFunLike.congr_fun h3 v

/-! ## The lift -/

/-- The chart used at a point of the normalisation. -/
def pick (a : (F.obj b).val.curve.N) : Fin D.m := Classical.choose (D.near_exists a)

theorem pick_near (a : (F.obj b).val.curve.N) : D.Near (D.pick a) a :=
  Classical.choose_spec (D.near_exists a)

/-- The lifted tangent vector read in the chart `i`. -/
def liftAt (v : BaseModel g n) (w : Fin D.m → ℂ → ℂ) (i : Fin D.m)
    (a : (F.obj b).val.curve.N) : TotalModel g n :=
  D.tang i (D.zc i a) (-w i (D.zc i a), v)

theorem liftAt_eq {v : BaseModel g n} {w : Fin D.m → ℂ → ℂ}
    (hrel : ∀ i j, ∀ z ∈ D.O i j, D.KS i j v z + D.δ w i j z = 0)
    {i j : Fin D.m} {a : (F.obj b).val.curve.N} (hi : D.Near i a) (hj : D.Near j a) :
    D.liftAt v w i a = D.liftAt v w j a := by
  obtain ⟨hO, hG⟩ := D.near_overlap hi hj
  have hdom := D.O_dom hO
  have h := hrel i j _ hO
  unfold δ at h
  unfold liftAt
  rw [D.tang_overlap' hdom, hG]
  congr 2
  have hne := D.G_deriv_ne hdom
  rw [hG] at h
  have h' : -w i (D.zc i a) + D.KS i j v (D.zc i a)
      = -(w j (D.zc j a) / deriv (D.G i j) (D.zc i a)) := by
    linear_combination h
  rw [h', mul_neg, mul_div_cancel₀ _ hne]

theorem isLift {v : BaseModel g n} {w : Fin D.m → ℂ → ℂ} (hb : (F.obj b).val.curve.nodes = ∅)
    (hw : D.VF w) (hrel : ∀ i j, ∀ z ∈ D.O i j, D.KS i j v z + D.δ w i j z = 0) :
    IsLift F b v (fun s => D.liftAt v w (D.pick ((F.norm b).symm s)) ((F.norm b).symm s)) := by
  have hval : ∀ s, ((F.geom.norm b).ν s).val = iota F b ((F.norm b).symm s) := by
    intro s
    unfold iota
    rw [(F.norm b).apply_symm_apply]
  have hxi : ∀ (i : Fin D.m) s, D.Near i ((F.norm b).symm s) →
      D.liftAt v w (D.pick ((F.norm b).symm s)) ((F.norm b).symm s)
        = D.liftAt v w i ((F.norm b).symm s) :=
    fun i s h => D.liftAt_eq hrel (D.pick_near _) h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s0
    set a0 := (F.norm b).symm s0 with ha0
    set i := D.pick a0 with hi
    have hnear : D.Near i a0 := D.pick_near a0
    set z0 := D.zc i a0 with hz0
    have hz0r : z0 ∈ Metric.ball (0 : ℂ) D.r := hnear.2
    have hz01 := D.ball_sub hz0r
    set y0 := ((F.geom.norm b).ν s0).val with hy0
    have hy0ψ : D.ψ i z0 b = y0 := by
      rw [hz0, D.psi_zc hnear.1, hy0, hval]
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨F.holNorm b s0, ?_⟩
    set c := chartAt (TotalModel g n) y0 with hc
    set H : ℂ × BaseModel g n → TotalModel g n := fun p => c (D.Ψ i p) with hH
    set gg : ℂ → TotalModel g n := fun z => fderiv ℂ H (z, D.s0) (-w i z, v) with hgg
    have hHan : AnalyticAt ℂ H (z0, D.s0) := by
      refine D.analytic_comp c.open_source contMDiffOn_chart i hz01 ?_
      rw [hy0ψ]; exact mem_chart_source _ y0
    have hwz : ContDiffAt ℂ ω (w i) z0 :=
      (((hw.1 i).analyticOnNhd Metric.isOpen_ball) z0 hz0r).contDiffAt
    have hgg_smooth : ContDiffAt ℂ ω gg z0 := by
      have h1 : ContDiffAt ℂ ω (fderiv ℂ H) (z0, D.s0) :=
        hHan.contDiffAt.fderiv_right le_top
      have h2 : ContDiffAt ℂ ω (fun z : ℂ => fderiv ℂ H (z, D.s0)) z0 :=
        h1.comp z0 (contDiffAt_id.prod contDiffAt_const)
      exact h2.clm_apply (hwz.neg.prod contDiffAt_const)
    have hzeta : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun s => D.φ i ((F.geom.norm b).ν s).val) s0 := by
      have hW : y0 ∈ D.W i := by rw [← hy0ψ]; exact (D.psi_mem i hz01).1
      exact ((D.hW i).2.2.1.contMDiffAt ((D.hW i).1.mem_nhds hW)).comp s0 (F.holNorm b s0)
    have hz0' : D.φ i ((F.geom.norm b).ν s0).val = z0 := by
      rw [hz0]; unfold zc; rw [hval]
    have hcomp : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω
        (gg ∘ fun s => D.φ i ((F.geom.norm b).ν s).val) s0 := by
      refine ContMDiffAt.comp s0 ?_ hzeta
      rw [hz0']
      exact hgg_smooth.contMDiffAt
    refine hcomp.congr_of_eventuallyEq ?_
    have hopen : ∀ᶠ s in 𝓝 s0, D.Near i ((F.norm b).symm s) :=
      (F.norm b).symm.continuous.continuousAt.preimage_mem_nhds
        ((D.isOpen_near i).mem_nhds hnear)
    have hsrc : ∀ᶠ s in 𝓝 s0, ((F.geom.norm b).ν s).val ∈ c.source :=
      (F.holNorm b).continuous.continuousAt.preimage_mem_nhds
        (c.open_source.mem_nhds (mem_chart_source _ y0))
    filter_upwards [hopen, hsrc] with s hs hsc
    set a := (F.norm b).symm s with ha
    have hzs : D.φ i ((F.geom.norm b).ν s).val = D.zc i a := by
      unfold zc; rw [hval]
    have hys : D.ψ i (D.zc i a) b = ((F.geom.norm b).ν s).val := by
      rw [D.psi_zc hs.1, hval]
    rw [Function.comp_apply, hzs, hxi i s hs]
    have hc1 : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) c
        (D.ψ i (D.zc i a) b) := by
      rw [hys]; exact mdifferentiableAt_atlas (chart_mem_atlas _ y0) hsc
    have hzb : D.zc i a ∈ Metric.ball (0 : ℂ) 1 := D.ball_sub hs.2
    have h4 := D.fderiv_comp_eq (f := c) i hzb hc1 (-w i (D.zc i a), v)
    rw [hys] at h4
    have h6 : (trivializationAt (TotalModel g n) (TangentSpace 𝓘(ℂ, TotalModel g n)) y0
        ⟨((F.geom.norm b).ν s).val, D.liftAt v w i a⟩).2 =
        (show TotalModel g n from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) c
          (((F.geom.norm b).ν s).val) (D.liftAt v w i a)) := by
      have hcd : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) c
          (((F.geom.norm b).ν s).val) := mdifferentiableAt_atlas (chart_mem_atlas _ y0) hsc
      rw [TangentBundle.trivializationAt_apply, hcd.mfderiv]
      simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
        modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
        range_id, fderivWithin_univ, hc]
      rfl
    refine h6.trans ?_
    exact h4.symm
  · intro z z' h
    rw [normalization_injective F b hb h]
  · intro s
    set a := (F.norm b).symm s with ha
    have hn := D.pick_near a
    have hys : D.ψ (D.pick a) (D.zc (D.pick a) a) b = ((F.geom.norm b).ν s).val := by
      rw [D.psi_zc hn.1, hval]
    rw [← hys]
    exact D.proj_tang (D.ball_sub hn.2) _ v
  · intro k s hs
    obtain ⟨i, hi, _⟩ := D.mks k
    have h1 : iota F b ((F.norm b).symm s) = D.ψ i 0 b := by
      rw [← hval, hs, hi b D.hb]
    obtain ⟨hn, hz⟩ := D.near_psi D.zero_mem h1
    rw [hxi i s hn]
    unfold liftAt
    rw [hz, hw.2 i ⟨k, hi⟩, neg_zero]
    exact (D.mark_tang hi v).symm

/-! ## Injectivity -/

theorem KS_zero (i j : Fin D.m) (z : ℂ) : D.KS i j 0 z = 0 := by
  have h := D.KS_smul i j 0 0 z
  rwa [zero_smul, zero_mul] at h

theorem base_zero (hb : (F.obj b).val.curve.nodes = ∅) (hks : KSInjective F b)
    {v : BaseModel g n} {w : Fin D.m → ℂ → ℂ} (hw : D.VF w)
    (hrel : ∀ i j, ∀ z ∈ D.O i j, D.KS i j v z + D.δ w i j z = 0) : v = 0 :=
  (ksInjective_iff F b).1 hks v _ (D.isLift hb hw hrel)

theorem vertical_zero (hb : (F.obj b).val.curve.nodes = ∅) {w : Fin D.m → ℂ → ℂ} (hw : D.VF w)
    (hrel : ∀ i j, ∀ z ∈ D.O i j, D.δ w i j z = 0) :
    ∀ i, ∀ z ∈ Metric.ball (0 : ℂ) D.r, w i z = 0 := by
  classical
  set X : (F.obj b).val.curve.N → ℂ :=
    fun a => -w (D.pick a) (D.zc (D.pick a) a) / D.cz (D.pick a) a with hXdef
  have hX : ∀ i a, D.Near i a → X a = -w i (D.zc i a) / D.cz i a := by
    intro i a hi
    have hp := D.pick_near a
    show -w (D.pick a) (D.zc (D.pick a) a) / D.cz (D.pick a) a = _
    set j := D.pick a
    obtain ⟨hO, hG⟩ := D.near_overlap hi hp
    have h := hrel i j _ hO
    unfold δ at h
    rw [hG, sub_eq_zero] at h
    have hne := D.G_deriv_ne (D.O_dom hO)
    have hci := D.cz_ne hi.1
    rw [D.cz_overlap hi.1 hp.1, ← h]
    field_simp
  have hzero : ∀ a, X a = 0 := by
    refine Uniq.field_eq_zero (F.obj b).val hb (F.obj b).property X ?_ ?_
    · intro ψ' κ U hU hUo hψ' hκ hκψ u0 hu0
      refine DifferentiableAt.differentiableWithinAt ?_
      obtain ⟨i, hi⟩ := D.near_exists (ψ' u0)
      set f : ℂ → ℂ := D.zc i ∘ ψ' with hf
      have hψ'd : ∀ u ∈ U, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ' u := fun u hu =>
        ((hψ').contMDiffAt (hU.mem_nhds hu)).mdifferentiableAt le_top
      set U' : Set ℂ := U ∩ ψ' ⁻¹' {a | D.Near i a} with hU'
      have hU'o : IsOpen U' :=
        hψ'.continuousOn.isOpen_inter_preimage hU (D.isOpen_near i)
      have hu0' : u0 ∈ U' := ⟨hu0, hi⟩
      have hfd : DifferentiableOn ℂ f U' := by
        intro u hu
        exact (((D.zc_mdiff hu.2.1).comp u (hψ'd u hu.1)).differentiableAt).differentiableWithinAt
      have hfan : AnalyticOnNhd ℂ f U' := hfd.analyticOnNhd hU'o
      have key : ∀ u ∈ U', (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) κ (ψ' u) (X (ψ' u)))
          = -w i (f u) / deriv f u := by
        intro u hu
        set a := ψ' u with ha
        set d : ℂ := mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ' u (1 : ℂ) with hd
        set e : ℂ := mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) κ a (1 : ℂ) with he
        have hlin : ∀ (L : ℂ →L[ℂ] ℂ) (t : ℂ), L t = t * L 1 := by
          intro L t
          have ht : t = t • (1 : ℂ) := by simp
          conv_lhs => rw [ht]
          rw [map_smul, smul_eq_mul]
        have hκa : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) κ a :=
          (hκ.contMDiffAt (hUo.mem_nhds (mem_image_of_mem _ hu.1))).mdifferentiableAt le_top
        have hed : d * e = 1 := by
          have h1 := mfderiv_comp u hκa (hψ'd u hu.1)
          have h2 : (κ ∘ ψ') =ᶠ[𝓝 u] id := by
            filter_upwards [hU.mem_nhds hu.1] with x hx
            exact hκψ x hx
          rw [h2.mfderiv_eq, mfderiv_id] at h1
          have h3 := DFunLike.congr_fun h1 (1 : ℂ)
          have h4 : (1 : ℂ) =
              (show ℂ →L[ℂ] ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) κ a) d := h3
          rw [hlin] at h4
          exact h4.symm
        have hderiv : deriv f u = D.cz i a * d := by
          have h1 := mfderiv_comp u (D.zc_mdiff hu.2.1) (hψ'd u hu.1)
          rw [← hf, mfderiv_eq_fderiv] at h1
          have h3 := DFunLike.congr_fun h1 (1 : ℂ)
          have h4 : fderiv ℂ f u 1 =
              (show ℂ →L[ℂ] ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (D.zc i) a) d := h3
          rw [fderiv_deriv, hlin] at h4
          rw [h4, mul_comm]
          rfl
        have hκX : (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) κ a (X a)) = X a * e :=
          hlin (show ℂ →L[ℂ] ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) κ a) (X a)
        rw [hκX, hX i a hu.2, hderiv]
        have hfu : f u = D.zc i a := rfl
        rw [hfu, show e = d⁻¹ from eq_inv_of_mul_eq_one_right hed, ← div_eq_mul_inv, div_div]
      have hne : ∀ u ∈ U', deriv f u ≠ 0 := by
        intro u hu h0
        have h1 := mfderiv_comp u (D.zc_mdiff hu.2.1) (hψ'd u hu.1)
        rw [← hf, mfderiv_eq_fderiv] at h1
        have h3 := DFunLike.congr_fun h1 (1 : ℂ)
        have hfd1 : fderiv ℂ f u (1 : ℂ) = 0 := by
          rw [fderiv_deriv, h0]
        have hκa : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) κ (ψ' u) :=
          (hκ.contMDiffAt (hUo.mem_nhds (mem_image_of_mem _ hu.1))).mdifferentiableAt le_top
        set d : ℂ := mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ' u (1 : ℂ) with hd
        have h4 : (0 : ℂ) =
            (show ℂ →L[ℂ] ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (D.zc i) (ψ' u)) d :=
          hfd1.symm.trans h3
        have ht : d = d • (1 : ℂ) := by simp
        rw [ht, map_smul, smul_eq_mul] at h4
        have hd0 : d ≠ 0 := by
          intro hd0
          have h5 := mfderiv_comp u hκa (hψ'd u hu.1)
          have h6 : (κ ∘ ψ') =ᶠ[𝓝 u] id := by
            filter_upwards [hU.mem_nhds hu.1] with x hx
            exact hκψ x hx
          rw [h6.mfderiv_eq, mfderiv_id] at h5
          have h7 := DFunLike.congr_fun h5 (1 : ℂ)
          have h8 : (1 : ℂ) =
              (show ℂ →L[ℂ] ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) κ (ψ' u)) d := h7
          rw [hd0, map_zero] at h8
          exact one_ne_zero h8
        exact D.cz_ne hu.2.1 ((mul_eq_zero.1 h4.symm).resolve_left hd0)
      have hfz : f u0 ∈ Metric.ball (0 : ℂ) D.r := hi.2
      have hdiff : DifferentiableAt ℂ (fun u => -w i (f u) / deriv f u) u0 := by
        have hwd : DifferentiableAt ℂ (w i) (f u0) :=
          (hw.1 i).differentiableAt (Metric.isOpen_ball.mem_nhds hfz)
        exact ((hwd.comp u0 (hfan u0 hu0').differentiableAt).neg).div
          (hfan.deriv u0 hu0').differentiableAt (hne u0 hu0')
      refine hdiff.congr_of_eventuallyEq ?_
      filter_upwards [hU'o.mem_nhds hu0'] with u hu
      exact key u hu
    · intro a k ha
      obtain ⟨i, hi, _⟩ := D.mks k
      have h1 : iota F b a = D.ψ i 0 b := by rw [iota_mark a k ha, hi b D.hb]
      obtain ⟨hn, hz⟩ := D.near_psi D.zero_mem h1
      rw [hX i a hn, hz, hw.2 i ⟨k, hi⟩, neg_zero, zero_div]
  intro i z hz
  obtain ⟨a, ha⟩ := iota_surj (F := F) (b := b) (D.psi_mem i (D.ball_sub hz)).2.1
  obtain ⟨hn, hzc⟩ := D.near_psi hz ha
  have h := hzero a
  rw [hX i a hn, hzc, div_eq_zero_iff, neg_eq_zero] at h
  exact h.resolve_right (D.cz_ne hn.1)

/-- The linearised Cousin operator is injective. -/
theorem injective (hb : (F.obj b).val.curve.nodes = ∅) (hks : KSInjective F b)
    {v : BaseModel g n} {w : Fin D.m → ℂ → ℂ} (hw : D.VF w)
    (hrel : ∀ i j, ∀ z ∈ D.O i j, D.KS i j v z + D.δ w i j z = 0) :
    v = 0 ∧ ∀ i, ∀ z ∈ Metric.ball (0 : ℂ) D.r, w i z = 0 := by
  have hv := D.base_zero hb hks hw hrel
  refine ⟨hv, D.vertical_zero hb hw fun i j z hz => ?_⟩
  have h := hrel i j z hz
  rwa [hv, D.KS_zero, zero_add] at h

end Cover

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.CousinLinear

end
