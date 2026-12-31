import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.FibreChart
import ImplicitAtlas.Specs.Full.AN.NodalFamily

/-!
# Joint smoothness of a local fibre trivialization

The integrated `LocalFibreTriv` records continuity of `Φ (b, z)` and holomorphy in the fibre
variable `z`.  Here we prove that `Φ` is smooth in both variables, using the inverse function
theorem for `(projection, fibre coordinate)`, and deduce that the fibre derivative `∂_z Φ` is a
smooth vertical vector field.
-/

noncomputable section

open Set Filter Metric Bundle
open scoped Topology Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.FibreChart

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails

private lemma contDiffAt_real_of_hol
    {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    {f : M → N} {x : M} (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F) ω f x) :
    ContDiffAt ℝ ∞ (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, F) x f) (extChartAt 𝓘(ℝ, E) x x) := by
  have h := (contMDiffAt_iff.mp hf).2
  have h' : ContDiffAt ℂ ω (writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, F) x f)
      (extChartAt 𝓘(ℂ, E) x x) := by
    simpa [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] using h
  exact (h'.restrict_scalars ℝ).of_le le_top

private lemma mdifferentiableAt_real_of_hol
    {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    {f : M → N} {x : M} (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F) ω f x) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x := by
  have hc : ContinuousAt f x := hf.continuousAt
  have hdr : DifferentiableAt ℝ (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, F) x f)
      (extChartAt 𝓘(ℝ, E) x x) :=
    (contDiffAt_real_of_hol hf).differentiableAt (by exact_mod_cast le_top)
  exact ⟨hc.continuousWithinAt, by
    simpa [modelWithCornersSelf_coe, range_id] using hdr.differentiableWithinAt⟩

variable {g k : ℕ} {Q : CurvePatch g k} {b₀ : Q.B} {p : Q.T}

local instance patchTotal (Q : CurvePatch g k) :
    IsManifold 𝓘(ℝ, TotalModel g k) ∞ Q.T := Q.geom.total

local instance patchBase (Q : CurvePatch g k) :
    IsManifold 𝓘(ℝ, BaseModel g k) ∞ Q.B := Q.geom.base

/-- The trivialization is jointly smooth in the base point and the fibre coordinate. -/
theorem contMDiffOn_triv (triv : LocalFibreTriv Q b₀ p) :
    ContMDiffOn (𝓘(ℝ, BaseModel g k).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, TotalModel g k) ∞ triv.Φ
      (triv.U_B ×ˢ ball (0 : ℂ) triv.R) := by
  haveI := Q.geom.total
  haveI := Q.geom.base
  rintro ⟨b, ζ⟩ ⟨hb, hζ⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  obtain ⟨w, hw⟩ : ∃ w, w = triv.Φ (b, ζ) := ⟨_, rfl⟩
  have hwW : w ∈ triv.W_T := hw ▸ triv.Φ_mem b hb ζ hζ
  have hwp : Q.F.proj w = b := hw ▸ triv.Φ_proj b hb ζ hζ
  have hwc : triv.coord w = ζ := hw ▸ triv.coord_Φ b hb ζ hζ
  let φT := extChartAt 𝓘(ℝ, TotalModel g k) w
  let φB := extChartAt 𝓘(ℝ, BaseModel g k) b
  let prj : TotalModel g k → BaseModel g k := fun x => φB (Q.F.proj (φT.symm x))
  let κ : TotalModel g k → ℂ := fun x => triv.coord (φT.symm x)
  have hπ : ContDiffAt ℝ ∞ prj (φT w) := by
    have h := (contMDiffAt_iff.mp (Q.geom.projection w)).2
    rw [hwp] at h
    simpa [prj, φT, φB, Function.comp_def, ModelWithCorners.Boundaryless.range_eq_univ,
      contDiffWithinAt_univ] using h
  have hκ : ContDiffAt ℝ ∞ κ (φT w) := by
    have h := contDiffAt_real_of_hol (triv.coord_hol.contMDiffAt (triv.W_T_open.mem_nhds hwW))
    simpa [writtenInExtChartAt, κ, φT, Function.comp_def] using h
  have hΦb := (triv.Φ_hol b hb).contMDiffAt (isOpen_ball.mem_nhds hζ)
  let c : ℂ → TotalModel g k := fun z => φT (triv.Φ (b, z))
  have hc : ContDiffAt ℝ ∞ c ζ := by
    have h := contDiffAt_real_of_hol hΦb
    have hfx : triv.Φ (b, ζ) = w := hw.symm
    simpa [writtenInExtChartAt, c, φT, hfx, Function.comp_def] using h
  have hsrc : ∀ᶠ z in 𝓝 ζ, z ∈ ball (0 : ℂ) triv.R ∧ triv.Φ (b, z) ∈ φT.source := by
    refine Filter.Eventually.and (isOpen_ball.mem_nhds hζ) ?_
    refine hΦb.continuousAt.preimage_mem_nhds ?_
    rw [← hw]
    exact extChartAt_source_mem_nhds (I := 𝓘(ℝ, TotalModel g k)) w
  have hπc : ∀ᶠ z in 𝓝 ζ, prj (c z) = φB b := by
    filter_upwards [hsrc] with z hz
    simp only [prj, c, φT.left_inv hz.2, triv.Φ_proj b hb z hz.1]
  have hκc : ∀ᶠ z in 𝓝 ζ, κ (c z) = z := by
    filter_upwards [hsrc] with z hz
    simp only [κ, c, φT.left_inv hz.2, triv.coord_Φ b hb z hz.1]
  have hcζ : c ζ = φT w := by simp only [c, hw]
  have hcd : HasFDerivAt c (fderiv ℝ c ζ) ζ :=
    (hc.differentiableAt (by exact_mod_cast le_top)).hasFDerivAt
  have hπd : HasFDerivAt prj (fderiv ℝ prj (φT w)) (c ζ) := by
    rw [hcζ]
    exact (hπ.differentiableAt (by exact_mod_cast le_top)).hasFDerivAt
  have hκd : HasFDerivAt κ (fderiv ℝ κ (φT w)) (c ζ) := by
    rw [hcζ]
    exact (hκ.differentiableAt (by exact_mod_cast le_top)).hasFDerivAt
  have h1 : (fderiv ℝ prj (φT w)).comp (fderiv ℝ c ζ) = 0 :=
    (hπd.comp ζ hcd).unique ((hasFDerivAt_const (φB b) ζ).congr_of_eventuallyEq hπc)
  have h2 : (fderiv ℝ κ (φT w)).comp (fderiv ℝ c ζ) = ContinuousLinearMap.id ℝ ℂ :=
    (hκd.comp ζ hcd).unique ((hasFDerivAt_id ζ).congr_of_eventuallyEq hκc)
  have hsurj : Function.Surjective (fderiv ℝ prj (φT w)) := by
    have hm : MDifferentiableAt 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, BaseModel g k) Q.F.proj w :=
      (Q.geom.projection w).mdifferentiableAt (by exact_mod_cast le_top)
    have hmf : mfderiv 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, BaseModel g k) Q.F.proj w
        = fderiv ℝ prj (φT w) := by
      rw [hm.mfderiv]
      simp [writtenInExtChartAt, prj, φT, φB, hwp, Function.comp_def,
        ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]
    have hs : Function.Surjective
        (mfderiv 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, BaseModel g k) Q.F.proj w) := triv.W_T_smooth hwW
    intro v
    obtain ⟨u, hu⟩ := hs v
    exact ⟨u, by rw [← hmf]; exact hu⟩
  let D : TotalModel g k →L[ℝ] BaseModel g k × ℂ :=
    (fderiv ℝ prj (φT w)).prod (fderiv ℝ κ (φT w))
  have hDs : Function.Surjective D := by
    rintro ⟨v, u⟩
    obtain ⟨x, hx⟩ := hsurj v
    refine ⟨x + fderiv ℝ c ζ (u - fderiv ℝ κ (φT w) x), ?_⟩
    have e1 : ∀ s, fderiv ℝ prj (φT w) (fderiv ℝ c ζ s) = 0 := fun s => by
      have := DFunLike.congr_fun h1 s
      simpa using this
    have e2 : ∀ s, fderiv ℝ κ (φT w) (fderiv ℝ c ζ s) = s := fun s => by
      have := DFunLike.congr_fun h2 s
      simpa using this
    simp only [D, ContinuousLinearMap.prod_apply, map_add, hx, e1, e2, add_zero,
      Prod.mk_add_mk, add_sub_cancel]
  have hfr : Module.finrank ℝ (TotalModel g k) = Module.finrank ℝ (BaseModel g k × ℂ) := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype,
      Complex.finrank_real_complex]
    simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    omega
  have hDi : Function.Injective D.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).2 hDs
  let e : TotalModel g k ≃L[ℝ] BaseModel g k × ℂ :=
    (LinearEquiv.ofBijective D.toLinearMap ⟨hDi, hDs⟩).toContinuousLinearEquiv
  let G : TotalModel g k → BaseModel g k × ℂ := fun x => (prj x, κ x)
  have hG : ContDiffAt ℝ ∞ G (φT w) := hπ.prod hκ
  have hGd : HasFDerivAt G (e : TotalModel g k →L[ℝ] BaseModel g k × ℂ) (φT w) := by
    have h := ((hπ.differentiableAt (by exact_mod_cast le_top)).hasFDerivAt).prod
      ((hκ.differentiableAt (by exact_mod_cast le_top)).hasFDerivAt)
    exact h
  have hstrict := hG.hasStrictFDerivAt' hGd (by exact_mod_cast le_top)
  obtain ⟨H, hHdef⟩ : ∃ H, H = hstrict.toPartialHomeomorph G := ⟨_, rfl⟩
  have hsource : φT w ∈ H.source := by
    rw [hHdef]; exact hstrict.mem_toPartialHomeomorph_source
  have hHcoe : ⇑H = G := by
    rw [hHdef]; exact hstrict.toPartialHomeomorph_coe
  have hGw : G (φT w) = (φB b, ζ) := by
    have hl : φT.symm (φT w) = w :=
      φT.left_inv (mem_extChartAt_source (I := 𝓘(ℝ, TotalModel g k)) w)
    simp only [G, prj, κ, hl, hwp, hwc]
  have htarget : (φB b, ζ) ∈ H.target := by
    have h := H.map_source hsource
    rwa [show H (φT w) = (φB b, ζ) by rw [hHcoe]; exact hGw] at h
  have hHsymm : H.symm (φB b, ζ) = φT w := by
    have h := H.left_inv hsource
    rwa [show H (φT w) = (φB b, ζ) by rw [hHcoe]; exact hGw] at h
  have hinv : ContDiffAt ℝ ∞ H.symm (φB b, ζ) := by
    refine H.contDiffAt_symm (f₀' := e) htarget ?_ ?_
    · rw [hHsymm, hHcoe]; exact hGd
    · rw [hHsymm, hHcoe]; exact hG
  have hΦc : ContinuousAt triv.Φ (b, ζ) :=
    triv.Φ_cont.continuousAt ((triv.U_B_open.prod isOpen_ball).mem_nhds ⟨hb, hζ⟩)
  have key : ∀ᶠ q in 𝓝 (b, ζ), triv.Φ q = φT.symm (H.symm (φB q.1, q.2)) := by
    have k1 : ∀ᶠ q in 𝓝 (b, ζ), q ∈ triv.U_B ×ˢ ball (0 : ℂ) triv.R :=
      (triv.U_B_open.prod isOpen_ball).mem_nhds ⟨hb, hζ⟩
    have k2 : ∀ᶠ q in 𝓝 (b, ζ), triv.Φ q ∈ φT.source := by
      refine hΦc.preimage_mem_nhds ?_
      rw [← hw]
      exact extChartAt_source_mem_nhds (I := 𝓘(ℝ, TotalModel g k)) w
    have k3 : ∀ᶠ q in 𝓝 (b, ζ), φT (triv.Φ q) ∈ H.source := by
      have hφ : ContinuousAt (fun q => φT (triv.Φ q)) (b, ζ) := by
        refine ContinuousAt.comp (g := φT) ?_ hΦc
        rw [← hw]
        exact continuousAt_extChartAt (I := 𝓘(ℝ, TotalModel g k)) w
      refine hφ.preimage_mem_nhds (H.open_source.mem_nhds ?_)
      rw [← hw]
      exact hsource
    filter_upwards [k1, k2, k3] with q hq1 hq2 hq3
    have hG' : H (φT (triv.Φ q)) = (φB q.1, q.2) := by
      rw [hHcoe]
      obtain ⟨b', z⟩ := q
      simp only [G, prj, κ, φT.left_inv hq2, triv.Φ_proj b' hq1.1 z hq1.2,
        triv.coord_Φ b' hq1.1 z hq1.2]
    rw [← hG', H.left_inv hq3, φT.left_inv hq2]
  have hB : ContMDiffAt (𝓘(ℝ, BaseModel g k).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, BaseModel g k × ℂ) ∞
      (fun q : Q.B × ℂ => (φB q.1, q.2)) (b, ζ) := by
    refine ContMDiffAt.prod_mk_space ?_ contMDiffAt_snd
    exact (contMDiffAt_extChartAt (I := 𝓘(ℝ, BaseModel g k)) (x := b)).comp (b, ζ)
      contMDiffAt_fst
  have hH : ContMDiffAt 𝓘(ℝ, BaseModel g k × ℂ) 𝓘(ℝ, TotalModel g k) ∞ H.symm (φB b, ζ) :=
    hinv.contMDiffAt
  have hT : ContMDiffAt 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, TotalModel g k) ∞ φT.symm (φT w) :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, TotalModel g k)) w).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, TotalModel g k)) w).mem_nhds
        (mem_extChartAt_target (I := 𝓘(ℝ, TotalModel g k)) w))
  have hcomp := hT.comp_of_eq (hH.comp (b, ζ) hB) hHsymm
  exact hcomp.congr_of_eventuallyEq key

/-- Base coordinates on which the trivialization is defined. -/
def trivBaseDom (triv : LocalFibreTriv Q b₀ p) : Set (BaseModel g k) :=
  (extChartAt 𝓘(ℝ, BaseModel g k) b₀).target ∩
    (extChartAt 𝓘(ℝ, BaseModel g k) b₀).symm ⁻¹' triv.U_B

/-- The trivialization written in base coordinates. -/
def trivMap (triv : LocalFibreTriv Q b₀ p) (q : BaseModel g k × ℂ) : Q.T :=
  triv.Φ ((extChartAt 𝓘(ℝ, BaseModel g k) b₀).symm q.1, q.2)

/-- The fibre derivative `∂_z Φ` of the trivialization, in base coordinates. -/
def trivLift (triv : LocalFibreTriv Q b₀ p) (q : BaseModel g k × ℂ) :
    TangentBundle 𝓘(ℝ, TotalModel g k) Q.T :=
  ⟨trivMap triv q,
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g k) (fun z => trivMap triv (q.1, z)) q.2 (1 : ℂ)⟩

theorem isOpen_trivBaseDom (triv : LocalFibreTriv Q b₀ p) : IsOpen (trivBaseDom triv) :=
  (continuousOn_extChartAt_symm (I := 𝓘(ℝ, BaseModel g k)) b₀).isOpen_inter_preimage
    (isOpen_extChartAt_target (I := 𝓘(ℝ, BaseModel g k)) b₀) triv.U_B_open

theorem contMDiffOn_trivMap (triv : LocalFibreTriv Q b₀ p) :
    ContMDiffOn 𝓘(ℝ, BaseModel g k × ℂ) 𝓘(ℝ, TotalModel g k) ∞ (trivMap triv)
      (trivBaseDom triv ×ˢ ball (0 : ℂ) triv.R) := by
  haveI := Q.geom.total
  haveI := Q.geom.base
  have h1 : ContMDiffOn 𝓘(ℝ, BaseModel g k × ℂ) 𝓘(ℝ, BaseModel g k) ∞
      (fun q : BaseModel g k × ℂ => (extChartAt 𝓘(ℝ, BaseModel g k) b₀).symm q.1)
      (trivBaseDom triv ×ˢ ball (0 : ℂ) triv.R) :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, BaseModel g k)) b₀).comp
      (contDiff_fst.contMDiff.contMDiffOn) (fun q hq => hq.1.1)
  have h2 : ContMDiffOn 𝓘(ℝ, BaseModel g k × ℂ) 𝓘(ℝ, ℂ) ∞
      (fun q : BaseModel g k × ℂ => q.2) (trivBaseDom triv ×ˢ ball (0 : ℂ) triv.R) :=
    contDiff_snd.contMDiff.contMDiffOn
  exact (contMDiffOn_triv triv).comp (h1.prod_mk h2) (fun q hq => ⟨hq.1.2, hq.2⟩)

/-- The fibre derivative is smooth as a map into the tangent bundle of the total space. -/
theorem contMDiffOn_trivLift (triv : LocalFibreTriv Q b₀ p) :
    ContMDiffOn 𝓘(ℝ, BaseModel g k × ℂ) (𝓘(ℝ, TotalModel g k)).tangent ∞ (trivLift triv)
      (trivBaseDom triv ×ˢ ball (0 : ℂ) triv.R) := by
  haveI := Q.geom.total
  have hO : IsOpen (trivBaseDom triv ×ˢ ball (0 : ℂ) triv.R) :=
    (isOpen_trivBaseDom triv).prod isOpen_ball
  have hF := contMDiffOn_trivMap triv
  have hc0 : ContMDiff 𝓘(ℝ, BaseModel g k × ℂ)
      (𝓘(ℝ, BaseModel g k × ℂ).prod 𝓘(ℝ, BaseModel g k × ℂ)) ∞
      (fun q : BaseModel g k × ℂ => (q, ((0 : BaseModel g k), (1 : ℂ)))) :=
    contMDiff_id.prod_mk contMDiff_const
  rw [chartedSpaceSelf_prod] at hc0
  have hσ : ContMDiff 𝓘(ℝ, BaseModel g k × ℂ) (𝓘(ℝ, BaseModel g k × ℂ)).tangent ∞
      (fun q : BaseModel g k × ℂ =>
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, BaseModel g k × ℂ)).symm
          (q, ((0 : BaseModel g k), (1 : ℂ)))) :=
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm
      (I := 𝓘(ℝ, BaseModel g k × ℂ)) (n := ⊤)).comp hc0
  have ht := hF.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hO.uniqueMDiffOn
  refine (ht.comp hσ.contMDiffOn (fun q hq => hq)).congr fun q hq => ?_
  have hFq : MDifferentiableAt 𝓘(ℝ, BaseModel g k × ℂ) 𝓘(ℝ, TotalModel g k) (trivMap triv) q :=
    (hF.contMDiffAt (hO.mem_nhds hq)).mdifferentiableAt (by exact_mod_cast le_top)
  have hincl : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, BaseModel g k × ℂ) (fun z : ℂ => (q.1, z)) q.2
      (ContinuousLinearMap.inr ℝ (BaseModel g k) ℂ) :=
    (hasFDerivAt_prod_mk_right q.1 q.2).hasMFDerivAt
  have hz := (hFq.hasMFDerivAt.comp q.2 hincl).mfderiv
  have hv : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g k) (fun z => trivMap triv (q.1, z)) q.2 (1 : ℂ)
      = mfderivWithin 𝓘(ℝ, BaseModel g k × ℂ) 𝓘(ℝ, TotalModel g k) (trivMap triv)
          (trivBaseDom triv ×ˢ ball (0 : ℂ) triv.R) q ((0 : BaseModel g k), (1 : ℂ)) := by
    rw [mfderivWithin_of_isOpen hO hq]
    exact DFunLike.congr_fun hz (1 : ℂ)
  exact congrArg (fun v => (⟨trivMap triv q, v⟩ : TangentBundle 𝓘(ℝ, TotalModel g k) Q.T)) hv

/-- The fibre derivative is vertical. -/
theorem trivLift_vertical (triv : LocalFibreTriv Q b₀ p) {q : BaseModel g k × ℂ}
    (hq : q ∈ trivBaseDom triv ×ˢ ball (0 : ℂ) triv.R) :
    (trivLift triv q).snd ∈ Q.F.vertical 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k)
      (trivLift triv q).proj := by
  haveI := Q.geom.total
  haveI := Q.geom.base
  show mfderiv 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, BaseModel g k) Q.F.proj (trivMap triv q)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g k) (fun z => trivMap triv (q.1, z)) q.2 (1 : ℂ)) = 0
  have hzd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g k)
      (fun z => trivMap triv (q.1, z)) q.2 :=
    mdifferentiableAt_real_of_hol ((triv.Φ_hol _ hq.1.2).contMDiffAt (isOpen_ball.mem_nhds hq.2))
  have hp : MDifferentiableAt 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, BaseModel g k) Q.F.proj
      (trivMap triv (q.1, q.2)) :=
    (Q.geom.projection _).mdifferentiableAt (by exact_mod_cast le_top)
  have hcomp := mfderiv_comp q.2 hp hzd
  have hconst : (Q.F.proj ∘ fun z => trivMap triv (q.1, z)) =ᶠ[𝓝 q.2]
      fun _ => (extChartAt 𝓘(ℝ, BaseModel g k) b₀).symm q.1 := by
    filter_upwards [isOpen_ball.mem_nhds hq.2] with z hz
    exact triv.Φ_proj _ hq.1.2 z hz
  rw [hconst.mfderiv_eq, mfderiv_const] at hcomp
  exact (DFunLike.congr_fun hcomp (1 : ℂ)).symm

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails
