import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab.Disk
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks.Energy

/-!
# Regular values and isolated transverse disk divisors for J-holomorphic curves

For a `J`-holomorphic stable map `b : StableMap J β g n` with normalization map
`f = b.u ∘ b.domain.curve.ν : N → X`:

1. At any point `z ∈ N` where `df_z ≠ 0`, `J`-holomorphicity forces `df_z : ℂ →L[ℝ] T_{f(z)} X`
   to be injective.
2. The critical locus `crit b = {z ∈ N | df_z = 0}` is closed (hence compact).
3. On any connected component `E b.domain K` where `f` is non-constant, there exists a point
   with `df_{z₁} ≠ 0`, and by an elementary Sard/grid-covering argument on critical values,
   there exists a regular value `x₀ = f z₀` (`z₀ ∈ E b.domain K`) avoiding any prescribed finite
   subset `F ⊆ X` (and avoiding `f '' crit b`).
4. At any regular value `x₀ = f z₀` avoiding `b.u '' specialPoints b.domain`, the fibre
   `f ⁻¹' {x₀}` is finite, and `exists_diskDivisor` yields a compact codimension-two disk divisor
   `D` inside any given open neighborhood `V` of `x₀` such that `x₀ ∈ D.interior` and
   `TransverseToDivisor D b.domain b.u`.
-/

noncomputable section
open scoped Manifold ContDiff Topology MeasureTheory
open Set Filter TopologicalSpace MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab

section RegularValue

variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X]
  {M : ClosedSymplectic V X} {J : TameJ M} {β : H₂ X} {g n : ℕ}

/-! ### 1. Injectivity of nonzero derivative of a J-holomorphic map -/

/-- At a point where the differential of a `J`-holomorphic map is nonzero, it is injective. -/
lemma jHolomorphic_deriv_injective_of_ne_zero (b : StableMap J β g n) (z : b.domain.curve.N)
    (hne : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (b.u ∘ b.domain.curve.ν) z ≠ 0) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (b.u ∘ b.domain.curve.ν) z) := by
  let L : ℂ →L[ℝ] TangentSpace 𝓘(ℝ, V) (b.u (b.domain.curve.ν z)) :=
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (b.u ∘ b.domain.curve.ν) z
  let Jx := J.ac.endo (b.u (b.domain.curve.ν z))
  have hJ : ∀ v : ℂ, L (Complex.I * v) = Jx (L v) := by
    intro v
    have h0 : (1 / 2 : ℝ) • (L v + Jx (L (Complex.I * v))) = 0 := b.hol.2 z v
    have hsum : L v + Jx (L (Complex.I * v)) = 0 := by
      rcases smul_eq_zero.mp h0 with h | h
      · norm_num at h
      · exact h
    have hneg : L v = - Jx (L (Complex.I * v)) := eq_neg_of_add_eq_zero_left hsum
    have := congrArg Jx hneg
    rw [map_neg, J.ac.sq, neg_neg] at this
    exact this.symm
  intro w₁ w₂ hw
  change ℂ at w₁ w₂
  change L w₁ = L w₂ at hw
  have hker : L (w₁ - w₂) = 0 := by rw [map_sub, hw, sub_self]
  by_contra hne_w
  have hdiff_ne : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr hne_w
  apply hne
  ext v
  change ℂ at v
  let w : ℂ := w₁ - w₂
  let q : ℂ := v / w
  have hv : v = q.re • w + q.im • (Complex.I * w) := by
    calc v = q * w := (div_mul_cancel₀ v hdiff_ne).symm
      _ = ((q.re : ℂ) + (q.im : ℂ) * Complex.I) * w := by rw [Complex.re_add_im]
      _ = q.re • w + q.im • (Complex.I * w) := by simp only [Complex.real_smul]; ring
  change L v = 0
  rw [hv, map_add, _root_.map_smul, _root_.map_smul, hJ w, hker, map_zero, smul_zero, smul_zero, add_zero]

/-! ### 2. Chart expressions and closedness of the critical locus -/

/-- The critical locus of `b.u ∘ b.domain.curve.ν` on the normalization `N`. -/
def crit (b : StableMap J β g n) : Set b.domain.curve.N :=
  {z | mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (b.u ∘ b.domain.curve.ν) z = 0}

/-- `mfderiv` of a chart in the maximal atlas is bijective. -/
lemma mfderiv_chart_bijective {F Y : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
    {c : PartialHomeomorph Y F} (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) ∞ Y)
    {y : Y} (hy : y ∈ c.source) :
    Function.Bijective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) c y) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) c y :=
    (contMDiffAt_of_mem_maximalAtlas hc hy).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) c.symm (c y) :=
    (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hy)).mdifferentiableAt (by simp)
  have hlr : (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) c.symm (c y)).comp (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) c y) =
      ContinuousLinearMap.id ℝ _ := by
    have hcomp : c.symm ∘ c =ᶠ[𝓝 y] id := by
      filter_upwards [c.open_source.mem_nhds hy] with z hz
      exact c.left_inv hz
    rw [← mfderiv_comp y h2 h1, hcomp.mfderiv_eq, mfderiv_id]
  have hrl : (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) c y).comp (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) c.symm (c y)) =
      ContinuousLinearMap.id ℝ _ := by
    have h1' : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) c (c.symm (c y)) := by
      rwa [c.left_inv hy]
    have hcomp : c ∘ c.symm =ᶠ[𝓝 (c y)] id := by
      filter_upwards [c.open_target.mem_nhds (c.map_source hy)] with v hv
      exact c.right_inv hv
    have h := mfderiv_comp (c y) h1' h2
    rw [c.left_inv hy] at h
    rw [← h, hcomp.mfderiv_eq, mfderiv_id]
  exact ⟨Function.LeftInverse.injective (fun v => by
      have := DFunLike.congr_fun hlr v
      simpa using this),
    Function.RightInverse.surjective (fun v => by
      have := DFunLike.congr_fun hrl v
      simpa using this)⟩

/-- `mfderiv` of the inverse of a chart in the maximal atlas is bijective. -/
lemma mfderiv_chart_symm_bijective {F Y : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
    {c : PartialHomeomorph Y F} (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) ∞ Y)
    {v : F} (hv : v ∈ c.target) :
    Function.Bijective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) c.symm v) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) c (c.symm v) :=
    (contMDiffAt_of_mem_maximalAtlas hc (c.map_target hv)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) c.symm v :=
    (contMDiffAt_symm_of_mem_maximalAtlas hc hv).mdifferentiableAt (by simp)
  have hlr : (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) c (c.symm v)).comp (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) c.symm v) =
      ContinuousLinearMap.id ℝ _ := by
    have hcomp : c ∘ c.symm =ᶠ[𝓝 v] id := by
      filter_upwards [c.open_target.mem_nhds hv] with w hw
      exact c.right_inv hw
    rw [← mfderiv_comp v h1 h2, hcomp.mfderiv_eq, mfderiv_id]
  have hrl : (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) c.symm v).comp (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) c (c.symm v)) =
      ContinuousLinearMap.id ℝ _ := by
    have h2' : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) c.symm (c (c.symm v)) := by
      rwa [c.right_inv hv]
    have hcomp : c.symm ∘ c =ᶠ[𝓝 (c.symm v)] id := by
      filter_upwards [c.open_source.mem_nhds (c.map_target hv)] with z hz
      exact c.left_inv hz
    have h := mfderiv_comp (c.symm v) h2' h1
    rw [c.right_inv hv] at h
    rw [← h, hcomp.mfderiv_eq, mfderiv_id]
  exact ⟨Function.LeftInverse.injective (fun w => by
      have := DFunLike.congr_fun hlr w
      simpa using this),
    Function.RightInverse.surjective (fun w => by
      have := DFunLike.congr_fun hrl w
      simpa using this)⟩

/-- Smoothness of `c ∘ f ∘ φ.symm` on the overlap domain. -/
lemma contDiffOn_chart_comp {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℝ, ℂ) ∞ N] [IsManifold 𝓘(ℝ, V) ∞ X]
    {f : N → X} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ f)
    {φ : PartialHomeomorph N ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ N)
    {c : PartialHomeomorph X V} (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ X) :
    ContDiffOn ℝ ∞ (fun w : ℂ => c (f (φ.symm w)))
      (φ.target ∩ φ.symm ⁻¹' (f ⁻¹' c.source)) := by
  intro w hw
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm w :=
    contMDiffAt_symm_of_mem_maximalAtlas hφ hw.1
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ f (φ.symm w) := hf.contMDiffAt
  have h3 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ c (f (φ.symm w)) :=
    contMDiffAt_of_mem_maximalAtlas hc hw.2
  have hcomp : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (fun u => c (f (φ.symm u))) w :=
    h3.comp w (h2.comp w h1)
  exact (contMDiffAt_iff_contDiffAt.mp hcomp).contDiffWithinAt

/-- Chain rule relating `fderiv ℝ (c ∘ f ∘ φ.symm) (φ z)` and `mfderiv f z`. -/
lemma fderiv_chart_comp_eq {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℝ, ℂ) ∞ N] [IsManifold 𝓘(ℝ, V) ∞ X]
    {f : N → X} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ f)
    {φ : PartialHomeomorph N ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ N)
    {c : PartialHomeomorph X V} (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ X)
    {z : N} (hz : z ∈ φ.source) (hfz : f z ∈ c.source) :
    fderiv ℝ (fun w : ℂ => c (f (φ.symm w))) (φ z) =
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (f z)).comp
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f z).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ z))) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ z) :=
    (contMDiffAt_symm_of_mem_maximalAtlas hφ (φ.map_source hz)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f (φ.symm (φ z)) :=
    hf.contMDiffAt.mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c (f (φ.symm (φ z))) := by
    rw [φ.left_inv hz]
    exact (contMDiffAt_of_mem_maximalAtlas hc hfz).mdifferentiableAt (by simp)
  rw [← mfderiv_eq_fderiv]
  change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (c ∘ f ∘ φ.symm) (φ z) = _
  have hc1 := mfderiv_comp (φ z) h3 (h2.comp (φ z) h1)
  have hc2 := mfderiv_comp (φ z) h2 h1
  rw [hc1, hc2]
  simp only [Function.comp_apply]
  have hleft : φ.symm (φ z) = z := φ.left_inv hz
  generalize φ.symm (φ z) = w at hleft ⊢
  subst hleft
  rfl

lemma fderiv_chart_comp_eq_zero_iff {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℝ, ℂ) ∞ N] [IsManifold 𝓘(ℝ, V) ∞ X]
    {f : N → X} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ f)
    {φ : PartialHomeomorph N ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ N)
    {c : PartialHomeomorph X V} (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ X)
    {z : N} (hz : z ∈ φ.source) (hfz : f z ∈ c.source) :
    fderiv ℝ (fun w : ℂ => c (f (φ.symm w))) (φ z) = 0 ↔
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f z = 0 := by
  rw [fderiv_chart_comp_eq hf hφ hc hz hfz]
  have hc_bij := mfderiv_chart_bijective hc hfz
  have hφ_bij := mfderiv_chart_symm_bijective hφ (φ.map_source hz)
  constructor
  · intro h
    ext v
    obtain ⟨w, rfl⟩ := hφ_bij.2 v
    have h0 := DFunLike.congr_fun h w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply] at h0 ⊢
    exact hc_bij.1 (h0.trans (map_zero _).symm)
  · intro h
    ext v
    change (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (f z))
      ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f z)
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ z)) v)) = 0
    rw [h, ContinuousLinearMap.zero_apply, map_zero]

lemma fderiv_chart_comp_injective_iff {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℝ, ℂ) ∞ N] [IsManifold 𝓘(ℝ, V) ∞ X]
    {f : N → X} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ f)
    {φ : PartialHomeomorph N ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ N)
    {c : PartialHomeomorph X V} (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ X)
    {z : N} (hz : z ∈ φ.source) (hfz : f z ∈ c.source) :
    Function.Injective (fderiv ℝ (fun w : ℂ => c (f (φ.symm w))) (φ z)) ↔
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f z) := by
  rw [fderiv_chart_comp_eq hf hφ hc hz hfz]
  have hc_bij := mfderiv_chart_bijective hc hfz
  have hφ_bij := mfderiv_chart_symm_bijective hφ (φ.map_source hz)
  constructor
  · intro hinj v₁ v₂ hv
    obtain ⟨w₁, rfl⟩ := hφ_bij.2 v₁
    obtain ⟨w₂, rfl⟩ := hφ_bij.2 v₂
    have heq : w₁ = w₂ := hinj (congrArg (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (f z)) hv)
    rw [heq]
  · intro hinj
    exact hc_bij.1.comp (hinj.comp hφ_bij.1)

/-- The critical locus `crit b` is closed in `b.domain.curve.N`. -/
lemma isClosed_crit (b : StableMap J β g n) : IsClosed (crit b) := by
  letI : IsManifold 𝓘(ℝ, V) ∞ X := M.symp.manifold
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ b.domain.curve.N := b.domain.curve.surface.smooth
  let f := b.u ∘ b.domain.curve.ν
  have hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ f := b.hol.1
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  let φ : PartialHomeomorph b.domain.curve.N ℂ := chartAt ℂ z
  let c : PartialHomeomorph X V := chartAt V (f z)
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ b.domain.curve.N :=
    IsManifold.subset_maximalAtlas (chart_mem_atlas ℂ z)
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ X :=
    IsManifold.subset_maximalAtlas (chart_mem_atlas V (f z))
  have hzφ : z ∈ φ.source := mem_chart_source ℂ z
  have hfz : f z ∈ c.source := mem_chart_source V (f z)
  let W : Set ℂ := φ.target ∩ φ.symm ⁻¹' (f ⁻¹' c.source)
  have hW_open : IsOpen W :=
    φ.continuousOn_symm.isOpen_inter_preimage φ.open_target (c.open_source.preimage hf.continuous)
  have hcd : ContDiffOn ℝ ∞ (fun w => c (f (φ.symm w))) W :=
    contDiffOn_chart_comp hf hφ hc
  have hcont : ContinuousOn (fderiv ℝ fun w => c (f (φ.symm w))) W :=
    hcd.continuousOn_fderiv_of_isOpen hW_open (by simp)
  let W₁ : Set ℂ := W ∩ (fderiv ℝ fun w => c (f (φ.symm w))) ⁻¹' ({0}ᶜ)
  have hW₁_open : IsOpen W₁ :=
    hcont.isOpen_inter_preimage hW_open isClosed_singleton.isOpen_compl
  let U : Set b.domain.curve.N := φ.source ∩ φ ⁻¹' W₁
  have hU_open : IsOpen U := φ.continuousOn.isOpen_inter_preimage φ.open_source hW₁_open
  have hzU : z ∈ U := by
    refine ⟨hzφ, ⟨φ.map_source hzφ, ?_⟩, ?_⟩
    · show f (φ.symm (φ z)) ∈ c.source
      rw [φ.left_inv hzφ]
      exact hfz
    · show fderiv ℝ (fun w => c (f (φ.symm w))) (φ z) ≠ 0
      rw [ne_eq, fderiv_chart_comp_eq_zero_iff hf hφ hc hzφ hfz]
      exact hz
  refine Filter.mem_of_superset (hU_open.mem_nhds hzU) ?_
  intro y hy
  have hyφ : y ∈ φ.source := hy.1
  have hfy : f y ∈ c.source := by
    have hmem : f (φ.symm (φ y)) ∈ c.source := hy.2.1.2
    rwa [φ.left_inv hyφ] at hmem
  show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f y ≠ 0
  rw [ne_eq, ← fderiv_chart_comp_eq_zero_iff hf hφ hc hyφ hfy]
  exact hy.2.2

/-! ### 3. Nonconstant component has a non-critical point -/

/-- If `b.u ∘ ν` is non-constant on a connected component `E b.domain K`, then it has a
non-critical point in `E b.domain K`. -/
lemma exists_ne_zero_mfderiv_of_nonconst (b : StableMap J β g n)
    (K : ConnectedComponents b.domain.curve.N)
    (hnc : ∃ x ∈ E b.domain K, ∃ y ∈ E b.domain K,
      (b.u ∘ b.domain.curve.ν) x ≠ (b.u ∘ b.domain.curve.ν) y) :
    ∃ z₁ ∈ E b.domain K, z₁ ∉ crit b := by
  letI : IsManifold 𝓘(ℝ, V) ∞ X := M.symp.manifold
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ b.domain.curve.N := b.domain.curve.surface.smooth
  letI : T2Space X := M.hausdorff
  let f := b.u ∘ b.domain.curve.ν
  have hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ f := b.hol.1
  by_contra hall
  push_neg at hall
  obtain ⟨x, hx, y, hy, hxy⟩ := hnc
  let S : Set b.domain.curve.N := {z ∈ E b.domain K | f z = f x}
  have hS_closed : IsClosed S :=
    (isClopen_E b.domain K).isClosed.inter (isClosed_singleton.preimage hf.continuous)
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    let φ : PartialHomeomorph b.domain.curve.N ℂ := chartAt ℂ z
    let c : PartialHomeomorph X V := chartAt V (f z)
    have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ b.domain.curve.N :=
      IsManifold.subset_maximalAtlas (chart_mem_atlas ℂ z)
    have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ X :=
      IsManifold.subset_maximalAtlas (chart_mem_atlas V (f z))
    have hzφ : z ∈ φ.source := mem_chart_source ℂ z
    have hfz : f z ∈ c.source := mem_chart_source V (f z)
    let U₀ : Set b.domain.curve.N := φ.source ∩ E b.domain K ∩ f ⁻¹' c.source
    have hU₀_open : IsOpen U₀ :=
      (φ.open_source.inter (isClopen_E b.domain K).isOpen).inter
        (c.open_source.preimage hf.continuous)
    have hzU₀ : z ∈ U₀ := ⟨⟨hzφ, hz.1⟩, hfz⟩
    let W₀ : Set ℂ := φ.target ∩ φ.symm ⁻¹' U₀
    have hW₀_open : IsOpen W₀ := φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hU₀_open
    have hφz_W₀ : φ z ∈ W₀ := ⟨φ.map_source hzφ, by show φ.symm (φ z) ∈ U₀; rw [φ.left_inv hzφ]; exact hzU₀⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hW₀_open (φ z) hφz_W₀
    have hcd : ContDiffOn ℝ ∞ (fun w => c (f (φ.symm w))) (Metric.ball (φ z) r) :=
      (contDiffOn_chart_comp hf hφ hc).mono fun w hw => by
        have hw0 := hr_sub hw
        exact ⟨hw0.1, hw0.2.2⟩
    have hconst : ∀ w ∈ Metric.ball (φ z) r, c (f (φ.symm w)) = c (f (φ.symm (φ z))) := by
      intro w hw
      refine Convex.is_const_of_fderivWithin_eq_zero (f := fun u => c (f (φ.symm u)))
        (convex_ball (φ z) r) (hcd.differentiableOn (by simp)) ?_ hw (Metric.mem_ball_self hr_pos)
      intro u hu
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hu]
      have hu0 := hr_sub hu
      have hφ_symm_eq : φ (φ.symm u) = u := φ.right_inv hu0.1
      rw [← hφ_symm_eq]
      exact (fderiv_chart_comp_eq_zero_iff hf hφ hc hu0.2.1.1 hu0.2.2).mpr (hall _ hu0.2.1.2)
    let V₀ : Set b.domain.curve.N := φ.source ∩ φ ⁻¹' Metric.ball (φ z) r
    have hV₀_open : IsOpen V₀ := φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
    have hzV₀ : z ∈ V₀ := ⟨hzφ, Metric.mem_ball_self hr_pos⟩
    refine Filter.mem_of_superset (hV₀_open.mem_nhds hzV₀) ?_
    intro q hq
    have hq0 := hr_sub hq.2
    have hq_eq : φ.symm (φ q) = q := φ.left_inv hq.1
    have hqK : q ∈ E b.domain K := by rw [← hq_eq]; exact hq0.2.1.2
    have hfq_src : f q ∈ c.source := by rw [← hq_eq]; exact hq0.2.2
    have hcf : c (f q) = c (f z) := by
      have := hconst (φ q) hq.2
      rwa [hq_eq, φ.left_inv hzφ] at this
    have hfq_eq : f q = f z := c.injOn hfq_src hfz hcf
    exact ⟨hqK, hfq_eq.trans hz.2⟩
  have hdisj : E b.domain K ∩ (S ∩ Sᶜ) = ∅ := by ext; simp
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp (isConnected_E b.domain K).isPreconnected
      S Sᶜ hS_closed hS_open.isClosed_compl (fun z _ => em (z ∈ S)) hdisj with hsub | hsub
  · exact hxy (hsub hy).2.symm
  · exact hsub hx ⟨hx, rfl⟩

/-! ### 4. Elementary Sard lemma for `g : ℂ → ℝ × ℝ` on a compact critical set -/

private lemma complex_norm_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [← hz]
    _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |z.re| + |z.im| := by simp [Complex.norm_real]

private lemma volume_closedBall_prod (p : ℝ × ℝ) {r : ℝ} (hr : 0 ≤ r) :
    MeasureTheory.volume (Metric.closedBall p r) = ENNReal.ofReal (4 * r ^ 2) := by
  have hset : Metric.closedBall p r =
      Set.Icc (p.1 - r) (p.1 + r) ×ˢ Set.Icc (p.2 - r) (p.2 + r) := by
    ext ⟨x, y⟩
    simp only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, max_le_iff, abs_sub_le_iff,
      Set.mem_prod, Set.mem_Icc]
    constructor <;> intro h <;> constructor <;> constructor <;> linarith
  rw [hset, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc]
  have h1 : p.1 + r - (p.1 - r) = 2 * r := by ring
  have h2 : p.2 + r - (p.2 - r) = 2 * r := by ring
  rw [h1, h2, ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

/-- Elementary Sard lemma: if `g : ℂ → ℝ × ℝ` is smooth on an open set `W` and `Dg = 0` on
a compact subset `A ⊆ W`, then `g '' A` has Lebesgue measure `0` in `ℝ × ℝ`. -/
lemma volume_image_eq_zero_of_fderiv_eq_zero
    {g : ℂ → ℝ × ℝ} {W : Set ℂ} (hW : IsOpen W) (hcd : ContDiffOn ℝ ∞ g W)
    {A : Set ℂ} (hA_comp : IsCompact A) (hA_sub : A ⊆ W)
    (h0 : ∀ q ∈ A, fderiv ℝ g q = 0) :
    MeasureTheory.volume (g '' A) = 0 := by
  classical
  have hbound_le : ∀ η : ℝ, 0 < η → MeasureTheory.volume (g '' A) ≤ ENNReal.ofReal η := by
    intro η hη
    obtain ⟨R₀, hR₀⟩ := hA_comp.isBounded.subset_closedBall (0 : ℂ)
    let R : ℝ := max R₀ 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
    have hA_R : A ⊆ Metric.closedBall (0 : ℂ) R :=
      hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
    let ε : ℝ := Real.sqrt (η / (64 * R ^ 2))
    have h64_pos : 0 < 64 * R ^ 2 := by positivity
    have hε_pos : 0 < ε := Real.sqrt_pos.mpr (div_pos hη h64_pos)
    have hε_sq : 64 * R ^ 2 * ε ^ 2 = η := by
      rw [Real.sq_sqrt (div_nonneg hη.le h64_pos.le)]
      field_simp [h64_pos.ne']
    have hcont : ContinuousOn (fderiv ℝ g) W :=
      hcd.continuousOn_fderiv_of_isOpen hW (by simp)
    have hex_r : ∀ q ∈ A, ∃ r > 0,
        Metric.ball q (2 * r) ⊆ W ∧ ∀ y ∈ Metric.ball q (2 * r), ‖fderiv ℝ g y‖ ≤ ε := by
      intro q hq
      have hqW : q ∈ W := hA_sub hq
      have hcat : ContinuousAt (fderiv ℝ g) q := hcont.continuousAt (hW.mem_nhds hqW)
      obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hW q hqW
      obtain ⟨r₂, hr₂_pos, hr₂_le⟩ :=
        Metric.continuousAt_iff.mp hcat ε hε_pos
      refine ⟨min r₁ r₂ / 2, by positivity, ?_, ?_⟩
      · intro y hy
        apply hr₁_sub
        rw [Metric.mem_ball] at hy ⊢
        have : min r₁ r₂ ≤ r₁ := min_le_left _ _
        linarith
      · intro y hy
        have hy' : dist y q < r₂ := by
          rw [Metric.mem_ball] at hy
          have : min r₁ r₂ ≤ r₂ := min_le_right _ _
          linarith
        have hdist := hr₂_le hy'
        rw [h0 q hq, dist_zero_right] at hdist
        exact hdist.le
    choose rad hrad_pos hrad_W hrad_le using fun q : A => hex_r q.1 q.2
    obtain ⟨s, hs_cov⟩ := hA_comp.elim_finite_subcover
      (fun q : A => Metric.ball q.1 (rad q))
      (fun _ => Metric.isOpen_ball)
      (fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hrad_pos ⟨q, hq⟩)⟩)
    by_cases hs_empty : s = ∅
    · have hA_empty : A = ∅ := by
        rw [Set.eq_empty_iff_forall_not_mem]
        intro q hq
        have := hs_cov hq
        simp [hs_empty] at this
      simp [hA_empty]
    · have hs_ne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs_empty
      let δ₀ : ℝ := s.inf' hs_ne rad
      have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hs_ne).mpr fun q _ => hrad_pos q
      have hlip : ∀ q ∈ A, ∀ y ∈ Metric.ball q δ₀, ‖g y - g q‖ ≤ ε * ‖y - q‖ := by
        intro q hq y hy
        have hq_cov := hs_cov hq
        simp only [Set.mem_iUnion, exists_prop] at hq_cov
        obtain ⟨q', hq's, hqq'⟩ := hq_cov
        have hδ_le : δ₀ ≤ rad q' := Finset.inf'_le rad hq's
        have hball_sub : Metric.ball q δ₀ ⊆ Metric.ball q'.1 (2 * rad q') := by
          intro z hz
          rw [Metric.mem_ball] at hz hqq' ⊢
          calc dist z q'.1 ≤ dist z q + dist q q'.1 := dist_triangle z q q'.1
            _ < δ₀ + rad q' := add_lt_add hz hqq'
            _ ≤ 2 * rad q' := by linarith
        refine Convex.norm_image_sub_le_of_norm_fderivWithin_le (𝕜 := ℝ) (f := g)
          (s := Metric.ball q δ₀) ?_ ?_ (convex_ball q δ₀) (Metric.mem_ball_self hδ₀_pos) hy
        · intro z hz
          exact (hcd.differentiableOn (by simp) z (hrad_W q' (hball_sub hz))).mono
            (hball_sub.trans (hrad_W q'))
        · intro z hz
          rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]
          exact hrad_le q' z (hball_sub hz)
      let N : ℕ := Nat.floor (4 * R / δ₀) + 1
      have hN_pos : 0 < N := Nat.succ_pos _
      have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have hN_gt : 4 * R / δ₀ < (N : ℝ) := by
        simpa [N] using Nat.lt_floor_add_one (4 * R / δ₀)
      let h : ℝ := 2 * R / (N : ℝ)
      have hh_pos : 0 < h := div_pos (by linarith) hN_real_pos
      have h2h_lt : 2 * h < δ₀ := by
        have h1 : 4 * R < (N : ℝ) * δ₀ := (div_lt_iff₀ hδ₀_pos).mp hN_gt
        rw [show 2 * h = 4 * R / (N : ℝ) by unfold h; ring]
        exact (div_lt_iff₀ hN_real_pos).mpr (by linarith)
      let Q : Fin N × Fin N → Set ℂ := fun p =>
        {z : ℂ | -R + (p.1.1 : ℝ) * h ≤ z.re ∧ z.re ≤ -R + ((p.1.1 : ℝ) + 1) * h ∧
                 -R + (p.2.1 : ℝ) * h ≤ z.im ∧ z.im ≤ -R + ((p.2.1 : ℝ) + 1) * h}
      have hA_cov : A ⊆ ⋃ p ∈ (Finset.univ : Finset (Fin N × Fin N)), A ∩ Q p := by
        intro z hz
        have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall] using hA_R hz
        have hre_le : |z.re| ≤ R := (Complex.abs_re_le_abs z).trans (by rwa [← Complex.norm_eq_abs])
        have him_le : |z.im| ≤ R := (Complex.abs_im_le_abs z).trans (by rwa [← Complex.norm_eq_abs])
        have hre_lo : -R ≤ z.re := (abs_le.mp hre_le).1
        have hre_hi : z.re ≤ R := (abs_le.mp hre_le).2
        have him_lo : -R ≤ z.im := (abs_le.mp him_le).1
        have him_hi : z.im ≤ R := (abs_le.mp him_le).2
        have hcoord : ∀ t : ℝ, -R ≤ t → t ≤ R →
            ∃ i : Fin N, -R + (i.1 : ℝ) * h ≤ t ∧ t ≤ -R + ((i.1 : ℝ) + 1) * h := by
          intro t htlo hthi
          let k : ℕ := min (N - 1) (Nat.floor ((t + R) / h))
          have hk_lt : k < N := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN_pos one_pos)
          refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
          · have hk_le : (k : ℝ) ≤ (t + R) / h :=
              (Nat.cast_le.mpr (min_le_right _ _)).trans
                (Nat.floor_le (div_nonneg (by linarith) hh_pos.le))
            have := (le_div_iff₀ hh_pos).mp hk_le
            linarith
          · by_cases hmin : Nat.floor ((t + R) / h) ≤ N - 1
            · have hk_eq : k = Nat.floor ((t + R) / h) := min_eq_right hmin
              have hlt : (t + R) / h < (k : ℝ) + 1 := by
                rw [hk_eq]; exact Nat.lt_floor_add_one _
              have := (div_lt_iff₀ hh_pos).mp hlt
              linarith
            · have hk_eq : k = N - 1 := min_eq_left (le_of_not_ge hmin)
              have hk1 : ((k : ℝ) + 1) = (N : ℝ) := by
                rw [hk_eq, Nat.cast_sub hN_pos, Nat.cast_one]; ring
              rw [hk1]
              have hNh : (N : ℝ) * h = 2 * R := by
                unfold h; field_simp [hN_real_pos.ne']
              linarith
        obtain ⟨i, hi1, hi2⟩ := hcoord z.re hre_lo hre_hi
        obtain ⟨j, hj1, hj2⟩ := hcoord z.im him_lo him_hi
        exact Set.mem_iUnion₂.mpr ⟨(i, j), Finset.mem_univ _, hz, hi1, hi2, hj1, hj2⟩
      have hpiece : ∀ p : Fin N × Fin N,
          MeasureTheory.volume (g '' (A ∩ Q p)) ≤ ENNReal.ofReal (16 * ε ^ 2 * h ^ 2) := by
        intro p
        by_cases hne : (A ∩ Q p).Nonempty
        · obtain ⟨q, hqA, hqQ⟩ := hne
          have hsub : g '' (A ∩ Q p) ⊆ Metric.closedBall (g q) (2 * ε * h) := by
            rintro _ ⟨y, ⟨_, hyQ⟩, rfl⟩
            rw [Metric.mem_closedBall, dist_eq_norm]
            have hre_diff : |y.re - q.re| ≤ h := abs_sub_le_iff.mpr ⟨by linarith [hyQ.2.1, hqQ.1], by linarith [hqQ.2.1, hyQ.1]⟩
            have him_diff : |y.im - q.im| ≤ h := abs_sub_le_iff.mpr ⟨by linarith [hyQ.2.2.2, hqQ.2.2.1], by linarith [hqQ.2.2.2, hyQ.2.2.1]⟩
            have hnorm_le : ‖y - q‖ ≤ 2 * h := by
              calc ‖y - q‖ ≤ |(y - q).re| + |(y - q).im| := complex_norm_le_abs_re_add_abs_im (y - q)
                _ = |y.re - q.re| + |y.im - q.im| := by simp
                _ ≤ h + h := add_le_add hre_diff him_diff
                _ = 2 * h := by ring
            have hy_ball : y ∈ Metric.ball q δ₀ := by
              rw [Metric.mem_ball, dist_eq_norm]
              exact lt_of_le_of_lt hnorm_le h2h_lt
            calc ‖g y - g q‖ ≤ ε * ‖y - q‖ := hlip q hqA y hy_ball
              _ ≤ ε * (2 * h) := mul_le_mul_of_nonneg_left hnorm_le hε_pos.le
              _ = 2 * ε * h := by ring
          calc MeasureTheory.volume (g '' (A ∩ Q p))
              ≤ MeasureTheory.volume (Metric.closedBall (g q) (2 * ε * h)) :=
                MeasureTheory.measure_mono hsub
            _ = ENNReal.ofReal (4 * (2 * ε * h) ^ 2) :=
                volume_closedBall_prod (g q) (by positivity)
            _ = ENNReal.ofReal (16 * ε ^ 2 * h ^ 2) := by congr 1; ring
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, MeasureTheory.measure_empty]
          exact zero_le _
      have himg_sub : g '' A ⊆ ⋃ p ∈ (Finset.univ : Finset (Fin N × Fin N)), g '' (A ∩ Q p) := by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨p, hp, hzp⟩ := Set.mem_iUnion₂.mp (hA_cov hz)
        exact Set.mem_iUnion₂.mpr ⟨p, hp, z, hzp, rfl⟩
      calc MeasureTheory.volume (g '' A)
          ≤ MeasureTheory.volume (⋃ p ∈ (Finset.univ : Finset (Fin N × Fin N)), g '' (A ∩ Q p)) :=
            MeasureTheory.measure_mono himg_sub
        _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)), MeasureTheory.volume (g '' (A ∩ Q p)) :=
            MeasureTheory.measure_biUnion_finset_le _ _
        _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin N × Fin N)), ENNReal.ofReal (16 * ε ^ 2 * h ^ 2) :=
            Finset.sum_le_sum fun p _ => hpiece p
        _ = ((N * N : ℕ) : ENNReal) * ENNReal.ofReal (16 * ε ^ 2 * h ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        _ = ENNReal.ofReal (((N : ℝ) * (N : ℝ)) * (16 * ε ^ 2 * h ^ 2)) := by
            rw [← ENNReal.ofReal_natCast, Nat.cast_mul, ← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal η := by
            congr 1
            have : (N : ℝ) * (N : ℝ) * (16 * ε ^ 2 * h ^ 2) = 64 * R ^ 2 * ε ^ 2 := by
              unfold h; field_simp [hN_real_pos.ne']; ring
            rw [this, hε_sq]
  by_contra hne
  have hlt_top : MeasureTheory.volume (g '' A) < ⊤ :=
    lt_of_le_of_lt (hbound_le 1 zero_lt_one) ENNReal.ofReal_lt_top
  let t : ℝ := (MeasureTheory.volume (g '' A)).toReal
  have ht_pos : 0 < t := ENNReal.toReal_pos hne hlt_top.ne
  have hle : MeasureTheory.volume (g '' A) ≤ ENNReal.ofReal (t / 2) :=
    hbound_le (t / 2) (half_pos ht_pos)
  have heq : MeasureTheory.volume (g '' A) = ENNReal.ofReal t :=
    (ENNReal.ofReal_toReal hlt_top.ne).symm
  rw [heq, ENNReal.ofReal_le_ofReal_iff (half_pos ht_pos).le] at hle
  linarith

/-! ### 5. Existence of regular values avoiding a finite set -/

private lemma comp_surjective_of_range_sup_ker_eq_top
    {p : V →L[ℝ] ℝ × ℝ} (hp : Function.Surjective p)
    {L : ℂ →L[ℝ] V} (h : LinearMap.range L.toLinearMap ⊔ LinearMap.ker p.toLinearMap = ⊤) :
    Function.Surjective (p.comp L) := by
  intro y
  obtain ⟨v, rfl⟩ := hp y
  obtain ⟨_, ⟨q, rfl⟩, k, hk, hvk⟩ :=
    Submodule.mem_sup.mp (show v ∈ LinearMap.range L.toLinearMap ⊔ LinearMap.ker p.toLinearMap from
      h.symm ▸ Submodule.mem_top)
  refine ⟨q, ?_⟩
  have hpk : p k = 0 := hk
  change p (L q) = p v
  calc p (L q) = p (L q + k) := by rw [map_add, hpk, add_zero]
    _ = p v := congrArg p hvk

/-- A surjective continuous linear map `ℂ →L[ℝ] ℝ × ℝ` is a `ContinuousLinearEquiv`. -/
private def clm_equiv_of_surjective (L : ℂ →L[ℝ] ℝ × ℝ) (hL : Function.Surjective L) :
    ℂ ≃L[ℝ] ℝ × ℝ := by
  have hfin : Module.finrank ℝ ℂ = Module.finrank ℝ (ℝ × ℝ) := by
    simp [Complex.finrank_real_complex]
  have hinj : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hL
  exact (LinearEquiv.ofBijective L.toLinearMap ⟨hinj, hL⟩).toContinuousLinearEquiv

/-- On any component `E b.domain K` where `b.u ∘ ν` is non-constant, there exists a point
`z₀ ∈ E b.domain K` whose image `x₀ = (b.u ∘ ν) z₀` avoids a given finite set `F` and is a
regular value of `b.u ∘ ν` on all of `N`. -/
lemma exists_regular_point_avoiding (b : StableMap J β g n)
    (K : ConnectedComponents b.domain.curve.N)
    (hnc : ∃ x ∈ E b.domain K, ∃ y ∈ E b.domain K,
      (b.u ∘ b.domain.curve.ν) x ≠ (b.u ∘ b.domain.curve.ν) y)
    {F : Set X} (hF : F.Finite) :
    ∃ z₀ ∈ E b.domain K,
      (b.u ∘ b.domain.curve.ν) z₀ ∉ F ∧
      ∀ w : b.domain.curve.N,
        (b.u ∘ b.domain.curve.ν) w = (b.u ∘ b.domain.curve.ν) z₀ → w ∉ crit b := by
  classical
  letI : IsManifold 𝓘(ℝ, V) ∞ X := M.symp.manifold
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ b.domain.curve.N := b.domain.curve.surface.smooth
  letI : FiniteDimensional ℝ V := M.symp.finite
  letI : T2Space X := M.hausdorff
  let f := b.u ∘ b.domain.curve.ν
  have hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ f := b.hol.1
  obtain ⟨z₁, hz₁K, hz₁_ncrit⟩ := exists_ne_zero_mfderiv_of_nonconst b K hnc
  let φ₁ : PartialHomeomorph b.domain.curve.N ℂ := chartAt ℂ z₁
  let c : PartialHomeomorph X V := chartAt V (f z₁)
  have hφ₁ : φ₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ b.domain.curve.N :=
    IsManifold.subset_maximalAtlas (chart_mem_atlas ℂ z₁)
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ X :=
    IsManifold.subset_maximalAtlas (chart_mem_atlas V (f z₁))
  have hz₁φ : z₁ ∈ φ₁.source := mem_chart_source ℂ z₁
  have hfz₁ : f z₁ ∈ c.source := mem_chart_source V (f z₁)
  -- Pick a compact closed ball inside `c.target` around `c (f z₁)`
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.isOpen_iff.mp c.open_target (c (f z₁)) (c.map_source hfz₁)
  let K₀ : Set X := c.symm '' Metric.closedBall (c (f z₁)) (δ / 2)
  let U₀ : Set X := c.source ∩ c ⁻¹' Metric.ball (c (f z₁)) (δ / 2)
  have hcb_sub : Metric.closedBall (c (f z₁)) (δ / 2) ⊆ c.target :=
    (Metric.closedBall_subset_ball (by linarith)).trans hδ_sub
  have hK₀_sub : K₀ ⊆ c.source := by
    rintro _ ⟨v, hv, rfl⟩
    exact c.map_target (hcb_sub hv)
  have hK₀_comp : IsCompact K₀ :=
    (isCompact_closedBall (c (f z₁)) (δ / 2)).image_of_continuousOn
      (c.continuousOn_symm.mono hcb_sub)
  have hK₀_closed : IsClosed K₀ := hK₀_comp.isClosed
  have hU₀_open : IsOpen U₀ := c.continuousOn.isOpen_inter_preimage c.open_source Metric.isOpen_ball
  have hU₀_sub_K₀ : U₀ ⊆ K₀ := fun x hx =>
    ⟨c x, Metric.ball_subset_closedBall hx.2, c.left_inv hx.1⟩
  have hfz₁_U₀ : f z₁ ∈ U₀ := ⟨hfz₁, Metric.mem_ball_self (half_pos hδ_pos)⟩
  -- Pick a linear projection `π : V →L[ℝ] ℝ × ℝ` transverse to `d(c ∘ f ∘ φ₁.symm)(φ₁ z₁)`
  let dF₁ : ℂ →L[ℝ] V := fderiv ℝ (fun w => c (f (φ₁.symm w))) (φ₁ z₁)
  have hd_inj : Function.Injective dF₁ :=
    (fderiv_chart_comp_injective_iff hf hφ₁ hc hz₁φ hfz₁).mpr
      (jHolomorphic_deriv_injective_of_ne_zero b z₁ hz₁_ncrit)
  obtain ⟨π, hπ_surj, hπ_comp⟩ :=
    exists_transverse_proj (ι := Fin 1) (fun _ => dF₁.toLinearMap) (fun _ => hd_inj)
  have hπdF₁_surj : Function.Surjective (π.comp dF₁) :=
    comp_surjective_of_range_sup_ker_eq_top hπ_surj (hπ_comp 0)
  -- `π ∘ c ∘ f ∘ φ₁.symm` is a local diffeomorphism at `φ₁ z₁`, so the image of `E K ∩ f⁻¹ U₀`
  -- contains a nonempty open set in `ℝ × ℝ`, hence has positive Lebesgue measure.
  let W₁ : Set ℂ := φ₁.target ∩ φ₁.symm ⁻¹' (E b.domain K ∩ f ⁻¹' U₀)
  have hW₁_open : IsOpen W₁ :=
    φ₁.continuousOn_symm.isOpen_inter_preimage φ₁.open_target
      ((isClopen_E b.domain K).isOpen.inter (hU₀_open.preimage hf.continuous))
  have hφz₁_W₁ : φ₁ z₁ ∈ W₁ :=
    ⟨φ₁.map_source hz₁φ, by
      show φ₁.symm (φ₁ z₁) ∈ E b.domain K ∩ f ⁻¹' U₀
      rw [φ₁.left_inv hz₁φ]
      exact ⟨hz₁K, hfz₁_U₀⟩⟩
  let g₁ : ℂ → ℝ × ℝ := fun w => π (c (f (φ₁.symm w)))
  have hg₁_cd : ContDiffOn ℝ ∞ g₁ W₁ := by
    have h1 : ContDiffOn ℝ ∞ (fun w => c (f (φ₁.symm w))) W₁ :=
      (contDiffOn_chart_comp hf hφ₁ hc).mono fun w hw => ⟨hw.1, hw.2.2.1⟩
    exact π.contDiff.contDiffOn.comp h1 fun _ _ => Set.mem_univ _
  have hg₁_fderiv : HasFDerivAt g₁ (π.comp dF₁) (φ₁ z₁) := by
    have h1 : DifferentiableAt ℝ (fun w => c (f (φ₁.symm w))) (φ₁ z₁) :=
      ((contDiffOn_chart_comp hf hφ₁ hc).contDiffAt
        (Filter.mem_of_superset (hW₁_open.mem_nhds hφz₁_W₁) fun w hw => ⟨hw.1, hw.2.2.1⟩)).differentiableAt (by simp)
    exact π.hasFDerivAt.comp (φ₁ z₁) h1.hasFDerivAt
  let Leq : ℂ ≃L[ℝ] ℝ × ℝ := clm_equiv_of_surjective _ hπdF₁_surj
  have hg₁_strict : HasStrictFDerivAt g₁ (Leq : ℂ →L[ℝ] ℝ × ℝ) (φ₁ z₁) := by
    have hstr := (hg₁_cd.contDiffAt (hW₁_open.mem_nhds hφz₁_W₁)).hasStrictFDerivAt (by simp)
    rwa [hg₁_fderiv.fderiv] at hstr
  let ψ : PartialHomeomorph ℂ (ℝ × ℝ) := hg₁_strict.toPartialHomeomorph g₁
  let V_dom : Set ℂ := ψ.source ∩ W₁
  have hV_dom_open : IsOpen V_dom := ψ.open_source.inter hW₁_open
  have hφz₁_V : φ₁ z₁ ∈ V_dom := ⟨hg₁_strict.mem_toPartialHomeomorph_source, hφz₁_W₁⟩
  let V_img : Set (ℝ × ℝ) := ψ.target ∩ ψ.symm ⁻¹' V_dom
  have hV_img_open : IsOpen V_img :=
    ψ.continuousOn_symm.isOpen_inter_preimage ψ.open_target hV_dom_open
  have hV_img_ne : V_img.Nonempty := by
    refine ⟨ψ (φ₁ z₁), ψ.map_source hφz₁_V.1, ?_⟩
    show ψ.symm (ψ (φ₁ z₁)) ∈ V_dom
    rw [ψ.left_inv hφz₁_V.1]
    exact hφz₁_V
  have hV_img_sub : V_img ⊆ g₁ '' W₁ := by
    intro y hy
    refine ⟨ψ.symm y, hy.2.2, ?_⟩
    have h1 : ψ (ψ.symm y) = y := ψ.right_inv hy.1
    have h2 : ψ (ψ.symm y) = g₁ (ψ.symm y) := congrFun hg₁_strict.toPartialHomeomorph_coe (ψ.symm y)
    exact h2.symm.trans h1
  have hV_pos : 0 < MeasureTheory.volume V_img :=
    hV_img_open.measure_pos MeasureTheory.volume hV_img_ne
  -- Show that the bad set `BadCrit ∪ BadF` has Lebesgue measure zero in `ℝ × ℝ`.
  let critK : Set b.domain.curve.N := crit b ∩ f ⁻¹' K₀
  have hcritK_comp : IsCompact critK :=
    ((isClosed_crit b).inter (hK₀_closed.preimage hf.continuous)).isCompact
  have hcritK_cov : ∀ w : critK, ∃ r > 0,
      Metric.closedBall ((chartAt ℂ w.1) w.1) r ⊆
        (chartAt ℂ w.1).target ∩ (chartAt ℂ w.1).symm ⁻¹' (f ⁻¹' c.source) := by
    intro w
    let φ := chartAt ℂ w.1
    have hW_open : IsOpen (φ.target ∩ φ.symm ⁻¹' (f ⁻¹' c.source)) :=
      φ.continuousOn_symm.isOpen_inter_preimage φ.open_target (c.open_source.preimage hf.continuous)
    have hmem : φ w.1 ∈ φ.target ∩ φ.symm ⁻¹' (f ⁻¹' c.source) :=
      ⟨φ.map_source (mem_chart_source ℂ w.1), by
        show f (φ.symm (φ w.1)) ∈ c.source
        rw [φ.left_inv (mem_chart_source ℂ w.1)]
        exact hK₀_sub w.2.2⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hW_open (φ w.1) hmem
    exact ⟨r / 2, half_pos hr_pos, (Metric.closedBall_subset_ball (by linarith)).trans hr_sub⟩
  choose rad hrad_pos hrad_sub using hcritK_cov
  let openPatch : critK → Set b.domain.curve.N := fun w =>
    (chartAt ℂ w.1).source ∩ (chartAt ℂ w.1) ⁻¹' Metric.ball ((chartAt ℂ w.1) w.1) (rad w)
  obtain ⟨s, hs_cov⟩ := hcritK_comp.elim_finite_subcover openPatch
    (fun w => (chartAt ℂ w.1).continuousOn.isOpen_inter_preimage
      (chartAt ℂ w.1).open_source Metric.isOpen_ball)
    (fun w hw => Set.mem_iUnion.mpr ⟨⟨w, hw⟩,
      mem_chart_source ℂ w, Metric.mem_ball_self (hrad_pos ⟨w, hw⟩)⟩)
  let BadCrit : Set (ℝ × ℝ) := (fun w => π (c (f w))) '' critK
  have hBadCrit_zero : MeasureTheory.volume BadCrit = 0 := by
    have hsub : BadCrit ⊆ ⋃ w ∈ s,
        (fun q => π (c (f ((chartAt ℂ w.1).symm q)))) ''
          ((chartAt ℂ w.1) '' (critK ∩ ((chartAt ℂ w.1).source ∩
            (chartAt ℂ w.1) ⁻¹' Metric.closedBall ((chartAt ℂ w.1) w.1) (rad w)))) := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨w, hws, hzw⟩ := Set.mem_iUnion₂.mp (hs_cov hz)
      refine Set.mem_iUnion₂.mpr ⟨w, hws, (chartAt ℂ w.1) z, ?_, ?_⟩
      · exact ⟨z, ⟨hz, hzw.1, Metric.ball_subset_closedBall hzw.2⟩, rfl⟩
      · simp only [(chartAt ℂ w.1).left_inv hzw.1]
    refine MeasureTheory.measure_mono_null hsub ?_
    refine (MeasureTheory.measure_biUnion_null_iff s.countable_toSet).mpr fun w _ => ?_
    let φ := chartAt ℂ w.1
    have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ b.domain.curve.N :=
      IsManifold.subset_maximalAtlas (chart_mem_atlas ℂ w.1)
    let W_w : Set ℂ := φ.target ∩ φ.symm ⁻¹' (f ⁻¹' c.source)
    have hW_w_open : IsOpen W_w :=
      φ.continuousOn_symm.isOpen_inter_preimage φ.open_target (c.open_source.preimage hf.continuous)
    let A_w : Set ℂ := φ '' (critK ∩ (φ.source ∩ φ ⁻¹' Metric.closedBall (φ w.1) (rad w)))
    have hA_w_sub : A_w ⊆ W_w := by
      rintro _ ⟨z, ⟨_, hzφ, hzB⟩, rfl⟩
      exact hrad_sub w hzB
    have hA_w_eq : A_w = Metric.closedBall (φ w.1) (rad w) ∩ φ.symm ⁻¹' critK := by
      ext q
      constructor
      · rintro ⟨z, ⟨hzK, hzφ, hzB⟩, rfl⟩
        exact ⟨hzB, by show φ.symm (φ z) ∈ critK; rw [φ.left_inv hzφ]; exact hzK⟩
      · rintro ⟨hqB, hqK⟩
        have hqT : q ∈ φ.target := (hrad_sub w hqB).1
        refine ⟨φ.symm q, ⟨hqK, φ.map_target hqT, ?_⟩, φ.right_inv hqT⟩
        show φ (φ.symm q) ∈ Metric.closedBall (φ w.1) (rad w)
        rw [φ.right_inv hqT]
        exact hqB
    have hA_w_comp : IsCompact A_w := by
      rw [hA_w_eq]
      have hcl : IsClosed (Metric.closedBall (φ w.1) (rad w) ∩ φ.symm ⁻¹' critK) := by
        have h1 : ContinuousOn φ.symm (Metric.closedBall (φ w.1) (rad w)) :=
          φ.continuousOn_symm.mono fun q hq => (hrad_sub w hq).1
        exact h1.preimage_isClosed_of_isClosed Metric.isClosed_ball
          ((isClosed_crit b).inter (hK₀_closed.preimage hf.continuous))
      exact (isCompact_closedBall (φ w.1) (rad w)).of_isClosed_subset hcl Set.inter_subset_left
    have hg_cd : ContDiffOn ℝ ∞ (fun q => π (c (f (φ.symm q)))) W_w :=
      π.contDiff.contDiffOn.comp (contDiffOn_chart_comp hf hφ hc) fun _ _ => Set.mem_univ _
    refine volume_image_eq_zero_of_fderiv_eq_zero hW_w_open hg_cd hA_w_comp hA_w_sub ?_
    intro q hq
    obtain ⟨z, ⟨hzK, hzφ, hzB⟩, rfl⟩ := hq
    have hfz : f z ∈ c.source := by
      have hmem : f (φ.symm (φ z)) ∈ c.source := (hrad_sub w hzB).2
      rwa [φ.left_inv hzφ] at hmem
    have hdiff : DifferentiableAt ℝ (fun u => c (f (φ.symm u))) (φ z) :=
      ((contDiffOn_chart_comp hf hφ hc).contDiffAt (hW_w_open.mem_nhds (hrad_sub w hzB))).differentiableAt (by simp)
    have hfd : fderiv ℝ (fun u => π (c (f (φ.symm u)))) (φ z) =
        π.comp (fderiv ℝ (fun u => c (f (φ.symm u))) (φ z)) :=
      (π.hasFDerivAt.comp (φ z) hdiff.hasFDerivAt).fderiv
    rw [hfd, (fderiv_chart_comp_eq_zero_iff hf hφ hc hzφ hfz).mpr hzK.1, ContinuousLinearMap.comp_zero]
  let BadF : Set (ℝ × ℝ) := (fun x => π (c x)) '' F
  have hBadF_zero : MeasureTheory.volume BadF = 0 :=
    (hF.image (fun x => π (c x))).measure_zero MeasureTheory.volume
  have hBad_zero : MeasureTheory.volume (BadCrit ∪ BadF) = 0 :=
    MeasureTheory.measure_union_null hBadCrit_zero hBadF_zero
  have hnot_sub : ¬ V_img ⊆ BadCrit ∪ BadF := by
    intro hsub
    have := MeasureTheory.measure_mono_null hsub hBad_zero
    exact hV_pos.ne' this
  obtain ⟨y, hyV, hy_not_bad⟩ := Set.not_subset.mp hnot_sub
  obtain ⟨q, hqW₁, hq_eq⟩ := hV_img_sub hyV
  let z₀ : b.domain.curve.N := φ₁.symm q
  have hz₀K : z₀ ∈ E b.domain K := hqW₁.2.1
  have hfz₀_U₀ : f z₀ ∈ U₀ := hqW₁.2.2
  have hfz₀_K₀ : f z₀ ∈ K₀ := hU₀_sub_K₀ hfz₀_U₀
  refine ⟨z₀, hz₀K, ?_, ?_⟩
  · intro hmem
    exact hy_not_bad (Or.inr ⟨f z₀, hmem, hq_eq⟩)
  · intro w hw hcrit
    change f w = f z₀ at hw
    have hw_critK : w ∈ critK := ⟨hcrit, by show f w ∈ K₀; rw [hw]; exact hfz₀_K₀⟩
    exact hy_not_bad (Or.inl ⟨w, hw_critK, by show π (c (f w)) = y; rw [hw]; exact hq_eq⟩)

/-! ### 6. Isolated transverse disk divisor at a regular value -/

private lemma range_sup_ker_eq_top_of_comp_surjective {U₁ V₁ W₁ : Type*}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
    (A : U₁ →ₗ[ℝ] V₁) (B : V₁ →ₗ[ℝ] W₁) (h : Function.Surjective (B.comp A)) :
    LinearMap.range A ⊔ LinearMap.ker B = ⊤ := by
  apply top_unique
  intro v _
  obtain ⟨u, hu⟩ := h (B v)
  change B (A u) = B v at hu
  refine Submodule.mem_sup.mpr ⟨A u, ⟨u, rfl⟩, v - A u, ?_, by abel⟩
  rw [LinearMap.mem_ker, map_sub, hu, sub_self]

/-- At any regular value `x₀` in the image of `b.u ∘ ν` avoiding `b.u '' specialPoints b.domain`,
there is a compact codimension-two disk divisor `D` inside any open neighborhood `V₀` of `x₀`
such that `x₀ ∈ D.interior` and `TransverseToDivisor D b.domain b.u`. -/
theorem exists_isolated_disk_at_regular (b : StableMap J β g n)
    {x₀ : X}
    (hx₀_img : ∃ w₀ : b.domain.curve.N, (b.u ∘ b.domain.curve.ν) w₀ = x₀)
    (hreg : ∀ w : b.domain.curve.N, (b.u ∘ b.domain.curve.ν) w = x₀ → w ∉ crit b)
    (hnspec : x₀ ∉ b.u '' specialPoints b.domain)
    {V₀ : Set X} (hV₀ : IsOpen V₀) (hx₀V₀ : x₀ ∈ V₀) :
    ∃ D : IncidenceDivisor V X,
      x₀ ∈ D.interior ∧ D.carrier ⊆ V₀ ∧ TransverseToDivisor D b.domain b.u := by
  classical
  letI : IsManifold 𝓘(ℝ, V) ∞ X := M.symp.manifold
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ b.domain.curve.N := b.domain.curve.surface.smooth
  letI : FiniteDimensional ℝ V := M.symp.finite
  letI : T2Space X := M.hausdorff
  let f := b.u ∘ b.domain.curve.ν
  have hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ f := b.hol.1
  let c : PartialHomeomorph X V := chartAt V x₀
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ X :=
    IsManifold.subset_maximalAtlas (chart_mem_atlas V x₀)
  have hx₀c : x₀ ∈ c.source := mem_chart_source V x₀
  -- Step 1: The fibre `S = f ⁻¹' {x₀}` is finite (compact + discrete).
  let S : Set b.domain.curve.N := f ⁻¹' {x₀}
  have hS_comp : IsCompact S := (isClosed_singleton.preimage hf.continuous).isCompact
  have hS_iso : ∀ w : S, ∃ O : Set b.domain.curve.N, IsOpen O ∧ w.1 ∈ O ∧ O ∩ S = {w.1} := by
    intro w
    let φ := chartAt ℂ w.1
    have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ b.domain.curve.N :=
      IsManifold.subset_maximalAtlas (chart_mem_atlas ℂ w.1)
    have hwφ : w.1 ∈ φ.source := mem_chart_source ℂ w.1
    have hfw : f w.1 ∈ c.source := by rw [w.2]; exact hx₀c
    let dFw : ℂ →L[ℝ] V := fderiv ℝ (fun q => c (f (φ.symm q))) (φ w.1)
    have hd_inj : Function.Injective dFw :=
      (fderiv_chart_comp_injective_iff hf hφ hc hwφ hfw).mpr
        (jHolomorphic_deriv_injective_of_ne_zero b w.1 (hreg w.1 w.2))
    obtain ⟨π, hπ_surj, hπ_comp⟩ :=
      exists_transverse_proj (ι := Fin 1) (fun _ => dFw.toLinearMap) (fun _ => hd_inj)
    have hπd_surj : Function.Surjective (π.comp dFw) :=
      comp_surjective_of_range_sup_ker_eq_top hπ_surj (hπ_comp 0)
    let W : Set ℂ := φ.target ∩ φ.symm ⁻¹' (f ⁻¹' c.source)
    have hW_open : IsOpen W :=
      φ.continuousOn_symm.isOpen_inter_preimage φ.open_target (c.open_source.preimage hf.continuous)
    have hφw_W : φ w.1 ∈ W := ⟨φ.map_source hwφ, by show f (φ.symm (φ w.1)) ∈ c.source; rw [φ.left_inv hwφ]; exact hfw⟩
    let g_w : ℂ → ℝ × ℝ := fun q => π (c (f (φ.symm q)))
    have hg_cd : ContDiffOn ℝ ∞ g_w W :=
      π.contDiff.contDiffOn.comp (contDiffOn_chart_comp hf hφ hc) fun _ _ => Set.mem_univ _
    have hg_fderiv : HasFDerivAt g_w (π.comp dFw) (φ w.1) := by
      have h1 : DifferentiableAt ℝ (fun q => c (f (φ.symm q))) (φ w.1) :=
        ((contDiffOn_chart_comp hf hφ hc).contDiffAt (hW_open.mem_nhds hφw_W)).differentiableAt (by simp)
      exact π.hasFDerivAt.comp (φ w.1) h1.hasFDerivAt
    let Leq : ℂ ≃L[ℝ] ℝ × ℝ := clm_equiv_of_surjective _ hπd_surj
    have hg_strict : HasStrictFDerivAt g_w (Leq : ℂ →L[ℝ] ℝ × ℝ) (φ w.1) := by
      have hstr := (hg_cd.contDiffAt (hW_open.mem_nhds hφw_W)).hasStrictFDerivAt (by simp)
      rwa [hg_fderiv.fderiv] at hstr
    let ψ := hg_strict.toPartialHomeomorph g_w
    let O : Set b.domain.curve.N := φ.source ∩ φ ⁻¹' ψ.source
    have hO_open : IsOpen O := φ.continuousOn.isOpen_inter_preimage φ.open_source ψ.open_source
    have hwO : w.1 ∈ O := ⟨hwφ, hg_strict.mem_toPartialHomeomorph_source⟩
    refine ⟨O, hO_open, hwO, ?_⟩
    ext z
    constructor
    · rintro ⟨hzO, hzS⟩
      have hψ_eq : ψ (φ z) = ψ (φ w.1) := by
        rw [congrFun hg_strict.toPartialHomeomorph_coe (φ z),
            congrFun hg_strict.toPartialHomeomorph_coe (φ w.1)]
        show π (c (f (φ.symm (φ z)))) = π (c (f (φ.symm (φ w.1))))
        rw [φ.left_inv hzO.1, φ.left_inv hwφ, hzS, w.2]
      have hφ_eq : φ z = φ w.1 := ψ.injOn hzO.2 hwO.2 hψ_eq
      exact φ.injOn hzO.1 hwφ hφ_eq
    · rintro rfl
      exact ⟨hwO, w.2⟩
  choose O_iso hO_iso_open hO_iso_mem hO_iso_eq using hS_iso
  obtain ⟨t_cov, ht_cov⟩ := hS_comp.elim_finite_subcover O_iso hO_iso_open
    (fun w hw => Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hO_iso_mem ⟨w, hw⟩⟩)
  have hS_fin : S.Finite := by
    refine (t_cov.finite_toSet.image Subtype.val).subset ?_
    intro w hw
    obtain ⟨w', hw't, hww'⟩ := Set.mem_iUnion₂.mp (ht_cov hw)
    have heq : w = w'.1 := by
      have : w ∈ O_iso w' ∩ S := ⟨hww', hw⟩
      rwa [hO_iso_eq w', Set.mem_singleton_iff] at this
    exact ⟨w', hw't, heq.symm⟩
  -- Step 2: Choose a single surjective `p : V →L[ℝ] ℝ × ℝ` transverse to all `w ∈ S`.
  let S_fin : Finset b.domain.curve.N := hS_fin.toFinset
  have hS_fin_mem : ∀ w, w ∈ S_fin ↔ f w = x₀ := fun w => hS_fin.mem_toFinset
  haveI : Nonempty S_fin := by
    obtain ⟨w₀, hw₀⟩ := hx₀_img
    exact ⟨⟨w₀, (hS_fin_mem w₀).mpr hw₀⟩⟩
  let dF : S_fin → (ℂ →L[ℝ] V) := fun w =>
    fderiv ℝ (fun q => c (f ((chartAt ℂ w.1).symm q))) ((chartAt ℂ w.1) w.1)
  have hdF_inj : ∀ w : S_fin, Function.Injective (dF w).toLinearMap := by
    intro w
    have hfw : f w.1 = x₀ := (hS_fin_mem w.1).mp w.2
    exact (fderiv_chart_comp_injective_iff hf
      (IsManifold.subset_maximalAtlas (chart_mem_atlas ℂ w.1)) hc
      (mem_chart_source ℂ w.1) (hfw ▸ hx₀c)).mpr
      (jHolomorphic_deriv_injective_of_ne_zero b w.1 (hreg w.1 hfw))
  obtain ⟨p, hp_surj, hp_comp⟩ := exists_transverse_proj (fun w : S_fin => (dF w).toLinearMap) hdF_inj
  have hp_surj_comp : ∀ w : S_fin, Function.Surjective (p.comp (dF w)) := fun w =>
    comp_surjective_of_range_sup_ker_eq_top hp_surj (hp_comp w)
  -- Step 3: Around each `w ∈ S_fin`, `p ∘ c ∘ f` is injective on an open neighborhood `U_w`.
  have hex_U : ∀ w : S_fin, ∃ U_w : Set b.domain.curve.N,
      IsOpen U_w ∧ w.1 ∈ U_w ∧ Set.InjOn (fun z => p (c (f z))) U_w := by
    intro w
    let φ := chartAt ℂ w.1
    have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ b.domain.curve.N :=
      IsManifold.subset_maximalAtlas (chart_mem_atlas ℂ w.1)
    have hwφ : w.1 ∈ φ.source := mem_chart_source ℂ w.1
    have hfw : f w.1 ∈ c.source := by rw [(hS_fin_mem w.1).mp w.2]; exact hx₀c
    let W : Set ℂ := φ.target ∩ φ.symm ⁻¹' (f ⁻¹' c.source)
    have hW_open : IsOpen W :=
      φ.continuousOn_symm.isOpen_inter_preimage φ.open_target (c.open_source.preimage hf.continuous)
    have hφw_W : φ w.1 ∈ W := ⟨φ.map_source hwφ, by show f (φ.symm (φ w.1)) ∈ c.source; rw [φ.left_inv hwφ]; exact hfw⟩
    let g_w : ℂ → ℝ × ℝ := fun q => p (c (f (φ.symm q)))
    have hg_cd : ContDiffOn ℝ ∞ g_w W :=
      p.contDiff.contDiffOn.comp (contDiffOn_chart_comp hf hφ hc) fun _ _ => Set.mem_univ _
    have hg_fderiv : HasFDerivAt g_w (p.comp (dF w)) (φ w.1) := by
      have h1 : DifferentiableAt ℝ (fun q => c (f (φ.symm q))) (φ w.1) :=
        ((contDiffOn_chart_comp hf hφ hc).contDiffAt (hW_open.mem_nhds hφw_W)).differentiableAt (by simp)
      exact p.hasFDerivAt.comp (φ w.1) h1.hasFDerivAt
    let Leq : ℂ ≃L[ℝ] ℝ × ℝ := clm_equiv_of_surjective _ (hp_surj_comp w)
    have hg_strict : HasStrictFDerivAt g_w (Leq : ℂ →L[ℝ] ℝ × ℝ) (φ w.1) := by
      have hstr := (hg_cd.contDiffAt (hW_open.mem_nhds hφw_W)).hasStrictFDerivAt (by simp)
      rwa [hg_fderiv.fderiv] at hstr
    let ψ := hg_strict.toPartialHomeomorph g_w
    let U_w : Set b.domain.curve.N := φ.source ∩ φ ⁻¹' ψ.source
    refine ⟨U_w, φ.continuousOn.isOpen_inter_preimage φ.open_source ψ.open_source,
      ⟨hwφ, hg_strict.mem_toPartialHomeomorph_source⟩, ?_⟩
    intro z₁ hz₁ z₂ hz₂ heq
    have hψ_eq : ψ (φ z₁) = ψ (φ z₂) := by
      rw [congrFun hg_strict.toPartialHomeomorph_coe (φ z₁),
          congrFun hg_strict.toPartialHomeomorph_coe (φ z₂)]
      show p (c (f (φ.symm (φ z₁)))) = p (c (f (φ.symm (φ z₂))))
      rw [φ.left_inv hz₁.1, φ.left_inv hz₂.1]
      exact heq
    exact φ.injOn hz₁.1 hz₂.1 (ψ.injOn hz₁.2 hz₂.2 hψ_eq)
  choose U_w hU_w_open hU_w_mem hU_w_inj using hex_U
  -- Step 4: Shrink the open neighborhood `U` of `x₀` to avoid `f '' K_out` and `b.u '' specialPoints`.
  let K_out : Set b.domain.curve.N := (⋃ w : S_fin, U_w w)ᶜ
  have hK_out_closed : IsClosed K_out :=
    (isOpen_iUnion fun w => hU_w_open w).isClosed_compl
  have hfK_closed : IsClosed (f '' K_out) :=
    (hK_out_closed.isCompact.image hf.continuous).isClosed
  have hx₀_not_fK : x₀ ∉ f '' K_out := by
    rintro ⟨w, hwK, hfw⟩
    have hwS : w ∈ S_fin := (hS_fin_mem w).mpr hfw
    exact hwK (Set.mem_iUnion.mpr ⟨⟨w, hwS⟩, hU_w_mem ⟨w, hwS⟩⟩)
  have hspec_fin : (specialPoints b.domain).Finite :=
    b.domain.curve.nodes_finite.union (Set.finite_range b.domain.mark)
  have hspec_closed : IsClosed (b.u '' specialPoints b.domain) :=
    (hspec_fin.image b.u).isClosed
  let U : Set X := V₀ ∩ (f '' K_out)ᶜ ∩ (b.u '' specialPoints b.domain)ᶜ
  have hU_open : IsOpen U :=
    (hV₀.inter hfK_closed.isOpen_compl).inter hspec_closed.isOpen_compl
  have hx₀U : x₀ ∈ U := ⟨⟨hx₀V₀, hx₀_not_fK⟩, hnspec⟩
  -- Step 5: Construct the disk divisor `D` inside `U`.
  obtain ⟨D, hx₀_int, hD_sub_U, _hD_sub_c, hD_eq, hD_tan⟩ :=
    exists_diskDivisor M.symp.manifold hc hx₀c hp_surj hU_open hx₀U
  -- Step 6: Show `b.u z ∈ D.carrier → b.u z = x₀`.
  have hhit_eq : ∀ z : b.domain.curve.C, b.u z ∈ D.carrier → b.u z = x₀ := by
    intro z hz
    let w := branchAt b.domain z
    have hfw_eq : f w = b.u z := congrArg b.u (branchAt_spec b.domain z)
    have hfw_U : f w ∈ U := hD_sub_U (hfw_eq ▸ hz)
    have hw_not_K : w ∉ K_out := fun hwK => hfw_U.1.2 ⟨w, hwK, rfl⟩
    have hw_in : w ∈ ⋃ w₀ : S_fin, U_w w₀ := by
      by_contra h; exact hw_not_K h
    obtain ⟨w₀, hww₀⟩ := Set.mem_iUnion.mp hw_in
    have hp_eq : p (c (f w)) = p (c (f w₀.1)) := by
      have h0 : p (c (f w) - c x₀) = 0 := hD_eq (f w) (hfw_eq ▸ hz)
      rw [map_sub, sub_eq_zero] at h0
      rw [h0, (hS_fin_mem w₀.1).mp w₀.2]
    have hweq : w = w₀.1 := hU_w_inj w₀ hww₀ (hU_w_mem w₀) hp_eq
    rw [← hfw_eq, hweq, (hS_fin_mem w₀.1).mp w₀.2]
  -- Step 7: Verify `TransverseToDivisor D b.domain b.u`.
  refine ⟨D, hx₀_int, hD_sub_U.trans fun x hx => hx.1.1, b.hol.1, ?_, ?_⟩
  · rw [Set.eq_empty_iff_forall_not_mem]
    intro z hz
    have hux : b.u z = x₀ := hhit_eq z (D.bdry_subset hz)
    exact hx₀_int.2 (hux ▸ hz)
  · intro z hz
    have hux : b.u z = x₀ := hhit_eq z hz
    refine ⟨fun hsp => hnspec ⟨z, hsp, hux⟩, ?_⟩
    rw [normalDerivative_surjective_iff]
    let w := branchAt b.domain z
    have hfw_eq : f w = x₀ := (congrArg b.u (branchAt_spec b.domain z)).trans hux
    have hwS : w ∈ S_fin := (hS_fin_mem w).mpr hfw_eq
    have htan : D.tangent (b.u z) =
        LinearMap.ker (p.toLinearMap.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c x₀).toLinearMap) := by
      rw [hux]; exact hD_tan
    have hcd_eq : curveDerivative (V := V) b.domain b.u z =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f w).toLinearMap := by
      unfold curveDerivative
      rfl
    rw [htan, hcd_eq]
    refine range_sup_ker_eq_top_of_comp_surjective _ _ ?_
    have hchain := fderiv_chart_comp_eq hf
      (IsManifold.subset_maximalAtlas (chart_mem_atlas ℂ w)) hc
      (mem_chart_source ℂ w) (hfw_eq ▸ hx₀c)
    have hsurj_p := hp_surj_comp ⟨w, hwS⟩
    intro v
    obtain ⟨q, hq⟩ := hsurj_p v
    refine ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ w).symm ((chartAt ℂ w) w) q, ?_⟩
    have hq' : p (dF ⟨w, hwS⟩ q) = v := hq
    simp only [dF] at hq'
    rw [hchain] at hq'
    rw [hfw_eq] at hq'
    simpa [LinearMap.comp_apply, ContinuousLinearMap.comp_apply] using hq'

end RegularValue

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab
