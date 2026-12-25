import ImplicitAtlas.Specs.Full.MC.MorseSmale
import ImplicitAtlas.Impl.Full.MC.CompatibleAlmostComplex.Fiber

/-!
# Compatible almost complex structures on closed symplectic manifolds

A Riemannian metric is glued from the coordinate inner products by a smooth partition
of unity; the polar decomposition `J = A (-A²)^{-1/2}` of `A`, where
`g (A u) v = w u v`, is then taken fibrewise (Cannas da Silva arXiv:math/0505366,
polar decomposition; McDuff–Salamon Prop. 2.5.6). Smoothness is checked in charts,
using the naturality of the fibrewise construction.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter ImplicitAtlas.Full ImplicitAtlas.Full.MC

namespace ImplicitAtlas.Impl.Full.MC.CompatibleAlmostComplex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A bilinear form on a finite-dimensional space as a continuous bilinear map. -/
def toCLM₂ (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).toLinearMap ∘ₗ B)

theorem toCLM₂_apply (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u v : E) : toCLM₂ B u v = B u v := rfl

variable (E) in
/-- Coordinates with respect to a fixed basis of the model space. -/
def coordCLM (k : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord k)

variable (E) in
/-- A fixed inner product on the model space. -/
def refForm : E →L[ℝ] E →L[ℝ] ℝ := ∑ k, (coordCLM E k).smulRight (coordCLM E k)

theorem refForm_apply (u v : E) :
    refForm E u v = ∑ k, (Module.finBasis ℝ E).repr u k * (Module.finBasis ℝ E).repr v k := by
  unfold refForm
  rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply]
  rfl

theorem refForm_symm (u v : E) : refForm E u v = refForm E v u := by
  rw [refForm_apply, refForm_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem refForm_nonneg (u : E) : 0 ≤ refForm E u u := by
  rw [refForm_apply]
  exact Finset.sum_nonneg fun k _ => mul_self_nonneg _

theorem refForm_pos {u : E} (hu : u ≠ 0) : 0 < refForm E u u := by
  rw [refForm_apply]
  have hex : ∃ k, (Module.finBasis ℝ E).repr u k ≠ 0 := by
    by_contra h0
    push_neg at h0
    exact hu ((Module.finBasis ℝ E).repr.map_eq_zero_iff.1 (Finsupp.ext h0))
  obtain ⟨k, hk⟩ := hex
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _)
    ⟨k, Finset.mem_univ k, mul_self_pos.2 hk⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The derivative of the chart based at `i`, at the point `x`. -/
def chartD (i x : X) : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) i) x

variable [CompleteSpace E] [CompactSpace X] [T2Space X]

theorem exists_compatible (σ : AN.SymplecticStructure 𝓘(ℝ, E) X) :
    ∃ J : X → (E →L[ℝ] E),
      (∀ x v, J x (J x v) = -v) ∧
      (∀ (x : X) (v : E), v ≠ 0 → 0 < σ.omega x v (J x v)) ∧
      (∀ (x : X) (v w : E), σ.omega x (J x v) (J x w) = σ.omega x v w) ∧
      ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
        (fun v : TangentBundle 𝓘(ℝ, E) X =>
          (⟨v.1, J v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X)) := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source 𝓘(ℝ, E) X
  have hfin : {i | (Function.support (ρ i)).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_of_compact
  set s : Finset X := hfin.toFinset with hs
  have hsum : ∀ x : X, ∑ i ∈ s, ρ i x = 1 := by
    intro x
    rw [← ρ.sum_eq_one (mem_univ x)]
    refine (finsum_eq_sum_of_support_subset _ fun i hi => ?_).symm
    rw [Finset.mem_coe, hs, Set.Finite.mem_toFinset]
    exact ⟨x, hi⟩
  let g : X → (E →L[ℝ] E →L[ℝ] ℝ) := fun x =>
    ∑ i ∈ s, ρ i x • (refForm E).bilinearComp (chartD i x) (chartD i x)
  let w : X → (E →L[ℝ] E →L[ℝ] ℝ) := fun x => toCLM₂ (σ.omega x)
  have hg : ∀ (x : X) (u v : E),
      g x u v = ∑ i ∈ s, ρ i x * refForm E (chartD i x u) (chartD i x v) := by
    intro x u v
    simp only [g, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.bilinearComp_apply, smul_eq_mul]
  have hgood : ∀ x, Good (g x) (w x) := by
    intro x
    refine ⟨fun u v => ?_, fun u hu => ?_, fun u v => σ.skew x u v, fun u hu => ?_⟩
    · rw [hg, hg]
      exact Finset.sum_congr rfl fun i _ => by rw [refForm_symm]
    · rw [hg]
      have hpos : ∃ i ∈ s, 0 < ρ i x := by
        by_contra h0
        push_neg at h0
        have h1 : ∑ i ∈ s, ρ i x ≤ 0 := Finset.sum_nonpos h0
        rw [hsum x] at h1
        exact absurd h1 (not_le.2 one_pos)
      obtain ⟨i, hi, hix⟩ := hpos
      refine Finset.sum_pos' (fun j _ => mul_nonneg (ρ.nonneg j x) (refForm_nonneg _))
        ⟨i, hi, mul_pos hix (refForm_pos fun h0 => hu ?_)⟩
      have hx : x ∈ (chartAt E i).source := hρ i (subset_tsupport _ hix.ne')
      have hinv := isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, E)) (x := i) (y := x)
        (show x ∈ (extChartAt 𝓘(ℝ, E) i).source by rwa [extChartAt_source])
      obtain ⟨e, he⟩ := hinv
      have h3 : (e : TangentSpace 𝓘(ℝ, E) x →L[ℝ]
          TangentSpace 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) i x)) u = 0 := by
        rw [he]
        exact h0
      exact e.injective (h3.trans (map_zero e).symm)
    · exact (σ.nondegenerate x) u hu
  refine ⟨fun x => jOp (g x) (w x), fun x v => (hgood x).jOp_sq v,
    fun x v hv => (hgood x).jOp_tame hv, fun x v w => (hgood x).jOp_compat v w, ?_⟩
  intro v₀
  set x₀ : X := v₀.proj with hx₀
  set φ := extChartAt 𝓘(ℝ, E) x₀ with hφ
  set U : Set E := φ.target with hU
  have hUo : IsOpen U := isOpen_extChartAt_target x₀
  let Dψ : E → (E →L[ℝ] E) := fun y => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y
  have hDψ : ∀ y ∈ U, (Dψ y).IsInvertible := by
    intro y hy
    have h1 := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, E)) (x := x₀) hy
    rwa [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h1
  let G₀ : E → (E →L[ℝ] E →L[ℝ] ℝ) := fun y => (g (φ.symm y)).bilinearComp (Dψ y) (Dψ y)
  let W₀ : E → (E →L[ℝ] E →L[ℝ] ℝ) := fun y => (w (φ.symm y)).bilinearComp (Dψ y) (Dψ y)
  have hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm U := contMDiffOn_extChartAt_symm x₀
  have hGood₀ : ∀ y ∈ U, Good (G₀ y) (W₀ y) := by
    intro y hy
    obtain ⟨T, hT⟩ := hDψ y hy
    have hG : ∀ a b, G₀ y a b = g (φ.symm y) (T a) (T b) := fun a b => by
      change g (φ.symm y) (Dψ y a) (Dψ y b) = _
      rw [← hT]
      rfl
    have hW : ∀ a b, W₀ y a b = w (φ.symm y) (T a) (T b) := fun a b => by
      change w (φ.symm y) (Dψ y a) (Dψ y b) = _
      rw [← hT]
      rfl
    have h := hgood (φ.symm y)
    refine ⟨fun a b => by rw [hG, hG, h.symm], fun a ha => ?_,
      fun a b => by rw [hW, hW, h.skew], fun a ha => ?_⟩
    · rw [hG]
      exact h.pos _ fun h0 => ha (T.injective (by rw [h0, map_zero]))
    · apply T.injective
      rw [map_zero]
      refine h.nondeg _ fun w => ?_
      have h1 := ha (T.symm w)
      rwa [hW, T.apply_symm_apply] at h1
  have hW₀ : ContDiffOn ℝ ∞ W₀ U := by
    refine contDiffOn_clm_apply.2 fun a => contDiffOn_clm_apply.2 fun b => ?_
    refine (σ.smooth x₀ a b).congr fun y hy => ?_
    change σ.omega (φ.symm y) (Dψ y a) (Dψ y b)
      = σ.omega (φ.symm y) (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm U y a)
          (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm U y b)
    rw [mfderivWithin_of_isOpen hUo hy]
    rfl
  have hG₀ : ContDiffOn ℝ ∞ G₀ U := by
    refine contDiffOn_clm_apply.2 fun a => contDiffOn_clm_apply.2 fun b => ?_
    have heq : ∀ y, G₀ y a b = ∑ i ∈ s, ρ i (φ.symm y)
        * refForm E (chartD i (φ.symm y) (Dψ y a)) (chartD i (φ.symm y) (Dψ y b)) :=
      fun y => hg (φ.symm y) (Dψ y a) (Dψ y b)
    refine ContDiffOn.congr ?_ fun y _ => heq y
    refine ContDiffOn.sum fun i _ => fun y₀ hy₀ => ContDiffAt.contDiffWithinAt ?_
    have hρψ : ContDiffOn ℝ ∞ (fun y => ρ i (φ.symm y)) U :=
      contMDiffOn_iff_contDiffOn.1 ((ρ i).contMDiff.comp_contMDiffOn hψ)
    have hψc : ContinuousAt φ.symm y₀ :=
      (hψ.continuousOn).continuousAt (hUo.mem_nhds hy₀)
    by_cases hmem : φ.symm y₀ ∈ tsupport (ρ i)
    · set V : Set E := U ∩ φ.symm ⁻¹' (chartAt E i).source with hV
      have hVo : IsOpen V :=
        hψ.continuousOn.isOpen_inter_preimage hUo (chartAt E i).open_source
      have hy₀V : y₀ ∈ V := ⟨hy₀, hρ i hmem⟩
      have hcomp : ContDiffOn ℝ ∞ (extChartAt 𝓘(ℝ, E) i ∘ φ.symm) V :=
        contMDiffOn_iff_contDiffOn.1
          ((contMDiffOn_extChartAt (x := i)).comp (hψ.mono inter_subset_left)
            fun y hy => hy.2)
      have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (extChartAt 𝓘(ℝ, E) i ∘ φ.symm)) V :=
        hcomp.fderiv_of_isOpen hVo (by simp)
      have hchain : ∀ y ∈ V, ∀ c : E,
          chartD i (φ.symm y) (Dψ y c) = fderiv ℝ (extChartAt 𝓘(ℝ, E) i ∘ φ.symm) y c := by
        intro y hy c
        have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y :=
          (hψ.contMDiffAt (hUo.mem_nhds hy.1)).mdifferentiableAt (by simp)
        have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) i) (φ.symm y) :=
          mdifferentiableAt_extChartAt hy.2
        rw [← mfderiv_eq_fderiv, mfderiv_comp y h2 h1]
        rfl
      have hvec : ∀ c : E, ContDiffOn ℝ ∞
          (fun y => fderiv ℝ (extChartAt 𝓘(ℝ, E) i ∘ φ.symm) y c) V :=
        fun c => hfd.clm_apply contDiffOn_const
      have hterm : ContDiffOn ℝ ∞ (fun y => ρ i (φ.symm y)
          * refForm E (chartD i (φ.symm y) (Dψ y a)) (chartD i (φ.symm y) (Dψ y b))) V := by
        refine ContDiffOn.congr (f := fun y => ρ i (φ.symm y)
          * refForm E (fderiv ℝ (extChartAt 𝓘(ℝ, E) i ∘ φ.symm) y a)
              (fderiv ℝ (extChartAt 𝓘(ℝ, E) i ∘ φ.symm) y b)) ?_ fun y hy => by
          rw [hchain y hy a, hchain y hy b]
        exact (hρψ.mono inter_subset_left).mul
          (((refForm E).contDiff.comp_contDiffOn (hvec a)).clm_apply (hvec b))
      exact hterm.contDiffAt (hVo.mem_nhds hy₀V)
    · have h0 : ∀ᶠ y in 𝓝 y₀, ρ i (φ.symm y) = 0 := by
        have h1 : ∀ᶠ y in 𝓝 y₀, φ.symm y ∈ (tsupport (ρ i))ᶜ :=
          hψc.preimage_mem_nhds ((isClosed_tsupport _).isOpen_compl.mem_nhds hmem)
        exact h1.mono fun y hy => image_eq_zero_of_nmem_tsupport hy
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [h0] with y hy
      rw [hy, zero_mul]
  have hJ₀ : ContDiffOn ℝ ∞ (fun y => jOp (G₀ y) (W₀ y)) U := contDiffOn_jOp hG₀ hW₀ hGood₀
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨Bundle.contMDiffAt_proj (TangentSpace 𝓘(ℝ, E)), ?_⟩
  change ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞
    (fun v : TangentBundle 𝓘(ℝ, E) X =>
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
        (⟨v.1, jOp (g v.1) (w v.1) v.2⟩ : TangentBundle 𝓘(ℝ, E) X)).2) v₀
  have htriv : ∀ (x : X), x ∈ (chartAt E x₀).source → ∀ c : E,
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
        (⟨x, c⟩ : TangentBundle 𝓘(ℝ, E) X)).2 = chartD x₀ x c := by
    intro x hx c
    have h1 := TangentBundle.trivializationAt_continuousLinearMapAt
      (I := 𝓘(ℝ, E)) (b₀ := x₀) (b := x) hx
    have h2 : chartD x₀ x = fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) x
        (extChartAt 𝓘(ℝ, E) x₀)) (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) x x) :=
      (mdifferentiableAt_extChartAt hx).mfderiv
    rw [h2, TangentBundle.trivializationAt_apply]
    congr 1
  have hw : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞
      (fun v : TangentBundle 𝓘(ℝ, E) X =>
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ v).2) v₀ := by
    have h1 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
        (id : TangentBundle 𝓘(ℝ, E) X → TangentBundle 𝓘(ℝ, E) X) v₀ := contMDiffAt_id
    rw [Bundle.contMDiffAt_totalSpace] at h1
    exact h1.2
  have hsrc : ∀ᶠ v : TangentBundle 𝓘(ℝ, E) X in 𝓝 v₀, v.proj ∈ (chartAt E x₀).source := by
    have h1 : ContinuousAt (fun v : TangentBundle 𝓘(ℝ, E) X => v.proj) v₀ :=
      (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E))).continuousAt
    exact h1.preimage_mem_nhds
      ((chartAt E x₀).open_source.mem_nhds (by rw [hx₀]; exact mem_chart_source E _))
  have hcoord : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun v : TangentBundle 𝓘(ℝ, E) X =>
        jOp (G₀ (φ v.proj)) (W₀ (φ v.proj))) v₀ := by
    have h1 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞
        (fun v : TangentBundle 𝓘(ℝ, E) X => φ v.proj) v₀ := by
      have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ x₀ :=
        contMDiffAt_extChartAt
      exact h2.comp v₀ (Bundle.contMDiffAt_proj (TangentSpace 𝓘(ℝ, E)))
    have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞ (fun y => jOp (G₀ y) (W₀ y)) (φ x₀) :=
      (hJ₀.contDiffAt (hUo.mem_nhds (mem_extChartAt_target x₀))).contMDiffAt
    exact h3.comp v₀ h1
  refine (hcoord.clm_apply hw).congr_of_eventuallyEq ?_
  filter_upwards [hsrc] with v hv
  have hvs : v.proj ∈ φ.source := by rwa [hφ, extChartAt_source]
  have hyU : φ v.proj ∈ U := φ.map_source hvs
  have hback : φ.symm (φ v.proj) = v.proj := φ.left_inv hvs
  obtain ⟨T, hT⟩ := hDψ _ hyU
  have hTD : ∀ c : E, chartD x₀ v.proj (T c) = c := by
    intro c
    have h1 := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm
      (I := 𝓘(ℝ, E)) (x := x₀) hyU
    rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h1
    have h2 := DFunLike.congr_fun h1 c
    have h3 : (T : E →L[ℝ] E) c = Dψ (φ v.proj) c := by rw [hT]
    change chartD x₀ v.proj ((T : E →L[ℝ] E) c) = c
    rw [h3, ← hback]
    rw [hback] at h2 ⊢
    exact h2
  have hTsymm : ∀ c : E, T.symm c = chartD x₀ v.proj c := by
    intro c
    conv_rhs => rw [← T.apply_symm_apply c]
    rw [hTD]
  have hG : ∀ a b, G₀ (φ v.proj) a b = g v.proj (T a) (T b) := fun a b => by
    change g (φ.symm (φ v.proj)) (Dψ (φ v.proj) a) (Dψ (φ v.proj) b) = _
    rw [hback, ← hT]
    rfl
  have hW : ∀ a b, W₀ (φ v.proj) a b = w v.proj (T a) (T b) := fun a b => by
    change w (φ.symm (φ v.proj)) (Dψ (φ v.proj) a) (Dψ (φ v.proj) b) = _
    rw [hback, ← hT]
    rfl
  have hconj := (hgood v.proj).jOp_conj T hG hW v.2
  rw [htriv v.proj hv, ← hTsymm, ← hconj]
  exact congrArg _ ((hTsymm _).trans (htriv v.proj hv _).symm)

theorem proved :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
      Nonempty (CompatibleJ M) := by
  intro E _ _ X _ _ M
  haveI := M.symp.finite
  haveI := M.symp.manifold
  haveI := M.compact
  haveI := M.hausdorff
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨J, hsq, htame, hcompat, hsmooth⟩ := exists_compatible M.symp
  have hsmoothSec : ∀ Y : (∀ x : X, TangentSpace 𝓘(ℝ, E) x),
      AN.IsSmoothVectorField 𝓘(ℝ, E) X M.symp.manifold Y →
      AN.IsSmoothVectorField 𝓘(ℝ, E) X M.symp.manifold (fun x => J x (Y x)) := by
    intro Y hY
    exact hsmooth.comp hY
  let A : AN.AlmostComplexStructure 𝓘(ℝ, E) X :=
    { manifold := M.symp.manifold
      finite := M.symp.finite
      endo := J
      sq := hsq
      smooth := hsmoothSec }
  exact ⟨⟨{ ac := A, smooth := hsmooth, tame := htame }, htame, hcompat⟩⟩

end ImplicitAtlas.Impl.Full.MC.CompatibleAlmostComplex
end
