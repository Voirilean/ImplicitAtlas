import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Specs.Full.AN.Floer.HamiltonianSimplex
import ImplicitAtlas.Specs.Full.AN.Floer.CylinderTree
import ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceConstant

/-! Small balls contain no nonconstant holomorphic spheres, uniformly in the simplex parameter. -/

set_option linter.all false

noncomputable section

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter
open ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep (chartD chartRep chartRep_apply)
open ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceConstant (laplacian)
open private trivializationAt_snd_eq_chartD from ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep
open private laplacian_norm_sq_ge strong_max_principle_local from
  ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceConstant

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Sphere

open ImplicitAtlas.Full

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

theorem uniqueDiffOn_floerSimplex (n : ℕ) : UniqueDiffOn ℝ (AN.floerSimplex n) := by
  have hconv : Convex ℝ (AN.floerSimplex n) := by
    intro a ha b hb s t hs ht hst
    refine ⟨fun j k hjk => ?_, fun j => ⟨?_, ?_⟩⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (ha.1 hjk) hs)
        (mul_le_mul_of_nonneg_left (hb.1 hjk) ht)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg hs (ha.2 j).1) (mul_nonneg ht (hb.2 j).1)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc s * a j + t * b j ≤ s * 1 + t * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (ha.2 j).2 hs)
              (mul_le_mul_of_nonneg_left (hb.2 j).2 ht)
        _ = 1 := by linarith
  refine uniqueDiffOn_convex hconv ?_
  let O : Set (Fin n → ℝ) := {x | (∀ j k : Fin n, j < k → x j < x k) ∧ ∀ j, 0 < x j ∧ x j < 1}
  have hO : IsOpen O := by
    have : O = (⋂ j : Fin n, ⋂ k : Fin n, ⋂ (_ : j < k), {x | x j < x k}) ∩
        ⋂ j : Fin n, ({x | 0 < x j} ∩ {x | x j < 1}) := by
      ext x; simp [O, Set.mem_iInter]
    rw [this]
    exact (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun k =>
      isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply j) (continuous_apply k)).inter
      (isOpen_iInter_of_finite fun j => (isOpen_lt continuous_const (continuous_apply j)).inter
        (isOpen_lt (continuous_apply j) continuous_const))
  have hOsub : O ⊆ AN.floerSimplex n := by
    rintro x ⟨h1, h2⟩
    refine ⟨fun j k hjk => ?_, fun j => ⟨(h2 j).1.le, (h2 j).2.le⟩⟩
    rcases hjk.eq_or_lt with h | h
    · exact le_of_eq (by rw [h])
    · exact (h1 j k h).le
  have hOne : O.Nonempty := by
    refine ⟨fun j => (((j : ℕ) : ℝ) + 1) / ((n : ℝ) + 2), fun j k hjk => ?_,
      fun j => ⟨by positivity, ?_⟩⟩
    · apply div_lt_div_of_pos_right _ (by positivity)
      have : ((j : ℕ) : ℝ) < ((k : ℕ) : ℝ) := by exact_mod_cast hjk
      linarith
    · rw [div_lt_one (by positivity)]
      have : ((j : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast j.isLt
      linarith
  exact hOne.mono (interior_maximal hOsub hO)

/-- A jointly smooth representative of the chart representation of a smooth simplex of
almost complex structures. -/
theorem exists_rep (M : GW.ClosedSymplectic E X) {n : ℕ}
    (J : AN.FloerSimplex n → AN.AlmostComplexStructure 𝓘(ℝ, E) X)
    (hJ : AN.FloerComplexSmooth M.symp J) (x : X) :
    ∃ G : (Fin n → ℝ) × E → (E →L[ℝ] E),
      ContDiffOn ℝ ∞ G (AN.floerSimplex n ×ˢ (extChartAt 𝓘(ℝ, E) x).target) ∧
      ∀ (p : AN.FloerSimplex n), ∀ y ∈ (extChartAt 𝓘(ℝ, E) x).target,
        G (p.val, y) = chartRep (J p).endo x y := by
  letI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  haveI : FiniteDimensional ℝ E := M.symp.finite
  obtain ⟨F, hF, hFeq⟩ := hJ
  set φ := extChartAt 𝓘(ℝ, E) x with hφ
  set U := φ.target with hU
  set S := AN.floerSimplex n with hS
  have hUo : IsOpen U := isOpen_extChartAt_target x
  let Dψ : E → (E →L[ℝ] E) := fun y => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y
  let g : ((Fin n → ℝ) × E) × E → (Fin n → ℝ) × TangentBundle 𝓘(ℝ, E) X :=
    fun q => (q.1.1, ⟨φ.symm q.1.2, Dψ q.1.2 q.2⟩)
  let F' : ((Fin n → ℝ) × E) × E → E := fun q =>
    chartD x (φ.symm q.1.2) (show E from (F (g q)).2)
  have hFg : ∀ (q : ((Fin n → ℝ) × E) × E) (hs : q.1.1 ∈ S),
      F (g q) = (⟨φ.symm q.1.2,
        (J ⟨q.1.1, hs⟩).endo (φ.symm q.1.2) (Dψ q.1.2 q.2)⟩ : TangentBundle 𝓘(ℝ, E) X) :=
    fun q hs => hFeq ⟨q.1.1, hs⟩ (φ.symm q.1.2) (Dψ q.1.2 q.2)
  have hF'val : ∀ (q : ((Fin n → ℝ) × E) × E) (hs : q.1.1 ∈ S),
      F' q = chartD x (φ.symm q.1.2)
        (show E from (J ⟨q.1.1, hs⟩).endo (φ.symm q.1.2) (Dψ q.1.2 q.2)) := fun q hs =>
    congrArg (fun z : TangentBundle 𝓘(ℝ, E) X => chartD x (φ.symm q.1.2) (show E from z.2))
      (hFg q hs)
  have hF'eq : ∀ (p : AN.FloerSimplex n) (y c : E),
      F' ((p.val, y), c) = chartRep (J p).endo x y c := fun p y c => hF'val ((p.val, y), c) p.2
  have hF' : ContDiffOn ℝ ∞ F' ((S ×ˢ U) ×ˢ (Set.univ : Set E)) := by
    rintro ⟨⟨s₀, y₀⟩, c₀⟩ hq₀
    have hs₀ : s₀ ∈ S := hq₀.1.1
    have hy₀ : y₀ ∈ U := hq₀.1.2
    set q₀ : ((Fin n → ℝ) × E) × E := ((s₀, y₀), c₀) with hq₀def
    set T : Set (((Fin n → ℝ) × E) × E) := (S ×ˢ U) ×ˢ (Set.univ : Set E) with hT
    set x₁ := φ.symm y₀ with hx₁
    set φ₁ := extChartAt 𝓘(ℝ, E) x₁ with hφ₁
    have hx₁_src : x₁ ∈ φ.source := φ.map_target hy₀
    set V := U ∩ φ.symm ⁻¹' φ₁.source with hV
    have hVo : IsOpen V :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x).continuousOn.isOpen_inter_preimage
        hUo (isOpen_extChartAt_source x₁)
    have hy₀V : y₀ ∈ V := ⟨hy₀, mem_extChartAt_source x₁⟩
    have hψ_cmd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm y₀ :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x).contMDiffAt (hUo.mem_nhds hy₀)
    have htrans : ContDiffOn ℝ ∞ (φ₁ ∘ φ.symm) V := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := x₁)).comp
        ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x).mono inter_subset_left)
        (fun _ hy => by simpa [hφ₁, extChartAt_source] using hy.2)
    have h12 : ContDiffAt ℝ ∞ (fun q : ((Fin n → ℝ) × E) × E => q.1.2) q₀ :=
      contDiffAt_snd.comp q₀ contDiffAt_fst
    have hg_snd : ContMDiffAt 𝓘(ℝ, ((Fin n → ℝ) × E) × E) 𝓘(ℝ, E).tangent ∞
        (fun q : ((Fin n → ℝ) × E) × E => (g q).2) q₀ := by
      refine (Bundle.contMDiffAt_totalSpace (F := E) (E := TangentSpace 𝓘(ℝ, E))
        (fun q : ((Fin n → ℝ) × E) × E => (g q).2) q₀).mpr ⟨?_, ?_⟩
      · change ContMDiffAt 𝓘(ℝ, ((Fin n → ℝ) × E) × E) 𝓘(ℝ, E) ∞
          (φ.symm ∘ (Prod.snd ∘ Prod.fst)) q₀
        have h12m : ContMDiffAt 𝓘(ℝ, ((Fin n → ℝ) × E) × E) 𝓘(ℝ, E) ∞
            (fun q : ((Fin n → ℝ) × E) × E => q.1.2) q₀ := h12.contMDiffAt
        exact ContMDiffAt.comp (g := φ.symm) (f := fun q : ((Fin n → ℝ) × E) × E => q.1.2)
          q₀ hψ_cmd h12m
      · change ContMDiffAt 𝓘(ℝ, ((Fin n → ℝ) × E) × E) 𝓘(ℝ, E) ∞
          (fun q : ((Fin n → ℝ) × E) × E =>
            (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₁ (g q).2).2) q₀
        have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (φ₁ ∘ φ.symm)) V :=
          htrans.fderiv_of_isOpen hVo (by simp)
        have hmodel : ContMDiffAt 𝓘(ℝ, ((Fin n → ℝ) × E) × E) 𝓘(ℝ, E) ∞
            (fun q : ((Fin n → ℝ) × E) × E => fderiv ℝ (φ₁ ∘ φ.symm) q.1.2 q.2) q₀ :=
          ((ContDiffAt.comp (g := fderiv ℝ (φ₁ ∘ φ.symm))
            (f := fun q : ((Fin n → ℝ) × E) × E => q.1.2) q₀
            (hfd.contDiffAt (hVo.mem_nhds hy₀V)) h12).clm_apply contDiffAt_snd).contMDiffAt
        refine hmodel.congr_of_eventuallyEq ?_
        have hnhds : ∀ᶠ q in 𝓝 q₀, q.1.2 ∈ V :=
          (hVo.preimage (continuous_snd.comp continuous_fst)).mem_nhds hy₀V
        filter_upwards [hnhds] with q hq
        have hpU : q.1.2 ∈ U := hq.1
        have hp1 : φ.symm q.1.2 ∈ φ₁.source := hq.2
        have hp1' : φ.symm q.1.2 ∈ (chartAt E x₁).source := by
          rwa [hφ₁, extChartAt_source] at hp1
        have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm q.1.2 :=
          ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x).contMDiffAt
            (hUo.mem_nhds hpU)).mdifferentiableAt (by simp)
        have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ₁ (φ.symm q.1.2) :=
          mdifferentiableAt_extChartAt hp1'
        rw [trivializationAt_snd_eq_chartD x₁ (φ.symm q.1.2) hp1']
        change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₁ (φ.symm q.1.2)) (Dψ q.1.2 q.2) =
          fderiv ℝ (φ₁ ∘ φ.symm) q.1.2 q.2
        rw [← mfderiv_eq_fderiv, mfderiv_comp q.1.2 h2 h1]
        rfl
    have hg : ContMDiffAt 𝓘(ℝ, ((Fin n → ℝ) × E) × E)
        (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, E).tangent) ∞ g q₀ :=
      ((contDiffAt_fst.comp q₀ contDiffAt_fst).contMDiffAt).prod_mk hg_snd
    have hFgw : ContMDiffWithinAt 𝓘(ℝ, ((Fin n → ℝ) × E) × E) 𝓘(ℝ, E).tangent ∞
        (F ∘ g) T q₀ :=
      (hF (g q₀) ⟨hs₀, mem_univ _⟩).comp q₀ hg.contMDiffWithinAt
        (fun q hq => ⟨hq.1.1, mem_univ _⟩)
    have hproj : (F (g q₀)).proj = x₁ := by
      rw [hFg q₀ hs₀]
    have h2 := ((Bundle.contMDiffWithinAt_totalSpace (F := E) (E := TangentSpace 𝓘(ℝ, E))
      (F ∘ g)).mp hFgw).2
    simp only [Function.comp_apply, hproj] at h2
    have h2' : ContDiffWithinAt ℝ ∞ (fun q : ((Fin n → ℝ) × E) × E =>
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₁ (F (g q))).2) T q₀ :=
      contMDiffWithinAt_iff_contDiffWithinAt.mp h2
    set W := φ₁.target ∩ φ₁.symm ⁻¹' φ.source with hW
    have hWo : IsOpen W :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₁).continuousOn.isOpen_inter_preimage
        (isOpen_extChartAt_target x₁) (isOpen_extChartAt_source x)
    have hφ₁x₁_W : φ₁ x₁ ∈ W :=
      ⟨mem_extChartAt_target x₁, by
        simp only [mem_preimage, φ₁.left_inv (mem_extChartAt_source x₁)]
        exact hx₁_src⟩
    have htrans_back : ContDiffOn ℝ ∞ (φ ∘ φ₁.symm) W := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := x)).comp
        ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₁).mono inter_subset_left)
        (fun _ hz => by simpa [hφ, extChartAt_source] using hz.2)
    have hfd_back : ContDiffOn ℝ ∞ (fderiv ℝ (φ ∘ φ₁.symm)) W :=
      htrans_back.fderiv_of_isOpen hWo (by simp)
    have htrans_q : ContDiffAt ℝ ∞ (fun q : ((Fin n → ℝ) × E) × E => (φ₁ ∘ φ.symm) q.1.2) q₀ :=
      ContDiffAt.comp (g := φ₁ ∘ φ.symm) (f := fun q : ((Fin n → ℝ) × E) × E => q.1.2) q₀
        (htrans.contDiffAt (hVo.mem_nhds hy₀V)) h12
    have hDchange : ContDiffAt ℝ ∞
        (fun q : ((Fin n → ℝ) × E) × E => fderiv ℝ (φ ∘ φ₁.symm) ((φ₁ ∘ φ.symm) q.1.2)) q₀ :=
      ContDiffAt.comp (g := fderiv ℝ (φ ∘ φ₁.symm))
        (f := fun q : ((Fin n → ℝ) × E) × E => (φ₁ ∘ φ.symm) q.1.2) q₀
        (hfd_back.contDiffAt (hWo.mem_nhds hφ₁x₁_W)) htrans_q
    have heq : ∀ q ∈ T, q.1.2 ∈ V → F' q = fderiv ℝ (φ ∘ φ₁.symm) ((φ₁ ∘ φ.symm) q.1.2)
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₁ (F (g q))).2) := by
      intro q hq hqV
      have hs : q.1.1 ∈ S := hq.1.1
      have hpU : q.1.2 ∈ U := hqV.1
      have hp1 : φ.symm q.1.2 ∈ φ₁.source := hqV.2
      have hp1' : φ.symm q.1.2 ∈ (chartAt E x₁).source := by
        rwa [hφ₁, extChartAt_source] at hp1
      have hp0 : φ.symm q.1.2 ∈ φ.source := φ.map_target hpU
      have hp0' : φ.symm q.1.2 ∈ (chartAt E x).source := by
        rwa [hφ, extChartAt_source] at hp0
      set x' := φ.symm q.1.2 with hx'
      set w : E := show E from (J ⟨q.1.1, hs⟩).endo x' (Dψ q.1.2 q.2) with hw
      have htriv : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₁ (F (g q))).2 =
          chartD x₁ x' w :=
        (congrArg (fun z => (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₁ z).2)
          (hFg q hs)).trans (trivializationAt_snd_eq_chartD x₁ x' hp1' w)
      have hF'q : F' q = chartD x x' w := hF'val q hs
      rw [htriv, hF'q]
      change chartD x x' w = fderiv ℝ (φ ∘ φ₁.symm) (φ₁ x') (chartD x₁ x' w)
      have hφ₁_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ₁ x' := mdifferentiableAt_extChartAt hp1'
      have hφ₁s_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ₁.symm (φ₁ x') :=
        ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₁).contMDiffAt
          ((isOpen_extChartAt_target x₁).mem_nhds (φ₁.map_source hp1))).mdifferentiableAt (by simp)
      have hφ_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ x' := mdifferentiableAt_extChartAt hp0'
      have hφ_diff' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ₁.symm (φ₁ x')) := by
        rwa [φ₁.left_inv hp1]
      have hev : ((φ ∘ φ₁.symm) ∘ φ₁) =ᶠ[𝓝 x'] φ := by
        filter_upwards [(isOpen_extChartAt_source x₁).mem_nhds hp1] with z hz
        simp only [Function.comp_apply, φ₁.left_inv hz]
      have hchain : fderiv ℝ (φ ∘ φ₁.symm) (φ₁ x') (chartD x₁ x' w) = chartD x x' w := by
        rw [← mfderiv_eq_fderiv]
        change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ ∘ φ₁.symm) (φ₁ x'))
            ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₁ x' : E →L[ℝ] E) w) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x' w
        have hcomp_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φ ∘ φ₁.symm) (φ₁ x') :=
          hφ_diff'.comp (φ₁ x') hφ₁s_diff
        have h1 := mfderiv_comp x' hcomp_diff hφ₁_diff
        have h2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((φ ∘ φ₁.symm) ∘ φ₁) x' =
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x' := hev.mfderiv_eq
        have h3 := DFunLike.congr_fun (h1.symm.trans h2) w
        simpa [ContinuousLinearMap.comp_apply] using h3
      exact hchain.symm
    have hq₀T : q₀ ∈ T := hq₀
    refine (hDchange.contDiffWithinAt.clm_apply h2').congr_of_eventuallyEq ?_ (heq q₀ hq₀T hy₀V)
    have hnhds : ∀ᶠ q in 𝓝[T] q₀, q.1.2 ∈ V :=
      mem_nhdsWithin_of_mem_nhds
        ((hVo.preimage (continuous_snd.comp continuous_fst)).mem_nhds hy₀V)
    filter_upwards [hnhds, self_mem_nhdsWithin] with q h1 h3
    exact heq q h3 h1
  let b := Module.finBasis ℝ E
  refine ⟨fun q => ∑ i, (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (F' (q, b i)),
    ?_, ?_⟩
  · refine ContDiffOn.sum fun i _ => ?_
    refine (ContinuousLinearMap.smulRightL ℝ E E
      (LinearMap.toContinuousLinearMap (b.coord i))).contDiff.comp_contDiffOn ?_
    exact hF'.comp (contDiff_id.prod contDiff_const).contDiffOn (fun q hq => ⟨hq, mem_univ _⟩)
  · intro p y _
    ext c
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply, hF'eq,
      LinearMap.coe_toContinuousLinearMap', Basis.coord_apply]
    conv_rhs => rw [← b.sum_repr c]
    rw [map_sum]
    simp only [map_smul]

set_option maxHeartbeats 3200000 in
/-- For a smooth simplex of almost complex structures, a point `x` and a parameter `p0`, there is
a neighbourhood of `x` containing only constant holomorphic spheres for all nearby parameters. -/
theorem sphere_const (M : GW.ClosedSymplectic E X) {n : ℕ}
    (J : AN.FloerSimplex n → AN.AlmostComplexStructure 𝓘(ℝ, E) X)
    (hJ : AN.FloerComplexSmooth M.symp J) (x : X) (p0 : AN.FloerSimplex n) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ W ∈ 𝓝 p0, ∀ p ∈ W, ∀ u : AN.RiemannSphere → X,
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u →
      (∀ (z : AN.RiemannSphere) (v : ℂ),
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z (Complex.I * v : ℂ) =
          (J p).endo (u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z v)) →
      (∀ z, u z ∈ U) → ∀ z w, u z = u w := by
  letI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  haveI : FiniteDimensional ℝ E := M.symp.finite
  obtain ⟨G, hG, hGeq⟩ := exists_rep M J hJ x
  set d : ℕ := Module.finrank ℝ E
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((Module.finBasis ℝ E).equivFun.trans
      (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv
  set φ := extChartAt 𝓘(ℝ, E) x with hφ_def
  set z₀ : EuclideanSpace ℝ (Fin d) := e (φ x) with hz₀
  set V_open : Set (EuclideanSpace ℝ (Fin d)) := e.symm ⁻¹' φ.target with hVdef
  set S := AN.floerSimplex n with hS
  have hV_open : IsOpen V_open := (isOpen_extChartAt_target x).preimage e.symm.continuous
  have hz₀_V : z₀ ∈ V_open := by
    show e.symm (e (φ x)) ∈ φ.target
    rw [e.symm_apply_apply]
    exact mem_extChartAt_target x
  let conj : (E →L[ℝ] E) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) E (EuclideanSpace ℝ (Fin d))
      |>.flip e.symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.compL ℝ E E (EuclideanSpace ℝ (Fin d)) e.toContinuousLinearMap)
  have hconj : ∀ (L : E →L[ℝ] E) (ξ : EuclideanSpace ℝ (Fin d)), conj L ξ = e (L (e.symm ξ)) :=
    fun _ _ => rfl
  let H : (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun q => conj (G (q.1, e.symm q.2))
  have hH : ContDiffOn ℝ ∞ H (S ×ˢ V_open) := by
    refine conj.contDiff.comp_contDiffOn (hG.comp (f := fun q : (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) => (q.1, e.symm q.2))
      (contDiff_fst.prod (e.symm.contDiff.comp contDiff_snd)).contDiffOn ?_)
    exact fun q hq => ⟨hq.1, hq.2⟩
  have hUD : UniqueDiffOn ℝ (S ×ˢ V_open) :=
    (uniqueDiffOn_floerSimplex n).prod hV_open.uniqueDiffOn
  have hDH : ContinuousOn (fderivWithin ℝ H (S ×ˢ V_open)) (S ×ˢ V_open) :=
    hH.continuousOn_fderivWithin hUD (by simp)
  let bd := EuclideanSpace.basisFun (Fin d) ℝ
  set D := fderivWithin ℝ H (S ×ˢ V_open) with hD
  let N : (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) → ℝ := fun q =>
    ∑ j : Fin d, ‖D q (0, bd j)‖
  have hNcont : ContinuousOn N (S ×ˢ V_open) := by
    refine continuousOn_finset_sum _ (fun j _ => ?_)
    exact (hDH.clm_apply continuousOn_const).norm
  set C : ℝ := N (p0.val, z₀) + 1 with hC_def
  have hN0 : 0 ≤ N (p0.val, z₀) := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hC : 0 < C := by rw [hC_def]; linarith
  have hq0 : (p0.val, z₀) ∈ S ×ˢ V_open := ⟨p0.2, hz₀_V⟩
  have hev : ∀ᶠ q in 𝓝[S ×ˢ V_open] (p0.val, z₀), N q ≤ C :=
    (hNcont (p0.val, z₀) hq0).eventually
      (eventually_le_nhds (by rw [hC_def]; linarith))
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp hev)
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hV_open z₀ hz₀_V
  set δ : ℝ := min (min r₁ r₂) (1 / (2 * C)) with hδ
  have hδ_pos : 0 < δ := lt_min (lt_min hr₁ hr₂) (by positivity)
  have hδ₁ : δ ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₂ : δ ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le : δ ≤ 1 / (2 * C) := min_le_right _ _
  let U : Set X := φ.source ∩ φ ⁻¹' (e ⁻¹' Metric.ball z₀ δ)
  have hU_open : IsOpen U :=
    (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
      (Metric.isOpen_ball.preimage e.continuous)
  have hxU : x ∈ U :=
    ⟨mem_extChartAt_source x, show e (φ x) ∈ Metric.ball z₀ δ from Metric.mem_ball_self hδ_pos⟩
  refine ⟨U, hU_open, hxU, {p : AN.FloerSimplex n | dist p.val p0.val < r₁},
    (isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const).mem_nhds
      (show dist p0.val p0.val < r₁ by rw [dist_self]; exact hr₁), ?_⟩
  intro p hp u hu hJu hrange
  set Jp : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) := fun w => H (p.val, w) with hJp
  have hJe_cd : ContDiffOn ℝ ∞ Jp V_open :=
    hH.comp (contDiff_const.prod contDiff_id).contDiffOn (fun w hw => ⟨p.2, hw⟩)
  have hJp_val : ∀ w ∈ V_open, ∀ ξ, Jp w ξ = e (chartRep (J p).endo x (e.symm w) (e.symm ξ)) := by
    intro w hw ξ
    show conj (G (p.val, e.symm w)) ξ = _
    rw [hconj, hGeq p (e.symm w) hw]
  have hJe_bd' : ∀ w ∈ Metric.ball z₀ δ, ‖fderiv ℝ Jp w‖ ≤ C := by
    intro w hw
    have hwV : w ∈ V_open := hball₂ (Metric.ball_subset_ball hδ₂ hw)
    have hq : (p.val, w) ∈ S ×ˢ V_open := ⟨p.2, hwV⟩
    have hbound : N (p.val, w) ≤ C := by
      refine hball₁ ?_ hq
      rw [Prod.dist_eq]
      exact max_lt hp (lt_of_lt_of_le (Metric.mem_ball.mp hw) hδ₁)
    have hd : HasFDerivWithinAt H (D (p.val, w)) (S ×ˢ V_open) (p.val, w) :=
      (((hH _ hq).differentiableWithinAt (by simp))).hasFDerivWithinAt
    have hinc : HasFDerivWithinAt (fun w : EuclideanSpace ℝ (Fin d) => (p.val, w))
        (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (EuclideanSpace ℝ (Fin d))) V_open w :=
      ((hasFDerivAt_const p.val w).prod (hasFDerivAt_id w)).hasFDerivWithinAt
    have hcomp := hd.comp w hinc (fun w' hw' => ⟨p.2, hw'⟩)
    have hfd : HasFDerivAt Jp ((D (p.val, w)).comp
        (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (EuclideanSpace ℝ (Fin d)))) w :=
      hcomp.hasFDerivAt (hV_open.mem_nhds hwV)
    rw [hfd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hC.le (fun a => ?_)
    have hrepr : a = ∑ j : Fin d, a j • bd j := by
      conv_lhs => rw [← bd.sum_repr a]
      simp [bd, EuclideanSpace.basisFun_repr]
    have hcoord : ∀ j, ‖a j‖ ≤ ‖a‖ := fun j => by
      rw [EuclideanSpace.norm_eq]
      exact (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mpr
        (Finset.single_le_sum (f := fun i => ‖a i‖ ^ 2) (fun i _ => sq_nonneg _)
          (Finset.mem_univ j))
    have hexp : ((D (p.val, w)).comp
        (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (EuclideanSpace ℝ (Fin d)))) a =
        ∑ j : Fin d, a j • D (p.val, w) (0, bd j) := by
      conv_lhs => rw [hrepr]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [map_smul]
      rfl
    rw [hexp]
    calc ‖∑ j : Fin d, a j • D (p.val, w) (0, bd j)‖
        ≤ ∑ j : Fin d, ‖a j • D (p.val, w) (0, bd j)‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin d, ‖a‖ * ‖D (p.val, w) (0, bd j)‖ := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          have h1 : ‖(a j : ℝ) • D (p.val, w) (0, bd j)‖ ≤
              ‖(a j : ℝ)‖ * ‖D (p.val, w) (0, bd j)‖ :=
            ContinuousLinearMap.opNorm_smul_le (a j : ℝ) (D (p.val, w) (0, bd j))
          exact h1.trans (mul_le_mul_of_nonneg_right (hcoord j) (norm_nonneg _))
      _ = ‖a‖ * N (p.val, w) := by rw [Finset.mul_sum]
      _ ≤ C * ‖a‖ := by
          rw [mul_comm C]; exact mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
  have hJe_sq : ∀ w ∈ V_open, ∀ ξ, Jp w (Jp w ξ) = -ξ := by
    intro w hw ξ
    set y : E := e.symm w with hy_def
    have hy : y ∈ φ.target := hw
    set q : X := φ.symm y with hq_def
    have hq : q ∈ φ.source := φ.map_target hy
    have hφq : φ q = y := φ.right_inv hy
    have hφ_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ q :=
      mdifferentiableAt_extChartAt (by rwa [hφ_def, extChartAt_source] at hq)
    have hψ_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y :=
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x).contMDiffAt
        ((isOpen_extChartAt_target x).mem_nhds hy)).mdifferentiableAt (by simp)
    let Dψ : E → (E →L[ℝ] E) := fun u => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm u
    have hcomp_id : (chartD x q).comp (Dψ y) = ContinuousLinearMap.id ℝ E := by
      have hev' : (φ ∘ φ.symm) =ᶠ[𝓝 y] id := by
        filter_upwards [(isOpen_extChartAt_target x).mem_nhds hy] with u hu
        exact φ.right_inv hu
      have h1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ ∘ φ.symm) y =
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ q).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y) :=
        mfderiv_comp y hφ_diff hψ_diff
      have h2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ ∘ φ.symm) y = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) id y :=
        hev'.mfderiv_eq
      rw [mfderiv_id] at h2
      exact h1.symm.trans h2
    have hD_inv : ∀ v : E, chartD x q (Dψ y v) = v := fun v => by
      have := DFunLike.congr_fun hcomp_id v
      simpa [ContinuousLinearMap.comp_apply] using this
    have hsq : ∀ v : E, chartRep (J p).endo x y (chartRep (J p).endo x y v) = -v := by
      intro v
      set v' : TangentSpace 𝓘(ℝ, E) q := Dψ y v with hv'
      have h1 : chartRep (J p).endo x y v = chartD x q (show E from (J p).endo q v') := by
        have := chartRep_apply (J p).endo x hq v'
        rw [hφq, hD_inv v] at this
        exact this.symm
      have h2 : chartRep (J p).endo x y (chartRep (J p).endo x y v) =
          chartD x q (show E from (J p).endo q ((J p).endo q v')) := by
        rw [h1]
        have := chartRep_apply (J p).endo x hq ((J p).endo q v')
        rw [hφq] at this
        exact this.symm
      rw [h2, (J p).sq q v', map_neg, hD_inv v]
    rw [hJp_val w hw, hJp_val w hw, e.symm_apply_apply, hsq, map_neg, e.apply_symm_apply]
  let F : AN.RiemannSphere → EuclideanSpace ℝ (Fin d) := fun z => e (φ (u z)) - z₀
  let h : AN.RiemannSphere → ℝ := fun z => ‖F z‖ ^ 2
  have hF_cont : Continuous F := by
    have h1 : Continuous (φ ∘ u) :=
      (continuousOn_extChartAt x).comp_continuous hu.continuous (fun z => (hrange z).1)
    exact (e.continuous.comp h1).sub continuous_const
  have hh_cont : Continuous h := hF_cont.norm.pow 2
  have hchart : ∀ p₀ : AN.RiemannSphere,
      ContDiffOn ℝ ∞ (fun w => F ((extChartAt 𝓘(ℂ, ℂ) p₀).symm w))
          (extChartAt 𝓘(ℂ, ℂ) p₀).target ∧
        (∀ w ∈ (extChartAt 𝓘(ℂ, ℂ) p₀).target,
          F ((extChartAt 𝓘(ℂ, ℂ) p₀).symm w) + z₀ ∈ V_open) ∧
        (∀ w ∈ (extChartAt 𝓘(ℂ, ℂ) p₀).target,
          ‖fderiv ℝ Jp (F ((extChartAt 𝓘(ℂ, ℂ) p₀).symm w) + z₀)‖ ≤ C) ∧
        (∀ w ∈ (extChartAt 𝓘(ℂ, ℂ) p₀).target,
          ‖F ((extChartAt 𝓘(ℂ, ℂ) p₀).symm w)‖ ≤ 1 / (2 * C)) ∧
        (∀ w ∈ (extChartAt 𝓘(ℂ, ℂ) p₀).target,
          fderiv ℝ (fun w => F ((extChartAt 𝓘(ℂ, ℂ) p₀).symm w)) w 1 +
            Jp (F ((extChartAt 𝓘(ℂ, ℂ) p₀).symm w) + z₀)
              (fderiv ℝ (fun w => F ((extChartAt 𝓘(ℂ, ℂ) p₀).symm w)) w Complex.I) = 0) := by
    intro p₀
    set ψ := extChartAt 𝓘(ℂ, ℂ) p₀ with hψ_def
    set v : ℂ → EuclideanSpace ℝ (Fin d) := fun w => F (ψ.symm w) with hv_def
    have hψ_symm_cd : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ψ.symm ψ.target :=
      contMDiffOn_extChartAt_symm p₀
    have hW_open : IsOpen ψ.target := isOpen_extChartAt_target p₀
    have hψ_symm_real : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target := by
      have hsymm_eq : (extChartAt 𝓘(ℝ, ℂ) p₀).symm = ψ.symm := rfl
      have htgt_eq : (extChartAt 𝓘(ℝ, ℂ) p₀).target = ψ.target := rfl
      rw [← hsymm_eq, ← htgt_eq]
      exact contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) p₀
    have huψ : ContDiffOn ℝ ∞ (fun w => φ (u (ψ.symm w))) ψ.target := by
      rw [← contMDiffOn_iff_contDiffOn]
      have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (u ∘ ψ.symm) ψ.target :=
        hu.comp_contMDiffOn hψ_symm_real
      exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := x)).comp h1
        (fun w _ => by
          have := (hrange (ψ.symm w)).1
          simpa [hφ_def, extChartAt_source] using this)
    have hv_cd : ContDiffOn ℝ ∞ v ψ.target :=
      (e.contDiff.comp_contDiffOn huψ).sub contDiffOn_const
    have hv_ball : ∀ w ∈ ψ.target, v w + z₀ ∈ Metric.ball z₀ δ := by
      intro w _
      have := (hrange (ψ.symm w)).2
      simpa [v, F, sub_add_cancel] using this
    have hv_mem : ∀ w ∈ ψ.target, v w + z₀ ∈ V_open := fun w hw =>
      hball₂ (Metric.ball_subset_ball hδ₂ (hv_ball w hw))
    have hv_small : ∀ w ∈ ψ.target, ‖v w‖ ≤ 1 / (2 * C) := by
      intro w hw
      have h1 : ‖v w‖ < δ := by
        simpa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right] using hv_ball w hw
      linarith
    refine ⟨hv_cd, hv_mem, fun w hw => hJe_bd' _ (hv_ball w hw), hv_small, ?_⟩
    intro w hw
    set pt : AN.RiemannSphere := ψ.symm w with hpt
    have hψ_diff_C : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ.symm w :=
      (hψ_symm_cd.contMDiffAt (hW_open.mem_nhds hw)).mdifferentiableAt (by simp)
    have hψ_diff_R : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm w :=
      (hψ_symm_real.contMDiffAt (hW_open.mem_nhds hw)).mdifferentiableAt (by simp)
    let DψC : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ.symm w
    let DψR : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm w
    have hDψ_eq : DψR = DψC.restrictScalars ℝ := by
      have hhasC := hψ_diff_C.hasMFDerivAt
      have hhasR : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm w (DψC.restrictScalars ℝ) := by
        refine ⟨hhasC.1, ?_⟩
        have h' := hhasC.2
        simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
          modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
          Set.range_id] at h' ⊢
        exact h'.restrictScalars ℝ
      exact hhasR.mfderiv
    have hdψ_I : DψR Complex.I = Complex.I * DψR 1 := by
      rw [hDψ_eq]
      change DψC Complex.I = Complex.I * DψC 1
      simpa [smul_eq_mul] using map_smul DψC Complex.I (1 : ℂ)
    have hφ_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (u pt) :=
      mdifferentiableAt_extChartAt (by simpa [hφ_def, extChartAt_source] using (hrange pt).1)
    have hu_diff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u pt := (hu pt).mdifferentiableAt (by simp)
    let du : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u pt
    have hv_fd : ∀ η : ℂ, fderiv ℝ v w η = e (chartD x (u pt) (du (DψR η))) := by
      intro η
      have hcomp1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ ψ.symm) w :=
        hu_diff.comp w hψ_diff_R
      have hcomp2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (φ ∘ (u ∘ ψ.symm)) w =
          (chartD x (u pt)).comp (du.comp DψR) := by
        have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ ψ.symm) w = du.comp DψR :=
          mfderiv_comp w (g := u) (f := ψ.symm) hu_diff hψ_diff_R
        rw [mfderiv_comp w (g := φ) (f := u ∘ ψ.symm) hφ_diff hcomp1, h2]
        rfl
      have hinner : HasFDerivAt (fun a => φ (u (ψ.symm a)))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (φ ∘ (u ∘ ψ.symm)) w) w := by
        have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (φ ∘ (u ∘ ψ.symm)) w :=
          hφ_diff.comp w hcomp1
        rw [mfderiv_eq_fderiv]
        exact (mdifferentiableAt_iff_differentiableAt.mp hd).hasFDerivAt
      have hv_hd : HasFDerivAt v (e.toContinuousLinearMap.comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (φ ∘ (u ∘ ψ.symm)) w)) w := by
        simpa [v, F] using (e.hasFDerivAt.comp w hinner).sub (hasFDerivAt_const z₀ w)
      rw [hv_hd.fderiv, hcomp2]
      rfl
    have hduI : du (DψR Complex.I) = (J p).endo (u pt) (du (DψR 1)) := by
      rw [hdψ_I]
      exact hJu pt (DψR 1)
    have hyt : e.symm (v w + z₀) = φ (u pt) := by
      show e.symm (e (φ (u pt)) - z₀ + z₀) = φ (u pt)
      rw [sub_add_cancel, e.symm_apply_apply]
    have hkey : chartRep (J p).endo x (φ (u pt)) (chartD x (u pt) (du (DψR Complex.I))) =
        -chartD x (u pt) (du (DψR 1)) := by
      have h1 := chartRep_apply (J p).endo x (hrange pt).1 (du (DψR Complex.I))
      refine h1.symm.trans ?_
      rw [show (J p).endo (u pt) (du (DψR Complex.I)) = -du (DψR 1) by
        rw [hduI]; exact (J p).sq (u pt) (du (DψR 1))]
      exact map_neg _ _
    rw [hJp_val _ (hv_mem w hw), hyt, hv_fd 1, hv_fd Complex.I, e.symm_apply_apply, hkey,
      map_neg, add_neg_cancel]
  haveI : ConnectedSpace AN.RiemannSphere := inferInstance
  obtain ⟨z_max, -, hz_max⟩ := isCompact_univ.exists_isMaxOn
    (univ_nonempty (α := AN.RiemannSphere)) hh_cont.continuousOn
  set M_max : ℝ := h z_max with hM
  have hle : ∀ z, h z ≤ M_max := fun z => hz_max (mem_univ z)
  have hS_open : IsOpen {z | h z = M_max} := by
    rw [isOpen_iff_mem_nhds]
    intro p₀ hp₀
    obtain ⟨hv_cd, hv_mem, hJe_bd, hv_small, hv_hol⟩ := hchart p₀
    set ψ := extChartAt 𝓘(ℂ, ℂ) p₀ with hψ_def
    let v : ℂ → EuclideanSpace ℝ (Fin d) := fun w => F (ψ.symm w)
    have hW_open : IsOpen ψ.target := isOpen_extChartAt_target p₀
    have hh_cd : ContDiffOn ℝ 2 (fun w => ‖v w‖ ^ 2) ψ.target := by
      have : (fun w => ‖v w‖ ^ 2) = fun w => inner (𝕜 := ℝ) (v w) (v w) := by
        funext w; exact (real_inner_self_eq_norm_sq (v w)).symm
      rw [this]
      exact ((hv_cd.of_le (WithTop.coe_le_coe.mpr le_top)).inner ℝ
        (hv_cd.of_le (WithTop.coe_le_coe.mpr le_top)))
    have heq_w₀ : ‖v (ψ p₀)‖ ^ 2 = M_max := by
      show h (ψ.symm (ψ p₀)) = M_max
      rw [ψ.left_inv (mem_extChartAt_source p₀)]
      exact hp₀
    have hsub_W : ∀ w ∈ ψ.target, 0 ≤ laplacian (fun a => ‖v a‖ ^ 2) w := fun w hw =>
      le_trans (by positivity)
        (laplacian_norm_sq_ge hW_open hV_open hJe_cd hJe_sq hC hv_cd hv_mem hv_hol hJe_bd
          hv_small hw)
    obtain ⟨r, hr_pos, -, hball_eq⟩ := strong_max_principle_local hW_open hh_cd
      (mem_extChartAt_target p₀) (fun w _ => hle (ψ.symm w)) heq_w₀ hsub_W
    have hnbhd : ψ.source ∩ ψ ⁻¹' Metric.ball (ψ p₀) r ∈ 𝓝 p₀ :=
      ((continuousOn_extChartAt p₀).isOpen_inter_preimage (isOpen_extChartAt_source p₀)
        Metric.isOpen_ball).mem_nhds ⟨mem_extChartAt_source p₀, Metric.mem_ball_self hr_pos⟩
    filter_upwards [hnbhd] with q hq
    have := hball_eq (ψ q) hq.2
    change h (ψ.symm (ψ q)) = M_max at this
    rwa [ψ.left_inv hq.1] at this
  have hS_univ : {z | h z = M_max} = univ :=
    IsClopen.eq_univ ⟨isClosed_eq hh_cont continuous_const, hS_open⟩ ⟨z_max, rfl⟩
  have hconst : ∀ z, h z = M_max := fun z => by
    have : z ∈ {z | h z = M_max} := by rw [hS_univ]; trivial
    exact this
  have hF_loc : IsLocallyConstant F := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p₀
    obtain ⟨hv_cd, hv_mem, hJe_bd, hv_small, hv_hol⟩ := hchart p₀
    set ψ := extChartAt 𝓘(ℂ, ℂ) p₀ with hψ_def
    let v : ℂ → EuclideanSpace ℝ (Fin d) := fun w => F (ψ.symm w)
    have hW_open : IsOpen ψ.target := isOpen_extChartAt_target p₀
    have hsq : ∀ w, ‖v w‖ ^ 2 = M_max := fun w => hconst (ψ.symm w)
    have hfd_zero : ∀ w ∈ ψ.target, fderiv ℝ v w = 0 := by
      intro w hw
      have hlap0 : laplacian (fun a => ‖v a‖ ^ 2) w = 0 := by
        have hfun : (fun a => ‖v a‖ ^ 2) = fun _ => M_max := funext hsq
        rw [hfun]
        unfold laplacian
        simp
      have hge := laplacian_norm_sq_ge hW_open hV_open hJe_cd hJe_sq hC hv_cd hv_mem hv_hol
        hJe_bd hv_small hw
      rw [hlap0] at hge
      have h1_zero : fderiv ℝ v w 1 = 0 := by
        rw [← norm_eq_zero]
        nlinarith [sq_nonneg ‖fderiv ℝ v w 1‖, sq_nonneg ‖fderiv ℝ v w Complex.I‖,
          norm_nonneg (fderiv ℝ v w 1)]
      have hI_zero : fderiv ℝ v w Complex.I = 0 := by
        rw [← norm_eq_zero]
        nlinarith [sq_nonneg ‖fderiv ℝ v w 1‖, sq_nonneg ‖fderiv ℝ v w Complex.I‖,
          norm_nonneg (fderiv ℝ v w Complex.I)]
      ext1 η
      have hη : η = η.re • (1 : ℂ) + η.im • Complex.I := by
        apply Complex.ext <;> simp
      rw [hη, map_add, map_smul, map_smul, h1_zero, hI_zero]
      simp
    obtain ⟨r, hr_pos, hball_sub⟩ := Metric.isOpen_iff.mp hW_open (ψ p₀)
      (mem_extChartAt_target p₀)
    have hv_const_ball : ∀ w ∈ Metric.ball (ψ p₀) r, v w = v (ψ p₀) := by
      intro w hw
      exact (convex_ball (ψ p₀) r).is_const_of_fderivWithin_eq_zero
        (fun a ha => ((hv_cd.contDiffAt (hW_open.mem_nhds (hball_sub ha))).differentiableAt
          (by simp)).differentiableWithinAt)
        (fun a ha => by
          rw [fderivWithin_of_isOpen Metric.isOpen_ball ha]
          exact hfd_zero a (hball_sub ha))
        hw (Metric.mem_ball_self hr_pos)
    have hnbhd : ψ.source ∩ ψ ⁻¹' Metric.ball (ψ p₀) r ∈ 𝓝 p₀ :=
      ((continuousOn_extChartAt p₀).isOpen_inter_preimage (isOpen_extChartAt_source p₀)
        Metric.isOpen_ball).mem_nhds ⟨mem_extChartAt_source p₀, Metric.mem_ball_self hr_pos⟩
    filter_upwards [hnbhd] with q hq
    have := hv_const_ball (ψ q) hq.2
    change F (ψ.symm (ψ q)) = F (ψ.symm (ψ p₀)) at this
    rwa [ψ.left_inv hq.1, ψ.left_inv (mem_extChartAt_source p₀)] at this
  intro z w
  have hFeq : F z = F w := hF_loc.apply_eq_of_preconnectedSpace z w
  have hφeq : φ (u z) = φ (u w) := e.injective (sub_left_inj.mp hFeq)
  rw [← φ.left_inv (hrange z).1, hφeq, φ.left_inv (hrange w).1]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Sphere
