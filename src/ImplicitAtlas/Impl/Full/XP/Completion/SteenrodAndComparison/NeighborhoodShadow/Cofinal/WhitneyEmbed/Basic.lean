import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Elementary Whitney Embedding of a Compact Smooth Manifold

For any compact smooth `n`-manifold `B` (Hausdorff, second countable), we construct `N : ℕ`
and a smooth injective immersion `f : B → EuclideanSpace ℝ (Fin N)` (Lee, *Introduction to
Smooth Manifolds*, Theorem 6.15; Munkres, *Elementary Differential Topology*, §8).

For each `p : B`, we choose a smooth bump function `χ` supported inside a closed ball
contained in `(chartAt (VFC.Rn n) p).target` and identically `1` on a smaller open ball around
`chartAt (VFC.Rn n) p p`. Extending `χ ∘ chartAt` and `(χ ∘ chartAt) • chartAt` by `0`
outside `(chartAt (VFC.Rn n) p).source` yields globally smooth maps `ρ_p : B → ℝ` and
`ψ_p : B → VFC.Rn n`. Passing to a finite subcover `{U_{p_i}}` of `B` by compactness and
stacking `(ψ_{p_i}, ρ_{p_i})` gives a smooth injective immersion into
`EuclideanSpace ℝ (Fin (m * (n + 1)))`.
-/

open scoped Classical Manifold ContDiff Topology
open Metric Set Filter

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.WhitneyEmbed

section LocalData

variable {B : Type} [TopologicalSpace B] [T2Space B]
  {n : ℕ} [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]

/-- For each `p : B`, there exists a smooth bump-and-chart pair `(ρ, ψ)` together with an open
neighborhood `U` of `p` contained in `(chartAt (VFC.Rn n) p).source` such that on `U`,
`ρ = 1` and `ψ = chartAt (VFC.Rn n) p`, while outside `(chartAt (VFC.Rn n) p).source`,
`ρ = 0`. -/
private lemma exists_chart_bump (p : B) :
    ∃ (U : Set B) (ρ : B → ℝ) (ψ : B → VFC.Rn n),
      IsOpen U ∧ p ∈ U ∧ U ⊆ (chartAt (VFC.Rn n) p).source ∧
      ContMDiff 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, ℝ) ∞ ρ ∧
      ContMDiff 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ ψ ∧
      (∀ y ∈ U, ρ y = 1 ∧ ψ y = chartAt (VFC.Rn n) p y) ∧
      (∀ y : B, ρ y = 1 → y ∈ (chartAt (VFC.Rn n) p).source ∧
        ψ y = chartAt (VFC.Rn n) p y) := by
  let e := chartAt (VFC.Rn n) p
  have hp_src : p ∈ e.source := mem_chart_source (VFC.Rn n) p
  have hp_tgt : e p ∈ e.target := e.map_source hp_src
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_target (e p) hp_tgt
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hcb_sub : closedBall (e p) r ⊆ e.target :=
    (closedBall_subset_ball (half_lt_self hε)).trans hball
  let χ : ContDiffBump (e p) := ⟨r / 2, r, by positivity, half_lt_self hr⟩
  let U : Set B := e.source ∩ e ⁻¹' ball (e p) (r / 2)
  let K : Set B := e.symm '' closedBall (e p) r
  let ρ : B → ℝ := fun y => if y ∈ e.source then χ (e y) else 0
  let ψ : B → VFC.Rn n := fun y => if y ∈ e.source then χ (e y) • e y else 0
  have hU_open : IsOpen U :=
    e.continuousOn_toFun.isOpen_inter_preimage e.open_source isOpen_ball
  have hpU : p ∈ U := ⟨hp_src, mem_ball_self (by positivity)⟩
  have hU_sub : U ⊆ e.source := inter_subset_left
  have hK_closed : IsClosed K := by
    have hcomp : IsCompact K :=
      (isCompact_closedBall (e p) r).image_of_continuousOn
        (e.continuousOn_invFun.mono hcb_sub)
    exact hcomp.isClosed
  have hK_sub : K ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hcb_sub hz)
  have hzero_out : ∀ y ∈ Kᶜ, ρ y = 0 ∧ ψ y = 0 := by
    intro y hy
    by_cases hys : y ∈ e.source
    · have hnot : e y ∉ closedBall (e p) r := by
        intro hmem
        apply hy
        exact ⟨e y, hmem, e.left_inv hys⟩
      have hχ0 : χ (e y) = 0 := by
        apply χ.zero_of_le_dist
        rw [mem_closedBall, not_le] at hnot
        exact hnot.le
      simp [ρ, ψ, hys, hχ0]
    · simp [ρ, ψ, hys]
  have hρ_smooth : ContMDiff 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, ℝ) ∞ ρ := by
    intro y
    by_cases hys : y ∈ e.source
    · have h1 : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ e y :=
        (contMDiffOn_chart (I := 𝓘(ℝ, VFC.Rn n)) (x := p)).contMDiffAt
          (e.open_source.mem_nhds hys)
      have h2 : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, ℝ) ∞ χ (e y) :=
        (χ.contDiff.contMDiff).contMDiffAt
      have heq : ρ =ᶠ[𝓝 y] fun z => χ (e z) := by
        filter_upwards [e.open_source.mem_nhds hys] with z hz
        simp [ρ, hz]
      exact (h2.comp y h1).congr_of_eventuallyEq heq
    · have hyK : y ∈ Kᶜ := fun h => hys (hK_sub h)
      have heq : ρ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [hK_closed.isOpen_compl.mem_nhds hyK] with z hz
        exact (hzero_out z hz).1
      exact contMDiffAt_const.congr_of_eventuallyEq heq
  have hψ_smooth : ContMDiff 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ ψ := by
    intro y
    by_cases hys : y ∈ e.source
    · have h1 : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ e y :=
        (contMDiffOn_chart (I := 𝓘(ℝ, VFC.Rn n)) (x := p)).contMDiffAt
          (e.open_source.mem_nhds hys)
      have h2 : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ (fun z : VFC.Rn n => χ z • z) (e y) :=
        ((χ.contDiff.smul contDiff_id).contMDiff).contMDiffAt
      have heq : ψ =ᶠ[𝓝 y] fun z => χ (e z) • e z := by
        filter_upwards [e.open_source.mem_nhds hys] with z hz
        simp [ψ, hz]
      exact (h2.comp y h1).congr_of_eventuallyEq heq
    · have hyK : y ∈ Kᶜ := fun h => hys (hK_sub h)
      have heq : ψ =ᶠ[𝓝 y] fun _ => (0 : VFC.Rn n) := by
        filter_upwards [hK_closed.isOpen_compl.mem_nhds hyK] with z hz
        exact (hzero_out z hz).2
      exact contMDiffAt_const.congr_of_eventuallyEq heq
  refine ⟨U, ρ, ψ, hU_open, hpU, hU_sub, hρ_smooth, hψ_smooth, ?_, ?_⟩
  · intro y hy
    have hχ1 : χ (e y) = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hy.2)
    simp [ρ, ψ, hy.1, hχ1, e]
  · intro y hρ1
    by_cases hys : y ∈ e.source
    · have hχ1 : χ (e y) = 1 := by simpa [ρ, hys] using hρ1
      exact ⟨hys, by simp [ψ, hys, hχ1, e]⟩
    · exfalso
      simp [ρ, hys] at hρ1

end LocalData

/-- Elementary Whitney embedding: every compact smooth `n`-manifold admits a smooth injective
immersion into some finite-dimensional Euclidean space `EuclideanSpace ℝ (Fin N)`. -/
theorem proved :
    ∀ (B : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
      (n : ℕ) [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B],
      ∃ (N : ℕ) (f : B → EuclideanSpace ℝ (Fin N)),
        ContMDiff 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f ∧
        Function.Injective f ∧
        ∀ x : B, Function.Injective
          (mfderiv 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f x) := by
  intro B _ _ _ _ n _ _
  choose U ρ ψ hU_open hpU hU_sub hρ_smooth hψ_smooth hU_eq hρ_one using
    fun p : B => exists_chart_bump (B := B) (n := n) p
  have hcov : (Set.univ : Set B) ⊆ ⋃ p : B, U p := fun x _ => Set.mem_iUnion.2 ⟨x, hpU x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open hcov
  let m : ℕ := s.card
  let idx : Fin m ≃ s := s.equivFin.symm
  let P : Fin m → B := fun i => (idx i).1
  let N : ℕ := m * (n + 1)
  let eqv : EuclideanSpace ℝ (Fin N) ≃L[ℝ] (Fin N → ℝ) :=
    EuclideanSpace.equiv (Fin N) ℝ
  let coord : Fin N → B → ℝ := fun k y =>
    let ij := finProdFinEquiv.symm k
    if h : ij.2.val < n then
      ψ (P ij.1) y ⟨ij.2.val, h⟩
    else
      ρ (P ij.1) y
  let F : B → (Fin N → ℝ) := fun y k => coord k y
  let f : B → EuclideanSpace ℝ (Fin N) := fun y => eqv.symm (F y)
  have hF_smooth : ContMDiff 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, Fin N → ℝ) ∞ F := by
    rw [contMDiff_pi_space]
    intro k
    dsimp only [F, coord]
    split_ifs with h
    · let pr : VFC.Rn n →L[ℝ] ℝ := EuclideanSpace.proj ⟨(finProdFinEquiv.symm k).2.val, h⟩
      exact pr.contDiff.contMDiff.comp (hψ_smooth (P (finProdFinEquiv.symm k).1))
    · exact hρ_smooth (P (finProdFinEquiv.symm k).1)
  have hf_smooth : ContMDiff 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f :=
    eqv.symm.contDiff.contMDiff.comp hF_smooth
  have hf_apply : ∀ (y : B) (k : Fin N), f y k = coord k y := by
    intro y k
    change (eqv (eqv.symm (F y))) k = coord k y
    rw [eqv.apply_symm_apply]
  have hf_rho : ∀ (y : B) (i : Fin m),
      f y (finProdFinEquiv (i, Fin.last n)) = ρ (P i) y := by
    intro y i
    rw [hf_apply]
    dsimp only [coord]
    rw [Equiv.symm_apply_apply]
    simp
  have hf_psi : ∀ (y : B) (i : Fin m) (j : Fin n),
      f y (finProdFinEquiv (i, j.castSucc)) = ψ (P i) y j := by
    intro y i j
    rw [hf_apply]
    dsimp only [coord]
    rw [Equiv.symm_apply_apply]
    simp [j.isLt]
  have hex_i : ∀ x : B, ∃ i : Fin m, x ∈ U (P i) := by
    intro x
    have hx : x ∈ ⋃ p ∈ s, U p := hs (Set.mem_univ x)
    simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨p, hps, hxp⟩ := hx
    refine ⟨idx.symm ⟨p, hps⟩, ?_⟩
    simpa [P] using hxp
  have hf_inj : Function.Injective f := by
    intro y₁ y₂ hEq
    obtain ⟨i, hy₁⟩ := hex_i y₁
    have h1 := hU_eq (P i) y₁ hy₁
    have hρ2 : ρ (P i) y₂ = 1 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin N) => v (finProdFinEquiv (i, Fin.last n))) hEq
      dsimp only at this
      rw [hf_rho, hf_rho, h1.1] at this
      exact this.symm
    have h2 := hρ_one (P i) y₂ hρ2
    have hchart_eq : chartAt (VFC.Rn n) (P i) y₁ = chartAt (VFC.Rn n) (P i) y₂ := by
      ext j
      have := congrArg (fun v : EuclideanSpace ℝ (Fin N) => v (finProdFinEquiv (i, j.castSucc))) hEq
      dsimp only at this
      rw [hf_psi, hf_psi, h1.2, h2.2] at this
      exact this
    exact (chartAt (VFC.Rn n) (P i)).injOn (hU_sub (P i) hy₁) h2.1 hchart_eq
  have hf_imm : ∀ x : B, Function.Injective
      (mfderiv 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f x) := by
    intro x
    obtain ⟨i, hxU⟩ := hex_i x
    let e := chartAt (VFC.Rn n) (P i)
    let eqv_n : VFC.Rn n ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
    let π_lin : EuclideanSpace ℝ (Fin N) →L[ℝ] (Fin n → ℝ) :=
      ContinuousLinearMap.pi fun j : Fin n => EuclideanSpace.proj (finProdFinEquiv (i, j.castSucc))
    let π : EuclideanSpace ℝ (Fin N) →L[ℝ] VFC.Rn n := eqv_n.symm.toContinuousLinearMap.comp π_lin
    have hπf_eq : (fun y => π (f y)) =ᶠ[𝓝 x] e := by
      filter_upwards [(hU_open (P i)).mem_nhds hxU] with y hy
      ext j
      change (eqv_n (eqv_n.symm (π_lin (f y)))) j = e y j
      rw [eqv_n.apply_symm_apply]
      change f y (finProdFinEquiv (i, j.castSucc)) = e y j
      rw [hf_psi, (hU_eq (P i) y hy).2]
    have hmf_eq :
        mfderiv 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) (fun y => π (f y)) x =
          mfderiv 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) e x :=
      hπf_eq.mfderiv_eq
    have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
    have hmf_comp :
        mfderiv 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) (fun y => π (f y)) x =
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, VFC.Rn n) π (f x)).comp
            (mfderiv 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f x) :=
      mfderiv_comp x ((π.contDiff (n := ∞)).contMDiff.mdifferentiableAt h1)
        ((hf_smooth x).mdifferentiableAt h1)
    have hx_src : x ∈ e.source := hU_sub (P i) hxU
    have hx_tgt : e x ∈ e.target := e.map_source hx_src
    have he_diff : MDifferentiableAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) e x :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, VFC.Rn n)) (x := P i)).contMDiffAt
        (e.open_source.mem_nhds hx_src)).mdifferentiableAt h1
    have hes_diff : MDifferentiableAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) e.symm (e x) :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, VFC.Rn n)) (x := P i)).contMDiffAt
        (e.open_target.mem_nhds hx_tgt)).mdifferentiableAt h1
    have hid_eq : (e.symm ∘ e) =ᶠ[𝓝 x] id := by
      filter_upwards [e.open_source.mem_nhds hx_src] with y hy
      exact e.left_inv hy
    have hcomp_id :
        (mfderiv 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) e.symm (e x)).comp
          (mfderiv 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) e x) =
            ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) := by
      rw [← mfderiv_comp x hes_diff he_diff, hid_eq.mfderiv_eq, mfderiv_id]
    have he_inj : Function.Injective (mfderiv 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) e x) := by
      intro v₁ v₂ hv
      have := congrArg (fun w => mfderiv 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) e.symm (e x) w) hv
      have h1 := congrArg (fun L => L v₁) hcomp_id
      have h2 := congrArg (fun L => L v₂) hcomp_id
      simpa using h1.symm.trans (this.trans h2)
    rw [← hmf_eq, hmf_comp] at he_inj
    exact Function.Injective.of_comp he_inj
  exact ⟨N, f, hf_smooth, hf_inj, hf_imm⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.WhitneyEmbed
