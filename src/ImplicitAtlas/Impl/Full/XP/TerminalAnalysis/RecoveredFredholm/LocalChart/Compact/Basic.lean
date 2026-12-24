import Mathlib
import ImplicitAtlas.Specs.Full.EL.WeakDerivatives

/-!
# Compactness step of Pardon (B.1.7) (card PR_ANALYSIS_EL2-LC-CMP)

Arzela-Ascoli for all derivatives of order at most `ℓ`: a sequence of smooth functions whose
derivatives up to order `ℓ` are uniformly bounded and uniformly Hölder on a compact closure has a
subsequence converging, together with those derivatives, uniformly on the open set, and the limit
is of class `C^ℓ` there.

The derivatives of all orders up to `ℓ` are packed into one vector valued function on the compact
set, so a single application of Arzela-Ascoli gives a common subsequence.  The limit is
differentiable by the theorem on uniform limits of derivatives.

Note for reviewers: the typecheck stub of the card split, which is said to contain the definition
`CompactLimit`, is discarded after the split and could not be read.  The definition below was
rebuilt from the card description and the way the downstream card PR_ANALYSIS_EL2-LC-AE calls
`compactLimit`; please compare it with the card.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Compact

open Filter Set
open scoped Topology BoundedContinuousFunction
open ImplicitAtlas.Full.EL

/-- Compactness statement for derivatives up to order `ℓ` on a relatively compact open set. -/
def CompactLimit (V : Set PlaneCoord) (ℓ : ℕ) : Prop :=
  IsOpen V → IsCompact (closure V) →
  ∀ u : ℕ → PlaneCoord → ℝ, (∀ n : ℕ, ∀ m : ℕ, ContDiff ℝ m (u n)) →
  ∀ C α : ℝ, 0 < α →
  (∀ n : ℕ, ∀ j : ℕ, j ≤ ℓ → ∀ x ∈ closure V, ‖iteratedFDeriv ℝ j (u n) x‖ ≤ C) →
  (∀ n : ℕ, ∀ j : ℕ, j ≤ ℓ → ∀ x ∈ closure V, ∀ y ∈ closure V,
    ‖iteratedFDeriv ℝ j (u n) x - iteratedFDeriv ℝ j (u n) y‖ ≤ C * ‖x - y‖ ^ α) →
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : PlaneCoord → ℝ, ContDiffOn ℝ ℓ F V ∧
    ∀ j : ℕ, j ≤ ℓ →
      TendstoUniformlyOn (fun n => iteratedFDeriv ℝ j (u (φ n))) (iteratedFDeriv ℝ j F) atTop V

private theorem finiteDimensional_jet (j : ℕ) :
    FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin j => PlaneCoord) ℝ) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin j => PlaneCoord) ℝ →ₗ[ℝ]
      ((Fin j → Fin 2) → ℝ) :=
    { toFun := fun T m => T (fun i => b (m i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective L fun S T h => ?_
  have hST : S.toMultilinearMap = T.toMultilinearMap :=
    Basis.ext_multilinear b fun v => congrFun h v
  exact ContinuousMultilinearMap.toMultilinearMap_injective hST

set_option synthInstance.maxHeartbeats 200000 in
/-- Uniformly bounded and uniformly Hölder derivatives up to order `ℓ` give a subsequence which
converges with these derivatives uniformly on `V`, with a limit of class `C^ℓ` on `V`. -/
theorem compactLimit (V : Set PlaneCoord) (ℓ : ℕ) : CompactLimit V ℓ := by
  intro hV hK u hu C α hα hbound hholder
  classical
  have : CompactSpace (closure V) := isCompact_iff_compactSpace.mp hK
  have hfin : ∀ j : Fin (ℓ + 1),
      FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin j.val => PlaneCoord) ℝ) :=
    fun j => finiteDimensional_jet j.val
  have hcont : ∀ n j : ℕ, Continuous (iteratedFDeriv ℝ j (u n)) :=
    fun n j => (hu n j).continuous_iteratedFDeriv le_rfl
  let U : ℕ → (closure V →ᵇ
      ((j : Fin (ℓ + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin j.val => PlaneCoord) ℝ)) :=
    fun n => BoundedContinuousFunction.mkOfCompact
      ⟨fun x j => iteratedFDeriv ℝ j.val (u n) x.val,
        continuous_pi fun j => (hcont n j.val).comp continuous_subtype_val⟩
  have hproper : ProperSpace
      ((j : Fin (ℓ + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin j.val => PlaneCoord) ℝ) :=
    FiniteDimensional.proper ℝ _
  have hcompact : IsCompact (closure (range U)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 (max C 0))
      (isCompact_closedBall _ _) (range U) ?_ ?_
    · rintro f x ⟨n, rfl⟩
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
      exact fun j => (hbound n j.val (Nat.le_of_lt_succ j.isLt) x.val x.2).trans (le_max_left _ _)
    · intro x₀
      refine Metric.equicontinuousAt_of_continuity_modulus
        (fun x => max C 0 * dist x x₀ ^ α) ?_ _ ?_
      · have h : Tendsto (fun x : closure V => dist x x₀) (𝓝 x₀) (𝓝 0) :=
          tendsto_iff_dist_tendsto_zero.1 tendsto_id
        have h' := (h.rpow_const (Or.inr hα.le)).const_mul (max C 0)
        simpa [Real.zero_rpow hα.ne'] using h'
      · refine Eventually.of_forall fun x => ?_
        rintro ⟨f, n, rfl⟩
        refine (dist_pi_le_iff (mul_nonneg (le_max_right _ _)
          (Real.rpow_nonneg dist_nonneg _))).2 fun j => ?_
        rw [dist_eq_norm]
        refine (hholder n j.val (Nat.le_of_lt_succ j.isLt) x₀.val x₀.2 x.val x.2).trans ?_
        rw [Subtype.dist_eq, dist_comm, dist_eq_norm]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (norm_nonneg _) _)
  obtain ⟨G, -, φ, hφ, hlim⟩ := hcompact.tendsto_subseq (x := U)
    fun n => subset_closure (mem_range_self n)
  rw [BoundedContinuousFunction.tendsto_iff_tendstoUniformly] at hlim
  let g : (j : ℕ) → PlaneCoord → ContinuousMultilinearMap ℝ (fun _ : Fin j => PlaneCoord) ℝ :=
    fun j x => if h : j ≤ ℓ ∧ x ∈ closure V then G ⟨x, h.2⟩ ⟨j, Nat.lt_succ_of_le h.1⟩ else 0
  have hunif : ∀ j : ℕ, j ≤ ℓ →
      TendstoUniformlyOn (fun n => iteratedFDeriv ℝ j (u (φ n))) (g j) atTop V := by
    intro j hj
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.1 hlim ε hε] with n hn x hx
    have hx' : x ∈ closure V := subset_closure hx
    have hg : g j x = G ⟨x, hx'⟩ ⟨j, Nat.lt_succ_of_le hj⟩ := dif_pos ⟨hj, hx'⟩
    rw [hg]
    exact lt_of_le_of_lt (dist_le_pi_dist (G ⟨x, hx'⟩) (U (φ n) ⟨x, hx'⟩)
      ⟨j, Nat.lt_succ_of_le hj⟩) (hn ⟨x, hx'⟩)
  have hder : ∀ j : ℕ, j < ℓ → ∀ x ∈ V, HasFDerivAt (g j)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => PlaneCoord) ℝ
        (g (j + 1) x)) x := by
    intro j hj x hx
    refine hasFDerivAt_of_tendstoUniformlyOn (l := atTop)
      (f := fun n => iteratedFDeriv ℝ j (u (φ n)))
      (f' := fun n y => continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (j + 1) => PlaneCoord) ℝ (iteratedFDeriv ℝ (j + 1) (u (φ n)) y))
      (g' := fun y => continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (j + 1) => PlaneCoord) ℝ (g (j + 1) y))
      hV ?_ ?_ ?_ hx
    · exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => PlaneCoord)
        ℝ).isometry.uniformContinuous.comp_tendstoUniformlyOn (hunif (j + 1) hj)
    · intro n y _
      have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ j (u (φ n))) y :=
        (hu (φ n) (j + 1)).differentiable_iteratedFDeriv
          (by exact_mod_cast Nat.lt_succ_self j) y
      have h := hd.hasFDerivAt
      rw [fderiv_iteratedFDeriv] at h
      exact h
    · intro y hy
      exact (hunif j hj.le).tendsto_at hy
  let F : PlaneCoord → ℝ := fun x => g 0 x 0
  have hiter : ∀ j : ℕ, j ≤ ℓ → ∀ x ∈ V, iteratedFDeriv ℝ j F x = g j x := by
    intro j
    induction j with
    | zero =>
      intro _ x _
      ext m
      rw [iteratedFDeriv_zero_apply]
      show g 0 x 0 = g 0 x m
      congr 1
      exact Subsingleton.elim _ _
    | succ j ih =>
      intro hj x hx
      have heq : iteratedFDeriv ℝ j F =ᶠ[𝓝 x] g j :=
        Filter.eventuallyEq_of_mem (hV.mem_nhds hx) fun y hy => ih (by omega) y hy
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, heq.fderiv_eq,
        (hder j (by omega) x hx).fderiv]
      exact LinearIsometryEquiv.symm_apply_apply _ _
  refine ⟨φ, hφ, F, ?_, fun j hj => (hunif j hj).congr_right fun x hx => (hiter j hj x hx).symm⟩
  refine contDiffOn_of_continuousOn_differentiableOn (n := (ℓ : ℕ∞)) ?_ ?_
  · intro m hm
    have hm' : m ≤ ℓ := by exact_mod_cast hm
    have hg : ContinuousOn (g m) V :=
      (hunif m hm').continuousOn (Eventually.of_forall fun n => (hcont (φ n) m).continuousOn)
    exact hg.congr fun x hx => by
      rw [iteratedFDerivWithin_of_isOpen m hV hx, hiter m hm' x hx]
  · intro m hm
    have hm' : m < ℓ := by exact_mod_cast hm
    have hg : DifferentiableOn ℝ (g m) V :=
      fun x hx => (hder m hm' x hx).differentiableAt.differentiableWithinAt
    exact hg.congr fun x hx => by
      rw [iteratedFDerivWithin_of_isOpen m hV hx, hiter m hm'.le x hx]

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Compact
