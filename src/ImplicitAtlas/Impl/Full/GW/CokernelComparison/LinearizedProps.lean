import ImplicitAtlas.Impl.Full.GW.CokernelComparison.LinearizedFormula

/-!
# Smoothness and `ℝ`-linearity of `linearizedDbar` on smooth directions

Proves that `linearizedDbar c` maps `SmoothDirection a` linearly into `SmoothForm a`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.Vertical.Impl
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

theorem linearizedDbar_form {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (c : Coordinates M)
    {v : Directions a} (hv : SmoothDirection a v) :
    Vertical.Form a (linearizedDbar c v) := by
  intro z
  have hdiff : ∀ w : TangentSpace 𝓘(ℝ, ℂ) z,
      HasDerivAt (fun s : ℝ => (show V from dbarAlong c v s z w)) (show V from linearizedDbar c v z w) 0 :=
    fun w => (differentiableAt_dbarAlong M c hv z w).hasDerivAt
  let L : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)) :=
    { toFun := fun w => linearizedDbar c v z w
      map_add' := fun w₁ w₂ => by
        have h1 := (hdiff w₁).add (hdiff w₂)
        have h2 : (fun s : ℝ => (show V from dbarAlong c v s z w₁) + (show V from dbarAlong c v s z w₂)) =
            fun s => (show V from dbarAlong c v s z (w₁ + w₂)) := funext fun s => by
          obtain ⟨Ls, hLs⟩ := (dbarAlong_form c v s z).1
          have ha := congrFun hLs w₁
          have hb := congrFun hLs w₂
          have hab := congrFun hLs (w₁ + w₂)
          change (show V from dbarAlong c v s z w₁) + (show V from dbarAlong c v s z w₂) =
            (show V from dbarAlong c v s z (w₁ + w₂))
          rw [ha, hb, hab, map_add]
        rw [h2] at h1
        exact (hdiff (w₁ + w₂)).unique h1
      map_smul' := fun r w => by
        have h1 := (hdiff w).const_smul r
        have h2 : (fun s : ℝ => r • (show V from dbarAlong c v s z w)) =
            fun s => (show V from dbarAlong c v s z (r • w)) := funext fun s => by
          obtain ⟨Ls, hLs⟩ := (dbarAlong_form c v s z).1
          have ha := congrFun hLs w
          have hra := congrFun hLs (r • w)
          change r • (show V from dbarAlong c v s z w) = (show V from dbarAlong c v s z (r • w))
          rw [ha, hra, map_smul]
        rw [h2] at h1
        exact (hdiff (r • w)).unique h1 }
  refine ⟨⟨L, rfl⟩, fun w => ?_⟩
  let Jz : V →L[ℝ] V := J.ac.endo (a.u (a.domain.curve.ν z))
  have h1 : HasDerivAt (fun s : ℝ => -Jz (show V from dbarAlong c v s z w))
      (-Jz (show V from linearizedDbar c v z w)) 0 :=
    (Jz.hasFDerivAt.comp_hasDerivAt 0 (hdiff w)).neg
  have h2 : (fun s : ℝ => -Jz (show V from dbarAlong c v s z w)) =
      fun s => (show V from dbarAlong c v s z (a.domain.curve.surface.j z w)) :=
    funext fun s => ((dbarAlong_form c v s z).2 w).symm
  rw [h2] at h1
  exact (hdiff (a.domain.curve.surface.j z w)).unique h1

theorem linearizedDbar_smoothForm {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (c : Coordinates M)
    {v : Directions a} (hv : SmoothDirection a v) :
    SmoothForm a (linearizedDbar c v) := by
  refine ⟨linearizedDbar_form M c hv, M.H, fun l i j => ?_⟩
  have hcd : ContDiffOn ℝ ∞ (linFormula M c i v l j) (chartDomain M.H i) := by
    have hD := isOpen_chartDomain M.H i
    have hsrc : ∀ j', ContDiffOn ℝ ∞ (M.H.source v i j') (chartDomain M.H i) :=
      fun j' => smoothDirection_contDiffOn hv M.H i j'
    have hfd : ∀ (j' : Fin M.H.dim) (m : Fin 2),
        ContDiffOn ℝ ∞ (fun y => fderiv ℝ (M.H.source v i j') y (planeDir m)) (chartDomain M.H i) :=
      fun j' m => ((hsrc j').fderiv_of_isOpen hD (by simp)).clm_apply contDiffOn_const
    have hjdom : ∀ m : Fin 2, ContDiffOn ℝ ∞ (fun y => jDomChart M i l y m) (chartDomain M.H i) :=
      fun m => by
        let pm : PlaneCoord →L[ℝ] ℝ := EuclideanSpace.proj m
        exact pm.contDiff.comp_contDiffOn ((contDiffOn_jDomChart M i l).mono Set.inter_subset_left)
    have hjmat : ∀ j' : Fin M.H.dim, ContDiffOn ℝ ∞ (fun y => jMat M i y j j') (chartDomain M.H i) :=
      fun j' => contDiffOn_infty.2 fun r =>
        contDiffOn_pi.1 (contDiffOn_pi.1 (contDiffOn_jMat M i r) j) j'
    have hA : ∀ j' : Fin M.H.dim, ContDiffOn ℝ ∞ (dbarLinA M c i l j j') (chartDomain M.H i) :=
      fun j' => contDiffOn_infty.2 fun r => contDiffOn_dbarLinA M c i l j j' r
    unfold linFormula
    exact (contDiffOn_const.mul ((hfd j l).add (ContDiffOn.sum fun m _ =>
      (hjdom m).mul (ContDiffOn.sum fun j' _ => (hjmat j').mul (hfd j' m))))).add
      (ContDiffOn.sum fun j' _ => (hA j').mul (hsrc j'))
  refine (hcd.mono (subset_closure.trans (core_relCompact_chartDomain M.H i).2)).congr fun y hy => ?_
  exact linearizedDbar_target M c hv i l j ((core_relCompact_chartDomain M.H i).2 (subset_closure hy))

theorem smoothForm_eq_of_target_eq (H : Cover a)
    {η₁ η₂ : NormalizedSections J a.domain a.u} (h₁ : SmoothForm a η₁) (h₂ : SmoothForm a η₂)
    (heq : ∀ l i j, ∀ y ∈ H.core i, H.target η₁ l i j y = H.target η₂ l i j y) :
    η₁ = η₂ := by
  haveI : FiniteDimensional ℝ V := W.symp.finite
  apply sub_eq_zero.mp
  have hsub_form : Vertical.Form a (η₁ - η₂) := (smoothForm_sub H h₁ h₂).1
  funext z w
  obtain ⟨i, hz, hy⟩ := H.covers z
  obtain ⟨L, hL⟩ := (hsub_form z).1
  have h0 : ∀ l, (η₁ - η₂) ((H.coord i).symm (H.coord i z))
      (coordD H i (H.coord i z) (planeDir l)) = 0 := fun l => by
    refine chartD_injective H i hy (Eq.trans ?_ (chartD H i (H.coord i z)).map_zero.symm)
    apply H.frame.injective
    rw [H.frame.map_zero]
    funext j
    change H.target (η₁ - η₂) l i j (H.coord i z) = 0
    have hdiff : H.target (η₁ - η₂) l i j (H.coord i z) =
        H.target η₁ l i j (H.coord i z) - H.target η₂ l i j (H.coord i z) := by
      rw [sub_eq_add_neg, ← neg_one_smul ℝ η₂, target_add, target_smul]; ring
    rw [hdiff, heq l i j (H.coord i z) hy, sub_self]
  rw [(H.coord i).left_inv hz] at h0
  obtain ⟨ξ, hξ⟩ := coordD_surjective H i hy w
  let T : PlaneCoord →ₗ[ℝ] V :=
    (show ℂ →ₗ[ℝ] V from L).comp (coordD H i (H.coord i z) : PlaneCoord →ₗ[ℝ] ℂ)
  have hT : ∀ l : Fin 2, T (planeDir l) = 0 := fun l => (congrFun hL _).symm.trans (h0 l)
  have hTξ : T ξ = 0 := by
    rw [plane_expand T ξ]
    exact Finset.sum_eq_zero fun l _ => by rw [hT l, smul_zero]
  exact (congrFun hL w).trans ((congrArg (show ℂ →ₗ[ℝ] V from L) hξ).symm.trans hTξ)

theorem linearizedDbar_add {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (c : Coordinates M)
    {v w : Directions a} (hv : SmoothDirection a v) (hw : SmoothDirection a w) :
    linearizedDbar c (v + w) = linearizedDbar c v + linearizedDbar c w := by
  refine smoothForm_eq_of_target_eq M.H (linearizedDbar_smoothForm M c (smoothDirection_add M.H hv hw))
    (smoothForm_add M.H (linearizedDbar_smoothForm M c hv) (linearizedDbar_smoothForm M c hw))
    fun l i j y hy => ?_
  have hyD := (core_relCompact_chartDomain M.H i).2 (subset_closure hy)
  rw [target_add]; dsimp only
  rw [linearizedDbar_target M c (smoothDirection_add M.H hv hw) i l j hyD,
    linearizedDbar_target M c hv i l j hyD, linearizedDbar_target M c hw i l j hyD]
  have hfd : ∀ j' m, fderiv ℝ (M.H.source (v + w) i j') y (planeDir m) =
      fderiv ℝ (M.H.source v i j') y (planeDir m) + fderiv ℝ (M.H.source w i j') y (planeDir m) := by
    intro j' m
    have heq : M.H.source (v + w) i j' = fun x => M.H.source v i j' x + M.H.source w i j' x :=
      funext fun x => components_add M.H _ _ i j' x
    rw [heq, fderiv_add
      (((smoothDirection_contDiffOn hv M.H i j').contDiffAt ((isOpen_chartDomain M.H i).mem_nhds hyD)).differentiableAt (by simp))
      (((smoothDirection_contDiffOn hw M.H i j').contDiffAt ((isOpen_chartDomain M.H i).mem_nhds hyD)).differentiableAt (by simp))]
    rfl
  have hval : ∀ j', M.H.source (v + w) i j' y = M.H.source v i j' y + M.H.source w i j' y :=
    fun j' => components_add M.H _ _ i j' y
  simp only [linFormula, hfd, hval, mul_add, Finset.sum_add_distrib]
  ring

theorem linearizedDbar_smul {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (c : Coordinates M)
    (r : ℝ) {v : Directions a} (hv : SmoothDirection a v) :
    linearizedDbar c (r • v) = r • linearizedDbar c v := by
  refine smoothForm_eq_of_target_eq M.H (linearizedDbar_smoothForm M c (smoothDirection_smul M.H r hv))
    (smoothForm_smul M.H r (linearizedDbar_smoothForm M c hv)) fun l i j y hy => ?_
  have hyD := (core_relCompact_chartDomain M.H i).2 (subset_closure hy)
  rw [target_smul]; dsimp only
  rw [linearizedDbar_target M c (smoothDirection_smul M.H r hv) i l j hyD,
    linearizedDbar_target M c hv i l j hyD]
  have hfd : ∀ j' m, fderiv ℝ (M.H.source (r • v) i j') y (planeDir m) =
      r * fderiv ℝ (M.H.source v i j') y (planeDir m) := by
    intro j' m
    have heq : M.H.source (r • v) i j' = fun x => r • M.H.source v i j' x :=
      funext fun x => components_smul M.H r _ i j' x
    rw [heq, fderiv_const_smul
      (((smoothDirection_contDiffOn hv M.H i j').contDiffAt ((isOpen_chartDomain M.H i).mem_nhds hyD)).differentiableAt (by simp))]
    rfl
  have hval : ∀ j', M.H.source (r • v) i j' y = r * M.H.source v i j' y :=
    fun j' => components_smul M.H r _ i j' y
  simp only [linFormula, hfd, hval, mul_left_comm, ← Finset.mul_sum]
  ring

theorem linearizedDbar_zero {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (c : Coordinates M) :
    linearizedDbar c 0 = 0 := by
  simpa using linearizedDbar_smul M c 0 (smoothDirection_zero M.H)

theorem linearizedDbar_sub {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (c : Coordinates M)
    {v w : Directions a} (hv : SmoothDirection a v) (hw : SmoothDirection a w) :
    linearizedDbar c (v - w) = linearizedDbar c v - linearizedDbar c w := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ w, linearizedDbar_add M c hv (smoothDirection_smul M.H (-1) hw),
    linearizedDbar_smul M c (-1) hw, neg_one_smul, ← sub_eq_add_neg]

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
