import ImplicitAtlas.Impl.Full.GW.CokernelComparison.WeakPairing

/-!
# Interior elliptic regularity for Sobolev solutions with smooth right-hand side

Proves that if `SobolevDirection H k p v`, `SmoothForm a η`, and `IsSobolevValue H k p c v η`,
then `SmoothDirection a v` and `linearizedDbar c v = η`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.Vertical.Impl
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- Every Sobolev solution of `D∂̄ v = η` with smooth `η` satisfies `(linOp M c i).WeakEquation` on `M.H.core i`. -/
theorem weakEquation_of_isSobolevValue {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (c : Coordinates M)
    (k : ℕ) (p : ℝ) (hadm : AdmissibleExponents k p)
    {v : Directions a} (hv : SobolevDirection M.H k p v)
    {η : NormalizedSections J a.domain a.u} (hη : SmoothForm a η)
    (hval : IsSobolevValue M.H k p c v η) (i : Fin M.H.count) :
    (linOp M c i).WeakEquation (M.H.core i) (fun y j => M.H.source v i j y)
      (fun y j => M.H.target η 0 i j y) := by
  set p' : ℝ≥0∞ := ENNReal.ofReal p
  have hp : IsSobolevExponent p' := admissible_isSobolevExponent hadm
  have hU : IsOpen (M.H.core i) := M.H.isOpen i
  have hsub : M.H.core i ⊆ chartDomain M.H i := subset_closure.trans (core_relCompact_chartDomain M.H i).2
  have hEll : (linOp M c i).SmoothEllipticOn (M.H.core i) :=
    let h := linOp_smoothEllipticOn M c i
    ⟨fun d j j' r => (h.1 d j j' r).mono hsub, fun j j' r => (h.2.1 j j' r).mono hsub,
     fun x hx ξ hξ => h.2.2 x (hsub hx) ξ hξ⟩
  have hu_loc : LocallyIntegrableOn (fun y j => M.H.source v i j y) (M.H.core i) volume :=
    (continuousOn_pi.2 fun j => (hv i j).2).locallyIntegrableOn hU.measurableSet
  have hη_loc : LocallyIntegrableOn (fun y j => M.H.target η 0 i j y) (M.H.core i) volume :=
    (continuousOn_pi.2 fun j => ((smoothForm_contDiffOn hη M.H 0 i j).mono hsub).continuousOn).locallyIntegrableOn
      hU.measurableSet
  refine ⟨hu_loc, hη_loc, fun b φ hφ => ?_⟩
  obtain ⟨w, hw, hdir, hform⟩ := hval
  have hweak_m : ∀ m, (linOp M c i).defect (M.H.core i)
      (fun y j => M.H.source (w m) i j y) (fun y j => M.H.target (linearizedDbar c (w m)) 0 i j y) b φ = 0 := by
    intro m
    have hcd : ∀ j, ContDiffOn ℝ (1 : ℕ) (M.H.source (w m) i j) (chartDomain M.H i) := fun j =>
      (smoothDirection_contDiffOn (hw m) M.H i j).of_le (WithTop.coe_le_coe.mpr le_top)
    have hwd : ∀ d j, chartWeakDeriv (M.H.core i) (planeDir d) (M.H.source (w m) i j)
        (fun x => fderiv ℝ (M.H.source (w m) i j) x (planeDir d)) := fun d j =>
      chartWeakDeriv_of_contDiffOn hU (isOpen_chartDomain M.H i) hsub (hcd j) (planeDir d)
    have hη_ae : ∀ᵐ x ∂volume.restrict (M.H.core i),
        (fun j => M.H.target (linearizedDbar c (w m)) 0 i j x) =
          (linOp M c i).onJet x (fun j => M.H.source (w m) i j x)
            (fun d j => fderiv ℝ (M.H.source (w m) i j) x (planeDir d)) := by
      filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
      rw [linearizedDbar_target_zero_eq_linOp M c (hw m) i (hsub hx)]
      unfold ChartFirstOrder.applySmooth
      refine congrArg (fun D => (linOp M c i).onJet x (fun j => M.H.source (w m) i j x) D) ?_
      funext d j
      have hc : ∀ j', DifferentiableAt ℝ (M.H.source (w m) i j') x := fun j' =>
        ((hcd j').contDiffAt ((isOpen_chartDomain M.H i).mem_nhds (hsub hx))).differentiableAt le_rfl
      have h := ((ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt.comp x (differentiableAt_pi.2 hc).hasFDerivAt).fderiv
      exact (congrArg (fun L => L (planeDir d)) h).symm
    exact (weakEquation_of_weakDeriv (linOp M c i) hU hEll _ _ _ hwd hη_ae).2.2 b φ hφ
  have hK : IsCompact (tsupport φ) := hφ.2.1
  have hKU : tsupport φ ⊆ M.H.core i := hφ.2.2
  have hadj_cont : ∀ j, ContinuousOn (fun x => (linOp M c i).adjointTest b φ x j) (M.H.core i) := by
    intro j
    have heq : (fun x => (linOp M c i).adjointTest b φ x j) =
        fun x => (linOp M c i).B x b j * φ x -
          ∑ d : Fin 2, fderiv ℝ (fun y => (linOp M c i).A y d b j * φ y) x (planeDir d) := funext fun x => by
      unfold ChartFirstOrder.adjointTest ChartFirstOrder.formalAdjoint
      have e : ∀ d : Fin 2, (fun y => ∑ c', (linOp M c i).A y d c' j * (if c' = b then φ y else 0)) =
          fun y => (linOp M c i).A y d b j * φ y := fun d => funext fun y => by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      simp only [e, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [heq]
    refine (((hEll.2.1 b j 0).continuousOn).mul (hφ.1 0).continuous.continuousOn).sub ?_
    have hterm : ∀ d : Fin 2, ContinuousOn (fun x => fderiv ℝ (fun y => (linOp M c i).A y d b j * φ y) x (planeDir d)) (M.H.core i) := fun d =>
      (((hEll.1 d b j 1).mul (hφ.1 1).contDiffOn).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
    simpa [Fin.sum_univ_two] using (hterm 0).add (hterm 1)
  have hadj_supp : ∀ j, ∀ x ∈ M.H.core i, x ∉ tsupport φ → (linOp M c i).adjointTest b φ x j = 0 := by
    intro j x _ hx
    unfold ChartFirstOrder.adjointTest ChartFirstOrder.formalAdjoint
    have hopen : (tsupport φ)ᶜ ∈ 𝓝 x := (isClosed_tsupport φ).isOpen_compl.mem_nhds hx
    have h0 : φ x = 0 := image_eq_zero_of_nmem_tsupport hx
    have hfd0 : ∀ d : Fin 2, fderiv ℝ (fun y => (linOp M c i).A y d b j * φ y) x = 0 := fun d => by
      have hev : (fun y => (linOp M c i).A y d b j * φ y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hopen] with y hy
        simp [image_eq_zero_of_nmem_tsupport hy]
      rw [hev.fderiv_eq, fderiv_const]; rfl
    have heq : ∀ d : Fin 2, (fun y => ∑ c', (linOp M c i).A y d c' j * (if c' = b then φ y else 0)) =
        fun y => (linOp M c i).A y d b j * φ y := fun d => funext fun y => by
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp [heq, h0, hfd0]
  have hterm_u : ∀ j : Fin M.H.dim,
      Tendsto (fun m => ∫ x in M.H.core i, M.H.source (w m) i j x * (linOp M c i).adjointTest b φ x j) atTop
        (𝓝 (∫ x in M.H.core i, M.H.source v i j x * (linOp M c i).adjointTest b φ x j)) := fun j => by
    refine integral_mul_tendsto_of_eLpNorm hU hK hKU hp (hadj_cont j) (hadj_supp j)
      (fun m => (eLpNorm_le_chartSobolevNorm hU hp (smoothDirection_sobolev (hw m) M.H k hadm.2.1 i j).1).1)
      (eLpNorm_le_chartSobolevNorm hU hp (hv i j).1).1 ?_
    refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun m => ?_) hdir
    have hsub_eq : (fun x => M.H.source (w m) i j x - M.H.source v i j x) = M.H.source (w m - v) i j :=
      funext fun x => (source_sub M.H (w m) v i j x).symm
    rw [hsub_eq]
    refine (eLpNorm_le_chartSobolevNorm hU hp (sobolevDirection_sub M.H k hadm.2.1
      (smoothDirection_sobolev (hw m) M.H k hadm.2.1) hv i j).1).2.trans ?_
    unfold directionNorm Cover.norm
    exact (Finset.single_le_sum (f := fun j₁ => chartSobolevNorm (M.H.core i) k p' (M.H.source (w m - v) i j₁))
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i₁ => ∑ j₁, chartSobolevNorm (M.H.core i₁) k p' (M.H.source (w m - v) i₁ j₁))
        (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i))
  have hterm_η : Tendsto (fun m => ∫ x in M.H.core i, M.H.target (linearizedDbar c (w m)) 0 i b x * φ x) atTop
      (𝓝 (∫ x in M.H.core i, M.H.target η 0 i b x * φ x)) := by
    refine integral_mul_tendsto_of_eLpNorm hU hK hKU hp (hφ.1 0).continuous.continuousOn
      (fun x _ hx => image_eq_zero_of_nmem_tsupport hx)
      (fun m => (eLpNorm_le_chartSobolevNorm hU hp
        ((smoothForm_sobolev (linearizedDbar_smoothForm M c (hw m)) M.H k hadm.2.1).2 0 i b)).1)
      (eLpNorm_le_chartSobolevNorm hU hp ((smoothForm_sobolev hη M.H k hadm.2.1).2 0 i b)).1 ?_
    refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun m => ?_) hform
    have hsub_eq : (fun x => M.H.target (linearizedDbar c (w m)) 0 i b x - M.H.target η 0 i b x) =
        M.H.target (linearizedDbar c (w m) - η) 0 i b := funext fun x => by
      symm; rw [sub_eq_add_neg, ← neg_one_smul ℝ η, target_add, target_smul]; ring
    rw [hsub_eq]
    refine (eLpNorm_le_chartSobolevNorm hU hp ((sobolevForm_sub M.H k hadm.2.1
      (smoothForm_sobolev (linearizedDbar_smoothForm M c (hw m)) M.H k hadm.2.1)
      (smoothForm_sobolev hη M.H k hadm.2.1)).2 0 i b)).2.trans ?_
    unfold formNorm Cover.norm
    exact (Finset.single_le_sum (f := fun j₁ => chartSobolevNorm (M.H.core i) (k - 1) p' (M.H.target (linearizedDbar c (w m) - η) 0 i j₁))
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ b)).trans <|
      (Finset.single_le_sum (f := fun i₁ => ∑ j₁, chartSobolevNorm (M.H.core i₁) (k - 1) p' (M.H.target (linearizedDbar c (w m) - η) 0 i₁ j₁))
        (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)).trans <|
        Finset.single_le_sum (f := fun l₁ => ∑ i₁, ∑ j₁, chartSobolevNorm (M.H.core i₁) (k - 1) p' (M.H.target (linearizedDbar c (w m) - η) l₁ i₁ j₁))
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
          (Finset.mem_univ 0)
  have hint_m : ∀ (m : ℕ) (j : Fin M.H.dim),
      IntegrableOn (fun x => M.H.source (w m) i j x * (linOp M c i).adjointTest b φ x j) (M.H.core i) volume := by
    intro m j
    have hct : ContinuousOn (fun x => M.H.source (w m) i j x * (linOp M c i).adjointTest b φ x j) (M.H.core i) :=
      ((smoothDirection_sobolev (hw m) M.H k hadm.2.1 i j).2).mul (hadj_cont j)
    have hintK := (hct.mono hKU).integrableOn_compact' (μ := volume) hK hK.isClosed.measurableSet
    rw [← integrable_indicator_iff hU.measurableSet]
    rw [← integrable_indicator_iff hK.isClosed.measurableSet] at hintK
    refine hintK.congr (Eventually.of_forall fun x => ?_)
    by_cases hxK : x ∈ tsupport φ
    · simp [Set.indicator_of_mem hxK, Set.indicator_of_mem (hKU hxK)]
    · by_cases hxU : x ∈ M.H.core i
      · simp [Set.indicator_of_not_mem hxK, Set.indicator_of_mem hxU, hadj_supp j x hxU hxK]
      · simp [Set.indicator_of_not_mem hxK, Set.indicator_of_not_mem hxU]
  have hint_v : ∀ j : Fin M.H.dim,
      IntegrableOn (fun x => M.H.source v i j x * (linOp M c i).adjointTest b φ x j) (M.H.core i) volume := by
    intro j
    have hct : ContinuousOn (fun x => M.H.source v i j x * (linOp M c i).adjointTest b φ x j) (M.H.core i) :=
      (hv i j).2.mul (hadj_cont j)
    have hintK := (hct.mono hKU).integrableOn_compact' (μ := volume) hK hK.isClosed.measurableSet
    rw [← integrable_indicator_iff hU.measurableSet]
    rw [← integrable_indicator_iff hK.isClosed.measurableSet] at hintK
    refine hintK.congr (Eventually.of_forall fun x => ?_)
    by_cases hxK : x ∈ tsupport φ
    · simp [Set.indicator_of_mem hxK, Set.indicator_of_mem (hKU hxK)]
    · by_cases hxU : x ∈ M.H.core i
      · simp [Set.indicator_of_not_mem hxK, Set.indicator_of_mem hxU, hadj_supp j x hxU hxK]
      · simp [Set.indicator_of_not_mem hxK, Set.indicator_of_not_mem hxU]
  have hdef_lim : Tendsto (fun m => (linOp M c i).defect (M.H.core i)
      (fun y j => M.H.source (w m) i j y) (fun y j => M.H.target (linearizedDbar c (w m)) 0 i j y) b φ)
      atTop (𝓝 ((linOp M c i).defect (M.H.core i) (fun y j => M.H.source v i j y)
        (fun y j => M.H.target η 0 i j y) b φ)) := by
    unfold ChartFirstOrder.defect nodeDefectPairing
    have hsum_m : ∀ m, (∫ x in M.H.core i, ∑ j : Fin M.H.dim, M.H.source (w m) i j x * (linOp M c i).adjointTest b φ x j) =
        ∑ j : Fin M.H.dim, ∫ x in M.H.core i, M.H.source (w m) i j x * (linOp M c i).adjointTest b φ x j :=
      fun m => integral_finset_sum Finset.univ fun j _ => hint_m m j
    have hsum_v : (∫ x in M.H.core i, ∑ j : Fin M.H.dim, M.H.source v i j x * (linOp M c i).adjointTest b φ x j) =
        ∑ j : Fin M.H.dim, ∫ x in M.H.core i, M.H.source v i j x * (linOp M c i).adjointTest b φ x j :=
      integral_finset_sum Finset.univ fun j _ => hint_v j
    simp_rw [hsum_m, hsum_v]
    exact (tendsto_finset_sum Finset.univ fun j _ => hterm_u j).sub hterm_η
  exact tendsto_nhds_unique hdef_lim (by simp only [hweak_m]; exact tendsto_const_nhds)

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
