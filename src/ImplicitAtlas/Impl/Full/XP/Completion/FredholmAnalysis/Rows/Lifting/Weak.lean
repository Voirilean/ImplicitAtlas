import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Extension.Basic

/-! Pardon, arXiv:1309.2370v6, Appendix B.5, pp. 144–146: for a `C¹` section the distributional
equation of a first order operator with smooth coefficients is the pointwise equation. -/

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Lifting

open ImplicitAtlas.Full.EL MeasureTheory Set Filter Matrix
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
  (extClassical_weak extTest_fderiv extIntegrable_mul extFderiv_apply extLocInt_congr
    extUnique_of_pairing)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded (adjointTest_apply test_mul)
open scoped ENNReal Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem applySmooth_apply (D : ChartFirstOrder ι) (u : PlaneCoord → ι → ℝ) (x : PlaneCoord)
    (i : ι) : D.applySmooth u x i =
      (∑ d : Fin 2, ∑ j, D.A x d i j * fderiv ℝ u x (planeDir d) j) + ∑ j, D.B x i j * u x j := by
  simp only [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, Pi.add_apply,
    Finset.sum_apply]
  rfl

theorem continuousOn_applySmooth {U : Set PlaneCoord} (hU : IsOpen U) (D : ChartFirstOrder ι)
    (hD : D.SmoothEllipticOn U) {r : PlaneCoord → ι → ℝ}
    (hr : ∀ j, ContDiffOn ℝ 1 (fun x => r x j) U) : ContinuousOn (D.applySmooth r) U := by
  have hr' : ContDiffOn ℝ 1 r U := contDiffOn_pi.mpr hr
  have hdc : ∀ d j, ContinuousOn (fun x => fderiv ℝ r x (planeDir d) j) U := by
    intro d j
    have h : ContinuousOn (fun x => fderiv ℝ r x (planeDir d)) U :=
      (hr'.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
    exact continuousOn_pi.mp h j
  refine continuousOn_pi.mpr fun i => ?_
  have e : (fun x => D.applySmooth r x i) = fun x =>
      (∑ d : Fin 2, ∑ j, D.A x d i j * fderiv ℝ r x (planeDir d) j) + ∑ j, D.B x i j * r x j :=
    funext fun x => applySmooth_apply D r x i
  rw [e]
  exact (continuousOn_finset_sum _ fun d _ => continuousOn_finset_sum _ fun j _ =>
    ((hD.1 d i j 0).continuousOn).mul (hdc d j)).add (continuousOn_finset_sum _ fun j _ =>
      ((hD.2.1 i j 0).continuousOn).mul (hr j).continuousOn)

/-- A `C¹` section satisfies the weak equation with its classical image. -/
theorem weak_of_classical {U : Set PlaneCoord} (hU : IsOpen U) (D : ChartFirstOrder ι)
    (hD : D.SmoothEllipticOn U) {r s η : PlaneCoord → ι → ℝ}
    (hr : ∀ j, ContDiffOn ℝ 1 (fun x => r x j) U) (hs : s =ᵐ[volume.restrict U] r)
    (hη : η =ᵐ[volume.restrict U] D.applySmooth r) : D.WeakEquation U s η := by
  have hr' : ContDiffOn ℝ 1 r U := contDiffOn_pi.mpr hr
  have hrc : ContinuousOn r U := hr'.continuousOn
  have hAc : ∀ d i j, ContinuousOn (fun x => D.A x d i j) U := fun d i j =>
    (hD.1 d i j 0).continuousOn
  have hBc : ∀ i j, ContinuousOn (fun x => D.B x i j) U := fun i j => (hD.2.1 i j 0).continuousOn
  have hdc : ∀ d j, ContinuousOn (fun x => fderiv ℝ r x (planeDir d) j) U := by
    intro d j
    have h : ContinuousOn (fun x => fderiv ℝ r x (planeDir d)) U :=
      (hr'.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
    exact continuousOn_pi.mp h j
  refine ⟨extLocInt_congr (hrc.locallyIntegrableOn hU.measurableSet) hs.symm,
    extLocInt_congr ((continuousOn_applySmooth hU D hD hr).locallyIntegrableOn hU.measurableSet)
      hη.symm, fun b φ hφ => ?_⟩
  have hφ0 : Continuous φ := (hφ.1 0).continuous
  have hg : ∀ d j, IsChartTestFunction U (fun y => D.A y d b j * φ y) := fun d j =>
    test_mul hU (hD.1 d b j) hφ
  have iB : ∀ j, IntegrableOn (fun x => (D.B x b j * r x j) * φ x) U volume := fun j =>
    extIntegrable_mul (((hBc b j).mul (continuousOn_pi.mp hrc j)).locallyIntegrableOn
      hU.measurableSet) hφ0 hφ.2.1 hφ.2.2
  have iA : ∀ d j, IntegrableOn (fun x =>
      (D.A x d b j * fderiv ℝ r x (planeDir d) j) * φ x) U volume := fun d j =>
    extIntegrable_mul (((hAc d b j).mul (hdc d j)).locallyIntegrableOn hU.measurableSet)
      hφ0 hφ.2.1 hφ.2.2
  have iD : ∀ d j, IntegrableOn (fun x =>
      r x j * fderiv ℝ (fun y => D.A y d b j * φ y) x (planeDir d)) U volume := by
    intro d j
    have h := extTest_fderiv (hg d j) (planeDir d)
    exact extIntegrable_mul ((continuousOn_pi.mp hrc j).locallyIntegrableOn hU.measurableSet)
      (h.1 0).continuous h.2.1 h.2.2
  have ibp : ∀ d j, ∫ x in U, r x j * fderiv ℝ (fun y => D.A y d b j * φ y) x (planeDir d) =
      -∫ x in U, (D.A x d b j * fderiv ℝ r x (planeDir d) j) * φ x := by
    intro d j
    have h := (extClassical_weak (v := planeDir d) hU (hr j)).2.2 _ (hg d j)
    rw [h]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    rw [extFderiv_apply ((hr'.contDiffAt (hU.mem_nhds hx)).differentiableAt le_rfl)]
    ring
  have L : ∫ x in U, ∑ j, s x j * D.adjointTest b φ x j =
      ∑ j, ((∫ x in U, (D.B x b j * r x j) * φ x) +
        ∑ d : Fin 2, ∫ x in U, (D.A x d b j * fderiv ℝ r x (planeDir d) j) * φ x) := by
    have e1 : ∫ x in U, ∑ j, s x j * D.adjointTest b φ x j =
        ∫ x in U, ∑ j, ((D.B x b j * r x j) * φ x -
          ∑ d : Fin 2, r x j * fderiv ℝ (fun y => D.A y d b j * φ y) x (planeDir d)) := by
      refine integral_congr_ae ?_
      filter_upwards [hs] with x hx
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hx, adjointTest_apply D b j, mul_sub, Finset.mul_sum]
      ring
    have iS : ∀ j, IntegrableOn (fun x => ∑ d : Fin 2, r x j *
        fderiv ℝ (fun y => D.A y d b j * φ y) x (planeDir d)) U volume := fun j =>
      integrable_finset_sum _ fun d _ => iD d j
    rw [e1, integral_finset_sum (Finset.univ : Finset ι)
      (f := fun j x => (D.B x b j * r x j) * φ x -
        ∑ d : Fin 2, r x j * fderiv ℝ (fun y => D.A y d b j * φ y) x (planeDir d))
      fun j _ => (iB j).sub (iS j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_sub (iB j) (iS j), integral_finset_sum (Finset.univ : Finset (Fin 2))
      (f := fun d x => r x j * fderiv ℝ (fun y => D.A y d b j * φ y) x (planeDir d))
      fun d _ => iD d j]
    simp only [ibp, Finset.sum_neg_distrib, sub_neg_eq_add]
  have R : ∫ x in U, η x b * φ x =
      ∑ j, ((∫ x in U, (D.B x b j * r x j) * φ x) +
        ∑ d : Fin 2, ∫ x in U, (D.A x d b j * fderiv ℝ r x (planeDir d) j) * φ x) := by
    have e1 : ∫ x in U, η x b * φ x =
        ∫ x in U, ∑ j, ((D.B x b j * r x j) * φ x +
          ∑ d : Fin 2, (D.A x d b j * fderiv ℝ r x (planeDir d) j) * φ x) := by
      refine integral_congr_ae ?_
      filter_upwards [hη] with x hx
      rw [hx, applySmooth_apply, Finset.sum_add_distrib, add_mul, Finset.sum_comm,
        Finset.sum_mul, Finset.sum_mul, add_comm]
      congr 1
      exact Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
    have iS : ∀ j, IntegrableOn (fun x => ∑ d : Fin 2,
        (D.A x d b j * fderiv ℝ r x (planeDir d) j) * φ x) U volume := fun j =>
      integrable_finset_sum _ fun d _ => iA d j
    rw [e1, integral_finset_sum (Finset.univ : Finset ι)
      (f := fun j x => (D.B x b j * r x j) * φ x +
        ∑ d : Fin 2, (D.A x d b j * fderiv ℝ r x (planeDir d) j) * φ x)
      fun j _ => (iB j).add (iS j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_add (iB j) (iS j), integral_finset_sum (Finset.univ : Finset (Fin 2))
      (f := fun d x => (D.A x d b j * fderiv ℝ r x (planeDir d) j) * φ x)
      fun d _ => iA d j]
  unfold ChartFirstOrder.defect nodeDefectPairing
  rw [L, R, sub_self]

/-- A weak equation for a `C¹` section is the pointwise equation almost everywhere. -/
theorem classical_of_weak {U : Set PlaneCoord} (hU : IsOpen U) (D : ChartFirstOrder ι)
    (hD : D.SmoothEllipticOn U) {r s η : PlaneCoord → ι → ℝ}
    (hr : ∀ j, ContDiffOn ℝ 1 (fun x => r x j) U) (hs : s =ᵐ[volume.restrict U] r)
    (h : D.WeakEquation U s η) : η =ᵐ[volume.restrict U] D.applySmooth r := by
  have h' := weak_of_classical hU D hD hr hs (EventuallyEq.refl _ (D.applySmooth r))
  have comp : ∀ (f : PlaneCoord → ι → ℝ), LocallyIntegrableOn f U volume →
      ∀ b, LocallyIntegrableOn (fun x => f x b) U volume := by
    intro f hf b x hx
    obtain ⟨t, ht, hi⟩ := hf x hx
    exact ⟨t, ht, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) b).integrable_comp hi⟩
  have hb : ∀ b, (fun x => η x b) =ᵐ[volume.restrict U] fun x => D.applySmooth r x b := by
    intro b
    refine extUnique_of_pairing hU (comp η h.2.1 b) (comp _ h'.2.1 b) fun φ hφ => ?_
    have e1 := h.2.2 b φ hφ
    have e2 := h'.2.2 b φ hφ
    unfold ChartFirstOrder.defect nodeDefectPairing at e1 e2
    linarith
  have h2 : ∀ᵐ x ∂volume.restrict U, ∀ b, η x b = D.applySmooth r x b := ae_all_iff.mpr hb
  filter_upwards [h2] with x hx
  exact funext hx

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Lifting
