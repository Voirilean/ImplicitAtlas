import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Compose.Fin.Basic

/-! # Jet regularity of the argument curves on the whole disc of radius `2` -/

noncomputable section

open MeasureTheory Filter Metric Set Topology
open scoped ContDiff BigOperators ENNReal
open ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyResidualDiff
open ImplicitAtlas.Full.GW.AtlasFamilyCoreCalculus
open ImplicitAtlas.Full.GW.AtlasFamilyCoreCompose
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Compose.Fin

namespace InnerCtx

variable {P E X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {q n k : ℕ}
  (ctx : InnerCtx P E X q n k)

private theorem contDiffOn_mkCLM {U : Set PlaneCoord} {f : PlaneCoord → Fin 2 → Vec n}
    (hf : ∀ e : Fin 2, ContDiffOn ℝ 1 (fun z => f z e) U) :
    ContDiffOn ℝ 1 (fun z => mkCLM (f z)) U := by
  have h : (fun z => mkCLM (f z)) =
      fun z => ∑ e : Fin 2, (EuclideanSpace.proj e).smulRight (f z e) := rfl
  rw [h]
  refine ContDiffOn.sum fun e _ => ?_
  let L : Vec n →L[ℝ] (PlaneCoord →L[ℝ] Vec n) :=
    ContinuousLinearMap.smulRightL ℝ PlaneCoord (Vec n) (EuclideanSpace.proj e)
  exact L.contDiff.contDiffOn.comp (hf e) (mapsTo_univ _ _)

private theorem fderiv_mkCLM {U : Set PlaneCoord} (hU : IsOpen U) {f : PlaneCoord → Fin 2 → Vec n}
    (hf : ∀ e : Fin 2, ContDiffOn ℝ 1 (fun z => f z e) U) (d : Fin 2) {z : PlaneCoord} (hz : z ∈ U) :
    fderiv ℝ (fun y => mkCLM (f y)) z (planeDir d) =
      mkCLM (fun e => fderiv ℝ (fun y => f y e) z (planeDir d)) := by
  have h1 : ∀ e : Fin 2, HasFDerivAt (fun y => (EuclideanSpace.proj e).smulRight (f y e))
      ((ContinuousLinearMap.smulRightL ℝ PlaneCoord (Vec n) (EuclideanSpace.proj e)).comp
        (fderiv ℝ (fun y => f y e) z)) z := fun e =>
    (ContinuousLinearMap.smulRightL ℝ PlaneCoord (Vec n) (EuclideanSpace.proj e)).hasFDerivAt.comp z
      (((hf e).contDiffAt (hU.mem_nhds hz)).differentiableAt le_rfl).hasFDerivAt
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun e _ => h1 e
  have hfd := congrArg (fun T => T (planeDir d)) hsum.fderiv
  simpa [mkCLM, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply] using hfd

theorem uJet_chartWeakDeriv2 (x : X) {w : List (Fin 2)} (hw : w.length ≤ k - 1) (d : Fin 2)
    (i : Fin n) :
    chartWeakDeriv (disk 2) (planeDir d) (fun z => ctx.uJet x w z i)
      (fun z => ctx.uJet x (d :: w) z i) := by
  have hdw : (d :: w).length ≤ k := by simp only [List.length_cons]; have := ctx.hk; omega
  obtain ⟨h, hh, hderiv⟩ := ctx.Ju_hasCovJet x (d :: w) hdw
  have heq_h : h =ᵐ[volume.restrict (disk 2)] ctx.Ju x w :=
    wordUnique (ctx.disk_isOpen 2) w hh (ctx.Ju_hasCovJet x w (by have := ctx.hk; omega))
  have hwk2 : chartWeakDeriv (disk 2) (planeDir d) (fun z => ctx.Ju x w z i)
      (fun z => ctx.Ju x (d :: w) z i) :=
    chartWeakDeriv_congr (heq_h.fun_comp (fun v => v i)) EventuallyEq.rfl
      ((chartWeakCovDeriv_zero_iff d _ _).1 hderiv i)
  exact chartWeakDeriv_congr
    ((ctx.uJet_ae_eq_Ju x (by have := ctx.hk; omega)).symm.fun_comp (fun v => v i))
    ((ctx.uJet_ae_eq_Ju x hdw).symm.fun_comp (fun v => v i)) hwk2

theorem jetArgReg2_dhArg (h : X) : JetArgReg (disk 2) k (ctx.dhArg h) := by
  refine ⟨fun w _ hw => ?_, fun w hw1 hw2 d => ?_⟩
  · have hcd_w : ContDiffOn ℝ 1 (ctx.uJet h w) (disk 2) := by
      have hle : w.length ≤ k - 2 := by have := ctx.hk; omega
      have h1 := (contDiffOn_and_eq_iterDerivVec (ctx.disk_isOpen 2) (ctx.hu_cd_k2 h) w hle).1
      have h2 : ContDiffOn ℝ 1 (iterDerivVec w (ctx.u h)) (disk 2) :=
        (h1.of_le (by have := ctx.hk; norm_cast; omega))
      exact h2.congr fun z _ => by simp only [uJet, hle, ↓reduceIte]
    have hcd_we : ∀ e : Fin 2, ContDiffOn ℝ 1 (ctx.uJet h (w ++ [e])) (disk 2) := fun e => by
      have hle : (w ++ [e]).length ≤ k - 2 := by have := ctx.hk; simp; omega
      have h1 := (contDiffOn_and_eq_iterDerivVec (ctx.disk_isOpen 2) (ctx.hu_cd_k2 h) (w ++ [e]) hle).1
      have h2 : ContDiffOn ℝ 1 (iterDerivVec (w ++ [e]) (ctx.u h)) (disk 2) :=
        (h1.of_le (by have := ctx.hk; simp; omega))
      exact h2.congr fun z _ => by simp only [uJet, hle, ↓reduceIte]
    refine ⟨contDiffOn_const.prod (contDiffOn_const.prod (contDiffOn_const.prod
      (contDiffOn_const.prod (hcd_w.prod (contDiffOn_mkCLM hcd_we))))), fun d z hz => ?_⟩
    have hdw_eq : fderiv ℝ (ctx.uJet h w) z (planeDir d) = ctx.uJet h (d :: w) z := by
      have hle1 : w.length ≤ k - 2 := by have := ctx.hk; omega
      have hle2 : (d :: w).length ≤ k - 2 := by have := ctx.hk; simp; omega
      have hev : ctx.uJet h w =ᶠ[𝓝 z] iterDerivVec w (ctx.u h) :=
        Eventually.of_forall fun y => by simp only [uJet, hle1, ↓reduceIte]
      rw [hev.fderiv_eq]; simp only [uJet, hle2, ↓reduceIte, iterDerivVec]
    have hdwe_eq : ∀ e : Fin 2, fderiv ℝ (ctx.uJet h (w ++ [e])) z (planeDir d) =
        ctx.uJet h ((d :: w) ++ [e]) z := fun e => by
      have hle1 : (w ++ [e]).length ≤ k - 2 := by have := ctx.hk; simp; omega
      have hle2 : ((d :: w) ++ [e]).length ≤ k - 2 := by have := ctx.hk; simp; omega
      have hev : ctx.uJet h (w ++ [e]) =ᶠ[𝓝 z] iterDerivVec (w ++ [e]) (ctx.u h) :=
        Eventually.of_forall fun y => by simp only [uJet, hle1, ↓reduceIte]
      rw [hev.fderiv_eq]; simp only [uJet, hle2, ↓reduceIte]; rw [List.cons_append]; rfl
    have h1 := ((hasFDerivAt_const (0 : P) z).prod
      ((hasFDerivAt_const (0 : PlaneCoord) z).prod ((hasFDerivAt_const (0 : E) z).prod
        ((hasFDerivAt_const (0 : Mark q) z).prod
          (((hcd_w.contDiffAt ((ctx.disk_isOpen 2).mem_nhds hz)).differentiableAt le_rfl).hasFDerivAt.prod
            (((contDiffOn_mkCLM hcd_we).contDiffAt ((ctx.disk_isOpen 2).mem_nhds hz)).differentiableAt le_rfl).hasFDerivAt))))).fderiv
    have happ := congrArg (fun L => L (planeDir d)) h1
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.zero_apply] at happ
    rw [fderiv_mkCLM (ctx.disk_isOpen 2) hcd_we d hz] at happ
    simpa [dhArg, injJet, hdw_eq, hdwe_eq] using happ
  · refine ⟨ctx.uJet h w, ctx.uJet h (d :: w),
      fun z e => ctx.uJet h (w ++ [e]) z, fun z e => ctx.uJet h ((d :: w) ++ [e]) z,
      fun _ _ => rfl, fun _ _ => rfl,
      fun i => ctx.uJet_chartWeakDeriv2 h (by have := ctx.hk; omega) d i,
      fun e i => ctx.uJet_chartWeakDeriv2 h (by simp; have := ctx.hk; omega) d i⟩

theorem jetArgReg2_dgArg (x : X) : JetArgReg (disk 2) k (ctx.dgArg x) := by
  have hdh := ctx.jetArgReg2_dhArg x
  refine ⟨fun w hwne hw => ?_, fun w hw1 hw2 d => ?_⟩
  · cases w with
    | nil => exact absurd rfl hwne
    | cons d₁ w' =>
      cases w' with
      | nil =>
        have hconst : ctx.dgArg x [d₁] = fun z => (0, planeDir d₁, 0, 0, 0, 0) + ctx.dhArg x [d₁] z := by
          funext z; simp [dgArg, dhArg, injJet]
        rw [hconst]
        have ⟨hcd, hfd⟩ := hdh.c1 [d₁] (by simp) hw
        refine ⟨contDiffOn_const.add hcd, fun d z hz => ?_⟩
        have h1 := ((hasFDerivAt_const ((0, planeDir d₁, 0, 0, 0, 0) : Args P E q n) z).add
          ((hcd.contDiffAt ((ctx.disk_isOpen 2).mem_nhds hz)).differentiableAt le_rfl).hasFDerivAt).fderiv
        have happ := congrArg (fun L => L (planeDir d)) h1
        simpa [dgArg, dhArg, hfd d z hz] using happ
      | cons d₂ w'' =>
        have heq1 : ctx.dgArg x (d₁ :: d₂ :: w'') = ctx.dhArg x (d₁ :: d₂ :: w'') := rfl
        have heq2 : ∀ d, ctx.dgArg x (d :: d₁ :: d₂ :: w'') = ctx.dhArg x (d :: d₁ :: d₂ :: w'') :=
          fun _ => rfl
        rw [heq1]
        simpa [heq2] using hdh.c1 (d₁ :: d₂ :: w'') (by simp) hw
  · have hlen2 : 2 ≤ w.length := by have := ctx.hk; omega
    have heq1 : ctx.dgArg x w = ctx.dhArg x w := by
      cases w with
      | nil => simp at hlen2
      | cons d₁ w' =>
        cases w' with
        | nil => simp at hlen2
        | cons d₂ w'' => rfl
    have heq2 : ctx.dgArg x (d :: w) = ctx.dhArg x (d :: w) := by
      cases w with
      | nil => simp at hlen2
      | cons d₁ w' => rfl
    rw [heq1, heq2]
    exact hdh.weak w hw1 hw2 d
end InnerCtx

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Compose.Fin
