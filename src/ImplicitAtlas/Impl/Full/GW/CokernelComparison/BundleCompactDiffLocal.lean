import ImplicitAtlas.Impl.Full.GW.CokernelComparison.BundleCompactDiffWeak

/-!
# Compact difference between chart vertical linearization and nodal bundle operator

For any `M₆ : Model a 6 2` and `f₆ : Chart M₆` on a possibly nodal curve `a.domain.curve`,
proves that `Du - D_M` is bounded by the lower-order `W^{5,2}` norm and therefore compact,
establishing `fredholmCondition Du` via `CompactFredholm.Stability.compact_stable`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.HoloJet
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalPert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Ordinary

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

set_option maxHeartbeats 800000 in
/-- Global `W^{5,2}` bound on `Du - D_M` for any nodal curve `a.domain.curve`, adapting
`NhdsIndex.compact_diff_bound` to weak solutions on the nodal source space `M₆.U`. -/
theorem compact_diff_nodal_bound_chart (hatlas : atlas.Holomorphic)
    (M₆ : Model a 6 2) (f₆ : Chart M₆) {A : Type} [Fintype A]
    (B : CompactNormalizedBundle a.domain.curve.N A (Fin (Module.finrank ℝ V)))
    (e : ∀ (_ : A) (z : a.domain.curve.N),
      (Fin (Module.finrank ℝ V) → ℝ) ≃L[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)))
    (center : A → X) (basePt : A → a.domain.curve.N)
    (hchart : ∀ b : A, IsOpen (B.S.chart b).source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (B.S.chart b) (B.S.chart b).source ∧
      ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (B.S.chart b).symm (B.S.chart b).target)
    (hchart_holo : ∀ b : A,
      (∀ z ∈ (B.S.chart b).source, z ∈ (chartAt ℂ (basePt b)).source ∧
        B.S.chart b z = plane (chartAt ℂ (basePt b) z)) ∧
      (∀ y ∈ (B.S.chart b).target, plane.symm y ∈ (chartAt ℂ (basePt b)).target ∧
        (B.S.chart b).symm y = (chartAt ℂ (basePt b)).symm (plane.symm y))) :
    letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
    letI : FiniteDimensional ℝ V := J.ac.finite
    letI := M₆.un; letI := M₆.us; letI := M₆.yn; letI := M₆.ys
    (∀ b z, z ∈ (B.S.chart b).source →
      a.u (a.domain.curve.ν z) ∈ (chartAt V (center b)).source ∧
      ∀ v, e b z v = cc (V := V) (center b) (a.u (a.domain.curve.ν z))
        (a.u (a.domain.curve.ν z)) ((fr V).symm v)) →
    (∀ b z, z ∈ (B.S.chart b).source → ∀ v,
      e b z (Matrix.mulVec (B.J.J b (B.S.chart b z)) v) =
        J.ac.endo (a.u (a.domain.curve.ν z)) (e b z v)) →
    ∀ (RY : SobolevRealization B.S B.F 5 2 M₆.Y), RY.sec = targetSec M₆ B e →
    ∀ (D_M : M₆.U →L[ℝ] M₆.Y),
      (∀ (u : M₆.U) (b : A),
        (B.localOperator b).WeakEquation (B.S.core b) (sourceSec M₆ B e u b) (RY.sec (D_M u) b)) →
    ∀ b : A, ∃ C_b : ℝ, 0 ≤ C_b ∧ ∀ u : M₆.U,
      chartSobolevNormVec (B.S.core b) 5 2
        (RY.sec ((fderiv ℝ f₆.F f₆.center).comp (ContinuousLinearMap.inl ℝ M₆.U M₆.E) u - D_M u) b) ≤
        C_b * M₆.H.norm 5 2 (M₆.H.source (M₆.ξ u)) := by
  classical
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  letI : FiniteDimensional ℝ V := J.ac.finite
  letI := M₆.un; letI := M₆.us; letI := M₆.yn; letI := M₆.ys
  intro hframe hJ RY hRY D_M hD_M
  let H := M₆.H
  have hdim : H.dim = Module.finrank ℝ V := by
    have h1 : Module.finrank ℝ V = Module.finrank ℝ (Fin H.dim → ℝ) := H.frame.toLinearEquiv.finrank_eq
    simpa [Module.finrank_pi] using h1.symm
  let F_H : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
    H.frame.trans (LinearEquiv.piCongrLeft' ℝ (fun _ => ℝ) (finCongr hdim)).toContinuousLinearEquiv
  have hF_H : ∀ v j, F_H v j = H.frame v (finCongr hdim.symm j) := fun _ _ => rfl
  let uν : a.domain.curve.N → X := a.u ∘ a.domain.curve.ν
  have huν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ uν := a.smooth
  let Du : M₆.U →L[ℝ] M₆.Y := (fderiv ℝ f₆.F f₆.center).comp (ContinuousLinearMap.inl ℝ M₆.U M₆.E)
  choose C_vec hCvec_nn hvec_bd using fun ic : Fin H.count =>
    diffModelVec_sobolev_bound hatlas M₆ f₆ hdim ic
  intro b
  let ph := chartToPartialHomeomorph (B.S.chart b) (hchart b).1 (B.S.isOpen_target b)
    (hchart b).2.1.continuousOn (hchart b).2.2.continuousOn
  have hpt : ∀ x ∈ closure (B.S.core b),
      ∃ (ic : Fin H.count) (Ω Bv : Set PlaneCoord) (Φ : PlaneCoord → PlaneCoord)
        (MatD : PlaneCoord → Matrix (DiffIdx ι V) (DiffIdx ι V) ℝ),
        IsOpen Ω ∧ IsOpen Bv ∧ x ∈ Bv ∧ IsChartRelCompact Bv Ω ∧
        (∀ r : ℕ, ContDiffOn ℝ r Φ Ω) ∧ HasSmoothChartInverse Ω Φ ∧
        MapsTo Φ Ω (H.core ic) ∧
        (∀ r : ℕ, ContDiffOn ℝ r (fun y p q => MatD y p q) Ω) ∧
        ∀ (u : M₆.U) (p : DiffIdx ι V),
          (fun y => match p.1 with
            | none => RY.sec (Du u - D_M u) b y p.2
            | some _ => 0) =ᵐ[volume.restrict (Bv ∩ B.S.core b)]
            (fun y => (MatD y).mulVec (diffModelVec M₆ f₆ hdim ic u (Φ y)) p) := by
    intro x hx
    have hxt : x ∈ ph.target := (B.S.relCompact_core b).2 hx
    set z := ph.symm x
    obtain ⟨ic, hzs, hzc⟩ := H.covers z
    let tr := ph.symm.trans (H.coord ic)
    obtain ⟨V', hV'o, hV'mem, hV'sub, _⟩ :=
      exists_open_between_and_isCompact_closure isCompact_singleton (H.isOpen ic)
        (singleton_subset_iff.2 hzc)
    let S_u : Set a.domain.curve.N := uν ⁻¹' (chartAt V (H.center ic)).source
    have hz_Su : z ∈ S_u := by
      have h1 := H.fits ic (H.coord ic z) (subset_closure hzc)
      rwa [(H.coord ic).left_inv hzs] at h1
    let Ω : Set PlaneCoord := (tr.source ∩ tr ⁻¹' V') ∩ (ph.target ∩ ph.symm ⁻¹' S_u)
    have hΩo : IsOpen Ω :=
      (tr.continuousOn.isOpen_inter_preimage tr.open_source hV'o).inter
        (ph.symm.continuousOn.isOpen_inter_preimage ph.open_target
          ((chartAt V (H.center ic)).open_source.preimage huν.continuous))
    have hxΩ : x ∈ Ω := ⟨⟨⟨hxt, hzs⟩, hV'mem rfl⟩, ⟨hxt, hz_Su⟩⟩
    obtain ⟨Bv, hBvo, hBvx, hBvΩ, hBvc⟩ :=
      exists_open_between_and_isCompact_closure isCompact_singleton hΩo (singleton_subset_iff.2 hxΩ)
    obtain ⟨hΦsm, hΦinv⟩ := coord_change_smooth ph (H.coord ic) (hchart b).2.2 (H.smooth ic)
      (H.inv ic) (hchart b).2.1 hΩo (fun y hy => hy.1.1)
    obtain ⟨Mat, hMat_sm, hMat_eq⟩ := exists_frame_transition_matrix (Ω := Ω) uν huν
      (center b) (H.center ic) (fr V) F_H ph (hchart b).2.2 (fun y hy => hy.2.1)
      (fun y hy => (hframe b (ph.symm y) (ph.map_target hy.2.1)).1) (fun y hy => hy.2.2)
    have hΩ_core : ∀ y ∈ Ω, tr y ∈ H.core ic := fun y hy => hV'sub (subset_closure hy.1.2)
    have hΩ_fit : MapsTo tr Ω (coverFitSet H ic) := fun y hy =>
      ⟨(H.compact ic).2 (subset_closure (hΩ_core y hy)), H.fits ic (tr y) (subset_closure (hΩ_core y hy))⟩
    let MatD : PlaneCoord → Matrix (DiffIdx ι V) (DiffIdx ι V) ℝ :=
      fun y => Matrix.of (diffCoeffMat M₆ f₆ B b hdim ic tr Mat y)
    refine ⟨ic, Ω, Bv, tr, MatD, hΩo, hBvo, hBvx rfl, ⟨hBvc, hBvΩ⟩, hΦsm, hΦinv, hΩ_core,
      diffCoeffMat_smooth M₆ f₆ B b hdim ic tr Mat hΩo (fun y hy => hy.2.1) hΩ_fit hΦsm hMat_sm,
      fun u p => ?_⟩
    have hsrc_eq : ∀ y' ∈ Ω, sourceSec M₆ B e u b y' =
        (Mat y').mulVec (fun j => H.source (M₆.ξ u) ic (finCongr hdim.symm j) (tr y')) := by
      intro y' hy'
      have hz_b : (B.S.chart b).symm y' ∈ (B.S.chart b).source := (B.S.chart b).map_target hy'.2.1
      have hLHS := frame_symm_eq_fr_mfderiv (hframe b _ hz_b).1 (e b _) (hframe b _ hz_b).2
        (M₆.ξ u (a.domain.curve.ν (ph.symm y')))
      have hRHS : F_H (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center ic)) (uν (ph.symm y'))
            (M₆.ξ u (a.domain.curve.ν (ph.symm y')))) =
          fun j' => H.source (M₆.ξ u) ic (finCongr hdim.symm j') (tr y') := by
        ext j'
        have hgen : ∀ z', z' = ph.symm y' → F_H (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center ic))
            (uν (ph.symm y')) (M₆.ξ u (a.domain.curve.ν (ph.symm y')))) j' =
            H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center ic)) (a.u (a.domain.curve.ν z'))
              (M₆.ξ u (a.domain.curve.ν z'))) (finCongr hdim.symm j') := by
          intro z' hz'; subst hz'; rfl
        exact hgen _ ((H.coord ic).left_inv hy'.1.1.2)
      have hEq := hMat_eq y' hy' (M₆.ξ u (a.domain.curve.ν (ph.symm y')))
      exact hLHS.trans (hEq.trans (by rw [hRHS]))
    have hBv'_sub_Ω : Bv ∩ B.S.core b ⊆ Ω := Set.inter_subset_left.trans (subset_closure.trans hBvΩ)
    have hC1 : ∀ i : Fin (Module.finrank ℝ V),
        ContDiffOn ℝ 1 (fun y => sourceSec M₆ B e u b y i) (Bv ∩ B.S.core b) := fun i => by
      have h1 : ContDiffOn ℝ 1 (fun y => ∑ j : Fin (Module.finrank ℝ V),
          Mat y i j * H.source (M₆.ξ u) ic (finCongr hdim.symm j) (tr y)) Ω :=
        ContDiffOn.sum fun j _ =>
          (contDiffOn_pi.1 (contDiffOn_pi.1 (hMat_sm 1) i) j).mul
            ((contDiffOn_source_fitSet M₆ u ic (finCongr hdim.symm j)).comp (hΦsm 1) hΩ_fit)
      exact (h1.mono hBv'_sub_Ω).congr fun y hy => by
        simpa [Matrix.mulVec, dotProduct] using congrFun (hsrc_eq y (hBv'_sub_Ω hy)) i
    have hae_D : targetSec M₆ B e (D_M u) b =ᵐ[volume.restrict (Bv ∩ B.S.core b)]
        (B.localOperator b).applySmooth (sourceSec M₆ B e u b) := by
      have h := weakEq_eq_applySmooth_ae B b (hBvo.inter (B.S.isOpen_core b)) Set.inter_subset_right
        (sourceSec M₆ B e u b) (RY.sec (D_M u) b) (hD_M u b) hC1
      rwa [hRY] at h
    filter_upwards [ae_restrict_mem (hBvo.inter (B.S.isOpen_core b)).measurableSet, hae_D] with y hyB hyD
    rcases p with ⟨p1, p2⟩
    cases p1 with
    | some _ =>
      simp only [Matrix.mulVec, dotProduct, MatD, Matrix.of_apply, diffCoeffMat, zero_mul, Finset.sum_const_zero]
    | none =>
      have hyΩ : y ∈ Ω := hBv'_sub_Ω hyB
      have hRY_sub : RY.sec (Du u - D_M u) b y p2 =
          targetSec M₆ B e (Du u) b y p2 - targetSec M₆ B e (D_M u) b y p2 := by
        rw [hRY]; simp only [targetSec, map_sub, Pi.sub_apply]
      have htgt_eq := targetSec_eq_mulVec_tr M₆ B e center b ic hdim ph (fun _ => rfl) Ω hΩo
        (fun y' hy' => hy'.2.1) (fun y' hy' => hy'.1.1.2) hΦsm Mat (hframe b) hMat_eq (Du u) hyΩ
      rw [hRY_sub, congrFun hyD p2]
      exact local_diff_point_identity M₆ f₆ B e center basePt hframe hchart_holo hJ b ic hdim
        F_H hF_H hΩo (fun y' hy' => hy'.2.1) (fun y' hy' => hy'.1.1.2) hΩ_core
        Mat hMat_sm hMat_eq u hyΩ hsrc_eq htgt_eq
        (fun l_dir j i => (hvec_bd ic u).1 l_dir j i (tr y) (hΩ_core y hyΩ)) p2
  choose ic Ω Bv Φ MatD hΩo hBvo hBvx hBvΩ hΦsm hΦinv hmaps hMatD hag using
    fun x : closure (B.S.core b) => hpt x.1 x.2
  obtain ⟨t, ht⟩ := (B.S.relCompact_core b).1.elim_finite_subcover
    (fun x : closure (B.S.core b) => Bv x) hBvo (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hBvx ⟨x, hx⟩⟩)
  let Bv' : t → Set PlaneCoord := fun l => Bv l.1 ∩ B.S.core b
  have hBv'_rc : ∀ l : t, IsOpen (Bv' l) ∧ IsChartRelCompact (Bv' l) (Ω l.1) := fun l =>
    ⟨(hBvo l.1).inter (B.S.isOpen_core b),
     (hBvΩ l.1).1.of_isClosed_subset isClosed_closure (closure_mono Set.inter_subset_left),
     (closure_mono Set.inter_subset_left).trans (hBvΩ l.1).2⟩
  have hcov : B.S.core b ⊆ ⋃ l : t, Bv' l := fun y hy => by
    obtain ⟨x, hxt, hyB⟩ := Set.mem_iUnion₂.1 (ht (subset_closure hy))
    exact Set.mem_iUnion.2 ⟨⟨x, hxt⟩, hyB, hy⟩
  obtain ⟨C_gl, hCgl, hgl⟩ :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex.localPieces_sobolev
      5 (B.S.core b) (B.S.isOpen_core b)
    (fun l : t => Ω l.1) (fun l => hΩo l.1) (fun l : t => Φ l.1) (fun l => hΦsm l.1)
    (fun l => hΦinv l.1) (fun l : t => H.core (ic l.1)) (fun l => H.isOpen (ic l.1))
    (fun l => hmaps l.1) Bv' hBv'_rc (fun l : t => MatD l.1) (fun l => hMatD l.1) hcov
  refine ⟨C_gl * ∑ l : t, C_vec (ic l.1),
    mul_nonneg hCgl.le (Finset.sum_nonneg fun l _ => hCvec_nn (ic l.1)), fun u => ?_⟩
  let g_ext : PlaneCoord → DiffIdx ι V → ℝ := fun y p =>
    match p.1 with | none => RY.sec (Du u - D_M u) b y p.2 | some _ => 0
  have h1 := (hgl (fun l => diffModelVec M₆ f₆ hdim (ic l.1) u)
    (fun l => (hvec_bd (ic l.1) u).2.1) g_ext (fun l p => hag l.1 u p)).2
  have hsub : chartSobolevNormVec (B.S.core b) 5 2 (RY.sec (Du u - D_M u) b) ≤
      chartSobolevNormVec (B.S.core b) 5 2 g_ext := by
    let emb : Fin (Module.finrank ℝ V) ↪ DiffIdx ι V := ⟨fun p2 => (none, p2), fun _ _ h => by injection h⟩
    calc chartSobolevNormVec (B.S.core b) 5 2 (RY.sec (Du u - D_M u) b)
        = ∑ p ∈ Finset.univ.map emb, chartSobolevNorm (B.S.core b) 5 2 (fun y => g_ext y p) :=
          (Finset.sum_map Finset.univ emb (fun p => chartSobolevNorm (B.S.core b) 5 2 (fun y => g_ext y p))).symm
      _ ≤ ∑ p ∈ Finset.univ, chartSobolevNorm (B.S.core b) 5 2 (fun y => g_ext y p) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
  calc chartSobolevNormVec (B.S.core b) 5 2 (RY.sec (Du u - D_M u) b)
      ≤ C_gl * ∑ l : t, chartSobolevNormVec (H.core (ic l.1)) 5 2 (diffModelVec M₆ f₆ hdim (ic l.1) u) :=
        hsub.trans h1
    _ ≤ C_gl * ∑ l : t, C_vec (ic l.1) * M₆.H.norm 5 2 (M₆.H.source (M₆.ξ u)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => (hvec_bd (ic l.1) u).2.2) hCgl.le
    _ = (C_gl * ∑ l : t, C_vec (ic l.1)) * M₆.H.norm 5 2 (M₆.H.source (M₆.ξ u)) := by
        rw [← Finset.sum_mul, mul_assoc]

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
