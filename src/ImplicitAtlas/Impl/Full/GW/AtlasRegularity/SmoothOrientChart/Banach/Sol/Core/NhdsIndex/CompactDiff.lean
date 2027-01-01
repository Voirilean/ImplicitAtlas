import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex.CompactDiffLocal
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.LinearizedPert
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Ordinary.Basic

/-!
Global `W^{k-1,2}` estimate and compactness of `D_u - D`, where
`D_u = (fderiv ℝ f.F f.center).comp (ContinuousLinearMap.inl ℝ M.U M.E)` is the vertical
linearization of the chart map and `D` is the normalized Cauchy–Riemann operator on `B`.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Manifold ContDiff BigOperators
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.HoloJet
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalPert
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Ordinary

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex

set_option maxHeartbeats 800000

/-- Order monotonicity for `IsChartSobolev`: a `W^{m₂, p}` function is also `W^{m₁, p}` for
`m₁ ≤ m₂`. -/
theorem isChartSobolev_of_le {U : Set PlaneCoord} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {p : ℝ≥0∞} {g : PlaneCoord → ℝ} (hg : IsChartSobolev U m₂ p g) :
    IsChartSobolev U m₁ p g := by
  obtain ⟨G, hG⟩ := hg
  refine ⟨G, fun ab hab => hG ab ?_⟩
  simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
  exact ⟨⟨lt_of_lt_of_le hab.1.1 (Nat.add_le_add_right hm 1),
          lt_of_lt_of_le hab.1.2 (Nat.add_le_add_right hm 1)⟩,
         le_trans hab.2 hm⟩

section CompactDiff

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X]
  {W : ClosedSymplectic V X} {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- Uniform `W^{k-1,2}(M.H.core ic)` bound on `diffModelVec M f hdim ic u` and pointwise
differentiability of `pertComp` at `0`. -/
theorem diffModelVec_sobolev_bound {k : ℕ} (hatlas : atlas.Holomorphic)
    (M : Model a k 2) (f : Chart M) (hdim : M.H.dim = Module.finrank ℝ V) (ic : Fin M.H.count) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : M.U,
      (∀ (l_dir : Fin 2) (j : Fin M.H.dim) (i : ι) (y : PlaneCoord),
        y ∈ M.H.core ic →
          DifferentiableAt ℝ
            (fun s : ℝ => pertComp f.toCoordinates f.φ i (a.param i) l_dir ic j (s • u) y) 0) ∧
      IsChartSobolevVec (M.H.core ic) (k - 1) 2 (diffModelVec M f hdim ic u) ∧
      chartSobolevNormVec (M.H.core ic) (k - 1) 2 (diffModelVec M f hdim ic u) ≤
        C * M.H.norm (k - 1) 2 (M.H.source (M.ξ u)) := by
  classical
  have hpert : ∀ (i : ι) (l_dir : Fin 2) (j : Fin M.H.dim),
      ∃ C_p : ℝ, 0 ≤ C_p ∧ ∀ u : M.U,
        (∀ y ∈ M.H.core ic,
          DifferentiableAt ℝ
            (fun s : ℝ => pertComp f.toCoordinates f.φ i (a.param i) l_dir ic j (s • u) y) 0) ∧
        IsChartSobolev (M.H.core ic) (k - 1) 2
          (fun y => deriv (fun s : ℝ =>
            pertComp f.toCoordinates f.φ i (a.param i) l_dir ic j (s • u) y) 0) ∧
        chartSobolevNorm (M.H.core ic) (k - 1) 2
          (fun y => deriv (fun s : ℝ =>
            pertComp f.toCoordinates f.φ i (a.param i) l_dir ic j (s • u) y) 0) ≤
          C_p * M.H.norm (k - 1) 2 (M.H.source (M.ξ u)) := by
    intro i l_dir j
    obtain ⟨C_p, hCp, hbd⟩ := exists_linearized_pertComp_bound hatlas M f.toCoordinates
      f.isOpen f.zero_mem f.extendsMap i (a.param i) l_dir ic j
    refine ⟨C_p, hCp, fun u => ?_⟩
    have h1 := hbd u
    rw [ofReal_two] at h1
    exact h1
  choose C_p hCp hbd_p using hpert
  let C_q : DiffIdx ι V → ℝ := fun q =>
    match q.1 with
    | none => 1
    | some (i, l_dir) => C_p i l_dir (finCongr hdim.symm q.2)
  have hCq_nn : ∀ q, 0 ≤ C_q q := fun q => by
    cases hq : q.1 with
    | none => simp [C_q, hq]
    | some il => simp [C_q, hq]; exact hCp il.1 il.2 _
  refine ⟨∑ q : DiffIdx ι V, C_q q, Finset.sum_nonneg fun q _ => hCq_nn q, fun u => ?_⟩
  refine ⟨fun l_dir j i y hy => (hbd_p i l_dir j u).1 y hy, fun q => ?_, ?_⟩
  · rcases q with ⟨q1, q2⟩
    cases q1 with
    | none =>
      have hsrc : IsChartSobolev (M.H.core ic) k 2
          (M.H.source (M.ξ u) ic (finCongr hdim.symm q2)) := by
        have h1 := ((M.source (M.ξ u)).1 ⟨u, rfl⟩ ic (finCongr hdim.symm q2)).1
        rwa [ofReal_two] at h1
      exact isChartSobolev_of_le (Nat.sub_le k 1) hsrc
    | some il =>
      exact (hbd_p il.1 il.2 (finCongr hdim.symm q2) u).2.1
  · calc chartSobolevNormVec (M.H.core ic) (k - 1) 2 (diffModelVec M f hdim ic u)
        = ∑ q : DiffIdx ι V,
            chartSobolevNorm (M.H.core ic) (k - 1) 2 (fun y => diffModelVec M f hdim ic u y q) := rfl
      _ ≤ ∑ q : DiffIdx ι V, C_q q * M.H.norm (k - 1) 2 (M.H.source (M.ξ u)) := by
          refine Finset.sum_le_sum fun q _ => ?_
          rcases q with ⟨q1, q2⟩
          cases q1 with
          | none =>
            simp only [C_q, diffModelVec, one_mul, Cover.norm, ofReal_two]
            have h1 : chartSobolevNorm (M.H.core ic) (k - 1) 2
                (M.H.source (M.ξ u) ic (finCongr hdim.symm q2)) ≤
                ∑ j' : Fin M.H.dim,
                  chartSobolevNorm (M.H.core ic) (k - 1) 2 (M.H.source (M.ξ u) ic j') :=
              Finset.single_le_sum
                (f := fun j' => chartSobolevNorm (M.H.core ic) (k - 1) 2 (M.H.source (M.ξ u) ic j'))
                (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ _)
            exact h1.trans (Finset.single_le_sum
              (f := fun ic' => ∑ j' : Fin M.H.dim,
                chartSobolevNorm (M.H.core ic') (k - 1) 2 (M.H.source (M.ξ u) ic' j'))
              (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ ic))
          | some il =>
            exact (hbd_p il.1 il.2 (finCongr hdim.symm q2) u).2.2
      _ = (∑ q : DiffIdx ι V, C_q q) * M.H.norm (k - 1) 2 (M.H.source (M.ξ u)) :=
          (Finset.sum_mul _ _ _).symm

/-- Global `W^{k-1,2}` bound on the difference `D_u - D`:
`‖(fderiv ℝ f.F f.center) (u, 0) - D u‖ ≤ C * M.H.norm (k - 1) 2 (M.H.source (M.ξ u))`. -/
theorem compact_diff_bound {k : ℕ} (hatlas : atlas.Holomorphic)
    (M : Model a k 2) (f : Chart M) {A : Type} [Fintype A]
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
        (B.S.chart b).symm y = (chartAt ℂ (basePt b)).symm (plane.symm y)))
    (hframe : ∀ b z, z ∈ (B.S.chart b).source →
      a.u (a.domain.curve.ν z) ∈ (chartAt V (center b)).source ∧
      ∀ v, e b z v = cc (V := V) (center b) (a.u (a.domain.curve.ν z))
        (a.u (a.domain.curve.ν z)) ((fr V).symm v))
    (hJ : ∀ b z, z ∈ (B.S.chart b).source → ∀ v,
      e b z (Matrix.mulVec (B.J.J b (B.S.chart b z)) v) =
        J.ac.endo (a.u (a.domain.curve.ν z)) (e b z v))
    (RW : SobolevRealization B.S B.T k 2 M.U) (hRW : RW.sec = sourceSec M B e)
    (RY : SobolevRealization B.S B.F (k - 1) 2 M.Y) (hRY : RY.sec = targetSec M B e)
    (D : M.U →L[ℝ] M.Y) (hD : ActsAsOperator B k RW RY D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : M.U,
      ‖(fderiv ℝ f.F f.center).comp (ContinuousLinearMap.inl ℝ M.U M.E) u - D u‖ ≤
        C * M.H.norm (k - 1) 2 (M.H.source (M.ξ u)) := by
  classical
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  let H := M.H
  have hdim : H.dim = Module.finrank ℝ V := by
    have h1 : Module.finrank ℝ V = Module.finrank ℝ (Fin H.dim → ℝ) :=
      H.frame.toLinearEquiv.finrank_eq
    simpa [Module.finrank_pi] using h1.symm
  let F_H : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
    H.frame.trans (LinearEquiv.piCongrLeft' ℝ (fun _ => ℝ) (finCongr hdim)).toContinuousLinearEquiv
  have hF_H : ∀ v j, F_H v j = H.frame v (finCongr hdim.symm j) := fun v j => rfl
  let uν : a.domain.curve.N → X := a.u ∘ a.domain.curve.ν
  have huν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ uν := a.smooth
  let Du : M.U →L[ℝ] M.Y := (fderiv ℝ f.F f.center).comp (ContinuousLinearMap.inl ℝ M.U M.E)
  choose C_vec hCvec_nn hvec_bd using fun ic : Fin H.count =>
    diffModelVec_sobolev_bound hatlas M f hdim ic
  have hchart_b : ∀ b : A, ∃ C_b : ℝ, 0 ≤ C_b ∧ ∀ u : M.U,
      chartSobolevNormVec (B.S.core b) (k - 1) 2 (RY.sec (Du u - D u) b) ≤
        C_b * M.H.norm (k - 1) 2 (M.H.source (M.ξ u)) := by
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
          ∀ (u : M.U) (p : DiffIdx ι V),
            (fun y => match p.1 with
              | none => RY.sec (Du u - D u) b y p.2
              | some _ => 0) =ᵐ[volume.restrict (Bv ∩ B.S.core b)]
              (fun y => (MatD y).mulVec (diffModelVec M f hdim ic u (Φ y)) p) := by
      intro x hx
      have hxt : x ∈ ph.target := (B.S.relCompact_core b).2 hx
      set z := ph.symm x
      obtain ⟨ic, hzs, hzc⟩ := H.covers z
      let tr := ph.symm.trans (H.coord ic)
      have hxtr : x ∈ tr.source := ⟨hxt, hzs⟩
      obtain ⟨V', hV'o, hV'mem, hV'sub, _⟩ :=
        exists_open_between_and_isCompact_closure isCompact_singleton (H.isOpen ic)
          (singleton_subset_iff.2 hzc)
      let S_u : Set a.domain.curve.N := uν ⁻¹' (chartAt V (H.center ic)).source
      have hSu_o : IsOpen S_u := (chartAt V (H.center ic)).open_source.preimage huν.continuous
      have hz_Su : z ∈ S_u := by
        have h1 := H.fits ic (H.coord ic z) (subset_closure hzc)
        rwa [(H.coord ic).left_inv hzs] at h1
      let Ω : Set PlaneCoord := (tr.source ∩ tr ⁻¹' V') ∩ (ph.target ∩ ph.symm ⁻¹' S_u)
      have hΩo : IsOpen Ω :=
        (tr.continuousOn.isOpen_inter_preimage tr.open_source hV'o).inter
          (ph.symm.continuousOn.isOpen_inter_preimage ph.open_target hSu_o)
      have hxΩ : x ∈ Ω := ⟨⟨hxtr, hV'mem rfl⟩, ⟨hxt, hz_Su⟩⟩
      obtain ⟨Bv, hBvo, hBvx, hBvΩ, hBvc⟩ :=
        exists_open_between_and_isCompact_closure isCompact_singleton hΩo
          (singleton_subset_iff.2 hxΩ)
      obtain ⟨hΦsm, hΦinv⟩ := coord_change_smooth ph (H.coord ic) (hchart b).2.2 (H.smooth ic)
        (H.inv ic) (hchart b).2.1 hΩo (fun y hy => hy.1.1)
      obtain ⟨Mat, hMat_sm, hMat_eq⟩ := exists_frame_transition_matrix (Ω := Ω) uν huν
        (center b) (H.center ic) (fr V) F_H ph (hchart b).2.2 (fun y hy => hy.2.1)
        (fun y hy => (hframe b (ph.symm y) (ph.map_target hy.2.1)).1) (fun y hy => hy.2.2)
      have hΩ_core : ∀ y ∈ Ω, tr y ∈ H.core ic := fun y hy => hV'sub (subset_closure hy.1.2)
      have hΩ_fit : MapsTo tr Ω (coverFitSet H ic) := fun y hy =>
        ⟨(H.compact ic).2 (subset_closure (hΩ_core y hy)),
         H.fits ic (tr y) (subset_closure (hΩ_core y hy))⟩
      let MatD : PlaneCoord → Matrix (DiffIdx ι V) (DiffIdx ι V) ℝ :=
        fun y => Matrix.of (diffCoeffMat M f B b hdim ic tr Mat y)
      have hMatD_sm : ∀ r : ℕ, ContDiffOn ℝ r (fun y p q => MatD y p q) Ω :=
        diffCoeffMat_smooth M f B b hdim ic tr Mat hΩo (fun y hy => hy.2.1) hΩ_fit hΦsm hMat_sm
      refine ⟨ic, Ω, Bv, tr, MatD, hΩo, hBvo, hBvx rfl, ⟨hBvc, hBvΩ⟩, hΦsm, hΦinv,
        hΩ_core, hMatD_sm, fun u p => ?_⟩
      -- Pointwise `sourceSec` identity on `Ω`
      have hsrc_eq : ∀ y' ∈ Ω, sourceSec M B e u b y' =
          (Mat y').mulVec (fun j => H.source (M.ξ u) ic (finCongr hdim.symm j) (tr y')) := by
        intro y' hy'
        have hz_b : (B.S.chart b).symm y' ∈ (B.S.chart b).source := (B.S.chart b).map_target hy'.2.1
        have htr_inv : (H.coord ic).symm (tr y') = (B.S.chart b).symm y' :=
          (H.coord ic).left_inv hy'.1.1.2
        have hLHS : sourceSec M B e u b y' =
            fr V (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (center b)) (uν (ph.symm y'))
              (M.ξ u (a.domain.curve.ν (ph.symm y')))) :=
          frame_symm_eq_fr_mfderiv (hframe b _ hz_b).1 (e b _) (hframe b _ hz_b).2 _
        have hRHS : F_H (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center ic)) (uν (ph.symm y'))
              (M.ξ u (a.domain.curve.ν (ph.symm y')))) =
            fun j' => H.source (M.ξ u) ic (finCongr hdim.symm j') (tr y') := by
          ext j'
          have hgen : ∀ z' : a.domain.curve.N, z' = ph.symm y' →
              F_H (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center ic)) (uν (ph.symm y'))
                (M.ξ u (a.domain.curve.ν (ph.symm y')))) j' =
              H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center ic)) (a.u (a.domain.curve.ν z'))
                (M.ξ u (a.domain.curve.ν z'))) (finCongr hdim.symm j') := by
            intro z' hz'; subst hz'; rfl
          exact hgen _ htr_inv
        have hEq := hMat_eq y' hy' (M.ξ u (a.domain.curve.ν (ph.symm y')))
        rw [← hLHS, hRHS] at hEq
        exact hEq
      -- `C^1` regularity of `RW.sec u b` on `Bv ∩ B.S.core b ⊆ Ω`
      have hBv'_sub_Ω : Bv ∩ B.S.core b ⊆ Ω :=
        Set.inter_subset_left.trans (subset_closure.trans hBvΩ)
      have hC1 : ∀ i : Fin (Module.finrank ℝ V),
          ContDiffOn ℝ 1 (fun y => RW.sec u b y i) (Bv ∩ B.S.core b) := by
        intro i
        rw [hRW]
        have h1 : ContDiffOn ℝ 1 (fun y => ∑ j : Fin (Module.finrank ℝ V),
            Mat y i j * H.source (M.ξ u) ic (finCongr hdim.symm j) (tr y)) Ω :=
          ContDiffOn.sum fun j _ =>
            (contDiffOn_pi.1 (contDiffOn_pi.1 (hMat_sm 1) i) j).mul
              ((contDiffOn_source_fitSet M u ic (finCongr hdim.symm j)).comp (hΦsm 1) hΩ_fit)
        exact (h1.mono hBv'_sub_Ω).congr fun y hy => by
          simpa [Matrix.mulVec, dotProduct] using congrFun (hsrc_eq y (hBv'_sub_Ω hy)) i
      have hae_D : targetSec M B e (D u) b =ᵐ[volume.restrict (Bv ∩ B.S.core b)]
          (B.localOperator b).applySmooth (sourceSec M B e u b) := by
        have h := actsAsOperator_eq_applySmooth_ae B hD u b (hBvo.inter (B.S.isOpen_core b))
          Set.inter_subset_right hC1
        rwa [hRY, hRW] at h
      filter_upwards [ae_restrict_mem (hBvo.inter (B.S.isOpen_core b)).measurableSet, hae_D]
        with y hyB hyD
      rcases p with ⟨p1, p2⟩
      cases p1 with
      | some _ =>
        simp only [Matrix.mulVec, dotProduct, MatD, Matrix.of_apply, diffCoeffMat, zero_mul,
          Finset.sum_const_zero]
      | none =>
        have hyΩ : y ∈ Ω := hBv'_sub_Ω hyB
        have hz_b : (B.S.chart b).symm y ∈ (B.S.chart b).source := (B.S.chart b).map_target hyΩ.2.1
        have htr_inv : (H.coord ic).symm (tr y) = (B.S.chart b).symm y :=
          (H.coord ic).left_inv hyΩ.1.1.2
        have hRY_sub : RY.sec (Du u - D u) b y p2 =
            targetSec M B e (Du u) b y p2 - targetSec M B e (D u) b y p2 := by
          rw [hRY]
          simp only [targetSec, map_sub, Pi.sub_apply]
        -- Pointwise `targetSec` identity at `y`
        have htgt_eq : targetSec M B e (Du u) b y =
            (Mat y).mulVec (fun j => ∑ l_dir : Fin 2,
              fderiv ℝ tr y (planeDir 0) l_dir *
                H.target (M.η (Du u)) l_dir ic (finCongr hdim.symm j) (tr y)) := by
          have hd0_tr : chartD0 B b y =
              ∑ l_dir : Fin 2, (fderiv ℝ tr y (planeDir 0) l_dir) •
                mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord ic).symm (tr y) (planeDir l_dir) := by
            have hev : (B.S.chart b).symm =ᶠ[𝓝 y] (H.coord ic).symm ∘ tr :=
              Filter.eventually_of_mem (hΩo.mem_nhds hyΩ) fun y' hy' =>
                ((H.coord ic).left_inv hy'.1.1.2).symm
            have hmd_tr : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) tr y :=
              ((hΦsm 1).contDiffAt (hΩo.mem_nhds hyΩ) |>.differentiableAt (by simp)).mdifferentiableAt
            have hmd_inv : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord ic).symm (tr y) :=
              ((H.inv ic).contMDiffAt ((H.coord ic).open_target.mem_nhds
                ((H.coord ic).map_source hyΩ.1.1.2))).mdifferentiableAt (by simp)
            have hcomp : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (B.S.chart b).symm y =
                (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord ic).symm (tr y)).comp
                  (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) tr y) := by
              rw [hev.mfderiv_eq]
              exact mfderiv_comp y hmd_inv hmd_tr
            have hmf_tr : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) tr y = fderiv ℝ tr y :=
              mfderiv_eq_fderiv
            have hexp : fderiv ℝ tr y (planeDir 0) =
                ∑ l_dir : Fin 2, (fderiv ℝ tr y (planeDir 0) l_dir) • planeDir l_dir := by
              ext m; fin_cases m <;> simp [Fin.sum_univ_two, planeDir]
            calc chartD0 B b y
                = mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord ic).symm (tr y)
                    (fderiv ℝ tr y (planeDir 0)) := by
                  simp only [chartD0, hcomp, hmf_tr]; rfl
              _ = mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord ic).symm (tr y)
                    (∑ l_dir : Fin 2, (fderiv ℝ tr y (planeDir 0) l_dir) • planeDir l_dir) := by
                  conv_lhs => rw [hexp]
              _ = ∑ l_dir : Fin 2, (fderiv ℝ tr y (planeDir 0) l_dir) •
                    mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord ic).symm (tr y) (planeDir l_dir) := by
                  simp only [map_sum, _root_.map_smul]
          obtain ⟨L, hL⟩ := (((M.target (M.η (Du u))).1 ⟨Du u, rfl⟩).1 ((B.S.chart b).symm y)).1
          have hLHS : targetSec M B e (Du u) b y =
              fr V (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (center b)) (uν (ph.symm y))
                (M.η (Du u) (ph.symm y) (chartD0 B b y))) :=
            frame_symm_eq_fr_mfderiv (hframe b _ hz_b).1 (e b _) (hframe b _ hz_b).2 _
          have hRHS : F_H (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center ic)) (uν (ph.symm y))
                (M.η (Du u) (ph.symm y) (chartD0 B b y))) =
              fun j => ∑ l_dir : Fin 2, fderiv ℝ tr y (planeDir 0) l_dir *
                H.target (M.η (Du u)) l_dir ic (finCongr hdim.symm j) (tr y) := by
            rw [hd0_tr]
            change F_H (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center ic)) (uν (ph.symm y))
              (M.η (Du u) ((B.S.chart b).symm y) _)) = _
            rw [hL, map_sum]
            simp only [_root_.map_smul, map_sum]
            ext j
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            refine Finset.sum_congr rfl fun l_dir _ => ?_
            congr 1
            have hgen : ∀ z' : a.domain.curve.N, z' = (B.S.chart b).symm y →
                F_H (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center ic)) (uν (ph.symm y))
                  (L (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord ic).symm (tr y) (planeDir l_dir)))) j =
                H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center ic)) (a.u (a.domain.curve.ν z'))
                  (M.η (Du u) z' (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord ic).symm (tr y)
                    (planeDir l_dir)))) (finCongr hdim.symm j) := by
              intro z' hz'; subst hz'; rw [hL]; rfl
            exact hgen _ htr_inv
          have hEq := hMat_eq y hyΩ (M.η (Du u) (ph.symm y) (chartD0 B b y))
          rw [← hLHS, hRHS] at hEq
          exact hEq
        rw [hRY_sub, congrFun hyD p2]
        exact local_diff_point_identity M f B e center basePt hframe hchart_holo hJ b ic hdim
          F_H hF_H hΩo (fun y' hy' => hy'.2.1) (fun y' hy' => hy'.1.1.2) hΩ_core
          Mat hMat_sm hMat_eq u hyΩ hsrc_eq htgt_eq
          (fun l_dir j i => (hvec_bd ic u).1 l_dir j i (tr y) (hΩ_core y hyΩ)) p2
    choose ic Ω Bv Φ MatD hΩo hBvo hBvx hBvΩ hΦsm hΦinv hmaps hMatD hag using
      fun x : closure (B.S.core b) => hpt x.1 x.2
    obtain ⟨t, ht⟩ := (B.S.relCompact_core b).1.elim_finite_subcover
      (fun x : closure (B.S.core b) => Bv x) hBvo
      (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hBvx ⟨x, hx⟩⟩)
    let Bv' : t → Set PlaneCoord := fun l => Bv l.1 ∩ B.S.core b
    have hBv'_rc : ∀ l : t, IsOpen (Bv' l) ∧ IsChartRelCompact (Bv' l) (Ω l.1) := fun l =>
      ⟨(hBvo l.1).inter (B.S.isOpen_core b),
       (hBvΩ l.1).1.of_isClosed_subset isClosed_closure (closure_mono Set.inter_subset_left),
       (closure_mono Set.inter_subset_left).trans (hBvΩ l.1).2⟩
    have hcov : B.S.core b ⊆ ⋃ l : t, Bv' l := fun y hy => by
      obtain ⟨x, hxt, hyB⟩ := Set.mem_iUnion₂.1 (ht (subset_closure hy))
      exact Set.mem_iUnion.2 ⟨⟨x, hxt⟩, hyB, hy⟩
    obtain ⟨C_gl, hCgl, hgl⟩ := localPieces_sobolev (k - 1) (B.S.core b) (B.S.isOpen_core b)
      (fun l : t => Ω l.1) (fun l => hΩo l.1)
      (fun l : t => Φ l.1) (fun l => hΦsm l.1) (fun l => hΦinv l.1)
      (fun l : t => H.core (ic l.1)) (fun l => H.isOpen (ic l.1)) (fun l => hmaps l.1)
      Bv' hBv'_rc (fun l : t => MatD l.1) (fun l => hMatD l.1) hcov
    refine ⟨C_gl * ∑ l : t, C_vec (ic l.1),
      mul_nonneg hCgl.le (Finset.sum_nonneg fun l _ => hCvec_nn (ic l.1)), fun u => ?_⟩
    let g_ext : PlaneCoord → DiffIdx ι V → ℝ := fun y p =>
      match p.1 with
      | none => RY.sec (Du u - D u) b y p.2
      | some _ => 0
    have h1 := (hgl (fun l => diffModelVec M f hdim (ic l.1) u)
      (fun l => (hvec_bd (ic l.1) u).2.1) g_ext (fun l p => hag l.1 u p)).2
    have hsub : chartSobolevNormVec (B.S.core b) (k - 1) 2 (RY.sec (Du u - D u) b) ≤
        chartSobolevNormVec (B.S.core b) (k - 1) 2 g_ext := by
      let emb : Fin (Module.finrank ℝ V) ↪ DiffIdx ι V :=
        ⟨fun p2 => (none, p2), fun _ _ h => by injection h⟩
      calc chartSobolevNormVec (B.S.core b) (k - 1) 2 (RY.sec (Du u - D u) b)
          = ∑ p2 ∈ Finset.univ,
              chartSobolevNorm (B.S.core b) (k - 1) 2 (fun y => g_ext y (emb p2)) := rfl
        _ = ∑ p ∈ Finset.univ.map emb,
              chartSobolevNorm (B.S.core b) (k - 1) 2 (fun y => g_ext y p) :=
            (Finset.sum_map Finset.univ emb
              (fun p => chartSobolevNorm (B.S.core b) (k - 1) 2 (fun y => g_ext y p))).symm
        _ ≤ ∑ p ∈ Finset.univ,
              chartSobolevNorm (B.S.core b) (k - 1) 2 (fun y => g_ext y p) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
    calc chartSobolevNormVec (B.S.core b) (k - 1) 2 (RY.sec (Du u - D u) b)
        ≤ C_gl * ∑ l : t, chartSobolevNormVec (H.core (ic l.1)) (k - 1) 2
            (diffModelVec M f hdim (ic l.1) u) := hsub.trans h1
      _ ≤ C_gl * ∑ l : t, C_vec (ic l.1) * M.H.norm (k - 1) 2 (M.H.source (M.ξ u)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun l _ => (hvec_bd (ic l.1) u).2.2) hCgl.le
      _ = (C_gl * ∑ l : t, C_vec (ic l.1)) * M.H.norm (k - 1) 2 (M.H.source (M.ξ u)) := by
          rw [← Finset.sum_mul, mul_assoc]
  choose C_b hCb_nn hbd_b using hchart_b
  obtain ⟨c_Y, _, hcY, _, hRY_eq⟩ := RY.norm_equiv
  refine ⟨c_Y⁻¹ * ∑ b : A, C_b b,
    mul_nonneg (inv_nonneg.2 hcY.le) (Finset.sum_nonneg fun b _ => hCb_nn b), fun u => ?_⟩
  have h1 : c_Y * ‖Du u - D u‖ ≤ sobolevNorm B.S (k - 1) 2 (RY.sec (Du u - D u)) :=
    (hRY_eq (Du u - D u)).1
  have h2 : sobolevNorm B.S (k - 1) 2 (RY.sec (Du u - D u)) ≤
      (∑ b : A, C_b b) * M.H.norm (k - 1) 2 (M.H.source (M.ξ u)) := by
    calc sobolevNorm B.S (k - 1) 2 (RY.sec (Du u - D u))
        = ∑ b : A, chartSobolevNormVec (B.S.core b) (k - 1) 2 (RY.sec (Du u - D u) b) := rfl
      _ ≤ ∑ b : A, C_b b * M.H.norm (k - 1) 2 (M.H.source (M.ξ u)) :=
          Finset.sum_le_sum fun b _ => hbd_b b u
      _ = (∑ b : A, C_b b) * M.H.norm (k - 1) 2 (M.H.source (M.ξ u)) := (Finset.sum_mul _ _ _).symm
  calc ‖Du u - D u‖
      = c_Y⁻¹ * (c_Y * ‖Du u - D u‖) := by rw [← mul_assoc, inv_mul_cancel₀ hcY.ne', one_mul]
    _ ≤ c_Y⁻¹ * ((∑ b : A, C_b b) * M.H.norm (k - 1) 2 (M.H.source (M.ξ u))) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.2 hcY.le)
    _ = (c_Y⁻¹ * ∑ b : A, C_b b) * M.H.norm (k - 1) 2 (M.H.source (M.ξ u)) := by rw [mul_assoc]

/-- Compactness of a linear map `K : M.U →L[ℝ] M.Y` bounded by the lower-order `W^{k-1,2}`
seminorm, given Rellich compactness of `M.U` into that seminorm. -/
theorem compact_diff_isCompact {k : ℕ} (M : Model a k 2) (K : M.U →L[ℝ] M.Y)
    (hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : M.U, ‖K u‖ ≤ C * M.H.norm (k - 1) 2 (M.H.source (M.ξ u)))
    (hrell : ∀ x : ℕ → M.U, (∃ R, ∀ m, ‖x m‖ ≤ R) →
      ∃ v : ℕ → ℕ, StrictMono v ∧ ∀ δ > 0, ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j →
        M.H.norm (k - 1) 2 (M.H.source (M.ξ (x (v i) - x (v j)))) < δ) :
    IsCompactOperator (fun u : M.U => K u) := by
  obtain ⟨C, hC, hK⟩ := hbd
  apply compact_of_seq K
  intro x hx
  obtain ⟨v, hv_mono, hv_cauchy⟩ := hrell x ⟨1, hx⟩
  refine ⟨v, hv_mono, Metric.cauchySeq_iff.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hv_cauchy (ε / (C + 1)) (div_pos hε (by linarith))
  refine ⟨N, fun i hi j hj => ?_⟩
  rw [dist_eq_norm, ← map_sub]
  have h1 := hK (x (v i) - x (v j))
  have h2 := hN i j hi hj
  have hnn : 0 ≤ M.H.norm (k - 1) 2 (M.H.source (M.ξ (x (v i) - x (v j)))) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  calc ‖K (x (v i) - x (v j))‖
      ≤ C * M.H.norm (k - 1) 2 (M.H.source (M.ξ (x (v i) - x (v j)))) := h1
    _ ≤ (C + 1) * M.H.norm (k - 1) 2 (M.H.source (M.ξ (x (v i) - x (v j)))) := by nlinarith
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left h2 (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

end CompactDiff

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex
end
