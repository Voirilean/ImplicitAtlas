import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.LinearizedEstimateAux

/-!
Helper bounds for `LinearizedLocal`:
- `source_km1_bound`, `target_km1_bound`: individual component `W^{k-1,p}` bounds from `M.H.norm` and `M.tnorm`.
- `holo_chart_cr_rhs_bound`: bounds the pulled-back Cauchy-Riemann operator `∂_x v + J ∂_y v` on `W_x`
  in `W^{k-1,p}` via `LinearizedId.holo_chart_crOp_eq`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Manifold ContDiff BigOperators
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.HoloJet
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalPert
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.SemiFredholm
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

section LinearizedLocalAux

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}

private lemma chartSobolevNorm_nonneg (U : Set PlaneCoord) (m : ℕ) (q : ℝ≥0∞)
    (F : PlaneCoord → ℝ) : 0 ≤ chartSobolevNorm U m q F := ENNReal.toReal_nonneg

private lemma cover_norm_nonneg (H : Cover a) (m : ℕ) (q : ℝ)
    (s : Fin H.count → Fin H.dim → PlaneCoord → ℝ) : 0 ≤ H.norm m q s :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => chartSobolevNorm_nonneg _ _ _ _

private lemma chartSobolevNorm_le_cover_norm (H : Cover a) (m : ℕ) (q : ℝ)
    (s : Fin H.count → Fin H.dim → PlaneCoord → ℝ) (ic : Fin H.count) (j : Fin H.dim) :
    chartSobolevNorm (H.core ic) m (ENNReal.ofReal q) (s ic j) ≤ H.norm m q s := by
  have h1 : chartSobolevNorm (H.core ic) m (ENNReal.ofReal q) (s ic j) ≤
      ∑ j' : Fin H.dim, chartSobolevNorm (H.core ic) m (ENNReal.ofReal q) (s ic j') :=
    Finset.single_le_sum
      (f := fun j' => chartSobolevNorm (H.core ic) m (ENNReal.ofReal q) (s ic j'))
      (fun j' _ => chartSobolevNorm_nonneg _ _ _ _) (Finset.mem_univ j)
  have h2 : ∑ j' : Fin H.dim, chartSobolevNorm (H.core ic) m (ENNReal.ofReal q) (s ic j') ≤
      ∑ i' : Fin H.count, ∑ j' : Fin H.dim, chartSobolevNorm (H.core i') m (ENNReal.ofReal q) (s i' j') :=
    Finset.single_le_sum
      (f := fun i' => ∑ j' : Fin H.dim, chartSobolevNorm (H.core i') m (ENNReal.ofReal q) (s i' j'))
      (fun i' _ => Finset.sum_nonneg fun j' _ => chartSobolevNorm_nonneg _ _ _ _) (Finset.mem_univ ic)
  exact h1.trans h2

lemma source_km1_bound (M : Model a k p) (ic : Fin M.H.count) (u : M.U) (j : Fin M.H.dim) :
    IsChartSobolev (M.H.core ic) (k - 1) (ENNReal.ofReal p) (M.H.source (M.ξ u) ic j) ∧
    chartSobolevNorm (M.H.core ic) (k - 1) (ENNReal.ofReal p) (M.H.source (M.ξ u) ic j) ≤
      M.H.norm (k - 1) p (M.H.source (M.ξ u)) :=
  ⟨ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.isChartSobolev_mono_order
      (Nat.sub_le k 1) ((M.source (M.ξ u)).mp ⟨u, rfl⟩ ic j).1,
   chartSobolevNorm_le_cover_norm M.H (k - 1) p (M.H.source (M.ξ u)) ic j⟩

lemma target_km1_bound (M : Model a k p) (f : Chart M) (ic : Fin M.H.count)
    (u : M.U) (l : Fin 2) (j : Fin M.H.dim) :
    IsChartSobolev (M.H.core ic) (k - 1) (ENNReal.ofReal p)
      (M.H.target (M.η (fderiv ℝ f.F f.center (u, 0))) l ic j) ∧
    chartSobolevNorm (M.H.core ic) (k - 1) (ENNReal.ofReal p)
      (M.H.target (M.η (fderiv ℝ f.F f.center (u, 0))) l ic j) ≤
      ‖fderiv ℝ f.F f.center (u, 0)‖ := by
  refine ⟨((M.target (M.η (fderiv ℝ f.F f.center (u, 0)))).1 ⟨_, rfl⟩).2 l ic j |>.1, ?_⟩
  rw [M.tnorm (fderiv ℝ f.F f.center (u, 0))]
  exact (chartSobolevNorm_le_cover_norm M.H (k - 1) p
      (M.H.target (M.η (fderiv ℝ f.F f.center (u, 0))) l) ic j).trans
    (Finset.single_le_sum
      (f := fun l' => M.H.norm (k - 1) p (M.H.target (M.η (fderiv ℝ f.F f.center (u, 0))) l'))
      (fun l' _ => cover_norm_nonneg M.H (k - 1) p _) (Finset.mem_univ l))

lemma holo_chart_cr_rhs_bound (M : Model a k p) (f : Chart M) (ic : Fin M.H.count)
    (z₀ : a.domain.curve.N) {W_x : Set PlaneCoord} (hWxo : IsOpen W_x)
    (hW_mem : ∀ x ∈ W_x,
      complexOfPlane x ∈ (chartAt ℂ z₀).target ∧
      (chartAt ℂ z₀).symm (complexOfPlane x) ∈ (M.H.coord ic).source ∧
      M.H.coord ic ((chartAt ℂ z₀).symm (complexOfPlane x)) ∈ M.H.core ic)
    {C_pbW : ℝ} (hCpbW : 0 < C_pbW)
    (hpb_W_sc : ∀ F : PlaneCoord → ℝ,
      IsChartSobolev (M.H.core ic) (k - 1) (ENNReal.ofReal p) F →
      IsChartSobolev W_x (k - 1) (ENNReal.ofReal p)
        (fun x => F (M.H.coord ic ((chartAt ℂ z₀).symm (complexOfPlane x)))) ∧
      chartSobolevNorm W_x (k - 1) (ENNReal.ofReal p)
        (fun x => F (M.H.coord ic ((chartAt ℂ z₀).symm (complexOfPlane x)))) ≤
        C_pbW * chartSobolevNorm (M.H.core ic) (k - 1) (ENNReal.ofReal p) F)
    {C_dΦ : Fin 2 → ℝ} (hCdΦ : ∀ l, 0 < C_dΦ l)
    (hmul_dΦ_bd : ∀ (l : Fin 2) (F : PlaneCoord → ℝ),
      IsChartSobolev W_x (k - 1) (ENNReal.ofReal p) F →
      IsChartSobolev W_x (k - 1) (ENNReal.ofReal p)
        (fun x => (2 * (fderiv ℝ (fun x' => M.H.coord ic ((chartAt ℂ z₀).symm (complexOfPlane x'))) x
          (planeDir 0)) l) * F x) ∧
      chartSobolevNorm W_x (k - 1) (ENNReal.ofReal p)
        (fun x => (2 * (fderiv ℝ (fun x' => M.H.coord ic ((chartAt ℂ z₀).symm (complexOfPlane x'))) x
          (planeDir 0)) l) * F x) ≤
        C_dΦ l * chartSobolevNorm W_x (k - 1) (ENNReal.ofReal p) F)
    {C_A : Fin 2 → Fin M.H.dim → Fin M.H.dim → ℝ} (hCA : ∀ l j j', 0 < C_A l j j')
    (hmul_A_bd : ∀ (l : Fin 2) (j j' : Fin M.H.dim) (F : PlaneCoord → ℝ),
      IsChartSobolev W_x (k - 1) (ENNReal.ofReal p) F →
      IsChartSobolev W_x (k - 1) (ENNReal.ofReal p)
        (fun x => dbarLinA M f.toCoordinates ic l j j'
          (M.H.coord ic ((chartAt ℂ z₀).symm (complexOfPlane x))) * F x) ∧
      chartSobolevNorm W_x (k - 1) (ENNReal.ofReal p)
        (fun x => dbarLinA M f.toCoordinates ic l j j'
          (M.H.coord ic ((chartAt ℂ z₀).symm (complexOfPlane x))) * F x) ≤
        C_A l j j' * chartSobolevNorm W_x (k - 1) (ENNReal.ofReal p) F)
    {C_pert : ι → Fin 2 → Fin M.H.dim → ℝ} (hCp_nn : ∀ i l j, 0 ≤ C_pert i l j)
    (u : M.U)
    (hpert_u : ∀ (i : ι) (l : Fin 2) (j : Fin M.H.dim),
      (∀ y ∈ M.H.core ic, DifferentiableAt ℝ
        (fun s : ℝ => pertComp f.toCoordinates f.φ i (a.param i) l ic j (s • u) y) 0) ∧
      IsChartSobolev (M.H.core ic) (k - 1) (ENNReal.ofReal p)
        (fun y => deriv (fun s : ℝ =>
          pertComp f.toCoordinates f.φ i (a.param i) l ic j (s • u) y) 0) ∧
      chartSobolevNorm (M.H.core ic) (k - 1) (ENNReal.ofReal p)
        (fun y => deriv (fun s : ℝ =>
          pertComp f.toCoordinates f.φ i (a.param i) l ic j (s • u) y) 0) ≤
        C_pert i l j * M.H.norm (k - 1) p (M.H.source (M.ξ u)))
    (G_u : Fin M.H.dim → (ℕ × ℕ) → PlaneCoord → ℝ)
    (hG_ae : ∀ j : Fin M.H.dim,
      G_u j (1, 0) =ᵐ[volume.restrict W_x]
        (fun x => fderiv ℝ (fun x' => M.H.source (M.ξ u) ic j
          (M.H.coord ic ((chartAt ℂ z₀).symm (complexOfPlane x')))) x (planeDir 0)) ∧
      G_u j (0, 1) =ᵐ[volume.restrict W_x]
        (fun x => fderiv ℝ (fun x' => M.H.source (M.ξ u) ic j
          (M.H.coord ic ((chartAt ℂ z₀).symm (complexOfPlane x')))) x (planeDir 1))) :
    chartSobolevNormVec W_x (k - 1) (ENNReal.ofReal p)
        (fun x j => G_u j (1, 0) x +
          (jMat M ic (M.H.coord ic ((chartAt ℂ z₀).symm (complexOfPlane x)))).mulVec
            (fun l => G_u l (0, 1) x) j) ≤
      (∑ j : Fin M.H.dim, ∑ l : Fin 2, C_dΦ l * C_pbW *
        (1 + (∑ j' : Fin M.H.dim, C_A l j j') + ∑ i : ι, C_pert i l j)) *
        (M.H.norm (k - 1) p (M.H.source (M.ξ u)) + ‖fderiv ℝ f.F f.center (u, 0)‖) := by
  let Φ : PlaneCoord → PlaneCoord := fun x => M.H.coord ic ((chartAt ℂ z₀).symm (complexOfPlane x))
  set p' : ℝ≥0∞ := ENNReal.ofReal p
  have hp : IsSobolevExponent p' := Coords.sobolevExponent M
  have hcr_j : ∀ j : Fin M.H.dim,
      chartSobolevNorm W_x (k - 1) p'
        (fun x => G_u j (1, 0) x + (jMat M ic (Φ x)).mulVec (fun l => G_u l (0, 1) x) j) ≤
      (∑ l : Fin 2, C_dΦ l * C_pbW *
        (1 + (∑ j' : Fin M.H.dim, C_A l j j') + ∑ i : ι, C_pert i l j)) *
        (M.H.norm (k - 1) p (M.H.source (M.ξ u)) + ‖fderiv ℝ f.F f.center (u, 0)‖) := by
    intro j
    let rhs_l : Fin 2 → PlaneCoord → ℝ := fun l x =>
      (2 * (fderiv ℝ Φ x (planeDir 0)) l) *
        (M.H.target (M.η (fderiv ℝ f.F f.center (u, 0))) l ic j (Φ x) -
          (∑ j' : Fin M.H.dim, dbarLinA M f.toCoordinates ic l j j' (Φ x) *
            M.H.source (M.ξ u) ic j' (Φ x)) -
          ∑ i : ι, deriv (fun s : ℝ =>
            pertComp f.toCoordinates f.φ i (a.param i) l ic j (s • u) (Φ x)) 0)
    have hae_cr : (fun x => G_u j (1, 0) x +
          (jMat M ic (Φ x)).mulVec (fun l => G_u l (0, 1) x) j) =ᵐ[volume.restrict W_x]
        fun x => ∑ l : Fin 2, rhs_l l x := by
      have hall1 : ∀ᵐ x ∂volume.restrict W_x, ∀ j' : Fin M.H.dim,
          G_u j' (0, 1) x = fderiv ℝ (fun x' => M.H.source (M.ξ u) ic j' (Φ x')) x (planeDir 1) :=
        ae_all_iff.2 fun j' => (hG_ae j').2
      filter_upwards [(hG_ae j).1, hall1, ae_restrict_mem hWxo.measurableSet] with x h0 h1 hxW
      have hx := hW_mem x hxW
      have hcr_eq := holo_chart_crOp_eq M f u ic j z₀ hx.1 hx.2.1 hx.2.2
        (fun l i => (hpert_u i l j).1 (Φ x) hx.2.2)
      simp only [Matrix.mulVec, dotProduct]
      rw [h0]; simp_rw [h1]
      rw [hcr_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by dsimp only [rhs_l]; ring
    have hterm_l : ∀ l : Fin 2, IsChartSobolev W_x (k - 1) p' (rhs_l l) ∧
        chartSobolevNorm W_x (k - 1) p' (rhs_l l) ≤
          C_dΦ l * C_pbW * (1 + (∑ j' : Fin M.H.dim, C_A l j j') + ∑ i : ι, C_pert i l j) *
            (M.H.norm (k - 1) p (M.H.source (M.ξ u)) + ‖fderiv ℝ f.F f.center (u, 0)‖) := by
      intro l
      have ht := hpb_W_sc _ (target_km1_bound M f ic u l j).1
      have hA_term : ∀ j' : Fin M.H.dim,
          IsChartSobolev W_x (k - 1) p'
            (fun x => dbarLinA M f.toCoordinates ic l j j' (Φ x) * M.H.source (M.ξ u) ic j' (Φ x)) ∧
          chartSobolevNorm W_x (k - 1) p'
            (fun x => dbarLinA M f.toCoordinates ic l j j' (Φ x) * M.H.source (M.ξ u) ic j' (Φ x)) ≤
            C_A l j j' * C_pbW * M.H.norm (k - 1) p (M.H.source (M.ξ u)) := fun j' => by
        have hw := hpb_W_sc _ (source_km1_bound M ic u j').1
        have hm := hmul_A_bd l j j' _ hw.1
        refine ⟨hm.1, hm.2.trans ?_⟩
        calc C_A l j j' * chartSobolevNorm W_x (k - 1) p' (fun x => M.H.source (M.ξ u) ic j' (Φ x))
            ≤ C_A l j j' * (C_pbW * chartSobolevNorm (M.H.core ic) (k - 1) p' (M.H.source (M.ξ u) ic j')) :=
              mul_le_mul_of_nonneg_left hw.2 (hCA l j j').le
          _ ≤ C_A l j j' * (C_pbW * M.H.norm (k - 1) p (M.H.source (M.ξ u))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (source_km1_bound M ic u j').2 hCpbW.le)
                (hCA l j j').le
          _ = C_A l j j' * C_pbW * M.H.norm (k - 1) p (M.H.source (M.ξ u)) := by ring
      have hA_sum := chartSobolev_sum Finset.univ hWxo hp (fun j' _ => (hA_term j').1)
      have hP_term : ∀ i : ι,
          IsChartSobolev W_x (k - 1) p'
            (fun x => deriv (fun s : ℝ =>
              pertComp f.toCoordinates f.φ i (a.param i) l ic j (s • u) (Φ x)) 0) ∧
          chartSobolevNorm W_x (k - 1) p'
            (fun x => deriv (fun s : ℝ =>
              pertComp f.toCoordinates f.φ i (a.param i) l ic j (s • u) (Φ x)) 0) ≤
            C_pbW * C_pert i l j * M.H.norm (k - 1) p (M.H.source (M.ξ u)) := fun i => by
        have hp_i := hpb_W_sc _ (hpert_u i l j).2.1
        refine ⟨hp_i.1, hp_i.2.trans ?_⟩
        calc C_pbW * chartSobolevNorm (M.H.core ic) (k - 1) p' _
            ≤ C_pbW * (C_pert i l j * M.H.norm (k - 1) p (M.H.source (M.ξ u))) :=
              mul_le_mul_of_nonneg_left (hpert_u i l j).2.2 hCpbW.le
          _ = C_pbW * C_pert i l j * M.H.norm (k - 1) p (M.H.source (M.ξ u)) := by ring
      have hP_sum := chartSobolev_sum Finset.univ hWxo hp (fun i _ => (hP_term i).1)
      have hsub1 := chartSobolev_sub hWxo hp ht.1 hA_sum.1
      have hsub2 := chartSobolev_sub hWxo hp hsub1.1 hP_sum.1
      have hmul := hmul_dΦ_bd l _ hsub2.1
      refine ⟨hmul.1, hmul.2.trans ?_⟩
      have hN_nn : 0 ≤ M.H.norm (k - 1) p (M.H.source (M.ξ u)) :=
        cover_norm_nonneg M.H (k - 1) p _
      have hF_nn : 0 ≤ ‖fderiv ℝ f.F f.center (u, 0)‖ := norm_nonneg _
      have hinner : chartSobolevNorm W_x (k - 1) p'
            (fun x => M.H.target (M.η (fderiv ℝ f.F f.center (u, 0))) l ic j (Φ x) -
              (∑ j' : Fin M.H.dim, dbarLinA M f.toCoordinates ic l j j' (Φ x) *
                M.H.source (M.ξ u) ic j' (Φ x)) -
              ∑ i : ι, deriv (fun s : ℝ =>
                pertComp f.toCoordinates f.φ i (a.param i) l ic j (s • u) (Φ x)) 0) ≤
          C_pbW * (1 + (∑ j' : Fin M.H.dim, C_A l j j') + ∑ i : ι, C_pert i l j) *
            (M.H.norm (k - 1) p (M.H.source (M.ξ u)) + ‖fderiv ℝ f.F f.center (u, 0)‖) := by
        have h1 := hsub2.2.trans (add_le_add hsub1.2 hP_sum.2)
        have h2 : chartSobolevNorm W_x (k - 1) p'
            (fun x => M.H.target (M.η (fderiv ℝ f.F f.center (u, 0))) l ic j (Φ x)) ≤
            C_pbW * ‖fderiv ℝ f.F f.center (u, 0)‖ :=
          ht.2.trans (mul_le_mul_of_nonneg_left (target_km1_bound M f ic u l j).2 hCpbW.le)
        have h3 : ∑ j' : Fin M.H.dim, chartSobolevNorm W_x (k - 1) p'
            (fun x => dbarLinA M f.toCoordinates ic l j j' (Φ x) * M.H.source (M.ξ u) ic j' (Φ x)) ≤
            C_pbW * (∑ j' : Fin M.H.dim, C_A l j j') * M.H.norm (k - 1) p (M.H.source (M.ξ u)) := by
          calc _ ≤ ∑ j' : Fin M.H.dim, C_A l j j' * C_pbW * M.H.norm (k - 1) p (M.H.source (M.ξ u)) :=
                Finset.sum_le_sum fun j' _ => (hA_term j').2
            _ = C_pbW * (∑ j' : Fin M.H.dim, C_A l j j') * M.H.norm (k - 1) p (M.H.source (M.ξ u)) := by
                rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
        have h4 : ∑ i : ι, chartSobolevNorm W_x (k - 1) p'
            (fun x => deriv (fun s : ℝ =>
              pertComp f.toCoordinates f.φ i (a.param i) l ic j (s • u) (Φ x)) 0) ≤
            C_pbW * (∑ i : ι, C_pert i l j) * M.H.norm (k - 1) p (M.H.source (M.ξ u)) := by
          calc _ ≤ ∑ i : ι, C_pbW * C_pert i l j * M.H.norm (k - 1) p (M.H.source (M.ξ u)) :=
                Finset.sum_le_sum fun i _ => (hP_term i).2
            _ = C_pbW * (∑ i : ι, C_pert i l j) * M.H.norm (k - 1) p (M.H.source (M.ξ u)) := by
                rw [Finset.mul_sum, Finset.sum_mul]
        have hA_nn : 0 ≤ ∑ j' : Fin M.H.dim, C_A l j j' := Finset.sum_nonneg fun j' _ => (hCA l j j').le
        have hP_nn : 0 ≤ ∑ i : ι, C_pert i l j := Finset.sum_nonneg fun i _ => hCp_nn i l j
        calc _ ≤ (C_pbW * ‖fderiv ℝ f.F f.center (u, 0)‖ +
                C_pbW * (∑ j' : Fin M.H.dim, C_A l j j') * M.H.norm (k - 1) p (M.H.source (M.ξ u))) +
                C_pbW * (∑ i : ι, C_pert i l j) * M.H.norm (k - 1) p (M.H.source (M.ξ u)) :=
              h1.trans (add_le_add (add_le_add h2 (hA_sum.2.trans h3)) h4)
          _ ≤ C_pbW * (1 + (∑ j' : Fin M.H.dim, C_A l j j') + ∑ i : ι, C_pert i l j) *
                (M.H.norm (k - 1) p (M.H.source (M.ξ u)) + ‖fderiv ℝ f.F f.center (u, 0)‖) := by
              have hdiff : 0 ≤ C_pbW * M.H.norm (k - 1) p (M.H.source (M.ξ u)) +
                  C_pbW * ((∑ j' : Fin M.H.dim, C_A l j j') + ∑ i : ι, C_pert i l j) *
                    ‖fderiv ℝ f.F f.center (u, 0)‖ :=
                add_nonneg (mul_nonneg hCpbW.le hN_nn)
                  (mul_nonneg (mul_nonneg hCpbW.le (add_nonneg hA_nn hP_nn)) hF_nn)
              linarith
      calc C_dΦ l * chartSobolevNorm W_x (k - 1) p' _
          ≤ C_dΦ l * (C_pbW * (1 + (∑ j' : Fin M.H.dim, C_A l j j') + ∑ i : ι, C_pert i l j) *
              (M.H.norm (k - 1) p (M.H.source (M.ξ u)) + ‖fderiv ℝ f.F f.center (u, 0)‖)) :=
            mul_le_mul_of_nonneg_left hinner (hCdΦ l).le
        _ = _ := by ring
    have hsum_rhs := chartSobolev_sum Finset.univ hWxo hp (fun l _ => (hterm_l l).1)
    have hinv := aeInvariant W_x hWxo (k - 1) p' hp _ _ hae_cr.symm hsum_rhs.1
    rw [← hinv.2.2]
    refine hsum_rhs.2.trans ?_
    calc ∑ l : Fin 2, chartSobolevNorm W_x (k - 1) p' (rhs_l l)
        ≤ ∑ l : Fin 2, C_dΦ l * C_pbW *
            (1 + (∑ j' : Fin M.H.dim, C_A l j j') + ∑ i : ι, C_pert i l j) *
            (M.H.norm (k - 1) p (M.H.source (M.ξ u)) + ‖fderiv ℝ f.F f.center (u, 0)‖) :=
          Finset.sum_le_sum fun l _ => (hterm_l l).2
      _ = _ := by rw [← Finset.sum_mul]
  calc ∑ j : Fin M.H.dim, chartSobolevNorm W_x (k - 1) p' _
      ≤ ∑ j : Fin M.H.dim, (∑ l : Fin 2, C_dΦ l * C_pbW *
          (1 + (∑ j' : Fin M.H.dim, C_A l j j') + ∑ i : ι, C_pert i l j)) *
          (M.H.norm (k - 1) p (M.H.source (M.ξ u)) + ‖fderiv ℝ f.F f.center (u, 0)‖) :=
        Finset.sum_le_sum fun j _ => hcr_j j
    _ = _ := by rw [← Finset.sum_mul]

end LinearizedLocalAux

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
