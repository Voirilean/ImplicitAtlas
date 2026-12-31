import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar.ChartW
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar.FiniteComp
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar.FiberTaylor

noncomputable section

open scoped ENNReal Topology ContDiff
open MeasureTheory Set Filter Metric

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar

/-! ### Single-chart Nemytskii smoothness `t ↦ Φ(·, w t ·) ∈ ChartW V j p` -/

section ChartNem

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Comp

variable {κ : Type} [Fintype κ] [DecidableEq κ]

def chartComp (V : Set PlaneCoord) (j : ℕ) (p : ℝ≥0∞)
    {E : Type*} (w : E → PlaneCoord → κ → ℝ)
    (Φ : PlaneCoord × (κ → ℝ) → ℝ) (t : E) : ChartW V j p := by
  classical
  exact if h : IsChartSobolev V j p (fun y => Φ (y, w t y)) then toChartW h
  else ⟨0, by
    refine ⟨_, congrJet V j p _ _ _ (AEEqFun.coeFn_zero (α := PlaneCoord) (β := ℝ)).symm
      (zeroJet V j p)⟩⟩

omit [Fintype κ] [DecidableEq κ] in
theorem chartComp_eq {V : Set PlaneCoord} {j : ℕ} {p : ℝ≥0∞}
    {E : Type*} {w : E → PlaneCoord → κ → ℝ} {Φ : PlaneCoord × (κ → ℝ) → ℝ} {t : E}
    (h : IsChartSobolev V j p (fun y => Φ (y, w t y))) :
    chartComp V j p w Φ t = toChartW h := by
  classical
  simp [chartComp, h]

theorem chartW_ext_ae {U : Set PlaneCoord} {k : ℕ} {p : ℝ≥0∞} {f g : ChartW U k p}
    (h : (f.val : PlaneCoord → ℝ) =ᵐ[volume.restrict U] (g.val : PlaneCoord → ℝ)) : f = g :=
  Subtype.ext (AEEqFun.ext h)

theorem chartW_sum_val {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} {p : ℝ≥0∞}
    (hp : IsSobolevExponent p) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ChartW U k p) :
    letI := chartWNormedAddCommGroup (U := U) (k := k) (p := p) hU hp
    ((∑ i ∈ s, f i).val : PlaneCoord → ℝ) =ᵐ[volume.restrict U]
      fun y => ∑ i ∈ s, (f i).val y := by
  letI := chartWNormedAddCommGroup (U := U) (k := k) (p := p) hU hp
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact AEEqFun.coeFn_zero (α := PlaneCoord) (β := ℝ)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [AEEqFun.coeFn_add (f a).val (∑ i ∈ s, f i).val, ih] with y hy1 hy2
    change ((f a).val + (∑ i ∈ s, f i).val : PlaneCoord →ₘ[volume.restrict U] ℝ) y = _
    rw [hy1, Pi.add_apply, hy2]

theorem exists_linearCLM_chartW {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set PlaneCoord} (hW : IsOpen W) {j : ℕ} {p : ℝ≥0∞} (hp : IsSobolevExponent p)
    (f : E → PlaneCoord → ℝ)
    (hadd : ∀ t₁ t₂ y, f (t₁ + t₂) y = f t₁ y + f t₂ y)
    (hsmul : ∀ (a : ℝ) t y, f (a • t) y = a * f t y)
    (hsob : ∀ t, IsChartSobolev W j p (f t))
    {C : ℝ} (hnorm : ∀ t, chartSobolevNorm W j p (f t) ≤ C * ‖t‖) :
    letI := chartWNormedAddCommGroup (U := W) (k := j) (p := p) hW hp
    letI := chartWNormedSpace (U := W) (k := j) (p := p) hW hp
    ∃ L : E →L[ℝ] ChartW W j p, ∀ t, L t = toChartW (hsob t) := by
  letI := chartWNormedAddCommGroup (U := W) (k := j) (p := p) hW hp
  letI := chartWNormedSpace (U := W) (k := j) (p := p) hW hp
  let Llin : E →ₗ[ℝ] ChartW W j p :=
    { toFun := fun t => toChartW (hsob t)
      map_add' := fun t₁ t₂ => by
        rw [← toChartW_add hW hp (hsob t₁) (hsob t₂)
          (by simpa only [← hadd t₁ t₂] using hsob (t₁ + t₂)), toChartW_eq_iff]
        exact Eventually.of_forall (hadd t₁ t₂)
      map_smul' := fun a t => by
        simp only [RingHom.id_apply]
        rw [← toChartW_smul hW hp a (hsob t)
          (by simpa only [← hsmul a t] using hsob (a • t)), toChartW_eq_iff]
        exact Eventually.of_forall (hsmul a t) }
  refine ⟨Llin.mkContinuous C fun t => ?_, fun _ => rfl⟩
  change ‖toChartW (hsob t)‖ ≤ C * ‖t‖
  rw [norm_toChartW hW hp]
  exact hnorm t

set_option maxHeartbeats 1600000 in
theorem hasFDerivAt_chartComp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U W V : Set PlaneCoord} (hU : IsOpen U) (hW : IsOpen W) (hV : IsOpen V)
    (hVW : IsChartRelCompact V W) (hWU : IsChartRelCompact W U)
    {j : ℕ} {p : ℝ≥0∞} (hp : IsSobolevExponent p) (hc : ChartSobolevPointwiseCondition j 0 p)
    {w : E → PlaneCoord → κ → ℝ}
    (hw_add : ∀ t₁ t₂ y c, w (t₁ + t₂) y c = w t₁ y c + w t₂ y c)
    (hw_cont : ∀ t, ContinuousOn (w t) U)
    (hw_sob : ∀ t c, IsChartSobolev U j p (fun y => w t y c))
    {Cw : ℝ} (hCw : 0 ≤ Cw)
    (hw_norm : ∀ t c, chartSobolevNorm U j p (fun y => w t y c) ≤ Cw * ‖t‖)
    {R : Set E} (hR : IsOpen R) {Ω Q : Set (PlaneCoord × (κ → ℝ))}
    (hΩ : IsOpen Ω) (hQ : IsCompact Q) (hQΩ : Q ⊆ Ω)
    (hQmem : ∀ t ∈ R, ∀ y ∈ U, (y, w t y) ∈ Q)
    {Φ : PlaneCoord × (κ → ℝ) → ℝ} (hΦ : ContDiffOn ℝ ((j + 2 : ℕ) : ℕ∞) Φ Ω)
    (B : letI := chartWNormedAddCommGroup (U := W) (k := j) (p := p) hW hp
      letI := chartWNormedSpace (U := W) (k := j) (p := p) hW hp
      letI := chartWNormedAddCommGroup (U := V) (k := j) (p := p) hV hp
      letI := chartWNormedSpace (U := V) (k := j) (p := p) hV hp
      ChartW W j p →L[ℝ] ChartW W j p →L[ℝ] ChartW V j p)
    (hB : ∀ f g : ChartW W j p,
      ((B f g).val : PlaneCoord → ℝ) =ᵐ[volume.restrict V] fun y => f.val y * g.val y)
    (Lw : letI := chartWNormedAddCommGroup (U := W) (k := j) (p := p) hW hp
      letI := chartWNormedSpace (U := W) (k := j) (p := p) hW hp
      κ → E →L[ℝ] ChartW W j p)
    (hLw : ∀ c t, Lw c t = toChartW (isChartSobolev_restrict hU (subset_closure.trans hWU.2)
      (hw_sob t c)))
    {t₀ : E} (ht₀ : t₀ ∈ R) :
    letI := chartWNormedAddCommGroup (U := W) (k := j) (p := p) hW hp
    letI := chartWNormedSpace (U := W) (k := j) (p := p) hW hp
    letI := chartWNormedAddCommGroup (U := V) (k := j) (p := p) hV hp
    letI := chartWNormedSpace (U := V) (k := j) (p := p) hV hp
    HasFDerivAt (chartComp V j p w Φ)
      (∑ c : κ, (B (chartComp W j p w (D1Fiber Φ c) t₀)).comp (Lw c)) t₀ := by
  letI := chartWNormedAddCommGroup (U := W) (k := j) (p := p) hW hp
  letI := chartWNormedSpace (U := W) (k := j) (p := p) hW hp
  letI := chartWNormedAddCommGroup (U := V) (k := j) (p := p) hV hp
  letI := chartWNormedSpace (U := V) (k := j) (p := p) hV hp
  have hWsubU : W ⊆ U := subset_closure.trans hWU.2
  have hVsubW : V ⊆ W := subset_closure.trans hVW.2
  have hVsubU : V ⊆ U := hVsubW.trans hWsubU
  have hVU : IsChartRelCompact V U := ⟨hVW.1, hVW.2.trans hWsubU⟩
  obtain ⟨δR, hδR, hball⟩ := Metric.isOpen_iff.1 hR t₀ ht₀
  obtain ⟨δQ, hδQ, hQ'sub⟩ := hQ.exists_cthickening_subset_open hΩ hQΩ
  obtain ⟨Φ', hΦ', hΦ'c, hΦ'eq⟩ := cutoff_finite hΩ hQ.cthickening hQ'sub (j + 2) Φ hΦ
  have hΦ'onQ : ∀ q ∈ Q, Φ' q = Φ q := fun q hq => hΦ'eq q (self_subset_cthickening Q hq)
  have hD1eq : ∀ c, ∀ q ∈ Q, D1Fiber Φ' c q = D1Fiber Φ c q := by
    intro c q hq
    have hnh : Φ' =ᶠ[𝓝 q] Φ := by
      filter_upwards [isOpen_thickening.mem_nhds (self_subset_thickening hδQ Q hq)] with x hx
      exact hΦ'eq x (thickening_subset_cthickening δQ Q hx)
    simp only [D1Fiber, hnh.fderiv_eq]
  obtain ⟨W₁, hW₁, hVW₁, hW₁U⟩ := exists_intermediate_relCompact hU hVU
  obtain ⟨W₂, hW₂, hW₁W₂, hW₂U⟩ := exists_intermediate_relCompact hU hW₁U
  letI := chartWNormedAddCommGroup (U := W₁) (k := j) (p := p) hW₁ hp
  letI := chartWNormedSpace (U := W₁) (k := j) (p := p) hW₁ hp
  letI := chartWNormedAddCommGroup (U := W₂) (k := j) (p := p) hW₂ hp
  letI := chartWNormedSpace (U := W₂) (k := j) (p := p) hW₂ hp
  obtain ⟨B₁, hB₁, -⟩ := exists_mulCLM hW₂ hW₁ hW₁W₂ j p hp hc
  obtain ⟨B₂, hB₂, -⟩ := exists_mulCLM hW₁ hV hVW₁ j p hp hc
  have hW₂subU : W₂ ⊆ U := subset_closure.trans hW₂U.2
  have hW₁subW₂ : W₁ ⊆ W₂ := subset_closure.trans hW₁W₂.2
  have hW₁subU : W₁ ⊆ U := hW₁subW₂.trans hW₂subU
  have hVsubW₁ : V ⊆ W₁ := subset_closure.trans hVW₁.2
  let Qz : Set (κ → ℝ) := Prod.snd '' Q
  have hQz : IsCompact Qz := hQ.image continuous_snd
  let Qv : Set (κ → ℝ) := (fun q : (κ → ℝ) × (κ → ℝ) => q.1 - q.2) '' (Qz ×ˢ Qz)
  have hQv : IsCompact Qv := (hQz.prod hQz).image (continuous_fst.sub continuous_snd)
  let Q₂ : Set (PlaneCoord × ((κ ⊕ κ) → ℝ)) :=
    (fun q : (PlaneCoord × (κ → ℝ)) × (κ → ℝ) => (q.1.1, Sum.elim q.1.2 q.2)) '' (Q ×ˢ Qv)
  have hQ₂ : IsCompact Q₂ := by
    refine (hQ.prod hQv).image ((continuous_fst.comp continuous_fst).prod_mk (continuous_pi ?_))
    rintro (c | c)
    · exact (continuous_apply c).comp (continuous_snd.comp continuous_fst)
    · exact (continuous_apply c).comp continuous_snd
  let M_tot : ℝ := Cw * (‖t₀‖ + δR)
  have hrem_bound : ∀ c₁ c₂ : κ, ∃ Crem : ℝ, 0 ≤ Crem ∧ ∀ h : E, ‖h‖ < δR →
      IsChartSobolev W₂ j p (fun y => remFiber Φ' c₁ c₂ (y, Sum.elim (w t₀ y) (w h y))) ∧
      chartSobolevNorm W₂ j p (fun y => remFiber Φ' c₁ c₂ (y, Sum.elim (w t₀ y) (w h y))) ≤
        Crem := by
    intro c₁ c₂
    obtain ⟨Crem, hCrem⟩ := comp_bound_finite U W₂ hU hW₂ hW₂U (κ ⊕ κ) Set.univ isOpen_univ
      j (remFiber Φ' c₁ c₂) (contDiff_remFiber_finite hΦ' hΦ'c c₁ c₂).contDiffOn
      Q₂ hQ₂ (subset_univ _) j le_rfl p hp hc M_tot
    refine ⟨max Crem 0, le_max_right _ _, fun h hh => ?_⟩
    have ht_mem : t₀ + h ∈ R := hball (by simpa [Metric.mem_ball, dist_eq_norm] using hh)
    have hcont_z : ContinuousOn (fun y => Sum.elim (w t₀ y) (w h y)) U := by
      refine continuousOn_pi.2 ?_
      rintro (c | c)
      · exact (continuous_apply c).comp_continuousOn (hw_cont t₀)
      · exact (continuous_apply c).comp_continuousOn (hw_cont h)
    have hmem_Q₂ : ∀ y ∈ U, (y, Sum.elim (w t₀ y) (w h y)) ∈ Q₂ := by
      intro y hy
      refine ⟨((y, w t₀ y), w h y), ⟨hQmem t₀ ht₀ y hy, ?_⟩, rfl⟩
      refine ⟨(w (t₀ + h) y, w t₀ y), ⟨⟨(y, w (t₀ + h) y), hQmem (t₀ + h) ht_mem y hy, rfl⟩,
        ⟨(y, w t₀ y), hQmem t₀ ht₀ y hy, rfl⟩⟩, ?_⟩
      ext c; simp [hw_add t₀ h y c]
    have hsob_z : ∀ s : κ ⊕ κ, IsChartSobolev U j p (fun y => Sum.elim (w t₀ y) (w h y) s) := by
      rintro (c | c)
      · exact hw_sob t₀ c
      · exact hw_sob h c
    have hnorm_z : ∀ s : κ ⊕ κ,
        chartSobolevNorm U j p (fun y => Sum.elim (w t₀ y) (w h y) s) ≤ M_tot := by
      rintro (c | c)
      · exact (hw_norm t₀ c).trans (by dsimp [M_tot]; nlinarith [hCw, hδR])
      · exact (hw_norm h c).trans (by dsimp [M_tot]; nlinarith [hCw, norm_nonneg t₀, hh])
    have hres := hCrem _ hcont_z hmem_Q₂ hsob_z hnorm_z
    exact ⟨hres.1, hres.2.trans (le_max_left _ _)⟩
  choose Crem hCrem0 hCrem using hrem_bound
  obtain ⟨CΦ, hCΦ⟩ := comp_bound_finite U V hU hV hVU κ Ω hΩ (j + 2) Φ hΦ Q hQ hQΩ j
    (by omega) p hp hc M_tot
  have hΦ_sob : ∀ t ∈ R, ‖t‖ ≤ ‖t₀‖ + δR →
      IsChartSobolev V j p (fun y => Φ (y, w t y)) := fun t ht htn =>
    (hCΦ (w t) (hw_cont t) (hQmem t ht) (hw_sob t) (fun c =>
      (hw_norm t c).trans (mul_le_mul_of_nonneg_left htn hCw))).1
  have hD1_sob : ∀ c : κ, IsChartSobolev W j p (fun y => D1Fiber Φ c (y, w t₀ y)) := fun c => by
    obtain ⟨C1, hC1⟩ := comp_bound_finite U W hU hW hWU κ Ω hΩ (j + 1) (D1Fiber Φ c)
      (contDiffOn_D1Fiber_finite hΩ hΦ c) Q hQ hQΩ j (by omega) p hp hc (Cw * ‖t₀‖)
    exact (hC1 (w t₀) (hw_cont t₀) (hQmem t₀ ht₀) (hw_sob t₀) (hw_norm t₀)).1
  let L₀ : E →L[ℝ] ChartW V j p :=
    ∑ c : κ, (B (chartComp W j p w (D1Fiber Φ c) t₀)).comp (Lw c)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let K : ℝ := ∑ c₁ : κ, ∑ c₂ : κ, ‖B₂‖ * (Cw * (‖B₁‖ * (Cw * Crem c₁ c₂)))
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun c₁ _ => Finset.sum_nonneg fun c₂ _ =>
    mul_nonneg (norm_nonneg B₂) (mul_nonneg hCw (mul_nonneg (norm_nonneg B₁)
      (mul_nonneg hCw (hCrem0 c₁ c₂))))
  have hquad : ∀ h : E, ‖h‖ < δR →
      ‖chartComp V j p w Φ (t₀ + h) - chartComp V j p w Φ t₀ - L₀ h‖ ≤ K * ‖h‖ ^ 2 := by
    intro h hh
    have ht_mem : t₀ + h ∈ R := hball (by simpa [Metric.mem_ball, dist_eq_norm] using hh)
    have h1 := hΦ_sob (t₀ + h) ht_mem ((norm_add_le t₀ h).trans (by linarith))
    have h0 := hΦ_sob t₀ ht₀ (by linarith)
    let Rterm : κ → κ → ChartW V j p := fun c₁ c₂ =>
      B₂ (toChartW (isChartSobolev_restrict hU hW₁subU (hw_sob h c₁)))
        (B₁ (toChartW (isChartSobolev_restrict hU hW₂subU (hw_sob h c₂)))
          (toChartW (hCrem c₁ c₂ h hh).1))
    have hdiff_eq : chartComp V j p w Φ (t₀ + h) - chartComp V j p w Φ t₀ - L₀ h =
        ∑ c₁ : κ, ∑ c₂ : κ, Rterm c₁ c₂ := by
      apply chartW_ext_ae
      have hL0h : L₀ h = ∑ c : κ, B (toChartW (hD1_sob c))
          (toChartW (isChartSobolev_restrict hU hWsubU (hw_sob h c))) := by
        simp only [L₀, ContinuousLinearMap.coe_sum', Finset.sum_apply,
          ContinuousLinearMap.comp_apply, hLw, chartComp_eq (hD1_sob _)]
      rw [chartComp_eq h1, chartComp_eq h0, hL0h]
      have hLHS_sub1 := AEEqFun.coeFn_sub
        (toChartW h1 - toChartW h0).val
        (∑ c : κ, B (toChartW (hD1_sob c))
          (toChartW (isChartSobolev_restrict hU hWsubU (hw_sob h c)))).val
      have hLHS_sub0 := AEEqFun.coeFn_sub (toChartW h1).val (toChartW h0).val
      have hLsum := chartW_sum_val hV hp Finset.univ (fun c : κ =>
        B (toChartW (hD1_sob c)) (toChartW (isChartSobolev_restrict hU hWsubU (hw_sob h c))))
      have hLterm : ∀ᵐ y ∂volume.restrict V, ∀ c : κ,
          (B (toChartW (hD1_sob c))
            (toChartW (isChartSobolev_restrict hU hWsubU (hw_sob h c)))).val y =
            D1Fiber Φ c (y, w t₀ y) * w h y c := by
        rw [ae_all_iff]
        intro c
        filter_upwards [hB _ _,
          ae_restrict_of_ae_restrict_of_subset hVsubW
            (AEEqFun.coeFn_mk (fun y => D1Fiber Φ c (y, w t₀ y))
              (aestronglyMeasurable_of_isChartSobolev (hD1_sob c))),
          ae_restrict_of_ae_restrict_of_subset hVsubW
            (AEEqFun.coeFn_mk (fun y => w h y c)
              (aestronglyMeasurable_of_isChartSobolev
                (isChartSobolev_restrict hU hWsubU (hw_sob h c))))] with y hy hy1 hy2
        rw [hy]; dsimp only [toChartW]; rw [hy1, hy2]
      have hRsum1 := chartW_sum_val hV hp Finset.univ (fun c₁ : κ => ∑ c₂ : κ, Rterm c₁ c₂)
      have hRsum2 : ∀ᵐ y ∂volume.restrict V, ∀ c₁ : κ,
          (∑ c₂ : κ, Rterm c₁ c₂).val y = ∑ c₂ : κ, (Rterm c₁ c₂).val y := by
        rw [ae_all_iff]
        intro c₁
        exact chartW_sum_val hV hp Finset.univ (fun c₂ => Rterm c₁ c₂)
      have hRterm : ∀ᵐ y ∂volume.restrict V, ∀ c₁ c₂ : κ,
          (Rterm c₁ c₂).val y =
            w h y c₁ * w h y c₂ * remFiber Φ' c₁ c₂ (y, Sum.elim (w t₀ y) (w h y)) := by
        rw [ae_all_iff]; intro c₁; rw [ae_all_iff]; intro c₂
        filter_upwards [hB₂ _ _,
          ae_restrict_of_ae_restrict_of_subset hVsubW₁ (hB₁ _ _),
          ae_restrict_of_ae_restrict_of_subset hVsubW₁
            (AEEqFun.coeFn_mk (fun y => w h y c₁)
              (aestronglyMeasurable_of_isChartSobolev
                (isChartSobolev_restrict hU hW₁subU (hw_sob h c₁)))),
          ae_restrict_of_ae_restrict_of_subset (hVsubW₁.trans hW₁subW₂)
            (AEEqFun.coeFn_mk (fun y => w h y c₂)
              (aestronglyMeasurable_of_isChartSobolev
                (isChartSobolev_restrict hU hW₂subU (hw_sob h c₂)))),
          ae_restrict_of_ae_restrict_of_subset (hVsubW₁.trans hW₁subW₂)
            (AEEqFun.coeFn_mk (fun y => remFiber Φ' c₁ c₂ (y, Sum.elim (w t₀ y) (w h y)))
              (aestronglyMeasurable_of_isChartSobolev (hCrem c₁ c₂ h hh).1))]
          with y hy2 hy1 hmk1 hmk2 hmkr
        dsimp only [Rterm]
        rw [hy2, hy1]; dsimp only [toChartW]; rw [hmk1, hmk2, hmkr, mul_assoc]
      filter_upwards [hLHS_sub1, hLHS_sub0,
        AEEqFun.coeFn_mk (fun y => Φ (y, w (t₀ + h) y)) (aestronglyMeasurable_of_isChartSobolev h1),
        AEEqFun.coeFn_mk (fun y => Φ (y, w t₀ y)) (aestronglyMeasurable_of_isChartSobolev h0),
        hLsum, hLterm, hRsum1, hRsum2, hRterm, ae_restrict_mem hV.measurableSet]
        with y hs1 hs0 hmk1 hmk0 hLs hLt hRs1 hRs2 hRt hyV
      change ((toChartW h1 - toChartW h0).val - _ : PlaneCoord →ₘ[volume.restrict V] ℝ) y = _
      rw [hs1, Pi.sub_apply]
      change ((toChartW h1).val - (toChartW h0).val : PlaneCoord →ₘ[volume.restrict V] ℝ) y - _ = _
      rw [hs0, Pi.sub_apply, hLs, hRs1]
      have hLrw : (∑ c : κ, (B (toChartW (hD1_sob c))
          (toChartW (isChartSobolev_restrict hU hWsubU (hw_sob h c)))).val y) =
          ∑ c : κ, D1Fiber Φ' c (y, w t₀ y) * w h y c := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hLt c, hD1eq c _ (hQmem t₀ ht₀ y (hVsubU hyV))]
      have hRrw : (∑ c₁ : κ, (∑ c₂ : κ, Rterm c₁ c₂).val y) =
          ∑ c₁ : κ, ∑ c₂ : κ,
            w h y c₁ * w h y c₂ * remFiber Φ' c₁ c₂ (y, Sum.elim (w t₀ y) (w h y)) := by
        refine Finset.sum_congr rfl fun c₁ _ => ?_
        rw [hRs2 c₁]
        exact Finset.sum_congr rfl fun c₂ _ => hRt c₁ c₂
      rw [hLrw, hRrw]
      dsimp only [toChartW]
      rw [hmk1, hmk0, ← hΦ'onQ _ (hQmem (t₀ + h) ht_mem y (hVsubU hyV)),
        ← hΦ'onQ _ (hQmem t₀ ht₀ y (hVsubU hyV))]
      have hwadd : w (t₀ + h) y = w t₀ y + w h y := funext (hw_add t₀ h y)
      rw [hwadd]
      exact taylor_fiber_finite (hΦ'.of_le (by exact_mod_cast (by omega : 2 ≤ j + 2)))
        y (w t₀ y) (w h y)
    rw [hdiff_eq]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun c₁ _ => (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun c₂ _ => ?_
    dsimp only [Rterm]
    have hb2 := B₂.le_opNorm₂ (toChartW (isChartSobolev_restrict hU hW₁subU (hw_sob h c₁)))
      (B₁ (toChartW (isChartSobolev_restrict hU hW₂subU (hw_sob h c₂)))
        (toChartW (hCrem c₁ c₂ h hh).1))
    have hb1 := B₁.le_opNorm₂ (toChartW (isChartSobolev_restrict hU hW₂subU (hw_sob h c₂)))
      (toChartW (hCrem c₁ c₂ h hh).1)
    have hn1 : ‖toChartW (isChartSobolev_restrict hU hW₁subU (hw_sob h c₁))‖ ≤ Cw * ‖h‖ := by
      rw [norm_toChartW hW₁ hp]
      exact (chartSobolevNorm_restrict_le hU hW₁subU hp (hw_sob h c₁)).trans (hw_norm h c₁)
    have hn2 : ‖toChartW (isChartSobolev_restrict hU hW₂subU (hw_sob h c₂))‖ ≤ Cw * ‖h‖ := by
      rw [norm_toChartW hW₂ hp]
      exact (chartSobolevNorm_restrict_le hU hW₂subU hp (hw_sob h c₂)).trans (hw_norm h c₂)
    have hnr : ‖toChartW (hCrem c₁ c₂ h hh).1‖ ≤ Crem c₁ c₂ := by
      rw [norm_toChartW hW₂ hp]
      exact (hCrem c₁ c₂ h hh).2
    have hstep1 : ‖B₁ (toChartW (isChartSobolev_restrict hU hW₂subU (hw_sob h c₂)))
        (toChartW (hCrem c₁ c₂ h hh).1)‖ ≤ ‖B₁‖ * (Cw * ‖h‖) * Crem c₁ c₂ :=
      hb1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hn2 (norm_nonneg B₁)) hnr
        (norm_nonneg _) (mul_nonneg (norm_nonneg B₁) (mul_nonneg hCw (norm_nonneg h))))
    have hstep2 := hb2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hn1 (norm_nonneg B₂)) hstep1
      (norm_nonneg _) (mul_nonneg (norm_nonneg B₂) (mul_nonneg hCw (norm_nonneg h))))
    have hring : ‖B₂‖ * (Cw * ‖h‖) * (‖B₁‖ * (Cw * ‖h‖) * Crem c₁ c₂) =
        ‖B₂‖ * (Cw * (‖B₁‖ * (Cw * Crem c₁ c₂))) * ‖h‖ ^ 2 := by ring
    linarith
  refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
  filter_upwards [Metric.ball_mem_nhds (0 : E) (lt_min hδR (div_pos hε (by linarith : 0 < K + 1)))]
    with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  refine (hquad h (hh.trans_le (min_le_left _ _))).trans ?_
  rw [sq, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
  have hK1 : 0 < K + 1 := by linarith
  have hh2 : ‖h‖ < ε / (K + 1) := hh.trans_le (min_le_right _ _)
  have h1 : (K + 1) * ‖h‖ < ε := (lt_div_iff₀' hK1).mp hh2
  nlinarith [norm_nonneg h]

theorem contDiffOn_chartComp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set PlaneCoord} (hU : IsOpen U)
    {j : ℕ} {p : ℝ≥0∞} (hp : IsSobolevExponent p) (hc : ChartSobolevPointwiseCondition j 0 p)
    {w : E → PlaneCoord → κ → ℝ}
    (hw_add : ∀ t₁ t₂ y c, w (t₁ + t₂) y c = w t₁ y c + w t₂ y c)
    (hw_smul : ∀ (a : ℝ) t y c, w (a • t) y c = a * w t y c)
    (hw_cont : ∀ t, ContinuousOn (w t) U)
    (hw_sob : ∀ t c, IsChartSobolev U j p (fun y => w t y c))
    {Cw : ℝ} (hCw : 0 ≤ Cw)
    (hw_norm : ∀ t c, chartSobolevNorm U j p (fun y => w t y c) ≤ Cw * ‖t‖)
    {R : Set E} (hR : IsOpen R) {Ω Q : Set (PlaneCoord × (κ → ℝ))}
    (hΩ : IsOpen Ω) (hQ : IsCompact Q) (hQΩ : Q ⊆ Ω)
    (hQmem : ∀ t ∈ R, ∀ y ∈ U, (y, w t y) ∈ Q) :
    ∀ (r : ℕ) (V : Set PlaneCoord) (hV : IsOpen V) (_hVU : IsChartRelCompact V U)
      (Φ : PlaneCoord × (κ → ℝ) → ℝ) (_hΦ : ContDiffOn ℝ ((r + j + 2 : ℕ) : ℕ∞) Φ Ω),
      letI := chartWNormedAddCommGroup (U := V) (k := j) (p := p) hV hp
      letI := chartWNormedSpace (U := V) (k := j) (p := p) hV hp
      ContDiffOn ℝ r (chartComp V j p w Φ) R := by
  intro r
  induction r with
  | zero =>
    intro V hV hVU Φ hΦ
    letI := chartWNormedAddCommGroup (U := V) (k := j) (p := p) hV hp
    letI := chartWNormedSpace (U := V) (k := j) (p := p) hV hp
    obtain ⟨W, hW, hVW, hWU⟩ := exists_intermediate_relCompact hU hVU
    letI := chartWNormedAddCommGroup (U := W) (k := j) (p := p) hW hp
    letI := chartWNormedSpace (U := W) (k := j) (p := p) hW hp
    obtain ⟨B, hB, -⟩ := exists_mulCLM hW hV hVW j p hp hc
    have hWsubU : W ⊆ U := subset_closure.trans hWU.2
    have hLw_ex : ∀ c : κ, ∃ L : E →L[ℝ] ChartW W j p,
        ∀ t, L t = toChartW (isChartSobolev_restrict hU hWsubU (hw_sob t c)) := fun c =>
      exists_linearCLM_chartW hW hp (fun t y => w t y c)
        (fun t₁ t₂ y => hw_add t₁ t₂ y c) (fun a t y => hw_smul a t y c)
        (fun t => isChartSobolev_restrict hU hWsubU (hw_sob t c))
        (fun t => (chartSobolevNorm_restrict_le hU hWsubU hp (hw_sob t c)).trans (hw_norm t c))
    choose Lw hLw using hLw_ex
    rw [Nat.cast_zero, contDiffOn_zero]
    intro t₀ ht₀
    have hΦ0 : ContDiffOn ℝ ((j + 2 : ℕ) : ℕ∞) Φ Ω := by simpa using hΦ
    exact (hasFDerivAt_chartComp hU hW hV hVW hWU hp hc hw_add hw_cont hw_sob hCw hw_norm
      hR hΩ hQ hQΩ hQmem hΦ0 B hB Lw hLw ht₀).continuousAt.continuousWithinAt
  | succ r ih =>
    intro V hV hVU Φ hΦ
    letI := chartWNormedAddCommGroup (U := V) (k := j) (p := p) hV hp
    letI := chartWNormedSpace (U := V) (k := j) (p := p) hV hp
    obtain ⟨W, hW, hVW, hWU⟩ := exists_intermediate_relCompact hU hVU
    letI := chartWNormedAddCommGroup (U := W) (k := j) (p := p) hW hp
    letI := chartWNormedSpace (U := W) (k := j) (p := p) hW hp
    obtain ⟨B, hB, -⟩ := exists_mulCLM hW hV hVW j p hp hc
    have hWsubU : W ⊆ U := subset_closure.trans hWU.2
    have hLw_ex : ∀ c : κ, ∃ L : E →L[ℝ] ChartW W j p,
        ∀ t, L t = toChartW (isChartSobolev_restrict hU hWsubU (hw_sob t c)) := fun c =>
      exists_linearCLM_chartW hW hp (fun t y => w t y c)
        (fun t₁ t₂ y => hw_add t₁ t₂ y c) (fun a t y => hw_smul a t y c)
        (fun t => isChartSobolev_restrict hU hWsubU (hw_sob t c))
        (fun t => (chartSobolevNorm_restrict_le hU hWsubU hp (hw_sob t c)).trans (hw_norm t c))
    choose Lw hLw using hLw_ex
    have hΦ2 : ContDiffOn ℝ ((j + 2 : ℕ) : ℕ∞) Φ Ω :=
      hΦ.of_le (by exact_mod_cast (by omega : j + 2 ≤ r + 1 + j + 2))
    have hfd : ∀ t₀ ∈ R, HasFDerivAt (chartComp V j p w Φ)
        (∑ c : κ, (B (chartComp W j p w (D1Fiber Φ c) t₀)).comp (Lw c)) t₀ := fun t₀ ht₀ =>
      hasFDerivAt_chartComp hU hW hV hVW hWU hp hc hw_add hw_cont hw_sob hCw hw_norm
        hR hΩ hQ hQΩ hQmem hΦ2 B hB Lw hLw ht₀
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hR.uniqueDiffOn]
    refine ⟨fun t₀ ht₀ => (hfd t₀ ht₀).differentiableAt.differentiableWithinAt,
      fun h => absurd h (WithTop.natCast_ne_top r), ?_⟩
    have hcd : ContDiffOn ℝ r (fun t₀ : E =>
        ∑ c : κ, ((ContinuousLinearMap.compL ℝ E (ChartW W j p) (ChartW V j p)).flip (Lw c))
          (B (chartComp W j p w (D1Fiber Φ c) t₀))) R := by
      refine ContDiffOn.sum fun c _ => ?_
      have hΦ1 : ContDiffOn ℝ (((r + j + 2) + 1 : ℕ) : ℕ∞) Φ Ω :=
        hΦ.of_le (by exact_mod_cast (by omega : (r + j + 2) + 1 ≤ r + 1 + j + 2))
      have hterm := ih W hW hWU (D1Fiber Φ c) (contDiffOn_D1Fiber_finite hΩ hΦ1 c)
      exact (((ContinuousLinearMap.compL ℝ E (ChartW W j p) (ChartW V j p)).flip
        (Lw c)).contDiff.of_le (mod_cast le_top)).comp_contDiffOn
        ((B.contDiff.of_le (mod_cast le_top)).comp_contDiffOn hterm)
    refine hcd.congr fun t₀ ht₀ => ?_
    rw [fderivWithin_of_isOpen hR ht₀, (hfd t₀ ht₀).fderiv]
    rfl

end ChartNem

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar
