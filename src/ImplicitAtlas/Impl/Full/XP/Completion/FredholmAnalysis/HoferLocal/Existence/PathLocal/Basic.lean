import ImplicitAtlas.Specs.Full.EL.FloerHoferOrientation
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerDerivative.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Open.Closeness
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Open.Main
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Basic

/-!
# Local geometric transport along a short Floer path (Pardon §C.13.2, (C.13.4))

Given a continuous path `γ : unitInterval → FloerStage T p q k δ R` and a time `a : unitInterval`,
we pull a sufficiently short convex neighbourhood `U ∋ a` into a geometric local trivialization
around `(γ a).includeData`, normalize the fibre transports at the starting endpoint `s ∈ U`, and
use model comparison and operator-norm continuity to construct `FloerTransport m m'` for any two
modelled data `m, m'` at times `s, t ∈ U` (in either order).
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.PathLocal.Basic

open Filter Topology MeasureTheory Set Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Open
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped Manifold ContDiff

/-! ### Conjugation construction -/

/-- Canonical `Conjugation` witness for a Fredholm operator conjugated by continuous linear
equivalences `e` and `f`. -/
private def mkConjugation {W₁ Y₁ W Y : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : W₁ →L[ℝ] Y₁) (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y) (hD : fredholmCondition D) :
    Conjugation D e f where
  ker :=
    { toFun := fun a => ⟨e a.1, by
        have ha : D a.1 = 0 := a.2
        change f (D (e.symm (e a.1))) = 0
        rw [e.symm_apply_apply, ha, map_zero]⟩
      invFun := fun b => ⟨e.symm b.1, by
        have hb : f (D (e.symm b.1)) = 0 := b.2
        exact f.injective (hb.trans (map_zero f).symm)⟩
      map_add' := fun a b => Subtype.ext (map_add e a.1 b.1)
      map_smul' := fun r a => Subtype.ext (map_smul e r a.1)
      left_inv := fun a => Subtype.ext (e.symm_apply_apply a.1)
      right_inv := fun b => Subtype.ext (e.apply_symm_apply b.1) }
  ker_apply := fun _ => rfl
  coker :=
    let toF : operatorCokernel D →ₗ[ℝ] operatorCokernel (conjugated D e f) :=
      Submodule.liftQ (LinearMap.range D.toLinearMap)
        ((LinearMap.range (conjugated D e f).toLinearMap).mkQ.comp f.toLinearMap)
        (by
          rintro _ ⟨w, rfl⟩
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          refine ⟨e w, ?_⟩
          change f (D (e.symm (e w))) = f (D w)
          rw [e.symm_apply_apply])
    let invF : operatorCokernel (conjugated D e f) →ₗ[ℝ] operatorCokernel D :=
      Submodule.liftQ (LinearMap.range (conjugated D e f).toLinearMap)
        ((LinearMap.range D.toLinearMap).mkQ.comp f.symm.toLinearMap)
        (by
          rintro _ ⟨w, rfl⟩
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          refine ⟨e.symm w, ?_⟩
          change D (e.symm w) = f.symm (f (D (e.symm w)))
          rw [f.symm_apply_apply])
    LinearEquiv.ofLinear toF invF
      (LinearMap.ext fun z => by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        change Submodule.Quotient.mk (f (f.symm y)) = Submodule.Quotient.mk y
        rw [f.apply_symm_apply])
      (LinearMap.ext fun z => by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        change Submodule.Quotient.mk (f.symm (f y)) = Submodule.Quotient.mk y
        rw [f.symm_apply_apply])
  coker_apply := fun _ => rfl
  fredholm := fredholmCondition_conj e.symm f.symm D hD

/-! ### Representative invariance under a.e. equality -/

private theorem source_rel_ae_eq {x : FloerOperatorDatum} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (m : FloerSourceModel x W) {w : W} {ξ₁ ξ₂ : FloerAlong x.raw}
    (h₁ : m.rel w ξ₁) (h₂ : m.rel w ξ₂) : ∀ᵐ y : PlaneCoord, ξ₁ y = ξ₂ y := by
  have hsub : m.rel (w + (-1 : ℝ) • w) (ξ₁ + (-1 : ℝ) • ξ₂) :=
    m.isRealization.rel_add _ _ _ _ h₁ (m.isRealization.rel_smul (-1) w ξ₂ h₂)
  rw [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_self] at hsub
  have hmem : ξ₁ - ξ₂ ∈ (sourceSpace m.choice).sub := m.isRealization.rep_mem _ _ hsub
  have hnrm : (sourceSpace m.choice).nrm (ξ₁ - ξ₂) = 0 := by
    have := m.isRealization.norm_rep _ _ hsub
    simpa using this.symm
  have hlim := (source_controlled m.choice).limit (fun _ => ξ₁ - ξ₂) (fun _ => hmem)
    (fun n => by rw [hnrm]; positivity)
  filter_upwards [hlim] with y hy
  have hzero : (ξ₁ - ξ₂) y = 0 := by
    by_contra hne
    have hpos : 0 < ‖(ξ₁ - ξ₂) y‖ := norm_pos_iff.mpr hne
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy (‖(ξ₁ - ξ₂) y‖) hpos
    have hlt := hN N le_rfl
    rw [dist_zero_right] at hlt
    exact lt_irrefl _ hlt
  exact sub_eq_zero.mp hzero

private theorem target_rel_ae_eq {x : FloerOperatorDatum} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (m : FloerTargetModel x Y) {w : Y} {η₁ η₂ : FloerForms x.raw}
    (h₁ : m.rel w η₁) (h₂ : m.rel w η₂) : ∀ᵐ y : PlaneCoord, η₁ y = η₂ y := by
  have hsub : m.rel (w + (-1 : ℝ) • w) (η₁ + (-1 : ℝ) • η₂) :=
    m.isRealization.rel_add _ _ _ _ h₁ (m.isRealization.rel_smul (-1) w η₂ h₂)
  rw [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_self] at hsub
  have hmem : η₁ - η₂ ∈ (targetSpace m.choice).sub := m.isRealization.rep_mem _ _ hsub
  have hnrm : (targetSpace m.choice).nrm (η₁ - η₂) = 0 := by
    have := m.isRealization.norm_rep _ _ hsub
    simpa using this.symm
  have hlim := (target_controlled m.choice).limit (fun _ => η₁ - η₂) (fun _ => hmem)
    (fun n => by rw [hnrm]; positivity)
  filter_upwards [hlim] with y hy
  have hzero : (η₁ - η₂) y = 0 := by
    by_contra hne
    have hpos : 0 < ‖(η₁ - η₂) y‖ := norm_pos_iff.mpr hne
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy (‖(η₁ - η₂) y‖) hpos
    have hlt := hN N le_rfl
    rw [dist_zero_right] at hlt
    exact lt_irrefl _ hlt
  exact sub_eq_zero.mp hzero

private theorem source_rel_congr_ae {x : FloerOperatorDatum} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (m : FloerSourceModel x W) {w : W} {ξ₁ ξ₂ : FloerAlong x.raw}
    (h₁ : m.rel w ξ₁) (hae : ∀ᵐ y : PlaneCoord, ξ₁ y = ξ₂ y) : m.rel w ξ₂ := by
  have hzero : ∀ᵐ y : PlaneCoord, (ξ₂ - ξ₁) y = 0 := by
    filter_upwards [hae] with y hy
    simp [Pi.sub_apply, hy]
  have hmem0 : ξ₂ - ξ₁ ∈ (sourceSpace m.choice).sub :=
    ((Seminorm.alongSeminorm x m.choice x.raw.k).1 (ξ₂ - ξ₁) hzero).1
  have hmem₂ : ξ₂ ∈ m.choice.sourceCarrier := by
    have hadd := (sourceSpace m.choice).sub.add_mem (m.isRealization.rep_mem _ _ h₁) hmem0
    have heq : ξ₁ + (ξ₂ - ξ₁) = ξ₂ := add_sub_cancel ξ₁ ξ₂
    rwa [heq] at hadd
  exact m.ae_rep w ξ₁ ξ₂ h₁ hae hmem₂

private theorem target_rel_congr_ae {x : FloerOperatorDatum} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (m : FloerTargetModel x Y) {w : Y} {η₁ η₂ : FloerForms x.raw}
    (h₁ : m.rel w η₁) (hae : ∀ᵐ y : PlaneCoord, η₁ y = η₂ y) : m.rel w η₂ := by
  have hzero : ∀ᵐ y : PlaneCoord, (η₂ - η₁) y = 0 := by
    filter_upwards [hae] with y hy
    simp [Pi.sub_apply, hy]
  have hzero_shift : ∀ᵐ y : PlaneCoord, (η₂ - η₁) (y + planeDir 0) = 0 :=
    (measurePreserving_add_right volume (planeDir 0)).quasiMeasurePreserving.ae hzero
  have hmem0 : η₂ - η₁ ∈ m.choice.targetCarrier := by
    rw [mem_targetCarrier_iff]
    refine ⟨?_, ?_, fun d => ?_⟩
    · filter_upwards [hzero, hzero_shift] with y h1 h2
      rw [h1, h2]
    · filter_upwards [hzero] with y hy v
      rw [hy]
      simp
    · exact ((Seminorm.alongSeminorm x m.choice (x.raw.k - 1)).1 (component x d (η₂ - η₁))
        (by filter_upwards [hzero] with y hy; simp [component, hy])).1
  have hmem₂ : η₂ ∈ m.choice.targetCarrier := by
    have hadd := target_add m.choice (m.isRealization.rep_mem _ _ h₁) hmem0
    have heq : η₁ + (η₂ - η₁) = η₂ := add_sub_cancel η₁ η₂
    rwa [heq] at hadd
  exact m.ae_rep w η₁ η₂ h₁ hae hmem₂

/-! ### Cast and continuity helpers -/

private theorem includeData_eq_of_eq {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {R₁ R₂ : ℕ} (s₁ : FloerStage T p q k δ R₁) (s₂ : FloerStage T p q k δ R₂)
    (hp : s₁.path = s₂.path) (hm : s₁.map = s₂.map) :
    s₁.includeData.1 = s₂.includeData.1 := by
  cases s₁; cases s₂; dsimp only at hp hm; subst hp hm; rfl

private theorem isFloerLinearizationOn_cast {x₁ x₂ : FloerOperatorDatum} (h : x₁ = x₂)
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ms : FloerSourceModel x₁ W} {mt : FloerTargetModel x₁ Y} {D : W →L[ℝ] Y}
    (hD : IsFloerLinearizationOn ms mt D) :
    IsFloerLinearizationOn (h ▸ ms) (h ▸ mt) D := by
  subst h; exact hD

private theorem source_rel_uncast {x₁ x₂ : FloerOperatorDatum} (h : x₁ = x₂)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {m : FloerSourceModel x₁ W} {w : W} {ξ₁ : FloerAlong x₁.raw} {ξ₂ : FloerAlong x₂.raw}
    (hξ : HEq ξ₁ ξ₂) (hrel : (h ▸ m).rel w ξ₂) : m.rel w ξ₁ := by
  subst h
  cases eq_of_heq hξ
  exact hrel

private theorem target_rel_uncast {x₁ x₂ : FloerOperatorDatum} (h : x₁ = x₂)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {m : FloerTargetModel x₁ Y} {w : Y} {η₁ : FloerForms x₁.raw} {η₂ : FloerForms x₂.raw}
    (hη : HEq η₁ η₂) (hrel : (h ▸ m).rel w η₂) : m.rel w η₁ := by
  subst h
  cases eq_of_heq hη
  exact hrel

private def metric_t2Space (α : Type*) [MetricSpace α] : T2Space α :=
  ⟨fun x y hxy => by
    have hpos : 0 < dist x y := dist_pos.mpr hxy
    refine ⟨ball x (dist x y / 2), ball y (dist x y / 2), isOpen_ball, isOpen_ball,
      mem_ball_self (half_pos hpos), mem_ball_self (half_pos hpos), ?_⟩
    rw [Set.disjoint_left]
    intro z hzx hzy
    have h1 := dist_triangle x z y
    rw [mem_ball, dist_comm] at hzx
    rw [mem_ball] at hzy
    linarith⟩

private def real_locallyCompactSpace : LocallyCompactSpace ℝ :=
  LocallyCompactSpace.of_hasBasis (fun x => Metric.nhds_basis_closedBall (x := x))
    (fun x r _ => by rw [Real.closedBall_eq_Icc]; exact isCompact_Icc)

private theorem continuousAt_clm_comp {α : Type*} [TopologicalSpace α]
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : α → (F →L[ℝ] G)} {g : α → (E →L[ℝ] F)} {a : α}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) :
    ContinuousAt (fun x => (f x).comp (g x)) a := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  set M : ℝ := max (‖f a‖ + 1) (‖g a‖ + 1)
  have hM : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set δ : ℝ := min 1 (ε / (2 * M))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hf' : ∀ᶠ x in 𝓝 a, ‖f x - f a‖ < δ := by
    filter_upwards [Metric.tendsto_nhds.mp hf δ hδ] with x hx
    rwa [dist_eq_norm] at hx
  have hg' : ∀ᶠ x in 𝓝 a, ‖g x - g a‖ < δ := by
    filter_upwards [Metric.tendsto_nhds.mp hg δ hδ] with x hx
    rwa [dist_eq_norm] at hx
  filter_upwards [hf', hg'] with x hfx hgx
  rw [dist_eq_norm]
  have hsplit : (f x).comp (g x) - (f a).comp (g a) =
      (f x - f a).comp (g x) + (f a).comp (g x - g a) := by
    ext v; simp [map_sub]
  rw [hsplit]
  have hgx_le : ‖g x‖ ≤ M := by
    have h1 : ‖g x‖ ≤ ‖g a‖ + ‖g x - g a‖ := norm_le_insert' (g x) (g a)
    have h2 : δ ≤ 1 := min_le_left _ _
    exact le_trans (by linarith) (le_max_right _ _)
  have hfa_le : ‖f a‖ ≤ M := le_trans (by linarith) (le_max_left _ _)
  have hδ_le : δ ≤ ε / (2 * M) := min_le_right _ _
  have h1 : ‖(f x - f a).comp (g x)‖ ≤ ‖f x - f a‖ * ‖g x‖ :=
    ContinuousLinearMap.opNorm_comp_le _ _
  have h2 : ‖(f a).comp (g x - g a)‖ ≤ ‖f a‖ * ‖g x - g a‖ :=
    ContinuousLinearMap.opNorm_comp_le _ _
  have h3 : ‖f x - f a‖ * ‖g x‖ < δ * M := by
    calc ‖f x - f a‖ * ‖g x‖ ≤ ‖f x - f a‖ * M :=
          mul_le_mul_of_nonneg_left hgx_le (norm_nonneg _)
      _ < δ * M := mul_lt_mul_of_pos_right hfx hM
  have h4 : ‖f a‖ * ‖g x - g a‖ < M * δ := by
    calc ‖f a‖ * ‖g x - g a‖ ≤ M * ‖g x - g a‖ :=
          mul_le_mul_of_nonneg_right hfa_le (norm_nonneg _)
      _ < M * δ := mul_lt_mul_of_pos_left hgx hM
  have h5 : δ * M ≤ ε / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hδ_le hM.le
    have hEq : ε / (2 * M) * M = ε / 2 := by field_simp; ring
    linarith
  exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)

private theorem continuousAt_ring_inverse_clm {α : Type*} [TopologicalSpace α]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {B : α → (E →L[ℝ] E)} {a : α} (hB : ContinuousAt B a) (hu : IsUnit (B a)) :
    ContinuousAt (fun z => Ring.inverse (B z)) a := by
  obtain ⟨u, hu'⟩ := hu
  have hcd : ContDiffAt ℝ ∞ Ring.inverse (B a) := by
    rw [← hu']
    exact contDiffAt_ring_inverse ℝ u
  exact hcd.continuousAt.comp hB

/-! ### Joint continuity along a continuous stage path -/

private theorem continuous_stage_eval {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {γ : unitInterval → FloerStage T p q k δ R}
    (hγ : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) γ) :
    Continuous (fun z : unitInterval × PlaneCoord => floerPoint (γ z.1).map z.2) := by
  haveI := T.σ.manifold
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI : FiniteDimensional ℝ T.E := ((γ 0).path.J 0).finite
  haveI : LocallyCompactSpace ℝ := real_locallyCompactSpace
  haveI : ProperSpace T.E := FiniteDimensional.proper ℝ T.E
  rw [continuous_iff_continuousAt]
  rintro ⟨τ₀, y₀⟩
  rw [ContinuousAt, _root_.tendsto_nhds]
  intro N hN hm₀
  set m₀ : T.M := floerPoint (γ τ₀).map y₀
  set c := extChartAt T.I m₀
  have hm₀_src : m₀ ∈ c.source := mem_extChartAt_source m₀
  set w₀ : T.E := c m₀
  have hw₀_tgt : w₀ ∈ c.target := c.map_source hm₀_src
  have hN'_open : IsOpen (c.target ∩ c.symm ⁻¹' N) :=
    (continuousOn_extChartAt_symm (I := T.I) m₀).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := T.I) m₀) hN
  have hw₀_mem : w₀ ∈ c.target ∩ c.symm ⁻¹' N := by
    refine ⟨hw₀_tgt, ?_⟩
    change c.symm (c m₀) ∈ N
    rwa [c.left_inv hm₀_src]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hN'_open w₀ hw₀_mem
  set K : Set T.M := c.symm '' closedBall w₀ (r / 2)
  have hK_sub_tgt : closedBall w₀ (r / 2) ⊆ c.target := fun w hw =>
    (hball (closedBall_subset_ball (half_lt_self hr) hw)).1
  have hK_sub_N : K ⊆ N := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hball (closedBall_subset_ball (half_lt_self hr) hw)).2
  have hK_compact : IsCompact K :=
    (isCompact_closedBall w₀ (r / 2)).image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := T.I) m₀).mono hK_sub_tgt)
  have hK_closed : IsClosed K := hK_compact.isClosed
  set W : Set (T.M × T.M) := (N ×ˢ N) ∪ (Kᶜ ×ˢ univ)
  have hW_open : IsOpen W := (hN.prod hN).union (hK_closed.isOpen_compl.prod isOpen_univ)
  have hW_diag : ∀ m : T.M, (m, m) ∈ W := fun m => by
    by_cases hm : m ∈ K
    · exact Or.inl ⟨hK_sub_N hm, hK_sub_N hm⟩
    · exact Or.inr ⟨hm, mem_univ _⟩
  have hunif := Open.unif (γ τ₀) W hW_open hW_diag
  have hγ_view : @Continuous unitInterval (FloerPair T p q) inferInstance
      (tau T p q k δ) (fun τ => (γ τ).view) := by
    letI := FloerStage.standard T p q k δ R
    letI := tau T p q k δ
    exact continuous_induced_dom.comp hγ
  have hτ_ev : ∀ᶠ τ in 𝓝 τ₀, ∀ y : PlaneCoord,
      (floerPoint (γ τ₀).map y, floerPoint (γ τ).map y) ∈ W := by
    have h1 := (@Continuous.tendsto _ _ _ (tau T p q k δ) _ hγ_view τ₀).eventually hunif
    filter_upwards [h1] with τ hτ y
    exact hτ true y
  set A : Set T.M := c.source ∩ c ⁻¹' ball w₀ (r / 2)
  have hA_open : IsOpen A :=
    (continuousOn_extChartAt (I := T.I) m₀).isOpen_inter_preimage
      (isOpen_extChartAt_source (I := T.I) m₀) isOpen_ball
  have hA_sub_K : A ⊆ K := fun m hm =>
    ⟨c m, ball_subset_closedBall hm.2, c.left_inv hm.1⟩
  have hy_cont : Continuous (fun y : PlaneCoord => floerPoint (γ τ₀).map y) :=
    Tube.outward_cont (γ τ₀).map true
  have hy_ev : ∀ᶠ y in 𝓝 y₀, floerPoint (γ τ₀).map y ∈ K := by
    have hmemA : m₀ ∈ A := ⟨hm₀_src, mem_ball_self (half_pos hr)⟩
    filter_upwards [(hy_cont.tendsto y₀).eventually (hA_open.mem_nhds hmemA)] with y hy
    exact hA_sub_K hy
  rw [nhds_prod_eq]
  filter_upwards [hτ_ev.prod_mk hy_ev] with ⟨τ, y⟩ ⟨hτ, hyK⟩
  rcases hτ y with ⟨_, hmemN⟩ | ⟨hnotK, _⟩
  · exact hmemN
  · exact absurd hyK hnotK

attribute [local irreducible] cJ

private theorem continuousOn_stage_cJ {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {γ : unitInterval → FloerStage T p q k δ R}
    (hγ : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) γ)
    (b : T.M) :
    ContinuousOn (fun r : unitInterval × ℝ × T.E => cJ (γ r.1).path b r.2.1 r.2.2)
      (univ ×ˢ (univ ×ˢ (extChartAt T.I b).target)) := by
  haveI := T.σ.manifold
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI : FiniteDimensional ℝ T.E := ((γ 0).path.J 0).finite
  haveI : T2Space T.E := metric_t2Space T.E
  haveI : LocallyCompactSpace ℝ := real_locallyCompactSpace
  haveI : CompleteSpace T.E := FiniteDimensional.complete ℝ T.E
  haveI : ProperSpace T.E := FiniteDimensional.proper ℝ T.E
  set c := extChartAt T.I b
  have hγ_view : @Continuous unitInterval (FloerPair T p q) inferInstance
      (tau T p q k δ) (fun τ => (γ τ).view) := by
    letI := FloerStage.standard T p q k δ R
    letI := tau T p q k δ
    exact continuous_induced_dom.comp hγ
  intro ⟨τ₀, s₀, w₀⟩ hr₀
  have hw₀ : w₀ ∈ c.target := hr₀.2.2
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨rt, hrt, htb⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := T.I) b) w₀ hw₀
  have hcJ0 : ContinuousAt (fun p : ℝ × T.E => cJ (γ τ₀).path b p.1 p.2) (s₀, w₀) :=
    (cJ_contOn (γ τ₀) b).continuousAt
      ((isOpen_univ.prod (isOpen_extChartAt_target (I := T.I) b)).mem_nhds ⟨mem_univ _, hw₀⟩)
  obtain ⟨d, hd0, hdd⟩ := Metric.continuousAt_iff.1 hcJ0 (ε / 2) (half_pos hε)
  set r' : ℝ := min (d / 2) (rt / 2)
  have hr'0 : 0 < r' := lt_min (half_pos hd0) (half_pos hrt)
  have hr'd : r' < d := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hd0)
  have hr't : r' < rt := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hrt)
  set bE := Module.finBasis ℝ T.E
  obtain ⟨C, hC, hop⟩ := bE.exists_opNorm_le (F := T.E)
  set η : ℝ := ε / (4 * C)
  have hη0 : 0 < η := by positivity
  set Kj : Set (ℝ × T.E) := Icc (s₀ - r') (s₀ + r') ×ˢ closedBall w₀ r'
  have hKjc : IsCompact Kj := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKjt : ∀ z ∈ Kj, z.2 ∈ c.target := fun z hz => htb (closedBall_subset_ball hr't hz.2)
  have hj_ev : ∀ i, ∀ᶠ τ in 𝓝 τ₀, ∀ z ∈ Kj,
      ‖cJ (γ τ).path b z.1 z.2 (bE i) - cJ (γ τ₀).path b z.1 z.2 (bE i)‖ < η := by
    intro i
    have hbas : FloerBasic k δ (fun _ => Set.univ) 0
        {z : FloerPair T p q | ∀ y ∈ Kj,
          ‖iteratedFDeriv ℝ 0 (z.1.jCoord b (bE i)) y -
            iteratedFDeriv ℝ 0 ((γ τ₀).path.jCoord b (bE i)) y‖ < η} :=
      FloerBasic.j (γ τ₀).path b (bE i) 0 Kj hKjc hKjt η hη0
    have hmem : (γ τ₀).view ∈ {z : FloerPair T p q | ∀ y ∈ Kj,
        ‖iteratedFDeriv ℝ 0 (z.1.jCoord b (bE i)) y -
          iteratedFDeriv ℝ 0 ((γ τ₀).path.jCoord b (bE i)) y‖ < η} := by
      intro y _
      show ‖iteratedFDeriv ℝ 0 ((γ τ₀).path.jCoord b (bE i)) y -
        iteratedFDeriv ℝ 0 ((γ τ₀).path.jCoord b (bE i)) y‖ < η
      rw [sub_self, norm_zero]
      exact hη0
    have hnb := (@Continuous.tendsto _ _ _ (tau T p q k δ) _ hγ_view τ₀).eventually
      (basic_mem_nb hbas hmem)
    filter_upwards [hnb] with τ hτ z hz
    have h0 := hτ z hz
    have hle := ContinuousMultilinearMap.le_opNorm
      (iteratedFDeriv ℝ 0 ((γ τ).path.jCoord b (bE i)) z -
        iteratedFDeriv ℝ 0 ((γ τ₀).path.jCoord b (bE i)) z) Fin.elim0
    simp only [Fintype.prod_empty, mul_one] at hle
    have hlt := hle.trans_lt h0
    rw [ContinuousMultilinearMap.sub_apply, iteratedFDeriv_zero_apply,
      iteratedFDeriv_zero_apply] at hlt
    change ‖(γ τ).path.jCoord b (bE i) (z.1, z.2) -
      (γ τ₀).path.jCoord b (bE i) (z.1, z.2)‖ < η at hlt
    rwa [jCoord_cJ, jCoord_cJ] at hlt
  have hj_all : ∀ᶠ τ in 𝓝 τ₀, ∀ z ∈ Kj,
      ‖cJ (γ τ).path b z.1 z.2 - cJ (γ τ₀).path b z.1 z.2‖ ≤ C * η := by
    filter_upwards [Filter.eventually_all.2 hj_ev] with τ hτ z hz
    exact hop (u := cJ (γ τ).path b z.1 z.2 - cJ (γ τ₀).path b z.1 z.2) hη0.le fun i =>
      (hτ i z hz).le
  have hsw_ev : ∀ᶠ p : ℝ × T.E in 𝓝 (s₀, w₀), p ∈ Kj ∧ dist p (s₀, w₀) < d := by
    have h1 : ∀ᶠ s in 𝓝 s₀, s ∈ Ioo (s₀ - r') (s₀ + r') :=
      isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    have h2 : ∀ᶠ w in 𝓝 w₀, w ∈ ball w₀ r' := isOpen_ball.mem_nhds (mem_ball_self hr'0)
    rw [nhds_prod_eq]
    filter_upwards [h1.prod_mk h2] with ⟨s, w⟩ ⟨hs, hw⟩
    refine ⟨⟨⟨hs.1.le, hs.2.le⟩, ball_subset_closedBall hw⟩, ?_⟩
    rw [Prod.dist_eq]
    refine max_lt ?_ (lt_trans (mem_ball.1 hw) hr'd)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [nhds_prod_eq]
  filter_upwards [hj_all.prod_mk hsw_ev] with ⟨τ, s, w⟩ ⟨hτ, hmemKj, hdist⟩
  have h1 : dist (cJ (γ τ).path b s w) (cJ (γ τ₀).path b s w) ≤ ε / 4 := by
    rw [dist_eq_norm]
    refine (hτ (s, w) hmemKj).trans ?_
    have hCne : C ≠ 0 := hC.ne'
    have hEq : C * η = ε / 4 := by
      dsimp only [η]
      field_simp
      ring
    linarith
  have h2 : dist (cJ (γ τ₀).path b s w) (cJ (γ τ₀).path b s₀ w₀) < ε / 2 := hdd hdist
  exact lt_of_le_of_lt (dist_triangle _ _ _) (by linarith)

/-! ### Main theorem -/

theorem proved :
    ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ) (R : ℕ)
      (γ : unitInterval → FloerStage T p q k δ R),
      @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
        (FloerStage.standard T p q k δ R) γ →
      ∀ a : unitInterval, ∃ U : Set unitInterval, IsOpen U ∧ a ∈ U ∧
        ∀ s ∈ U, ∀ t ∈ U, ∀ (m m' : FloerModelledDatum T p q k δ),
          m.stage.path = (γ s).path → m.stage.map = (γ s).map →
          m'.stage.path = (γ t).path → m'.stage.map = (γ t).map →
          Nonempty (FloerTransport m m') := by
  intro T p q k δ R γ hγ a
  haveI := T.σ.manifold
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI : FiniteDimensional ℝ T.E := ((γ a).path.J 0).finite
  haveI : T2Space T.E := metric_t2Space T.E
  haveI : LocallyCompactSpace ℝ := real_locallyCompactSpace
  haveI : CompleteSpace T.E := FiniteDimensional.complete ℝ T.E
  haveI : ProperSpace T.E := FiniteDimensional.proper ℝ T.E
  letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
  set x₀ : FloerParameterFiber T p q k δ := (γ a).includeData with hx₀_def
  obtain ⟨V, hVopen, hx₀V, ⟨g⟩⟩ := Trivialization.proved T p q k δ x₀
  have hγ_fib : Continuous (fun u : unitInterval => (γ u).includeData) := by
    letI := FloerStage.standard T p q k δ R
    exact FloerStage.continuous_includeData.comp hγ
  have hpre_open : IsOpen ((fun u : unitInterval => (γ u).includeData) ⁻¹' V) :=
    hVopen.preimage hγ_fib
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hpre_open a hx₀V
  -- Choose linearized operators on the trivialization models over V
  have hEx : ∀ x : V, ∃ A : g.toTrivialization.Ws x →L[ℝ] g.toTrivialization.Ys x,
      IsFloerLinearizationOn (g.toTrivialization.srcModel x)
        (g.toTrivialization.tgtModel x) A ∧ fredholmCondition A := by
    intro x
    obtain ⟨_, _, A, hA, hFred⟩ :=
      FloerDerivative.onModels x.1.1 (g.toTrivialization.Ws x) (g.toTrivialization.Ys x)
        (g.toTrivialization.srcModel x) (g.toTrivialization.tgtModel x)
    exact ⟨A, hA, hFred⟩
  choose D hD hFred using hEx
  have hDcont : Continuous (fun x : V => g.toTrivialization.pull D x) :=
    Operator.proved T p q k δ x₀ V hVopen hx₀V g D hD
  have hDfred : ∀ x : V, fredholmCondition (g.toTrivialization.pull D x) := fun x =>
    fredholmCondition_conj (g.toTrivialization.srcIso x) (g.toTrivialization.tgtIso x)
      (D x) (hFred x)
  -- Return the open ball U = ball a r in unitInterval
  refine ⟨ball a r, isOpen_ball, mem_ball_self hr, ?_⟩
  intro s hs t ht m m' hm_path hm_map hm'_path hm'_map
  -- Affine reparametrization α : unitInterval → unitInterval from s to t inside ball a r
  have hα_mem : ∀ τ : unitInterval, (1 - (τ : ℝ)) * (s : ℝ) + (τ : ℝ) * (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro τ
    have hτ0 : 0 ≤ (τ : ℝ) := τ.2.1
    have hτ1 : 0 ≤ 1 - (τ : ℝ) := sub_nonneg.mpr τ.2.2
    constructor
    · nlinarith [s.2.1, t.2.1]
    · nlinarith [s.2.2, t.2.2]
  let α : unitInterval → unitInterval := fun τ =>
    ⟨(1 - (τ : ℝ)) * (s : ℝ) + (τ : ℝ) * (t : ℝ), hα_mem τ⟩
  have hα_cont : Continuous α := Continuous.subtype_mk
    (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)) _
  have hα_zero : α 0 = s := Subtype.ext (by simp [α])
  have hα_one : α 1 = t := Subtype.ext (by simp [α])
  have hα_ball : ∀ τ : unitInterval, α τ ∈ ball a r := by
    intro τ
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq] at hs ht ⊢
    have hτ0 : 0 ≤ (τ : ℝ) := τ.2.1
    have hτ1 : 0 ≤ 1 - (τ : ℝ) := sub_nonneg.mpr τ.2.2
    have hdiff : (α τ : ℝ) - (a : ℝ) =
        (1 - (τ : ℝ)) * ((s : ℝ) - (a : ℝ)) + (τ : ℝ) * ((t : ℝ) - (a : ℝ)) := by
      dsimp only [α]; ring
    rw [hdiff]
    calc |(1 - (τ : ℝ)) * ((s : ℝ) - (a : ℝ)) + (τ : ℝ) * ((t : ℝ) - (a : ℝ))|
        ≤ |(1 - (τ : ℝ)) * ((s : ℝ) - (a : ℝ))| + |(τ : ℝ) * ((t : ℝ) - (a : ℝ))| :=
          abs_add_le _ _
      _ = (1 - (τ : ℝ)) * |(s : ℝ) - (a : ℝ)| + (τ : ℝ) * |(t : ℝ) - (a : ℝ)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hτ1, abs_of_nonneg hτ0]
      _ < (1 - (τ : ℝ)) * r + (τ : ℝ) * r := by
          by_cases hτz : (τ : ℝ) = 0
          · rw [hτz]; linarith
          · have hτp : 0 < (τ : ℝ) := lt_of_le_of_ne hτ0 (Ne.symm hτz)
            have h1 : (1 - (τ : ℝ)) * |(s : ℝ) - (a : ℝ)| ≤ (1 - (τ : ℝ)) * r :=
              mul_le_mul_of_nonneg_left hs.le hτ1
            have h2 : (τ : ℝ) * |(t : ℝ) - (a : ℝ)| < (τ : ℝ) * r :=
              mul_lt_mul_of_pos_left ht hτp
            linarith
      _ = r := by ring
  let β : unitInterval → V := fun τ => ⟨(γ (α τ)).includeData, hball (hα_ball τ)⟩
  have hβ_cont : Continuous β := Continuous.subtype_mk (hγ_fib.comp hα_cont) _
  -- Equality of operator data at endpoints 0 and 1
  have hdata0 : (β 0).1.1 = m.stage.includeData.1 := by
    have hα0 : γ (α 0) = γ s := congrArg γ hα_zero
    change (γ (α 0)).includeData.1 = m.stage.includeData.1
    rw [hα0]
    exact includeData_eq_of_eq (γ s) m.stage hm_path.symm hm_map.symm
  have hdata1 : (β 1).1.1 = m'.stage.includeData.1 := by
    have hα1 : γ (α 1) = γ t := congrArg γ hα_one
    change (γ (α 1)).includeData.1 = m'.stage.includeData.1
    rw [hα1]
    exact includeData_eq_of_eq (γ t) m'.stage hm'_path.symm hm'_map.symm
  -- Cast models at β 0 and β 1 to m.stage.includeData.1 and m'.stage.includeData.1
  let ms0 : FloerSourceModel m.stage.includeData.1 (g.toTrivialization.Ws (β 0)) :=
    hdata0 ▸ g.toTrivialization.srcModel (β 0)
  let mt0 : FloerTargetModel m.stage.includeData.1 (g.toTrivialization.Ys (β 0)) :=
    hdata0 ▸ g.toTrivialization.tgtModel (β 0)
  have hlin0 : IsFloerLinearizationOn ms0 mt0 (D (β 0)) :=
    isFloerLinearizationOn_cast hdata0 (hD (β 0))
  obtain ⟨e₀, f₀, he₀, hf₀, hc₀⟩ :=
    FloerDerivative.comparison m.stage.includeData.1 m.W m.Y
      (g.toTrivialization.Ws (β 0)) (g.toTrivialization.Ys (β 0))
      m.src m.tgt ms0 mt0 m.op (D (β 0)) m.models hlin0
  let ms1 : FloerSourceModel m'.stage.includeData.1 (g.toTrivialization.Ws (β 1)) :=
    hdata1 ▸ g.toTrivialization.srcModel (β 1)
  let mt1 : FloerTargetModel m'.stage.includeData.1 (g.toTrivialization.Ys (β 1)) :=
    hdata1 ▸ g.toTrivialization.tgtModel (β 1)
  have hlin1 : IsFloerLinearizationOn ms1 mt1 (D (β 1)) :=
    isFloerLinearizationOn_cast hdata1 (hD (β 1))
  obtain ⟨e₁, f₁, he₁, hf₁, hc₁⟩ :=
    FloerDerivative.comparison m'.stage.includeData.1 m'.W m'.Y
      (g.toTrivialization.Ws (β 1)) (g.toTrivialization.Ys (β 1))
      m'.src m'.tgt ms1 mt1 m'.op (D (β 1)) m'.models hlin1
  -- Entry and exit isomorphisms into (g.W, g.Y)
  let entry : m.W ≃L[ℝ] g.W := e₀.trans (g.toTrivialization.srcIso (β 0)).symm
  let exit : m.Y ≃L[ℝ] g.Y := f₀.trans (g.toTrivialization.tgtIso (β 0)).symm
  let entry' : m'.W ≃L[ℝ] g.W := e₁.trans (g.toTrivialization.srcIso (β 1)).symm
  let exit' : m'.Y ≃L[ℝ] g.Y := f₁.trans (g.toTrivialization.tgtIso (β 1)).symm
  let conj0 : Conjugation m.op entry exit := mkConjugation m.op entry exit m.fredholm
  let conj1 : Conjugation m'.op entry' exit' := mkConjugation m'.op entry' exit' m'.fredholm
  have hP0 : g.toTrivialization.pull D (β 0) = conjugated m.op entry exit := by
    ext w
    change (g.toTrivialization.tgtIso (β 0)).symm (D (β 0) (g.toTrivialization.srcIso (β 0) w)) =
      (g.toTrivialization.tgtIso (β 0)).symm
        (f₀ (m.op (e₀.symm (g.toTrivialization.srcIso (β 0) w))))
    rw [hc₀, e₀.apply_symm_apply]
  have hP1 : g.toTrivialization.pull D (β 1) = conjugated m'.op entry' exit' := by
    ext w
    change (g.toTrivialization.tgtIso (β 1)).symm (D (β 1) (g.toTrivialization.srcIso (β 1) w)) =
      (g.toTrivialization.tgtIso (β 1)).symm
        (f₁ (m'.op (e₁.symm (g.toTrivialization.srcIso (β 1) w))))
    rw [hc₁, e₁.apply_symm_apply]
  -- Path of Fredholm operators in Locus g.W g.Y
  let pathOp : Path (⟨conjugated m.op entry exit, conj0.fredholm⟩ : Locus g.W g.Y)
      (⟨conjugated m'.op entry' exit', conj1.fredholm⟩ : Locus g.W g.Y) :=
    { toFun := fun τ => ⟨g.toTrivialization.pull D (β τ), hDfred (β τ)⟩
      continuous_toFun := Continuous.subtype_mk (hDcont.comp hβ_cont) _
      source' := Subtype.ext hP0
      target' := Subtype.ext hP1 }
  -- Normalized fibre transports
  let σs : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E) := fun τ y =>
    g.toTrivialization.srcTransport (β τ) y
  let σt : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E) := fun τ y =>
    g.toTrivialization.tgtTransport (β τ) y
  let srcTr : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E) := fun τ y =>
    (σs 0 y).symm.trans (σs τ y)
  let tgtTr : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E) := fun τ y =>
    (σt 0 y).symm.trans (σt τ y)
  -- Continuity of the pulled path γ ∘ α
  have hγα : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) (fun τ => γ (α τ)) := by
    letI := FloerStage.standard T p q k δ R
    exact hγ.comp hα_cont
  have hu_cont : Continuous (fun z : unitInterval × PlaneCoord => floerPoint (γ (α z.1)).map z.2) :=
    continuous_stage_eval hγα
  have hua_cont : Continuous (fun y : PlaneCoord => floerPoint (γ a).map y) :=
    Tube.outward_cont (γ a).map true
  have hu0_cont : Continuous (fun y : PlaneCoord => floerPoint (γ (α 0)).map y) :=
    Tube.outward_cont (γ (α 0)).map true
  -- Pointwise formulas for σs and σt
  have hσs_eq : ∀ τ y, (σs τ y : T.E →L[ℝ] T.E) =
      g.transport.map (floerPoint (γ a).map y) (floerPoint (γ (α τ)).map y) := fun τ y => by
    ext v
    exact g.srcTransport_eq (β τ) y v
  have hσt_eq : ∀ τ y, (σt τ y : T.E →L[ℝ] T.E) =
      g.transport.complexMap ((γ a).path.J (y 1)) ((γ (α τ)).path.J (y 1))
        (floerPoint (γ a).map y) (floerPoint (γ (α τ)).map y) := fun τ y => by
    ext v
    exact g.tgtTransport_eq (β τ) y v
  -- Helper: FloerFibreContinuous for normalized transports
  have hcont_srcTr : FloerFibreContinuous (fun τ => (γ (α τ)).map) srcTr := by
    intro x₁ x₂ ⟨τ₀, y₀⟩ hz₀
    refine ContinuousAt.continuousWithinAt ?_
    set x₀' : T.M := floerPoint (γ a).map y₀
    set c₁ := extChartAt T.I x₁
    set c₂ := extChartAt T.I x₂
    set c₀ := extChartAt T.I x₀'
    have h0_src : floerPoint (γ (α 0)).map y₀ ∈ c₁.source := hz₀.1
    have hτ_src : floerPoint (γ (α τ₀)).map y₀ ∈ c₂.source := hz₀.2
    have ha_src : floerPoint (γ a).map y₀ ∈ c₀.source := mem_extChartAt_source x₀'
    -- Chart continuity of cP at (x₀', x₂) and (x₀', x₁)
    obtain ⟨V₀, V₂, hV₀, hV₂, hmem₀, hmem₂, hP₂⟩ :=
      g.transport.smooth_in_charts (floerPoint (γ a).map y₀) (floerPoint (γ (α τ₀)).map y₀)
        (g.inDiagNbhd (β τ₀) y₀) x₀' x₂ ha_src hτ_src
    obtain ⟨W₀, W₁, hW₀, hW₁, hmemW₀, hmemW₁, hP₁⟩ :=
      g.transport.smooth_in_charts (floerPoint (γ a).map y₀) (floerPoint (γ (α 0)).map y₀)
        (g.inDiagNbhd (β 0) y₀) x₀' x₁ ha_src h0_src
    -- Define the chart-coordinate factors A(τ, y) and B(y)
    let A : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) := fun z =>
      cP g.transport x₀' x₂ (c₀ (floerPoint (γ a).map z.2), c₂ (floerPoint (γ (α z.1)).map z.2))
    let B : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) := fun z =>
      cP g.transport x₀' x₁ (c₀ (floerPoint (γ a).map z.2), c₁ (floerPoint (γ (α 0)).map z.2))
    have hc₀_at : ContinuousAt (fun z : unitInterval × PlaneCoord =>
        c₀ (floerPoint (γ a).map z.2)) (τ₀, y₀) :=
      ContinuousAt.comp (f := fun z : unitInterval × PlaneCoord => floerPoint (γ a).map z.2)
        ((continuousOn_extChartAt (I := T.I) x₀').continuousAt
          ((isOpen_extChartAt_source (I := T.I) x₀').mem_nhds ha_src))
        (hua_cont.comp continuous_snd).continuousAt
    have hc₂_at : ContinuousAt (fun z : unitInterval × PlaneCoord =>
        c₂ (floerPoint (γ (α z.1)).map z.2)) (τ₀, y₀) :=
      ContinuousAt.comp (f := fun z : unitInterval × PlaneCoord => floerPoint (γ (α z.1)).map z.2)
        ((continuousOn_extChartAt (I := T.I) x₂).continuousAt
          ((isOpen_extChartAt_source (I := T.I) x₂).mem_nhds hτ_src))
        hu_cont.continuousAt
    have hc₁_at : ContinuousAt (fun z : unitInterval × PlaneCoord =>
        c₁ (floerPoint (γ (α 0)).map z.2)) (τ₀, y₀) :=
      ContinuousAt.comp (f := fun z : unitInterval × PlaneCoord => floerPoint (γ (α 0)).map z.2)
        ((continuousOn_extChartAt (I := T.I) x₁).continuousAt
          ((isOpen_extChartAt_source (I := T.I) x₁).mem_nhds h0_src))
        (hu0_cont.comp continuous_snd).continuousAt
    have hA_at : ContinuousAt A (τ₀, y₀) :=
      (hP₂.continuousOn.continuousAt ((hV₀.prod hV₂).mem_nhds ⟨hmem₀, hmem₂⟩)).comp
        (hc₀_at.prod hc₂_at)
    have hB_at : ContinuousAt B (τ₀, y₀) :=
      (hP₁.continuousOn.continuousAt ((hW₀.prod hW₁).mem_nhds ⟨hmemW₀, hmemW₁⟩)).comp
        (hc₀_at.prod hc₁_at)
    -- B(τ₀, y₀) is a unit in (T.E →L[ℝ] T.E)
    let X₀ : FloerCylinderInput := ⟨T, p, q, (γ a).path, (γ a).map, k, δ, (γ a).small⟩
    have hB_unit : IsUnit (B (τ₀, y₀)) := by
      have hB_eq : B (τ₀, y₀) =
          (chartIso X₀ x₁ (floerPoint (γ (α 0)).map y₀) h0_src : T.E →L[ℝ] T.E).comp
            ((σs 0 y₀ : T.E →L[ℝ] T.E).comp
              ((chartIso X₀ x₀' (floerPoint (γ a).map y₀) ha_src).symm : T.E →L[ℝ] T.E)) := by
        dsimp only [B]
        rw [cP_point g.transport x₀' x₁ ha_src h0_src, ← hσs_eq 0 y₀]
        rfl
      rw [hB_eq]
      exact isUnit_coe (((chartIso X₀ x₀' _ ha_src).symm.trans (σs 0 y₀)).trans
        (chartIso X₀ x₁ _ h0_src))
    have hAB_at : ContinuousAt (fun z => (A z).comp (Ring.inverse (B z))) (τ₀, y₀) :=
      continuousAt_clm_comp hA_at (continuousAt_ring_inverse_clm hB_at hB_unit)
    -- Agreement on a neighbourhood of (τ₀, y₀)
    have hev : (fun z : unitInterval × PlaneCoord =>
        floerFibreCoord x₁ x₂ (floerPoint (γ (α 0)).map z.2) (floerPoint (γ (α z.1)).map z.2)
          (srcTr z.1 z.2 : T.E →L[ℝ] T.E)) =ᶠ[𝓝 (τ₀, y₀)]
        fun z => (A z).comp (Ring.inverse (B z)) := by
      have hO₁ : ∀ᶠ z : unitInterval × PlaneCoord in 𝓝 (τ₀, y₀),
          floerPoint (γ (α 0)).map z.2 ∈ c₁.source :=
        ((hu0_cont.comp continuous_snd).tendsto (τ₀, y₀)).eventually
          ((isOpen_extChartAt_source (I := T.I) x₁).mem_nhds h0_src)
      have hO₂ : ∀ᶠ z : unitInterval × PlaneCoord in 𝓝 (τ₀, y₀),
          floerPoint (γ (α z.1)).map z.2 ∈ c₂.source :=
        (hu_cont.tendsto (τ₀, y₀)).eventually
          ((isOpen_extChartAt_source (I := T.I) x₂).mem_nhds hτ_src)
      have hO₀ : ∀ᶠ z : unitInterval × PlaneCoord in 𝓝 (τ₀, y₀),
          floerPoint (γ a).map z.2 ∈ c₀.source :=
        ((hua_cont.comp continuous_snd).tendsto (τ₀, y₀)).eventually
          ((isOpen_extChartAt_source (I := T.I) x₀').mem_nhds ha_src)
      filter_upwards [hO₁, hO₂, hO₀] with ⟨τ, y⟩ h1 h2 h0
      let F₁ : T.E ≃L[ℝ] T.E := chartIso X₀ x₁ (floerPoint (γ (α 0)).map y) h1
      let F₂ : T.E ≃L[ℝ] T.E := chartIso X₀ x₂ (floerPoint (γ (α τ)).map y) h2
      let F₀ : T.E ≃L[ℝ] T.E := chartIso X₀ x₀' (floerPoint (γ a).map y) h0
      have hA_eq : A (τ, y) = (F₂ : T.E →L[ℝ] T.E).comp
          ((σs τ y : T.E →L[ℝ] T.E).comp (F₀.symm : T.E →L[ℝ] T.E)) := by
        dsimp only [A]
        rw [cP_point g.transport x₀' x₂ h0 h2, ← hσs_eq τ y]
        rfl
      have hB_eq : B (τ, y) = ((F₀.symm.trans (σs 0 y)).trans F₁ : T.E ≃L[ℝ] T.E) := by
        dsimp only [B]
        rw [cP_point g.transport x₀' x₁ h0 h1, ← hσs_eq 0 y]
        rfl
      rw [hA_eq, hB_eq, inverse_coe]
      ext v
      simp only [floerFibreCoord, srcTr, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_trans_apply,
        ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_symm,
        F₀.symm_apply_apply]
      rfl
    exact hAB_at.congr hev.symm
  -- Continuity of tgtTr (same factorization using cP and cJ)
  have hcont_tgtTr : FloerFibreContinuous (fun τ => (γ (α τ)).map) tgtTr := by
    intro x₁ x₂ ⟨τ₀, y₀⟩ hz₀
    refine ContinuousAt.continuousWithinAt ?_
    set x₀' : T.M := floerPoint (γ a).map y₀
    set c₁ := extChartAt T.I x₁
    set c₂ := extChartAt T.I x₂
    set c₀ := extChartAt T.I x₀'
    have h0_src : floerPoint (γ (α 0)).map y₀ ∈ c₁.source := hz₀.1
    have hτ_src : floerPoint (γ (α τ₀)).map y₀ ∈ c₂.source := hz₀.2
    have ha_src : floerPoint (γ a).map y₀ ∈ c₀.source := mem_extChartAt_source x₀'
    obtain ⟨V₀, V₂, hV₀, hV₂, hmem₀, hmem₂, hP₂⟩ :=
      g.transport.smooth_in_charts (floerPoint (γ a).map y₀) (floerPoint (γ (α τ₀)).map y₀)
        (g.inDiagNbhd (β τ₀) y₀) x₀' x₂ ha_src hτ_src
    obtain ⟨W₀, W₁, hW₀, hW₁, hmemW₀, hmemW₁, hP₁⟩ :=
      g.transport.smooth_in_charts (floerPoint (γ a).map y₀) (floerPoint (γ (α 0)).map y₀)
        (g.inDiagNbhd (β 0) y₀) x₀' x₁ ha_src h0_src
    let P₂ : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) := fun z =>
      cP g.transport x₀' x₂ (c₀ (floerPoint (γ a).map z.2), c₂ (floerPoint (γ (α z.1)).map z.2))
    let P₁ : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) := fun z =>
      cP g.transport x₀' x₁ (c₀ (floerPoint (γ a).map z.2), c₁ (floerPoint (γ (α 0)).map z.2))
    let J₀ : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) := fun z =>
      cJ (γ a).path x₀' (z.2 1) (c₀ (floerPoint (γ a).map z.2))
    let J₂ : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) := fun z =>
      cJ (γ (α z.1)).path x₂ (z.2 1) (c₂ (floerPoint (γ (α z.1)).map z.2))
    let J₁ : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) := fun z =>
      cJ (γ (α 0)).path x₁ (z.2 1) (c₁ (floerPoint (γ (α 0)).map z.2))
    let A : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) := fun z =>
      (1 / 2 : ℝ) • (P₂ z - (J₂ z).comp ((P₂ z).comp (J₀ z)))
    let B : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) := fun z =>
      (1 / 2 : ℝ) • (P₁ z - (J₁ z).comp ((P₁ z).comp (J₀ z)))
    have hc₀_at : ContinuousAt (fun z : unitInterval × PlaneCoord =>
        c₀ (floerPoint (γ a).map z.2)) (τ₀, y₀) :=
      ContinuousAt.comp (f := fun z : unitInterval × PlaneCoord => floerPoint (γ a).map z.2)
        ((continuousOn_extChartAt (I := T.I) x₀').continuousAt
          ((isOpen_extChartAt_source (I := T.I) x₀').mem_nhds ha_src))
        (hua_cont.comp continuous_snd).continuousAt
    have hc₂_at : ContinuousAt (fun z : unitInterval × PlaneCoord =>
        c₂ (floerPoint (γ (α z.1)).map z.2)) (τ₀, y₀) :=
      ContinuousAt.comp (f := fun z : unitInterval × PlaneCoord => floerPoint (γ (α z.1)).map z.2)
        ((continuousOn_extChartAt (I := T.I) x₂).continuousAt
          ((isOpen_extChartAt_source (I := T.I) x₂).mem_nhds hτ_src))
        hu_cont.continuousAt
    have hc₁_at : ContinuousAt (fun z : unitInterval × PlaneCoord =>
        c₁ (floerPoint (γ (α 0)).map z.2)) (τ₀, y₀) :=
      ContinuousAt.comp (f := fun z : unitInterval × PlaneCoord => floerPoint (γ (α 0)).map z.2)
        ((continuousOn_extChartAt (I := T.I) x₁).continuousAt
          ((isOpen_extChartAt_source (I := T.I) x₁).mem_nhds h0_src))
        (hu0_cont.comp continuous_snd).continuousAt
    have hs1_at : ContinuousAt (fun z : unitInterval × PlaneCoord => z.2 1) (τ₀, y₀) :=
      ((continuous_apply 1).comp continuous_snd).continuousAt
    have hP₂_at : ContinuousAt P₂ (τ₀, y₀) :=
      (hP₂.continuousOn.continuousAt ((hV₀.prod hV₂).mem_nhds ⟨hmem₀, hmem₂⟩)).comp
        (hc₀_at.prod hc₂_at)
    have hP₁_at : ContinuousAt P₁ (τ₀, y₀) :=
      (hP₁.continuousOn.continuousAt ((hW₀.prod hW₁).mem_nhds ⟨hmemW₀, hmemW₁⟩)).comp
        (hc₀_at.prod hc₁_at)
    have hJ₀_at : ContinuousAt J₀ (τ₀, y₀) :=
      ContinuousAt.comp
        (f := fun z : unitInterval × PlaneCoord => (z.2 1, c₀ (floerPoint (γ a).map z.2)))
        ((cJ_contOn (γ a) x₀').continuousAt
          ((isOpen_univ.prod (isOpen_extChartAt_target (I := T.I) x₀')).mem_nhds
            ⟨mem_univ _, c₀.map_source ha_src⟩))
        (hs1_at.prod hc₀_at)
    have hJ₁_at : ContinuousAt J₁ (τ₀, y₀) :=
      ContinuousAt.comp
        (f := fun z : unitInterval × PlaneCoord => (z.2 1, c₁ (floerPoint (γ (α 0)).map z.2)))
        ((cJ_contOn (γ (α 0)) x₁).continuousAt
          ((isOpen_univ.prod (isOpen_extChartAt_target (I := T.I) x₁)).mem_nhds
            ⟨mem_univ _, c₁.map_source h0_src⟩))
        (hs1_at.prod hc₁_at)
    have hJ₂_at : ContinuousAt J₂ (τ₀, y₀) :=
      ContinuousAt.comp
        (f := fun z : unitInterval × PlaneCoord =>
          (z.1, z.2 1, c₂ (floerPoint (γ (α z.1)).map z.2)))
        ((continuousOn_stage_cJ hγα x₂).continuousAt
          ((isOpen_univ.prod (isOpen_univ.prod (isOpen_extChartAt_target (I := T.I) x₂))).mem_nhds
            ⟨mem_univ _, mem_univ _, c₂.map_source hτ_src⟩))
        (continuous_fst.continuousAt.prod (hs1_at.prod hc₂_at))
    have hA_at : ContinuousAt A (τ₀, y₀) :=
      (hP₂_at.sub (continuousAt_clm_comp hJ₂_at (continuousAt_clm_comp hP₂_at hJ₀_at))).const_smul _
    have hB_at : ContinuousAt B (τ₀, y₀) :=
      (hP₁_at.sub (continuousAt_clm_comp hJ₁_at (continuousAt_clm_comp hP₁_at hJ₀_at))).const_smul _
    let X₀ : FloerCylinderInput := ⟨T, p, q, (γ a).path, (γ a).map, k, δ, (γ a).small⟩
    have hB_eq_pt : ∀ (τ : unitInterval) (y : PlaneCoord)
        (h1 : floerPoint (γ (α 0)).map y ∈ c₁.source)
        (h0 : floerPoint (γ a).map y ∈ c₀.source),
        let F₁ : T.E ≃L[ℝ] T.E := chartIso X₀ x₁ (floerPoint (γ (α 0)).map y) h1
        let F₀ : T.E ≃L[ℝ] T.E := chartIso X₀ x₀' (floerPoint (γ a).map y) h0
        B (τ, y) = ((F₀.symm.trans (σt 0 y)).trans F₁ : T.E ≃L[ℝ] T.E) := by
      intro τ y h1 h0
      let F₁ : T.E ≃L[ℝ] T.E := chartIso X₀ x₁ (floerPoint (γ (α 0)).map y) h1
      let F₀ : T.E ≃L[ℝ] T.E := chartIso X₀ x₀' (floerPoint (γ a).map y) h0
      have hP1e : P₁ (τ, y) = (F₁ : T.E →L[ℝ] T.E).comp
          ((g.transport.map (floerPoint (γ a).map y) (floerPoint (γ (α 0)).map y)).comp
            (F₀.symm : T.E →L[ℝ] T.E)) := by
        dsimp only [P₁]
        rw [cP_point g.transport x₀' x₁ h0 h1]; rfl
      have hJ1e : J₁ (τ, y) = (F₁ : T.E →L[ℝ] T.E).comp
          ((show T.E →L[ℝ] T.E from ((γ (α 0)).path.J (y 1)).endo (floerPoint (γ (α 0)).map y)).comp
            (F₁.symm : T.E →L[ℝ] T.E)) := by
        dsimp only [J₁]
        rw [cJ_point (γ (α 0)).path x₁ (y 1) h1]; rfl
      have hJ0e : J₀ (τ, y) = (F₀ : T.E →L[ℝ] T.E).comp
          ((show T.E →L[ℝ] T.E from ((γ a).path.J (y 1)).endo (floerPoint (γ a).map y)).comp
            (F₀.symm : T.E →L[ℝ] T.E)) := by
        dsimp only [J₀]
        rw [cJ_point (γ a).path x₀' (y 1) h0]; rfl
      ext v
      have hst : (σt 0 y) (F₀.symm v) =
          g.transport.complexMap ((γ a).path.J (y 1)) ((γ (α 0)).path.J (y 1))
            (floerPoint (γ a).map y) (floerPoint (γ (α 0)).map y) (F₀.symm v) :=
        congrArg (fun L : T.E →L[ℝ] T.E => L (F₀.symm v)) (hσt_eq 0 y)
      change ((1 / 2 : ℝ) • (P₁ (τ, y) - (J₁ (τ, y)).comp ((P₁ (τ, y)).comp (J₀ (τ, y))))) v =
        F₁ ((σt 0 y) (F₀.symm v))
      rw [hP1e, hJ1e, hJ0e, hst]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply, _root_.map_smul, map_sub,
        FloerRealTransport.complexMap]
    have hA_eq_pt : ∀ (τ : unitInterval) (y : PlaneCoord)
        (h2 : floerPoint (γ (α τ)).map y ∈ c₂.source)
        (h0 : floerPoint (γ a).map y ∈ c₀.source),
        let F₂ : T.E ≃L[ℝ] T.E := chartIso X₀ x₂ (floerPoint (γ (α τ)).map y) h2
        let F₀ : T.E ≃L[ℝ] T.E := chartIso X₀ x₀' (floerPoint (γ a).map y) h0
        A (τ, y) = (F₂ : T.E →L[ℝ] T.E).comp
          ((σt τ y : T.E →L[ℝ] T.E).comp (F₀.symm : T.E →L[ℝ] T.E)) := by
      intro τ y h2 h0
      let F₂ : T.E ≃L[ℝ] T.E := chartIso X₀ x₂ (floerPoint (γ (α τ)).map y) h2
      let F₀ : T.E ≃L[ℝ] T.E := chartIso X₀ x₀' (floerPoint (γ a).map y) h0
      have hP2e : P₂ (τ, y) = (F₂ : T.E →L[ℝ] T.E).comp
          ((g.transport.map (floerPoint (γ a).map y) (floerPoint (γ (α τ)).map y)).comp
            (F₀.symm : T.E →L[ℝ] T.E)) := by
        dsimp only [P₂]
        rw [cP_point g.transport x₀' x₂ h0 h2]; rfl
      have hJ2e : J₂ (τ, y) = (F₂ : T.E →L[ℝ] T.E).comp
          ((show T.E →L[ℝ] T.E from ((γ (α τ)).path.J (y 1)).endo (floerPoint (γ (α τ)).map y)).comp
            (F₂.symm : T.E →L[ℝ] T.E)) := by
        dsimp only [J₂]
        rw [cJ_point (γ (α τ)).path x₂ (y 1) h2]; rfl
      have hJ0e : J₀ (τ, y) = (F₀ : T.E →L[ℝ] T.E).comp
          ((show T.E →L[ℝ] T.E from ((γ a).path.J (y 1)).endo (floerPoint (γ a).map y)).comp
            (F₀.symm : T.E →L[ℝ] T.E)) := by
        dsimp only [J₀]
        rw [cJ_point (γ a).path x₀' (y 1) h0]; rfl
      ext v
      have hst : (σt τ y) (F₀.symm v) =
          g.transport.complexMap ((γ a).path.J (y 1)) ((γ (α τ)).path.J (y 1))
            (floerPoint (γ a).map y) (floerPoint (γ (α τ)).map y) (F₀.symm v) :=
        congrArg (fun L : T.E →L[ℝ] T.E => L (F₀.symm v)) (hσt_eq τ y)
      change ((1 / 2 : ℝ) • (P₂ (τ, y) - (J₂ (τ, y)).comp ((P₂ (τ, y)).comp (J₀ (τ, y))))) v =
        F₂ ((σt τ y) (F₀.symm v))
      rw [hP2e, hJ2e, hJ0e, hst]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply, _root_.map_smul, map_sub,
        FloerRealTransport.complexMap]
    have hB_unit : IsUnit (B (τ₀, y₀)) := by
      rw [hB_eq_pt τ₀ y₀ h0_src ha_src]
      exact isUnit_coe _
    have hAB_at : ContinuousAt (fun z => (A z).comp (Ring.inverse (B z))) (τ₀, y₀) :=
      continuousAt_clm_comp hA_at (continuousAt_ring_inverse_clm hB_at hB_unit)
    have hev : (fun z : unitInterval × PlaneCoord =>
        floerFibreCoord x₁ x₂ (floerPoint (γ (α 0)).map z.2) (floerPoint (γ (α z.1)).map z.2)
          (tgtTr z.1 z.2 : T.E →L[ℝ] T.E)) =ᶠ[𝓝 (τ₀, y₀)]
        fun z => (A z).comp (Ring.inverse (B z)) := by
      have hO₁ : ∀ᶠ z : unitInterval × PlaneCoord in 𝓝 (τ₀, y₀),
          floerPoint (γ (α 0)).map z.2 ∈ c₁.source :=
        ((hu0_cont.comp continuous_snd).tendsto (τ₀, y₀)).eventually
          ((isOpen_extChartAt_source (I := T.I) x₁).mem_nhds h0_src)
      have hO₂ : ∀ᶠ z : unitInterval × PlaneCoord in 𝓝 (τ₀, y₀),
          floerPoint (γ (α z.1)).map z.2 ∈ c₂.source :=
        (hu_cont.tendsto (τ₀, y₀)).eventually
          ((isOpen_extChartAt_source (I := T.I) x₂).mem_nhds hτ_src)
      have hO₀ : ∀ᶠ z : unitInterval × PlaneCoord in 𝓝 (τ₀, y₀),
          floerPoint (γ a).map z.2 ∈ c₀.source :=
        ((hua_cont.comp continuous_snd).tendsto (τ₀, y₀)).eventually
          ((isOpen_extChartAt_source (I := T.I) x₀').mem_nhds ha_src)
      filter_upwards [hO₁, hO₂, hO₀] with ⟨τ, y⟩ h1 h2 h0
      let F₁ : T.E ≃L[ℝ] T.E := chartIso X₀ x₁ (floerPoint (γ (α 0)).map y) h1
      let F₂ : T.E ≃L[ℝ] T.E := chartIso X₀ x₂ (floerPoint (γ (α τ)).map y) h2
      let F₀ : T.E ≃L[ℝ] T.E := chartIso X₀ x₀' (floerPoint (γ a).map y) h0
      have hAe : A (τ, y) = (F₂ : T.E →L[ℝ] T.E).comp
          ((σt τ y : T.E →L[ℝ] T.E).comp (F₀.symm : T.E →L[ℝ] T.E)) := hA_eq_pt τ y h2 h0
      have hBe : B (τ, y) = ((F₀.symm.trans (σt 0 y)).trans F₁ : T.E ≃L[ℝ] T.E) :=
        hB_eq_pt τ y h1 h0
      rw [hAe, hBe, inverse_coe]
      ext v
      simp only [floerFibreCoord, tgtTr, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_trans_apply,
        ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_symm,
        F₀.symm_apply_apply]
      rfl
    exact hAB_at.congr hev.symm
  -- Assemble FloerDataFamily and FloerTransport
  have hfam : FloerDataFamily m m' g.W g.Y entry exit entry' exit' (fun τ => (pathOp τ).1) :=
    { weight := fun _ => δ
      continuous_weight := continuous_const
      weight_zero := rfl
      weight_one := rfl
      R := R
      stage := fun τ => γ (α τ)
      path_zero := by dsimp only; rw [hα_zero, hm_path]
      map_zero := by dsimp only; rw [hα_zero, hm_map]
      path_one := by dsimp only; rw [hα_one, hm'_path]
      map_one := by dsimp only; rw [hα_one, hm'_map]
      minWeight := δ
      minWeight_pos := (γ a).small.2.1
      minWeight_le := fun _ => le_rfl
      continuous_data := by
        letI := FloerStage.standard T p q k δ R
        letI := tau T p q k δ
        exact continuous_induced_dom.comp hγα
      Ws := fun τ => g.toTrivialization.Ws (β τ)
      normedWs := fun τ => g.toTrivialization.normedWs (β τ)
      spaceWs := fun τ => g.toTrivialization.spaceWs (β τ)
      Ys := fun τ => g.toTrivialization.Ys (β τ)
      normedYs := fun τ => g.toTrivialization.normedYs (β τ)
      spaceYs := fun τ => g.toTrivialization.spaceYs (β τ)
      src := fun τ => g.toTrivialization.srcModel (β τ)
      tgt := fun τ => g.toTrivialization.tgtModel (β τ)
      op := fun τ => D (β τ)
      models := fun τ => hD (β τ)
      Φ := fun τ => g.toTrivialization.srcIso (β τ)
      Ψ := fun τ => g.toTrivialization.tgtIso (β τ)
      srcTransport := srcTr
      tgtTransport := tgtTr
      srcTransport_zero := fun y => by ext v; exact (σs 0 y).apply_symm_apply v
      tgtTransport_zero := fun y => by ext v; exact (σt 0 y).apply_symm_apply v
      continuous_srcTransport := hcont_srcTr
      continuous_tgtTransport := hcont_tgtTr
      src_rep := fun τ w ξ hξ => by
        obtain ⟨ξ_ref, hξ_ref⟩ := g.toTrivialization.srcRef.isRealization.exists_rep w
        have h0 := g.toTrivialization.src_rep (β 0) w ξ_ref hξ_ref
        have hτ := g.toTrivialization.src_rep (β τ) w ξ_ref hξ_ref
        have hae := source_rel_ae_eq (g.toTrivialization.srcModel (β 0)) h0 hξ
        refine source_rel_congr_ae (g.toTrivialization.srcModel (β τ)) hτ ?_
        filter_upwards [hae] with y hy
        change σs τ y (ξ_ref y) = σs τ y ((σs 0 y).symm (ξ y))
        rw [← hy]
        exact congrArg (σs τ y) ((σs 0 y).symm_apply_apply (ξ_ref y)).symm
      tgt_rep := fun τ w η hη => by
        obtain ⟨η_ref, hη_ref⟩ := g.toTrivialization.tgtRef.isRealization.exists_rep w
        have h0 := g.toTrivialization.tgt_rep (β 0) w η_ref hη_ref
        have hτ := g.toTrivialization.tgt_rep (β τ) w η_ref hη_ref
        have hae := target_rel_ae_eq (g.toTrivialization.tgtModel (β 0)) h0 hη
        refine target_rel_congr_ae (g.toTrivialization.tgtModel (β τ)) hτ ?_
        filter_upwards [hae] with y hy
        ext v
        change σt τ y (η_ref y v) = σt τ y ((σt 0 y).symm (η y v))
        have hyv : σt 0 y (η_ref y v) = η y v := congrArg (fun L : PlaneCoord →L[ℝ] T.E => L v) hy
        rw [← hyv, (σt 0 y).symm_apply_apply]
      entry_rep := fun w ξ hξ => by
        have h := he₀ w ξ hξ
        have hΦ : g.toTrivialization.srcIso (β 0) (entry w) = e₀ w :=
          (g.toTrivialization.srcIso (β 0)).apply_symm_apply (e₀ w)
        rw [hΦ]
        exact source_rel_uncast hdata0 HEq.rfl h
      exit_rep := fun w η hη => by
        have h := hf₀ w η hη
        have hΨ : g.toTrivialization.tgtIso (β 0) (exit w) = f₀ w :=
          (g.toTrivialization.tgtIso (β 0)).apply_symm_apply (f₀ w)
        rw [hΨ]
        exact target_rel_uncast hdata0 HEq.rfl h
      entry_rep' := fun w ξ hξ => by
        have h := he₁ w ξ hξ
        have hΦ : g.toTrivialization.srcIso (β 1) (entry' w) = e₁ w :=
          (g.toTrivialization.srcIso (β 1)).apply_symm_apply (e₁ w)
        rw [hΦ]
        exact source_rel_uncast hdata1 HEq.rfl h
      exit_rep' := fun w η hη => by
        have h := hf₁ w η hη
        have hΨ : g.toTrivialization.tgtIso (β 1) (exit' w) = f₁ w :=
          (g.toTrivialization.tgtIso (β 1)).apply_symm_apply (f₁ w)
        rw [hΨ]
        exact target_rel_uncast hdata1 HEq.rfl h
      path_eq := fun τ => by
        ext w
        rfl }
  exact ⟨{
    W := g.W
    Y := g.Y
    entry := entry
    exit := exit
    entry' := entry'
    exit' := exit'
    conj := conj0
    conj' := conj1
    path := pathOp
    geometric := ⟨hfam⟩ }⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.PathLocal.Basic
end
