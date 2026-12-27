import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Abstract
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Transfer

/-!
# Banach models of the weighted sections along a Floer cylinder

For every choice of patches, tubes and cut there are complete realizations of the source
`W^{k,2,δ}(u^*TM)` and of the target `W^{k-1,2,δ}(Ω^{0,1} ⊗ u^*TM)`, and any two realizations are
compared by a unique topological linear isomorphism preserving representatives
(Pardon, arXiv:1309.2370v6, C.4).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels

open MeasureTheory Set Filter Finset ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped ENNReal Topology

variable {x : FloerOperatorDatum}

/-- The sections along the cylinder of order `m` as a complete seminormed space. -/
def alongCarrier (c : FloerNormChoice x.raw) (m : ℕ) (hm : 4 ≤ m) (hmk : m ≤ x.raw.k) :
    Carrier (FloerAlong x.raw) where
  sub :=
    { carrier := alongSet x c m
      zero_mem' := ((Seminorm.alongSeminorm x c m).1 0 (Eventually.of_forall fun _ => rfl)).1
      add_mem' := fun ha hb => ((Seminorm.alongSeminorm x c m).2.1 _ ha _ hb).1
      smul_mem' := fun r _ ha => ((Seminorm.alongSeminorm x c m).2.2.1 r _ ha).1 }
  nrm := c.alongNorm m x.raw.δ
  nrm_add a ha b hb := ((Seminorm.alongSeminorm x c m).2.1 a ha b hb).2
  nrm_smul r a ha := ((Seminorm.alongSeminorm x c m).2.2.1 r a ha).2
  complete f hf hn := by
    obtain ⟨-, h1, h2⟩ := along_complete hm hmk f hf hn
    exact ⟨_, h1, h2⟩

theorem alongNorm_eq_zero {c : FloerNormChoice x.raw} {m : ℕ} {f : FloerAlong x.raw}
    (h : ∀ᵐ y : PlaneCoord, f y = 0) : c.alongNorm m x.raw.δ f = 0 :=
  ((Seminorm.alongSeminorm x c m).1 f h).2

theorem four_le_order (x : FloerOperatorDatum) : 4 ≤ x.raw.k :=
  le_trans (by norm_num) x.raw.small.1

theorem four_le_pred_order (x : FloerOperatorDatum) : 4 ≤ x.raw.k - 1 := by
  have h : 6 ≤ x.raw.k := x.raw.small.1
  omega

/-- The source as a complete seminormed space. -/
def sourceSpace (c : FloerNormChoice x.raw) : Carrier (FloerAlong x.raw) :=
  alongCarrier c x.raw.k (four_le_order x) le_rfl

/-- The component of a form on the direction `d`. -/
def component (x : FloerOperatorDatum) (d : Fin 2) :
    FloerForms x.raw →ₗ[ℝ] FloerAlong x.raw where
  toFun η y := η y (planeDir d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The components of the order `k - 1`. -/
def componentSpace (c : FloerNormChoice x.raw) : Carrier (FloerAlong x.raw) :=
  alongCarrier c (x.raw.k - 1) (four_le_pred_order x) (Nat.sub_le _ _)

theorem mem_targetCarrier_iff {c : FloerNormChoice x.raw} {η : FloerForms x.raw} :
    η ∈ c.targetCarrier ↔ IsPeriodicAE η ∧ AntiLinearForm x.raw η ∧
      ∀ d, component x d η ∈ (componentSpace c).sub := by
  constructor
  · rintro ⟨hp, ha, h⟩
    refine ⟨hp, ha, fun d => ⟨?_, h d⟩⟩
    filter_upwards [hp] with y hy
    exact congrArg (fun L => L (planeDir d)) hy
  · rintro ⟨hp, ha, h⟩
    exact ⟨hp, ha, fun d => (h d).2⟩

theorem norm_le_components {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : PlaneCoord →L[ℝ] E) : ‖L‖ ≤ ∑ d : Fin 2, ‖L (planeDir d)‖ := by
  refine L.opNorm_le_bound (sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  have hv : v = ∑ d : Fin 2, v d • planeDir d := by
    have h := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at h
    exact h.symm
  have hc : ∀ d : Fin 2, ‖v d‖ ≤ ‖v‖ := by
    intro d
    have h := norm_inner_le_norm (𝕜 := ℝ) (EuclideanSpace.basisFun (Fin 2) ℝ d) v
    rwa [← OrthonormalBasis.repr_apply_apply, EuclideanSpace.basisFun_repr,
      (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 d, one_mul] at h
  conv_lhs => rw [hv]
  rw [_root_.map_sum, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
  rw [_root_.map_smul, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (hc d) (norm_nonneg _)

theorem targetNorm_component (c : FloerNormChoice x.raw) (η : FloerForms x.raw) (d : Fin 2) :
    (componentSpace c).nrm (component x d η) ≤ c.targetNorm η :=
  single_le_sum
    (f := fun d => c.alongNorm (x.raw.k - 1) x.raw.δ (component x d η))
    (fun _ _ => alongNorm_nonneg _) (mem_univ d)

theorem target_zero (c : FloerNormChoice x.raw) : (0 : FloerForms x.raw) ∈ c.targetCarrier := by
  refine mem_targetCarrier_iff.2 ⟨Eventually.of_forall fun _ => rfl,
    Eventually.of_forall fun y v => ?_, fun d => ?_⟩
  · simp
  · rw [_root_.map_zero]
    exact zero_mem _

theorem target_add (c : FloerNormChoice x.raw) {η θ : FloerForms x.raw}
    (hη : η ∈ c.targetCarrier) (hθ : θ ∈ c.targetCarrier) : η + θ ∈ c.targetCarrier := by
  rw [mem_targetCarrier_iff] at hη hθ ⊢
  refine ⟨?_, ?_, fun d => ?_⟩
  · filter_upwards [hη.1, hθ.1] with y a b
    simp only [Pi.add_apply, a, b]
  · filter_upwards [hη.2.1, hθ.2.1] with y a b v
    simp only [Pi.add_apply, ContinuousLinearMap.add_apply, a v, b v, _root_.map_add]
    abel
  · rw [_root_.map_add]
    exact add_mem (hη.2.2 d) (hθ.2.2 d)

theorem target_smul (c : FloerNormChoice x.raw) (r : ℝ) {η : FloerForms x.raw}
    (hη : η ∈ c.targetCarrier) : r • η ∈ c.targetCarrier := by
  rw [mem_targetCarrier_iff] at hη ⊢
  refine ⟨?_, ?_, fun d => ?_⟩
  · filter_upwards [hη.1] with y a
    simp only [Pi.smul_apply, a]
  · filter_upwards [hη.2.1] with y a v
    simp only [Pi.smul_apply, ContinuousLinearMap.smul_apply, a v, _root_.map_smul, smul_neg]
  · rw [_root_.map_smul]
    exact (componentSpace c).sub.smul_mem r (hη.2.2 d)

theorem targetNorm_add (c : FloerNormChoice x.raw) {η θ : FloerForms x.raw}
    (hη : η ∈ c.targetCarrier) (hθ : θ ∈ c.targetCarrier) :
    c.targetNorm (η + θ) ≤ c.targetNorm η + c.targetNorm θ := by
  have h : ∀ d, (componentSpace c).nrm (component x d (η + θ)) ≤
      (componentSpace c).nrm (component x d η) + (componentSpace c).nrm (component x d θ) := by
    intro d
    rw [_root_.map_add]
    exact (componentSpace c).nrm_add _ ((mem_targetCarrier_iff.1 hη).2.2 d) _
      ((mem_targetCarrier_iff.1 hθ).2.2 d)
  have h' := sum_le_sum fun d (_ : d ∈ (univ : Finset (Fin 2))) => h d
  rw [sum_add_distrib] at h'
  exact h'

theorem targetNorm_smul (c : FloerNormChoice x.raw) (r : ℝ) {η : FloerForms x.raw}
    (hη : η ∈ c.targetCarrier) : c.targetNorm (r • η) = |r| * c.targetNorm η := by
  have h : ∀ d, (componentSpace c).nrm (component x d (r • η)) =
      |r| * (componentSpace c).nrm (component x d η) := by
    intro d
    rw [_root_.map_smul]
    exact (componentSpace c).nrm_smul r _ ((mem_targetCarrier_iff.1 hη).2.2 d)
  have h' : ∑ d, (componentSpace c).nrm (component x d (r • η)) =
      ∑ d, |r| * (componentSpace c).nrm (component x d η) := Finset.sum_congr rfl fun d _ => h d
  rw [← Finset.mul_sum] at h'
  exact h'

theorem target_complete (c : FloerNormChoice x.raw) (f : ℕ → FloerForms x.raw)
    (hf : ∀ n, f n ∈ c.targetCarrier) (hn : ∀ n, c.targetNorm (f n) ≤ (1 / 4 : ℝ) ^ n) :
    ∃ g ∈ c.targetCarrier,
      Tendsto (fun N => c.targetNorm (g - ∑ i ∈ range N, f i)) atTop (𝓝 0) := by
  haveI := x.raw.target.σ.finite
  haveI : CompleteSpace x.raw.target.E := FiniteDimensional.complete ℝ _
  have hf' := fun n => mem_targetCarrier_iff.1 (hf n)
  have hcomp := fun d => along_complete (c := c) (four_le_pred_order x) (Nat.sub_le _ _)
    (fun n => component x d (f n)) (fun n => (hf' n).2.2 d)
    (fun n => (targetNorm_component c (f n) d).trans (hn n))
  set g : FloerForms x.raw := fun y => ∑' n, f n y with hg
  have hs : ∀ᵐ y : PlaneCoord, Summable fun n => f n y := by
    filter_upwards [ae_all_iff.2 fun d => (hcomp d).1] with y hy
    have h1 : Summable fun n => ∑ d : Fin 2, ‖f n y (planeDir d)‖ :=
      summable_sum fun d _ => (hy d).norm
    exact Summable.of_norm_bounded _ h1 fun n => norm_le_components _
  have hd : ∀ d, ∀ᵐ y : PlaneCoord, component x d g y = ∑' n, component x d (f n) y := by
    intro d
    filter_upwards [hs] with y hy
    exact (ContinuousLinearMap.apply ℝ x.raw.target.E (planeDir d)).map_tsum hy
  have hgd : ∀ d, component x d g ∈ (componentSpace c).sub := fun d =>
    (alongSet_congr (hcomp d).2.1 (hd d)).1
  have hgS : g ∈ c.targetCarrier := by
    refine mem_targetCarrier_iff.2 ⟨?_, ?_, hgd⟩
    · filter_upwards [ae_all_iff.2 fun n => (hf' n).1] with y hy
      exact tsum_congr hy
    · filter_upwards [hs, ae_all_iff.2 fun n => (hf' n).2.1] with y hy ha v
      have e : ∀ w : PlaneCoord, g y w = ∑' n, f n y w := fun w =>
        (ContinuousLinearMap.apply ℝ x.raw.target.E w).map_tsum hy
      have hv : Summable fun n => f n y v :=
        hy.map (ContinuousLinearMap.apply ℝ x.raw.target.E v)
          (ContinuousLinearMap.apply ℝ x.raw.target.E v).continuous
      rw [e, e]
      rw [tsum_congr fun n => ha n v, tsum_neg]
      exact congrArg Neg.neg (((x.raw.path.J (y 1)).endo (x.raw.liftMap y)).map_tsum hv).symm
  refine ⟨g, hgS, ?_⟩
  have key : ∀ d, Tendsto (fun N => (componentSpace c).nrm
      (component x d (g - ∑ i ∈ range N, f i))) atTop (𝓝 0) := by
    intro d
    refine (hcomp d).2.2.congr fun N => ?_
    have hm : (fun y => ∑' n, component x d (f n) y) -
        ∑ i ∈ range N, component x d (f i) ∈ (componentSpace c).sub :=
      sub_mem (hcomp d).2.1 (sum_mem fun i _ => (hf' i).2.2 d)
    refine (alongSet_congr hm ?_).2.symm
    filter_upwards [hd d] with y hy
    rw [_root_.map_sub, _root_.map_sum, Pi.sub_apply, Pi.sub_apply, hy]
  have h := tendsto_finset_sum (univ : Finset (Fin 2)) fun d _ => key d
  rw [sum_const_zero] at h
  exact h

/-- The target as a complete seminormed space. -/
def targetSpace (c : FloerNormChoice x.raw) : Carrier (FloerForms x.raw) where
  sub :=
    { carrier := c.targetCarrier
      zero_mem' := target_zero c
      add_mem' := target_add c
      smul_mem' := fun r _ h => target_smul c r h }
  nrm := c.targetNorm
  nrm_add _ hη _ hθ := targetNorm_add c hη hθ
  nrm_smul r _ hη := targetNorm_smul c r hη
  complete f hf hn := target_complete c f hf hn

/-- Existence of the complete source models. -/
theorem exists_sourceModel (c : FloerNormChoice x.raw) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W), CompleteSpace W ∧
      ∃ m : FloerSourceModel x W, m.choice = c := by
  obtain ⟨W, _, _, rel, r⟩ := (sourceSpace c).exists_realization
  have r' : IsClassRealization W rel c.sourceCarrier c.sourceNorm := r
  refine ⟨W, inferInstance, inferInstance, Carrier.completeSpace r,
    ⟨⟨c, rel, r', fun w ξ ξ' hw he hξ' => ?_⟩, rfl⟩⟩
  obtain ⟨w', hw'⟩ := r'.surj ξ' hξ'
  have h := r'.rel_add _ _ _ _ hw (r'.rel_smul (-1) _ _ hw')
  have h0 : w + (-1 : ℝ) • w' = 0 := by
    rw [← norm_eq_zero, r'.norm_rep _ _ h]
    refine alongNorm_eq_zero ?_
    filter_upwards [he] with y hy
    rw [Pi.add_apply, Pi.smul_apply, hy, neg_one_smul, add_neg_cancel]
  rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h0
  rwa [h0]

/-- Existence of the complete target models. -/
theorem exists_targetModel (c : FloerNormChoice x.raw) :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y), CompleteSpace Y ∧
      ∃ m : FloerTargetModel x Y, m.choice = c := by
  obtain ⟨Y, _, _, rel, r⟩ := (targetSpace c).exists_realization
  have r' : IsClassRealization Y rel c.targetCarrier c.targetNorm := r
  refine ⟨Y, inferInstance, inferInstance, Carrier.completeSpace r,
    ⟨⟨c, rel, r', fun w η η' hw he hη' => ?_⟩, rfl⟩⟩
  obtain ⟨w', hw'⟩ := r'.surj η' hη'
  have h := r'.rel_add _ _ _ _ hw (r'.rel_smul (-1) _ _ hw')
  have h0 : w + (-1 : ℝ) • w' = 0 := by
    rw [← norm_eq_zero, r'.norm_rep _ _ h]
    refine Finset.sum_eq_zero fun d _ => alongNorm_eq_zero ?_
    filter_upwards [he] with y hy
    show (η y + (-1 : ℝ) • η' y) (planeDir d) = 0
    rw [hy, neg_one_smul, add_neg_cancel]
    rfl
  rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h0
  rwa [h0]

theorem sourceSpace_sub (c c' : FloerNormChoice x.raw) :
    (sourceSpace c).sub = (sourceSpace c').sub :=
  SetLike.ext fun _ =>
    ⟨alongSet_change c c' _ (four_le_order x) le_rfl,
      alongSet_change c' c _ (four_le_order x) le_rfl⟩

theorem targetSpace_sub (c c' : FloerNormChoice x.raw) :
    (targetSpace c).sub = (targetSpace c').sub := by
  have h : ∀ c c' : FloerNormChoice x.raw, ∀ η ∈ c.targetCarrier, η ∈ c'.targetCarrier := by
    intro c c' η hη
    rw [mem_targetCarrier_iff] at hη ⊢
    exact ⟨hη.1, hη.2.1, fun d =>
      alongSet_change c c' _ (four_le_pred_order x) (Nat.sub_le _ _) (hη.2.2 d)⟩
  exact SetLike.ext fun η => ⟨h c c' η, h c' c η⟩

/-- A sequence tending to zero in one norm and to `z` in another one forces `z = 0`. -/
theorem source_graph (c c' : FloerNormChoice x.raw) (f : ℕ → FloerAlong x.raw)
    (z : FloerAlong x.raw) (hf : ∀ n, f n ∈ (sourceSpace c).sub)
    (hz : z ∈ (sourceSpace c).sub) (h1 : ∀ n, (sourceSpace c).nrm (f n) ≤ (1 / 2 : ℝ) ^ n)
    (h2 : ∀ n, (sourceSpace c').nrm (f n - z) ≤ (1 / 2 : ℝ) ^ n) :
    (sourceSpace c').nrm z = 0 := by
  have hf' : ∀ n, f n - z ∈ (sourceSpace c').sub := fun n => by
    rw [← sourceSpace_sub c c']
    exact sub_mem (hf n) hz
  have a := (Seminorm.alongSeminorm x c x.raw.k).2.2.2 f hf h1
  have b := (Seminorm.alongSeminorm x c' x.raw.k).2.2.2 (fun n => f n - z) hf' h2
  refine alongNorm_eq_zero ?_
  filter_upwards [a, b] with y ha hb
  have h := ha.sub hb
  simp only [Pi.sub_apply, sub_sub_cancel, sub_zero] at h
  exact tendsto_nhds_unique tendsto_const_nhds h

theorem target_graph (c c' : FloerNormChoice x.raw) (f : ℕ → FloerForms x.raw)
    (z : FloerForms x.raw) (hf : ∀ n, f n ∈ (targetSpace c).sub)
    (hz : z ∈ (targetSpace c).sub) (h1 : ∀ n, (targetSpace c).nrm (f n) ≤ (1 / 2 : ℝ) ^ n)
    (h2 : ∀ n, (targetSpace c').nrm (f n - z) ≤ (1 / 2 : ℝ) ^ n) :
    (targetSpace c').nrm z = 0 := by
  have hf' : ∀ n, f n - z ∈ (targetSpace c').sub := fun n => by
    rw [← targetSpace_sub c c']
    exact sub_mem (hf n) hz
  show c'.targetNorm z = 0
  unfold FloerNormChoice.targetNorm
  refine Finset.sum_eq_zero fun d _ => ?_
  have a := (Seminorm.alongSeminorm x c (x.raw.k - 1)).2.2.2 (fun n => component x d (f n))
    (fun n => (mem_targetCarrier_iff.1 (hf n)).2.2 d)
    (fun n => (targetNorm_component c (f n) d).trans (h1 n))
  have b := (Seminorm.alongSeminorm x c' (x.raw.k - 1)).2.2.2
    (fun n => component x d (f n - z))
    (fun n => (mem_targetCarrier_iff.1 (hf' n)).2.2 d)
    (fun n => (targetNorm_component c' (f n - z) d).trans (h2 n))
  refine alongNorm_eq_zero (f := component x d z) ?_
  filter_upwards [a, b] with y ha hb
  have h := ha.sub hb
  simp only [_root_.map_sub, Pi.sub_apply, sub_sub_cancel, sub_zero] at h
  exact tendsto_nhds_unique tendsto_const_nhds h

/-- Banach models of the weighted source and target exist for every norm choice and are unique up
to a unique representative preserving isomorphism. -/
theorem proved :
    (∀ (x : FloerOperatorDatum) (c : FloerNormChoice x.raw),
      ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W), CompleteSpace W ∧
        ∃ m : FloerSourceModel x W, m.choice = c) ∧
    (∀ (x : FloerOperatorDatum) (c : FloerNormChoice x.raw),
      ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y), CompleteSpace Y ∧
        ∃ m : FloerTargetModel x Y, m.choice = c) ∧
    (∀ (x : FloerOperatorDatum) (W₁ W₂ : Type) [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
      [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
      (m₁ : FloerSourceModel x W₁) (m₂ : FloerSourceModel x W₂),
      ∃! e : W₁ ≃L[ℝ] W₂, m₁.Compares m₂ e) ∧
    (∀ (x : FloerOperatorDatum) (Y₁ Y₂ : Type) [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
      [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
      (m₁ : FloerTargetModel x Y₁) (m₂ : FloerTargetModel x Y₂),
      ∃! e : Y₁ ≃L[ℝ] Y₂, m₁.Compares m₂ e) := by
  refine ⟨fun x c => exists_sourceModel c, fun x c => exists_targetModel c, ?_, ?_⟩
  · intro x W₁ W₂ _ _ _ _ m₁ m₂
    exact Carrier.existsUnique_compare (S₁ := sourceSpace m₁.choice)
      (S₂ := sourceSpace m₂.choice) (sourceSpace_sub _ _) (source_graph _ _) (source_graph _ _)
      (rel₁ := m₁.rel) (rel₂ := m₂.rel) m₁.isRealization m₂.isRealization
  · intro x Y₁ Y₂ _ _ _ _ m₁ m₂
    exact Carrier.existsUnique_compare (S₁ := targetSpace m₁.choice)
      (S₂ := targetSpace m₂.choice) (targetSpace_sub _ _) (target_graph _ _) (target_graph _ _)
      (rel₁ := m₁.rel) (rel₂ := m₂.rel) m₁.isRealization m₂.isRealization

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels

end
