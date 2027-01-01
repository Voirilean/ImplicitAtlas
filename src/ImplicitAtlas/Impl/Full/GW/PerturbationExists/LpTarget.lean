import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Impl.Full.GW.VerticalModel.Main
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat.PointEval
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.TargetPartition
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.TargetApprox
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.TargetEstimate
import ImplicitAtlas.Impl.Full.GW.PerturbationExists.OpenMapping
import ImplicitAtlas.Impl.Full.GW.PerturbationExists.CoordIndep

/-!
Banach-space packaging of the target `L³` (`k = 1, p = 3`) forms and the Sobolev Fredholm
operator, yielding stability of `HitsSobolevCokernel` under small `L³`-norm perturbations of the
finite-dimensional cokernel generators.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.PerturbationExists

set_option maxHeartbeats 1200000

open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff ENNReal BigOperators
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}

/-! ### Order-0 Sobolev = `L^p` equivalence -/

lemma chartMultiIndices_zero : chartMultiIndices 0 = {(0, 0)} := by decide

theorem isChartSobolev_zero_iff {U : Set PlaneCoord} {p : ℝ≥0∞} {f : PlaneCoord → ℝ} :
    IsChartSobolev U 0 p f ↔ Memℒp f p (volume.restrict U) := by
  constructor
  · rintro ⟨G, hG⟩
    obtain ⟨heq, hmem⟩ := hG (0, 0) (by simp [chartMultiIndices_zero])
    exact hmem.ae_eq heq.symm
  · intro hf
    refine ⟨fun _ => f, fun ab hab => ?_⟩
    rw [chartMultiIndices_zero, Finset.mem_singleton] at hab
    subst hab
    exact ⟨EventuallyEq.rfl, hf⟩

theorem chartSobolevNorm_zero_eq_eLpNorm {U : Set PlaneCoord} {p : ℝ≥0∞}
    (hp : IsSobolevExponent p) {f : PlaneCoord → ℝ} (hf : Memℒp f p (volume.restrict U)) :
    chartSobolevNorm U 0 p f = (eLpNorm f p (volume.restrict U)).toReal := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp.1.le).ne'
  have hp_top : p ≠ ∞ := hp.2.ne
  have hjet_eq : ∀ G, HasChartWeakJet U 0 p f G →
      chartJetNormPow U 0 p G = ∫⁻ x in U, (‖f x‖₊ : ℝ≥0∞) ^ p.toReal := by
    intro G hG
    have h00 : (0, 0) ∈ chartMultiIndices 0 := by simp [chartMultiIndices_zero]
    have hae : f =ᵐ[volume.restrict U] G (0, 0) := (hG (0, 0) h00).1
    unfold chartJetNormPow
    rw [chartMultiIndices_zero, Finset.sum_singleton]
    exact lintegral_congr_ae (hae.symm.mono fun x hx => by dsimp only; rw [hx])
  have hpow : chartSobolevNormPow U 0 p f = ∫⁻ x in U, (‖f x‖₊ : ℝ≥0∞) ^ p.toReal := by
    unfold chartSobolevNormPow
    apply le_antisymm
    · have h0 : HasChartWeakJet U 0 p f (fun _ => f) := fun ab hab => by
        rw [chartMultiIndices_zero, Finset.mem_singleton] at hab
        subst hab; exact ⟨EventuallyEq.rfl, hf⟩
      exact iInf₂_le_of_le (fun _ => f) h0 (le_of_eq (hjet_eq _ h0))
    · exact le_iInf₂ fun G hG => le_of_eq (hjet_eq G hG).symm
  unfold chartSobolevNorm chartSobolevENorm
  rw [hpow, eLpNorm_eq_lintegral_rpow_enorm hp0 hp_top]
  rfl

lemma hp3 : IsSobolevExponent (ENNReal.ofReal (3 : ℝ)) :=
  ⟨ENNReal.one_lt_ofReal.2 (by norm_num), ENNReal.ofReal_lt_top⟩

instance instFactOneLeThree : Fact (1 ≤ ENNReal.ofReal (3 : ℝ)) :=
  ⟨hp3.1.le⟩

/-! ### Target `L³` Banach space -/

section TargetBanach

variable {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- Ambient product of `L³` spaces over all target chart components. -/
abbrev TargetAmbient (H : Cover a) : Type :=
  ∀ q : Fin 2 × Fin H.count × Fin H.dim,
    Lp ℝ (ENNReal.ofReal (3 : ℝ)) (volume.restrict (H.core q.2.1))

/-- Map a `W^{0,3}` (`SobolevForm H 1 3`) form into `TargetAmbient H`. -/
def toAmbient (H : Cover a) (ζ : NormalizedSections J a.domain a.u)
    (hζ : SobolevForm H 1 3 ζ) : TargetAmbient H :=
  fun q => (isChartSobolev_zero_iff.mp (hζ.2 q.1 q.2.1 q.2.2)).toLp (H.target ζ q.1 q.2.1 q.2.2)

lemma toAmbient_norm_apply (H : Cover a) {ζ : NormalizedSections J a.domain a.u}
    (hζ : SobolevForm H 1 3 ζ) (q : Fin 2 × Fin H.count × Fin H.dim) :
    ‖toAmbient H ζ hζ q‖ =
      chartSobolevNorm (H.core q.2.1) 0 (ENNReal.ofReal (3 : ℝ))
        (H.target ζ q.1 q.2.1 q.2.2) := by
  have hmem := isChartSobolev_zero_iff.mp (hζ.2 q.1 q.2.1 q.2.2)
  rw [chartSobolevNorm_zero_eq_eLpNorm hp3 hmem, toAmbient, Lp.norm_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae (Memℒp.coeFn_toLp hmem))

lemma formNorm_eq_sum_toAmbient (H : Cover a) {ζ : NormalizedSections J a.domain a.u}
    (hζ : SobolevForm H 1 3 ζ) :
    formNorm H 1 3 ζ = ∑ q : Fin 2 × Fin H.count × Fin H.dim, ‖toAmbient H ζ hζ q‖ := by
  unfold formNorm Cover.norm
  simp only [Nat.sub_self]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact (toAmbient_norm_apply H hζ (l, i, j)).symm

lemma norm_toAmbient_le_formNorm (H : Cover a) {ζ : NormalizedSections J a.domain a.u}
    (hζ : SobolevForm H 1 3 ζ) :
    ‖toAmbient H ζ hζ‖ ≤ formNorm H 1 3 ζ := by
  rw [formNorm_eq_sum_toAmbient H hζ]
  exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2 fun q =>
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ q)

lemma formNorm_le_card_mul_norm_toAmbient (H : Cover a) {ζ : NormalizedSections J a.domain a.u}
    (hζ : SobolevForm H 1 3 ζ) :
    formNorm H 1 3 ζ ≤
      (Fintype.card (Fin 2 × Fin H.count × Fin H.dim) : ℝ) * ‖toAmbient H ζ hζ‖ := by
  rw [formNorm_eq_sum_toAmbient H hζ]
  calc ∑ q : Fin 2 × Fin H.count × Fin H.dim, ‖toAmbient H ζ hζ q‖
      ≤ ∑ _q : Fin 2 × Fin H.count × Fin H.dim, ‖toAmbient H ζ hζ‖ :=
        Finset.sum_le_sum fun q _ => norm_le_pi_norm (toAmbient H ζ hζ) q
    _ = (Fintype.card (Fin 2 × Fin H.count × Fin H.dim) : ℝ) * ‖toAmbient H ζ hζ‖ := by
        simp [Finset.sum_const, nsmul_eq_mul]

lemma target_zero_fn (H : Cover a) (l : Fin 2) (i : Fin H.count) (j : Fin H.dim) :
    H.target (0 : NormalizedSections J a.domain a.u) l i j = fun _ => 0 := by
  funext y; simp [Cover.target, Cover.components]

lemma target_add_fn (H : Cover a) (ζ₁ ζ₂ : NormalizedSections J a.domain a.u)
    (l : Fin 2) (i : Fin H.count) (j : Fin H.dim) :
    H.target (ζ₁ + ζ₂) l i j = fun y => H.target ζ₁ l i j y + H.target ζ₂ l i j y := by
  funext y
  exact Vertical.Impl.components_add H _ _ i j y

lemma target_smul_fn (H : Cover a) (r : ℝ) (ζ : NormalizedSections J a.domain a.u)
    (l : Fin 2) (i : Fin H.count) (j : Fin H.dim) :
    H.target (r • ζ) l i j = fun y => r * H.target ζ l i j y := by
  funext y
  exact Vertical.Impl.components_smul H r _ i j y

lemma sobolevForm_zero (H : Cover a) : SobolevForm H 1 3 (0 : NormalizedSections J a.domain a.u) :=
  ⟨Vertical.Impl.form_zero, fun l i j => by
    rw [Nat.sub_self, target_zero_fn, isChartSobolev_zero_iff]
    exact Memℒp.zero⟩

lemma sobolevForm_add (H : Cover a) {ζ₁ ζ₂ : NormalizedSections J a.domain a.u}
    (h₁ : SobolevForm H 1 3 ζ₁) (h₂ : SobolevForm H 1 3 ζ₂) :
    SobolevForm H 1 3 (ζ₁ + ζ₂) :=
  ⟨Vertical.Impl.form_add h₁.1 h₂.1, fun l i j => by
    rw [Nat.sub_self, target_add_fn, isChartSobolev_zero_iff]
    exact (isChartSobolev_zero_iff.mp (h₁.2 l i j)).add (isChartSobolev_zero_iff.mp (h₂.2 l i j))⟩

lemma sobolevForm_smul (H : Cover a) (r : ℝ) {ζ : NormalizedSections J a.domain a.u}
    (hζ : SobolevForm H 1 3 ζ) :
    SobolevForm H 1 3 (r • ζ) :=
  ⟨Vertical.Impl.form_smul r hζ.1, fun l i j => by
    rw [Nat.sub_self, target_smul_fn, isChartSobolev_zero_iff]
    exact (isChartSobolev_zero_iff.mp (hζ.2 l i j)).const_smul r⟩

lemma sobolevForm_sub (H : Cover a) {ζ₁ ζ₂ : NormalizedSections J a.domain a.u}
    (h₁ : SobolevForm H 1 3 ζ₁) (h₂ : SobolevForm H 1 3 ζ₂) :
    SobolevForm H 1 3 (ζ₁ - ζ₂) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ ζ₂]
  exact sobolevForm_add H h₁ (sobolevForm_smul H (-1) h₂)

lemma sobolevForm_sum {κ : Type*} (s : Finset κ) (H : Cover a)
    (f : κ → NormalizedSections J a.domain a.u) (hf : ∀ k ∈ s, SobolevForm H 1 3 (f k)) :
    SobolevForm H 1 3 (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sobolevForm_zero H
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact sobolevForm_add H (hf k (Finset.mem_insert_self k s))
      (ih fun k' hk' => hf k' (Finset.mem_insert_of_mem hk'))

lemma toAmbient_zero (H : Cover a) :
    toAmbient H 0 (sobolevForm_zero H) = 0 := by
  funext q
  apply Lp.ext
  have h0 := isChartSobolev_zero_iff.mp ((sobolevForm_zero H).2 q.1 q.2.1 q.2.2)
  filter_upwards [Memℒp.coeFn_toLp h0, Lp.coeFn_zero ℝ (ENNReal.ofReal (3 : ℝ))
    (volume.restrict (H.core q.2.1))] with x hx0 hxz
  change (h0.toLp (H.target 0 q.1 q.2.1 q.2.2) : PlaneCoord → ℝ) x =
    ((0 : Lp ℝ (ENNReal.ofReal (3 : ℝ)) (volume.restrict (H.core q.2.1))) : PlaneCoord → ℝ) x
  rw [hx0, hxz, target_zero_fn, Pi.zero_apply]

lemma toAmbient_add (H : Cover a) {ζ₁ ζ₂ : NormalizedSections J a.domain a.u}
    (h₁ : SobolevForm H 1 3 ζ₁) (h₂ : SobolevForm H 1 3 ζ₂) :
    toAmbient H (ζ₁ + ζ₂) (sobolevForm_add H h₁ h₂) =
      toAmbient H ζ₁ h₁ + toAmbient H ζ₂ h₂ := by
  funext q
  apply Lp.ext
  have h12 := isChartSobolev_zero_iff.mp ((sobolevForm_add H h₁ h₂).2 q.1 q.2.1 q.2.2)
  have h1 := isChartSobolev_zero_iff.mp (h₁.2 q.1 q.2.1 q.2.2)
  have h2 := isChartSobolev_zero_iff.mp (h₂.2 q.1 q.2.1 q.2.2)
  filter_upwards [Memℒp.coeFn_toLp h12, Lp.coeFn_add (toAmbient H ζ₁ h₁ q) (toAmbient H ζ₂ h₂ q),
    Memℒp.coeFn_toLp h1, Memℒp.coeFn_toLp h2] with x hx12 hxadd hx1 hx2
  change (h12.toLp (H.target (ζ₁ + ζ₂) q.1 q.2.1 q.2.2) : PlaneCoord → ℝ) x =
    ((toAmbient H ζ₁ h₁ q + toAmbient H ζ₂ h₂ q : Lp ℝ (ENNReal.ofReal 3) _) : PlaneCoord → ℝ) x
  rw [hx12, hxadd, Pi.add_apply]
  change H.target (ζ₁ + ζ₂) q.1 q.2.1 q.2.2 x =
    (h1.toLp (H.target ζ₁ q.1 q.2.1 q.2.2) : PlaneCoord → ℝ) x +
    (h2.toLp (H.target ζ₂ q.1 q.2.1 q.2.2) : PlaneCoord → ℝ) x
  rw [hx1, hx2, target_add_fn]

lemma toAmbient_smul (H : Cover a) (r : ℝ) {ζ : NormalizedSections J a.domain a.u}
    (hζ : SobolevForm H 1 3 ζ) :
    toAmbient H (r • ζ) (sobolevForm_smul H r hζ) = r • toAmbient H ζ hζ := by
  funext q
  apply Lp.ext
  have hr := isChartSobolev_zero_iff.mp ((sobolevForm_smul H r hζ).2 q.1 q.2.1 q.2.2)
  have h := isChartSobolev_zero_iff.mp (hζ.2 q.1 q.2.1 q.2.2)
  filter_upwards [Memℒp.coeFn_toLp hr, Lp.coeFn_smul r (toAmbient H ζ hζ q),
    Memℒp.coeFn_toLp h] with x hxr hxsm hx
  change (hr.toLp (H.target (r • ζ) q.1 q.2.1 q.2.2) : PlaneCoord → ℝ) x =
    ((r • toAmbient H ζ hζ q : Lp ℝ (ENNReal.ofReal 3) _) : PlaneCoord → ℝ) x
  rw [hxr, hxsm, Pi.smul_apply]
  change H.target (r • ζ) q.1 q.2.1 q.2.2 x =
    r • (h.toLp (H.target ζ q.1 q.2.1 q.2.2) : PlaneCoord → ℝ) x
  rw [hx, target_smul_fn, smul_eq_mul]

lemma toAmbient_congr (H : Cover a) {ζ₁ ζ₂ : NormalizedSections J a.domain a.u}
    (h₁ : SobolevForm H 1 3 ζ₁) (h₂ : SobolevForm H 1 3 ζ₂) (heq : ζ₁ = ζ₂) :
    toAmbient H ζ₁ h₁ = toAmbient H ζ₂ h₂ := by
  subst heq; rfl

lemma toAmbient_sub (H : Cover a) {ζ₁ ζ₂ : NormalizedSections J a.domain a.u}
    (h₁ : SobolevForm H 1 3 ζ₁) (h₂ : SobolevForm H 1 3 ζ₂) :
    toAmbient H (ζ₁ - ζ₂) (sobolevForm_sub H h₁ h₂) =
      toAmbient H ζ₁ h₁ - toAmbient H ζ₂ h₂ := by
  have h := toAmbient_add H h₁ (sobolevForm_smul H (-1) h₂)
  rw [toAmbient_smul H (-1) h₂] at h
  have hsub := toAmbient_congr H (sobolevForm_sub H h₁ h₂)
    (sobolevForm_add H h₁ (sobolevForm_smul H (-1) h₂)) (by rw [sub_eq_add_neg, neg_one_smul])
  rw [hsub, h, neg_one_smul, ← sub_eq_add_neg]

lemma toAmbient_sum {κ : Type*} (s : Finset κ) (H : Cover a)
    (f : κ → NormalizedSections J a.domain a.u) (hf : ∀ k, SobolevForm H 1 3 (f k)) :
    toAmbient H (∑ k ∈ s, f k) (sobolevForm_sum s H f fun k _ => hf k) =
      ∑ k ∈ s, toAmbient H (f k) (hf k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine (toAmbient_congr H _ (sobolevForm_zero H) Finset.sum_empty).trans ?_
    rw [toAmbient_zero, Finset.sum_empty]
  | @insert k s hk ih =>
    refine (toAmbient_congr H _ (sobolevForm_add H (hf k) (sobolevForm_sum s H f fun k' _ => hf k'))
      (Finset.sum_insert hk)).trans ?_
    rw [toAmbient_add, ih, Finset.sum_insert hk]

/-- Submodule of `TargetAmbient H` consisting of actual `SobolevForm H 1 3` sections. -/
def TargetSub (H : Cover a) : Submodule ℝ (TargetAmbient H) where
  carrier := {y | ∃ (ζ : NormalizedSections J a.domain a.u) (hζ : SobolevForm H 1 3 ζ),
    toAmbient H ζ hζ = y}
  zero_mem' := ⟨0, sobolevForm_zero H, toAmbient_zero H⟩
  add_mem' := by
    rintro _ _ ⟨ζ₁, h₁, rfl⟩ ⟨ζ₂, h₂, rfl⟩
    exact ⟨ζ₁ + ζ₂, sobolevForm_add H h₁ h₂, toAmbient_add H h₁ h₂⟩
  smul_mem' := by
    rintro r _ ⟨ζ, hζ, rfl⟩
    exact ⟨r • ζ, sobolevForm_smul H r hζ, toAmbient_smul H r hζ⟩

/-- On `H.core i`, `reconstructSection` recovers any `Form` from its chart components. -/
lemma reconstructSection_eq_on_core (H : Cover a) (i : Fin H.count)
    {ζ : NormalizedSections J a.domain a.u} (hζ : Form a ζ)
    {y : PlaneCoord} (hy : y ∈ H.core i) (v : TangentSpace 𝓘(ℝ, ℂ) ((H.coord i).symm y)) :
    reconstructSection H i (fun l j => H.target ζ l i j) ((H.coord i).symm y) v =
      ζ ((H.coord i).symm y) v := by
  haveI : FiniteDimensional ℝ V := W.symp.finite
  obtain ⟨L₁, hL₁⟩ := reconstructSection_linear H i (fun l j => H.target ζ l i j) ((H.coord i).symm y)
  obtain ⟨L₂, hL₂⟩ := (hζ ((H.coord i).symm y)).1
  obtain ⟨ξ, rfl⟩ := Vertical.Impl.coordD_surjective H i hy v
  rw [hL₁, hL₂]
  have h1 := Vertical.Impl.plane_expand (L₁.comp (Vertical.Impl.coordD H i y).toLinearMap) ξ
  have h2 := Vertical.Impl.plane_expand (L₂.comp (Vertical.Impl.coordD H i y).toLinearMap) ξ
  change (L₁.comp (Vertical.Impl.coordD H i y).toLinearMap) ξ =
    (L₂.comp (Vertical.Impl.coordD H i y).toLinearMap) ξ
  rw [h1, h2]
  refine Finset.sum_congr rfl fun l _ => congrArg (ξ l • ·) ?_
  change L₁ (Vertical.Impl.coordD H i y (planeDir l)) = L₂ (Vertical.Impl.coordD H i y (planeDir l))
  rw [← hL₁, ← hL₂]
  apply Vertical.Impl.chartD_injective H i hy
  apply H.frame.injective
  funext j
  exact target_reconstructSection H i (fun l j => H.target ζ l i j) hy l j

/-- `TargetSub H` is closed in `TargetAmbient H`. -/
theorem isClosed_targetSub (H : Cover a) :
    IsClosed (TargetSub H : Set (TargetAmbient H)) := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro y hy_not
  by_contra h
  push_neg at h
  have hy_seq_ex : ∀ n : ℕ, ∃ y_n ∈ (TargetSub H : Set (TargetAmbient H)),
      dist y_n y < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨y_n, hball, hnot⟩ := Set.not_subset.mp (h (1 / ((n : ℝ) + 1)) (by positivity))
    exact ⟨y_n, by simpa using hnot, Metric.mem_ball.mp hball⟩
  choose y_seq hy_mem hy_dist using hy_seq_ex
  have hy_lim : Tendsto y_seq atTop (𝓝 y) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => (hy_dist n).trans_le ?_⟩
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    exact h1.trans hN.le
  choose ζ_seq hζ_seq hζ_eq using hy_mem
  obtain ⟨χ, K, hχ_cd, hK_comp, hK_core, hχ_supp, hχ_sum⟩ := exists_smooth_partition_of_unity H
  let piece (i : Fin H.count) (g : Fin 2 → Fin H.dim → PlaneCoord → ℝ) :
      NormalizedSections J a.domain a.u :=
    fun z v => χ i z • antiProj (reconstructSection H i g) z v
  have hpiece_form : ∀ i g, Form a (piece i g) := fun i g z => by
    obtain ⟨⟨L, hL⟩, hanti⟩ := antiProj_form (reconstructSection_linear H i g) z
    refine ⟨⟨χ i z • L, funext fun v => by simp [piece, hL]⟩, fun v => ?_⟩
    simp only [piece, hanti v, _root_.map_smul, smul_neg]
  have hpiece_supp : ∀ i g z, z ∉ (H.coord i).symm '' K i → ∀ v, piece i g z v = 0 := by
    intro i g z hz v
    by_cases h0 : χ i z = 0
    · simp [piece, h0]
    · obtain ⟨hz_src, hyK⟩ := hχ_supp i z h0
      exact absurd ⟨H.coord i z, hyK, (H.coord i).left_inv hz_src⟩ hz
  have hpiece_est : ∀ i : Fin H.count, ∃ B : ℝ, 0 < B ∧
      ∀ g : Fin 2 → Fin H.dim → PlaneCoord → ℝ,
        (∀ l j, IsChartSobolev (H.core i) 0 (ENNReal.ofReal (3 : ℝ)) (g l j)) →
        SobolevForm H 1 3 (piece i g) ∧
        formNorm H 1 3 (piece i g) ≤
          B * ∑ l : Fin 2, ∑ j : Fin H.dim,
            chartSobolevNorm (H.core i) 0 (ENNReal.ofReal (3 : ℝ)) (g l j) := by
    intro i
    choose C_tr hC_tr_pos hC_tr using fun i' : Fin H.count =>
      supported_target_norm_le H i i' (hK_comp i) (hK_core i) 0 hp3
    let Uᵢ : Set PlaneCoord :=
      (H.coord i).target ∩
        (fun u => a.u (a.domain.curve.ν ((H.coord i).symm u))) ⁻¹'
          (chartAt V (H.center i)).source
    have hUᵢ : IsOpen Uᵢ :=
      (a.smooth.continuous.comp_continuousOn (H.coord i).continuousOn_symm).isOpen_inter_preimage
        (H.coord i).open_target (chartAt V (H.center i)).open_source
    have hrelᵢ : IsChartRelCompact (H.core i) Uᵢ :=
      ⟨(H.compact i).1, fun u hu => ⟨(H.compact i).2 hu, H.fits i u hu⟩⟩
    let M_mat : PlaneCoord → (Fin 2 × Fin H.dim) → (Fin 2 × Fin H.dim) → ℝ :=
      fun u p q => χ i ((H.coord i).symm u) * antiProjMatrix H i u p q
    have hM_cd : ∀ r : ℕ, ContDiffOn ℝ r M_mat Uᵢ := fun r =>
      contDiffOn_pi.mpr fun p => contDiffOn_pi.mpr fun q => fun u hu => by
        have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (H.coord i).symm u :=
          (H.inv i).contMDiffAt ((H.coord i).open_target.mem_nhds hu.1)
        have hχ_at : ContDiffAt ℝ ∞ (fun u' => χ i ((H.coord i).symm u')) u :=
          contMDiffAt_iff_contDiffAt.mp (((hχ_cd i) _).comp u h1)
        have hap_at : ContDiffAt ℝ ∞ (fun u' => antiProjMatrix H i u' p q) u :=
          (antiProjMatrix_contDiffOn H i p q).contDiffAt (hUᵢ.mem_nhds hu)
        exact ((hχ_at.mul hap_at).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
    obtain ⟨C_m, hC_m_pos, hM_mul⟩ := chartCalculus.2.2.1 (Fin 2 × Fin H.dim) Uᵢ hUᵢ M_mat hM_cd
      0 (ENNReal.ofReal (3 : ℝ)) hp3 (H.core i) (H.isOpen i) hrelᵢ
    let B : ℝ := 2 * (H.dim : ℝ) * (∑ i' : Fin H.count, C_tr i') * C_m + 1
    have hB_pos : 0 < B := by
      have hsum : 0 ≤ ∑ i' : Fin H.count, C_tr i' :=
        Finset.sum_nonneg fun i' _ => (hC_tr_pos i').le
      positivity
    refine ⟨B, hB_pos, fun g hg => ?_⟩
    have hg_vec : IsChartSobolevVec (H.core i) 0 (ENNReal.ofReal (3 : ℝ))
        (fun u (q : Fin 2 × Fin H.dim) => g q.1 q.2 u) := fun q => hg q.1 q.2
    obtain ⟨hm_sob, hm_le⟩ := hM_mul _ hg_vec
    have heq_target : ∀ q : Fin 2 × Fin H.dim,
        (fun u => Matrix.mulVec (M_mat u) (fun r => g r.1 r.2 u) q) =ᵐ[volume.restrict (H.core i)]
          H.target (piece i g) q.1 i q.2 := fun q =>
      (ae_restrict_iff' (H.isOpen i).measurableSet).2 (Eventually.of_forall fun u hu => by
        have h1 : H.target (piece i g) q.1 i q.2 u =
            χ i ((H.coord i).symm u) * H.target (antiProj (reconstructSection H i g)) q.1 i q.2 u := by
          simp only [Cover.target, Cover.components, piece, _root_.map_smul, Pi.smul_apply, smul_eq_mul]
        rw [h1, target_antiProj_eq_mulVec H i (reconstructSection_linear H i g) hu q.1 q.2]
        simp only [M_mat, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [target_reconstructSection H i g hu r.1 r.2, mul_assoc])
    have hsob_i : ∀ l j, IsChartSobolev (H.core i) 0 (ENNReal.ofReal (3 : ℝ))
        (H.target (piece i g) l i j) := fun l j =>
      (chartCalculus.1 (H.core i) (H.isOpen i) 0 _ hp3 _ _ (heq_target (l, j)) (hm_sob (l, j))).1
    have hsob_all : SobolevForm H 1 3 (piece i g) :=
      ⟨hpiece_form i g, fun l' i' j' => by
        rw [Nat.sub_self]
        exact (hC_tr i' (piece i g) (fun z => (hpiece_form i g z).1) (hpiece_supp i g) hsob_i l' j').1⟩
    refine ⟨hsob_all, ?_⟩
    have hsum_i : ∑ l : Fin 2, ∑ j : Fin H.dim,
        chartSobolevNorm (H.core i) 0 (ENNReal.ofReal (3 : ℝ)) (H.target (piece i g) l i j) ≤
        C_m * ∑ l : Fin 2, ∑ j : Fin H.dim,
          chartSobolevNorm (H.core i) 0 (ENNReal.ofReal (3 : ℝ)) (g l j) := by
      rw [← Fintype.sum_prod_type (f := fun q : Fin 2 × Fin H.dim =>
          chartSobolevNorm (H.core i) 0 (ENNReal.ofReal (3 : ℝ)) (H.target (piece i g) q.1 i q.2)),
        ← Fintype.sum_prod_type (f := fun q : Fin 2 × Fin H.dim =>
          chartSobolevNorm (H.core i) 0 (ENNReal.ofReal (3 : ℝ)) (g q.1 q.2))]
      have h1 : ∑ q : Fin 2 × Fin H.dim,
          chartSobolevNorm (H.core i) 0 (ENNReal.ofReal (3 : ℝ)) (H.target (piece i g) q.1 i q.2) =
          chartSobolevNormVec (H.core i) 0 (ENNReal.ofReal (3 : ℝ))
            (fun u => Matrix.mulVec (M_mat u) (fun r => g r.1 r.2 u)) :=
        Finset.sum_congr rfl fun q _ =>
          (chartCalculus.1 (H.core i) (H.isOpen i) 0 _ hp3 _ _ (heq_target q) (hm_sob q)).2.2.symm
      rw [h1]
      exact hm_le
    have hS_nn : 0 ≤ ∑ l : Fin 2, ∑ j : Fin H.dim,
        chartSobolevNorm (H.core i) 0 (ENNReal.ofReal (3 : ℝ)) (g l j) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    calc formNorm H 1 3 (piece i g)
        = ∑ l' : Fin 2, ∑ i' : Fin H.count, ∑ j' : Fin H.dim,
            chartSobolevNorm (H.core i') 0 (ENNReal.ofReal (3 : ℝ)) (H.target (piece i g) l' i' j') := by
          simp [formNorm, Cover.norm]
      _ ≤ ∑ _l' : Fin 2, ∑ i' : Fin H.count, ∑ _j' : Fin H.dim,
            C_tr i' * (∑ l : Fin 2, ∑ j : Fin H.dim,
              chartSobolevNorm (H.core i) 0 (ENNReal.ofReal (3 : ℝ)) (H.target (piece i g) l i j)) :=
          Finset.sum_le_sum fun l' _ => Finset.sum_le_sum fun i' _ => Finset.sum_le_sum fun j' _ =>
            (hC_tr i' (piece i g) (fun z => (hpiece_form i g z).1) (hpiece_supp i g) hsob_i l' j').2
      _ = 2 * (H.dim : ℝ) * (∑ i' : Fin H.count, C_tr i') *
            (∑ l : Fin 2, ∑ j : Fin H.dim,
              chartSobolevNorm (H.core i) 0 (ENNReal.ofReal (3 : ℝ)) (H.target (piece i g) l i j)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat, ← Finset.sum_mul, mul_assoc, ← Finset.mul_sum]
      _ ≤ 2 * (H.dim : ℝ) * (∑ i' : Fin H.count, C_tr i') *
            (C_m * ∑ l : Fin 2, ∑ j : Fin H.dim,
              chartSobolevNorm (H.core i) 0 (ENNReal.ofReal (3 : ℝ)) (g l j)) :=
          mul_le_mul_of_nonneg_left hsum_i
            (by have := Finset.sum_nonneg fun i' (_ : i' ∈ Finset.univ) => (hC_tr_pos i').le; positivity)
      _ = (2 * (H.dim : ℝ) * (∑ i' : Fin H.count, C_tr i') * C_m) *
            (∑ l : Fin 2, ∑ j : Fin H.dim,
              chartSobolevNorm (H.core i) 0 (ENNReal.ofReal (3 : ℝ)) (g l j)) := by ring
      _ ≤ B * ∑ l : Fin 2, ∑ j : Fin H.dim,
            chartSobolevNorm (H.core i) 0 (ENNReal.ofReal (3 : ℝ)) (g l j) :=
          mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith) hS_nn
  choose B hB_pos hB using hpiece_est
  let g_lim : Fin H.count → Fin 2 → Fin H.dim → PlaneCoord → ℝ :=
    fun i l j u => (y (l, i, j) : PlaneCoord → ℝ) u
  have hg_lim_sob : ∀ i l j, IsChartSobolev (H.core i) 0 (ENNReal.ofReal (3 : ℝ)) (g_lim i l j) :=
    fun i l j => isChartSobolev_zero_iff.mpr (Lp.memℒp (y (l, i, j)))
  let ζ : NormalizedSections J a.domain a.u := ∑ i : Fin H.count, piece i (g_lim i)
  have hζ_sob : SobolevForm H 1 3 ζ :=
    sobolevForm_sum Finset.univ H _ fun i _ => (hB i (g_lim i) (hg_lim_sob i)).1
  have hdecomp : ∀ (s : NormalizedSections J a.domain a.u), Form a s →
      s = ∑ i : Fin H.count, piece i (fun l j => H.target s l i j) := by
    intro s hs
    funext z v
    have heval : (∑ i : Fin H.count, piece i (fun l j => H.target s l i j)) z v =
        ∑ i : Fin H.count, piece i (fun l j => H.target s l i j) z v := by
      induction (Finset.univ : Finset (Fin H.count)) using Finset.induction_on with
      | empty => simp
      | @insert a' s' ha' ih => simp [Finset.sum_insert ha', ih]
    rw [heval]
    have hterm : ∀ i : Fin H.count,
        piece i (fun l j => H.target s l i j) z v = χ i z • s z v := by
      intro i
      by_cases h0 : χ i z = 0
      · simp [piece, h0]
      · obtain ⟨hz_src, hyK⟩ := hχ_supp i z h0
        have hy_core : H.coord i z ∈ H.core i := hK_core i hyK
        dsimp only [piece]
        congr 1
        have hrec : ∀ w, reconstructSection H i (fun l j => H.target s l i j) z w = s z w := by
          have hinv := (H.coord i).left_inv hz_src
          have hstep := reconstructSection_eq_on_core H i hs hy_core
          rw [hinv] at hstep
          exact hstep
        have hap : antiProj (reconstructSection H i (fun l j => H.target s l i j)) z v =
            antiProj s z v := by
          simp only [antiProj, hrec]
        rw [hap, antiProj_eq_self hs]
    simp_rw [hterm]
    rw [← Finset.sum_smul, hχ_sum z, one_smul]
  have hpiece_sub : ∀ (i : Fin H.count) (g₁ g₂ : Fin 2 → Fin H.dim → PlaneCoord → ℝ),
      piece i g₁ - piece i g₂ = piece i (fun l j u => g₁ l j u - g₂ l j u) := by
    intro i g₁ g₂
    funext z v
    change χ i z • antiProj (reconstructSection H i g₁) z v -
        χ i z • antiProj (reconstructSection H i g₂) z v =
      χ i z • antiProj (reconstructSection H i (fun l j u => g₁ l j u - g₂ l j u)) z v
    rw [← smul_sub]
    congr 1
    have hrec_sub : ∀ w,
        reconstructSection H i g₁ z w - reconstructSection H i g₂ z w =
          reconstructSection H i (fun l j u => g₁ l j u - g₂ l j u) z w := by
      intro w
      by_cases hmem : z ∈ (H.coord i).source ∧ H.coord i z ∈ H.core i
      · simp only [reconstructSection, hmem.1, hmem.2, and_self, ite_true, ← map_sub,
          ← Finset.sum_sub_distrib, ← smul_sub]
        congr 1
        funext l
        congr 1
        rw [← map_sub (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)).symm
          (chartAt V (H.center i) (a.u (a.domain.curve.ν z)))), ← map_sub H.frame.symm]
        rfl
      · simp [reconstructSection, hmem]
    simp only [antiProj, ← smul_sub]
    congr 1
    rw [← hrec_sub v, ← hrec_sub (a.domain.curve.surface.j z v), map_sub]
    abel
  have htend_ambient : Tendsto y_seq atTop (𝓝 (toAmbient H ζ hζ_sob)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h_diff_tend : Tendsto (fun m => ∑ i : Fin H.count,
        B i * ∑ l : Fin 2, ∑ j : Fin H.dim, ‖y (l, i, j) - y_seq m (l, i, j)‖)
        atTop (𝓝 0) := by
      have h0 : ∀ q : Fin 2 × Fin H.count × Fin H.dim,
          Tendsto (fun m => ‖y q - y_seq m q‖) atTop (𝓝 0) := fun q => by
        have hq : Tendsto (fun m => y_seq m q) atTop (𝓝 (y q)) :=
          (continuous_apply q).continuousAt.tendsto.comp hy_lim
        simpa [dist_eq_norm, norm_sub_rev] using tendsto_iff_dist_tendsto_zero.mp hq
      have hsum : Tendsto (fun m => ∑ i : Fin H.count,
          B i * ∑ l : Fin 2, ∑ j : Fin H.dim, ‖y (l, i, j) - y_seq m (l, i, j)‖)
          atTop (𝓝 (∑ i : Fin H.count, B i * ∑ l : Fin 2, ∑ j : Fin H.dim, (0 : ℝ))) :=
        tendsto_finset_sum _ fun i _ =>
          tendsto_const_nhds.mul (tendsto_finset_sum _ fun l _ =>
            tendsto_finset_sum _ fun j _ => h0 (l, i, j))
      simpa using hsum
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h_diff_tend) ε hε
    refine ⟨N, fun m hm => ?_⟩
    rw [dist_eq_norm, ← hζ_eq m, norm_sub_rev, ← toAmbient_sub H hζ_sob (hζ_seq m)]
    have hsub_eq : ζ - ζ_seq m = ∑ i : Fin H.count,
        piece i (fun l j u => g_lim i l j u - H.target (ζ_seq m) l i j u) := by
      conv_lhs => rw [hdecomp (ζ_seq m) (hζ_seq m).1]
      dsimp only [ζ]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => hpiece_sub i _ _
    have hdiff_sob : ∀ i l j, IsChartSobolev (H.core i) 0 (ENNReal.ofReal (3 : ℝ))
        (fun u => g_lim i l j u - H.target (ζ_seq m) l i j u) := fun i l j =>
      isChartSobolev_zero_iff.mpr
        ((Lp.memℒp (y (l, i, j))).sub (isChartSobolev_zero_iff.mp ((hζ_seq m).2 l i j)))
    have hdiff_norm : ∀ i l j,
        chartSobolevNorm (H.core i) 0 (ENNReal.ofReal (3 : ℝ))
          (fun u => g_lim i l j u - H.target (ζ_seq m) l i j u) =
        ‖y (l, i, j) - y_seq m (l, i, j)‖ := fun i l j => by
      have hmem := isChartSobolev_zero_iff.mp (hdiff_sob i l j)
      rw [chartSobolevNorm_zero_eq_eLpNorm hp3 hmem, Lp.norm_def]
      refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
      have h1 := Lp.coeFn_sub (y (l, i, j)) (y_seq m (l, i, j))
      have h2 : (y_seq m (l, i, j) : PlaneCoord → ℝ) =ᵐ[volume.restrict (H.core i)]
          H.target (ζ_seq m) l i j := by
        rw [← hζ_eq m]
        exact Memℒp.coeFn_toLp (isChartSobolev_zero_iff.mp ((hζ_seq m).2 l i j))
      filter_upwards [h1, h2] with u hu1 hu2
      rw [hu1, Pi.sub_apply, hu2]
    have hform_le : formNorm H 1 3 (ζ - ζ_seq m) ≤
        ∑ i : Fin H.count, B i * ∑ l : Fin 2, ∑ j : Fin H.dim,
          ‖y (l, i, j) - y_seq m (l, i, j)‖ := by
      have htri : formNorm H 1 3 (ζ - ζ_seq m) ≤
          ∑ i : Fin H.count,
            formNorm H 1 3 (piece i (fun l j u => g_lim i l j u - H.target (ζ_seq m) l i j u)) := by
        have hsum_amb : toAmbient H (ζ - ζ_seq m) (sobolevForm_sub H hζ_sob (hζ_seq m)) =
            ∑ i : Fin H.count, toAmbient H
              (piece i (fun l j u => g_lim i l j u - H.target (ζ_seq m) l i j u))
              (hB i _ (hdiff_sob i)).1 := by
          have heq_f : toAmbient H (ζ - ζ_seq m) (sobolevForm_sub H hζ_sob (hζ_seq m)) =
              toAmbient H (∑ i : Fin H.count,
                piece i (fun l j u => g_lim i l j u - H.target (ζ_seq m) l i j u))
                (sobolevForm_sum Finset.univ H _ fun i _ => (hB i _ (hdiff_sob i)).1) :=
            toAmbient_congr H _ _ hsub_eq
          rw [heq_f, toAmbient_sum]
        rw [formNorm_eq_sum_toAmbient H (sobolevForm_sub H hζ_sob (hζ_seq m)), hsum_amb]
        calc ∑ q : Fin 2 × Fin H.count × Fin H.dim,
              ‖(∑ i : Fin H.count, toAmbient H
                (piece i (fun l j u => g_lim i l j u - H.target (ζ_seq m) l i j u))
                (hB i _ (hdiff_sob i)).1) q‖
            ≤ ∑ q : Fin 2 × Fin H.count × Fin H.dim,
              ∑ i : Fin H.count, ‖toAmbient H
                (piece i (fun l j u => g_lim i l j u - H.target (ζ_seq m) l i j u))
                (hB i _ (hdiff_sob i)).1 q‖ := by
              refine Finset.sum_le_sum fun q _ => ?_
              rw [Finset.sum_apply]
              exact norm_sum_le _ _
          _ = ∑ i : Fin H.count, ∑ q : Fin 2 × Fin H.count × Fin H.dim,
              ‖toAmbient H
                (piece i (fun l j u => g_lim i l j u - H.target (ζ_seq m) l i j u))
                (hB i _ (hdiff_sob i)).1 q‖ := Finset.sum_comm
          _ = ∑ i : Fin H.count, formNorm H 1 3
                (piece i (fun l j u => g_lim i l j u - H.target (ζ_seq m) l i j u)) :=
              Finset.sum_congr rfl fun i _ => (formNorm_eq_sum_toAmbient H _).symm
      refine htri.trans (Finset.sum_le_sum fun i _ => ?_)
      have hb := (hB i _ (hdiff_sob i)).2
      simp_rw [hdiff_norm] at hb
      exact hb
    have hlt := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hB_pos i).le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _))] at hlt
    exact (norm_toAmbient_le_formNorm H _).trans_lt (hform_le.trans_lt hlt)
  exact hy_not ⟨ζ, hζ_sob, by
    refine dist_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) dist_nonneg)
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htend_ambient) (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hy_lim) (ε / 2) (half_pos hε)
    let m := max N₁ N₂
    have h1 := hN₁ m (le_max_left _ _)
    have h2 := hN₂ m (le_max_right _ _)
    rw [dist_comm] at h1
    linarith [dist_triangle (toAmbient H ζ hζ_sob) (y_seq m) y]⟩

/-- The Banach space of `L³` (`k = 1, p = 3`) target forms. -/
abbrev TargetLp (H : Cover a) : Type := ↥(TargetSub H)

instance instCompleteSpaceTargetLp (H : Cover a) : CompleteSpace (TargetLp H) :=
  (isClosed_targetSub H).completeSpace_coe

/-- Canonical map from `SobolevForm H 1 3` sections to `TargetLp H`. -/
def toTargetLp (H : Cover a) (ζ : NormalizedSections J a.domain a.u)
    (hζ : SobolevForm H 1 3 ζ) : TargetLp H :=
  ⟨toAmbient H ζ hζ, ⟨ζ, hζ, rfl⟩⟩

lemma norm_toTargetLp_le (H : Cover a) {ζ : NormalizedSections J a.domain a.u}
    (hζ : SobolevForm H 1 3 ζ) :
    ‖toTargetLp H ζ hζ‖ ≤ formNorm H 1 3 ζ :=
  norm_toAmbient_le_formNorm H hζ

end TargetBanach

/-! ### `L³` membership of continuous forms and `linearizedDbar` on smooth directions -/

/-- Any `Form a s` whose chart components are continuous on every `H.core i` has continuous
components on `closure (H.core i)`, hence belongs to `SobolevForm H 1 3 s`. -/
theorem sobolevForm_of_continuousOn {ι : Type} [Fintype ι]
    {α : ι → ThickeningDatum g n atlas J} {a : ThickenedMap J β α}
    (H : Cover a) {s : NormalizedSections J a.domain a.u}
    (hs_form : Form a s) (hs_cont : ∀ l i j, ContinuousOn (H.target s l i j) (H.core i)) :
    SobolevForm H 1 3 s := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  refine ⟨hs_form, fun l i j => ?_⟩
  rw [Nat.sub_self, isChartSobolev_zero_iff]
  have hcont_cl : ContinuousOn (H.target s l i j) (closure (H.core i)) := by
    intro y hy_cl
    have hy_tgt : y ∈ (H.coord i).target := (H.compact i).2 hy_cl
    have hy_fit : a.u (a.domain.curve.ν ((H.coord i).symm y)) ∈ (chartAt V (H.center i)).source :=
      H.fits i y hy_cl
    set z := (H.coord i).symm y
    obtain ⟨i₀, hz_src₀, hz_core₀⟩ := H.covers z
    have hU_open : IsOpen (overlapDomain H H i₀ i) := isOpen_overlapDomain H H i₀ i
    have hy_U : y ∈ overlapDomain H H i₀ i := ⟨hy_tgt, hz_src₀, hz_core₀, hy_fit⟩
    let Φ : PlaneCoord → PlaneCoord := fun u => H.coord i₀ ((H.coord i).symm u)
    have hΦ_cont : ContinuousAt Φ y := by
      have h1 : ContinuousAt (H.coord i).symm y :=
        (H.coord i).continuousOn_symm.continuousAt ((H.coord i).open_target.mem_nhds hy_tgt)
      have h2 : ContinuousAt (H.coord i₀) z :=
        (H.coord i₀).continuousOn.continuousAt ((H.coord i₀).open_source.mem_nhds hz_src₀)
      exact h2.comp h1
    have hsum_cont : ContinuousAt (fun u => ∑ q : Fin 2 × Fin H.dim,
        targetTransMatrix H H i₀ i u (l, j) q * H.target s q.1 i₀ q.2 (Φ u)) y := by
      show Tendsto _ (𝓝 y) (𝓝 _)
      refine tendsto_finset_sum Finset.univ fun q _ => ?_
      have hM : ContinuousAt (fun u => targetTransMatrix H H i₀ i u (l, j) q) y :=
        ((targetTransMatrix_contDiffOn H H i₀ i (l, j) q).continuousOn).continuousAt
          (hU_open.mem_nhds hy_U)
      have hf : ContinuousAt (fun u => H.target s q.1 i₀ q.2 (Φ u)) y := by
        have hc : ContinuousAt (H.target s q.1 i₀ q.2) (Φ y) :=
          (hs_cont q.1 i₀ q.2).continuousAt ((H.isOpen i₀).mem_nhds hz_core₀)
        exact hc.comp hΦ_cont
      exact hM.mul hf
    have hev : H.target s l i j =ᶠ[𝓝 y]
        fun u => ∑ q : Fin 2 × Fin H.dim,
          targetTransMatrix H H i₀ i u (l, j) q * H.target s q.1 i₀ q.2 (Φ u) := by
      filter_upwards [hU_open.mem_nhds hy_U] with u hu
      exact target_eq_mulVec H H i₀ i (fun z' => (hs_form z').1) hu l j
    exact (hsum_cont.congr hev.symm).continuousWithinAt
  obtain ⟨B, hB⟩ := (H.compact i).1.exists_bound_of_continuousOn hcont_cl
  have hfin : volume (H.core i) < (⊤ : ℝ≥0∞) :=
    (measure_mono subset_closure).trans_lt (H.compact i).1.measure_lt_top
  haveI : IsFiniteMeasure (volume.restrict (H.core i)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  refine Memℒp.of_bound ?_ B ?_
  · exact (hs_cont l i j).aestronglyMeasurable (H.isOpen i).measurableSet
  · exact (ae_restrict_iff' (H.isOpen i).measurableSet).2
      (Eventually.of_forall fun y hy => hB y (subset_closure hy))

/-- For a vertical chart `b₀ : Chart M₀` on an unthickened stable map, `linearizedDbar` agrees with
the differential of `b₀.F` on `M₀.U`. -/
lemma linearizedDbar_chart_eq_eta (a : StableMap J β g n)
    {k₀ : ℕ} {p₀ : ℝ} {M₀ : Model (unthickened (atlas := atlas) a) k₀ p₀}
    (b₀ : Chart M₀) (u : M₀.U) :
    linearizedDbar b₀.toCoordinates (M₀.ξ u) =
      M₀.η (fderiv ℝ b₀.F b₀.center (u, 0)) := by
  funext z w
  have hraw := ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat.hasDerivAt_raw_of_chart
    b₀ u 0 z w
  have heq : (fun t : ℝ => (raw b₀.toCoordinates b₀.φ (t • u, b₀.center.2 + t • (0 : M₀.E)) z w : V)) =
      fun t : ℝ => (show V from dbarAlong b₀.toCoordinates (M₀.ξ u) t z w) := by
    funext t
    simp only [raw, dbarAlong, ImplicitAtlas.Full.GW.residual,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    have hvary : vary b₀.toCoordinates (t • u) =
        fun x => b₀.exp ((unthickened a).u x) (t • M₀.ξ u x) := by
      funext x
      change b₀.exp ((unthickened a).u x) (M₀.ξ (t • u) x) = _
      rw [_root_.map_smul M₀.ξ t u]
      rfl
    rw [hvary, _root_.map_smul M₀.ξ t u]
    rfl
  have hraw' : HasDerivAt (fun t : ℝ => (show V from dbarAlong b₀.toCoordinates (M₀.ξ u) t z w))
      (show V from M₀.η (fderiv ℝ b₀.F b₀.center (u, 0)) z w) 0 := by
    simpa only [heq] using hraw
  exact hraw'.deriv

/-- On an unthickened stable map with chart `b₀ : Chart M₀`, `linearizedDbar b₀.toCoordinates w`
belongs to `SobolevForm M₀.H 1 3` for every smooth direction `w`. -/
lemma linearizedDbar_sobolevForm (a : StableMap J β g n)
    {k₀ : ℕ} {p₀ : ℝ} {M₀ : Model (unthickened (atlas := atlas) a) k₀ p₀}
    (b₀ : Chart M₀) {w : Directions (unthickened (atlas := atlas) a)}
    (hw : SmoothDirection (unthickened (atlas := atlas) a) w) :
    SobolevForm M₀.H 1 3 (linearizedDbar b₀.toCoordinates w) := by
  obtain ⟨u, rfl⟩ := smoothDirection_mem_range_xi M₀ hw
  rw [linearizedDbar_chart_eq_eta a b₀ u]
  have hy := (M₀.target (M₀.η (fderiv ℝ b₀.F b₀.center (u, 0)))).1 ⟨_, rfl⟩
  exact sobolevForm_of_continuousOn M₀.H hy.1 (fun l i j => (hy.2 l i j).2)

/-! ### Stability of `HitsSobolevCokernel` under small `L³` perturbations -/

/-- From `SobolevFredholm M₀.H 1 3 b₀.toCoordinates`, there exist finitely many `L³` cokernel
generators `χ` and `δ > 0` such that any `L³` forms `φ` within `δ` of `χ` in `formNorm M₀.H 1 3`
still hit the Sobolev cokernel. -/
theorem exists_cokernel_perturbation_ball (a : StableMap J β g n)
    {k₀ : ℕ} {p₀ : ℝ} {M₀ : Model (unthickened (atlas := atlas) a) k₀ p₀}
    (b₀ : Chart M₀)
    (hF : SobolevFredholm M₀.H 1 3 b₀.toCoordinates) :
    ∃ (m : ℕ) (χ : Fin m → NormalizedSections J (unthickened (atlas := atlas) a).domain
        (unthickened (atlas := atlas) a).u)
      (_ : ∀ i, SobolevForm M₀.H 1 3 (χ i)) (δ : ℝ), 0 < δ ∧
      ∀ (φ : Fin m → NormalizedSections J (unthickened (atlas := atlas) a).domain
          (unthickened (atlas := atlas) a).u),
        (∀ i, SobolevForm M₀.H 1 3 (φ i)) →
        (∀ i, formNorm M₀.H 1 3 (φ i - χ i) < δ) →
        HitsSobolevCokernel M₀.H 1 3 b₀.toCoordinates
          { toFun := fun e => ∑ i : Fin m, e i • φ i
            map_add' := fun e₁ e₂ => by
              simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
            map_smul' := fun r e => by
              simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] } := by
  let a₀ := unthickened (atlas := atlas) a
  let H := M₀.H
  let c₀ := b₀.toCoordinates
  haveI : FiniteDimensional ℝ V := W.symp.finite
  letI gU : NormedAddCommGroup (Vertical.Impl.Source H 1 3 hp3) :=
    (Vertical.Impl.sourceFamily H 1 3 hp3).group
  letI sU : NormedSpace ℝ (Vertical.Impl.Source H 1 3 hp3) :=
    (Vertical.Impl.sourceFamily H 1 3 hp3).space
  have hU_cond : ChartSobolevPointwiseCondition 1 0 (ENNReal.ofReal (3 : ℝ)) := by
    unfold ChartSobolevPointwiseCondition
    rw [ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  haveI cU : CompleteSpace (Vertical.Impl.Source H 1 3 hp3) :=
    (Vertical.Impl.sourceFamily H 1 3 hp3).complete hU_cond
  have hsnorm : ∀ v : Vertical.Impl.Source H 1 3 hp3,
      ‖v‖ = directionNorm H 1 3 (Vertical.Impl.sourceVal H 1 3 hp3 v) := fun v =>
    Fintype.sum_prod_type (fun c : Fin H.count × Fin H.dim =>
      chartSobolevNorm (H.core c.1) 1 (ENNReal.ofReal (3 : ℝ))
        (H.source (Vertical.Impl.sourceVal H 1 3 hp3 v) c.1 c.2))
  have hdir_nonneg : ∀ v : Directions a₀, 0 ≤ directionNorm H 1 3 v := fun v => by
    unfold directionNorm Cover.norm
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hform_nonneg : ∀ η : NormalizedSections J a.domain a.u, 0 ≤ formNorm H 1 3 η := fun η => by
    unfold formNorm Cover.norm
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hdir_add : ∀ v₁ v₂ : Directions a₀,
      SobolevDirection H 1 3 v₁ → SobolevDirection H 1 3 v₂ →
      directionNorm H 1 3 (v₁ + v₂) ≤ directionNorm H 1 3 v₁ + directionNorm H 1 3 v₂ := by
    intro v₁ v₂ hv₁ hv₂
    let u₁ := Vertical.Impl.sourceMk H 1 3 hp3 v₁ hv₁
    let u₂ := Vertical.Impl.sourceMk H 1 3 hp3 v₂ hv₂
    simpa [hsnorm, u₁, u₂, Vertical.Impl.sourceVal, Vertical.Impl.sourceMk] using norm_add_le u₁ u₂
  have hdir_smul : ∀ (r : ℝ) (v : Directions a₀), SobolevDirection H 1 3 v →
      directionNorm H 1 3 (r • v) = |r| * directionNorm H 1 3 v := by
    intro r v hv
    let u := Vertical.Impl.sourceMk H 1 3 hp3 v hv
    simpa [hsnorm, u, Vertical.Impl.sourceVal, Vertical.Impl.sourceMk] using norm_smul r u
  have hdir_zero : directionNorm H 1 3 (0 : Directions a₀) = 0 := by
    simpa [hsnorm, Vertical.Impl.sourceVal] using (norm_zero : ‖(0 : Vertical.Impl.Source H 1 3 hp3)‖ = 0)
  have hdir_sub : ∀ v₁ v₂ : Directions a₀,
      SobolevDirection H 1 3 v₁ → SobolevDirection H 1 3 v₂ →
      SobolevDirection H 1 3 (v₁ - v₂) := fun v₁ v₂ hv₁ hv₂ =>
    (Vertical.Impl.sourceSub H 1 3 hp3).sub_mem hv₁ hv₂
  have hsmooth_sob : ∀ w : Directions a₀, SmoothDirection a₀ w → SobolevDirection H 1 3 w := by
    intro w hw i j
    haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
    haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a₀.domain.curve.N := a₀.domain.curve.surface.smooth
    have hcd := smoothDirection_on_cover H hw
    -- Use `isChartSobolev_of_contDiffOn` on `U` just like `smoothDirection_mem_range_xi`
    have hcd_U : ContDiffOn ℝ 1 (H.source w i j)
        ((H.coord i).target ∩
          (fun y => a₀.u (a₀.domain.curve.ν ((H.coord i).symm y))) ⁻¹'
            (chartAt V (H.center i)).source) := by
      intro y hy
      have hy_tgt := hy.1
      have hy_src := hy.2
      set z := (H.coord i).symm y
      obtain ⟨i₀, hz_src₀, hz_core₀⟩ := H.covers z
      have hfit₀ : a₀.u (a₀.domain.curve.ν z) ∈ (chartAt V (H.center i₀)).source := by
        have h := H.fits i₀ (H.coord i₀ z) (subset_closure hz_core₀)
        rwa [(H.coord i₀).left_inv hz_src₀] at h
      let φ : PlaneCoord → PlaneCoord := fun y' => H.coord i₀ ((H.coord i).symm y')
      have hφ_cd : ContDiffAt ℝ ∞ φ y := by
        have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (H.coord i).symm y :=
          (H.inv i).contMDiffAt ((H.coord i).open_target.mem_nhds hy_tgt)
        have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (H.coord i₀) z :=
          (H.smooth i₀).contMDiffAt ((H.coord i₀).open_source.mem_nhds hz_src₀)
        exact contMDiffAt_iff_contDiffAt.mp (h2.comp y h1)
      let g_map : PlaneCoord → V := fun y' =>
        chartAt V (H.center i₀) (a₀.u (a₀.domain.curve.ν ((H.coord i).symm y')))
      have hg_cd : ContDiffAt ℝ ∞ g_map y := by
        have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (H.coord i).symm y :=
          (H.inv i).contMDiffAt ((H.coord i).open_target.mem_nhds hy_tgt)
        have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (a₀.u ∘ a₀.domain.curve.ν) z := a₀.smooth.contMDiffAt
        have h3 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (chartAt V (H.center i₀)) (a₀.u (a₀.domain.curve.ν z)) :=
          (contMDiffOn_chart (H := V) (x := H.center i₀)).contMDiffAt
            ((chartAt V (H.center i₀)).open_source.mem_nhds hfit₀)
        exact contMDiffAt_iff_contDiffAt.mp (h3.comp y (h2.comp y h1))
      let T : V → V := (chartAt V (H.center i)) ∘ (chartAt V (H.center i₀)).symm
      have hA_cd : ContDiffAt ℝ 1 (fun y' => fderiv ℝ T (g_map y')) y :=
        (((chartTrans_contDiffAt hfit₀ hy_src).fderiv_right le_rfl).comp y hg_cd).of_le
          (by exact_mod_cast le_top)
      let w_vec : PlaneCoord → V := fun y' =>
        H.frame.symm (fun j₀ => H.source w i₀ j₀ (φ y'))
      have hw_cd : ContDiffAt ℝ 1 w_vec y := by
        have hpi : ContDiffAt ℝ 1 (fun y' j₀ => H.source w i₀ j₀ (φ y')) y := by
          refine contDiffAt_pi.2 fun j₀ => ?_
          have h1 : ContDiffAt ℝ 1 (H.source w i₀ j₀) (φ y) :=
            ((hcd i₀ j₀).of_le (by exact_mod_cast le_top)).contDiffAt
              ((H.isOpen i₀).mem_nhds hz_core₀)
          exact h1.comp y (hφ_cd.of_le (by exact_mod_cast le_top))
        exact H.frame.symm.contDiff.contDiffAt.comp y hpi
      have hprod_cd : ContDiffAt ℝ 1 (fun y' => H.frame (fderiv ℝ T (g_map y') (w_vec y')) j) y := by
        have h1 := hA_cd.clm_apply hw_cd
        have h2 := H.frame.contDiff.contDiffAt.comp y h1
        exact (contDiffAt_pi.1 h2) j
      have hU_open : IsOpen ((H.coord i).target ∩
          (fun y' => a₀.u (a₀.domain.curve.ν ((H.coord i).symm y'))) ⁻¹'
            (chartAt V (H.center i)).source) :=
        (a₀.smooth.continuous.comp_continuousOn (H.coord i).continuousOn_symm).isOpen_inter_preimage
          (H.coord i).open_target (chartAt V (H.center i)).open_source
      have hev : (fun y' => H.source w i j y') =ᶠ[𝓝 y]
          (fun y' => H.frame (fderiv ℝ T (g_map y') (w_vec y')) j) := by
        have hmem1 : {y' | (H.coord i).symm y' ∈ (H.coord i₀).source} ∈ 𝓝 y :=
          ((H.coord i).continuousOn_symm.continuousAt
            ((H.coord i).open_target.mem_nhds hy_tgt)).preimage_mem_nhds
              ((H.coord i₀).open_source.mem_nhds hz_src₀)
        have hmem2 : {y' | a₀.u (a₀.domain.curve.ν ((H.coord i).symm y')) ∈
            (chartAt V (H.center i₀)).source} ∈ 𝓝 y :=
          ((a₀.smooth.continuous.continuousAt.comp
            ((H.coord i).continuousOn_symm.continuousAt
              ((H.coord i).open_target.mem_nhds hy_tgt)))).preimage_mem_nhds
            ((chartAt V (H.center i₀)).open_source.mem_nhds hfit₀)
        filter_upwards [hU_open.mem_nhds hy, hmem1, hmem2] with y' hy'U hy'src₀ hy'fit₀
        have htr := mfderiv_chartAt_eq_fderiv_trans hy'fit₀ hy'U.2
          (w (a₀.domain.curve.ν ((H.coord i).symm y')))
        have hw_eq : w_vec y' = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i₀))
            (a₀.u (a₀.domain.curve.ν ((H.coord i).symm y')))
            (w (a₀.domain.curve.ν ((H.coord i).symm y'))) := by
          dsimp only [w_vec, Cover.source, Cover.components, φ]
          rw [(H.coord i₀).left_inv hy'src₀]
          exact H.frame.symm_apply_apply _
        rw [hw_eq]
        exact congrArg (fun u' : V => H.frame u' j) htr
      exact (hprod_cd.congr_of_eventuallyEq hev).contDiffWithinAt
    have hU_open : IsOpen ((H.coord i).target ∩
        (fun y' => a₀.u (a₀.domain.curve.ν ((H.coord i).symm y'))) ⁻¹'
          (chartAt V (H.center i)).source) :=
      (a₀.smooth.continuous.comp_continuousOn (H.coord i).continuousOn_symm).isOpen_inter_preimage
        (H.coord i).open_target (chartAt V (H.center i)).open_source
    have hrel : IsChartRelCompact (H.core i) ((H.coord i).target ∩
        (fun y' => a₀.u (a₀.domain.curve.ν ((H.coord i).symm y'))) ⁻¹'
          (chartAt V (H.center i)).source) :=
      ⟨(H.compact i).1, fun y hy => ⟨(H.compact i).2 hy, H.fits i y hy⟩⟩
    exact isChartSobolev_of_contDiffOn hU_open (H.isOpen i) hrel hp3 hcd_U
  have hform_add_le : ∀ η₁ η₂ : NormalizedSections J a.domain a.u,
      SobolevForm H 1 3 η₁ → SobolevForm H 1 3 η₂ →
      formNorm H 1 3 (η₁ + η₂) ≤ formNorm H 1 3 η₁ + formNorm H 1 3 η₂ := by
    intro η₁ η₂ h₁ h₂
    rw [formNorm_eq_sum_toAmbient H (sobolevForm_add H h₁ h₂),
      formNorm_eq_sum_toAmbient H h₁, formNorm_eq_sum_toAmbient H h₂,
      toAmbient_add H h₁ h₂, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun q _ => norm_add_le _ _
  have hform_smul_eq : ∀ (r : ℝ) (η : NormalizedSections J a.domain a.u),
      SobolevForm H 1 3 η →
      formNorm H 1 3 (r • η) = |r| * formNorm H 1 3 η := by
    intro r η hη
    rw [formNorm_eq_sum_toAmbient H (sobolevForm_smul H r hη),
      formNorm_eq_sum_toAmbient H hη, toAmbient_smul H r hη, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [norm_smul]
  -- Linearity of `IsSobolevValue H 1 3 c₀`
  have hIso_add : ∀ {v₁ v₂ : Directions a₀} {ζ₁ ζ₂ : NormalizedSections J a₀.domain a₀.u},
      SobolevDirection H 1 3 v₁ → SobolevDirection H 1 3 v₂ →
      SobolevForm H 1 3 ζ₁ → SobolevForm H 1 3 ζ₂ →
      IsSobolevValue H 1 3 c₀ v₁ ζ₁ → IsSobolevValue H 1 3 c₀ v₂ ζ₂ →
      IsSobolevValue H 1 3 c₀ (v₁ + v₂) (ζ₁ + ζ₂) := by
    rintro v₁ v₂ ζ₁ ζ₂ hv₁ hv₂ hζ₁ hζ₂ ⟨w₁, hw₁, hd₁, hf₁⟩ ⟨w₂, hw₂, hd₂, hf₂⟩
    refine ⟨fun k => w₁ k + w₂ k, fun k => smoothDirection_add (hw₁ k) (hw₂ k), ?_, ?_⟩
    · refine squeeze_zero (fun k => hdir_nonneg _) (fun k => ?_) (by simpa using hd₁.add hd₂)
      have heq : (w₁ k + w₂ k) - (v₁ + v₂) = (w₁ k - v₁) + (w₂ k - v₂) := by abel
      rw [heq]
      exact hdir_add _ _ (hdir_sub _ _ (hsmooth_sob _ (hw₁ k)) hv₁)
        (hdir_sub _ _ (hsmooth_sob _ (hw₂ k)) hv₂)
    · refine squeeze_zero (fun k => hform_nonneg _) (fun k => ?_) (by simpa using hf₁.add hf₂)
      rw [linearizedDbar_add a c₀ (hw₁ k) (hw₂ k)]
      have heq : (linearizedDbar c₀ (w₁ k) + linearizedDbar c₀ (w₂ k)) - (ζ₁ + ζ₂) =
          (linearizedDbar c₀ (w₁ k) - ζ₁) + (linearizedDbar c₀ (w₂ k) - ζ₂) := by abel
      rw [heq]
      exact hform_add_le _ _
        (sobolevForm_sub H (linearizedDbar_sobolevForm a b₀ (hw₁ k)) hζ₁)
        (sobolevForm_sub H (linearizedDbar_sobolevForm a b₀ (hw₂ k)) hζ₂)
  have hIso_smul : ∀ (r : ℝ) {v : Directions a₀} {ζ : NormalizedSections J a₀.domain a₀.u},
      SobolevDirection H 1 3 v → SobolevForm H 1 3 ζ →
      IsSobolevValue H 1 3 c₀ v ζ →
      IsSobolevValue H 1 3 c₀ (r • v) (r • ζ) := by
    rintro r v ζ hv hζ ⟨w, hw, hd, hf⟩
    refine ⟨fun k => r • w k, fun k => smoothDirection_smul r (hw k), ?_, ?_⟩
    · have heq : ∀ k, directionNorm H 1 3 (r • w k - r • v) = |r| * directionNorm H 1 3 (w k - v) := by
        intro k
        rw [← smul_sub]
        exact hdir_smul r _ (hdir_sub _ _ (hsmooth_sob _ (hw k)) hv)
      simp_rw [heq]
      simpa using hd.const_mul |r|
    · have heq : ∀ k, formNorm H 1 3 (linearizedDbar c₀ (r • w k) - r • ζ) =
          |r| * formNorm H 1 3 (linearizedDbar c₀ (w k) - ζ) := by
        intro k
        rw [linearizedDbar_smul a c₀ r (hw k), ← smul_sub]
        exact hform_smul_eq r _ (sobolevForm_sub H (linearizedDbar_sobolevForm a b₀ (hw k)) hζ)
      simp_rw [heq]
      simpa using hf.const_mul |r|
  have hIso_sub : ∀ {v₁ v₂ : Directions a₀} {ζ₁ ζ₂ : NormalizedSections J a₀.domain a₀.u},
      SobolevDirection H 1 3 v₁ → SobolevDirection H 1 3 v₂ →
      SobolevForm H 1 3 ζ₁ → SobolevForm H 1 3 ζ₂ →
      IsSobolevValue H 1 3 c₀ v₁ ζ₁ → IsSobolevValue H 1 3 c₀ v₂ ζ₂ →
      IsSobolevValue H 1 3 c₀ (v₁ - v₂) (ζ₁ - ζ₂) := by
    intro v₁ v₂ ζ₁ ζ₂ hv₁ hv₂ hζ₁ hζ₂ h₁ h₂
    rw [sub_eq_add_neg, ← neg_one_smul ℝ v₂, sub_eq_add_neg, ← neg_one_smul ℝ ζ₂]
    exact hIso_add hv₁ ((Vertical.Impl.sourceSub H 1 3 hp3).smul_mem (-1) hv₂)
      hζ₁ (sobolevForm_smul H (-1) hζ₂) h₁ (hIso_smul (-1) hv₂ hζ₂ h₂)
  -- Unpack `SobolevFredholm`
  obtain ⟨hdef, ⟨C, hbd⟩, _, ⟨m, χ, hχ_sob, hcoker⟩⟩ := hF
  have hIso_unique : ∀ {v : Directions a₀} {ζ₁ ζ₂ : NormalizedSections J a₀.domain a₀.u},
      SobolevDirection H 1 3 v →
      (h₁ : SobolevForm H 1 3 ζ₁) → (h₂ : SobolevForm H 1 3 ζ₂) →
      IsSobolevValue H 1 3 c₀ v ζ₁ → IsSobolevValue H 1 3 c₀ v ζ₂ →
      toTargetLp H ζ₁ h₁ = toTargetLp H ζ₂ h₂ := by
    intro v ζ₁ ζ₂ hv h₁ h₂ hi₁ hi₂
    have hiso0 : IsSobolevValue H 1 3 c₀ 0 (ζ₁ - ζ₂) := by
      simpa [sub_self] using hIso_sub hv hv h₁ h₂ hi₁ hi₂
    have h0_le : formNorm H 1 3 (ζ₁ - ζ₂) ≤ 0 := by
      have h1 := hbd 0 (ζ₁ - ζ₂) (Vertical.Impl.sourceSub H 1 3 hp3).zero_mem hiso0
      rwa [hdir_zero, mul_zero] at h1
    have hnorm0 : ‖toAmbient H (ζ₁ - ζ₂) (sobolevForm_sub H h₁ h₂)‖ = 0 :=
      le_antisymm ((norm_toAmbient_le_formNorm H _).trans h0_le) (norm_nonneg _)
    rw [toAmbient_sub H h₁ h₂, norm_eq_zero, sub_eq_zero] at hnorm0
    exact Subtype.ext hnorm0
  -- Construct `D_op : Source H 1 3 hp3 →L[ℝ] TargetLp H`
  let D_lin : Vertical.Impl.Source H 1 3 hp3 →ₗ[ℝ] TargetLp H :=
    { toFun := fun u =>
        let h := hdef (Vertical.Impl.sourceVal H 1 3 hp3 u) (Vertical.Impl.sourceVal_mem H 1 3 hp3 u)
        toTargetLp H h.choose h.choose_spec.1
      map_add' := fun u₁ u₂ => by
        dsimp only
        have hu₁ := Vertical.Impl.sourceVal_mem H 1 3 hp3 u₁
        have hu₂ := Vertical.Impl.sourceVal_mem H 1 3 hp3 u₂
        have hu₁₂ := Vertical.Impl.sourceVal_mem H 1 3 hp3 (u₁ + u₂)
        have h1 := (hdef _ hu₁).choose_spec
        have h2 := (hdef _ hu₂).choose_spec
        have h12 := (hdef _ hu₁₂).choose_spec
        have hadd := hIso_add hu₁ hu₂ h1.1 h2.1 h1.2 h2.2
        have hval : Vertical.Impl.sourceVal H 1 3 hp3 (u₁ + u₂) =
            Vertical.Impl.sourceVal H 1 3 hp3 u₁ + Vertical.Impl.sourceVal H 1 3 hp3 u₂ :=
          map_add _ u₁ u₂
        rw [← hval] at hadd
        have heq := hIso_unique hu₁₂ h12.1 (sobolevForm_add H h1.1 h2.1) h12.2 hadd
        rw [heq]
        exact Subtype.ext (toAmbient_add H h1.1 h2.1)
      map_smul' := fun r u => by
        dsimp only [RingHom.id_apply]
        have hu := Vertical.Impl.sourceVal_mem H 1 3 hp3 u
        have hru := Vertical.Impl.sourceVal_mem H 1 3 hp3 (r • u)
        have h1 := (hdef _ hu).choose_spec
        have h2 := (hdef _ hru).choose_spec
        have hsm := hIso_smul r hu h1.1 h1.2
        have hval : Vertical.Impl.sourceVal H 1 3 hp3 (r • u) =
            r • Vertical.Impl.sourceVal H 1 3 hp3 u :=
          map_smul _ r u
        rw [← hval] at hsm
        have heq := hIso_unique hru h2.1 (sobolevForm_smul H r h1.1) h2.2 hsm
        rw [heq]
        exact Subtype.ext (toAmbient_smul H r h1.1) }
  let D_op : Vertical.Impl.Source H 1 3 hp3 →L[ℝ] TargetLp H :=
    D_lin.mkContinuous (max C 0) fun u => by
      dsimp only [D_lin, LinearMap.coe_mk, AddHom.coe_mk]
      have hu := Vertical.Impl.sourceVal_mem H 1 3 hp3 u
      have h1 := (hdef _ hu).choose_spec
      calc ‖toTargetLp H (hdef _ hu).choose h1.1‖
          ≤ formNorm H 1 3 (hdef _ hu).choose := norm_toTargetLp_le H h1.1
        _ ≤ C * directionNorm H 1 3 (Vertical.Impl.sourceVal H 1 3 hp3 u) :=
            hbd _ _ hu h1.2
        _ ≤ max C 0 * directionNorm H 1 3 (Vertical.Impl.sourceVal H 1 3 hp3 u) :=
            mul_le_mul_of_nonneg_right (le_max_left C 0) (hdir_nonneg _)
        _ = max C 0 * ‖u‖ := by rw [hsnorm u]
  -- Helper: `K_op ψ hψ : (Fin m → ℝ) →L[ℝ] TargetLp H`
  let K_op : ∀ (ψ : Fin m → NormalizedSections J a₀.domain a₀.u),
      (∀ i, SobolevForm H 1 3 (ψ i)) → ((Fin m → ℝ) →L[ℝ] TargetLp H) := fun ψ hψ =>
    LinearMap.mkContinuous
      { toFun := fun e => ∑ i : Fin m, e i • toTargetLp H (ψ i) (hψ i)
        map_add' := fun e₁ e₂ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r e => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
      (∑ i : Fin m, ‖toTargetLp H (ψ i) (hψ i)‖)
      (fun e => by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        calc ‖∑ i : Fin m, e i • toTargetLp H (ψ i) (hψ i)‖
            ≤ ∑ i : Fin m, ‖e i • toTargetLp H (ψ i) (hψ i)‖ := norm_sum_le _ _
          _ = ∑ i : Fin m, ‖e i‖ * ‖toTargetLp H (ψ i) (hψ i)‖ := by simp [norm_smul]
          _ ≤ ∑ i : Fin m, ‖e‖ * ‖toTargetLp H (ψ i) (hψ i)‖ :=
              Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_right (norm_le_pi_norm e i) (norm_nonneg _)
          _ = (∑ i : Fin m, ‖toTargetLp H (ψ i) (hψ i)‖) * ‖e‖ := by
              rw [← Finset.mul_sum, mul_comm])
  have hK_eq : ∀ (ψ : Fin m → NormalizedSections J a₀.domain a₀.u)
      (hψ : ∀ i, SobolevForm H 1 3 (ψ i)) (e : Fin m → ℝ),
      K_op ψ hψ e = toTargetLp H (∑ i : Fin m, e i • ψ i)
        (sobolevForm_sum Finset.univ H (fun i => e i • ψ i)
          fun i _ => sobolevForm_smul H (e i) (hψ i)) := by
    intro ψ hψ e
    apply Subtype.ext
    change (∑ i : Fin m, e i • toTargetLp H (ψ i) (hψ i) : TargetLp H).1 = _
    rw [AddSubmonoidClass.coe_finset_sum]
    change ∑ i : Fin m, e i • toAmbient H (ψ i) (hψ i) =
      toAmbient H (∑ i : Fin m, e i • ψ i)
        (sobolevForm_sum Finset.univ H (fun i => e i • ψ i) fun i _ => sobolevForm_smul H (e i) (hψ i))
    rw [toAmbient_sum Finset.univ H (fun i => e i • ψ i) fun i => sobolevForm_smul H (e i) (hψ i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (toAmbient_smul H (e i) (hψ i)).symm
  let T_op : (Vertical.Impl.Source H 1 3 hp3 × (Fin m → ℝ)) →L[ℝ] TargetLp H :=
    D_op.comp (ContinuousLinearMap.fst ℝ _ _) +
      (K_op χ hχ_sob).comp (ContinuousLinearMap.snd ℝ _ _)
  have hT_surj : Function.Surjective T_op := by
    rintro ⟨y, ζ, hζ, rfl⟩
    obtain ⟨v, hv, t, hiso⟩ := hcoker ζ hζ
    let u := Vertical.Impl.sourceMk H 1 3 hp3 v hv
    refine ⟨(u, t), ?_⟩
    have hsum_sob : SobolevForm H 1 3 (∑ i : Fin m, t i • χ i) :=
      sobolevForm_sum Finset.univ H _ fun i _ => sobolevForm_smul H (t i) (hχ_sob i)
    have hdef_u := (hdef (Vertical.Impl.sourceVal H 1 3 hp3 u)
      (Vertical.Impl.sourceVal_mem H 1 3 hp3 u)).choose_spec
    have hDu : D_op u = toTargetLp H (ζ - ∑ i : Fin m, t i • χ i) (sobolevForm_sub H hζ hsum_sob) :=
      hIso_unique hv hdef_u.1 (sobolevForm_sub H hζ hsum_sob) hdef_u.2 hiso
    apply Subtype.ext
    change (D_op u + K_op χ hχ_sob t : TargetLp H).1 = toAmbient H ζ hζ
    rw [Submodule.coe_add, hDu, hK_eq χ hχ_sob t]
    change toAmbient H (ζ - ∑ i : Fin m, t i • χ i) (sobolevForm_sub H hζ hsum_sob) +
      toAmbient H (∑ i : Fin m, t i • χ i) hsum_sob = toAmbient H ζ hζ
    rw [toAmbient_sub H hζ hsum_sob, sub_add_cancel]
  obtain ⟨ε, hε_pos, hopen⟩ := surjective_of_norm_sub_lt T_op hT_surj
  let δ : ℝ := ε / ((m : ℝ) + 1)
  have hδ_pos : 0 < δ := div_pos hε_pos (by positivity)
  refine ⟨m, χ, hχ_sob, δ, hδ_pos, fun φ hφ_sob hφ_close => ?_⟩
  let S_op : (Vertical.Impl.Source H 1 3 hp3 × (Fin m → ℝ)) →L[ℝ] TargetLp H :=
    D_op.comp (ContinuousLinearMap.fst ℝ _ _) +
      (K_op φ hφ_sob).comp (ContinuousLinearMap.snd ℝ _ _)
  have hST_lt : ‖S_op - T_op‖ < ε := by
    have hbound : ‖S_op - T_op‖ ≤ (m : ℝ) * δ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
      have hdiff : (S_op - T_op) p =
          ∑ i : Fin m, p.2 i • toTargetLp H (φ i - χ i) (sobolevForm_sub H (hφ_sob i) (hχ_sob i)) := by
        apply Subtype.ext
        change ((D_op p.1 + K_op φ hφ_sob p.2) - (D_op p.1 + K_op χ hχ_sob p.2) : TargetLp H).1 = _
        rw [add_sub_add_left_eq_sub, Submodule.coe_sub, AddSubmonoidClass.coe_finset_sum]
        change (∑ i : Fin m, p.2 i • toTargetLp H (φ i) (hφ_sob i) : TargetLp H).1 -
            (∑ i : Fin m, p.2 i • toTargetLp H (χ i) (hχ_sob i) : TargetLp H).1 = _
        rw [AddSubmonoidClass.coe_finset_sum, AddSubmonoidClass.coe_finset_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        change p.2 i • toAmbient H (φ i) (hφ_sob i) - p.2 i • toAmbient H (χ i) (hχ_sob i) =
          p.2 i • toAmbient H (φ i - χ i) (sobolevForm_sub H (hφ_sob i) (hχ_sob i))
        rw [toAmbient_sub H (hφ_sob i) (hχ_sob i), smul_sub]
      rw [hdiff]
      calc ‖∑ i : Fin m, p.2 i • toTargetLp H (φ i - χ i) (sobolevForm_sub H (hφ_sob i) (hχ_sob i))‖
          ≤ ∑ i : Fin m, ‖p.2 i • toTargetLp H (φ i - χ i) (sobolevForm_sub H (hφ_sob i) (hχ_sob i))‖ :=
            norm_sum_le _ _
        _ = ∑ i : Fin m, ‖p.2 i‖ * ‖toTargetLp H (φ i - χ i) (sobolevForm_sub H (hφ_sob i) (hχ_sob i))‖ := by
            simp [norm_smul]
        _ ≤ ∑ _i : Fin m, ‖p‖ * δ := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _)
            · exact (norm_le_pi_norm p.2 i).trans (norm_snd_le p)
            · exact (norm_toTargetLp_le H _).trans (hφ_close i).le
        _ = (m : ℝ) * δ * ‖p‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hm_lt : (m : ℝ) * δ < ε := by
      calc (m : ℝ) * δ < ((m : ℝ) + 1) * δ :=
            mul_lt_mul_of_pos_right (by linarith) hδ_pos
        _ = ε := mul_div_cancel₀ ε (by positivity)
    exact hbound.trans_lt hm_lt
  have hS_surj : Function.Surjective S_op := hopen S_op hST_lt
  intro ζ hζ
  obtain ⟨⟨u, e⟩, hue⟩ := hS_surj (toTargetLp H ζ hζ)
  refine ⟨Vertical.Impl.sourceVal H 1 3 hp3 u, Vertical.Impl.sourceVal_mem H 1 3 hp3 u, e, ?_⟩
  let hdef_u := hdef (Vertical.Impl.sourceVal H 1 3 hp3 u) (Vertical.Impl.sourceVal_mem H 1 3 hp3 u)
  obtain ⟨w, hw, hd_tend, hf_tend⟩ := hdef_u.choose_spec.2
  have hlam_sob : SobolevForm H 1 3 (∑ i : Fin m, e i • φ i) :=
    sobolevForm_sum Finset.univ H _ fun i _ => sobolevForm_smul H (e i) (hφ_sob i)
  have hdiff_zero : formNorm H 1 3 (hdef_u.choose - (ζ - ∑ i : Fin m, e i • φ i)) = 0 := by
    have heq_amb : toAmbient H hdef_u.choose hdef_u.choose_spec.1 =
        toAmbient H (ζ - ∑ i : Fin m, e i • φ i) (sobolevForm_sub H hζ hlam_sob) := by
      have h1 := congrArg Subtype.val hue
      change (D_op u + K_op φ hφ_sob e : TargetLp H).1 = toAmbient H ζ hζ at h1
      rw [Submodule.coe_add, hK_eq φ hφ_sob e] at h1
      change toAmbient H hdef_u.choose hdef_u.choose_spec.1 +
        toAmbient H (∑ i : Fin m, e i • φ i) hlam_sob = toAmbient H ζ hζ at h1
      rw [toAmbient_sub H hζ hlam_sob]
      exact eq_sub_of_add_eq h1
    have hnorm0 : ‖toAmbient H (hdef_u.choose - (ζ - ∑ i : Fin m, e i • φ i))
        (sobolevForm_sub H hdef_u.choose_spec.1 (sobolevForm_sub H hζ hlam_sob))‖ = 0 := by
      rw [toAmbient_sub, heq_amb, sub_self, norm_zero]
    have hle := formNorm_le_card_mul_norm_toAmbient H
      (sobolevForm_sub H hdef_u.choose_spec.1 (sobolevForm_sub H hζ hlam_sob))
    rw [hnorm0, mul_zero] at hle
    exact le_antisymm hle (hform_nonneg _)
  refine ⟨w, hw, hd_tend, ?_⟩
  refine squeeze_zero (fun k => hform_nonneg _) (fun k => ?_) hf_tend
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  have heq : linearizedDbar c₀ (w k) - (ζ - ∑ i : Fin m, e i • φ i) =
      (linearizedDbar c₀ (w k) - hdef_u.choose) +
        (hdef_u.choose - (ζ - ∑ i : Fin m, e i • φ i)) := by abel
  rw [heq]
  have hle := hform_add_le _ _
    (sobolevForm_sub H (linearizedDbar_sobolevForm a b₀ (hw k)) hdef_u.choose_spec.1)
    (sobolevForm_sub H hdef_u.choose_spec.1 (sobolevForm_sub H hζ hlam_sob))
  linarith

end ImplicitAtlas.Impl.Full.GW.PerturbationExists
end
