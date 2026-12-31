import Mathlib
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevSectionsBanach.Algebra
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Pullback.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Extension.Basic

/-!
# Chart Sobolev Banach space `ChartW` and closed-embedding `ContDiffOn` lift

Provides:
* `contDiffOn_of_closedEmbedding`: lifting `ContDiffOn ℝ r (ι ∘ G) S` back along a bounded-below
  continuous linear map `ι : Y →L[ℝ] Z` where `Y` is a Banach space.
* `ChartW U hU k p hp`: the Banach space of `W^{k,p}(U)` a.e. classes.
* `ChartW.ofFun`, `ChartW.restrictCLM`, `ChartW.extByZeroCLM`, `ChartW.pullbackCLM`,
  `ChartW.ofContDiff`, `ChartW.norm_ofContDiff_le`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
  (extClassical_weak)

/-! ### Closed linear embedding lift for `ContDiffOn` -/

section ClosedEmbedding

variable {E Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem hasFDerivAt_of_closedEmbedding {ι : Y →L[ℝ] Z} {c : ℝ} (hc : 0 < c)
    (hlow : ∀ y : Y, c * ‖y‖ ≤ ‖ι y‖) {G : E → Y} {x : E} {L : E →L[ℝ] Z}
    (hL : HasFDerivAt (ι ∘ G) L x) :
    ∃ L₀ : E →L[ℝ] Y, ι.comp L₀ = L ∧ HasFDerivAt G L₀ x := by
  have hinj : Function.Injective ι := by
    intro y₁ y₂ h
    have h0 : c * ‖y₁ - y₂‖ ≤ 0 := by
      have := hlow (y₁ - y₂)
      rwa [map_sub, h, sub_self, norm_zero] at this
    have hn : ‖y₁ - y₂‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_right h0 hc) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  have hclosed : IsClosed (Set.range (ι : Y → Z)) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u y hu hy
    choose v hv using hu
    have hcau : CauchySeq v := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hy.cauchySeq (c * ε) (mul_pos hc hε)
      refine ⟨N, fun i hi j hj => ?_⟩
      rw [dist_eq_norm]
      have h1 : c * ‖v i - v j‖ ≤ ‖u i - u j‖ := by
        rw [← hv i, ← hv j, ← map_sub]
        exact hlow (v i - v j)
      have h2 : ‖u i - u j‖ < c * ε := by
        simpa [dist_eq_norm] using hN i hi j hj
      nlinarith
    obtain ⟨v₀, hv₀⟩ := cauchySeq_tendsto_of_complete hcau
    have hlim : Tendsto u atTop (𝓝 (ι v₀)) := by
      have := (ι.continuous.tendsto v₀).comp hv₀
      exact this.congr fun n => hv n
    exact ⟨v₀, tendsto_nhds_unique hlim hy⟩
  have hmem : ∀ v : E, L v ∈ Set.range (ι : Y → Z) := by
    intro v
    have hslope : Tendsto (fun t : ℝ => t⁻¹ • (ι (G (x + t • v)) - ι (G x)))
        (𝓝[≠] (0 : ℝ)) (𝓝 (L v)) := by
      have h1 : HasDerivAt (fun t : ℝ => ι (G (x + t • v))) (L v) (0 : ℝ) := by
        have hline : HasDerivAt (fun t : ℝ => x + t • v) v (0 : ℝ) := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
        have hL0 : HasFDerivAt (ι ∘ G) L (x + (0 : ℝ) • v) := by simpa using hL
        exact hL0.comp_hasDerivAt (0 : ℝ) hline
      simpa [slope_def_field, smul_sub, sub_zero] using h1.tendsto_slope_zero
    have hseq : Tendsto (fun n : ℕ => ((n : ℝ) + 1) • (ι (G (x + ((n : ℝ) + 1)⁻¹ • v)) - ι (G x)))
        atTop (𝓝 (L v)) := by
      have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        refine ⟨Nat.ceil b, fun n hn => ?_⟩
        have h1 : b ≤ (Nat.ceil b : ℝ) := Nat.le_ceil b
        have h2 : (Nat.ceil b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero.comp hnat, Eventually.of_forall fun n => ?_⟩
        exact inv_ne_zero (by positivity)
      have hc := hslope.comp hinv
      refine hc.congr fun n => ?_
      simp only [Function.comp_def, inv_inv]
    refine hclosed.mem_of_tendsto hseq (Eventually.of_forall fun n => ?_)
    refine ⟨((n : ℝ) + 1) • (G (x + ((n : ℝ) + 1)⁻¹ • v) - G x), ?_⟩
    rw [_root_.map_smul, map_sub]
  choose f hf using hmem
  let Llin : E →ₗ[ℝ] Y :=
    { toFun := f
      map_add' := fun v₁ v₂ => hinj (by rw [map_add, hf, hf, hf, map_add])
      map_smul' := fun r v => hinj (by simp [hf]) }
  have hLbound : ∀ v : E, ‖Llin v‖ ≤ (‖L‖ / c) * ‖v‖ := by
    intro v
    have h1 : c * ‖Llin v‖ ≤ ‖L v‖ := by
      have := hlow (Llin v)
      rwa [show ι (Llin v) = L v from hf v] at this
    have h2 : ‖L v‖ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  let L₀ : E →L[ℝ] Y := Llin.mkContinuous (‖L‖ / c) hLbound
  have hcomp : ι.comp L₀ = L := by
    ext v
    exact hf v
  refine ⟨L₀, hcomp, ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have ho := hasFDerivAt_iff_isLittleO_nhds_zero.1 hL
  rw [Asymptotics.isLittleO_iff] at ho ⊢
  intro ε hε
  filter_upwards [ho (mul_pos hc hε)] with h hh
  have h1 : c * ‖G (x + h) - G x - L₀ h‖ ≤ ‖ι (G (x + h)) - ι (G x) - L h‖ := by
    have := hlow (G (x + h) - G x - L₀ h)
    rwa [map_sub, map_sub, show ι (L₀ h) = L h from hf h] at this
  have h2 : ‖ι (G (x + h)) - ι (G x) - L h‖ ≤ c * ε * ‖h‖ := hh
  nlinarith

theorem contDiffOn_of_closedEmbedding.{u} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : IsOpen S) :
    ∀ (r : ℕ) {Y Z : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      [NormedAddCommGroup Z] [NormedSpace ℝ Z] {ι : Y →L[ℝ] Z} {c : ℝ} (_hc : 0 < c)
      (_hlow : ∀ y : Y, c * ‖y‖ ≤ ‖ι y‖) {G : E → Y},
      ContDiffOn ℝ (r : ℕ) (ι ∘ G) S → ContDiffOn ℝ (r : ℕ) G S
  | 0, Y, Z, _, _, _, _, _, ι, c, hc, hlow, G, hG => by
    rw [Nat.cast_zero, contDiffOn_zero] at hG ⊢
    intro x hx
    have hGx := hG x hx
    rw [Metric.continuousWithinAt_iff] at hGx ⊢
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hGx (c * ε) (mul_pos hc hε)
    refine ⟨δ, hδ, fun y hy hxy => ?_⟩
    have h1 : c * dist (G y) (G x) ≤ dist (ι (G y)) (ι (G x)) := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact hlow (G y - G x)
    have h2 : dist (ι (G y)) (ι (G x)) < c * ε := h hy hxy
    nlinarith
  | r + 1, Y, Z, _, _, _, _, _, ι, c, hc, hlow, G, hG => by
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hS] at hG ⊢
    have hdiff : ∀ x ∈ S, DifferentiableAt ℝ (ι ∘ G) x := fun x hx =>
      (hG.1 x hx).differentiableAt (hS.mem_nhds hx)
    have hlift : ∀ x ∈ S, ∃ L₀ : E →L[ℝ] Y, ι.comp L₀ = fderiv ℝ (ι ∘ G) x ∧ HasFDerivAt G L₀ x :=
      fun x hx => hasFDerivAt_of_closedEmbedding hc hlow (hdiff x hx).hasFDerivAt
    refine ⟨fun x hx => ?_, fun h => absurd h (WithTop.natCast_ne_top r), ?_⟩
    · obtain ⟨L₀, _, hL₀⟩ := hlift x hx
      exact hL₀.differentiableAt.differentiableWithinAt
    · let ιL : (E →L[ℝ] Y) →L[ℝ] (E →L[ℝ] Z) :=
        ContinuousLinearMap.compL ℝ E Y Z ι
      have hlowL : ∀ T : E →L[ℝ] Y, c * ‖T‖ ≤ ‖ιL T‖ := by
        intro T
        rw [← le_div_iff₀' hc]
        refine ContinuousLinearMap.opNorm_le_bound T (div_nonneg (norm_nonneg _) hc.le) fun v => ?_
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]
        calc ‖T v‖ * c = c * ‖T v‖ := mul_comm _ _
          _ ≤ ‖ι (T v)‖ := hlow (T v)
          _ = ‖ιL T v‖ := rfl
          _ ≤ ‖ιL T‖ * ‖v‖ := (ιL T).le_opNorm v
      have hcomp : ContDiffOn ℝ (r : ℕ) (ιL ∘ (fderiv ℝ G)) S := by
        refine hG.2.2.congr fun x hx => ?_
        obtain ⟨L₀, hcomp, hL₀⟩ := hlift x hx
        change ι.comp (fderiv ℝ G x) = fderiv ℝ (ι ∘ G) x
        rw [hL₀.fderiv, hcomp]
      exact contDiffOn_of_closedEmbedding hS r (Y := E →L[ℝ] Y) (Z := E →L[ℝ] Z) (ι := ιL) hc hlowL hcomp

end ClosedEmbedding

/-! ### The Banach space `ChartW U hU k p hp` -/

/-- The Banach space of `W^{k,p}(U)` a.e. classes on an open set `U ⊆ PlaneCoord`. -/
structure ChartW (U : Set PlaneCoord) (hU : IsOpen U) (k : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) where
  val : PlaneCoord →ₘ[volume.restrict U] ℝ
  mem : val ∈ ChartSobolevClasses U k p

namespace ChartW

variable {U : Set PlaneCoord} {hU : IsOpen U} {k : ℕ} {p : ℝ≥0∞} {hp : IsSobolevExponent p}

@[ext] theorem ext {x y : ChartW U hU k p hp} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private theorem banach (U : Set PlaneCoord) (hU : IsOpen U) (k : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) : ChartClassBanach U k p :=
  chartClassBanach U hU k p hp

instance : Zero (ChartW U hU k p hp) := ⟨⟨0, (banach U hU k p hp).1⟩⟩

instance : Add (ChartW U hU k p hp) :=
  ⟨fun x y => ⟨x.val + y.val, ((banach U hU k p hp).2.1 x.val x.mem y.val y.mem).1⟩⟩

instance : SMul ℝ (ChartW U hU k p hp) :=
  ⟨fun c x => ⟨c • x.val, ((banach U hU k p hp).2.2.1 c x.val x.mem).1⟩⟩

instance : Neg (ChartW U hU k p hp) := ⟨fun x => (-1 : ℝ) • x⟩

instance : Sub (ChartW U hU k p hp) := ⟨fun x y => x + -y⟩

@[simp] theorem val_zero : (0 : ChartW U hU k p hp).val = 0 := rfl
@[simp] theorem val_add (x y : ChartW U hU k p hp) : (x + y).val = x.val + y.val := rfl
@[simp] theorem val_smul (c : ℝ) (x : ChartW U hU k p hp) : (c • x).val = c • x.val := rfl
@[simp] theorem val_neg (x : ChartW U hU k p hp) : (-x).val = -x.val := by
  change (-1 : ℝ) • x.val = -x.val
  simp
@[simp] theorem val_sub (x y : ChartW U hU k p hp) : (x - y).val = x.val - y.val := by
  change x.val + (-1 : ℝ) • y.val = x.val - y.val
  simp [sub_eq_add_neg]

instance : AddCommGroup (ChartW U hU k p hp) where
  add_assoc a b c := ext (add_assoc a.val b.val c.val)
  zero_add a := ext (zero_add a.val)
  add_zero a := ext (add_zero a.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext (by simp [neg_add_cancel])
  add_comm a b := ext (add_comm a.val b.val)
  sub_eq_add_neg _ _ := rfl

instance : Module ℝ (ChartW U hU k p hp) where
  one_smul a := ext (one_smul ℝ a.val)
  mul_smul r s a := ext (mul_smul r s a.val)
  smul_zero r := ext (smul_zero r)
  smul_add r a b := ext (smul_add r a.val b.val)
  add_smul r s a := ext (add_smul r s a.val)
  zero_smul a := ext (zero_smul ℝ a.val)

instance : NormedAddCommGroup (ChartW U hU k p hp) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x => chartSobolevClassNorm U k p x.val
      map_zero' := by
        have h := (banach U hU k p hp).2.2.2.1 0 (banach U hU k p hp).1
        exact h.2.2 rfl
      add_le' := fun x y => ((banach U hU k p hp).2.1 x.val x.mem y.val y.mem).2
      neg' := fun x => by
        change chartSobolevClassNorm U k p (-x).val = chartSobolevClassNorm U k p x.val
        rw [val_neg, ← neg_one_smul ℝ x.val]
        have h := ((banach U hU k p hp).2.2.1 (-1 : ℝ) x.val x.mem).2
        simpa using h
      eq_zero_of_map_eq_zero' := fun x hx =>
        ext (((banach U hU k p hp).2.2.2.1 x.val x.mem).2.1 hx) }

theorem norm_def (x : ChartW U hU k p hp) : ‖x‖ = chartSobolevClassNorm U k p x.val := rfl

instance : NormedSpace ℝ (ChartW U hU k p hp) where
  norm_smul_le r x := by
    rw [norm_def, norm_def, val_smul, ((banach U hU k p hp).2.2.1 r x.val x.mem).2,
      Real.norm_eq_abs]

instance : CompleteSpace (ChartW U hU k p hp) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hcau : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ i j, m ≤ i → m ≤ j →
      chartSobolevClassNorm U k p ((u i).val - (u j).val) < ε := by
    intro ε hε
    obtain ⟨m, hm⟩ := Metric.cauchySeq_iff.1 hu ε hε
    exact ⟨m, fun i j hi hj => by simpa [dist_eq_norm, norm_def] using hm i hi j hj⟩
  obtain ⟨v, hv, hlim⟩ := (banach U hU k p hp).2.2.2.2 (fun n => (u n).val) (fun n => (u n).mem) hcau
  refine ⟨⟨v, hv⟩, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨m, hm⟩ := hlim ε hε
  exact ⟨m, fun i hi => by simpa [dist_eq_norm, norm_def] using hm i hi⟩

/-! ### Constructors and basic operations -/

theorem aeStronglyMeasurable_of_isChartSobolev {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k p f) : AEStronglyMeasurable f (volume.restrict U) := by
  obtain ⟨G, hG⟩ := hf
  have h00 : (0, 0) ∈ chartMultiIndices k := by simp [chartMultiIndices]
  exact (hG (0, 0) h00).2.aestronglyMeasurable.congr (hG (0, 0) h00).1.symm

/-- Construct a `ChartW` element from a Sobolev function `f : PlaneCoord → ℝ`. -/
def ofFun (f : PlaneCoord → ℝ) (hf : IsChartSobolev U k p f) : ChartW U hU k p hp where
  val := AEEqFun.mk f (aeStronglyMeasurable_of_isChartSobolev hf)
  mem := by
    obtain ⟨G, hG⟩ := hf
    exact ⟨G, (hasChartWeakJet_congr (AEEqFun.coeFn_mk f _).symm G).mp hG⟩

theorem coeFn_ofFun (f : PlaneCoord → ℝ) (hf : IsChartSobolev U k p f) :
    ((ofFun (hU := hU) (hp := hp) f hf).val : PlaneCoord → ℝ) =ᵐ[volume.restrict U] f :=
  AEEqFun.coeFn_mk f _

theorem norm_ofFun (f : PlaneCoord → ℝ) (hf : IsChartSobolev U k p f) :
    ‖ofFun (hU := hU) (hp := hp) f hf‖ = chartSobolevNorm U k p f :=
  chartSobolevNorm_congr_ae (coeFn_ofFun f hf)

theorem ofFun_congr_ae {f g : PlaneCoord → ℝ} (hf : IsChartSobolev U k p f)
    (hg : IsChartSobolev U k p g) (h : f =ᵐ[volume.restrict U] g) :
    ofFun (hU := hU) (hp := hp) f hf = ofFun (hU := hU) (hp := hp) g hg := by
  ext1
  exact AEEqFun.mk_eq_mk.2 h

private theorem mem_chartMultiIndices_iff {k : ℕ} {ab : ℕ × ℕ} :
    ab ∈ chartMultiIndices k ↔ ab.1 + ab.2 ≤ k := by
  simp [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

private theorem chartDirectionWord_length (ab : ℕ × ℕ) :
    (chartDirectionWord ab).length = ab.1 + ab.2 := by
  simp [chartDirectionWord]

theorem ofFun_zero (hf : IsChartSobolev U k p (fun _ => (0 : ℝ))) :
    ofFun (hU := hU) (hp := hp) (fun _ => 0) hf = 0 := by
  ext1
  exact AEEqFun.ext ((AEEqFun.coeFn_mk _ _).trans
    (AEEqFun.coeFn_zero (α := PlaneCoord) (β := ℝ) (μ := volume.restrict U)).symm)

theorem ofFun_add {f g : PlaneCoord → ℝ} (hf : IsChartSobolev U k p f)
    (hg : IsChartSobolev U k p g) (hfg : IsChartSobolev U k p (fun x => f x + g x)) :
    ofFun (hU := hU) (hp := hp) (fun x => f x + g x) hfg =
      ofFun (hU := hU) (hp := hp) f hf + ofFun (hU := hU) (hp := hp) g hg := by
  ext1
  exact AEEqFun.ext ((AEEqFun.coeFn_mk _ _).trans
    ((AEEqFun.coeFn_mk _ _).add (AEEqFun.coeFn_mk _ _)).symm |>.trans
    (AEEqFun.coeFn_add _ _).symm)

theorem ofFun_smul (c : ℝ) {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k p f)
    (hcf : IsChartSobolev U k p (fun x => c * f x)) :
    ofFun (hU := hU) (hp := hp) (fun x => c * f x) hcf =
      c • ofFun (hU := hU) (hp := hp) f hf := by
  ext1
  refine AEEqFun.ext ((AEEqFun.coeFn_mk _ _).trans ?_)
  filter_upwards [AEEqFun.coeFn_mk f (aeStronglyMeasurable_of_isChartSobolev hf),
    AEEqFun.coeFn_smul c (AEEqFun.mk f (aeStronglyMeasurable_of_isChartSobolev hf))] with x h1 h2
  change c * f x = (c • AEEqFun.mk f (aeStronglyMeasurable_of_isChartSobolev hf)) x
  rw [h2, Pi.smul_apply, smul_eq_mul, h1]

/-! ### Restriction to an open subset -/

/-- Continuous linear restriction `ChartW U →L[ℝ] ChartW V` for `V ⊆ U`. -/
def restrictCLM {V : Set PlaneCoord} (hV : IsOpen V) (hVU : V ⊆ U) :
    ChartW U hU k p hp →L[ℝ] ChartW V hV k p hp :=
  let hmem : ∀ x : ChartW U hU k p hp, IsChartSobolev V k p (x.val : PlaneCoord → ℝ) := fun x =>
    (isChartSobolevVec_restrict (ι := Unit) U V hV hVU k p
      (f := fun y _ => (x.val : PlaneCoord → ℝ) y) (fun _ => x.mem)) ()
  LinearMap.mkContinuous
    ({ toFun := fun x => ofFun (hU := hV) (hp := hp) (x.val : PlaneCoord → ℝ) (hmem x)
       map_add' := fun x y => by
         ext1
         refine AEEqFun.ext ?_
         have h1 := coeFn_ofFun (hU := hV) (hp := hp) ((x + y).val : PlaneCoord → ℝ) (hmem (x + y))
         have h2 := ae_restrict_of_ae_restrict_of_subset hVU (AEEqFun.coeFn_add x.val y.val)
         have h3 := AEEqFun.coeFn_add
           (ofFun (hU := hV) (hp := hp) (x.val : PlaneCoord → ℝ) (hmem x)).val
           (ofFun (hU := hV) (hp := hp) (y.val : PlaneCoord → ℝ) (hmem y)).val
         have hx := coeFn_ofFun (hU := hV) (hp := hp) (x.val : PlaneCoord → ℝ) (hmem x)
         have hy := coeFn_ofFun (hU := hV) (hp := hp) (y.val : PlaneCoord → ℝ) (hmem y)
         filter_upwards [h1, h2, h3, hx, hy] with z hz1 hz2 hz3 hzx hzy
         change ((ofFun (hU := hV) (hp := hp) ((x + y).val : PlaneCoord → ℝ) (hmem (x + y))).val : PlaneCoord → ℝ) z =
           (((ofFun (hU := hV) (hp := hp) (x.val : PlaneCoord → ℝ) (hmem x)).val +
             (ofFun (hU := hV) (hp := hp) (y.val : PlaneCoord → ℝ) (hmem y)).val : PlaneCoord →ₘ[volume.restrict V] ℝ) : PlaneCoord → ℝ) z
         rw [hz1, hz3]
         change ((x.val + y.val : PlaneCoord →ₘ[volume.restrict U] ℝ) : PlaneCoord → ℝ) z = _
         rw [hz2, Pi.add_apply, Pi.add_apply, hzx, hzy]
       map_smul' := fun c x => by
         ext1
         refine AEEqFun.ext ?_
         have h1 := coeFn_ofFun (hU := hV) (hp := hp) ((c • x).val : PlaneCoord → ℝ) (hmem (c • x))
         have h2 := ae_restrict_of_ae_restrict_of_subset hVU (AEEqFun.coeFn_smul c x.val)
         have h3 := AEEqFun.coeFn_smul c
           (ofFun (hU := hV) (hp := hp) (x.val : PlaneCoord → ℝ) (hmem x)).val
         have hx := coeFn_ofFun (hU := hV) (hp := hp) (x.val : PlaneCoord → ℝ) (hmem x)
         filter_upwards [h1, h2, h3, hx] with z hz1 hz2 hz3 hzx
         change ((ofFun (hU := hV) (hp := hp) ((c • x).val : PlaneCoord → ℝ) (hmem (c • x))).val : PlaneCoord → ℝ) z =
           ((c • (ofFun (hU := hV) (hp := hp) (x.val : PlaneCoord → ℝ) (hmem x)).val : PlaneCoord →ₘ[volume.restrict V] ℝ) : PlaneCoord → ℝ) z
         rw [hz1, hz3]
         change ((c • x.val : PlaneCoord →ₘ[volume.restrict U] ℝ) : PlaneCoord → ℝ) z = _
         rw [hz2, Pi.smul_apply, Pi.smul_apply, hzx] } :
      ChartW U hU k p hp →ₗ[ℝ] ChartW V hV k p hp)
    1
    (fun x => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, norm_ofFun]
      exact chartSobolevNorm_restrict hVU x.mem)

theorem restrictCLM_ofFun {V : Set PlaneCoord} (hV : IsOpen V) (hVU : V ⊆ U)
    (f : PlaneCoord → ℝ) (hf : IsChartSobolev U k p f) (hfV : IsChartSobolev V k p f) :
    restrictCLM (hU := hU) (hp := hp) hV hVU (ofFun f hf) = ofFun f hfV := by
  ext1
  refine AEEqFun.ext ?_
  have h1 : ((restrictCLM (hU := hU) (hp := hp) hV hVU (ofFun f hf)).val : PlaneCoord → ℝ) =ᵐ[volume.restrict V]
      ((ofFun (hU := hU) (hp := hp) f hf).val : PlaneCoord → ℝ) := AEEqFun.coeFn_mk _ _
  have h2 := ae_restrict_of_ae_restrict_of_subset hVU (coeFn_ofFun (hU := hU) (hp := hp) f hf)
  have h3 := coeFn_ofFun (hU := hV) (hp := hp) f hfV
  exact (h1.trans h2).trans h3.symm

/-! ### Classical `ContDiffOn` functions into `ChartW` -/

theorem chartWordDeriv_contDiffOn {W : Set PlaneCoord} (hW : IsOpen W) {m : ℕ}
    {f : PlaneCoord → ℝ} (hf : ContDiffOn ℝ (m : ℕ) f W) :
    ∀ w : List PlaneCoord, w.length ≤ m →
      ContDiffOn ℝ ((m - w.length : ℕ) : ℕ)
        (ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv w f) W
  | [], _ => by simpa [ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv] using hf
  | v :: w, hw => by
    have hlen : w.length ≤ m := le_trans (Nat.le_succ _) hw
    have ih := chartWordDeriv_contDiffOn hW hf w hlen
    have hstep : m - (v :: w).length + 1 = m - w.length := by
      simp only [List.length_cons] at hw ⊢; omega
    rw [← hstep] at ih
    have hfd : ContDiffOn ℝ ((m - (v :: w).length : ℕ) : ℕ)
        (fderiv ℝ (ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv w f)) W := by
      have h1 : ContDiffOn ℝ (((m - (v :: w).length : ℕ) : ℕ∞) + 1)
          (ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv w f) W := by
        simpa [Nat.cast_add, Nat.cast_one] using ih
      exact (h1.fderivWithin hW.uniqueDiffOn le_rfl).congr fun x hx =>
        (fderivWithin_of_isOpen hW hx).symm
    exact hfd.clm_apply contDiffOn_const

theorem chartWeakDerivWord_of_contDiffOn (hU : IsOpen U) {f : PlaneCoord → ℝ}
    (hf : ContDiffOn ℝ (k : ℕ) f U) :
    ∀ w : List PlaneCoord, w.length ≤ k →
      chartWeakDerivWord U w f
        (ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv w f)
  | [], _ => EventuallyEq.rfl
  | v :: w, hw => by
    have hlen : w.length ≤ k := le_trans (Nat.le_succ _) hw
    have ih := chartWeakDerivWord_of_contDiffOn hU hf w hlen
    have hc := chartWordDeriv_contDiffOn hU hf w hlen
    have h1 : ContDiffOn ℝ 1
        (ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv w f) U := by
      refine hc.of_le ?_
      have : 1 ≤ k - w.length := by simp at hw; omega
      exact_mod_cast this
    exact ⟨_, ih, extClassical_weak hU h1⟩

theorem hasChartWeakJet_of_contDiffOn (hU : IsOpen U) {W : Set PlaneCoord} (hW : IsOpen W)
    (hUW : IsChartRelCompact U W) {f : PlaneCoord → ℝ} (hf : ContDiffOn ℝ (k : ℕ) f W) :
    HasChartWeakJet U k p f (fun ab =>
      ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv
        (chartDirectionWord ab) f) := by
  intro ab hab
  have hlen : (chartDirectionWord ab).length ≤ k := by
    rw [chartDirectionWord_length]
    exact (mem_chartMultiIndices_iff.1 hab)
  have hUsub : U ⊆ W := subset_closure.trans hUW.2
  refine ⟨chartWeakDerivWord_of_contDiffOn hU (hf.mono hUsub) _ hlen, ?_⟩
  have hcont : ContinuousOn
      (ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv
        (chartDirectionWord ab) f) (closure U) :=
    ((chartWordDeriv_contDiffOn hW hf _ hlen).continuousOn).mono hUW.2
  have hmeas : AEStronglyMeasurable
      (ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv
        (chartDirectionWord ab) f) (volume.restrict U) :=
    (hcont.mono subset_closure).aestronglyMeasurable hU.measurableSet
  obtain ⟨M, hM⟩ := hUW.1.exists_bound_of_continuousOn hcont
  have hfin : volume U < ⊤ := (measure_mono subset_closure).trans_lt hUW.1.measure_lt_top
  haveI : IsFiniteMeasure (volume.restrict U) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  exact Memℒp.of_bound hmeas M (by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    exact hM x (subset_closure hx))

/-- Bound on `chartSobolevNorm U k p f` by a uniform bound `B` on all `chartWordDeriv` up to order
`k` on `U`, assuming `volume U < ⊤`. -/
theorem chartSobolevNorm_le_of_contDiffOn (hU : IsOpen U) (hp : IsSobolevExponent p)
    {W : Set PlaneCoord} (hW : IsOpen W)
    (hUW : IsChartRelCompact U W) {f : PlaneCoord → ℝ} (hf : ContDiffOn ℝ (k : ℕ) f W)
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ ab ∈ chartMultiIndices k, ∀ x ∈ U,
      ‖ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv
        (chartDirectionWord ab) f x‖ ≤ B) :
    chartSobolevNorm U k p f ≤
      ((chartMultiIndices k).card : ℝ) ^ (1 / p.toReal) * (volume U).toReal ^ (1 / p.toReal) * B := by
  have hjet := hasChartWeakJet_of_contDiffOn hU (p := p) hW hUW hf
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp.1).ne' hp.2.ne
  have hq1 : 0 < 1 / p.toReal := div_pos one_pos hq
  have hfin : volume U < ⊤ := (measure_mono subset_closure).trans_lt hUW.1.measure_lt_top
  have heq : chartSobolevNorm U k p f =
      (chartJetNormPow U k p (fun ab =>
        ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv
          (chartDirectionWord ab) f) ^ (1 / p.toReal)).toReal := by
    unfold chartSobolevNorm chartSobolevENorm
    rw [weakJetNormAgreement_ae U hU k p f _ hjet]
  rw [heq]
  have hterm : ∀ ab ∈ chartMultiIndices k,
      ∫⁻ x in U, (‖ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv
        (chartDirectionWord ab) f x‖₊ : ℝ≥0∞) ^ p.toReal ≤
      ENNReal.ofReal B ^ p.toReal * volume U := by
    intro ab hab
    calc ∫⁻ x in U, (‖ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv
            (chartDirectionWord ab) f x‖₊ : ℝ≥0∞) ^ p.toReal
        ≤ ∫⁻ _ in U, ENNReal.ofReal B ^ p.toReal := by
          refine setLIntegral_mono' hU.measurableSet fun x hx => ?_
          refine ENNReal.rpow_le_rpow ?_ hq.le
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (hbound ab hab x hx)
      _ = ENNReal.ofReal B ^ p.toReal * volume U := by simp
  have hpow : chartJetNormPow U k p (fun ab =>
      ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv
        (chartDirectionWord ab) f) ≤
      ((chartMultiIndices k).card : ℝ≥0∞) * (ENNReal.ofReal B ^ p.toReal * volume U) := by
    unfold chartJetNormPow
    calc ∑ ab ∈ chartMultiIndices k, ∫⁻ x in U,
            (‖ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv
              (chartDirectionWord ab) f x‖₊ : ℝ≥0∞) ^ p.toReal
        ≤ ∑ _ ∈ chartMultiIndices k, ENNReal.ofReal B ^ p.toReal * volume U :=
          Finset.sum_le_sum hterm
      _ = ((chartMultiIndices k).card : ℝ≥0∞) * (ENNReal.ofReal B ^ p.toReal * volume U) := by
          simp
  have hrhs_ne : (((chartMultiIndices k).card : ℝ≥0∞) * (ENNReal.ofReal B ^ p.toReal * volume U)) ^
      (1 / p.toReal) ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg hq1.le ?_
    refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ?_
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top) hfin.ne
  calc (chartJetNormPow U k p _ ^ (1 / p.toReal)).toReal
      ≤ ((((chartMultiIndices k).card : ℝ≥0∞) * (ENNReal.ofReal B ^ p.toReal * volume U)) ^
          (1 / p.toReal)).toReal :=
        ENNReal.toReal_mono hrhs_ne (ENNReal.rpow_le_rpow hpow hq1.le)
    _ = ((chartMultiIndices k).card : ℝ) ^ (1 / p.toReal) * (volume U).toReal ^ (1 / p.toReal) * B := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq1.le, ENNReal.mul_rpow_of_nonneg _ _ hq1.le,
          ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one,
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hB,
          ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow]
        simp only [ENNReal.toReal_nat]
        ring

/-! ### Multiplication by a compactly supported smooth cutoff and extension by zero -/

private theorem setIntegral_eq_of_vanish {W : Set PlaneCoord} {h : PlaneCoord → ℝ}
    (hh : ∀ x, x ∉ W → h x = 0) : ∫ x in W, h x = ∫ x, h x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero hh

/-- Multiplying a `chartWeakDeriv` on `V` by a smooth compactly supported `χ` with `tsupport χ ⊆ V`
yields a `chartWeakDeriv` on any open `U ⊇ V`. -/
theorem chartWeakDeriv_mul_cutoff (hU : IsOpen U) {V : Set PlaneCoord} (hV : IsOpen V) (hVU : V ⊆ U)
    {χ : PlaneCoord → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ V) {v : PlaneCoord} {f g : PlaneCoord → ℝ}
    (h : chartWeakDeriv V v f g) :
    chartWeakDeriv U v (fun x => χ x * f x) (fun x => χ x * g x + fderiv ℝ χ x v * f x) := by
  have hχd : ContDiff ℝ ∞ (fun x => fderiv ℝ χ x v) :=
    (hχ.fderiv_right (by simp)).clm_apply contDiff_const
  have hχds : tsupport (fun x => fderiv ℝ χ x v) ⊆ V := by
    refine (closure_minimal (fun x hx => ?_) (isClosed_tsupport χ)).trans hχs
    have hfd : fderiv ℝ χ x ≠ 0 := fun h0 => hx (by simp [h0])
    exact support_fderiv_subset ℝ hfd
  have hχdc : HasCompactSupport (fun x => fderiv ℝ χ x v) :=
    hχc.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun x hx => support_fderiv_subset ℝ fun h0 => hx (by simp [h0]))
        (isClosed_tsupport χ))
  have hloc_of : ∀ {a b : PlaneCoord → ℝ}, Continuous a → HasCompactSupport a → tsupport a ⊆ V →
      LocallyIntegrableOn b V volume → LocallyIntegrableOn (fun x => a x * b x) U volume := by
    intro a b hac haC has hb x _
    by_cases hxV : x ∈ V
    · obtain ⟨s, hs, hsb⟩ := hb x hxV
      have hsU : s ∈ 𝓝[U] x := by
        rw [mem_nhdsWithin] at hs ⊢
        obtain ⟨t, ht, hxt, hts⟩ := hs
        refine ⟨t ∩ V, ht.inter hV, ⟨hxt, hxV⟩, fun y hy => hts ⟨hy.1.1, hy.1.2⟩⟩
      obtain ⟨C, hC⟩ := haC.isCompact.exists_bound_of_continuousOn hac.continuousOn
      have hbdd : ∃ C', ∀ y, ‖a y‖ ≤ C' := ⟨max C 0, fun y => by
        by_cases hy : y ∈ tsupport a
        · exact (hC y hy).trans (le_max_left _ _)
        · rw [image_eq_zero_of_nmem_tsupport hy, norm_zero]; exact le_max_right _ _⟩
      obtain ⟨C', hC'⟩ := hbdd
      exact ⟨s, hsU, hsb.bdd_mul hac.aestronglyMeasurable ⟨C', hC'⟩⟩
    · have hopen : IsOpen (tsupport a)ᶜ := (isClosed_tsupport a).isOpen_compl
      have hx' : x ∈ (tsupport a)ᶜ := fun hm => hxV (has hm)
      refine ⟨(tsupport a)ᶜ, nhdsWithin_le_nhds (hopen.mem_nhds hx'), ?_⟩
      refine (integrableOn_zero (μ := volume) (s := (tsupport a)ᶜ)).congr_fun (fun y hy => ?_)
        hopen.measurableSet
      simp [image_eq_zero_of_nmem_tsupport hy]
  refine ⟨hloc_of hχ.continuous hχc hχs h.1,
    (hloc_of hχ.continuous hχc hχs h.2.1).add (hloc_of hχd.continuous hχdc hχds h.1),
    fun φ hφ => ?_⟩
  have hχφ : IsChartTestFunction V (fun x => χ x * φ x) := by
    refine ⟨fun m => (hχ.of_le (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))).mul (hφ.1 m), hχc.mul_right, ?_⟩
    exact (tsupport_mul_subset_left (f := χ) (g := φ)).trans hχs
  have htest := h.2.2 (fun x => χ x * φ x) hχφ
  have hprod : ∀ x, fderiv ℝ (fun y => χ y * φ y) x v =
      fderiv ℝ χ x v * φ x + χ x * fderiv ℝ φ x v := by
    intro x
    have h1 := ((hχ.differentiable (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)) x).hasFDerivAt.mul
      ((hφ.1 1).differentiable le_rfl x).hasFDerivAt).fderiv
    have h2 := congrArg (fun L : PlaneCoord →L[ℝ] ℝ => L v) h1
    simpa [mul_comm, add_comm] using h2
  have hV_eq : ∀ {hfn : PlaneCoord → ℝ}, (∀ x, x ∉ V → hfn x = 0) →
      ∫ x in U, hfn x = ∫ x in V, hfn x := fun {hfn} hh => by
    rw [setIntegral_eq_of_vanish (fun x hx => hh x fun hm => hx (hVU hm)),
      setIntegral_eq_of_vanish hh]
  have hχ0 : ∀ x, x ∉ V → χ x = 0 := fun x hx =>
    image_eq_zero_of_nmem_tsupport fun hm => hx (hχs hm)
  have hχd0 : ∀ x, x ∉ V → fderiv ℝ χ x v = 0 := fun x hx =>
    image_eq_zero_of_nmem_tsupport (f := fun y => fderiv ℝ χ y v) fun hm => hx (hχds hm)
  have hmul_intV : ∀ {F G : PlaneCoord → ℝ}, LocallyIntegrableOn F V volume →
      Continuous G → tsupport G ⊆ V → IsCompact (tsupport G) →
      IntegrableOn (fun x => F x * G x) V volume := by
    intro F G hF hGc hGs hGK
    obtain ⟨C, hC⟩ := hGK.exists_bound_of_continuousOn hGc.continuousOn
    have hK := (hF.integrableOn_compact_subset hGs hGK).bdd_mul
      hGc.aestronglyMeasurable ⟨max C 0, fun y => by
        by_cases hy : y ∈ tsupport G
        · exact (hC y hy).trans (le_max_left _ _)
        · rw [image_eq_zero_of_nmem_tsupport hy, norm_zero]; exact le_max_right _ _⟩
    have hsupp : Function.support (fun x => F x * G x) ⊆ tsupport G := fun x hx =>
      subset_tsupport G fun h0 => hx (by simp [h0])
    refine (integrableOn_iff_integrable_of_support_subset (s := V) (hsupp.trans hGs)).2 ?_
    exact (integrableOn_iff_integrable_of_support_subset (s := tsupport G) hsupp).1
      (hK.congr (Eventually.of_forall fun y => mul_comm _ _))
  have hint_f_dχφ : IntegrableOn (fun x => f x * (fderiv ℝ χ x v * φ x)) V volume :=
    hmul_intV h.1 (hχd.continuous.mul (hφ.1 0).continuous)
      ((tsupport_mul_subset_left (f := fun x => fderiv ℝ χ x v) (g := φ)).trans hχds)
      (hχdc.mul_right).isCompact
  have hint_f_χdφ : IntegrableOn (fun x => f x * (χ x * fderiv ℝ φ x v)) V volume :=
    hmul_intV h.1 (hχ.continuous.mul (((hφ.1 1).continuous_fderiv le_rfl).clm_apply continuous_const))
      ((tsupport_mul_subset_left (f := χ) (g := fun x => fderiv ℝ φ x v)).trans hχs)
      (hχc.mul_right).isCompact
  have hint_g_χφ : IntegrableOn (fun x => χ x * g x * φ x) V volume := by
    have h1 := hmul_intV h.2.1 (hχ.continuous.mul (hφ.1 0).continuous) hχφ.2.2 hχφ.2.1.isCompact
    exact h1.congr (Eventually.of_forall fun y => by ring)
  rw [hV_eq (fun x hx => by simp [hχ0 x hx]),
    hV_eq (fun x hx => by simp [hχ0 x hx, hχd0 x hx])]
  have h1 : (∫ x in V, f x * (fderiv ℝ (fun y => χ y * φ y) x) v) =
      (∫ x in V, f x * (fderiv ℝ χ x v * φ x)) + (∫ x in V, f x * (χ x * fderiv ℝ φ x v)) := by
    rw [← integral_add hint_f_dχφ hint_f_χdφ]
    refine setIntegral_congr_fun hV.measurableSet fun x _ => ?_
    rw [hprod x, mul_add]
  have h2 : (∫ x in V, (χ x * g x + fderiv ℝ χ x v * f x) * φ x) =
      (∫ x in V, χ x * g x * φ x) + (∫ x in V, f x * (fderiv ℝ χ x v * φ x)) := by
    rw [← integral_add hint_g_χφ hint_f_dχφ]
    refine setIntegral_congr_fun hV.measurableSet fun x _ => by ring
  have h3 : (∫ x in V, χ x * f x * (fderiv ℝ φ x) v) =
      ∫ x in V, f x * (χ x * (fderiv ℝ φ x) v) :=
    setIntegral_congr_fun hV.measurableSet fun x _ => by ring
  have h4 : (∫ x in V, g x * (χ x * φ x)) = ∫ x in V, χ x * g x * φ x :=
    setIntegral_congr_fun hV.measurableSet fun x _ => by ring
  rw [h1, h4] at htest
  rw [h3, h2]
  linarith

/-- Weak derivative of a finite sum. -/
theorem chartWeakDeriv_sum (hU : IsOpen U) {α : Type*} (s : Finset α) {v : PlaneCoord}
    {f g : α → PlaneCoord → ℝ} (h : ∀ a ∈ s, chartWeakDeriv U v (f a) (g a)) :
    chartWeakDeriv U v (fun x => ∑ a ∈ s, f a x) (fun x => ∑ a ∈ s, g a x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using locallyIntegrableOn_const (0 : ℝ),
      by simpa using locallyIntegrableOn_const (0 : ℝ), fun φ _ => by simp⟩
  | @insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    refine ⟨?_, ?_, fun φ hφ => ?_⟩
    · simpa [Finset.sum_insert ha] using h1.1.add h2.1
    · simpa [Finset.sum_insert ha] using h1.2.1.add h2.2.1
    · have hmul_int : ∀ {F G : PlaneCoord → ℝ}, LocallyIntegrableOn F U volume →
          Continuous G → tsupport G ⊆ U → IsCompact (tsupport G) →
          IntegrableOn (fun x => F x * G x) U volume := by
        intro F G hF hGc hGs hGK
        obtain ⟨C, hC⟩ := hGK.exists_bound_of_continuousOn hGc.continuousOn
        have hK := (hF.integrableOn_compact_subset hGs hGK).bdd_mul
          hGc.aestronglyMeasurable ⟨max C 0, fun y => by
            by_cases hy : y ∈ tsupport G
            · exact (hC y hy).trans (le_max_left _ _)
            · rw [image_eq_zero_of_nmem_tsupport hy, norm_zero]; exact le_max_right _ _⟩
        have hsupp : Function.support (fun x => F x * G x) ⊆ tsupport G := fun x hx =>
          subset_tsupport G fun h0 => hx (by simp [h0])
        refine (integrableOn_iff_integrable_of_support_subset (s := U) (hsupp.trans hGs)).2 ?_
        exact (integrableOn_iff_integrable_of_support_subset (s := tsupport G) hsupp).1
          (hK.congr (Eventually.of_forall fun y => mul_comm _ _))
      have hfd_cont : Continuous (fun x => (fderiv ℝ φ x) v) :=
        ((hφ.1 1).continuous_fderiv le_rfl).clm_apply continuous_const
      have hfd_tsupp : tsupport (fun x => (fderiv ℝ φ x) v) ⊆ tsupport φ :=
        closure_minimal (fun x hx => support_fderiv_subset ℝ fun h0 => hx (by simp [h0]))
          (isClosed_tsupport φ)
      have hfd_comp : IsCompact (tsupport (fun x => (fderiv ℝ φ x) v)) :=
        hφ.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _) hfd_tsupp
      have hint1 := hmul_int h1.1 hfd_cont (hfd_tsupp.trans hφ.2.2) hfd_comp
      have hint2 := hmul_int h2.1 hfd_cont (hfd_tsupp.trans hφ.2.2) hfd_comp
      have hint3 := hmul_int h1.2.1 (hφ.1 0).continuous hφ.2.2 hφ.2.1.isCompact
      have hint4 := hmul_int h2.2.1 (hφ.1 0).continuous hφ.2.2 hφ.2.1.isCompact
      have hl : (∫ x in U, (∑ b ∈ insert a s, f b x) * (fderiv ℝ φ x) v) =
          (∫ x in U, f a x * (fderiv ℝ φ x) v) + (∫ x in U, (∑ b ∈ s, f b x) * (fderiv ℝ φ x) v) := by
        rw [← integral_add hint1 hint2]
        refine setIntegral_congr_fun hU.measurableSet fun x _ => ?_
        rw [Finset.sum_insert ha, add_mul]
      have hr : (∫ x in U, (∑ b ∈ insert a s, g b x) * φ x) =
          (∫ x in U, g a x * φ x) + (∫ x in U, (∑ b ∈ s, g b x) * φ x) := by
        rw [← integral_add hint3 hint4]
        refine setIntegral_congr_fun hU.measurableSet fun x _ => ?_
        rw [Finset.sum_insert ha, add_mul]
      rw [hl, hr, h1.2.2 φ hφ, h2.2.2 φ hφ]
      ring

private theorem locallyIntegrableOn_congr_ae {V : Set PlaneCoord} {f g : PlaneCoord → ℝ}
    (hf : LocallyIntegrableOn f V volume) (hfg : f =ᵐ[volume.restrict V] g) :
    LocallyIntegrableOn g V volume := by
  intro x hx
  obtain ⟨s, hs, hint⟩ := hf x hx
  refine ⟨s ∩ V, Filter.inter_mem hs self_mem_nhdsWithin, ?_⟩
  exact (hint.mono_set inter_subset_left).congr
    (ae_restrict_of_ae_restrict_of_subset inter_subset_right hfg)

/-- One-step weak derivative relation between jet components on `V`. -/
private theorem jet_step_dir1 {V : Set PlaneCoord} (hV : IsOpen V) {f : PlaneCoord → ℝ}
    {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasChartWeakJet V k p f G) {b : ℕ} (hb : b + 1 ≤ k) :
    chartWeakDeriv V (planeDir 1) (G (0, b)) (G (0, b + 1)) := by
  have h0 : (0, b) ∈ chartMultiIndices k := mem_chartMultiIndices_iff.2 (by omega)
  have h1 : (0, b + 1) ∈ chartMultiIndices k := mem_chartMultiIndices_iff.2 (by omega)
  have hstep : chartWeakDerivMulti V (0, b + 1) f (G (0, b + 1)) := (hG (0, b + 1) h1).1
  unfold chartWeakDerivMulti chartDirectionWord at hstep
  simp only [List.replicate_zero, List.nil_append, List.replicate_succ] at hstep
  obtain ⟨h, hw, hd⟩ := hstep
  have hae : h =ᵐ[volume.restrict V] G (0, b) :=
    weakWordUnique_ae V hV (chartDirectionWord (0, b)) f f h (G (0, b)) EventuallyEq.rfl
      (by simpa [chartDirectionWord] using hw) (hG (0, b) h0).1
  refine ⟨locallyIntegrableOn_congr_ae hd.1 hae, hd.2.1, fun φ hφ => ?_⟩
  rw [← hd.2.2 φ hφ]
  refine setIntegral_congr_ae hV.measurableSet ?_
  filter_upwards [(ae_restrict_iff' hV.measurableSet).1 hae] with x hx hxV
  rw [hx hxV]

private theorem jet_step_dir0 {V : Set PlaneCoord} (hV : IsOpen V) {f : PlaneCoord → ℝ}
    {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasChartWeakJet V k p f G) {a b : ℕ}
    (hab : a + 1 + b ≤ k) :
    chartWeakDeriv V (planeDir 0) (G (a, b)) (G (a + 1, b)) := by
  have h0 : (a, b) ∈ chartMultiIndices k := mem_chartMultiIndices_iff.2 (by omega)
  have h1 : (a + 1, b) ∈ chartMultiIndices k := mem_chartMultiIndices_iff.2 (by omega)
  have hstep : chartWeakDerivMulti V (a + 1, b) f (G (a + 1, b)) := (hG (a + 1, b) h1).1
  unfold chartWeakDerivMulti chartDirectionWord at hstep
  simp only [List.replicate_succ, List.cons_append] at hstep
  obtain ⟨h, hw, hd⟩ := hstep
  have hae : h =ᵐ[volume.restrict V] G (a, b) :=
    weakWordUnique_ae V hV (chartDirectionWord (a, b)) f f h (G (a, b)) EventuallyEq.rfl
      (by simpa [chartDirectionWord] using hw) (hG (a, b) h0).1
  refine ⟨locallyIntegrableOn_congr_ae hd.1 hae, hd.2.1, fun φ hφ => ?_⟩
  rw [← hd.2.2 φ hφ]
  refine setIntegral_congr_ae hV.measurableSet ?_
  filter_upwards [(ae_restrict_iff' hV.measurableSet).1 hae] with x hx hxV
  rw [hx hxV]

set_option maxHeartbeats 800000 in
/-- Smooth compactly supported cutoff `χ` with `tsupport χ ⊆ V ⊆ U` induces a bounded linear
extension-by-zero operator `ChartW V →L[ℝ] ChartW U`. -/
theorem exists_extByZeroCLM {V : Set PlaneCoord} (hV : IsOpen V) (hVU : V ⊆ U)
    {χ : PlaneCoord → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ V) :
    ∃ T : ChartW V hV k p hp →L[ℝ] ChartW U hU k p hp,
      ∀ (f : PlaneCoord → ℝ) (hf : IsChartSobolev V k p f),
        ((T (ofFun f hf)).val : PlaneCoord → ℝ) =ᵐ[volume.restrict U] fun x => χ x * f x := by
  -- For each multi-index (a, b), define the Leibniz jet term explicitly.
  let Dχ : ℕ × ℕ → PlaneCoord → ℝ := fun ab =>
    ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv
      (chartDirectionWord ab) χ
  have hDχ_smooth : ∀ ab, ContDiff ℝ ∞ (Dχ ab) := by
    intro ab
    suffices ∀ w : List PlaneCoord, ContDiff ℝ ∞
        (ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv w χ) from
      this (chartDirectionWord ab)
    intro w
    induction w with
    | nil => exact hχ
    | cons v w ih => exact (ih.fderiv_right (by simp)).clm_apply contDiff_const
  have hDχ_tsupp : ∀ ab, tsupport (Dχ ab) ⊆ tsupport χ := by
    intro ab
    suffices ∀ w : List PlaneCoord,
        tsupport (ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv w χ) ⊆
          tsupport χ from this (chartDirectionWord ab)
    intro w
    induction w with
    | nil => exact Subset.rfl
    | cons v w ih =>
      refine closure_minimal (fun x hx => ?_) (isClosed_tsupport χ)
      have hfd : fderiv ℝ (ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv w χ) x ≠ 0 :=
        fun h0 => hx (by simp [ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv, h0])
      exact ih (support_fderiv_subset ℝ hfd)
  have hDχ_comp : ∀ ab, HasCompactSupport (Dχ ab) := fun ab =>
    hχc.isCompact.of_isClosed_subset (isClosed_tsupport _) (hDχ_tsupp ab)
  have hDχ_bdd : ∀ ab, ∃ C ≥ 0, ∀ x, ‖Dχ ab x‖ ≤ C := by
    intro ab
    obtain ⟨C, hC⟩ := (hDχ_comp ab).isCompact.exists_bound_of_continuousOn
      (hDχ_smooth ab).continuous.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx : x ∈ tsupport (Dχ ab)
    · exact (hC x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_nmem_tsupport hx, norm_zero]; exact le_max_right _ _
  choose Cχ hCχ0 hCχ using hDχ_bdd
  -- Leibniz formula: H(a, b) = ∑ i ∈ range (a+1), ∑ j ∈ range (b+1), (a.choose i * b.choose j) * Dχ(a-i, b-j) * G(i, j)
  let Hjet (G : ℕ × ℕ → PlaneCoord → ℝ) (ab : ℕ × ℕ) (x : PlaneCoord) : ℝ :=
    ∑ i ∈ Finset.range (ab.1 + 1), ∑ j ∈ Finset.range (ab.2 + 1),
      ((ab.1.choose i : ℝ) * (ab.2.choose j : ℝ)) * Dχ (ab.1 - i, ab.2 - j) x * G (i, j) x
  have hDχ_step1 : ∀ b x, fderiv ℝ (Dχ (0, b)) x (planeDir 1) = Dχ (0, b + 1) x := by
    intro b x
    simp [Dχ, chartDirectionWord, List.replicate_succ,
      ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv]
  have hDχ_step0 : ∀ a b x, fderiv ℝ (Dχ (a, b)) x (planeDir 0) = Dχ (a + 1, b) x := by
    intro a b x
    simp [Dχ, chartDirectionWord, List.replicate_succ,
      ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv]
  have hword : ∀ (f : PlaneCoord → ℝ) (G : ℕ × ℕ → PlaneCoord → ℝ),
      HasChartWeakJet V k p f G →
      ∀ ab ∈ chartMultiIndices k, chartWeakDerivMulti U ab (fun x => χ x * f x) (Hjet G ab) := by
    intro f G hG ab hab
    rcases ab with ⟨a, b⟩
    have hab' : a + b ≤ k := mem_chartMultiIndices_iff.1 hab
    clear hab
    induction a with
    | zero =>
      induction b with
      | zero =>
        change ∀ᵐ x ∂volume.restrict U, χ x * f x = Hjet G (0, 0) x
        have hf0 : f =ᵐ[volume.restrict V] G (0, 0) :=
          (hG (0, 0) (mem_chartMultiIndices_iff.2 (Nat.zero_le _))).1
        rw [ae_restrict_iff' hU.measurableSet]
        filter_upwards [(ae_restrict_iff' hV.measurableSet).1 hf0] with x hx _
        by_cases hxV : x ∈ V
        · simp [Hjet, Dχ, chartDirectionWord,
            ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv, hx hxV]
        · have h0 : χ x = 0 := image_eq_zero_of_nmem_tsupport fun hm => hxV (hχs hm)
          simp [Hjet, Dχ, chartDirectionWord,
            ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv, h0]
      | succ b ihb =>
        have hprev := ihb (by omega)
        change ∃ h, chartWeakDerivWord U (chartDirectionWord (0, b)) (fun x => χ x * f x) h ∧
          chartWeakDeriv U (planeDir 1) h (Hjet G (0, b + 1))
        refine ⟨Hjet G (0, b), hprev, ?_⟩
        have hterms : ∀ j ∈ Finset.range (b + 1),
            chartWeakDeriv U (planeDir 1)
              (fun x => (b.choose j : ℝ) * Dχ (0, b - j) x * G (0, j) x)
              (fun x => (b.choose j : ℝ) * Dχ (0, b - j) x * G (0, j + 1) x +
                (b.choose j : ℝ) * Dχ (0, b - j + 1) x * G (0, j) x) := by
          intro j hj
          have hjb : j ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          have hmul := chartWeakDeriv_mul_cutoff hU hV hVU
            (χ := fun x => (b.choose j : ℝ) * Dχ (0, b - j) x)
            (contDiff_const.mul (hDχ_smooth (0, b - j)))
            ((hDχ_comp (0, b - j)).mul_left)
            ((tsupport_mul_subset_right (f := fun _ => (b.choose j : ℝ))
              (g := Dχ (0, b - j))).trans ((hDχ_tsupp (0, b - j)).trans hχs))
            (jet_step_dir1 hV hG (b := j) (by omega))
          have hfd : ∀ x, fderiv ℝ (fun y => (b.choose j : ℝ) * Dχ (0, b - j) y) x (planeDir 1) =
              (b.choose j : ℝ) * Dχ (0, b - j + 1) x := by
            intro x
            rw [fderiv_const_mul ((hDχ_smooth (0, b - j)).differentiable
              (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)) x)]
            simp [hDχ_step1]
          simpa [hfd, mul_assoc] using hmul
        have hsum := chartWeakDeriv_sum hU (Finset.range (b + 1)) hterms
        have heq1 : (fun x => ∑ j ∈ Finset.range (b + 1),
            (b.choose j : ℝ) * Dχ (0, b - j) x * G (0, j) x) = Hjet G (0, b) := by
          funext x; simp [Hjet]
        have heq2 : (fun x => ∑ j ∈ Finset.range (b + 1),
            ((b.choose j : ℝ) * Dχ (0, b - j) x * G (0, j + 1) x +
              (b.choose j : ℝ) * Dχ (0, b - j + 1) x * G (0, j) x)) = Hjet G (0, b + 1) := by
          funext x
          simp only [Hjet, zero_add, Finset.sum_range_one, Nat.choose_zero_right,
            Nat.cast_one, one_mul, Nat.sub_zero]
          rw [Finset.sum_add_distrib]
          have hsplit : (∑ j ∈ Finset.range (b + 1),
              (b.choose j : ℝ) * Dχ (0, b - j + 1) x * G (0, j) x) =
              (∑ j ∈ Finset.range b, (b.choose (j + 1) : ℝ) * Dχ (0, b - (j + 1) + 1) x * G (0, j + 1) x) +
              (b.choose 0 : ℝ) * Dχ (0, b - 0 + 1) x * G (0, 0) x := by
            rw [Finset.sum_range_succ']
          have hsplit2 : (∑ j ∈ Finset.range (b + 1),
              (b.choose j : ℝ) * Dχ (0, b - j) x * G (0, j + 1) x) =
              (∑ j ∈ Finset.range b, (b.choose j : ℝ) * Dχ (0, b - j) x * G (0, j + 1) x) +
              (b.choose b : ℝ) * Dχ (0, b - b) x * G (0, b + 1) x := by
            rw [Finset.sum_range_succ]
          rw [hsplit, hsplit2]
          conv_rhs => rw [Finset.sum_range_succ', Finset.sum_range_succ]
          simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self,
            Nat.cast_one, one_mul]
          have hmid : (∑ j ∈ Finset.range b, (b.choose j : ℝ) * Dχ (0, b - j) x * G (0, j + 1) x) +
              (∑ j ∈ Finset.range b, (b.choose (j + 1) : ℝ) * Dχ (0, b - (j + 1) + 1) x * G (0, j + 1) x) =
              ∑ j ∈ Finset.range b, ((b + 1).choose (j + 1) : ℝ) * Dχ (0, b - j) x * G (0, j + 1) x := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjb : j < b := Finset.mem_range.1 hj
            have hsub : b - (j + 1) + 1 = b - j := by omega
            rw [hsub, Nat.choose_succ_succ, Nat.cast_add]
            ring
          have hsub_rhs : ∀ j ∈ Finset.range b, b + 1 - (j + 1) = b - j := fun _ _ => by omega
          have hrhs_mid : (∑ j ∈ Finset.range b, ((b + 1).choose (j + 1) : ℝ) * Dχ (0, b + 1 - (j + 1)) x * G (0, j + 1) x) =
              ∑ j ∈ Finset.range b, ((b + 1).choose (j + 1) : ℝ) * Dχ (0, b - j) x * G (0, j + 1) x :=
            Finset.sum_congr rfl fun j hj => by rw [hsub_rhs j hj]
          rw [hrhs_mid]
          linarith
        rwa [heq1, heq2] at hsum
    | succ a iha =>
      have hprev := iha (by omega)
      change ∃ h, chartWeakDerivWord U (chartDirectionWord (a, b)) (fun x => χ x * f x) h ∧
        chartWeakDeriv U (planeDir 0) h (Hjet G (a + 1, b))
      refine ⟨Hjet G (a, b), hprev, ?_⟩
      have hterms : ∀ ij ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1),
          chartWeakDeriv U (planeDir 0)
            (fun x => ((a.choose ij.1 : ℝ) * (b.choose ij.2 : ℝ)) * Dχ (a - ij.1, b - ij.2) x * G (ij.1, ij.2) x)
            (fun x => ((a.choose ij.1 : ℝ) * (b.choose ij.2 : ℝ)) * Dχ (a - ij.1, b - ij.2) x * G (ij.1 + 1, ij.2) x +
              ((a.choose ij.1 : ℝ) * (b.choose ij.2 : ℝ)) * Dχ (a - ij.1 + 1, b - ij.2) x * G (ij.1, ij.2) x) := by
        intro ij hij
        rcases Finset.mem_product.1 hij with ⟨hi, hj⟩
        have hia : ij.1 ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have hjb : ij.2 ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have hmul := chartWeakDeriv_mul_cutoff hU hV hVU
          (χ := fun x => ((a.choose ij.1 : ℝ) * (b.choose ij.2 : ℝ)) * Dχ (a - ij.1, b - ij.2) x)
          (contDiff_const.mul (hDχ_smooth (a - ij.1, b - ij.2)))
          ((hDχ_comp (a - ij.1, b - ij.2)).mul_left)
          ((tsupport_mul_subset_right (f := fun _ => (a.choose ij.1 : ℝ) * (b.choose ij.2 : ℝ))
            (g := Dχ (a - ij.1, b - ij.2))).trans ((hDχ_tsupp (a - ij.1, b - ij.2)).trans hχs))
          (jet_step_dir0 hV hG (a := ij.1) (b := ij.2) (by omega))
        have hfd : ∀ x, fderiv ℝ (fun y => ((a.choose ij.1 : ℝ) * (b.choose ij.2 : ℝ)) *
            Dχ (a - ij.1, b - ij.2) y) x (planeDir 0) =
            ((a.choose ij.1 : ℝ) * (b.choose ij.2 : ℝ)) * Dχ (a - ij.1 + 1, b - ij.2) x := by
          intro x
          rw [fderiv_const_mul ((hDχ_smooth (a - ij.1, b - ij.2)).differentiable
            (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)) x)]
          simp [hDχ_step0]
        have hmul' : chartWeakDeriv U (planeDir 0)
            (fun x => ((a.choose ij.1 : ℝ) * (b.choose ij.2 : ℝ)) * Dχ (a - ij.1, b - ij.2) x * G ij x)
            (fun x => ((a.choose ij.1 : ℝ) * (b.choose ij.2 : ℝ)) * Dχ (a - ij.1, b - ij.2) x * G (ij.1 + 1, ij.2) x +
              ((a.choose ij.1 : ℝ) * (b.choose ij.2 : ℝ)) * Dχ (a - ij.1 + 1, b - ij.2) x * G ij x) := by
          convert hmul using 1
          funext x
          rw [hfd x]
        exact hmul'
      have hsum := chartWeakDeriv_sum hU (Finset.range (a + 1) ×ˢ Finset.range (b + 1)) hterms
      have heq1 : (fun x => ∑ ij ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1),
          ((a.choose ij.1 : ℝ) * (b.choose ij.2 : ℝ)) * Dχ (a - ij.1, b - ij.2) x * G (ij.1, ij.2) x) =
          Hjet G (a, b) := by
        funext x; simp [Hjet, Finset.sum_product]
      have heq2 : (fun x => ∑ ij ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1),
          (((a.choose ij.1 : ℝ) * (b.choose ij.2 : ℝ)) * Dχ (a - ij.1, b - ij.2) x * G (ij.1 + 1, ij.2) x +
            ((a.choose ij.1 : ℝ) * (b.choose ij.2 : ℝ)) * Dχ (a - ij.1 + 1, b - ij.2) x * G (ij.1, ij.2) x)) =
          Hjet G (a + 1, b) := by
        funext x
        simp only [Hjet]
        rw [Finset.sum_product, Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_add_distrib]
        have hsplit : (∑ i ∈ Finset.range (a + 1),
            ((a.choose i : ℝ) * (b.choose j : ℝ)) * Dχ (a - i + 1, b - j) x * G (i, j) x) =
            (∑ i ∈ Finset.range a, ((a.choose (i + 1) : ℝ) * (b.choose j : ℝ)) *
              Dχ (a - (i + 1) + 1, b - j) x * G (i + 1, j) x) +
            ((a.choose 0 : ℝ) * (b.choose j : ℝ)) * Dχ (a - 0 + 1, b - j) x * G (0, j) x := by
          rw [Finset.sum_range_succ']
        have hsplit2 : (∑ i ∈ Finset.range (a + 1),
            ((a.choose i : ℝ) * (b.choose j : ℝ)) * Dχ (a - i, b - j) x * G (i + 1, j) x) =
            (∑ i ∈ Finset.range a, ((a.choose i : ℝ) * (b.choose j : ℝ)) *
              Dχ (a - i, b - j) x * G (i + 1, j) x) +
            ((a.choose a : ℝ) * (b.choose j : ℝ)) * Dχ (a - a, b - j) x * G (a + 1, j) x := by
          rw [Finset.sum_range_succ]
        rw [hsplit, hsplit2]
        conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self,
          Nat.cast_one, one_mul]
        have hmid : (∑ i ∈ Finset.range a, ((a.choose i : ℝ) * (b.choose j : ℝ)) *
              Dχ (a - i, b - j) x * G (i + 1, j) x) +
            (∑ i ∈ Finset.range a, ((a.choose (i + 1) : ℝ) * (b.choose j : ℝ)) *
              Dχ (a - (i + 1) + 1, b - j) x * G (i + 1, j) x) =
            ∑ i ∈ Finset.range a, (((a + 1).choose (i + 1) : ℝ) * (b.choose j : ℝ)) *
              Dχ (a - i, b - j) x * G (i + 1, j) x := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hia : i < a := Finset.mem_range.1 hi
          have hsub : a - (i + 1) + 1 = a - i := by omega
          rw [hsub, Nat.choose_succ_succ, Nat.cast_add]
          ring
        have hrhs_mid : (∑ i ∈ Finset.range a, (((a + 1).choose (i + 1) : ℝ) * (b.choose j : ℝ)) *
              Dχ (a + 1 - (i + 1), b - j) x * G (i + 1, j) x) =
            ∑ i ∈ Finset.range a, (((a + 1).choose (i + 1) : ℝ) * (b.choose j : ℝ)) *
              Dχ (a - i, b - j) x * G (i + 1, j) x :=
          Finset.sum_congr rfl fun i _ => by rw [show a + 1 - (i + 1) = a - i by omega]
        rw [hrhs_mid]
        linarith
      rwa [heq1, heq2] at hsum
  -- Now bound the L^p norm of each Hjet G ab in terms of chartSobolevNorm V k p f.
  have hmemLp_term : ∀ (ab ij : ℕ × ℕ) (c : ℝ) (g : PlaneCoord → ℝ),
      Memℒp g p (volume.restrict V) →
      Memℒp (fun x => c * Dχ ab x * g x) p (volume.restrict U) ∧
      (eLpNorm (fun x => c * Dχ ab x * g x) p (volume.restrict U)).toReal ≤
        |c| * Cχ ab * (eLpNorm g p (volume.restrict V)).toReal := by
    intro ab ij c g hg
    have h0 : ∀ x, x ∉ V → c * Dχ ab x * g x = 0 := fun x hx => by
      have : Dχ ab x = 0 := image_eq_zero_of_nmem_tsupport fun hm => hx (hχs (hDχ_tsupp ab hm))
      simp [this]
    have hmeasV : AEStronglyMeasurable (fun x => c * Dχ ab x * g x) (volume.restrict V) :=
      ((continuous_const.mul (hDχ_smooth ab).continuous).aestronglyMeasurable).mul hg.aestronglyMeasurable
    have hmeasU : AEStronglyMeasurable (fun x => c * Dχ ab x * g x) (volume.restrict U) := by
      have h1 : AEStronglyMeasurable (V.indicator (fun x => c * Dχ ab x * g x)) (volume.restrict U) := by
        rw [aestronglyMeasurable_indicator_iff hV.measurableSet, Measure.restrict_restrict hV.measurableSet,
          inter_eq_left.2 hVU]
        exact hmeasV
      refine h1.congr (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ V
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_not_mem hx, h0 x hx]
    have hnorm_eq : eLpNorm (fun x => c * Dχ ab x * g x) p (volume.restrict U) =
        eLpNorm (fun x => c * Dχ ab x * g x) p (volume.restrict V) := by
      have h1 : eLpNorm (fun x => c * Dχ ab x * g x) p (volume.restrict U) =
          eLpNorm (V.indicator (fun x => c * Dχ ab x * g x)) p (volume.restrict U) :=
        eLpNorm_congr_ae (Eventually.of_forall fun x => by
          by_cases hx : x ∈ V
          · simp [Set.indicator_of_mem hx]
          · simp [Set.indicator_of_not_mem hx, h0 x hx])
      rw [h1, eLpNorm_indicator_eq_eLpNorm_restrict hV.measurableSet,
        Measure.restrict_restrict hV.measurableSet, inter_eq_left.2 hVU]
    have hle : eLpNorm (fun x => c * Dχ ab x * g x) p (volume.restrict V) ≤
        ENNReal.ofReal (|c| * Cχ ab) * eLpNorm g p (volume.restrict V) := by
      calc eLpNorm (fun x => c * Dχ ab x * g x) p (volume.restrict V)
          ≤ eLpNorm ((|c| * Cχ ab) • g) p (volume.restrict V) := by
            refine eLpNorm_mono_ae (Eventually.of_forall fun x => ?_)
            simp only [Pi.smul_apply, Real.norm_eq_abs, smul_eq_mul, abs_mul,
              abs_of_nonneg (hCχ0 ab), abs_abs]
            have h1 : |Dχ ab x| ≤ Cχ ab := by simpa [Real.norm_eq_abs] using hCχ ab x
            gcongr
        _ = ENNReal.ofReal (|c| * Cχ ab) * eLpNorm g p (volume.restrict V) := by
            rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (mul_nonneg (abs_nonneg c) (hCχ0 ab))]
    refine ⟨⟨hmeasU, hnorm_eq.symm ▸ hle.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top)⟩, ?_⟩
    rw [hnorm_eq]
    calc (eLpNorm (fun x => c * Dχ ab x * g x) p (volume.restrict V)).toReal
        ≤ (ENNReal.ofReal (|c| * Cχ ab) * eLpNorm g p (volume.restrict V)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top) hle
      _ = |c| * Cχ ab * (eLpNorm g p (volume.restrict V)).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg c) (hCχ0 ab))]
  -- Combine into a global bound `C_ext` independent of `f`!
  let C_ab (ab : ℕ × ℕ) : ℝ :=
    ∑ i ∈ Finset.range (ab.1 + 1), ∑ j ∈ Finset.range (ab.2 + 1),
      ((ab.1.choose i : ℝ) * (ab.2.choose j : ℝ)) * Cχ (ab.1 - i, ab.2 - j)
  let C_ext : ℝ := ∑ ab ∈ chartMultiIndices k, C_ab ab
  have hC_ext0 : 0 ≤ C_ext := Finset.sum_nonneg fun ab _ =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hCχ0 _)
  have hjet_all : ∀ (f : PlaneCoord → ℝ) (hf : IsChartSobolev V k p f),
      IsChartSobolev U k p (fun x => χ x * f x) ∧
      chartSobolevNorm U k p (fun x => χ x * f x) ≤ C_ext * chartSobolevNorm V k p f := by
    intro f hf
    obtain ⟨G, hG⟩ := hf
    have hHmem : ∀ ab ∈ chartMultiIndices k, Memℒp (Hjet G ab) p (volume.restrict U) ∧
        (eLpNorm (Hjet G ab) p (volume.restrict U)).toReal ≤ C_ab ab * chartSobolevNorm V k p f := by
      intro ab hab
      have hab' : ab.1 + ab.2 ≤ k := mem_chartMultiIndices_iff.1 hab
      have hGnorm : ∀ ij ∈ chartMultiIndices k,
          (eLpNorm (G ij) p (volume.restrict V)).toReal ≤ chartSobolevNorm V k p f := by
        intro ij hij
        have h1 := (jetNormBounds V hV k p hp G fun c hc => (hG c hc).2).1 ij hij
        have h2 : chartSobolevNorm V k p f =
            (chartJetNormPow V k p G ^ (1 / p.toReal)).toReal := by
          unfold chartSobolevNorm chartSobolevENorm
          rw [weakJetNormAgreement_ae V hV k p f G hG]
        rwa [← h2] at h1
      let S : Finset (ℕ × ℕ) := Finset.range (ab.1 + 1) ×ˢ Finset.range (ab.2 + 1)
      let coeff (ij : ℕ × ℕ) : ℝ := (ab.1.choose ij.1 : ℝ) * (ab.2.choose ij.2 : ℝ)
      let term (ij : ℕ × ℕ) (x : PlaneCoord) : ℝ :=
        coeff ij * Dχ (ab.1 - ij.1, ab.2 - ij.2) x * G ij x
      have hS_mem : ∀ ij ∈ S, ij ∈ chartMultiIndices k := fun ij hij => by
        rcases Finset.mem_product.1 hij with ⟨hi, hj⟩
        have h1 : ij.1 ≤ ab.1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have h2 : ij.2 ≤ ab.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        exact mem_chartMultiIndices_iff.2 (by omega)
      have hterm_lp : ∀ ij ∈ S, Memℒp (term ij) p (volume.restrict U) ∧
          (eLpNorm (term ij) p (volume.restrict U)).toReal ≤
            coeff ij * Cχ (ab.1 - ij.1, ab.2 - ij.2) * chartSobolevNorm V k p f := by
        intro ij hij
        have hij' := hS_mem ij hij
        have h1 := hmemLp_term (ab.1 - ij.1, ab.2 - ij.2) ij (coeff ij) (G ij) (hG ij hij').2
        refine ⟨h1.1, ?_⟩
        have hc0 : 0 ≤ coeff ij := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have h2 := h1.2
        rw [abs_of_nonneg hc0] at h2
        exact h2.trans (mul_le_mul_of_nonneg_left (hGnorm ij hij') (mul_nonneg hc0 (hCχ0 _)))
      have hH_eq : Hjet G ab = ∑ ij ∈ S, term ij := by
        funext x; simp [Hjet, S, term, coeff, Finset.sum_product, Finset.sum_apply]
      rw [hH_eq]
      refine ⟨by
        have hmem_fn : (∑ ij ∈ S, term ij) = fun x => ∑ ij ∈ S, term ij x := by
          funext x; simp [Finset.sum_apply]
        rw [hmem_fn]
        exact memℒp_finset_sum S fun ij hij => (hterm_lp ij hij).1, ?_⟩
      have htri : eLpNorm (∑ ij ∈ S, term ij) p (volume.restrict U) ≤
          ∑ ij ∈ S, eLpNorm (term ij) p (volume.restrict U) :=
        eLpNorm_sum_le (fun ij hij => (hterm_lp ij hij).1.aestronglyMeasurable) hp.1.le
      have hfin : ∀ ij ∈ S, eLpNorm (term ij) p (volume.restrict U) ≠ ⊤ :=
        fun ij hij => (hterm_lp ij hij).1.eLpNorm_ne_top
      calc (eLpNorm (∑ ij ∈ S, term ij) p (volume.restrict U)).toReal
          ≤ (∑ ij ∈ S, eLpNorm (term ij) p (volume.restrict U)).toReal :=
            ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hfin) htri
        _ = ∑ ij ∈ S, (eLpNorm (term ij) p (volume.restrict U)).toReal :=
            ENNReal.toReal_sum hfin
        _ ≤ ∑ ij ∈ S, coeff ij * Cχ (ab.1 - ij.1, ab.2 - ij.2) * chartSobolevNorm V k p f :=
            Finset.sum_le_sum fun ij hij => (hterm_lp ij hij).2
        _ = C_ab ab * chartSobolevNorm V k p f := by
            rw [← Finset.sum_mul]
            congr 1
            simp [C_ab, S, coeff, Finset.sum_product]
    have hHjet : HasChartWeakJet U k p (fun x => χ x * f x) (Hjet G) :=
      fun ab hab => ⟨hword f G hG ab hab, (hHmem ab hab).1⟩
    refine ⟨⟨Hjet G, hHjet⟩, ?_⟩
    have heq : chartSobolevNorm U k p (fun x => χ x * f x) =
        (chartJetNormPow U k p (Hjet G) ^ (1 / p.toReal)).toReal := by
      unfold chartSobolevNorm chartSobolevENorm
      rw [weakJetNormAgreement_ae U hU k p _ (Hjet G) hHjet]
    rw [heq]
    have h2 := (jetNormBounds U hU k p hp (Hjet G) fun ab hab => (hHmem ab hab).1).2
    refine h2.trans ?_
    rw [show C_ext * chartSobolevNorm V k p f = ∑ ab ∈ chartMultiIndices k, C_ab ab * chartSobolevNorm V k p f
      by simp [C_ext, Finset.sum_mul]]
    exact Finset.sum_le_sum fun ab hab => (hHmem ab hab).2
  -- Build the CLM!
  have hae_mul : ∀ {f g : PlaneCoord → ℝ}, f =ᵐ[volume.restrict V] g →
      (fun x => χ x * f x) =ᵐ[volume.restrict U] (fun x => χ x * g x) := by
    intro f g hfg
    change ∀ᵐ x ∂volume.restrict U, χ x * f x = χ x * g x
    rw [ae_restrict_iff' hU.measurableSet]
    filter_upwards [(ae_restrict_iff' hV.measurableSet).1 hfg] with x hx _
    by_cases hxV : x ∈ V
    · rw [hx hxV]
    · have h0 : χ x = 0 := image_eq_zero_of_nmem_tsupport fun hm => hxV (hχs hm)
      simp [h0]
  let hUmem : ∀ x : ChartW V hV k p hp, IsChartSobolev U k p (fun y => χ y * (x.val : PlaneCoord → ℝ) y) :=
    fun x => (hjet_all _ x.mem).1
  refine ⟨LinearMap.mkContinuous
    ({ toFun := fun x => ofFun (hU := hU) (hp := hp) (fun y => χ y * (x.val : PlaneCoord → ℝ) y) (hUmem x)
       map_add' := fun x y => by
         ext1
         refine AEEqFun.ext ?_
         have h1 := coeFn_ofFun (hU := hU) (hp := hp) (fun z => χ z * ((x + y).val : PlaneCoord → ℝ) z) (hUmem (x + y))
         have h2 := hae_mul (AEEqFun.coeFn_add x.val y.val)
         have h3 := AEEqFun.coeFn_add
           (ofFun (hU := hU) (hp := hp) (fun z => χ z * (x.val : PlaneCoord → ℝ) z) (hUmem x)).val
           (ofFun (hU := hU) (hp := hp) (fun z => χ z * (y.val : PlaneCoord → ℝ) z) (hUmem y)).val
         have hx := coeFn_ofFun (hU := hU) (hp := hp) (fun z => χ z * (x.val : PlaneCoord → ℝ) z) (hUmem x)
         have hy := coeFn_ofFun (hU := hU) (hp := hp) (fun z => χ z * (y.val : PlaneCoord → ℝ) z) (hUmem y)
         filter_upwards [h1, h2, h3, hx, hy] with z hz1 hz2 hz3 hzx hzy
         change ((ofFun (hU := hU) (hp := hp) (fun z => χ z * ((x + y).val : PlaneCoord → ℝ) z) (hUmem (x + y))).val : PlaneCoord → ℝ) z =
           (((ofFun (hU := hU) (hp := hp) (fun z => χ z * (x.val : PlaneCoord → ℝ) z) (hUmem x)).val +
             (ofFun (hU := hU) (hp := hp) (fun z => χ z * (y.val : PlaneCoord → ℝ) z) (hUmem y)).val : PlaneCoord →ₘ[volume.restrict U] ℝ) : PlaneCoord → ℝ) z
         rw [hz1, hz3]
         change χ z * ((x.val + y.val : PlaneCoord →ₘ[volume.restrict V] ℝ) : PlaneCoord → ℝ) z = _
         rw [hz2, Pi.add_apply, Pi.add_apply, hzx, hzy, mul_add]
       map_smul' := fun c x => by
         ext1
         refine AEEqFun.ext ?_
         have h1 := coeFn_ofFun (hU := hU) (hp := hp) (fun z => χ z * ((c • x).val : PlaneCoord → ℝ) z) (hUmem (c • x))
         have h2 := hae_mul (AEEqFun.coeFn_smul c x.val)
         have h3 := AEEqFun.coeFn_smul c
           (ofFun (hU := hU) (hp := hp) (fun z => χ z * (x.val : PlaneCoord → ℝ) z) (hUmem x)).val
         have hx := coeFn_ofFun (hU := hU) (hp := hp) (fun z => χ z * (x.val : PlaneCoord → ℝ) z) (hUmem x)
         filter_upwards [h1, h2, h3, hx] with z hz1 hz2 hz3 hzx
         change ((ofFun (hU := hU) (hp := hp) (fun z => χ z * ((c • x).val : PlaneCoord → ℝ) z) (hUmem (c • x))).val : PlaneCoord → ℝ) z =
           ((c • (ofFun (hU := hU) (hp := hp) (fun z => χ z * (x.val : PlaneCoord → ℝ) z) (hUmem x)).val : PlaneCoord →ₘ[volume.restrict U] ℝ) : PlaneCoord → ℝ) z
         rw [hz1, hz3]
         change χ z * ((c • x.val : PlaneCoord →ₘ[volume.restrict V] ℝ) : PlaneCoord → ℝ) z = _
         rw [hz2, Pi.smul_apply, Pi.smul_apply, hzx, smul_eq_mul, smul_eq_mul]
         ring } :
      ChartW V hV k p hp →ₗ[ℝ] ChartW U hU k p hp)
    C_ext
    (fun x => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_ofFun]
      exact (hjet_all _ x.mem).2),
    fun f hf => ?_⟩
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact (coeFn_ofFun _ _).trans (hae_mul (coeFn_ofFun f hf))

/-! ### Pullback by a smooth diffeomorphism -/

/-- Pullback of `ChartW` along a smooth diffeomorphism `Φ : U₀ → V₀` on a relatively compact
subset `W ⊂⊂ U₀`. -/
theorem exists_pullbackCLM {U₀ V₀ W : Set PlaneCoord} (hU₀ : IsOpen U₀) (hV₀ : IsOpen V₀)
    (hW : IsOpen W) (hWU₀ : IsChartRelCompact W U₀) (Φ : PlaneCoord → PlaneCoord)
    (hΦ : ∀ r : ℕ, ContDiffOn ℝ r Φ U₀) (hmaps : MapsTo Φ U₀ V₀)
    (hinv : ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.HasSmoothChartInverse U₀ Φ) :
    ∃ (V' : Set PlaneCoord) (hV' : IsOpen V'), IsChartRelCompact V' V₀ ∧
      MapsTo Φ (closure W) V' ∧
      ∃ T : ChartW V' hV' k p hp →L[ℝ] ChartW W hW k p hp,
        ∀ (f : PlaneCoord → ℝ) (hf : IsChartSobolev V' k p f),
          ((T (ofFun f hf)).val : PlaneCoord → ℝ) =ᵐ[volume.restrict W] fun x => f (Φ x) := by
  obtain ⟨C, hC, V', hV', hV'V₀, hWV', hpb⟩ :=
    ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.pullback Unit U₀ V₀ hU₀ hV₀ Φ hΦ hmaps hinv
      k p hp W hW hWU₀
  obtain ⟨CL, hCL, hLp⟩ :=
    ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.pullbackLpBound U₀ V₀ hU₀ hV₀ Φ hΦ hmaps hinv
      W hW hWU₀ V' hV' hV'V₀ hWV' p hp
  have hae_pb : ∀ {f g : PlaneCoord → ℝ}, f =ᵐ[volume.restrict V'] g →
      (fun x => f (Φ x)) =ᵐ[volume.restrict W] (fun x => g (Φ x)) := by
    intro f g hfg
    have hz : (fun x => f x - g x) =ᵐ[volume.restrict V'] (0 : PlaneCoord → ℝ) := by
      filter_upwards [hfg] with x hx; simp [hx]
    obtain ⟨hm, hb⟩ := hLp _ (Memℒp.zero.ae_eq hz.symm)
    rw [eLpNorm_congr_ae hz, eLpNorm_zero, mul_zero, nonpos_iff_eq_zero,
      eLpNorm_eq_zero_iff hm.aestronglyMeasurable (zero_lt_one.trans hp.1).ne'] at hb
    filter_upwards [hb] with x hx
    exact sub_eq_zero.mp hx
  have hscalar : ∀ (f : PlaneCoord → ℝ), IsChartSobolev V' k p f →
      IsChartSobolev W k p (fun x => f (Φ x)) ∧
      chartSobolevNorm W k p (fun x => f (Φ x)) ≤ C * chartSobolevNorm V' k p f := by
    intro f hf
    have h1 := hpb (fun x _ => f x) (fun _ => hf)
    exact ⟨h1.1 (), by simpa [chartSobolevNormVec] using h1.2⟩
  let hWmem : ∀ x : ChartW V' hV' k p hp, IsChartSobolev W k p (fun y => (x.val : PlaneCoord → ℝ) (Φ y)) :=
    fun x => (hscalar _ x.mem).1
  refine ⟨V', hV', hV'V₀, hWV', LinearMap.mkContinuous
    ({ toFun := fun x => ofFun (hU := hW) (hp := hp) (fun y => (x.val : PlaneCoord → ℝ) (Φ y)) (hWmem x)
       map_add' := fun x y => by
         ext1
         refine AEEqFun.ext ?_
         have h1 := coeFn_ofFun (hU := hW) (hp := hp) (fun z => ((x + y).val : PlaneCoord → ℝ) (Φ z)) (hWmem (x + y))
         have h2 := hae_pb (AEEqFun.coeFn_add x.val y.val)
         have h3 := AEEqFun.coeFn_add
           (ofFun (hU := hW) (hp := hp) (fun z => (x.val : PlaneCoord → ℝ) (Φ z)) (hWmem x)).val
           (ofFun (hU := hW) (hp := hp) (fun z => (y.val : PlaneCoord → ℝ) (Φ z)) (hWmem y)).val
         have hx := coeFn_ofFun (hU := hW) (hp := hp) (fun z => (x.val : PlaneCoord → ℝ) (Φ z)) (hWmem x)
         have hy := coeFn_ofFun (hU := hW) (hp := hp) (fun z => (y.val : PlaneCoord → ℝ) (Φ z)) (hWmem y)
         filter_upwards [h1, h2, h3, hx, hy] with z hz1 hz2 hz3 hzx hzy
         change ((ofFun (hU := hW) (hp := hp) (fun z => ((x + y).val : PlaneCoord → ℝ) (Φ z)) (hWmem (x + y))).val : PlaneCoord → ℝ) z =
           (((ofFun (hU := hW) (hp := hp) (fun z => (x.val : PlaneCoord → ℝ) (Φ z)) (hWmem x)).val +
             (ofFun (hU := hW) (hp := hp) (fun z => (y.val : PlaneCoord → ℝ) (Φ z)) (hWmem y)).val : PlaneCoord →ₘ[volume.restrict W] ℝ) : PlaneCoord → ℝ) z
         rw [hz1, hz3]
         change ((x.val + y.val : PlaneCoord →ₘ[volume.restrict V'] ℝ) : PlaneCoord → ℝ) (Φ z) = _
         rw [hz2, Pi.add_apply, Pi.add_apply, hzx, hzy]
       map_smul' := fun c x => by
         ext1
         refine AEEqFun.ext ?_
         have h1 := coeFn_ofFun (hU := hW) (hp := hp) (fun z => ((c • x).val : PlaneCoord → ℝ) (Φ z)) (hWmem (c • x))
         have h2 := hae_pb (AEEqFun.coeFn_smul c x.val)
         have h3 := AEEqFun.coeFn_smul c
           (ofFun (hU := hW) (hp := hp) (fun z => (x.val : PlaneCoord → ℝ) (Φ z)) (hWmem x)).val
         have hx := coeFn_ofFun (hU := hW) (hp := hp) (fun z => (x.val : PlaneCoord → ℝ) (Φ z)) (hWmem x)
         filter_upwards [h1, h2, h3, hx] with z hz1 hz2 hz3 hzx
         change ((ofFun (hU := hW) (hp := hp) (fun z => ((c • x).val : PlaneCoord → ℝ) (Φ z)) (hWmem (c • x))).val : PlaneCoord → ℝ) z =
           ((c • (ofFun (hU := hW) (hp := hp) (fun z => (x.val : PlaneCoord → ℝ) (Φ z)) (hWmem x)).val : PlaneCoord →ₘ[volume.restrict W] ℝ) : PlaneCoord → ℝ) z
         rw [hz1, hz3]
         change ((c • x.val : PlaneCoord →ₘ[volume.restrict V'] ℝ) : PlaneCoord → ℝ) (Φ z) = _
         rw [hz2, Pi.smul_apply, Pi.smul_apply, hzx] } :
      ChartW V' hV' k p hp →ₗ[ℝ] ChartW W hW k p hp)
    C
    (fun x => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_ofFun]
      exact (hscalar _ x.mem).2),
    fun f hf => ?_⟩
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact (coeFn_ofFun _ _).trans (hae_pb (coeFn_ofFun f hf))

end ChartW

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert

