import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Cover.HomologyOps

/-!
# Collar extension and geometric cap operations

Implements the single unified collar-extension operation `extendCap` on `Cap γ` and derives from it:
- `retractCap` (collar extension along the reversed homotopy `LoopCollar.rev H`),
- `conjSphere` (path conjugation of based disks along `pathCollar β`),
- `graftSphere` (grafting a based sphere onto a cap along `radialCollar u`),
- `diffSphere` (extracting a based difference sphere from two caps along `(radialCollar u).rev`),

together with their `gluedClass` and `capClass` identities.
-/

noncomputable section

open scoped Classical Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.HF

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Cover

/-- Pasting lemma for continuity on a binary closed cover `A ∪ B = Set.univ`. -/
theorem continuous_of_isClosed_union {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} {A B : Set α} (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = Set.univ)
    (hfA : ContinuousOn f A) (hfB : ContinuousOn f B) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro s hs
  have h1 : IsClosed (A ∩ f ⁻¹' s) := hfA.preimage_isClosed_of_isClosed hA hs
  have h2 : IsClosed (B ∩ f ⁻¹' s) := hfB.preimage_isClosed_of_isClosed hB hs
  have heq : f ⁻¹' s = (A ∩ f ⁻¹' s) ∪ (B ∩ f ⁻¹' s) := by
    rw [← Set.union_inter_distrib_right, hAB, Set.univ_inter]
  rw [heq]
  exact h1.union h2

section CollarExtension

variable {X : Type} [TopologicalSpace X]

/-- A collar homotopy between two loops `γ₀, γ₁ : LoopCircle → X`. -/
structure LoopCollar (γ₀ γ₁ : LoopCircle → X) where
  map : C(unitInterval × LoopCircle, X)
  at_zero : ∀ z : LoopCircle, map (0, z) = γ₀ z
  at_one : ∀ z : LoopCircle, map (1, z) = γ₁ z

/-- Reverse a collar homotopy in the unit-interval coordinate. -/
def LoopCollar.rev {γ₀ γ₁ : LoopCircle → X} (H : LoopCollar γ₀ γ₁) : LoopCollar γ₁ γ₀ where
  map := H.map.comp (ContinuousMap.prodMap ⟨unitInterval.symm, unitInterval.continuous_symm⟩
    (ContinuousMap.id LoopCircle))
  at_zero z := by
    change H.map (unitInterval.symm 0, z) = γ₁ z
    rw [unitInterval.symm_zero, H.at_one]
  at_one z := by
    change H.map (unitInterval.symm 1, z) = γ₀ z
    rw [unitInterval.symm_one, H.at_zero]

/-- Continuous radial scale factor `r ↦ if r ≤ 1/2 then 2 else 1/r`. -/
def doubleScale (r : ℝ) : ℝ :=
  if r ≤ 1 / 2 then 2 else 1 / r

lemma continuous_doubleScale : Continuous doubleScale := by
  refine continuous_if_le continuous_id continuous_const continuous_const.continuousOn ?_ ?_
  · refine continuousOn_const.div continuousOn_id ?_
    intro r hr
    change (1 / 2 : ℝ) ≤ r at hr
    linarith
  · intro r hr
    rw [hr]
    norm_num

/-- Total continuous radial doubling map `z ↦ (doubleScale ‖z‖) • z` on `CappingDisk`. -/
def doubleClamp : C(CappingDisk, CappingDisk) where
  toFun z := ⟨Complex.ofReal (doubleScale ‖z.val‖) * z.val, by
    rw [norm_mul, Complex.norm_real]
    unfold doubleScale
    split_ifs with h
    · rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    · push_neg at h
      have hpos : 0 < ‖z.val‖ := by linarith
      rw [Real.norm_of_nonneg (div_nonneg zero_le_one hpos.le), one_div,
        inv_mul_cancel₀ hpos.ne']⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (Complex.continuous_ofReal.comp
      (continuous_doubleScale.comp (continuous_norm.comp continuous_subtype_val))).mul
      continuous_subtype_val

lemma doubleClamp_of_le_half {z : CappingDisk} (hz : ‖z.val‖ ≤ 1 / 2) :
    (doubleClamp z).val = (2 : ℂ) * z.val := by
  change Complex.ofReal (doubleScale ‖z.val‖) * z.val = (2 : ℂ) * z.val
  simp only [doubleScale, hz, ↓reduceIte, Complex.ofReal_ofNat]

lemma doubleClamp_scaleHalf (z : CappingDisk) :
    doubleClamp (scaleDisk (1 / 2) (by norm_num) (by norm_num) z) = z := by
  apply Subtype.ext
  have hnorm : ‖(scaleDisk (1 / 2) (by norm_num) (by norm_num) z).val‖ ≤ 1 / 2 := by
    change ‖Complex.ofReal (1 / 2 : ℝ) * z.val‖ ≤ 1 / 2
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hz := z.property
    linarith
  rw [doubleClamp_of_le_half hnorm]
  change (2 : ℂ) * (Complex.ofReal (1 / 2 : ℝ) * z.val) = z.val
  rw [← mul_assoc]
  norm_num

/-- Radial time parameter `r ↦ clamp_{[0,1]}(2r - 1)` mapping `[1/2, 1]` onto `[0, 1]`. -/
def outerParam (r : ℝ) : unitInterval :=
  ⟨max 0 (min 1 (2 * r - 1)),
    le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩

lemma continuous_outerParam : Continuous outerParam := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_const.max (continuous_const.min ((continuous_const.mul continuous_id).sub continuous_const))

lemma outerParam_of_mem {r : ℝ} (h1 : 1 / 2 ≤ r) (h2 : r ≤ 1) :
    (outerParam r : ℝ) = 2 * r - 1 := by
  have ha : 0 ≤ 2 * r - 1 := by linarith
  have hb : 2 * r - 1 ≤ 1 := by linarith
  simp only [outerParam, min_eq_right hb, max_eq_right ha]

lemma outerParam_half : outerParam (1 / 2) = 0 := by
  ext
  rw [outerParam_of_mem le_rfl (by norm_num)]
  norm_num

lemma outerParam_one : outerParam 1 = 1 := by
  ext
  rw [outerParam_of_mem (by norm_num) le_rfl]
  norm_num

/-- Unit radial direction `z / ‖z‖` for nonzero `z : CappingDisk` (defaults to `1` at `0`). -/
def radialDir (z : CappingDisk) : LoopCircle :=
  if h : z.val = 0 then ⟨1, norm_one⟩
  else ⟨Complex.ofReal (1 / ‖z.val‖) * z.val, by
    have hpos : 0 < ‖z.val‖ := norm_pos_iff.mpr h
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg zero_le_one hpos.le),
      one_div, inv_mul_cancel₀ hpos.ne']⟩

lemma radialDir_of_pos {z : CappingDisk} (hz : 0 < ‖z.val‖) :
    (radialDir z).val = Complex.ofReal (1 / ‖z.val‖) * z.val := by
  have hne : z.val ≠ 0 := norm_pos_iff.mp hz
  simp only [radialDir, hne, ↓reduceDIte]

lemma radialDir_boundaryPoint (z : LoopCircle) : radialDir (boundaryPoint z) = z := by
  apply Subtype.ext
  have hz : 0 < ‖(boundaryPoint z).val‖ := by
    change 0 < ‖z.val‖
    rw [z.property]
    exact zero_lt_one
  rw [radialDir_of_pos hz]
  change Complex.ofReal (1 / ‖z.val‖) * z.val = z.val
  rw [z.property, div_one, Complex.ofReal_one, one_mul]

lemma continuousOn_radialDir {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ContinuousOn radialDir {z : CappingDisk | r₀ ≤ ‖z.val‖} := by
  have hcont : ContinuousOn
      (fun z : CappingDisk => Complex.ofReal (1 / ‖z.val‖) * z.val)
      {z : CappingDisk | r₀ ≤ ‖z.val‖} := by
    refine ContinuousOn.mul ?_ continuous_subtype_val.continuousOn
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    refine continuousOn_const.div (continuous_norm.comp continuous_subtype_val).continuousOn ?_
    intro z hz
    change r₀ ≤ ‖z.val‖ at hz
    have hpos : 0 < ‖z.val‖ := lt_of_lt_of_le hr₀ hz
    exact hpos.ne'
  rw [continuousOn_iff_continuous_restrict] at hcont ⊢
  refine Continuous.subtype_mk ?_ _
  change Continuous (fun z : {z : CappingDisk | r₀ ≤ ‖z.val‖} => (radialDir z.val).val)
  have hval : (fun z : {z : CappingDisk | r₀ ≤ ‖z.val‖} => (radialDir z.val).val) =
      Set.restrict {z : CappingDisk | r₀ ≤ ‖z.val‖}
        (fun z : CappingDisk => Complex.ofReal (1 / ‖z.val‖) * z.val) := by
    funext z
    exact radialDir_of_pos (lt_of_lt_of_le hr₀ z.property)
  rw [hval]
  exact hcont

/-- Raw function underlying `extendCap H u`, written explicitly so parameter continuity is direct. -/
def extendCapFun {γ₀ γ₁ : LoopCircle → X} (H : LoopCollar γ₀ γ₁) (u : Cap γ₀) (z : CappingDisk) : X :=
  if ‖z.val‖ ≤ 1 / 2 then u.val (doubleClamp z)
  else H.map (outerParam ‖z.val‖, radialDir z)

lemma extendCapFun_eq_outer {γ₀ γ₁ : LoopCircle → X} (H : LoopCollar γ₀ γ₁) (u : Cap γ₀)
    {z : CappingDisk} (hz : 1 / 2 ≤ ‖z.val‖) :
    extendCapFun H u z = H.map (outerParam ‖z.val‖, radialDir z) := by
  unfold extendCapFun
  split_ifs with h
  · have heq : ‖z.val‖ = 1 / 2 := le_antisymm h hz
    have hpos : 0 < ‖z.val‖ := by linarith
    rw [heq, outerParam_half, H.at_zero]
    have hdc : doubleClamp z = boundaryPoint (radialDir z) := by
      apply Subtype.ext
      rw [doubleClamp_of_le_half h, boundaryPoint, radialDir_of_pos hpos, heq]
      norm_num
    rw [hdc, u.property]
  · rfl

lemma continuous_extendCapFun {γ₀ γ₁ : LoopCircle → X} (H : LoopCollar γ₀ γ₁) (u : Cap γ₀) :
    Continuous (extendCapFun H u) := by
  let A : Set CappingDisk := {z | ‖z.val‖ ≤ 1 / 2}
  let B : Set CappingDisk := {z | 1 / 2 ≤ ‖z.val‖}
  have hA_closed : IsClosed A :=
    isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const
  have hB_closed : IsClosed B :=
    isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val)
  have hAB : A ∪ B = Set.univ := by
    ext z
    simp only [Set.mem_union, Set.mem_univ, iff_true, A, B, Set.mem_setOf_eq]
    exact le_total ‖z.val‖ (1 / 2)
  have hA_cont : ContinuousOn (extendCapFun H u) A := by
    refine (u.val.continuous.comp doubleClamp.continuous).continuousOn.congr fun z hz => ?_
    change ‖z.val‖ ≤ 1 / 2 at hz
    simp only [extendCapFun, hz, ↓reduceIte, Function.comp_apply]
  have hB_cont : ContinuousOn (extendCapFun H u) B := by
    have houter : ContinuousOn (fun z : CappingDisk => H.map (outerParam ‖z.val‖, radialDir z)) B :=
      H.map.continuous.comp_continuousOn
        ((continuous_outerParam.comp (continuous_norm.comp continuous_subtype_val)).continuousOn.prod
          (continuousOn_radialDir (by norm_num : (0 : ℝ) < 1 / 2)))
    exact houter.congr fun z hz => extendCapFun_eq_outer H u hz
  exact continuous_of_isClosed_union hA_closed hB_closed hAB hA_cont hB_cont

/-- Extend a cap `u : Cap γ₀` across a collar homotopy `H : LoopCollar γ₀ γ₁` to a cap of `γ₁`. -/
def extendCap {γ₀ γ₁ : LoopCircle → X} (H : LoopCollar γ₀ γ₁) (u : Cap γ₀) : Cap γ₁ :=
  ⟨⟨extendCapFun H u, continuous_extendCapFun H u⟩, fun z => by
    have hge : (1 / 2 : ℝ) ≤ ‖(boundaryPoint z).val‖ := by
      change (1 / 2 : ℝ) ≤ ‖z.val‖
      rw [z.property]
      norm_num
    change extendCapFun H u (boundaryPoint z) = γ₁ z
    rw [extendCapFun_eq_outer H u hge, radialDir_boundaryPoint]
    have hnorm : ‖(boundaryPoint z).val‖ = 1 := z.property
    rw [hnorm, outerParam_one, H.at_one]⟩

/-- Retract a cap `v : Cap γ₁` back across `H : LoopCollar γ₀ γ₁` to a cap of `γ₀`. -/
def retractCap {γ₀ γ₁ : LoopCircle → X} (H : LoopCollar γ₀ γ₁) (v : Cap γ₁) : Cap γ₀ :=
  extendCap H.rev v

theorem gluedClass_extendCap (hSI : SphereImageStatement X) (D : DiskChain)
    {γ₀ γ₁ : LoopCircle → X} (H : LoopCollar γ₀ γ₁) (u₁ u₂ : Cap γ₀) :
    gluedClass D (extendCap H u₁) (extendCap H u₂) = gluedClass D u₁ u₂ := by
  have hagree : ∀ z : CappingDisk, (1 / 2 : ℝ) ≤ ‖z.val‖ →
      (extendCap H u₁).val z = (extendCap H u₂).val z := by
    intro z hz
    change extendCapFun H u₁ z = extendCapFun H u₂ z
    rw [extendCapFun_eq_outer H u₁ hz, extendCapFun_eq_outer H u₂ hz]
  rw [gluedClass_rescaled hSI D (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (extendCap H u₁) (extendCap H u₂) hagree]
  have hs : ∀ (u : Cap γ₀) (z : CappingDisk),
      (extendCap H u).val (scaleDisk (1 / 2) (by norm_num) (by norm_num) z) = u.val z := by
    intro u z
    have hle : ‖(scaleDisk (1 / 2) (by norm_num) (by norm_num) z).val‖ ≤ 1 / 2 := by
      change ‖Complex.ofReal (1 / 2 : ℝ) * z.val‖ ≤ 1 / 2
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hz := z.property
      linarith
    change extendCapFun H u (scaleDisk (1 / 2) (by norm_num) (by norm_num) z) = u.val z
    simp only [extendCapFun, hle, ↓reduceIte, doubleClamp_scaleHalf]
  have h1 : (shrinkCap (1 / 2) (by norm_num) (by norm_num) (extendCap H u₁)).val = u₁.val :=
    ContinuousMap.ext fun z => hs u₁ z
  have h2 : (shrinkCap (1 / 2) (by norm_num) (by norm_num) (extendCap H u₂)).val = u₂.val :=
    ContinuousMap.ext fun z => hs u₂ z
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  show AN.SingHom.pushChain (shrinkCap (1 / 2) (by norm_num) (by norm_num) (extendCap H u₁)).val 2 D.chain -
      AN.SingHom.pushChain (shrinkCap (1 / 2) (by norm_num) (by norm_num) (extendCap H u₂)).val 2 D.chain =
    AN.SingHom.pushChain u₁.val 2 D.chain - AN.SingHom.pushChain u₂.val 2 D.chain
  rw [h1, h2]

theorem capClass_extendCap_congr (hSI : SphereImageStatement X) (D : DiskChain)
    {γ₀ γ₁ : LoopCircle → X} (H : LoopCollar γ₀ γ₁) {u₁ u₂ : Cap γ₀}
    (h : capClass D u₁ = capClass D u₂) :
    capClass D (extendCap H u₁) = capClass D (extendCap H u₂) := by
  rw [sameCap_iff, gluedClass_extendCap hSI D H u₁ u₂]
  exact (sameCap_iff D u₁ u₂).mp h

/-- Folded radial parameter on `[1/4, 1]` tracing `[0, 1]` up on `[1/4, 1/2]` and back down to `0`
on `[1/2, 1]`. -/
private def foldParam (r : ℝ) : unitInterval :=
  ⟨max 0 (min (4 * r - 1) (2 - 2 * r)),
    le_max_left _ _,
    max_le zero_le_one (by
      have h1 : min (4 * r - 1) (2 - 2 * r) ≤ 4 * r - 1 := min_le_left _ _
      have h2 : min (4 * r - 1) (2 - 2 * r) ≤ 2 - 2 * r := min_le_right _ _
      linarith)⟩

private lemma continuous_foldParam : Continuous foldParam := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_const.max
    (((continuous_const.mul continuous_id).sub continuous_const).min
      (continuous_const.sub (continuous_const.mul continuous_id)))

private lemma foldParam_of_le_quarter {r : ℝ} (hr : r ≤ 1 / 4) : foldParam r = 0 := by
  ext
  change max 0 (min (4 * r - 1) (2 - 2 * r)) = 0
  have h1 : 4 * r - 1 ≤ 0 := by linarith
  exact max_eq_left (le_trans (min_le_left _ _) h1)

private lemma foldParam_of_mid {r : ℝ} (h1 : 1 / 4 ≤ r) (h2 : r ≤ 1 / 2) :
    (foldParam r : ℝ) = 4 * r - 1 := by
  change max 0 (min (4 * r - 1) (2 - 2 * r)) = 4 * r - 1
  have hle : 4 * r - 1 ≤ 2 - 2 * r := by linarith
  have hnn : 0 ≤ 4 * r - 1 := by linarith
  rw [min_eq_left hle, max_eq_right hnn]

private lemma foldParam_of_high {r : ℝ} (h1 : 1 / 2 ≤ r) (h2 : r ≤ 1) :
    (foldParam r : ℝ) = 2 - 2 * r := by
  change max 0 (min (4 * r - 1) (2 - 2 * r)) = 2 - 2 * r
  have hle : 2 - 2 * r ≤ 4 * r - 1 := by linarith
  have hnn : 0 ≤ 2 - 2 * r := by linarith
  rw [min_eq_right hle, max_eq_right hnn]

private lemma foldParam_one : foldParam 1 = 0 := by
  ext
  rw [foldParam_of_high (by norm_num) le_rfl]
  norm_num

/-- Scaled fold parameter `(1 - s) * foldParam r` in `unitInterval`. -/
private def scaledFold (s : unitInterval) (r : ℝ) : unitInterval :=
  ⟨(1 - (s : ℝ)) * (foldParam r : ℝ),
    mul_nonneg (sub_nonneg.mpr s.2.2) (foldParam r).2.1,
    mul_le_one₀ (by linarith [s.2.1]) (foldParam r).2.1 (foldParam r).2.2⟩

private lemma continuous_scaledFold :
    Continuous (fun p : unitInterval × CappingDisk => scaledFold p.1 ‖p.2.val‖) := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_subtype_val.comp
      (continuous_foldParam.comp
        (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))))

/-- Continuous radial scale factor `r ↦ if r ≤ 1/4 then 4 else 1/r`. -/
private def quadScale (r : ℝ) : ℝ :=
  if r ≤ 1 / 4 then 4 else 1 / r

private lemma continuous_quadScale : Continuous quadScale := by
  refine continuous_if_le continuous_id continuous_const continuous_const.continuousOn ?_ ?_
  · refine continuousOn_const.div continuousOn_id ?_
    intro r hr
    change (1 / 4 : ℝ) ≤ r at hr
    linarith
  · intro r hr
    rw [hr]
    norm_num

private def quadClamp : C(CappingDisk, CappingDisk) where
  toFun z := ⟨Complex.ofReal (quadScale ‖z.val‖) * z.val, by
    rw [norm_mul, Complex.norm_real]
    unfold quadScale
    split_ifs with h
    · rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      linarith
    · push_neg at h
      have hpos : 0 < ‖z.val‖ := by linarith
      rw [Real.norm_of_nonneg (div_nonneg zero_le_one hpos.le), one_div,
        inv_mul_cancel₀ hpos.ne']⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (Complex.continuous_ofReal.comp
      (continuous_quadScale.comp (continuous_norm.comp continuous_subtype_val))).mul
      continuous_subtype_val

private lemma quadClamp_of_le_quarter {z : CappingDisk} (hz : ‖z.val‖ ≤ 1 / 4) :
    (quadClamp z).val = (4 : ℂ) * z.val := by
  change Complex.ofReal (quadScale ‖z.val‖) * z.val = (4 : ℂ) * z.val
  simp only [quadScale, hz, ↓reduceIte, Complex.ofReal_ofNat]

private lemma quadClamp_of_ge_quarter {z : CappingDisk} (hz : 1 / 4 ≤ ‖z.val‖) :
    quadClamp z = boundaryPoint (radialDir z) := by
  apply Subtype.ext
  have hpos : 0 < ‖z.val‖ := by linarith
  rw [boundaryPoint, radialDir_of_pos hpos]
  change Complex.ofReal (quadScale ‖z.val‖) * z.val = Complex.ofReal (1 / ‖z.val‖) * z.val
  unfold quadScale
  split_ifs with h
  · have heq : ‖z.val‖ = 1 / 4 := le_antisymm h hz
    rw [heq]
    norm_num
  · rfl

private lemma doubleClamp_doubleClamp (z : CappingDisk) (hz : ‖z.val‖ ≤ 1 / 4) :
    doubleClamp (doubleClamp z) = quadClamp z := by
  apply Subtype.ext
  have h1 : ‖z.val‖ ≤ 1 / 2 := by linarith
  have h2 : ‖(doubleClamp z).val‖ ≤ 1 / 2 := by
    rw [doubleClamp_of_le_half h1, norm_mul, Complex.norm_ofNat]
    linarith
  rw [doubleClamp_of_le_half h2, doubleClamp_of_le_half h1, quadClamp_of_le_quarter hz, ← mul_assoc]
  norm_num

private lemma radialDir_doubleClamp {z : CappingDisk} (h1 : 1 / 4 ≤ ‖z.val‖) (h2 : ‖z.val‖ ≤ 1 / 2) :
    radialDir (doubleClamp z) = radialDir z := by
  apply Subtype.ext
  have hpos : 0 < ‖z.val‖ := by linarith
  have hpos2 : 0 < ‖(doubleClamp z).val‖ := by
    rw [doubleClamp_of_le_half h2, norm_mul, Complex.norm_ofNat]
    linarith
  rw [radialDir_of_pos hpos2, radialDir_of_pos hpos, doubleClamp_of_le_half h2,
    norm_mul, Complex.norm_ofNat, ← mul_assoc]
  congr 1
  have hreal : (1 / (2 * ‖z.val‖)) * (2 : ℝ) = 1 / ‖z.val‖ := by
    have hne : Complex.abs z.val ≠ 0 := by simpa only [Complex.norm_eq_abs] using hpos.ne'
    change (1 / (2 * Complex.abs z.val)) * 2 = 1 / Complex.abs z.val
    field_simp [hne]
  have hc := congrArg Complex.ofReal hreal
  simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using hc

/-- Extending a cap across `H` and then retracting back across `H.rev` is homotopic rel boundary
to the original cap. -/
theorem retractCap_extendCap_homotopicRel {γ₀ γ₁ : LoopCircle → X}
    (H : LoopCollar γ₀ γ₁) (u : Cap γ₀) :
    Nonempty (ContinuousMap.HomotopyRel (retractCap H (extendCap H u)).val u.val
      (Set.range boundaryPoint)) := by
  -- Step 1: Collapse the folded collar to constant time 0, yielding `u ∘ quadClamp`.
  let uFlat : C(CappingDisk, X) := u.val.comp quadClamp
  let K1Fun : unitInterval × CappingDisk → X := fun p =>
    if ‖p.2.val‖ ≤ 1 / 4 then u.val (quadClamp p.2)
    else H.map (scaledFold p.1 ‖p.2.val‖, radialDir p.2)
  have hK1_outer : ∀ (p : unitInterval × CappingDisk), (1 / 4 : ℝ) ≤ ‖p.2.val‖ →
      K1Fun p = H.map (scaledFold p.1 ‖p.2.val‖, radialDir p.2) := by
    intro p hp
    simp only [K1Fun]
    split_ifs with h
    · have hq : ‖p.2.val‖ = 1 / 4 := le_antisymm h hp
      have hsf : scaledFold p.1 ‖p.2.val‖ = 0 := by
        ext; change (1 - (p.1 : ℝ)) * (foldParam ‖p.2.val‖ : ℝ) = 0
        rw [hq, foldParam_of_le_quarter le_rfl]; simp only [Set.Icc.coe_zero, mul_zero]
      rw [hsf, H.at_zero, quadClamp_of_ge_quarter hp, u.property]
    · rfl
  have hK1_cont : Continuous K1Fun := by
    let A : Set (unitInterval × CappingDisk) := {p | ‖p.2.val‖ ≤ 1 / 4}
    let B : Set (unitInterval × CappingDisk) := {p | 1 / 4 ≤ ‖p.2.val‖}
    have hA_closed : IsClosed A :=
      isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)) continuous_const
    have hB_closed : IsClosed B :=
      isClosed_le continuous_const (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
    have hAB : A ∪ B = Set.univ := by
      ext p
      simp only [Set.mem_union, Set.mem_univ, iff_true, A, B, Set.mem_setOf_eq]
      exact le_total ‖p.2.val‖ (1 / 4)
    have hA_cont : ContinuousOn K1Fun A := by
      refine (uFlat.continuous.comp continuous_snd).continuousOn.congr fun p hp => ?_
      change ‖p.2.val‖ ≤ 1 / 4 at hp
      simp only [K1Fun, hp, ↓reduceIte, uFlat, ContinuousMap.comp_apply, Function.comp_apply]
    have hB_cont : ContinuousOn K1Fun B := by
      have hdir : ContinuousOn (fun p : unitInterval × CappingDisk => radialDir p.2) B :=
        (continuousOn_radialDir (by norm_num : (0 : ℝ) < 1 / 4)).comp
          continuous_snd.continuousOn (fun _ hp => hp)
      have houter : ContinuousOn (fun p : unitInterval × CappingDisk =>
          H.map (scaledFold p.1 ‖p.2.val‖, radialDir p.2)) B :=
        H.map.continuous.comp_continuousOn (continuous_scaledFold.continuousOn.prod hdir)
      exact houter.congr fun p hp => hK1_outer p hp
    exact continuous_of_isClosed_union hA_closed hB_closed hAB hA_cont hB_cont
  let K1 : ContinuousMap.HomotopyRel (retractCap H (extendCap H u)).val uFlat
      (Set.range boundaryPoint) :=
    { toFun := K1Fun
      continuous_toFun := hK1_cont
      map_zero_left := fun z => by
        change K1Fun (0, z) = extendCapFun H.rev (extendCap H u) z
        by_cases h1 : ‖z.val‖ ≤ 1 / 4
        · have h2 : ‖z.val‖ ≤ 1 / 2 := by linarith
          have h3 : ‖(doubleClamp z).val‖ ≤ 1 / 2 := by
            rw [doubleClamp_of_le_half h2, norm_mul, Complex.norm_ofNat]
            linarith
          simp only [K1Fun, h1, ↓reduceIte, extendCapFun, h2, extendCap, ContinuousMap.coe_mk, h3,
            doubleClamp_doubleClamp z h1]
        · push_neg at h1
          rw [hK1_outer (0, z) h1.le]
          by_cases h2 : ‖z.val‖ ≤ 1 / 2
          · have h3 : (1 / 2 : ℝ) ≤ ‖(doubleClamp z).val‖ := by
              rw [doubleClamp_of_le_half h2, norm_mul, Complex.norm_ofNat]
              linarith
            have hnorm2 : ‖(doubleClamp z).val‖ = 2 * ‖z.val‖ := by
              rw [doubleClamp_of_le_half h2, norm_mul, Complex.norm_ofNat]
            have hle1 : ‖(doubleClamp z).val‖ ≤ 1 := (doubleClamp z).property
            have hstep : extendCapFun H.rev (extendCap H u) z = extendCapFun H u (doubleClamp z) := by
              simp only [extendCapFun, h2, ↓reduceIte, extendCap, ContinuousMap.coe_mk]
            rw [hstep, extendCapFun_eq_outer H u h3, radialDir_doubleClamp h1.le h2]
            congr 1
            refine Prod.ext (Subtype.ext ?_) rfl
            change (1 - ((0 : unitInterval) : ℝ)) * (foldParam ‖z.val‖ : ℝ) =
              (outerParam ‖(doubleClamp z).val‖ : ℝ)
            rw [Set.Icc.coe_zero, sub_zero, one_mul, foldParam_of_mid h1.le h2,
              outerParam_of_mem h3 hle1, hnorm2]
            ring
          · push_neg at h2
            rw [extendCapFun_eq_outer H.rev (extendCap H u) h2.le]
            change H.map (scaledFold 0 ‖z.val‖, radialDir z) =
              H.map (unitInterval.symm (outerParam ‖z.val‖), radialDir z)
            congr 1
            refine Prod.ext (Subtype.ext ?_) rfl
            change (1 - ((0 : unitInterval) : ℝ)) * (foldParam ‖z.val‖ : ℝ) =
              (unitInterval.symm (outerParam ‖z.val‖) : ℝ)
            rw [Set.Icc.coe_zero, sub_zero, one_mul, foldParam_of_high h2.le z.property,
              unitInterval.coe_symm_eq, outerParam_of_mem h2.le z.property]
            ring
      map_one_left := fun z => by
        change K1Fun (1, z) = u.val (quadClamp z)
        by_cases h1 : ‖z.val‖ ≤ 1 / 4
        · simp only [K1Fun, h1, ↓reduceIte]
        · push_neg at h1
          rw [hK1_outer (1, z) h1.le]
          have hsf : scaledFold 1 ‖z.val‖ = 0 := by
            ext; change (1 - ((1 : unitInterval) : ℝ)) * (foldParam ‖z.val‖ : ℝ) = 0
            simp only [Set.Icc.coe_one, sub_self, zero_mul]
          rw [hsf, H.at_zero, quadClamp_of_ge_quarter h1.le, u.property]
      prop' := fun t _ ⟨z, hz⟩ => by
        subst hz
        have hge : (1 / 4 : ℝ) ≤ ‖(boundaryPoint z).val‖ := by
          change (1 / 4 : ℝ) ≤ ‖z.val‖; rw [z.property]; norm_num
        change K1Fun (t, boundaryPoint z) = (retractCap H (extendCap H u)).val (boundaryPoint z)
        rw [hK1_outer (t, boundaryPoint z) hge, (retractCap H (extendCap H u)).property,
          radialDir_boundaryPoint]
        have hnorm : ‖(boundaryPoint z).val‖ = 1 := z.property
        have hsf : scaledFold t ‖(boundaryPoint z).val‖ = 0 := by
          ext; change (1 - (t : ℝ)) * (foldParam ‖(boundaryPoint z).val‖ : ℝ) = 0
          rw [hnorm, foldParam_one]; simp only [Set.Icc.coe_zero, mul_zero]
        rw [hsf, H.at_zero] }
  -- Step 2: Radially stretch `uFlat = u ∘ quadClamp` back to `u`.
  let stretchDisk : unitInterval × CappingDisk → CappingDisk := fun p =>
    ⟨Complex.ofReal ((1 - (p.1 : ℝ)) * quadScale ‖p.2.val‖ + (p.1 : ℝ)) * p.2.val, by
      have hqs_nn : 0 ≤ quadScale ‖p.2.val‖ := by
        unfold quadScale
        split_ifs with h
        · norm_num
        · push_neg at h; exact div_nonneg zero_le_one (by linarith)
      have hqs_mul : quadScale ‖p.2.val‖ * ‖p.2.val‖ ≤ 1 := by
        unfold quadScale
        split_ifs with h
        · linarith
        · push_neg at h
          have hpos : 0 < ‖p.2.val‖ := by linarith
          rw [one_div, inv_mul_cancel₀ hpos.ne']
      have hcoeff_nn : 0 ≤ (1 - (p.1 : ℝ)) * quadScale ‖p.2.val‖ + (p.1 : ℝ) :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr p.1.2.2) hqs_nn) p.1.2.1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoeff_nn, add_mul, mul_assoc]
      have h1 : (1 - (p.1 : ℝ)) * (quadScale ‖p.2.val‖ * ‖p.2.val‖) ≤ 1 - (p.1 : ℝ) :=
        mul_le_of_le_one_right (sub_nonneg.mpr p.1.2.2) hqs_mul
      have h2 : (p.1 : ℝ) * ‖p.2.val‖ ≤ (p.1 : ℝ) :=
        mul_le_of_le_one_right p.1.2.1 p.2.property
      linarith⟩
  let K2 : ContinuousMap.HomotopyRel uFlat u.val (Set.range boundaryPoint) :=
    { toFun := fun p => u.val (stretchDisk p)
      continuous_toFun := by
        refine u.val.continuous.comp (Continuous.subtype_mk ?_ _)
        refine Continuous.mul ?_ (continuous_subtype_val.comp continuous_snd)
        refine Complex.continuous_ofReal.comp ?_
        exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            (continuous_quadScale.comp
              (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)))).add
          (continuous_subtype_val.comp continuous_fst)
      map_zero_left := fun z => by
        change u.val (stretchDisk (0, z)) = u.val (quadClamp z)
        congr 1
        apply Subtype.ext
        change Complex.ofReal ((1 - ((0 : unitInterval) : ℝ)) * quadScale ‖z.val‖ +
            ((0 : unitInterval) : ℝ)) * z.val = Complex.ofReal (quadScale ‖z.val‖) * z.val
        simp only [Set.Icc.coe_zero, sub_zero, one_mul, add_zero]
      map_one_left := fun z => by
        change u.val (stretchDisk (1, z)) = u.val z
        congr 1
        apply Subtype.ext
        change Complex.ofReal ((1 - ((1 : unitInterval) : ℝ)) * quadScale ‖z.val‖ +
            ((1 : unitInterval) : ℝ)) * z.val = z.val
        simp only [Set.Icc.coe_one, sub_self, zero_mul, zero_add, Complex.ofReal_one, one_mul]
      prop' := fun t _ ⟨z, hz⟩ => by
        subst hz
        change u.val (stretchDisk (t, boundaryPoint z)) = u.val (quadClamp (boundaryPoint z))
        congr 1
        apply Subtype.ext
        have hnorm : ‖(boundaryPoint z).val‖ = 1 := z.property
        have hqs1 : quadScale ‖(boundaryPoint z).val‖ = 1 := by
          rw [hnorm]; unfold quadScale; norm_num
        change Complex.ofReal ((1 - (t : ℝ)) * quadScale ‖(boundaryPoint z).val‖ + (t : ℝ)) * z.val =
          Complex.ofReal (quadScale ‖(boundaryPoint z).val‖) * z.val
        rw [hqs1]
        simp only [mul_one, sub_add_cancel, Complex.ofReal_one] }
  exact ⟨K1.trans K2⟩

theorem capClass_retractCap_extendCap (D : DiskChain) {γ₀ γ₁ : LoopCircle → X}
    (H : LoopCollar γ₀ γ₁) (u : Cap γ₀) :
    capClass D (retractCap H (extendCap H u)) = capClass D u := by
  obtain ⟨K⟩ := retractCap_extendCap_homotopicRel H u
  exact capClass_eq_of_homotopyRel D _ _ K

theorem capClass_extendCap_retractCap (D : DiskChain) {γ₀ γ₁ : LoopCircle → X}
    (H : LoopCollar γ₀ γ₁) (v : Cap γ₁) :
    capClass D (extendCap H (retractCap H v)) = capClass D v := by
  have hrr : H.rev.rev = H := by
    cases H with
    | mk m h0 h1 =>
      simp only [LoopCollar.rev]
      congr 1
      ext p
      exact congrArg m (Prod.ext (unitInterval.symm_symm p.1) rfl)
  have heq : extendCap H (retractCap H v) = retractCap H.rev (extendCap H.rev v) := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro z
    change extendCapFun H (extendCap H.rev v) z = extendCapFun H.rev.rev (extendCap H.rev v) z
    rw [hrr]
  rw [heq]
  exact capClass_retractCap_extendCap D H.rev v

end CollarExtension

section SphereOperations

variable {X : Type} [TopologicalSpace X]

/-- Collar homotopy constant around the circle, tracing a path `β : Path x y`. -/
def pathCollar {x y : X} (β : Path x y) : LoopCollar (fun _ => x) (fun _ => y) where
  map := β.toContinuousMap.comp ContinuousMap.fst
  at_zero _ := β.source
  at_one _ := β.target

/-- Path conjugation of a based sphere `w : BasedDisk x` along `β : Path x y`. -/
def conjSphere {x y : X} (β : Path x y) (w : BasedDisk x) : BasedDisk y :=
  extendCap (pathCollar β) w

private def pathSlide (t : unitInterval) (r : ℝ) : unitInterval :=
  ⟨(t : ℝ) + (1 - (t : ℝ)) * (outerParam r : ℝ),
    add_nonneg t.2.1 (mul_nonneg (sub_nonneg.mpr t.2.2) (outerParam r).2.1),
    by
      have hle : (1 - (t : ℝ)) * (outerParam r : ℝ) ≤ 1 - (t : ℝ) :=
        mul_le_of_le_one_right (sub_nonneg.mpr t.2.2) (outerParam r).2.2
      linarith⟩

theorem gluedClass_conjSphere (hSI : SphereImageStatement X) (D : DiskChain)
    {x y : X} (β : Path x y) (w : BasedDisk x) :
    gluedClass D (conjSphere β w) (constantCap y) = gluedClass D w (constantCap x) := by
  have h1 : gluedClass D (conjSphere β w) (conjSphere β (constantCap x)) =
      gluedClass D w (constantCap x) :=
    gluedClass_extendCap hSI D (pathCollar β) w (constantCap x)
  have h2 : gluedClass D (conjSphere β (constantCap x)) (constantCap y) = 0 := by
    refine gluedClass_eq_zero_of_homotopyRel D _ _ ?_
    exact
      { toFun := fun p => β (pathSlide p.1 ‖p.2.val‖)
        continuous_toFun := by
          refine β.continuous.comp (Continuous.subtype_mk ?_ _)
          exact (continuous_subtype_val.comp continuous_fst).add
            ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
              (continuous_subtype_val.comp
                (continuous_outerParam.comp
                  (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)))))
        map_zero_left := fun z => by
          change β (pathSlide 0 ‖z.val‖) = extendCapFun (pathCollar β) (constantCap x) z
          unfold extendCapFun
          split_ifs with h
          · have h0 : outerParam ‖z.val‖ = 0 := by
              ext; change max 0 (min 1 (2 * ‖z.val‖ - 1)) = 0
              exact max_eq_left (le_trans (min_le_right _ _) (by linarith))
            have hps : pathSlide 0 ‖z.val‖ = 0 := by
              ext; change ((0 : unitInterval) : ℝ) + (1 - ((0 : unitInterval) : ℝ)) *
                (outerParam ‖z.val‖ : ℝ) = 0
              rw [h0]; simp only [Set.Icc.coe_zero, sub_zero, one_mul, add_zero]
            rw [hps, β.source]
            rfl
          · change β (pathSlide 0 ‖z.val‖) = β (outerParam ‖z.val‖)
            congr 1
            ext
            change ((0 : unitInterval) : ℝ) + (1 - ((0 : unitInterval) : ℝ)) *
              (outerParam ‖z.val‖ : ℝ) = (outerParam ‖z.val‖ : ℝ)
            simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_add]
        map_one_left := fun z => by
          change β (pathSlide 1 ‖z.val‖) = y
          have hone : pathSlide 1 ‖z.val‖ = 1 := by
            ext; change ((1 : unitInterval) : ℝ) + (1 - ((1 : unitInterval) : ℝ)) *
              (outerParam ‖z.val‖ : ℝ) = 1
            simp only [Set.Icc.coe_one, sub_self, zero_mul, add_zero]
          rw [hone, β.target]
        prop' := fun t _ ⟨z, hz⟩ => by
          subst hz
          have hnorm : ‖(boundaryPoint z).val‖ = 1 := z.property
          have hone : pathSlide t ‖(boundaryPoint z).val‖ = 1 := by
            ext; change (t : ℝ) + (1 - (t : ℝ)) * (outerParam ‖(boundaryPoint z).val‖ : ℝ) = 1
            rw [hnorm, outerParam_one]; simp only [Set.Icc.coe_one, mul_one, add_sub_cancel]
          change β (pathSlide t ‖(boundaryPoint z).val‖) =
            (conjSphere β (constantCap x)).val (boundaryPoint z)
          rw [hone, β.target, (conjSphere β (constantCap x)).property] }
  calc
    gluedClass D (conjSphere β w) (constantCap y)
      = gluedClass D (conjSphere β w) (conjSphere β (constantCap x)) +
          gluedClass D (conjSphere β (constantCap x)) (constantCap y) :=
        (gluedClass_add D _ _ _).symm
    _ = gluedClass D w (constantCap x) := by rw [h1, h2, add_zero]

private def radialPoint (t : unitInterval) (z : LoopCircle) : CappingDisk :=
  ⟨Complex.ofReal (t : ℝ) * z.val, by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg t.2.1, z.property, mul_one]
    exact t.2.2⟩

/-- Radial collar homotopy `(t, z) ↦ u (t • z)` from the constant loop `u 0` to `γ`. -/
def radialCollar {γ : LoopCircle → X} (u : Cap γ) :
    LoopCollar (fun _ => u.val ⟨0, by simp⟩) γ where
  map :=
    ⟨fun p => u.val (radialPoint p.1 p.2), by
      refine u.val.continuous.comp (Continuous.subtype_mk ?_ _)
      exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)⟩
  at_zero z := by
    change u.val (radialPoint 0 z) = u.val ⟨0, _⟩
    congr 1; apply Subtype.ext
    change Complex.ofReal ((0 : unitInterval) : ℝ) * z.val = 0
    simp only [Set.Icc.coe_zero, Complex.ofReal_zero, zero_mul]
  at_one z := by
    change u.val (radialPoint 1 z) = γ z
    have heq : radialPoint 1 z = boundaryPoint z := by
      apply Subtype.ext
      change Complex.ofReal ((1 : unitInterval) : ℝ) * z.val = z.val
      simp only [Set.Icc.coe_one, Complex.ofReal_one, one_mul]
    rw [heq, u.property]

/-- Continuous radial scale factor `r ↦ if r ≤ 1/2 then 0 else 2 - 1/r`. -/
private def graftScale (r : ℝ) : ℝ :=
  if r ≤ 1 / 2 then 0 else 2 - 1 / r

private lemma continuous_graftScale : Continuous graftScale := by
  refine continuous_if_le continuous_id continuous_const continuous_const.continuousOn ?_ ?_
  · refine continuousOn_const.sub (continuousOn_const.div continuousOn_id ?_)
    intro r hr
    change (1 / 2 : ℝ) ≤ r at hr
    linarith
  · intro r hr; rw [hr]; norm_num

private lemma graftScale_nonneg (r : ℝ) : 0 ≤ graftScale r := by
  unfold graftScale
  split_ifs with h
  · exact le_rfl
  · push_neg at h
    have hpos : 0 < r := by linarith
    have : 1 / r ≤ 2 := (div_le_iff₀ hpos).mpr (by linarith)
    linarith

private lemma graftScale_le_one {r : ℝ} (hr : r ≤ 1) : graftScale r ≤ 1 := by
  unfold graftScale
  split_ifs with h
  · exact zero_le_one
  · push_neg at h
    have hpos : 0 < r := by linarith
    have : 1 ≤ 1 / r := (le_div_iff₀ hpos).mpr (by linarith)
    linarith

private def graftDisk (p : unitInterval × CappingDisk) : CappingDisk :=
  ⟨Complex.ofReal ((1 - (p.1 : ℝ)) * graftScale ‖p.2.val‖ + (p.1 : ℝ)) * p.2.val, by
    have hnn : 0 ≤ (1 - (p.1 : ℝ)) * graftScale ‖p.2.val‖ + (p.1 : ℝ) :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr p.1.2.2) (graftScale_nonneg _)) p.1.2.1
    have hle : (1 - (p.1 : ℝ)) * graftScale ‖p.2.val‖ + (p.1 : ℝ) ≤ 1 := by
      have := mul_le_of_le_one_right (sub_nonneg.mpr p.1.2.2) (graftScale_le_one p.2.property)
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
    exact mul_le_one₀ hle (norm_nonneg _) p.2.property⟩

/-- Graft a based sphere `w₀ : BasedDisk (u 0)` onto a cap `u : Cap γ`. -/
def graftSphere {γ : LoopCircle → X} (u : Cap γ) (w₀ : BasedDisk (u.val ⟨0, by simp⟩)) : Cap γ :=
  extendCap (radialCollar u) w₀

theorem gluedClass_graftSphere (hSI : SphereImageStatement X) (D : DiskChain)
    {γ : LoopCircle → X} (u : Cap γ) (w₀ : BasedDisk (u.val ⟨0, by simp⟩)) :
    gluedClass D (graftSphere u w₀) u = gluedClass D w₀ (constantCap (u.val ⟨0, by simp⟩)) := by
  have h1 : gluedClass D (graftSphere u w₀) (graftSphere u (constantCap (u.val ⟨0, by simp⟩))) =
      gluedClass D w₀ (constantCap (u.val ⟨0, by simp⟩)) :=
    gluedClass_extendCap hSI D (radialCollar u) w₀ (constantCap (u.val ⟨0, by simp⟩))
  have h2 : gluedClass D (graftSphere u (constantCap (u.val ⟨0, by simp⟩))) u = 0 := by
    refine gluedClass_eq_zero_of_homotopyRel D _ _ ?_
    exact
      { toFun := fun p => u.val (graftDisk p)
        continuous_toFun := by
          refine u.val.continuous.comp (Continuous.subtype_mk ?_ _)
          refine Continuous.mul ?_ (continuous_subtype_val.comp continuous_snd)
          exact Complex.continuous_ofReal.comp
            (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
              (continuous_graftScale.comp
                (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)))).add
              (continuous_subtype_val.comp continuous_fst))
        map_zero_left := fun z => by
          change u.val (graftDisk (0, z)) =
            extendCapFun (radialCollar u) (constantCap (u.val ⟨0, by simp⟩)) z
          unfold extendCapFun
          split_ifs with h
          · change u.val (graftDisk (0, z)) = u.val ⟨0, by simp⟩
            congr 1; apply Subtype.ext
            have hgs : graftScale ‖z.val‖ = 0 := by unfold graftScale; simp only [h, ↓reduceIte]
            change Complex.ofReal ((1 - ((0 : unitInterval) : ℝ)) * graftScale ‖z.val‖ +
                ((0 : unitInterval) : ℝ)) * z.val = 0
            simp only [Set.Icc.coe_zero, sub_zero, one_mul, add_zero, hgs, Complex.ofReal_zero,
              zero_mul]
          · push_neg at h
            change u.val (graftDisk (0, z)) = u.val (radialPoint (outerParam ‖z.val‖) (radialDir z))
            congr 1; apply Subtype.ext
            have hpos : 0 < ‖z.val‖ := by linarith
            change Complex.ofReal ((1 - ((0 : unitInterval) : ℝ)) * graftScale ‖z.val‖ +
                ((0 : unitInterval) : ℝ)) * z.val =
              Complex.ofReal (outerParam ‖z.val‖ : ℝ) * (radialDir z).val
            rw [radialDir_of_pos hpos, outerParam_of_mem h.le z.property]
            have hgs : graftScale ‖z.val‖ = 2 - 1 / ‖z.val‖ := by
              unfold graftScale; simp only [not_le.mpr h, ↓reduceIte]
            rw [hgs, Set.Icc.coe_zero, sub_zero, one_mul, add_zero, ← mul_assoc]
            congr 1
            have hreal : (2 - 1 / ‖z.val‖) = (2 * ‖z.val‖ - 1) * (1 / ‖z.val‖) := by
              have hne : Complex.abs z.val ≠ 0 := by simpa only [Complex.norm_eq_abs] using hpos.ne'
              change 2 - 1 / Complex.abs z.val = (2 * Complex.abs z.val - 1) * (1 / Complex.abs z.val)
              field_simp [hne]
            have hc := congrArg Complex.ofReal hreal
            simpa only [Complex.ofReal_mul] using hc
        map_one_left := fun z => by
          change u.val (graftDisk (1, z)) = u.val z
          congr 1; apply Subtype.ext
          change Complex.ofReal ((1 - ((1 : unitInterval) : ℝ)) * graftScale ‖z.val‖ +
              ((1 : unitInterval) : ℝ)) * z.val = z.val
          simp only [Set.Icc.coe_one, sub_self, zero_mul, zero_add, Complex.ofReal_one, one_mul]
        prop' := fun t _ ⟨z, hz⟩ => by
          subst hz
          have hnorm : ‖(boundaryPoint z).val‖ = 1 := z.property
          have hgs : graftScale ‖(boundaryPoint z).val‖ = 1 := by
            rw [hnorm]; unfold graftScale; norm_num
          change u.val (graftDisk (t, boundaryPoint z)) =
            (graftSphere u (constantCap (u.val ⟨0, by simp⟩))).val (boundaryPoint z)
          rw [(graftSphere u (constantCap (u.val ⟨0, by simp⟩))).property, ← u.property z]
          congr 1; apply Subtype.ext
          change Complex.ofReal ((1 - (t : ℝ)) * graftScale ‖(boundaryPoint z).val‖ + (t : ℝ)) * z.val =
            z.val
          rw [hgs]; simp only [mul_one, sub_add_cancel, Complex.ofReal_one, one_mul] }
  calc
    gluedClass D (graftSphere u w₀) u
      = gluedClass D (graftSphere u w₀) (graftSphere u (constantCap (u.val ⟨0, by simp⟩))) +
          gluedClass D (graftSphere u (constantCap (u.val ⟨0, by simp⟩))) u :=
        (gluedClass_add D _ _ _).symm
    _ = gluedClass D w₀ (constantCap (u.val ⟨0, by simp⟩)) := by rw [h1, h2, add_zero]

/-- Difference sphere of two caps `v, u : Cap γ`, based at `u 0`. -/
def diffSphere {γ : LoopCircle → X} (v u : Cap γ) : BasedDisk (u.val ⟨0, by simp⟩) :=
  extendCap (radialCollar u).rev v

theorem gluedClass_diffSphere (hSI : SphereImageStatement X) (D : DiskChain)
    {γ : LoopCircle → X} (v u : Cap γ) :
    gluedClass D (diffSphere v u) (constantCap (u.val ⟨0, by simp⟩)) = gluedClass D v u := by
  let c : BasedDisk (u.val ⟨0, by simp⟩) := constantCap (u.val ⟨0, by simp⟩)
  have h1 : gluedClass D (diffSphere v u) (diffSphere u u) = gluedClass D v u :=
    gluedClass_extendCap hSI D (radialCollar u).rev v u
  have hgraft : capClass D (graftSphere u c) = capClass D u := by
    rw [sameCap_iff, gluedClass_graftSphere hSI D u c, gluedClass_self]
  have h2 : gluedClass D (diffSphere u u) c = 0 := by
    rw [← sameCap_iff]
    calc
      capClass D (diffSphere u u)
        = capClass D (retractCap (radialCollar u) (graftSphere u c)) :=
          (capClass_extendCap_congr hSI D (radialCollar u).rev hgraft).symm
      _ = capClass D c := capClass_retractCap_extendCap D (radialCollar u) c
  calc
    gluedClass D (diffSphere v u) c
      = gluedClass D (diffSphere v u) (diffSphere u u) + gluedClass D (diffSphere u u) c :=
        (gluedClass_add D _ _ _).symm
    _ = gluedClass D v u := by rw [h1, h2, add_zero]

end SphereOperations

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Cover
end
