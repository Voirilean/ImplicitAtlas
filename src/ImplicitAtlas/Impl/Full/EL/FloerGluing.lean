import ImplicitAtlas.Impl.Full.EL.FloerCompactify

/-!
# Gluing of Floer cylinders: the topological basis of (C.13.5)

Pardon, arXiv:1309.2370v6, C.13.2, (C.13.5) (p. 193): the orientation lines satisfy
`o_{p,q} ⊗ o_{q,r} → o_{p,r}`, which is induced by gluing representative cylinders in order.
Here we do the **purely topological** gluing of two continuous `FloerCylinderMap`s.

Conventions (shared with `FloerCompactify`): `U : FloerCylinderMap T p q` has the loop `q` at
`s → -∞` and the loop `p` at `s → +∞`, hence a compact cylinder `ρ = -1 ↦ q`, `ρ = 1 ↦ p`; the
path `U.toLoopSpacePath` goes from `q` to `p`.  For `V : FloerCylinderMap T q r` and
`U : FloerCylinderMap T p q` the composite `U.glue V : FloerCylinderMap T p r` puts `U`
on the positive half and `V` on the negative half of the compact cylinder, cut at `ρ = 0`:
`W (t, ρ) = if ρ ≤ 0 then V.compactify (t, 2ρ+1) else U.compactify (t, 2ρ-1)`.
The seam is `V.compactify (t, 1) = q.loop t = U.compactify (t, -1)`.

The open cylinder map of the glued cylinder is `W ∘ (id × σ)`, with `σ` the continuous section
`σ y = 2y / (1 + √(1 + 4 y²))` of `ρ ↦ ρ / (1 - ρ²)`: `σ y ∈ (-1,1)`, `σ (ρ/(1-ρ²)) = ρ` on
`(-1,1)` and `σ y → ±1` as `y → ±∞`.

Nothing analytic is claimed: no Sobolev regularity of the glued map, no kernel gluing.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Filter ImplicitAtlas.Full.AN
namespace ImplicitAtlas.Full.EL

/-! ### 1. The section of `ρ ↦ ρ / (1 - ρ²)` -/

/-- The continuous inverse `σ` of `ρ ↦ ρ / (1 - ρ²) : (-1,1) → ℝ`. -/
def floerCylSection (y : ℝ) : ℝ := 2 * y / (1 + Real.sqrt (1 + 4 * y ^ 2))

theorem one_le_sqrt_aux (y : ℝ) : 1 ≤ Real.sqrt (1 + 4 * y ^ 2) := by
  have h : (1 : ℝ) ≤ 1 + 4 * y ^ 2 := by nlinarith [sq_nonneg y]
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + 4 * y ^ 2) := Real.sqrt_le_sqrt h

theorem sq_sqrt_aux (y : ℝ) : Real.sqrt (1 + 4 * y ^ 2) ^ 2 = 1 + 4 * y ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem continuous_floerCylSection : Continuous floerCylSection := by
  unfold floerCylSection
  refine (continuous_const.mul continuous_id).div
    (continuous_const.add (Real.continuous_sqrt.comp
      (continuous_const.add (continuous_const.mul (continuous_id.pow 2))))) ?_
  intro y
  show 1 + Real.sqrt (1 + 4 * y ^ 2) ≠ 0
  positivity

theorem floerCylSection_mem (y : ℝ) : -1 < floerCylSection y ∧ floerCylSection y < 1 := by
  have h1 := one_le_sqrt_aux y
  have h2 := sq_sqrt_aux y
  set s := Real.sqrt (1 + 4 * y ^ 2) with hs
  have hpos : 0 < 1 + s := by linarith
  unfold floerCylSection
  rw [← hs]
  constructor
  · rw [lt_div_iff₀ hpos]
    nlinarith
  · rw [div_lt_one hpos]
    nlinarith

/-- `σ` is a right inverse of `ρ ↦ ρ / (1 - ρ²)`. -/
theorem floerCylSection_cyl (y : ℝ) :
    floerCylSection y / (1 - floerCylSection y ^ 2) = y := by
  have h1 := one_le_sqrt_aux y
  have h2 := sq_sqrt_aux y
  set s := Real.sqrt (1 + 4 * y ^ 2) with hs
  have hpos : 0 < 1 + s := by linarith
  have hne : (1 + s) ≠ 0 := hpos.ne'
  have key : 1 - (2 * y / (1 + s)) ^ 2 = 2 / (1 + s) := by
    field_simp
    nlinarith
  unfold floerCylSection
  rw [← hs, key]
  field_simp

/-- `ρ ↦ ρ / (1 - ρ²)` is injective on `(-1, 1)`. -/
theorem cylCoord_injOn {a b : ℝ} (ha : -1 < a ∧ a < 1) (hb : -1 < b ∧ b < 1)
    (h : a / (1 - a ^ 2) = b / (1 - b ^ 2)) : a = b := by
  have ha' : 1 - a ^ 2 ≠ 0 := by nlinarith [ha.1, ha.2]
  have hb' : 1 - b ^ 2 ≠ 0 := by nlinarith [hb.1, hb.2]
  rw [div_eq_div_iff ha' hb'] at h
  have h3 : (a - b) * (1 + a * b) = 0 := by linear_combination h
  have h4 : 1 + a * b ≠ 0 := by nlinarith [ha.1, ha.2, hb.1, hb.2]
  have := (mul_eq_zero.mp h3).resolve_right h4
  linarith

/-- `σ` is a left inverse of `ρ ↦ ρ / (1 - ρ²)` on `(-1, 1)`. -/
theorem floerCylSection_apply {ρ : ℝ} (hρ : -1 < ρ ∧ ρ < 1) :
    floerCylSection (ρ / (1 - ρ ^ 2)) = ρ :=
  cylCoord_injOn (floerCylSection_mem _) hρ (floerCylSection_cyl _)

theorem floerCylSection_neg (y : ℝ) : floerCylSection (-y) = - floerCylSection y := by
  unfold floerCylSection
  rw [neg_sq, mul_neg, neg_div]

theorem tendsto_floerCylSection_atTop : Tendsto floerCylSection atTop (𝓝 1) := by
  have hlow : Tendsto (fun y : ℝ => 1 - (1 + y)⁻¹) atTop (𝓝 1) := by
    have h := (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id))
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    have h1 := one_le_sqrt_aux y
    have hs : Real.sqrt (1 + 4 * y ^ 2) ≤ 1 + 2 * y :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    unfold floerCylSection
    have hpos : 0 < 1 + Real.sqrt (1 + 4 * y ^ 2) := by linarith
    calc 1 - (1 + y)⁻¹ = 2 * y / (2 + 2 * y) := by
          field_simp
          ring
      _ ≤ 2 * y / (1 + Real.sqrt (1 + 4 * y ^ 2)) :=
          div_le_div_of_nonneg_left (by linarith) hpos (by linarith)
  · exact Eventually.of_forall fun y => (floerCylSection_mem y).2.le

theorem tendsto_floerCylSection_atBot : Tendsto floerCylSection atBot (𝓝 (-1)) := by
  have h := (tendsto_floerCylSection_atTop.comp tendsto_neg_atBot_atTop).neg
  refine h.congr fun y => ?_
  simp [floerCylSection_neg]

/-! ### 2. The topology of the circle and the uniform convergence of the ends -/

theorem continuous_unitCircleToAngle : Continuous (unitCircleToAngle : FloerTime → AngleCircle) :=
  (AddCircle.homeomorphAddCircle 1 (2 * Real.pi) one_ne_zero (by positivity)).continuous

/-- A map on the cylinder which is continuous in `(t, ρ)` and equal to `γ` at `ρ = ρ₀` converges
uniformly to `γ` as `F → ρ₀` (tube lemma over the compact circle). -/
theorem tendstoLoopUniformly_of_continuous {M : Type} [TopologicalSpace M]
    {c : FloerTime × ℝ → M} (hc : Continuous c) {γ : FloerTime → M} {ρ₀ : ℝ}
    (h : ∀ t, c (t, ρ₀) = γ t) {F : ℝ → ℝ} {l : Filter ℝ} (hF : Tendsto F l (𝓝 ρ₀)) :
    TendstoLoopUniformly (fun z => c (unitCircleToAngle.symm z.1, F z.2))
      (fun t => γ (unitCircleToAngle.symm t)) l := by
  intro W' hW' hgraph
  have hcont : Continuous (fun z : ℝ × FloerTime => (c (z.2, z.1), unitCircleToAngle z.2)) :=
    (hc.comp (continuous_snd.prod_mk continuous_fst)).prod_mk
      (continuous_unitCircleToAngle.comp continuous_snd)
  have hopen : IsOpen {z : ℝ × FloerTime | (c (z.2, z.1), unitCircleToAngle z.2) ∈ W'} :=
    hW'.preimage hcont
  have hev : ∀ᶠ ρ in 𝓝 ρ₀, ∀ t ∈ (Set.univ : Set FloerTime),
      (c (t, ρ), unitCircleToAngle t) ∈ W' := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_
    refine hopen.mem_nhds ?_
    show (c (t, ρ₀), unitCircleToAngle t) ∈ W'
    rw [h t]
    have := hgraph (unitCircleToAngle t)
    simpa only [AddEquiv.symm_apply_apply] using this
  filter_upwards [hF.eventually hev] with s hs θ
  have := hs (unitCircleToAngle.symm θ) (Set.mem_univ _)
  simpa only [AddEquiv.apply_symm_apply] using this

/-! ### 3. The glued cylinder -/

variable {T : FloerTarget} {p q r : FloerEnd T}

/-- The glued map on the compact cylinder, defined for all `ρ`: `U` on the positive half and `V` on
the negative half, cut at `ρ = 0`. -/
def gluedCylinder (U : FloerCylinderMap T p q) (V : FloerCylinderMap T q r)
    (z : FloerTime × ℝ) : T.M :=
  if z.2 ≤ 0 then V.compactify (z.1, 2 * z.2 + 1) else U.compactify (z.1, 2 * z.2 - 1)

theorem continuous_gluedCylinder (U : FloerCylinderMap T p q) (V : FloerCylinderMap T q r) :
    Continuous (gluedCylinder U V) := by
  refine Continuous.if (p := fun z : FloerTime × ℝ => z.2 ≤ 0) ?_ ?_ ?_
  · intro a ha
    have h0 : a.2 = 0 := by
      have := frontier_le_subset_eq (f := fun a : FloerTime × ℝ => a.2) (g := fun _ => (0 : ℝ))
        continuous_snd continuous_const ha
      simpa using this
    have e1 : 2 * a.2 + 1 = 1 := by rw [h0]; norm_num
    have e2 : 2 * a.2 - 1 = -1 := by rw [h0]; norm_num
    simp only [e1, e2, FloerCylinderMap.positive_value, FloerCylinderMap.negative_value]
  · exact V.continuous_compactify.comp
      (continuous_fst.prod_mk ((continuous_const.mul continuous_snd).add continuous_const))
  · exact U.continuous_compactify.comp
      (continuous_fst.prod_mk ((continuous_const.mul continuous_snd).sub continuous_const))

theorem gluedCylinder_negative (U : FloerCylinderMap T p q) (V : FloerCylinderMap T q r)
    (t : FloerTime) : gluedCylinder U V (t, -1) = r.loop t := by
  have e : 2 * (-1 : ℝ) + 1 = -1 := by norm_num
  simp only [gluedCylinder]
  rw [if_pos (by norm_num), e, FloerCylinderMap.negative_value]

theorem gluedCylinder_positive (U : FloerCylinderMap T p q) (V : FloerCylinderMap T q r)
    (t : FloerTime) : gluedCylinder U V (t, 1) = p.loop t := by
  have e : 2 * (1 : ℝ) - 1 = 1 := by norm_num
  simp only [gluedCylinder]
  rw [if_neg (by norm_num), e, FloerCylinderMap.positive_value]

/-- The **glued cylinder** `U.glue V : p ← r`: the open cylinder map is `W ∘ (id × σ)`. -/
def FloerCylinderMap.glue (U : FloerCylinderMap T p q) (V : FloerCylinderMap T q r) :
    FloerCylinderMap T p r where
  u := ⟨fun z => gluedCylinder U V (z.1, floerCylSection z.2),
    (continuous_gluedCylinder U V).comp
      (continuous_fst.prod_mk (continuous_floerCylSection.comp continuous_snd))⟩
  negative :=
    tendstoLoopUniformly_of_continuous (c := gluedCylinder U V)
      (continuous_gluedCylinder U V) (ρ₀ := -1) (gluedCylinder_negative U V)
      tendsto_floerCylSection_atBot
  positive :=
    tendstoLoopUniformly_of_continuous (c := gluedCylinder U V)
      (continuous_gluedCylinder U V) (ρ₀ := 1) (gluedCylinder_positive U V)
      tendsto_floerCylSection_atTop

theorem FloerCylinderMap.glue_u (U : FloerCylinderMap T p q) (V : FloerCylinderMap T q r)
    (z : FloerTime × ℝ) :
    (U.glue V).u z = gluedCylinder U V (z.1, floerCylSection z.2) := rfl

/-- On the closed compact cylinder the compactification of the glued cylinder is `W`. -/
theorem FloerCylinderMap.glue_compactify_Icc (U : FloerCylinderMap T p q)
    (V : FloerCylinderMap T q r) (t : FloerTime) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (U.glue V).compactify (t, ρ) = gluedCylinder U V (t, ρ) := by
  rcases eq_or_lt_of_le hρ.1 with h | h
  · subst h
    rw [FloerCylinderMap.negative_value, gluedCylinder_negative]
  rcases eq_or_lt_of_le hρ.2 with h' | h'
  · subst h'
    rw [FloerCylinderMap.positive_value, gluedCylinder_positive]
  have h1 : ¬ ρ ≤ -1 := not_le.mpr h
  have h2 : ¬ 1 ≤ ρ := not_le.mpr h'
  simp only [FloerCylinderMap.compactify, h1, h2, if_false, FloerCylinderMap.glue_u]
  rw [floerCylSection_apply ⟨h, h'⟩]

/-- **(C.13.5), topological base**: `(U.glue V).compactify` is `V.compactify` rescaled to `[-1, 0]`
and `U.compactify` rescaled to `[0, 1]`. -/
theorem FloerCylinderMap.glue_compactify (U : FloerCylinderMap T p q) (V : FloerCylinderMap T q r)
    (t : FloerTime) {ρ : ℝ} (hρ : ρ ∈ Set.Ico (-(1 : ℝ)) 1) :
    (U.glue V).compactify (t, ρ) =
      if ρ ≤ 0 then V.compactify (t, 2 * ρ + 1) else U.compactify (t, 2 * ρ - 1) :=
  U.glue_compactify_Icc V t ⟨hρ.1, hρ.2.le⟩

/-- The path of the glued cylinder is the path of `V` followed by the path of `U`. -/
theorem FloerCylinderMap.glue_toLoopSpacePath (U : FloerCylinderMap T p q)
    (V : FloerCylinderMap T q r) :
    (U.glue V).toLoopSpacePath = V.toLoopSpacePath.trans U.toLoopSpacePath := by
  refine Path.ext (funext fun s => ContinuousMap.ext fun t => ?_)
  have hs0 : (0 : ℝ) ≤ s := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  rw [FloerCylinderMap.toLoopSpacePath_apply, Path.trans_apply]
  by_cases h : (s : ℝ) ≤ 1 / 2
  · rw [dif_pos h, FloerCylinderMap.toLoopSpacePath_apply,
      FloerCylinderMap.glue_compactify_Icc U V t ⟨by linarith, by linarith⟩]
    simp only [gluedCylinder, if_pos (show 2 * (s : ℝ) - 1 ≤ 0 by linarith)]
    congr 2
    ring
  · rw [dif_neg h, FloerCylinderMap.toLoopSpacePath_apply,
      FloerCylinderMap.glue_compactify_Icc U V t ⟨by linarith, by linarith⟩]
    have h' : ¬ (2 * (s : ℝ) - 1 ≤ 0) := by
      intro hh
      apply h
      linarith
    simp only [gluedCylinder, if_neg h']

end ImplicitAtlas.Full.EL
end
