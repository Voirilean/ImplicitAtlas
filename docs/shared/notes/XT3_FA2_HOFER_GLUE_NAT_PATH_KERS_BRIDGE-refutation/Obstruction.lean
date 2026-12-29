import ImplicitAtlas.Specs.Full.EL.FloerPathKersProjectionBridge

/- A sign obstruction on the actual family type, allowing *arbitrary* intermediate
   stabilizations. This file is not a formalization of the torus realization. -/
noncomputable section
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
namespace FixedNeck

theorem sign_obstruction {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ m₁' : FloerModelledDatum T p q k δ}
    {m₂ m₂' : FloerModelledDatum T q r k δ}
    {d₀ : FloerGluingDiagram m₁ m₂} {S₀ : FloerStabilization d₀}
    {κ₀ : (stabilizedKernel m₁.op S₀.L₁ × stabilizedKernel m₂.op S₀.L₂) ≃ₗ[ℝ]
      stabilizedKernel d₀.glued.op S₀.L₃}
    {d₁ : FloerGluingDiagram m₁' m₂'} {S₁ : FloerStabilization d₁}
    {κ₁ : (stabilizedKernel m₁'.op S₁.L₁ × stabilizedKernel m₂'.op S₁.L₂) ≃ₗ[ℝ]
      stabilizedKernel d₁.glued.op S₁.L₃}
    {t₁ : FloerTransport m₁ m₁'} {t₂ : FloerTransport m₂ m₂'}
    {t₃ : FloerTransport d₀.glued d₁.glued}
    (hn : S₀.n₁ = 0) (hm : S₀.n₂ = 1)
    (D : t₂.W ≃L[ℝ] t₂.Y)
    (hD : ∀ s x, (t₂.path s).1 x = D x)
    (hE : ∀ s, Function.Injective (t₃.path s).1)
    (z₀ : stabilizedKernel m₂.op S₀.L₂) (z₁ : stabilizedKernel m₂'.op S₁.L₂)
    (hz₀ : z₀.val.1 = 1) (hz₁ : z₁.val.1 = 1)
    (hp : ∀ i, 0 < (κ₀ (0, z₀)).val.1 i)
    (hn' : ∀ i, (κ₁ (0, z₁)).val.1 i < 0) :
    ¬ Nonempty (FloerGluingKernelFamily d₀ S₀ κ₀ d₁ S₁ κ₁ t₁ t₂ t₃) := by
  rintro ⟨F⟩
  have n₁ : F.n₁ = 0 := F.hn₁₀.symm.trans hn
  have n₂ : F.n₂ = 1 := F.hn₂₀.symm.trans hm
  let i : Fin (F.n₁ + F.n₂) := ⟨0, by omega⟩
  let j : Fin F.n₂ := ⟨0, by omega⟩
  let w : unitInterval → t₂.W := fun s => D.symm (-(F.L₂ s 1))
  let v := fun s => F.G s (0, (1, w s))
  let f : unitInterval → ℝ := fun s => (v s).1 i
  have hw : Continuous w :=
    D.symm.continuous.comp (F.continuous_L₂.clm_apply continuous_const).neg
  have hv : Continuous v := F.continuous_G.clm_apply
    (continuous_const.prod_mk (continuous_const.prod_mk hw))
  have hf : Continuous f := (continuous_apply i).comp hv.fst
  have hne : ∀ s, f s ≠ 0 := by
    intro s hs
    let z : stabilizedKernel (t₂.path s).1 (F.L₂ s).toLinearMap :=
      ⟨(1, w s), by
        change F.L₂ s 1 + (t₂.path s).1 (w s) = 0
        rw [hD, show D (w s) = _ from D.apply_symm_apply _, add_neg_cancel]⟩
    have hfst : (v s).1 = 0 := by
      funext l
      have hl : l = i := Fin.ext (by omega)
      rw [hl]
      exact hs
    have hmem := F.G_maps s 0 z
    change F.L₃ s (v s).1 + (t₃.path s).1 (v s).2 = 0 at hmem
    rw [hfst, map_zero, zero_add] at hmem
    have hzero : v s = 0 := Prod.ext hfst (hE s (hmem.trans (map_zero _).symm))
    have heq : ((0, z) : stabilizedKernel (t₁.path s).1 (F.L₁ s).toLinearMap ×
        stabilizedKernel (t₂.path s).1 (F.L₂ s).toLinearMap) = (0, 0) :=
      (F.G_bijective s).1 (Subtype.ext (hzero.trans (map_zero (F.G s)).symm))
    have hbad := congrArg (fun x => x.val.1 j) (congrArg Prod.snd heq)
    exact one_ne_zero (α := ℝ) hbad
  have hw₀ : w 0 = t₂.entry z₀.val.2 := by
    apply D.injective
    rw [show D (w 0) = _ from D.apply_symm_apply _, ← hD, t₂.path.source]
    have he := F.L₂_zero z₀.val.1
    rw [hz₀, show auxCast F.hn₂₀ 1 = 1 from rfl] at he
    have hz := z₀.property
    change S₀.L₂ z₀.val.1 + m₂.op z₀.val.2 = 0 at hz
    rw [hz₀] at hz
    change -(F.L₂ 0 1) = t₂.exit (m₂.op (t₂.entry.symm (t₂.entry z₀.val.2)))
    rw [he, t₂.entry.symm_apply_apply, eq_neg_of_add_eq_zero_right hz, map_neg]
  have hw₁ : w 1 = t₂.entry' z₁.val.2 := by
    apply D.injective
    rw [show D (w 1) = _ from D.apply_symm_apply _, ← hD, t₂.path.target]
    have he := F.L₂_one z₁.val.1
    rw [hz₁, show auxCast F.hn₂₁ 1 = 1 from rfl] at he
    have hz := z₁.property
    change S₁.L₂ z₁.val.1 + m₂'.op z₁.val.2 = 0 at hz
    rw [hz₁] at hz
    change -(F.L₂ 1 1) = t₂.exit' (m₂'.op (t₂.entry'.symm (t₂.entry' z₁.val.2)))
    rw [he, t₂.entry'.symm_apply_apply, eq_neg_of_add_eq_zero_right hz, map_neg]
  have h₀ : 0 < f 0 := by
    have hh := F.G_zero 0 z₀
    simp only [Submodule.coe_zero, Prod.fst_zero, Prod.snd_zero, map_zero, hz₀] at hh
    dsimp only [f, v]
    rw [hw₀]
    change 0 < (F.G 0 ((0, 0), (auxCast F.hn₂₀ 1, t₂.entry z₀.val.2))).1 i
    rw [hh]
    exact hp _
  have h₁ : f 1 < 0 := by
    have hh := F.G_one 0 z₁
    simp only [Submodule.coe_zero, Prod.fst_zero, Prod.snd_zero, map_zero, hz₁] at hh
    dsimp only [f, v]
    rw [hw₁]
    change (F.G 1 ((0, 0), (auxCast F.hn₂₁ 1, t₂.entry' z₁.val.2))).1 i < 0
    rw [hh]
    exact hn' _
  obtain ⟨s, hs⟩ := intermediate_value_univ 1 0 hf
    (show (0 : ℝ) ∈ Set.Icc (f 1) (f 0) from ⟨h₁.le, h₀.le⟩)
  exact hne s hs

#print axioms sign_obstruction
/-- The endpoint scalar determined by orthogonality against (1, a Y). -/
theorem projection_scalar (a B C u : ℝ) (hC : 0 ≤ C)
    (horth : (1 - u) + (a * a * B - u * a * a * C) = 0) :
    u = (1 + a ^ 2 * B) / (1 + a ^ 2 * C) := by
  apply (eq_div_iff (by positivity : 1 + a ^ 2 * C ≠ 0)).2
  nlinarith only [horth]

theorem opposite_projections (B C : ℝ) (hB : B < 0) (hC : 0 ≤ C) :
    ∃ a : ℝ, 0 < a ∧
      0 < (1 + a ^ 2 * B) / (1 + a ^ 2 * C) ∧
      (1 + (4 * a) ^ 2 * B) / (1 + (4 * a) ^ 2 * C) < 0 := by
  let a := (2 * Real.sqrt (-B))⁻¹
  have hneg : 0 < -B := neg_pos.mpr hB
  have ha : 0 < a := by unfold a; positivity
  have h : a ^ 2 * B = -(1 / 4) := by
    unfold a
    rw [inv_pow, mul_pow, Real.sq_sqrt (by linarith)]
    field_simp [hB.ne]
    ring
  refine ⟨a, ha, div_pos (by linarith) (by positivity), ?_⟩
  apply div_neg_of_neg_of_pos _ (by positivity)
  rw [mul_pow]
  linarith

#print axioms projection_scalar
#print axioms opposite_projections
open Filter Topology
def E (c u : ℝ) := Real.exp (-c * u)
def β (u : ℝ) := Real.smoothTransition (u + 1)
def γ (u : ℝ) := Real.smoothTransition (u - 3)
def Y (c u : ℝ) := -(γ u) * E c u
def X (c u : ℝ) := β u * E c u + Y c u
def A (c : ℝ) (f : ℝ → ℝ) (u : ℝ) := deriv f u + c * f u

lemma dE (c u : ℝ) : HasDerivAt (E c) (E c u * (-c)) u := by
  simpa only [E, mul_one] using ((hasDerivAt_id' u).const_mul (-c)).exp

lemma diffγ : Differentiable ℝ γ := by
  have h : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
  exact h.comp (differentiable_id.sub_const (3 : ℝ))

lemma zero_before (c u : ℝ) (hu : u < 3) : A c (Y c) u = 0 := by
  have he : Y c =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
    filter_upwards [gt_mem_nhds hu] with x hx
    unfold Y γ
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), neg_zero, zero_mul]
  unfold A
  rw [he.deriv_eq, he.eq_of_nhds, deriv_const', mul_zero, zero_add]

lemma add_after (c u : ℝ) (hu : 0 < u) : A c (X c) u = A c (Y c) u := by
  have he : X c =ᶠ[𝓝 u] fun x => E c x + Y c x := by
    filter_upwards [lt_mem_nhds hu] with x hx
    unfold X β
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  have hy : DifferentiableAt ℝ (Y c) u :=
    (diffγ u).neg.mul (dE c u).differentiableAt
  unfold A
  rw [he.deriv_eq, he.eq_of_nhds, ((dE c u).add hy.hasDerivAt).deriv]
  ring

theorem cut_identity (c u : ℝ) : floerCut u * A c (X c) u = A c (Y c) u := by
  by_cases h : u ≤ 1
  · rw [zero_before c u (by linarith)]
    unfold floerCut
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  rw [add_after c u (by linarith)]
  by_cases k : 2 ≤ u
  · unfold floerCut
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  rw [zero_before c u (by linarith), mul_zero]

def overlap (c u : ℝ) := (1 - γ u) * γ u * E c u ^ 2

theorem pairing_density (c u : ℝ) :
    floerCut u * X c u * Y c u = -overlap c u := by
  by_cases h : u ≤ 3
  · have hg : γ u = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [Y, overlap, hg, neg_zero, zero_mul, mul_zero]
  have hb : β u = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hk : floerCut u = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  unfold X Y overlap
  rw [hb, hk]
  ring

theorem pairing_vanish (c u : ℝ) (h : u ∉ Set.Ioo (3 : ℝ) 4) : overlap c u = 0 := by
  rcases le_or_gt u 3 with hl | hl
  · have hg : γ u = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [overlap, hg]
  · have hu : 4 ≤ u := le_of_not_gt (fun e => h ⟨hl, e⟩)
    have hg : γ u = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [overlap, hg]

theorem pairing_neg (c : ℝ) : -(∫ u in (3 : ℝ)..4, overlap c u) < 0 := by
  apply neg_neg_of_pos
  apply intervalIntegral.integral_pos (by norm_num)
  · have h := diffγ.continuous
    unfold overlap E
    fun_prop
  · intro x hx
    by_cases h : x ∈ Set.Ioo (3 : ℝ) 4
    · have hg : 0 < γ x := Real.smoothTransition.pos_of_pos (by linarith [h.1])
      have hlt : γ x < 1 := Real.smoothTransition.lt_one_of_lt_one (by linarith [h.2])
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hlt.le) hg.le) (sq_nonneg _)
    · rw [pairing_vanish c x h]
  · refine ⟨7 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hg : 0 < γ (7 / 2) := Real.smoothTransition.pos_of_pos (by norm_num)
    have hlt : γ (7 / 2) < 1 := Real.smoothTransition.lt_one_of_lt_one (by norm_num)
    exact mul_pos (mul_pos (sub_pos.mpr hlt) hg) (pow_pos (Real.exp_pos _) 2)

#print axioms cut_identity
#print axioms pairing_density
#print axioms pairing_vanish
#print axioms pairing_neg
end FixedNeck
end

