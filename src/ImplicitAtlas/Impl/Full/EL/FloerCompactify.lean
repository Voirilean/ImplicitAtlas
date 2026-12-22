import ImplicitAtlas.Specs.Full.EL.FloerEnds

/-!
# The compactified Floer cylinder as a path in the free loop space

Pardon, arXiv:1309.2370v6, C.13.2 (pp. 192–193): "if we fix `p`, `q`, and a homotopy class of
maps `u`, there is a well-defined orientation line `o_{p,q}`".  The relative homotopy class of a
`FloerCylinderMap` is the class of the path in the free loop space `C(S¹, M)` from the loop `q`
to the loop `p` obtained by compactifying the cylinder (`ρ = ∓1` are the ends).  This module is
pure topology: continuity of `FloerCylinderMap.compactify`, which comes from the uniform
convergence of the ends (`TendstoLoopUniformly`), and the resulting `Path`.  The time is in turns
(`FloerTime = AddCircle 1`); the angles `θ = 2π τ` of `TendstoLoopUniformly` are converted by
`unitCircleToAngle`.  No Sobolev, smoothness, orientation or Fredholm statement is made.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Filter ImplicitAtlas.Full.AN
namespace ImplicitAtlas.Full.EL

variable {T : FloerTarget}

/-- The loop of an end is continuous: it is continuous on the real lift (smoothness) and
`AddCircle 1` carries the quotient topology of `ℝ`. -/
theorem FloerEnd.continuous_loop (p : FloerEnd T) : Continuous p.loop := by
  have h : Continuous (fun t : ℝ => p.loop (t : FloerTime)) := p.smooth.continuous
  exact (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.mpr h

/-- **Seam lemma.** Let `c` agree with the continuous loop `γ` on the closed side `A` of `ρ₀` and
with `g (t, F ρ)` on the open side `B`, where `F ρ → l` and the slices of `g` converge to `γ`
uniformly along `l` (in the sense of neighbourhoods of the graph).  Then `c` is continuous at
`(t₀, ρ₀)`.  The neighbourhood of the graph is `(N × V₁) ∪ (M × (closure V)ᶜ)`. -/
theorem continuousAt_seam {X M : Type*} [TopologicalSpace X] [RegularSpace X]
    [TopologicalSpace M] {γ : X → M} (hγ : Continuous γ) {g : X × ℝ → M} {F : ℝ → ℝ}
    {l : Filter ℝ} {c : X × ℝ → M} {A B : Set ℝ} {ρ₀ : ℝ}
    (hAB : A ∪ B ∈ 𝓝 ρ₀) (hρ₀ : ρ₀ ∈ A)
    (hcA : ∀ z : X × ℝ, z.2 ∈ A → c z = γ z.1)
    (hcB : ∀ z : X × ℝ, z.2 ∈ B → c z = g (z.1, F z.2))
    (hF : Tendsto F (𝓝[B] ρ₀) l)
    (hU : ∀ W : Set (M × X), IsOpen W → (∀ t, (γ t, t) ∈ W) →
      ∀ᶠ s in l, ∀ t, (g (t, s), t) ∈ W)
    (t₀ : X) : ContinuousAt c (t₀, ρ₀) := by
  rw [ContinuousAt, hcA (t₀, ρ₀) hρ₀, (nhds_basis_opens (γ t₀)).tendsto_right_iff]
  rintro N ⟨hmem, hopen⟩
  have hV₁ : IsOpen (γ ⁻¹' N) := hopen.preimage hγ
  obtain ⟨K, hK, hKc, hKV⟩ := exists_mem_nhds_isClosed_subset (hV₁.mem_nhds hmem)
  set V : Set X := interior K with hVdef
  have hVopen : IsOpen V := isOpen_interior
  have ht₀V : t₀ ∈ V := mem_interior_iff_mem_nhds.mpr hK
  have hclos : closure V ⊆ γ ⁻¹' N :=
    (closure_minimal interior_subset hKc).trans hKV
  set W : Set (M × X) := (N ×ˢ (γ ⁻¹' N)) ∪ (Set.univ ×ˢ (closure V)ᶜ) with hWdef
  have hWopen : IsOpen W :=
    (hopen.prod hV₁).union (isOpen_univ.prod isClosed_closure.isOpen_compl)
  have hgraph : ∀ t, (γ t, t) ∈ W := by
    intro t
    by_cases ht : t ∈ γ ⁻¹' N
    · exact Or.inl ⟨ht, ht⟩
    · exact Or.inr ⟨trivial, fun h => ht (hclos h)⟩
  have hB : ∀ᶠ ρ in 𝓝[B] ρ₀, ∀ t, (g (t, F ρ), t) ∈ W := hF.eventually (hU W hWopen hgraph)
  rw [eventually_nhdsWithin_iff] at hB
  have e1 : ∀ᶠ z : X × ℝ in 𝓝 (t₀, ρ₀), z.1 ∈ V :=
    (continuousAt_fst (p := (t₀, ρ₀))).eventually (hVopen.eventually_mem ht₀V)
  have hρ : ∀ᶠ ρ in 𝓝 ρ₀, ρ ∈ A ∪ B ∧ (ρ ∈ B → ∀ t, (g (t, F ρ), t) ∈ W) :=
    (eventually_mem_set.mpr hAB).and hB
  have e2 : ∀ᶠ z : X × ℝ in 𝓝 (t₀, ρ₀), z.2 ∈ A ∪ B ∧ (z.2 ∈ B → ∀ t, (g (t, F z.2), t) ∈ W) :=
    (continuousAt_snd (p := (t₀, ρ₀))).eventually hρ
  filter_upwards [e1, e2] with z hz1 hz2
  rcases hz2.1 with hA | hB'
  · rw [hcA z hA]
    exact hclos (subset_closure hz1)
  · rw [hcB z hB']
    rcases hz2.2 hB' z.1 with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · exact absurd (subset_closure hz1) h2


/-- The rescaling `τ ↦ 2πτ` from the angle circle back to the unit-period circle is continuous. -/
theorem continuous_unitCircleToAngle_symm :
    Continuous (unitCircleToAngle.symm : AngleCircle → FloerTime) :=
  (AddCircle.homeomorphAddCircle 1 (2 * Real.pi) one_ne_zero (by positivity)).symm.continuous

variable {p q : FloerEnd T}

/-- The convergence of the slices `u(·, s)` to the loop `γ` of `TendstoLoopUniformly`, transported
from the angle circle to `FloerTime`. -/
theorem tendstoLoop_of_angle {u : C(FloerTime × ℝ, T.M)} {γ : FloerTime → T.M} {l : Filter ℝ}
    (h : TendstoLoopUniformly (fun z => u (unitCircleToAngle.symm z.1, z.2))
      (fun t => γ (unitCircleToAngle.symm t)) l) :
    ∀ W : Set (T.M × FloerTime), IsOpen W → (∀ t, (γ t, t) ∈ W) →
      ∀ᶠ s in l, ∀ t, (u (t, s), t) ∈ W := by
  intro W hW hgraph
  have hcont : Continuous (fun x : T.M × AngleCircle => (x.1, unitCircleToAngle.symm x.2)) :=
    continuous_fst.prod_mk (continuous_unitCircleToAngle_symm.comp continuous_snd)
  filter_upwards [h ((fun x : T.M × AngleCircle => (x.1, unitCircleToAngle.symm x.2)) ⁻¹' W)
    (hW.preimage hcont) (fun θ => hgraph _)] with s hs t
  have := hs (unitCircleToAngle t)
  simpa only [Set.mem_preimage, AddEquiv.symm_apply_apply] using this

/-- `ρ ↦ ρ / (1 - ρ²)` tends to `+∞` as `ρ → 1` inside `(-1, 1)`. -/
theorem tendsto_cylinderCoord_atTop :
    Tendsto (fun ρ : ℝ => ρ / (1 - ρ ^ 2)) (𝓝[Set.Ioo (-1) 1] 1) atTop := by
  have h0 : Tendsto (fun ρ : ℝ => 1 - ρ ^ 2) (𝓝[Set.Ioo (-1) 1] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun ρ : ℝ => 1 - ρ ^ 2) (𝓝 1) (𝓝 (1 - 1 ^ 2)) :=
        (continuous_const.sub (continuous_id.pow 2)).tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ
      simp only [Set.mem_Ioi]
      nlinarith [hρ.1, hρ.2]
  have h1 : Tendsto (fun ρ : ℝ => ρ) (𝓝[Set.Ioo (-1) 1] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have := Tendsto.mul_atTop one_pos h1 (tendsto_inv_nhdsGT_zero.comp h0)
  simpa [div_eq_mul_inv] using this

/-- `ρ ↦ ρ / (1 - ρ²)` tends to `-∞` as `ρ → -1` inside `(-1, 1)`. -/
theorem tendsto_cylinderCoord_atBot :
    Tendsto (fun ρ : ℝ => ρ / (1 - ρ ^ 2)) (𝓝[Set.Ioo (-1) 1] (-1)) atBot := by
  have h0 : Tendsto (fun ρ : ℝ => 1 - ρ ^ 2) (𝓝[Set.Ioo (-1) 1] (-1)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun ρ : ℝ => 1 - ρ ^ 2) (𝓝 (-1)) (𝓝 (1 - (-1) ^ 2)) :=
        (continuous_const.sub (continuous_id.pow 2)).tendsto (-1)
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ
      simp only [Set.mem_Ioi]
      nlinarith [hρ.1, hρ.2]
  have h1 : Tendsto (fun ρ : ℝ => ρ) (𝓝[Set.Ioo (-1) 1] (-1)) (𝓝 (-1)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have := Tendsto.neg_mul_atTop (by norm_num : (-1 : ℝ) < 0) h1
    (tendsto_inv_nhdsGT_zero.comp h0)
  simpa [div_eq_mul_inv] using this

/-- **Compactification is continuous.**  Away from `ρ = ±1` the map is a reparametrization of
`u` or a constant-in-`ρ` loop; at the seams `ρ = ±1` it follows from the uniform convergence of
the ends. -/
theorem FloerCylinderMap.continuous_compactify (U : FloerCylinderMap T p q) :
    Continuous U.compactify := by
  refine continuous_iff_continuousAt.mpr fun z₀ => ?_
  obtain ⟨t₀, ρ₀⟩ := z₀
  rcases lt_trichotomy ρ₀ (-1) with h | h | h
  · -- left of the negative end: `q.loop`
    have hopen : IsOpen {z : FloerTime × ℝ | z.2 < -1} := isOpen_lt continuous_snd continuous_const
    refine ContinuousAt.congr (q.continuous_loop.comp continuous_fst).continuousAt ?_
    filter_upwards [hopen.mem_nhds h] with z hz
    have hz' : z.2 ≤ -1 := le_of_lt hz
    simp [FloerCylinderMap.compactify, hz']
  · -- the negative seam `ρ = -1`
    subst h
    refine continuousAt_seam (γ := q.loop) (g := fun z => U.u z) (F := fun ρ => ρ / (1 - ρ ^ 2))
      (l := atBot) (A := Set.Iic (-1)) (B := Set.Ioo (-1) 1) q.continuous_loop ?_
      (Set.mem_Iic.mpr le_rfl) ?_ ?_ tendsto_cylinderCoord_atBot
      (tendstoLoop_of_angle U.negative) t₀
    · have : Set.Iic (-1 : ℝ) ∪ Set.Ioo (-1) 1 = Set.Iio 1 := by
        ext x; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioo, Set.mem_Iio]
        constructor
        · rintro (h | h)
          · linarith
          · exact h.2
        · intro h
          by_cases hx : x ≤ -1
          · exact Or.inl hx
          · exact Or.inr ⟨not_le.mp hx, h⟩
      rw [this]
      exact isOpen_Iio.mem_nhds (by norm_num)
    · intro z hz
      simp [FloerCylinderMap.compactify, Set.mem_Iic.mp hz]
    · intro z hz
      have h1 : ¬ z.2 ≤ -1 := not_le.mpr hz.1
      have h2 : ¬ 1 ≤ z.2 := not_le.mpr hz.2
      simp [FloerCylinderMap.compactify, h1, h2]
  rcases lt_trichotomy ρ₀ 1 with h' | h' | h'
  · -- the open middle part: `u` reparametrized
    have hopen : IsOpen {z : FloerTime × ℝ | -1 < z.2 ∧ z.2 < 1} :=
      (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
    have hne : (1 - ρ₀ ^ 2) ≠ 0 := by nlinarith
    have hc : ContinuousAt (fun z : FloerTime × ℝ => (z.1, z.2 / (1 - z.2 ^ 2))) (t₀, ρ₀) :=
      continuousAt_fst.prod
        (continuousAt_snd.div (continuousAt_const.sub (continuousAt_snd.pow 2)) hne)
    refine ContinuousAt.congr (U.u.continuous.continuousAt.comp hc) ?_
    filter_upwards [hopen.mem_nhds (show (t₀, ρ₀) ∈ _ from ⟨h, h'⟩)] with z hz
    have h1 : ¬ z.2 ≤ -1 := not_le.mpr hz.1
    have h2 : ¬ 1 ≤ z.2 := not_le.mpr hz.2
    simp [FloerCylinderMap.compactify, h1, h2]
  · -- the positive seam `ρ = 1`
    subst h'
    refine continuousAt_seam (γ := p.loop) (g := fun z => U.u z) (F := fun ρ => ρ / (1 - ρ ^ 2))
      (l := atTop) (A := Set.Ici 1) (B := Set.Ioo (-1) 1) p.continuous_loop ?_
      (Set.mem_Ici.mpr le_rfl) ?_ ?_ tendsto_cylinderCoord_atTop
      (tendstoLoop_of_angle U.positive) t₀
    · have : Set.Ici (1 : ℝ) ∪ Set.Ioo (-1) 1 = Set.Ioi (-1) := by
        ext x; simp only [Set.mem_union, Set.mem_Ici, Set.mem_Ioo, Set.mem_Ioi]
        constructor
        · rintro (h | h)
          · linarith
          · exact h.1
        · intro h
          by_cases hx : 1 ≤ x
          · exact Or.inl hx
          · exact Or.inr ⟨h, not_le.mp hx⟩
      rw [this]
      exact isOpen_Ioi.mem_nhds (by norm_num)
    · intro z hz
      have h1 : ¬ z.2 ≤ -1 := by
        have := Set.mem_Ici.mp hz
        linarith
      simp [FloerCylinderMap.compactify, h1, Set.mem_Ici.mp hz]
    · intro z hz
      have h1 : ¬ z.2 ≤ -1 := not_le.mpr hz.1
      have h2 : ¬ 1 ≤ z.2 := not_le.mpr hz.2
      simp [FloerCylinderMap.compactify, h1, h2]
  · -- right of the positive end: `p.loop`
    have hopen : IsOpen {z : FloerTime × ℝ | 1 < z.2} := isOpen_lt continuous_const continuous_snd
    refine ContinuousAt.congr (p.continuous_loop.comp continuous_fst).continuousAt ?_
    filter_upwards [hopen.mem_nhds h'] with z hz
    have h1 : ¬ z.2 ≤ -1 := by
      have : (1 : ℝ) < z.2 := hz
      linarith
    have h2 : 1 ≤ z.2 := le_of_lt hz
    simp [FloerCylinderMap.compactify, h1, h2]

/-- The loop of an end as a point of the free loop space `C(S¹, M)`. -/
def FloerEnd.toLoopSpacePoint (p : FloerEnd T) : C(FloerTime, T.M) :=
  ⟨p.loop, p.continuous_loop⟩

/-- The compactified cylinder as a path in the free loop space `C(S¹, M)` from the loop `q`
(at `ρ = -1`) to the loop `p` (at `ρ = 1`); the interval is reparametrized by `s ↦ 2s - 1`. -/
def FloerCylinderMap.toLoopSpacePath (U : FloerCylinderMap T p q) :
    Path (q.toLoopSpacePoint) (p.toLoopSpacePoint) where
  toContinuousMap :=
    (ContinuousMap.curry ((⟨U.compactify, U.continuous_compactify⟩ : C(FloerTime × ℝ, T.M)).comp
      (⟨Prod.swap, continuous_swap⟩ : C(ℝ × FloerTime, FloerTime × ℝ)))).comp
      ⟨fun s : unitInterval => 2 * (s : ℝ) - 1, by fun_prop⟩
  source' := by
    ext t
    simp [FloerEnd.toLoopSpacePoint]
  target' := by
    ext t
    norm_num [FloerEnd.toLoopSpacePoint]

theorem FloerCylinderMap.toLoopSpacePath_apply (U : FloerCylinderMap T p q) (s : unitInterval)
    (t : FloerTime) : U.toLoopSpacePath s t = U.compactify (t, 2 * (s : ℝ) - 1) := rfl

end ImplicitAtlas.Full.EL
end
