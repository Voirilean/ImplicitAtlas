import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.FiniteCW.Singular
import ImplicitAtlas.Impl.Full.SA.SteenrodChains.FiniteCWRegression

/-!
# Topology of finite CW complexes

A finite CW complex is compact, metrizable and locally contractible in the weak sense of `LC`.
All three are proved by induction on the skeleta.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace ImplicitAtlas.Full ImplicitAtlas.Full.SA
open scoped unitInterval

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.FiniteCW

/-- Compact, with countably many continuous real functions separating points, and locally
contractible. -/
def Good (Y : Type) [TopologicalSpace Y] : Prop :=
  CompactSpace Y ∧ (∃ (ι : Type) (_ : Countable ι) (F : C(Y, ι → ℝ)), Function.Injective F) ∧ LC Y

theorem LC.of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (h : LC Y) : LC X := by
  intro x U hU hx
  obtain ⟨V, hV, hxV, hVU, u, hu⟩ := h (e x) (e.symm ⁻¹' U) (hU.preimage e.symm.continuous)
    (by simpa using hx)
  have hsub : e ⁻¹' V ⊆ U := fun z hz => by
    have h1 : e.symm (e z) ∈ U := hVU hz
    rwa [e.symm_apply_apply] at h1
  refine ⟨e ⁻¹' V, hV.preimage e.continuous, hxV, hsub, ⟨e.symm u.1, u.2⟩, ?_⟩
  let a : C(e ⁻¹' V, V) := ⟨fun z => ⟨e z.1, z.2⟩,
    (e.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let b : C(e.symm ⁻¹' U, U) := ⟨fun z => ⟨e.symm z.1, z.2⟩,
    (e.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have h1 := ((ContinuousMap.Homotopic.refl a).hcomp hu).hcomp (ContinuousMap.Homotopic.refl b)
  have e1 : (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ : C(e ⁻¹' V, U)) =
      b.comp ((⟨Set.inclusion hVU, continuous_inclusion hVU⟩ : C(V, e.symm ⁻¹' U)).comp a) := by
    ext z
    exact (e.symm_apply_apply z.1).symm
  rw [e1]
  exact h1

theorem Good.of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (h : Good Y) : Good X := by
  obtain ⟨hc, ⟨ι, hι, F, hF⟩, hlc⟩ := h
  refine ⟨?_, ⟨ι, hι, F.comp ⟨e, e.continuous⟩, hF.comp e.injective⟩, LC.of_homeomorph e hlc⟩
  haveI := hc
  exact e.symm.compactSpace

theorem good_of_isEmpty (Y : Type) [TopologicalSpace Y] [IsEmpty Y] : Good Y :=
  ⟨inferInstance, ⟨PEmpty, inferInstance, ⟨fun y => isEmptyElim y,
    continuous_of_discreteTopology⟩, fun y => isEmptyElim y⟩, fun x => isEmptyElim x⟩

/-! ### Attaching finitely many cells -/

/-- The model space of the cells. -/
abbrev Ee (m : ℕ) := EuclideanSpace ℝ (Fin m)

abbrev Bm (m : ℕ) := Metric.closedBall (0 : Ee m) 1

abbrev Sm (m : ℕ) := Metric.sphere (0 : Ee m) 1

def sincl (m : ℕ) : C(Sm m, Bm m) :=
  ⟨Set.inclusion Metric.sphere_subset_closedBall, continuous_inclusion _⟩

instance compactSpace_Bm (m : ℕ) : CompactSpace (Bm m) :=
  isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)

theorem norm_Bm {m : ℕ} (d : Bm m) : ‖(d : Ee m)‖ ≤ 1 := mem_closedBall_zero_iff.1 d.2

theorem unit_mem {m : ℕ} {d : Ee m} (hd : d ≠ 0) : ‖d‖⁻¹ • d ∈ Sm m := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hd)]

open Classical in
/-- The radial extension of `g ∘ φ` from the sphere to the ball. -/
def radialFun {Y : Type} [TopologicalSpace Y] {m : ℕ} (g : C(Y, ℝ)) (φ : C(Sm m, Y))
    (d : Bm m) : ℝ :=
  if hd : (d : Ee m) = 0 then 0
    else ‖(d : Ee m)‖ * g (φ ⟨‖(d : Ee m)‖⁻¹ • (d : Ee m), unit_mem hd⟩)

theorem radialFun_of_eq {Y : Type} [TopologicalSpace Y] {m : ℕ} (g : C(Y, ℝ))
    (φ : C(Sm m, Y)) (d : Bm m) (hd : (d : Ee m) = 0) : radialFun g φ d = 0 := dif_pos hd

theorem radialFun_of_ne {Y : Type} [TopologicalSpace Y] {m : ℕ} (g : C(Y, ℝ))
    (φ : C(Sm m, Y)) (d : Bm m) (hd : (d : Ee m) ≠ 0) :
    radialFun g φ d = ‖(d : Ee m)‖ * g (φ ⟨‖(d : Ee m)‖⁻¹ • (d : Ee m), unit_mem hd⟩) :=
  dif_neg hd

theorem continuous_radialFun {Y : Type} [TopologicalSpace Y] [CompactSpace Y] {m : ℕ}
    (g : C(Y, ℝ)) (φ : C(Sm m, Y)) : Continuous (radialFun g φ) := by
  obtain ⟨M, hM⟩ := (isCompact_range g.continuous).isBounded.exists_norm_le
  refine continuous_iff_continuousAt.2 fun d => ?_
  by_cases hd : (d : Ee m) = 0
  · rw [ContinuousAt, radialFun_of_eq g φ d hd]
    refine squeeze_zero_norm (a := fun x : Bm m => max M 0 * ‖(x : Ee m)‖) (fun x => ?_) ?_
    · by_cases hx : (x : Ee m) = 0
      · rw [radialFun_of_eq g φ x hx, norm_zero]
        exact mul_nonneg (le_max_right _ _) (norm_nonneg _)
      · change _ ≤ max M 0 * ‖(x : Ee m)‖
        rw [radialFun_of_ne g φ x hx, norm_mul, norm_norm, mul_comm (max M 0)]
        exact mul_le_mul_of_nonneg_left
          ((hM _ (Set.mem_range_self _)).trans (le_max_left _ _)) (norm_nonneg _)
    · have h1 : Continuous fun x : Bm m => max M 0 * ‖(x : Ee m)‖ :=
        continuous_const.mul (continuous_norm.comp continuous_subtype_val)
      have h2 := h1.tendsto d
      rw [hd, norm_zero, mul_zero] at h2
      exact h2
  · have hO : IsOpen {x : Bm m | (x : Ee m) ≠ 0} := isOpen_ne.preimage continuous_subtype_val
    have hc : ContinuousOn (radialFun g φ) {x : Bm m | (x : Ee m) ≠ 0} := by
      rw [continuousOn_iff_continuous_restrict]
      have h1 : Continuous fun x : {x : Bm m // (x : Ee m) ≠ 0} => ((x.1 : Bm m) : Ee m) :=
        continuous_subtype_val.comp continuous_subtype_val
      have h2 : Continuous fun x : {x : Bm m // (x : Ee m) ≠ 0} => ‖((x.1 : Bm m) : Ee m)‖ :=
        continuous_norm.comp h1
      have h3 : Continuous fun x : {x : Bm m // (x : Ee m) ≠ 0} =>
          (⟨‖((x.1 : Bm m) : Ee m)‖⁻¹ • ((x.1 : Bm m) : Ee m), unit_mem x.2⟩ : Sm m) :=
        Continuous.subtype_mk ((h2.inv₀ fun x => norm_ne_zero_iff.2 x.2).smul h1)
          fun x => unit_mem x.2
      have h4 : Continuous fun x : {x : Bm m // (x : Ee m) ≠ 0} =>
          ‖((x.1 : Bm m) : Ee m)‖ *
            g (φ ⟨‖((x.1 : Bm m) : Ee m)‖⁻¹ • ((x.1 : Bm m) : Ee m), unit_mem x.2⟩) :=
        h2.mul (g.continuous.comp (φ.continuous.comp h3))
      exact h4.congr fun x => (radialFun_of_ne g φ x.1 x.2).symm
    exact hc.continuousAt (hO.mem_nhds hd)

/-- Radial extension from the sphere to the ball. -/
theorem exists_radial {Y : Type} [TopologicalSpace Y] [CompactSpace Y] {m : ℕ} (g : C(Y, ℝ))
    (φ : C(Sm m, Y)) : ∃ h : C(Bm m, ℝ), ∀ s, h (sincl m s) = g (φ s) := by
  refine ⟨⟨radialFun g φ, continuous_radialFun g φ⟩, fun s => ?_⟩
  have hs : ‖(s : Ee m)‖ = 1 := mem_sphere_zero_iff_norm.1 s.2
  have hs0 : (s : Ee m) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hs
    exact zero_ne_one hs
  have h1 := radialFun_of_ne g φ (sincl m s) hs0
  have h2 : (⟨‖((sincl m s : Bm m) : Ee m)‖⁻¹ • ((sincl m s : Bm m) : Ee m),
      unit_mem hs0⟩ : Sm m) = s := by
    refine Subtype.ext ?_
    change ‖(s : Ee m)‖⁻¹ • (s : Ee m) = s
    rw [hs, inv_one, one_smul]
  change radialFun g φ (sincl m s) = _
  rw [h1, h2]
  change ‖(s : Ee m)‖ * g (φ s) = g (φ s)
  rw [hs, one_mul]

/-- The point of the ball on the ray through `d`, moving from `d` to the sphere. -/
def ray {m : ℕ} (d : Bm m) (s : I) : Bm m :=
  ⟨(((1 - (s : ℝ)) * ‖(d : Ee m)‖ + s) * ‖(d : Ee m)‖⁻¹) • (d : Ee m), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
    have h0 := s.2.1
    have h1 := s.2.2
    have h2 := norm_Bm d
    have h3 := norm_nonneg (d : Ee m)
    have h4 : 0 ≤ (1 - (s : ℝ)) * ‖(d : Ee m)‖ + s :=
      add_nonneg (mul_nonneg (by linarith) h3) h0
    rw [abs_of_nonneg (mul_nonneg h4 (inv_nonneg.2 h3)), mul_assoc]
    by_cases hd : ‖(d : Ee m)‖ = 0
    · rw [hd]; simp
    · rw [inv_mul_cancel₀ hd, mul_one]
      nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 - s by linarith)]⟩

theorem ray_of_norm_one {m : ℕ} (d : Bm m) (hd : ‖(d : Ee m)‖ = 1) (s : I) : ray d s = d := by
  refine Subtype.ext ?_
  change (((1 - (s : ℝ)) * ‖(d : Ee m)‖ + s) * ‖(d : Ee m)‖⁻¹) • (d : Ee m) = d
  rw [hd]
  simp

theorem ray_zero {m : ℕ} (d : Bm m) (hd : (d : Ee m) ≠ 0) : ray d 0 = d := by
  refine Subtype.ext ?_
  change (((1 - ((0 : I) : ℝ)) * ‖(d : Ee m)‖ + ((0 : I) : ℝ)) * ‖(d : Ee m)‖⁻¹) • (d : Ee m) = d
  rw [show ((0 : I) : ℝ) = 0 from rfl, sub_zero, one_mul, add_zero,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 hd), one_smul]

theorem ray_one {m : ℕ} (d : Bm m) (hd : (d : Ee m) ≠ 0) :
    ray d 1 = sincl m ⟨‖(d : Ee m)‖⁻¹ • (d : Ee m), unit_mem hd⟩ := by
  refine Subtype.ext ?_
  change (((1 - ((1 : I) : ℝ)) * ‖(d : Ee m)‖ + ((1 : I) : ℝ)) * ‖(d : Ee m)‖⁻¹) • (d : Ee m) =
    ‖(d : Ee m)‖⁻¹ • (d : Ee m)
  rw [show ((1 : I) : ℝ) = 1 from rfl, sub_self, zero_mul, zero_add, one_mul]

theorem continuousAt_ray {m : ℕ} (d : Bm m) (s : I) (hd : (d : Ee m) ≠ 0) :
    ContinuousAt (fun p : Bm m × I => ray p.1 p.2) (d, s) := by
  have h1 : Continuous fun p : Bm m × I => (p.1 : Ee m) :=
    continuous_subtype_val.comp continuous_fst
  have h2 : Continuous fun p : Bm m × I => ‖(p.1 : Ee m)‖ := continuous_norm.comp h1
  have h3 : Continuous fun p : Bm m × I => ((p.2 : I) : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have h4 : ContinuousAt (fun p : Bm m × I => (((1 - ((p.2 : I) : ℝ)) * ‖(p.1 : Ee m)‖ +
      ((p.2 : I) : ℝ)) * ‖(p.1 : Ee m)‖⁻¹) • (p.1 : Ee m)) (d, s) :=
    ((((continuous_const.sub h3).mul h2).add h3).continuousAt.mul
      (h2.continuousAt.inv₀ (norm_ne_zero_iff.2 hd))).smul h1.continuousAt
  exact Topology.IsInducing.subtypeVal.continuousAt_iff.2 h4

section Attach

variable {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] {κ : Type} [Finite κ] {m : ℕ}
  (j : C(Y, Y')) (χ : κ → C(Bm m, Y')) (φ : κ → C(Sm m, Y))
  (h1 : ∀ k s, χ k (sincl m s) = j (φ k s))
  (h5 : ∀ z, (∃ y, j y = z) ∨ ∃ k d, χ k d = z)
  (huniv : ∀ (g : C(Y, ℝ)) (h : κ → C(Bm m, ℝ)), (∀ k s, h k (sincl m s) = g (φ k s)) →
    ∃ G : C(Y', ℝ), (∀ y, G (j y) = g y) ∧ ∀ k d, G (χ k d) = h k d)

include h1 h5 huniv in
theorem good_attach (hY : Good Y) : Good Y' := by
  classical
  obtain ⟨hcY, ⟨ι, hι, F, hF⟩, hlc⟩ := hY
  haveI := hcY
  have hcpt : CompactSpace Y' := by
    have hcover : (Set.univ : Set Y') = Set.range j ∪ ⋃ k, Set.range (χ k) := by
      refine (Set.eq_univ_of_forall fun z => ?_).symm
      rcases h5 z with ⟨y, hy⟩ | ⟨k, d, hd⟩
      · exact Or.inl ⟨y, hy⟩
      · exact Or.inr (Set.mem_iUnion.2 ⟨k, d, hd⟩)
    refine ⟨?_⟩
    rw [hcover]
    exact (isCompact_range j.continuous).union
      (isCompact_iUnion fun k => isCompact_range (χ k).continuous)
  -- the separating functions
  have hradial : ∀ i : ι, ∃ G : C(Y', ℝ), ∀ y, G (j y) = F y i := by
    intro i
    let g : C(Y, ℝ) := ⟨fun y => F y i, (continuous_apply i).comp F.continuous⟩
    choose h hh using fun k => exists_radial g (φ k)
    obtain ⟨G, hG, -⟩ := huniv g h hh
    exact ⟨G, hG⟩
  have hbump : ∀ (k : κ) (w : C(Bm m, ℝ)), ∃ G : C(Y', ℝ), (∀ y, G (j y) = 0) ∧
      ∀ k' d, G (χ k' d) = if k' = k then (1 - ‖(d : Ee m)‖^2) * w d else 0 := by
    intro k w
    let b : C(Bm m, ℝ) := ⟨fun d => (1 - ‖(d : Ee m)‖^2) * w d,
      (continuous_const.sub ((continuous_norm.comp continuous_subtype_val).pow 2)).mul
        w.continuous⟩
    obtain ⟨G, hG, hG'⟩ := huniv 0 (fun k' => if k' = k then b else 0) (fun k' s => by
      have hs : ‖((sincl m s : Bm m) : Ee m)‖ = 1 := mem_sphere_zero_iff_norm.1 s.2
      by_cases h : k' = k
      · simp only [if_pos h]
        change (1 - ‖((sincl m s : Bm m) : Ee m)‖^2) * w (sincl m s) = 0
        rw [hs]
        ring
      · simp only [if_neg h]
        rfl)
    refine ⟨G, hG, fun k' d => ?_⟩
    rw [hG' k' d]
    by_cases h : k' = k
    · rw [if_pos h, if_pos h]
      rfl
    · rw [if_neg h, if_neg h]
      rfl
  choose Gr hGr using hradial
  choose Gb hGb hGb' using fun k => hbump k (ContinuousMap.const _ 1)
  choose Gc hGc hGc' using fun p : κ × Fin m => hbump p.1
    ⟨fun d => (d : Ee m) p.2, (EuclideanSpace.proj (𝕜 := ℝ) p.2).continuous.comp continuous_subtype_val⟩
  let F' : C(Y', (ι ⊕ κ ⊕ (κ × Fin m)) → ℝ) :=
    ⟨fun z => Sum.elim (fun i => Gr i z) (Sum.elim (fun k => Gb k z) (fun p => Gc p z)), by
      refine continuous_pi fun i => ?_
      rcases i with i | k | p
      exacts [(Gr i).continuous, (Gb k).continuous, (Gc p).continuous]⟩
  have hF'i : ∀ z z', F' z = F' z' → ∀ i, Gr i z = Gr i z' := fun z z' h i =>
    congrFun h (Sum.inl i)
  have hF'b : ∀ z z', F' z = F' z' → ∀ k, Gb k z = Gb k z' := fun z z' h k =>
    congrFun h (Sum.inr (Sum.inl k))
  have hF'c : ∀ z z', F' z = F' z' → ∀ p, Gc p z = Gc p z' := fun z z' h p =>
    congrFun h (Sum.inr (Sum.inr p))
  have hbval : ∀ (k k' : κ) (d : Bm m), Gb k (χ k' d) =
      if k' = k then 1 - ‖(d : Ee m)‖^2 else 0 := by
    intro k k' d
    rw [hGb' k k' d]
    split
    · exact mul_one _
    · rfl
  have hpos : ∀ d : Bm m, ‖(d : Ee m)‖ < 1 → 0 < 1 - ‖(d : Ee m)‖^2 := by
    intro d hd
    have h0 := norm_nonneg (d : Ee m)
    nlinarith
  have hsep_jj : ∀ y y', F' (j y) = F' (j y') → y = y' := by
    intro y y' h
    refine hF (funext fun i => ?_)
    rw [← hGr i y, ← hGr i y']
    exact hF'i _ _ h i
  have hsep_jc : ∀ y k (d : Bm m), ‖(d : Ee m)‖ < 1 → F' (j y) ≠ F' (χ k d) := by
    intro y k d hd h
    have h2 := hF'b _ _ h k
    rw [hGb k y, hbval k k d, if_pos rfl] at h2
    exact (hpos d hd).ne h2
  have hsep_cc : ∀ k (d : Bm m) k' (d' : Bm m), ‖(d : Ee m)‖ < 1 → ‖(d' : Ee m)‖ < 1 →
      F' (χ k d) = F' (χ k' d') → k = k' ∧ d = d' := by
    intro k d k' d' hd hd' h
    have h2 := hF'b _ _ h k
    rw [hbval, hbval, if_pos rfl] at h2
    have hk : k' = k := by
      by_contra hne
      rw [if_neg hne] at h2
      exact (hpos d hd).ne' h2
    subst hk
    rw [if_pos rfl] at h2
    refine ⟨rfl, Subtype.ext (PiLp.ext fun i => ?_)⟩
    have h3 := hF'c _ _ h (k', i)
    rw [hGc' (k', i) k' d, hGc' (k', i) k' d', if_pos rfl, if_pos rfl] at h3
    change (1 - ‖(d : Ee m)‖^2) * (d : Ee m) i = (1 - ‖(d' : Ee m)‖^2) * (d' : Ee m) i at h3
    rw [← h2] at h3
    exact mul_left_cancel₀ (hpos d hd).ne' h3
  have hbdry : ∀ k (d : Bm m), ‖(d : Ee m)‖ = 1 →
      ∃ s : Sm m, sincl m s = d ∧ χ k d = j (φ k s) := by
    intro k d hd
    refine ⟨⟨(d : Ee m), mem_sphere_zero_iff_norm.2 hd⟩, rfl, ?_⟩
    exact h1 k ⟨(d : Ee m), mem_sphere_zero_iff_norm.2 hd⟩
  have hnorm : ∀ z, (∃ y, j y = z) ∨ ∃ k, ∃ d : Bm m, ‖(d : Ee m)‖ < 1 ∧ χ k d = z := by
    intro z
    rcases h5 z with h | ⟨k, d, hd⟩
    · exact Or.inl h
    · rcases (norm_Bm d).lt_or_eq with h | h
      · exact Or.inr ⟨k, d, h, hd⟩
      · obtain ⟨s, -, hs⟩ := hbdry k d h
        exact Or.inl ⟨_, hs.symm.trans hd⟩
  have hF' : Function.Injective F' := by
    intro z z' h
    rcases hnorm z with ⟨y, rfl⟩ | ⟨k, d, hd, rfl⟩ <;>
      rcases hnorm z' with ⟨y', rfl⟩ | ⟨k', d', hd', rfl⟩
    · rw [hsep_jj y y' h]
    · exact absurd h (hsep_jc y k' d' hd')
    · exact absurd h.symm (hsep_jc y' k d hd)
    · obtain ⟨rfl, rfl⟩ := hsep_cc k d k' d' hd hd' h
      rfl
  have hj : Function.Injective j := fun y y' h => hsep_jj y y' (by rw [h])
  have hjc : ∀ k (d : Bm m) y, χ k d = j y → ‖(d : Ee m)‖ = 1 := by
    intro k d y h
    rcases (norm_Bm d).lt_or_eq with hd | hd
    · exact absurd (congrArg F' h.symm) (hsep_jc y k d hd)
    · exact hd
  have hcc : ∀ k (d : Bm m) k' (d' : Bm m), ‖(d : Ee m)‖ < 1 → χ k' d' = χ k d → k' = k ∧ d' = d := by
    intro k d k' d' hd h
    rcases (norm_Bm d').lt_or_eq with hd' | hd'
    · exact hsep_cc k' d' k d hd' hd (congrArg F' h)
    · obtain ⟨s, -, hs⟩ := hbdry k' d' hd'
      exact absurd (hjc k d _ (h.symm.trans hs)) hd.ne
  haveI := hcpt
  haveI : T2Space Y' := T2Space.of_injective_continuous hF' F'.continuous
  refine ⟨hcpt, ⟨_, inferInstance, F', hF'⟩, ?_⟩
  -- local contractibility
  let Φ : Y ⊕ (Σ _ : κ, Bm m) → Y' := Sum.elim j (fun p => χ p.1 p.2)
  have hΦc : Continuous Φ :=
    continuous_sum_dom.2 ⟨j.continuous, continuous_sigma fun k => (χ k).continuous⟩
  have hΦs : Function.Surjective Φ := by
    intro z
    rcases h5 z with ⟨y, hy⟩ | ⟨k, d, hd⟩
    · exact ⟨Sum.inl y, hy⟩
    · exact ⟨Sum.inr ⟨k, d⟩, hd⟩
  have hΦp : IsProperMap Φ := hΦc.isProperMap
  have hΦq : Topology.IsQuotientMap Φ := hΦp.isClosedMap.isQuotientMap hΦc hΦs
  have hinr : ∀ k : κ, Topology.IsOpenEmbedding
      (fun d : Bm m => (Sum.inr ⟨k, d⟩ : Y ⊕ (Σ _ : κ, Bm m))) := fun k =>
    Topology.IsOpenEmbedding.inr.comp Topology.IsOpenEmbedding.sigmaMk
  intro x U hU hxU
  rcases hnorm x with ⟨y₀, rfl⟩ | ⟨k, d₀, hd₀, rfl⟩
  swap
  · -- interior points of the cells
    have hO : IsOpen {d : Bm m | χ k d ∈ U} := hU.preimage (χ k).continuous
    obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.1 hO d₀ hxU
    set r := min r₁ (1 - ‖(d₀ : Ee m)‖) with hr
    have hr0 : 0 < r := lt_min hr₁ (by linarith)
    have hlt : ∀ e ∈ Metric.ball (d₀ : Ee m) r, ‖e‖ < 1 := by
      intro e he
      rw [Metric.mem_ball, dist_eq_norm] at he
      have h2 := norm_le_norm_add_norm_sub' e (d₀ : Ee m)
      have h3 := he.trans_le (min_le_right r₁ (1 - ‖(d₀ : Ee m)‖))
      linarith
    let lift : Metric.ball (d₀ : Ee m) r → Bm m := fun e =>
      ⟨e.1, mem_closedBall_zero_iff.2 (hlt e.1 e.2).le⟩
    have hlift : Continuous lift := continuous_subtype_val.subtype_mk _
    have hliftU : ∀ e, χ k (lift e) ∈ U := fun e => hball (Metric.mem_ball.2
      (lt_of_lt_of_le (Metric.mem_ball.1 e.2) (min_le_left _ _)))
    let ξ : Metric.ball (d₀ : Ee m) r → Y' := fun e => χ k (lift e)
    have hξ : Topology.IsOpenEmbedding ξ := by
      refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
        ((χ k).continuous.comp hlift) (fun e e' h => ?_) (fun W hW => ?_)
      · have h2 := (hcc k (lift e') k (lift e) (hlt e'.1 e'.2) h).2
        exact Subtype.ext (congrArg (fun z : Bm m => (z : Ee m)) h2)
      · rw [← hΦq.isOpen_preimage]
        have hW' : IsOpen (Subtype.val '' W : Set (Ee m)) :=
          Metric.isOpen_ball.isOpenMap_subtype_val W hW
        have e1 : Φ ⁻¹' (ξ '' W) = (fun d : Bm m => (Sum.inr ⟨k, d⟩ : Y ⊕ (Σ _ : κ, Bm m))) ''
            (Subtype.val ⁻¹' (Subtype.val '' W)) := by
          ext a
          constructor
          · rintro ⟨e, he, ha⟩
            have hlt' : ‖((lift e : Bm m) : Ee m)‖ < 1 := hlt e.1 e.2
            rcases a with y | ⟨k', d'⟩
            · exact absurd (hjc k (lift e) y ha) hlt'.ne
            · obtain ⟨hk, hd'⟩ := hcc k (lift e) k' d' hlt' ha.symm
              subst hk hd'
              exact ⟨lift e, ⟨e, he, rfl⟩, rfl⟩
          · rintro ⟨d, ⟨e, he, hed⟩, rfl⟩
            refine ⟨e, he, ?_⟩
            have : lift e = d := Subtype.ext hed
            change χ k (lift e) = χ k d
            rw [this]
        rw [e1]
        exact (hinr k).isOpenMap _ (hW'.preimage continuous_subtype_val)
    have hd₀r : (d₀ : Ee m) ∈ Metric.ball (d₀ : Ee m) r := Metric.mem_ball_self hr0
    have hsub : Set.range ξ ⊆ U := by
      rintro _ ⟨e, rfl⟩
      exact hliftU e
    have hxξ : ξ ⟨d₀, hd₀r⟩ = χ k d₀ := rfl
    refine ⟨Set.range ξ, hξ.isOpen_range, ⟨_, hxξ⟩, hsub, ⟨χ k d₀, hxU⟩, ?_⟩
    let e := Homeomorph.ofIsEmbedding ξ hξ.toIsEmbedding
    have hcomb : ∀ (t : I) (z : Set.range ξ),
        (1 - (t : ℝ)) • ((e.symm z).1 : Ee m) + (t : ℝ) • (d₀ : Ee m) ∈
          Metric.ball (d₀ : Ee m) r := fun t z =>
      (convex_ball (d₀ : Ee m) r) (e.symm z).2 hd₀r (by linarith [t.2.2]) t.2.1 (by ring)
    have hsym : ∀ z : Set.range ξ, ξ (e.symm z) = z.1 := fun z =>
      congrArg Subtype.val (e.apply_symm_apply z)
    let H : I × Set.range ξ → U := fun p => ⟨ξ ⟨_, hcomb p.1 p.2⟩, hliftU _⟩
    have hH : Continuous H := by
      refine Continuous.subtype_mk (hξ.continuous.comp (Continuous.subtype_mk ?_ _)) _
      have ht : Continuous fun p : I × Set.range ξ => ((p.1 : I) : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      exact ((continuous_const.sub ht).smul (continuous_subtype_val.comp
        (e.symm.continuous.comp continuous_snd))).add (ht.smul continuous_const)
    refine ⟨{ toFun := H
              continuous_toFun := hH
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · intro z
      refine Subtype.ext ?_
      change ξ _ = z.1
      rw [← hsym z]
      refine congrArg ξ (Subtype.ext ?_)
      change (1 - ((0 : I) : ℝ)) • ((e.symm z).1 : Ee m) + ((0 : I) : ℝ) • (d₀ : Ee m) = _
      rw [show ((0 : I) : ℝ) = 0 from rfl, sub_zero, one_smul, zero_smul, add_zero]
    · intro z
      refine Subtype.ext ?_
      change ξ _ = χ k d₀
      rw [← hxξ]
      refine congrArg ξ (Subtype.ext ?_)
      change (1 - ((1 : I) : ℝ)) • ((e.symm z).1 : Ee m) + ((1 : I) : ℝ) • (d₀ : Ee m) = _
      rw [show ((1 : I) : ℝ) = 1 from rfl, sub_self, zero_smul, one_smul, zero_add]
  · -- points of the old skeleton
    obtain ⟨V₀, hV₀, hy₀, hV₀U, u₀, hu₀⟩ := hlc y₀ (j ⁻¹' U) (hU.preimage j.continuous) hxU
    let W : κ → Set (Bm m) := fun k => {d | ∃ hd : (d : Ee m) ≠ 0,
      φ k ⟨‖(d : Ee m)‖⁻¹ • (d : Ee m), unit_mem hd⟩ ∈ V₀ ∧ ∀ s : I, χ k (ray d s) ∈ U}
    have hWo : ∀ k, IsOpen (W k) := by
      intro k
      let D0 : Set (Bm m) := {d | (d : Ee m) ≠ 0}
      have hD0 : IsOpen D0 := isOpen_ne.preimage continuous_subtype_val
      have hv : Continuous fun d : D0 => ((d.1 : Bm m) : Ee m) :=
        continuous_subtype_val.comp continuous_subtype_val
      have hu : Continuous fun d : D0 =>
          (⟨‖((d.1 : Bm m) : Ee m)‖⁻¹ • ((d.1 : Bm m) : Ee m), unit_mem d.2⟩ : Sm m) :=
        (((continuous_norm.comp hv).inv₀ fun d => norm_ne_zero_iff.2 d.2).smul hv).subtype_mk _
      have hr : Continuous fun p : D0 × I => ray p.1.1 p.2 := by
        refine continuous_iff_continuousAt.2 fun p => ?_
        have h2 : ContinuousAt (fun q : D0 × I => ((q.1.1 : Bm m), q.2)) p :=
          ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd).continuousAt
        exact ContinuousAt.comp (g := fun q : Bm m × I => ray q.1 q.2)
          (f := fun q : D0 × I => ((q.1.1 : Bm m), q.2)) (continuousAt_ray p.1.1 p.2 p.1.2) h2
      have hA : IsOpen {d : D0 | φ k ⟨‖((d.1 : Bm m) : Ee m)‖⁻¹ • ((d.1 : Bm m) : Ee m),
          unit_mem d.2⟩ ∈ V₀} := hV₀.preimage ((φ k).continuous.comp hu)
      have hB : IsOpen {d : D0 | ∀ s : I, χ k (ray d.1 s) ∈ U} := by
        have hC : IsClosed (Prod.fst '' {p : D0 × I | χ k (ray p.1.1 p.2) ∉ U}) :=
          isClosedMap_fst_of_compactSpace _
            (hU.preimage ((χ k).continuous.comp hr)).isClosed_compl
        have e1 : {d : D0 | ∀ s : I, χ k (ray d.1 s) ∈ U} =
            (Prod.fst '' {p : D0 × I | χ k (ray p.1.1 p.2) ∉ U})ᶜ := by
          ext d
          constructor
          · rintro h ⟨⟨d', s⟩, hs, rfl⟩
            exact hs (h s)
          · intro h s
            by_contra hs
            exact h ⟨(d, s), hs, rfl⟩
        rw [e1]
        exact hC.isOpen_compl
      have e2 : W k = Subtype.val '' ({d : D0 | φ k ⟨‖((d.1 : Bm m) : Ee m)‖⁻¹ •
          ((d.1 : Bm m) : Ee m), unit_mem d.2⟩ ∈ V₀} ∩ {d : D0 | ∀ s : I, χ k (ray d.1 s) ∈ U}) := by
        ext d
        constructor
        · rintro ⟨hd, hA', hB'⟩
          exact ⟨⟨d, hd⟩, ⟨hA', hB'⟩, rfl⟩
        · rintro ⟨d', ⟨hA', hB'⟩, rfl⟩
          exact ⟨d'.2, hA', hB'⟩
      rw [e2]
      exact hD0.isOpenMap_subtype_val _ (hA.inter hB)
    let V' : Set Y' := j '' V₀ ∪ ⋃ k, χ k '' W k
    -- boundary points of the collar lie over `V₀`
    have hWbdry : ∀ k d, d ∈ W k → ‖(d : Ee m)‖ = 1 → ∃ y ∈ V₀, χ k d = j y := by
      rintro k d ⟨hd, hA', -⟩ hd1
      refine ⟨_, hA', ?_⟩
      refine Eq.trans (congrArg (χ k) (Subtype.ext ?_)) (h1 k _)
      change (d : Ee m) = ‖(d : Ee m)‖⁻¹ • (d : Ee m)
      rw [hd1, inv_one, one_smul]
    have hbW : ∀ k d y, y ∈ V₀ → χ k d = j y → d ∈ W k := by
      intro k d y hy h
      have hd1 := hjc k d y h
      have hd0 : (d : Ee m) ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hd1
        exact zero_ne_one hd1
      refine ⟨hd0, ?_, fun s => ?_⟩
      · have h2 : χ k d = j (φ k ⟨‖(d : Ee m)‖⁻¹ • (d : Ee m), unit_mem hd0⟩) := by
          refine Eq.trans (congrArg (χ k) (Subtype.ext ?_)) (h1 k _)
          change (d : Ee m) = ‖(d : Ee m)‖⁻¹ • (d : Ee m)
          rw [hd1, inv_one, one_smul]
        rw [hj (h2.symm.trans h)]
        exact hy
      · rw [ray_of_norm_one d hd1, h]
        exact hV₀U hy
    have hΦl : ∀ y, j y ∈ V' ↔ y ∈ V₀ := by
      intro y
      constructor
      · rintro (⟨y', hy', h⟩ | h)
        · rwa [hj h] at hy'
        · obtain ⟨k, d, hd, h⟩ := Set.mem_iUnion.1 h
          obtain ⟨y', hy', h'⟩ := hWbdry k d hd (hjc k d y h)
          rwa [hj (h'.symm.trans h)] at hy'
      · exact fun hy => Or.inl ⟨y, hy, rfl⟩
    have hΦr : ∀ k d, χ k d ∈ V' ↔ d ∈ W k := by
      intro k d
      constructor
      · rintro (⟨y, hy, h⟩ | h)
        · exact hbW k d y hy h.symm
        · obtain ⟨k', d', hd', h⟩ := Set.mem_iUnion.1 h
          rcases (norm_Bm d).lt_or_eq with hd | hd
          · obtain ⟨hk, he⟩ := hcc k d k' d' hd h
            subst hk he
            exact hd'
          · obtain ⟨s, -, hs⟩ := hbdry k d hd
            have h2 := h.trans hs
            obtain ⟨y', hy', h'⟩ := hWbdry k' d' hd' (hjc k' d' _ h2)
            exact hbW k d y' hy' (h.symm.trans h')
      · exact fun hd => Or.inr (Set.mem_iUnion.2 ⟨k, d, hd, rfl⟩)
    have hV'o : IsOpen V' := by
      rw [← hΦq.isOpen_preimage]
      have e1 : Φ ⁻¹' V' = Sum.inl '' V₀ ∪
          ⋃ k, (fun d : Bm m => (Sum.inr ⟨k, d⟩ : Y ⊕ (Σ _ : κ, Bm m))) '' W k := by
        ext a
        rcases a with y | ⟨k, d⟩
        · constructor
          · exact fun h => Or.inl ⟨y, (hΦl y).1 h, rfl⟩
          · rintro (⟨y', hy', h⟩ | h)
            · cases h
              exact (hΦl y).2 hy'
            · obtain ⟨k, d, -, h⟩ := Set.mem_iUnion.1 h
              cases h
        · constructor
          · exact fun h => Or.inr (Set.mem_iUnion.2 ⟨k, d, (hΦr k d).1 h, rfl⟩)
          · rintro (⟨y', -, h⟩ | h)
            · cases h
            · obtain ⟨k', d', hd', h⟩ := Set.mem_iUnion.1 h
              cases h
              exact (hΦr _ _).2 hd'
      rw [e1]
      exact (Topology.IsOpenEmbedding.inl.isOpenMap _ hV₀).union
        (isOpen_iUnion fun k => (hinr k).isOpenMap _ (hWo k))
    let G : (Y ⊕ (Σ _ : κ, Bm m)) × I → Y' := fun p =>
      Sum.elim (fun y => j y) (fun q => χ q.1 (ray q.2 p.2)) p.1
    have hGU : ∀ a s, Φ a ∈ V' → G (a, s) ∈ U := by
      rintro (y | ⟨k, d⟩) s h
      · exact hV₀U ((hΦl y).1 h)
      · obtain ⟨-, -, hB'⟩ := (hΦr k d).1 h
        exact hB' s
    have hG0 : ∀ a, Φ a ∈ V' → G (a, 0) = Φ a := by
      rintro (y | ⟨k, d⟩) h
      · rfl
      · obtain ⟨hd, -, -⟩ := (hΦr k d).1 h
        exact congrArg (χ k) (ray_zero d hd)
    have hG1 : ∀ a, Φ a ∈ V' → G (a, 1) ∈ j '' V₀ := by
      rintro (y | ⟨k, d⟩) h
      · exact ⟨y, (hΦl y).1 h, rfl⟩
      · obtain ⟨hd, hA', -⟩ := (hΦr k d).1 h
        refine ⟨_, hA', ?_⟩
        change _ = χ k (ray d 1)
        rw [ray_one d hd, h1]
    have hGj : ∀ a s, (∃ y, j y = Φ a) → G (a, s) = Φ a := by
      rintro (y | ⟨k, d⟩) s ⟨y', hy'⟩
      · rfl
      · exact congrArg (χ k) (ray_of_norm_one d (hjc k d y' hy'.symm) s)
    have hGwd : ∀ a b s, Φ a = Φ b → G (a, s) = G (b, s) := by
      intro a b s hab
      by_cases hr : ∃ y, j y = Φ a
      · rw [hGj a s hr, hGj b s (hab ▸ hr), hab]
      · have : a = b := by
          rcases a with y | ⟨k, d⟩
          · exact absurd ⟨y, rfl⟩ hr
          · have hd : ‖(d : Ee m)‖ < 1 := by
              rcases (norm_Bm d).lt_or_eq with hd | hd
              · exact hd
              · obtain ⟨s', -, hs⟩ := hbdry k d hd
                exact absurd ⟨_, hs.symm⟩ hr
            rcases b with y' | ⟨k', d'⟩
            · exact absurd ⟨y', hab.symm⟩ hr
            · obtain ⟨hk, he⟩ := hcc k d k' d' hd hab.symm
              subst hk he
              rfl
        rw [this]
    have hGc : ∀ a s, Φ a ∈ V' → ContinuousAt G (a, s) := by
      rintro (y | ⟨k, d⟩) s h
      · have he : Topology.IsOpenEmbedding (Prod.map
            (Sum.inl : Y → Y ⊕ (Σ _ : κ, Bm m)) (id : I → I)) :=
          Topology.IsOpenEmbedding.inl.prodMap Topology.IsOpenEmbedding.id
        refine (he.continuousAt_iff (x := (y, s))).1 ?_
        exact (j.continuous.comp continuous_fst).continuousAt
      · obtain ⟨hd, -, -⟩ := (hΦr k d).1 h
        have he : Topology.IsOpenEmbedding (Prod.map
            (fun d : Bm m => (Sum.inr ⟨k, d⟩ : Y ⊕ (Σ _ : κ, Bm m))) (id : I → I)) :=
          (hinr k).prodMap Topology.IsOpenEmbedding.id
        refine (he.continuousAt_iff (x := (d, s))).1 ?_
        exact ContinuousAt.comp (g := χ k) (f := fun p : Bm m × I => ray p.1 p.2)
          (χ k).continuous.continuousAt (continuousAt_ray d s hd)
    let Φ' : Φ ⁻¹' V' → V' := V'.restrictPreimage Φ
    have hΦ's : Function.Surjective Φ' := by
      rintro ⟨z, hz⟩
      obtain ⟨a, ha⟩ := hΦs z
      exact ⟨⟨a, by rw [Set.mem_preimage, ha]; exact hz⟩, Subtype.ext ha⟩
    have hΦ'p : IsProperMap Φ' := by
      refine isProperMap_iff_isClosedMap_and_compact_fibers.2
        ⟨hΦc.restrictPreimage, hΦp.isClosedMap.restrictPreimage V', fun z => ?_⟩
      have hfib : IsCompact (Φ ⁻¹' {z.1}) := (isClosed_singleton.preimage hΦc).isCompact
      have e1 : Φ' ⁻¹' {z} = (Subtype.val : Φ ⁻¹' V' → _) ⁻¹' (Φ ⁻¹' {z.1}) := by
        ext a
        exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
      rw [e1, Topology.IsEmbedding.subtypeVal.isCompact_iff, Set.image_preimage_eq_of_subset]
      · exact hfib
      · intro a ha
        refine ⟨⟨a, ?_⟩, rfl⟩
        rw [Set.mem_preimage, ha]
        exact z.2
    have hqp : IsProperMap (Prod.map Φ' (id : I → I)) := hΦ'p.prodMap isProperMap_id
    have hqs : Function.Surjective (Prod.map Φ' (id : I → I)) :=
      hΦ's.prodMap Function.surjective_id
    have hqq : Topology.IsQuotientMap (Prod.map Φ' (id : I → I)) :=
      hqp.isClosedMap.isQuotientMap hqp.continuous hqs
    choose sec hsec using hΦ's
    have hsecΦ : ∀ z : V', Φ (sec z).1 = z.1 := fun z => congrArg Subtype.val (hsec z)
    have hsecV : ∀ z : V', Φ (sec z).1 ∈ V' := fun z => (sec z).2
    let R : V' × I → U := fun p => ⟨G ((sec p.1).1, p.2), hGU _ _ (hsecV p.1)⟩
    have hR : Continuous R := by
      rw [hqq.continuous_iff]
      have e1 : R ∘ Prod.map Φ' id = fun p : (Φ ⁻¹' V') × I =>
          (⟨G (p.1.1, p.2), hGU _ _ p.1.2⟩ : U) := by
        funext p
        refine Subtype.ext (hGwd _ _ _ ?_)
        exact hsecΦ (Φ' p.1)
      rw [e1]
      refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun p => ?_) _
      have h2 : ContinuousAt (fun p : (Φ ⁻¹' V') × I => (p.1.1, p.2)) p :=
        ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd).continuousAt
      exact ContinuousAt.comp (g := G) (f := fun p : (Φ ⁻¹' V') × I => (p.1.1, p.2))
        (hGc p.1.1 p.2 p.1.2) h2
    have hV'U : V' ⊆ U := by
      intro z hz
      have h2 := hGU (sec ⟨z, hz⟩).1 0 (hsecV ⟨z, hz⟩)
      rwa [hG0 _ (hsecV ⟨z, hz⟩), hsecΦ] at h2
    have hy₀U : j y₀ ∈ U := hxU
    refine ⟨V', hV'o, (hΦl y₀).2 hy₀, hV'U, ⟨j u₀.1, u₀.2⟩, ?_⟩
    have hjemb : Topology.IsEmbedding j := (j.continuous.isClosedEmbedding hj).toIsEmbedding
    let ej := Homeomorph.ofIsEmbedding j hjemb
    have hR1 : ∀ z : V', (R (z, 1)).1 ∈ j '' V₀ := fun z => hG1 _ (hsecV z)
    have hR1r : ∀ z : V', (R (z, 1)).1 ∈ Set.range j := fun z => by
      obtain ⟨y, -, hy⟩ := hR1 z
      exact ⟨y, hy⟩
    have hrj : ∀ z : V', j (ej.symm ⟨_, hR1r z⟩) = (R (z, 1)).1 := fun z =>
      congrArg Subtype.val (ej.apply_symm_apply ⟨_, hR1r z⟩)
    have hrV : ∀ z : V', ej.symm ⟨_, hR1r z⟩ ∈ V₀ := fun z => by
      obtain ⟨y, hy, he⟩ := hR1 z
      rwa [hj ((hrj z).trans he.symm)]
    let rr : C(V', V₀) := ⟨fun z => ⟨ej.symm ⟨_, hR1r z⟩, hrV z⟩,
      Continuous.subtype_mk (ej.symm.continuous.comp (Continuous.subtype_mk
        (continuous_subtype_val.comp (hR.comp
          (continuous_id.prod_mk continuous_const))) _)) _⟩
    let jU : C(j ⁻¹' U, U) := ⟨fun y => ⟨j y.1, y.2⟩,
      (j.continuous.comp continuous_subtype_val).subtype_mk _⟩
    let f1 : C(V', U) := ⟨fun z => R (z, 1), hR.comp (continuous_id.prod_mk continuous_const)⟩
    have step1 : ContinuousMap.Homotopic
        (⟨Set.inclusion hV'U, continuous_inclusion hV'U⟩ : C(V', U)) f1 := by
      refine ⟨{ toFun := fun p => R (p.2, p.1)
                continuous_toFun := hR.comp (continuous_snd.prod_mk continuous_fst)
                map_zero_left := fun z => ?_
                map_one_left := fun z => rfl }⟩
      refine Subtype.ext ?_
      change G ((sec z).1, 0) = z.1
      rw [hG0 _ (hsecV z), hsecΦ]
    have step2 : f1 = jU.comp ((⟨Set.inclusion hV₀U, continuous_inclusion hV₀U⟩ :
        C(V₀, j ⁻¹' U)).comp rr) := by
      ext z
      exact (hrj z).symm
    have step3 := ((ContinuousMap.Homotopic.refl rr).hcomp hu₀).hcomp
      (ContinuousMap.Homotopic.refl jU)
    refine step1.trans ?_
    rw [step2]
    exact step3

end Attach

/-! ### The induction over the skeleta -/

theorem good_succ (K : CWComplex.{0}) (n : ℕ) [Finite (K.attachCells n).cells]
    (h : Good (K.sk n)) : Good (K.sk (n+1)) := by
  let c := K.attachCells n
  let f : (∐ fun _ : c.cells => TopCat.sphere.{0} ((n : ℤ) - 1)) ⟶ K.sk n :=
    Limits.Sigma.desc c.attachMaps
  let g : (∐ fun _ : c.cells => TopCat.sphere.{0} ((n : ℤ) - 1)) ⟶
      ∐ fun _ : c.cells => TopCat.disk.{0} ((n : ℤ) - 1 + 1) :=
    Limits.Sigma.map fun _ => RelativeCWComplex.sphereInclusion.{0} ((n : ℤ) - 1)
  let e : K.sk (n+1) ≅ pushout f g := c.iso_pushout
  let m : ℕ := ((n : ℤ) - 1 + 1).toNat
  let upB : C(Bm m, TopCat.disk.{0} ((n : ℤ) - 1 + 1)) := ⟨fun d => ULift.up d, continuous_uLift_up⟩
  let downB : C(TopCat.disk.{0} ((n : ℤ) - 1 + 1), Bm m) := ⟨fun d => ULift.down d,
    continuous_uLift_down⟩
  let upS : C(Sm m, TopCat.sphere.{0} ((n : ℤ) - 1)) := ⟨fun d => ULift.up d, continuous_uLift_up⟩
  let j : C(K.sk n, K.sk (n+1)) := pushout.inl f g ≫ e.inv
  let χ : c.cells → C(Bm m, K.sk (n+1)) := fun k =>
    ((Limits.Sigma.ι (fun _ : c.cells => TopCat.disk.{0} ((n : ℤ) - 1 + 1)) k ≫
      pushout.inr f g ≫ e.inv : TopCat.disk.{0} ((n : ℤ) - 1 + 1) ⟶ K.sk (n+1)) :
      C(TopCat.disk.{0} ((n : ℤ) - 1 + 1), K.sk (n+1))).comp upB
  let φ : c.cells → C(Sm m, K.sk n) := fun k =>
    (c.attachMaps k : C(TopCat.sphere.{0} ((n : ℤ) - 1), K.sk n)).comp upS
  refine good_attach j χ φ (fun k s => ?_) (fun z => ?_) (fun g₀ h₀ hh => ?_) h
  · have h1 : c.attachMaps k ≫ pushout.inl f g =
        RelativeCWComplex.sphereInclusion.{0} ((n : ℤ) - 1) ≫
          Limits.Sigma.ι (fun _ : c.cells => TopCat.disk.{0} ((n : ℤ) - 1 + 1)) k ≫
          pushout.inr f g := by
      have h2 : Limits.Sigma.ι (fun _ : c.cells => TopCat.sphere.{0} ((n : ℤ) - 1)) k ≫
          f ≫ pushout.inl f g =
          Limits.Sigma.ι (fun _ : c.cells => TopCat.sphere.{0} ((n : ℤ) - 1)) k ≫
          g ≫ pushout.inr f g := congrArg _ pushout.condition
      have hm : Limits.Sigma.ι (fun _ : c.cells => TopCat.sphere.{0} ((n : ℤ) - 1)) k ≫ g =
          RelativeCWComplex.sphereInclusion.{0} ((n : ℤ) - 1) ≫
            Limits.Sigma.ι (fun _ : c.cells => TopCat.disk.{0} ((n : ℤ) - 1 + 1)) k :=
        Limits.ι_colimMap _ _
      have hd : Limits.Sigma.ι (fun _ : c.cells => TopCat.sphere.{0} ((n : ℤ) - 1)) k ≫ f =
          c.attachMaps k := Limits.Sigma.ι_desc _ _
      rw [← Category.assoc, ← Category.assoc, hm, hd, Category.assoc] at h2
      exact h2
    have h3 := congrArg (fun q : TopCat.sphere.{0} ((n : ℤ) - 1) ⟶ pushout f g =>
      e.inv ((q : C(_, _)) (upS s))) h1
    exact h3.symm
  · obtain ⟨i, w, hw⟩ := Concrete.colimit_exists_rep (span f g) (e.hom z)
    have hz : z = e.inv (e.hom z) :=
      (congrArg (fun q : K.sk (n+1) ⟶ K.sk (n+1) => (q : C(_, _)) z) e.hom_inv_id).symm
    rcases i with _ | _ | _
    · refine Or.inl ⟨f w, ?_⟩
      rw [hz, ← hw, ← colimit.w (span f g) WalkingSpan.Hom.fst]
      rfl
    · refine Or.inl ⟨w, ?_⟩
      rw [hz, ← hw]
      rfl
    · obtain ⟨⟨k⟩, v, hv⟩ := Concrete.colimit_exists_rep
        (Discrete.functor fun _ : c.cells => TopCat.disk.{0} ((n : ℤ) - 1 + 1)) w
      refine Or.inr ⟨k, downB v, ?_⟩
      rw [hz, ← hw, ← hv]
      rfl
  · let G₁ : (∐ fun _ : c.cells => TopCat.disk.{0} ((n : ℤ) - 1 + 1)) ⟶ TopCat.of ℝ :=
      Limits.Sigma.desc fun k => ((h₀ k).comp downB : C(TopCat.disk.{0} ((n : ℤ) - 1 + 1), ℝ))
    have hcomm : f ≫ (g₀ : K.sk n ⟶ TopCat.of ℝ) = g ≫ G₁ := by
      refine Limits.Sigma.hom_ext _ _ (fun k => ?_)
      have hm : Limits.Sigma.ι (fun _ : c.cells => TopCat.sphere.{0} ((n : ℤ) - 1)) k ≫ g =
          RelativeCWComplex.sphereInclusion.{0} ((n : ℤ) - 1) ≫
            Limits.Sigma.ι (fun _ : c.cells => TopCat.disk.{0} ((n : ℤ) - 1 + 1)) k :=
        Limits.ι_colimMap _ _
      have hd : Limits.Sigma.ι (fun _ : c.cells => TopCat.sphere.{0} ((n : ℤ) - 1)) k ≫ f =
          c.attachMaps k := Limits.Sigma.ι_desc _ _
      have hG : Limits.Sigma.ι (fun _ : c.cells => TopCat.disk.{0} ((n : ℤ) - 1 + 1)) k ≫ G₁ =
          ((h₀ k).comp downB : C(TopCat.disk.{0} ((n : ℤ) - 1 + 1), ℝ)) :=
        Limits.Sigma.ι_desc _ _
      rw [← Category.assoc, ← Category.assoc, hm, hd, Category.assoc, hG]
      refine ContinuousMap.ext fun s => ?_
      exact (hh k (ULift.down s)).symm
    let G : K.sk (n+1) ⟶ TopCat.of ℝ := e.hom ≫ pushout.desc (g₀ : K.sk n ⟶ TopCat.of ℝ) G₁ hcomm
    have hj : (j : K.sk n ⟶ K.sk (n+1)) ≫ G = (g₀ : K.sk n ⟶ TopCat.of ℝ) := by
      change (pushout.inl f g ≫ e.inv) ≫ e.hom ≫ pushout.desc _ _ _ = _
      rw [Category.assoc, e.inv_hom_id_assoc, pushout.inl_desc]
    have hc : ∀ k, (Limits.Sigma.ι (fun _ : c.cells => TopCat.disk.{0} ((n : ℤ) - 1 + 1)) k ≫
        pushout.inr f g ≫ e.inv) ≫ G =
        ((h₀ k).comp downB : C(TopCat.disk.{0} ((n : ℤ) - 1 + 1), ℝ)) := by
      intro k
      simp only [G, Category.assoc, e.inv_hom_id_assoc, pushout.inr_desc, G₁, Limits.Sigma.ι_desc]
    refine ⟨G, fun y => ?_, fun k d => ?_⟩
    · exact congrArg (fun q : K.sk n ⟶ TopCat.of ℝ => (q : C(_, _)) y) hj
    · exact congrArg (fun q : TopCat.disk.{0} ((n : ℤ) - 1 + 1) ⟶ TopCat.of ℝ =>
        (q : C(_, _)) (upB d)) (hc k)

theorem good_sk (K : CWComplex.{0}) :
    ∀ n, (∀ i < n, Finite (K.attachCells i).cells) → Good (K.sk n)
  | 0, _ => by
    haveI : IsEmpty (K.sk 0) := K.isEmpty_sk_zero
    exact good_of_isEmpty _
  | n+1, h => by
    haveI := h n (Nat.lt_succ_self n)
    exact good_succ K n (good_sk K n fun i hi => h i (Nat.lt_succ_of_lt hi))

theorem good_of_isFiniteCWComplex {X : Type} [TopologicalSpace X] (h : IsFiniteCWComplex X) :
    Good X := by
  obtain ⟨K, n₀, ⟨e⟩, hfin, -⟩ := h
  exact Good.of_homeomorph e (good_sk K n₀ hfin)

/-- A finite CW complex is compact, metrizable and locally contractible. -/
theorem topology_of_isFiniteCWComplex {X : Type} [TopologicalSpace X] (h : IsFiniteCWComplex X) :
    CompactSpace X ∧ MetrizableSpace X ∧ LC X := by
  obtain ⟨hc, ⟨ι, hι, F, hF⟩, hlc⟩ := good_of_isFiniteCWComplex h
  haveI := hc
  have hemb : Topology.IsEmbedding F := (F.continuous.isClosedEmbedding hF).toIsEmbedding
  exact ⟨hc, hemb.metrizableSpace, hlc⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.FiniteCW
end
