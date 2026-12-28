import ImplicitAtlas.Specs.Full.EL.FloerHomotopy
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.Map

/-!
# Relative homotopy class of the preglued cylinder map

Proves `floerRelativeClass (preglueMap P L hL) = composeFloerClass (floerRelativeClass m₁.stage.map)
(floerRelativeClass m₂.stage.map)` by:
1. pinching `preglueMap P L hL` to `q.loop` at `s = 0` inside the convex tube ball `closedBall 0 (P.ρ / 2)`;
2. splitting the pinched path at `x = 1/2` into `γ₂.trans γ₁`;
3. comparing `γ₁` and `γ₂` with piecewise-linear reparametrizations of the shifted cylinders
   `u₁(t, s - L)` and `u₂(t, s + L)` inside `A`;
4. deforming the shifts `±L` to `0` continuously in the compactified axial coordinate.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue

open Filter Topology Set Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL

section HomotopyHelpers

/-- Any endpoint-preserving continuous reparametrization of a path is homotopic to it. -/
private def path_homotopy_reparam {X : Type*} [TopologicalSpace X] {x y : X}
    (γ : Path x y) (α : C(unitInterval, unitInterval)) (h0 : α 0 = 0) (h1 : α 1 = 1) :
    Path.Homotopy
      ({ toFun := fun s => γ (α s)
         continuous_toFun := γ.continuous.comp α.continuous
         source' := by simp [h0]
         target' := by simp [h1] } : Path x y) γ :=
  let blend : unitInterval × unitInterval → unitInterval := fun p =>
    ⟨(1 - (p.1 : ℝ)) * (α p.2 : ℝ) + (p.1 : ℝ) * (p.2 : ℝ),
      ⟨by nlinarith [p.1.2.1, p.1.2.2, p.2.2.1, (α p.2).2.1],
       by nlinarith [p.1.2.1, p.1.2.2, p.2.2.2, (α p.2).2.2]⟩⟩
  have hblend_cont : Continuous blend :=
    Continuous.subtype_mk
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp (α.continuous.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd))) _
  { toFun := fun p => γ (blend p)
    continuous_toFun := γ.continuous.comp hblend_cont
    map_zero_left := fun s => by
      change γ (blend (0, s)) = γ (α s)
      have : blend (0, s) = α s := Subtype.ext (by simp [blend])
      rw [this]
    map_one_left := fun s => by
      change γ (blend (1, s)) = γ s
      have : blend (1, s) = s := Subtype.ext (by simp [blend])
      rw [this]
    prop' := fun τ s hs => by
      rcases hs with rfl | rfl
      · change γ (blend (τ, 0)) = γ (α 0)
        have : blend (τ, 0) = 0 := Subtype.ext (by simp [blend, h0])
        rw [this, h0]
      · change γ (blend (τ, 1)) = γ (α 1)
        have : blend (τ, 1) = 1 := Subtype.ext (by simp [blend, h1])
        rw [this, h1] }

/-- Continuous axial shift in the compactified coordinate `ρ ∈ [-1, 1]`. -/
private def shiftCompactCoord (d ρ : ℝ) : ℝ :=
  if ρ ≤ -1 then -1 else if 1 ≤ ρ then 1 else floerCylSection (ρ / (1 - ρ ^ 2) + d)

private theorem shiftCompactCoord_mem_Icc (d ρ : ℝ) :
    shiftCompactCoord d ρ ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold shiftCompactCoord
  split_ifs
  · exact ⟨le_rfl, by norm_num⟩
  · exact ⟨by norm_num, le_rfl⟩
  · exact ⟨(floerCylSection_mem _).1.le, (floerCylSection_mem _).2.le⟩

private theorem continuous_shiftCompactCoord :
    Continuous (fun p : ℝ × ℝ => shiftCompactCoord p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨d₀, ρ₀⟩
  by_cases hlt1 : ρ₀ < -1
  · have hopen : IsOpen {p : ℝ × ℝ | p.2 < -1} := isOpen_lt continuous_snd continuous_const
    have hev : (fun p : ℝ × ℝ => shiftCompactCoord p.1 p.2) =ᶠ[𝓝 (d₀, ρ₀)] fun _ => (-1 : ℝ) := by
      filter_upwards [hopen.mem_nhds hlt1] with p hp
      simp [shiftCompactCoord, hp.le]
    exact (continuousAt_const).congr hev.symm
  · by_cases hgt1 : 1 < ρ₀
    · have hopen : IsOpen {p : ℝ × ℝ | 1 < p.2} := isOpen_lt continuous_const continuous_snd
      have hev : (fun p : ℝ × ℝ => shiftCompactCoord p.1 p.2) =ᶠ[𝓝 (d₀, ρ₀)] fun _ => (1 : ℝ) := by
        filter_upwards [hopen.mem_nhds hgt1] with p hp
        simp [shiftCompactCoord, show ¬ (p.2 ≤ -1) by linarith, hp.le]
      exact (continuousAt_const).congr hev.symm
    · by_cases hm : ρ₀ = -1
      · subst hm
        rw [Metric.continuousAt_iff]
        intro ε hε
        have htend := Filter.eventually_atBot.1 (Metric.tendsto_nhds.1 tendsto_floerCylSection_atBot ε hε)
        obtain ⟨B, hB⟩ := htend
        let M : ℝ := max (|B| + |d₀| + 2) 2
        let δ₁ : ℝ := min (1 / 2) (1 / (4 * M))
        have hδ₁ : 0 < δ₁ := lt_min (by norm_num) (by positivity)
        refine ⟨δ₁, hδ₁, fun p hp => ?_⟩
        rw [Prod.dist_eq, max_lt_iff] at hp
        have hd : |p.1 - d₀| < 1 / 2 := (hp.1.trans_le (min_le_left _ _))
        have hρ : |p.2 - (-1)| < δ₁ := hp.2
        have hm0 : shiftCompactCoord (d₀, (-1 : ℝ)).1 (d₀, (-1 : ℝ)).2 = -1 := by
          simp [shiftCompactCoord]
        rw [hm0]
        unfold shiftCompactCoord
        by_cases hle : p.2 ≤ -1
        · rw [if_pos hle, dist_self]; exact hε
        · have hge : ¬ (1 ≤ p.2) := by
            have := (abs_lt.1 (hρ.trans_le (min_le_left _ _))).2; linarith
          rw [if_neg hle, if_neg hge]
          have hp2_gt : -1 < p.2 := not_le.1 hle
          have hp2_lt : p.2 < -1 / 2 := by
            have := (abs_lt.1 (hρ.trans_le (min_le_left _ _))).2; linarith
          have hden_pos : 0 < 1 - p.2 ^ 2 := by nlinarith
          have hden_le : 1 - p.2 ^ 2 < 2 * δ₁ := by
            have h1 : 1 + p.2 < δ₁ := by
              have := (abs_lt.1 hρ).2; linarith
            have h2 : 1 - p.2 < 2 := by linarith
            nlinarith
          have hdiv : p.2 / (1 - p.2 ^ 2) ≤ -M := by
            rw [div_le_iff₀ hden_pos]
            have hδM : δ₁ ≤ 1 / (4 * M) := min_le_right _ _
            have hMpos : 0 < M := by dsimp [M]; positivity
            have h2δM : 2 * δ₁ * M ≤ 1 / 2 := by
              have := mul_le_mul_of_nonneg_right hδM (show (0 : ℝ) ≤ 2 * M by positivity)
              calc 2 * δ₁ * M = δ₁ * (2 * M) := by ring
                _ ≤ (1 / (4 * M)) * (2 * M) := this
                _ = 1 / 2 := by field_simp [hMpos.ne']; ring
            nlinarith
          have harg : p.2 / (1 - p.2 ^ 2) + p.1 ≤ B := by
            have h1 : p.1 < d₀ + 1 / 2 := by linarith [(abs_lt.1 hd).2]
            have h2 : |B| + |d₀| + 2 ≤ M := le_max_left _ _
            linarith [le_abs_self B, neg_abs_le B, le_abs_self d₀, neg_abs_le d₀]
          exact hB _ harg
      · by_cases hp1 : ρ₀ = 1
        · subst hp1
          rw [Metric.continuousAt_iff]
          intro ε hε
          have htend := Filter.eventually_atTop.1 (Metric.tendsto_nhds.1 tendsto_floerCylSection_atTop ε hε)
          obtain ⟨B, hB⟩ := htend
          let M : ℝ := max (|B| + |d₀| + 2) 2
          let δ₁ : ℝ := min (1 / 2) (1 / (4 * M))
          have hδ₁ : 0 < δ₁ := lt_min (by norm_num) (by positivity)
          refine ⟨δ₁, hδ₁, fun p hp => ?_⟩
          rw [Prod.dist_eq, max_lt_iff] at hp
          have hd : |p.1 - d₀| < 1 / 2 := (hp.1.trans_le (min_le_left _ _))
          have hρ : |p.2 - 1| < δ₁ := hp.2
          have hp0 : shiftCompactCoord (d₀, (1 : ℝ)).1 (d₀, (1 : ℝ)).2 = 1 := by
            simp [shiftCompactCoord]
          rw [hp0]
          unfold shiftCompactCoord
          have hnot_neg : ¬ (p.2 ≤ -1) := by
            have := (abs_lt.1 (hρ.trans_le (min_le_left _ _))).1; linarith
          rw [if_neg hnot_neg]
          by_cases hge : 1 ≤ p.2
          · rw [if_pos hge, dist_self]; exact hε
          · rw [if_neg hge]
            have hp2_lt : p.2 < 1 := not_le.1 hge
            have hp2_gt : 1 / 2 < p.2 := by
              have := (abs_lt.1 (hρ.trans_le (min_le_left _ _))).1; linarith
            have hden_pos : 0 < 1 - p.2 ^ 2 := by nlinarith
            have hden_le : 1 - p.2 ^ 2 < 2 * δ₁ := by
              have h1 : 1 - p.2 < δ₁ := by
                have := (abs_lt.1 hρ).1; linarith
              have h2 : 1 + p.2 < 2 := by linarith
              nlinarith
            have hdiv : M ≤ p.2 / (1 - p.2 ^ 2) := by
              rw [le_div_iff₀ hden_pos]
              have hδM : δ₁ ≤ 1 / (4 * M) := min_le_right _ _
              have hMpos : 0 < M := by dsimp [M]; positivity
              have h2δM : 2 * δ₁ * M ≤ 1 / 2 := by
                have := mul_le_mul_of_nonneg_right hδM (show (0 : ℝ) ≤ 2 * M by positivity)
                calc 2 * δ₁ * M = δ₁ * (2 * M) := by ring
                  _ ≤ (1 / (4 * M)) * (2 * M) := this
                  _ = 1 / 2 := by field_simp [hMpos.ne']; ring
              nlinarith
            have harg : B ≤ p.2 / (1 - p.2 ^ 2) + p.1 := by
              have h1 : d₀ - 1 / 2 < p.1 := by linarith [(abs_lt.1 hd).1]
              have h2 : |B| + |d₀| + 2 ≤ M := le_max_left _ _
              linarith [le_abs_self B, neg_abs_le B, le_abs_self d₀, neg_abs_le d₀]
            exact hB _ harg
        · -- Interior `-1 < ρ₀ < 1`
          have h1 : -1 < ρ₀ := lt_of_le_of_ne (not_lt.1 hlt1) (Ne.symm hm)
          have h2 : ρ₀ < 1 := lt_of_le_of_ne (not_lt.1 hgt1) hp1
          have hopen : IsOpen {p : ℝ × ℝ | -1 < p.2 ∧ p.2 < 1} :=
            (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
          have hev : (fun p : ℝ × ℝ => shiftCompactCoord p.1 p.2) =ᶠ[𝓝 (d₀, ρ₀)]
              fun p => floerCylSection (p.2 / (1 - p.2 ^ 2) + p.1) := by
            filter_upwards [hopen.mem_nhds ⟨h1, h2⟩] with p hp
            simp [shiftCompactCoord, not_le.2 hp.1, not_le.2 hp.2]
          rw [continuousAt_congr hev]
          have hden : (1 : ℝ) - ρ₀ ^ 2 ≠ 0 := by nlinarith
          exact continuous_floerCylSection.continuousAt.comp
            ((continuousAt_snd.div (continuousAt_const.sub (continuousAt_snd.pow 2)) hden).add continuousAt_fst)

/-- Translating a `FloerCylinderMap` axially by `c : ℝ`. -/
private def shiftCylinderMap {T : FloerTarget} {a b : FloerEnd T}
    (u : FloerCylinderMap T a b) (c : ℝ) : FloerCylinderMap T a b where
  u := ⟨fun z => u.u (z.1, z.2 + c),
    u.u.continuous.comp (continuous_fst.prod_mk (continuous_snd.add continuous_const))⟩
  negative := fun W hW hWdiag =>
    (Filter.tendsto_atBot_add_const_right atBot c tendsto_id).eventually (u.negative W hW hWdiag)
  positive := fun W hW hWdiag =>
    (Filter.tendsto_atTop_add_const_right atTop c tendsto_id).eventually (u.positive W hW hWdiag)

private theorem shiftCylinderMap_compactify {T : FloerTarget} {a b : FloerEnd T}
    (u : FloerCylinderMap T a b) (c : ℝ) (t : FloerTime) (ρ : ℝ) :
    (shiftCylinderMap u c).compactify (t, ρ) = u.compactify (t, shiftCompactCoord c ρ) := by
  dsimp only [FloerCylinderMap.compactify, shiftCompactCoord]
  by_cases h1 : ρ ≤ -1
  · simp [h1]
  · by_cases h2 : 1 ≤ ρ
    · have h1n : ¬ ((1 : ℝ) ≤ -1) := by norm_num
      simp [h1, h2, h1n]
    · have hm := floerCylSection_mem (ρ / (1 - ρ ^ 2) + c)
      simp only [h1, h2, not_le.2 hm.1, not_le.2 hm.2, if_false, floerCylSection_cyl]
      rfl

/-- Axially shifting a `FloerCylinderMap` preserves its relative homotopy class. -/
private def shiftCylinderMap_homotopy {T : FloerTarget} {a b : FloerEnd T}
    (u : FloerCylinderMap T a b) (c : ℝ) :
    (shiftCylinderMap u c).toLoopSpacePath.Homotopy u.toLoopSpacePath :=
  let H_map : C((unitInterval × unitInterval) × FloerTime, T.M) :=
    ⟨fun z => u.compactify (z.2, shiftCompactCoord ((1 - (z.1.1 : ℝ)) * c) (2 * (z.1.2 : ℝ) - 1)),
      u.continuous_compactify.comp (continuous_snd.prod_mk (continuous_shiftCompactCoord.comp
        (((continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).mul
          continuous_const).prod_mk
          ((continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).sub
            continuous_const))))⟩
  { toContinuousMap := ContinuousMap.curry H_map
    map_zero_left := fun s => ContinuousMap.ext fun t => by
      change u.compactify (t, shiftCompactCoord ((1 - 0) * c) (2 * (s : ℝ) - 1)) = _
      rw [sub_zero, one_mul, ← shiftCylinderMap_compactify]
      rfl
    map_one_left := fun s => ContinuousMap.ext fun t => by
      change u.compactify (t, shiftCompactCoord ((1 - 1) * c) (2 * (s : ℝ) - 1)) = _
      rw [sub_self, zero_mul, ← shiftCylinderMap_compactify]
      have h0 : shiftCylinderMap u 0 = u := by
        cases u
        simp only [shiftCylinderMap]
        congr 1
        ext z
        simp
      rw [h0]; rfl
    prop' := fun τ s hs => by
      rcases hs with rfl | rfl
      · refine ContinuousMap.ext fun t => ?_
        change u.compactify (t, shiftCompactCoord ((1 - (τ : ℝ)) * c) (2 * 0 - 1)) =
          (shiftCylinderMap u c).toLoopSpacePath 0 t
        rw [(shiftCylinderMap u c).toLoopSpacePath.source]
        have he : (2 : ℝ) * 0 - 1 = -1 := by norm_num
        rw [he]; simp [shiftCompactCoord, FloerCylinderMap.compactify]; rfl
      · refine ContinuousMap.ext fun t => ?_
        change u.compactify (t, shiftCompactCoord ((1 - (τ : ℝ)) * c) (2 * 1 - 1)) =
          (shiftCylinderMap u c).toLoopSpacePath 1 t
        rw [(shiftCylinderMap u c).toLoopSpacePath.target]
        have he : (2 : ℝ) * 1 - 1 = 1 := by norm_num
        have h1n : ¬ ((1 : ℝ) ≤ -1) := by norm_num
        rw [he]; simp [shiftCompactCoord, FloerCylinderMap.compactify, h1n]; rfl }

/-- Straight-line homotopy in a `FloerTube` on a closed interval `[a, b] ⊆ [0, 1]` between two
paths that agree outside `(a, b)` and lie inside a convex ball of `A.dom` on `[a, b]`. -/
private def path_homotopy_in_tube {T : FloerTarget} {o : FloerEnd T} (A : FloerTube o)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_dom : ∀ t v, ‖v‖ ≤ ρ → v ∈ A.dom t)
    {e₁ e₂ : FloerEnd T} (γ₁ γ₂ : Path e₁.toLoopSpacePoint e₂.toLoopSpacePoint) (a b : ℝ)
    (hout : ∀ s : unitInterval, (s : ℝ) ≤ a ∨ b ≤ (s : ℝ) → γ₁ s = γ₂ s)
    (hin : ∀ s : unitInterval, a ≤ (s : ℝ) ∧ (s : ℝ) ≤ b → ∀ t : FloerTime,
      γ₁ s t ∈ A.image t ∧ γ₂ s t ∈ A.image t ∧
      ‖A.log t (γ₁ s t)‖ ≤ ρ / 2 ∧ ‖A.log t (γ₂ s t)‖ ≤ ρ / 2) :
    γ₁.Homotopy γ₂ := by
  let Hfun : (unitInterval × unitInterval) × FloerTime → T.M := fun z =>
    if a ≤ (z.1.2 : ℝ) ∧ (z.1.2 : ℝ) ≤ b then
      A.exp z.2 ((1 - (z.1.1 : ℝ)) • A.log z.2 (γ₁ z.1.2 z.2) +
        (z.1.1 : ℝ) • A.log z.2 (γ₂ z.1.2 z.2))
    else γ₁ z.1.2 z.2
  have hdom_in : ∀ (τ s : unitInterval) (t : FloerTime),
      a ≤ (s : ℝ) ∧ (s : ℝ) ≤ b →
      (1 - (τ : ℝ)) • A.log t (γ₁ s t) + (τ : ℝ) • A.log t (γ₂ s t) ∈ A.dom t := by
    intro τ s t hs
    obtain ⟨_, _, h1, h2⟩ := hin s hs t
    apply hρ_dom
    have h0 : 0 ≤ (τ : ℝ) := τ.2.1
    have h1sub : 0 ≤ 1 - (τ : ℝ) := by linarith [τ.2.2]
    calc ‖(1 - (τ : ℝ)) • A.log t (γ₁ s t) + (τ : ℝ) • A.log t (γ₂ s t)‖
        ≤ ‖(1 - (τ : ℝ)) • A.log t (γ₁ s t)‖ + ‖(τ : ℝ) • A.log t (γ₂ s t)‖ := norm_add_le _ _
      _ = (1 - (τ : ℝ)) * ‖A.log t (γ₁ s t)‖ + (τ : ℝ) * ‖A.log t (γ₂ s t)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1sub, Real.norm_of_nonneg h0]
      _ ≤ (1 - (τ : ℝ)) * (ρ / 2) + (τ : ℝ) * (ρ / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 h1sub) (mul_le_mul_of_nonneg_left h2 h0)
      _ = ρ / 2 := by ring
      _ ≤ ρ := by linarith
  have hH_cont : Continuous Hfun := by
    let q : (unitInterval × unitInterval) × ℝ → (unitInterval × unitInterval) × FloerTime :=
      fun z => (z.1, (z.2 : FloerTime))
    have hid_oq : IsOpenQuotientMap (id : unitInterval × unitInterval → unitInterval × unitInterval) :=
      ⟨Function.surjective_id, continuous_id, IsOpenMap.id⟩
    have hq : Topology.IsQuotientMap q :=
      (hid_oq.prodMap QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap
    rw [hq.continuous_iff]
    let K₁ : Set ((unitInterval × unitInterval) × ℝ) := {z | (z.1.2 : ℝ) ≤ a}
    let K₂ : Set ((unitInterval × unitInterval) × ℝ) := {z | a ≤ (z.1.2 : ℝ) ∧ (z.1.2 : ℝ) ≤ b}
    let K₃ : Set ((unitInterval × unitInterval) × ℝ) := {z | b ≤ (z.1.2 : ℝ)}
    have hK₁ : IsClosed K₁ := isClosed_le (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)) continuous_const
    have hK₂ : IsClosed K₂ := (isClosed_le continuous_const (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).inter
      (isClosed_le (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)) continuous_const)
    have hK₃ : IsClosed K₃ := isClosed_le continuous_const (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
    have heval_path : ∀ γ : Path e₁.toLoopSpacePoint e₂.toLoopSpacePoint,
        Continuous (fun z : (unitInterval × unitInterval) × ℝ => γ z.1.2 (z.2 : FloerTime)) := fun γ => by
      have hc : Continuous (fun z : (unitInterval × unitInterval) × ℝ =>
          FloerCylinderMap.pathCylinder γ ((z.2 : FloerTime), 2 * (z.1.2 : ℝ) - 1)) :=
        (FloerCylinderMap.pathCylinder_continuous γ).comp
          ((QuotientAddGroup.continuous_mk.comp continuous_snd).prod_mk
            ((continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).sub
              continuous_const))
      have heq : (fun z : (unitInterval × unitInterval) × ℝ =>
          FloerCylinderMap.pathCylinder γ ((z.2 : FloerTime), 2 * (z.1.2 : ℝ) - 1)) =
          fun z => γ z.1.2 (z.2 : FloerTime) := by
        funext z
        simp only [FloerCylinderMap.pathCylinder]
        rw [show (2 * (z.1.2 : ℝ) - 1 + 1) / 2 = (z.1.2 : ℝ) by ring, γ.extend_extends' z.1.2]
      rwa [heq] at hc
    have heval₁ := heval_path γ₁
    have heval₂ := heval_path γ₂
    have hc₁ : ContinuousOn (Hfun ∘ q) K₁ := by
      refine heval₁.continuousOn.congr fun z hz => ?_
      change Hfun (z.1, (z.2 : FloerTime)) = γ₁ z.1.2 (z.2 : FloerTime)
      unfold Hfun
      split_ifs with h
      · have hEq : γ₁ z.1.2 = γ₂ z.1.2 := hout z.1.2 (Or.inl hz)
        rw [hEq, ← add_smul, sub_add_cancel, one_smul, (A.exp_log _ _ (hin z.1.2 h _).2.1).2]
      · rfl
    have hc₃ : ContinuousOn (Hfun ∘ q) K₃ := by
      refine heval₁.continuousOn.congr fun z hz => ?_
      change Hfun (z.1, (z.2 : FloerTime)) = γ₁ z.1.2 (z.2 : FloerTime)
      unfold Hfun
      split_ifs with h
      · have hEq : γ₁ z.1.2 = γ₂ z.1.2 := hout z.1.2 (Or.inr hz)
        rw [hEq, ← add_smul, sub_add_cancel, one_smul, (A.exp_log _ _ (hin z.1.2 h _).2.1).2]
      · rfl
    have hc₂ : ContinuousOn (Hfun ∘ q) K₂ := by
      let g : (unitInterval × unitInterval) × ℝ → Fin A.n → ℝ := fun z =>
        (1 - (z.1.1 : ℝ)) • A.log (z.2 : FloerTime) (γ₁ z.1.2 (z.2 : FloerTime)) +
        (z.1.1 : ℝ) • A.log (z.2 : FloerTime) (γ₂ z.1.2 (z.2 : FloerTime))
      have hlog₁ : ContinuousOn
          (fun z : (unitInterval × unitInterval) × ℝ => A.log (z.2 : FloerTime) (γ₁ z.1.2 (z.2 : FloerTime))) K₂ :=
        A.smoothLog.continuousOn.comp (continuous_snd.prod_mk heval₁).continuousOn
          fun z hz => (hin z.1.2 hz _).1
      have hlog₂ : ContinuousOn
          (fun z : (unitInterval × unitInterval) × ℝ => A.log (z.2 : FloerTime) (γ₂ z.1.2 (z.2 : FloerTime))) K₂ :=
        A.smoothLog.continuousOn.comp (continuous_snd.prod_mk heval₂).continuousOn
          fun z hz => (hin z.1.2 hz _).2.1
      have hτ : Continuous (fun z : (unitInterval × unitInterval) × ℝ => (z.1.1 : ℝ)) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
      have hg : ContinuousOn g K₂ :=
        ((continuous_const.sub hτ).continuousOn.smul hlog₁).add (hτ.continuousOn.smul hlog₂)
      have hexp : ContinuousOn (fun z : (unitInterval × unitInterval) × ℝ => A.exp (z.2 : FloerTime) (g z)) K₂ :=
        A.smoothExp.continuousOn.comp (continuousOn_snd.prod hg) fun z hz => hdom_in z.1.1 z.1.2 _ hz
      exact hexp.congr fun z hz => by simp [Hfun, q, g, hz.1, hz.2]
    have hcov : K₁ ∪ K₂ ∪ K₃ = univ := by
      ext z
      simp only [Set.mem_union, Set.mem_univ, iff_true, K₁, K₂, K₃, Set.mem_setOf_eq]
      by_cases h1 : (z.1.2 : ℝ) ≤ a
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : (z.1.2 : ℝ) ≤ b
        · exact Or.inl (Or.inr ⟨le_of_not_ge h1, h2⟩)
        · exact Or.inr (le_of_not_ge h2)
    have hunion : ∀ (s t : Set ((unitInterval × unitInterval) × ℝ)),
        IsClosed s → IsClosed t → ContinuousOn (Hfun ∘ q) s → ContinuousOn (Hfun ∘ q) t →
        ContinuousOn (Hfun ∘ q) (s ∪ t) := fun s t hs ht hcs hct => by
      rw [continuousOn_iff_isClosed]
      intro C hC
      obtain ⟨F₁, hF₁, heq₁⟩ := continuousOn_iff_isClosed.1 hcs C hC
      obtain ⟨F₂, hF₂, heq₂⟩ := continuousOn_iff_isClosed.1 hct C hC
      refine ⟨(F₁ ∩ s) ∪ (F₂ ∩ t), (hF₁.inter hs).union (hF₂.inter ht), ?_⟩
      ext z
      have h1 : z ∈ (Hfun ∘ q) ⁻¹' C ∩ s ↔ z ∈ F₁ ∩ s := by rw [heq₁]
      have h2 : z ∈ (Hfun ∘ q) ⁻¹' C ∩ t ↔ z ∈ F₂ ∩ t := by rw [heq₂]
      simp only [Set.mem_inter_iff, Set.mem_union] at h1 h2 ⊢
      exact ⟨fun ⟨hC', hst⟩ => ⟨hst.elim (fun hs' => Or.inl (h1.1 ⟨hC', hs'⟩))
          (fun ht' => Or.inr (h2.1 ⟨hC', ht'⟩)), hst⟩,
        fun ⟨hU, _⟩ => hU.elim (fun h => ⟨(h1.2 h).1, Or.inl (h1.2 h).2⟩)
          (fun h => ⟨(h2.2 h).1, Or.inr (h2.2 h).2⟩)⟩
    rw [continuous_iff_continuousOn_univ, ← hcov]
    exact hunion (K₁ ∪ K₂) K₃ (hK₁.union hK₂) hK₃ (hunion K₁ K₂ hK₁ hK₂ hc₁ hc₂) hc₃
  let H_map : C((unitInterval × unitInterval) × FloerTime, T.M) := ⟨Hfun, hH_cont⟩
  exact
    { toContinuousMap := ContinuousMap.curry H_map
      map_zero_left := fun s => ContinuousMap.ext fun t => by
        change Hfun ((0, s), t) = γ₁ s t
        unfold Hfun
        split_ifs with h
        · change A.exp t ((1 - (0 : ℝ)) • A.log t (γ₁ s t) + (0 : ℝ) • A.log t (γ₂ s t)) = γ₁ s t
          simp only [sub_zero, one_smul, zero_smul, add_zero]
          exact (A.exp_log t _ (hin s h t).1).2
        · rfl
      map_one_left := fun s => ContinuousMap.ext fun t => by
        change Hfun ((1, s), t) = γ₂ s t
        unfold Hfun
        split_ifs with h
        · change A.exp t ((1 - (1 : ℝ)) • A.log t (γ₁ s t) + (1 : ℝ) • A.log t (γ₂ s t)) = γ₂ s t
          simp only [sub_self, zero_smul, one_smul, zero_add]
          exact (A.exp_log t _ (hin s h t).2.1).2
        · have h' : (s : ℝ) ≤ a ∨ b ≤ (s : ℝ) := by
            by_cases ha : (s : ℝ) ≤ a
            · exact Or.inl ha
            · exact Or.inr (le_of_not_ge fun hb => h ⟨le_of_not_ge ha, hb⟩)
          exact congrArg (fun f : C(FloerTime, T.M) => f t) (hout s h')
      prop' := fun τ s hs => by
        rcases hs with rfl | rfl
        · refine ContinuousMap.ext fun t => ?_
          change Hfun ((τ, 0), t) = γ₁ 0 t
          unfold Hfun
          split_ifs with h
          · rw [γ₁.source, γ₂.source, ← add_smul, sub_add_cancel, one_smul]
            have hx : e₁.toLoopSpacePoint t ∈ A.image t := by simpa only [γ₁.source] using (hin 0 h t).1
            exact (A.exp_log t _ hx).2
          · rfl
        · refine ContinuousMap.ext fun t => ?_
          change Hfun ((τ, 1), t) = γ₁ 1 t
          unfold Hfun
          split_ifs with h
          · rw [γ₁.target, γ₂.target, ← add_smul, sub_add_cancel, one_smul]
            have hy : e₂.toLoopSpacePoint t ∈ A.image t := by simpa only [γ₁.target] using (hin 1 h t).1
            exact (A.exp_log t _ hy).2
          · rfl }

end HomotopyHelpers

section PreglueClass

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Piecewise-linear pinching profiles `χ₊` (`0` on `s ≤ 1/2`, `1` on `s ≥ 1`) and
`χ₋` (`0` on `s ≥ -1/2`, `1` on `s ≤ -1`). -/
private def pinchPos (s : ℝ) : ℝ := max 0 (min 1 (2 * s - 1))
private def pinchNeg (s : ℝ) : ℝ := max 0 (min 1 (-2 * s - 1))

private theorem pinch_bounds (s : ℝ) :
    0 ≤ pinchPos s ∧ 0 ≤ pinchNeg s ∧ pinchPos s + pinchNeg s ≤ 1 := by
  unfold pinchPos pinchNeg
  refine ⟨le_max_left _ _, le_max_left _ _, ?_⟩
  by_cases h1 : 2 * s - 1 ≤ 0
  · have hp : max 0 (min 1 (2 * s - 1)) = 0 := max_eq_left (min_le_of_right_le h1)
    rw [hp, zero_add]
    exact max_le (by norm_num) (min_le_left _ _)
  · have hn : max 0 (min 1 (-2 * s - 1)) = 0 := max_eq_left (min_le_of_right_le (by linarith))
    rw [hn, add_zero]
    exact max_le (by norm_num) (min_le_left _ _)

private theorem pinchPos_one {s : ℝ} (hs : 1 ≤ s) : pinchPos s = 1 := by
  unfold pinchPos
  have h1 : min 1 (2 * s - 1) = 1 := min_eq_left (by linarith)
  rw [h1]; norm_num

private theorem pinchNeg_one {s : ℝ} (hs : s ≤ -1) : pinchNeg s = 1 := by
  unfold pinchNeg
  have h1 : min 1 (-2 * s - 1) = 1 := min_eq_left (by linarith)
  rw [h1]; norm_num

private theorem pinchPos_zero {s : ℝ} (hs : s ≤ 1 / 2) : pinchPos s = 0 := by
  unfold pinchPos
  exact max_eq_left (min_le_of_right_le (by linarith))

private theorem pinchNeg_zero {s : ℝ} (hs : -1 / 2 ≤ s) : pinchNeg s = 0 := by
  unfold pinchNeg
  exact max_eq_left (min_le_of_right_le (by linarith))

private def pinchFun {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A : FloerTube q}
    (L : ℝ) (z : FloerTime × ℝ) : T.M :=
  if 1 ≤ z.2 then m₁.stage.map.u (z.1, z.2 - L)
  else if z.2 ≤ -1 then m₂.stage.map.u (z.1, z.2 + L)
  else A.exp z.1 (pinchPos z.2 • A.log z.1 (m₁.stage.map.u (z.1, z.2 - L)) +
    pinchNeg z.2 • A.log z.1 (m₂.stage.map.u (z.1, z.2 + L)))

private theorem pinch_neck_norm {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A : FloerTube q}
    (P : PreglueThreshold m₁ m₂ A) {L : ℝ} (hL : P.L₀ ≤ L)
    (t : FloerTime) {s : ℝ} (hs : |s| < 2) :
    ‖pinchPos s • A.log t (m₁.stage.map.u (t, s - L)) +
      pinchNeg s • A.log t (m₂.stage.map.u (t, s + L))‖ ≤ P.ρ / 2 := by
  have hLN : P.N + 3 ≤ L := (le_max_right _ _).trans hL
  have hs_abs := abs_lt.1 hs
  have hm1 := P.h₁_small t (-(s - L)) (by linarith)
  rw [neg_neg] at hm1
  have hm2 := P.h₂_small t (s + L) (by linarith)
  obtain ⟨h0p, h0n, hsum⟩ := pinch_bounds s
  calc ‖pinchPos s • A.log t (m₁.stage.map.u (t, s - L)) +
          pinchNeg s • A.log t (m₂.stage.map.u (t, s + L))‖
      ≤ ‖pinchPos s • A.log t (m₁.stage.map.u (t, s - L))‖ +
        ‖pinchNeg s • A.log t (m₂.stage.map.u (t, s + L))‖ := norm_add_le _ _
    _ = pinchPos s * ‖A.log t (m₁.stage.map.u (t, s - L))‖ +
        pinchNeg s * ‖A.log t (m₂.stage.map.u (t, s + L))‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h0p, Real.norm_of_nonneg h0n]
    _ ≤ pinchPos s * (P.ρ / 2) + pinchNeg s * (P.ρ / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hm1.2 h0p) (mul_le_mul_of_nonneg_left hm2.2 h0n)
    _ = (pinchPos s + pinchNeg s) * (P.ρ / 2) := by ring
    _ ≤ 1 * (P.ρ / 2) := mul_le_mul_of_nonneg_right hsum (by linarith [P.hρ_pos])
    _ = P.ρ / 2 := one_mul _

private theorem pinchFun_eq_neck {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A : FloerTube q}
    (P : PreglueThreshold m₁ m₂ A) {L : ℝ} (hL : P.L₀ ≤ L)
    (t : FloerTime) {s : ℝ} (hs : |s| < 2) :
    pinchFun (A := A) (m₁ := m₁) (m₂ := m₂) L (t, s) =
      A.exp t (pinchPos s • A.log t (m₁.stage.map.u (t, s - L)) +
        pinchNeg s • A.log t (m₂.stage.map.u (t, s + L))) := by
  obtain ⟨hm1, hm2, -⟩ := preglue_neck_log_mem P hL t hs
  unfold pinchFun
  split_ifs with h1 h2
  · rw [pinchPos_one h1, pinchNeg_zero (by linarith), one_smul, zero_smul, add_zero, (A.exp_log t _ hm1).2]
  · rw [pinchNeg_one h2, pinchPos_zero (by linarith), zero_smul, one_smul, zero_add, (A.exp_log t _ hm2).2]
  · rfl

private def pinchMap {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A : FloerTube q}
    (P : PreglueThreshold m₁ m₂ A) (L : ℝ) (hL : P.L₀ ≤ L) :
    FloerCylinderMap T p r where
  u := ⟨pinchFun (A := A) (m₁ := m₁) (m₂ := m₂) L, by
    have hid_oq : IsOpenQuotientMap (id : ℝ → ℝ) :=
      ⟨Function.surjective_id, continuous_id, IsOpenMap.id⟩
    have hquot : Topology.IsQuotientMap (fun z : ℝ × ℝ => ((z.1 : FloerTime), z.2)) :=
      (QuotientAddGroup.isOpenQuotientMap_mk.prodMap hid_oq).isQuotientMap
    rw [hquot.continuous_iff]
    change Continuous (fun z : ℝ × ℝ => pinchFun (A := A) (m₁ := m₁) (m₂ := m₂) L ((z.1 : FloerTime), z.2))
    rw [continuous_iff_continuousAt]
    rintro ⟨r₀, s₀⟩
    by_cases h1 : 1 < s₀
    · have hopen : IsOpen {z : ℝ × ℝ | 1 < z.2} := isOpen_lt continuous_const continuous_snd
      have hev : (fun z : ℝ × ℝ => pinchFun (A := A) (m₁ := m₁) (m₂ := m₂) L ((z.1 : FloerTime), z.2))
          =ᶠ[𝓝 (r₀, s₀)] fun z => m₁.stage.map.u ((z.1 : FloerTime), z.2 - L) := by
        filter_upwards [hopen.mem_nhds h1] with z hz
        simp only [pinchFun, if_pos (le_of_lt hz)]
      rw [continuousAt_congr hev]
      exact (m₁.stage.map.u.continuous.comp
        ((QuotientAddGroup.continuous_mk.comp continuous_fst).prod_mk
          (continuous_snd.sub continuous_const))).continuousAt
    · by_cases h2 : s₀ < -1
      · have hopen : IsOpen {z : ℝ × ℝ | z.2 < -1} := isOpen_lt continuous_snd continuous_const
        have hev : (fun z : ℝ × ℝ => pinchFun (A := A) (m₁ := m₁) (m₂ := m₂) L ((z.1 : FloerTime), z.2))
            =ᶠ[𝓝 (r₀, s₀)] fun z => m₂.stage.map.u ((z.1 : FloerTime), z.2 + L) := by
          filter_upwards [hopen.mem_nhds h2] with z hz
          simp only [pinchFun, if_neg (show ¬ (1 ≤ z.2) by linarith), if_pos (le_of_lt hz)]
        rw [continuousAt_congr hev]
        exact (m₂.stage.map.u.continuous.comp
          ((QuotientAddGroup.continuous_mk.comp continuous_fst).prod_mk
            (continuous_snd.add continuous_const))).continuousAt
      · have hmid : |s₀| < 2 := abs_lt.2 ⟨by linarith, by linarith⟩
        have hopen : IsOpen {z : ℝ × ℝ | |z.2| < 2} :=
          isOpen_lt continuous_snd.abs continuous_const
        let g : ℝ × ℝ → Fin A.n → ℝ := fun z =>
          pinchPos z.2 • A.log (z.1 : FloerTime) (m₁.stage.map.u ((z.1 : FloerTime), z.2 - L)) +
          pinchNeg z.2 • A.log (z.1 : FloerTime) (m₂.stage.map.u ((z.1 : FloerTime), z.2 + L))
        have hev : (fun z : ℝ × ℝ => pinchFun (A := A) (m₁ := m₁) (m₂ := m₂) L ((z.1 : FloerTime), z.2))
            =ᶠ[𝓝 (r₀, s₀)] fun z => A.exp (z.1 : FloerTime) (g z) := by
          filter_upwards [hopen.mem_nhds hmid] with z hz
          exact pinchFun_eq_neck P hL (z.1 : FloerTime) hz
        rw [continuousAt_congr hev]
        have hlog1 : ContinuousOn
            (fun z : ℝ × ℝ => A.log (z.1 : FloerTime) (m₁.stage.map.u ((z.1 : FloerTime), z.2 - L)))
            {z : ℝ × ℝ | |z.2| < 2} :=
          A.smoothLog.continuousOn.comp
            (continuous_fst.prod_mk (m₁.stage.map.u.continuous.comp
              ((QuotientAddGroup.continuous_mk.comp continuous_fst).prod_mk
                (continuous_snd.sub continuous_const)))).continuousOn
            fun z hz => (preglue_neck_log_mem P hL (z.1 : FloerTime) hz).1
        have hlog2 : ContinuousOn
            (fun z : ℝ × ℝ => A.log (z.1 : FloerTime) (m₂.stage.map.u ((z.1 : FloerTime), z.2 + L)))
            {z : ℝ × ℝ | |z.2| < 2} :=
          A.smoothLog.continuousOn.comp
            (continuous_fst.prod_mk (m₂.stage.map.u.continuous.comp
              ((QuotientAddGroup.continuous_mk.comp continuous_fst).prod_mk
                (continuous_snd.add continuous_const)))).continuousOn
            fun z hz => (preglue_neck_log_mem P hL (z.1 : FloerTime) hz).2.1
        have hp_cont : Continuous (fun z : ℝ × ℝ => pinchPos z.2) :=
          continuous_const.max (continuous_const.min ((continuous_const.mul continuous_snd).sub continuous_const))
        have hn_cont : Continuous (fun z : ℝ × ℝ => pinchNeg z.2) :=
          continuous_const.max (continuous_const.min ((continuous_const.mul continuous_snd).sub continuous_const))
        have hg_cont : ContinuousOn g {z : ℝ × ℝ | |z.2| < 2} :=
          (hp_cont.continuousOn.smul hlog1).add (hn_cont.continuousOn.smul hlog2)
        have hdom : ∀ z ∈ {z : ℝ × ℝ | |z.2| < 2}, g z ∈ A.dom (z.1 : FloerTime) := fun z hz =>
          P.hρ_dom _ _ ((pinch_neck_norm P hL (z.1 : FloerTime) hz).trans (by linarith [P.hρ_pos]))
        exact (A.smoothExp.continuousOn.comp (continuousOn_fst.prod hg_cont) hdom).continuousAt
          (hopen.mem_nhds hmid)⟩
  negative := by
    intro W hW hWdiag
    have hshift : ∀ᶠ s : ℝ in atBot, ∀ t : AngleCircle,
        (m₂.stage.map.u (unitCircleToAngle.symm t, s + L), t) ∈ W :=
      (Filter.tendsto_atBot_add_const_right atBot L tendsto_id).eventually (m₂.stage.map.negative W hW hWdiag)
    filter_upwards [hshift, eventually_le_atBot (-1 : ℝ)] with s hs hs1 t
    simpa only [ContinuousMap.coe_mk, pinchFun, if_neg (show ¬ (1 ≤ s) by linarith), if_pos hs1] using hs t
  positive := by
    intro W hW hWdiag
    have hshift : ∀ᶠ s : ℝ in atTop, ∀ t : AngleCircle,
        (m₁.stage.map.u (unitCircleToAngle.symm t, s - L), t) ∈ W :=
      (Filter.tendsto_atTop_add_const_right atTop (-L) tendsto_id).eventually (m₁.stage.map.positive W hW hWdiag)
    filter_upwards [hshift, eventually_ge_atTop (1 : ℝ)] with s hs hs1 t
    simpa only [ContinuousMap.coe_mk, pinchFun, if_pos hs1] using hs t

/-- Monotonicity of `ρ ↦ ρ / (1 - ρ²)` on `(-1, 1)`. -/
private theorem cylCoord_le_one_iff {ρ : ℝ} (hρ : -1 < ρ ∧ ρ < 1) :
    ρ / (1 - ρ ^ 2) ≤ 1 ↔ ρ ≤ floerCylSection 1 := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hs1 : -1 < floerCylSection 1 ∧ floerCylSection 1 < 1 := floerCylSection_mem 1
  have hs1_eq : floerCylSection 1 / (1 - floerCylSection 1 ^ 2) = 1 := floerCylSection_cyl 1
  have hs1_den : 0 < 1 - floerCylSection 1 ^ 2 := by nlinarith [hs1.1, hs1.2]
  have hquad : floerCylSection 1 = 1 - floerCylSection 1 ^ 2 := by
    have := (div_eq_one_iff_eq hs1_den.ne').1 hs1_eq; exact this
  rw [div_le_one h1]
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    have hpos : 0 < ρ - floerCylSection 1 := sub_pos.2 hlt
    have hfac : (ρ - floerCylSection 1) * (ρ + floerCylSection 1 + 1) =
        (ρ + ρ ^ 2 - 1) - (floerCylSection 1 + floerCylSection 1 ^ 2 - 1) := by ring
    have hpos2 : 0 < ρ + floerCylSection 1 + 1 := by
      have : 0 < floerCylSection 1 := by
        unfold floerCylSection; positivity
      linarith
    nlinarith
  · intro h
    have hfac : (floerCylSection 1 - ρ) * (ρ + floerCylSection 1 + 1) =
        (floerCylSection 1 + floerCylSection 1 ^ 2 - 1) - (ρ + ρ ^ 2 - 1) := by ring
    have hpos2 : 0 < ρ + floerCylSection 1 + 1 := by
      have : 0 < floerCylSection 1 := by unfold floerCylSection; positivity
      linarith [hρ.1]
    nlinarith

private theorem cylCoord_neg_one_le_iff {ρ : ℝ} (hρ : -1 < ρ ∧ ρ < 1) :
    -1 ≤ ρ / (1 - ρ ^ 2) ↔ -floerCylSection 1 ≤ ρ := by
  have h := cylCoord_le_one_iff (ρ := -ρ) ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
  rw [neg_sq, neg_div] at h
  constructor
  · intro h'; have := h.1 (by linarith); linarith
  · intro h'; have := h.2 (by linarith); linarith

set_option maxHeartbeats 600000 in
/-- The relative homotopy class of `preglueMap P L hL` is the composite of the relative homotopy
classes of `m₁.stage.map` and `m₂.stage.map`. -/
theorem preglueMap_class {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A : FloerTube q}
    (P : PreglueThreshold m₁ m₂ A) {L : ℝ} (hL : P.L₀ ≤ L) :
    floerRelativeClass (preglueMap P L hL) =
      composeFloerClass (floerRelativeClass m₁.stage.map) (floerRelativeClass m₂.stage.map) := by
  rw [← floerRelativeClass_glue, floerRelativeClass_eq_iff, FloerRelativeHomotopy,
    FloerCylinderMap.glue_toLoopSpacePath]
  let uL := preglueMap P L hL
  let uP := pinchMap P L hL
  let s₁ : ℝ := floerCylSection 1
  have hs₁_pos : 0 < s₁ := by unfold s₁ floerCylSection; positivity
  have hs₁_lt1 : s₁ < 1 := (floerCylSection_mem 1).2
  -- Step 1: Homotopy from `uL.toLoopSpacePath` to `uP.toLoopSpacePath`
  have h1 : uL.toLoopSpacePath.Homotopy uP.toLoopSpacePath := by
    refine path_homotopy_in_tube A P.hρ_pos P.hρ_dom uL.toLoopSpacePath uP.toLoopSpacePath
      ((1 - s₁) / 2) ((1 + s₁) / 2) ?_ ?_
    · intro x hx
      refine ContinuousMap.ext fun t => ?_
      change uL.compactify (t, 2 * (x : ℝ) - 1) = uP.compactify (t, 2 * (x : ℝ) - 1)
      unfold FloerCylinderMap.compactify
      split_ifs with ha hb
      · rfl
      · rfl
      · have hρ : -1 < 2 * (x : ℝ) - 1 ∧ 2 * (x : ℝ) - 1 < 1 := ⟨not_le.1 ha, not_le.1 hb⟩
        rcases hx with hle | hge
        · have hs_le : (2 * (x : ℝ) - 1) / (1 - (2 * (x : ℝ) - 1) ^ 2) ≤ -1 := by
            by_cases heq : 2 * (x : ℝ) - 1 = -s₁
            · rw [heq, neg_sq, neg_div]
              have := floerCylSection_cyl 1
              change s₁ / (1 - s₁ ^ 2) = 1 at this
              linarith
            · have hlt : 2 * (x : ℝ) - 1 < -s₁ := lt_of_le_of_ne (by linarith) heq
              have := mt (cylCoord_neg_one_le_iff hρ).1 (not_le.2 hlt)
              linarith
          show preglueMapFun (A := A) (m₁ := m₁) (m₂ := m₂) L (t, _) =
            pinchFun (A := A) (m₁ := m₁) (m₂ := m₂) L (t, _)
          simp only [preglueMapFun, pinchFun, if_neg (show ¬ (1 ≤ (2 * (x : ℝ) - 1) / (1 - (2 * (x : ℝ) - 1) ^ 2)) by linarith),
            if_pos hs_le]
        · have hs_ge : 1 ≤ (2 * (x : ℝ) - 1) / (1 - (2 * (x : ℝ) - 1) ^ 2) := by
            by_cases heq : 2 * (x : ℝ) - 1 = s₁
            · rw [heq]; exact (floerCylSection_cyl 1).ge
            · have hgt : s₁ < 2 * (x : ℝ) - 1 := lt_of_le_of_ne (by linarith) (Ne.symm heq)
              have := mt (cylCoord_le_one_iff hρ).1 (not_le.2 hgt)
              linarith
          show preglueMapFun (A := A) (m₁ := m₁) (m₂ := m₂) L (t, _) =
            pinchFun (A := A) (m₁ := m₁) (m₂ := m₂) L (t, _)
          simp only [preglueMapFun, pinchFun, if_pos hs_ge]
    · intro x hx t
      have hρ : -1 < 2 * (x : ℝ) - 1 ∧ 2 * (x : ℝ) - 1 < 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hs_abs : |(2 * (x : ℝ) - 1) / (1 - (2 * (x : ℝ) - 1) ^ 2)| ≤ 1 := by
        rw [abs_le]
        exact ⟨(cylCoord_neg_one_le_iff hρ).2 (by linarith [hx.1]),
          (cylCoord_le_one_iff hρ).2 (by linarith [hx.2])⟩
      have hs2 : |(2 * (x : ℝ) - 1) / (1 - (2 * (x : ℝ) - 1) ^ 2)| < 2 := hs_abs.trans_lt (by norm_num)
      change uL.compactify (t, 2 * (x : ℝ) - 1) ∈ A.image t ∧
        uP.compactify (t, 2 * (x : ℝ) - 1) ∈ A.image t ∧
        ‖A.log t (uL.compactify (t, 2 * (x : ℝ) - 1))‖ ≤ P.ρ / 2 ∧
        ‖A.log t (uP.compactify (t, 2 * (x : ℝ) - 1))‖ ≤ P.ρ / 2
      simp only [FloerCylinderMap.compactify, not_le.2 hρ.1, not_le.2 hρ.2, if_false]
      have huL : uL.u (t, (2 * (x : ℝ) - 1) / (1 - (2 * (x : ℝ) - 1) ^ 2)) =
          A.exp t (floerStep ((2 * (x : ℝ) - 1) / (1 - (2 * (x : ℝ) - 1) ^ 2)) •
            A.log t (m₁.stage.map.u (t, (2 * (x : ℝ) - 1) / (1 - (2 * (x : ℝ) - 1) ^ 2) - L)) +
            (1 - floerStep ((2 * (x : ℝ) - 1) / (1 - (2 * (x : ℝ) - 1) ^ 2))) •
            A.log t (m₂.stage.map.u (t, (2 * (x : ℝ) - 1) / (1 - (2 * (x : ℝ) - 1) ^ 2) + L))) :=
        preglueMapFun_eq_neck P hL t hs2
      have huP : uP.u (t, (2 * (x : ℝ) - 1) / (1 - (2 * (x : ℝ) - 1) ^ 2)) =
          A.exp t (pinchPos ((2 * (x : ℝ) - 1) / (1 - (2 * (x : ℝ) - 1) ^ 2)) •
            A.log t (m₁.stage.map.u (t, (2 * (x : ℝ) - 1) / (1 - (2 * (x : ℝ) - 1) ^ 2) - L)) +
            pinchNeg ((2 * (x : ℝ) - 1) / (1 - (2 * (x : ℝ) - 1) ^ 2)) •
            A.log t (m₂.stage.map.u (t, (2 * (x : ℝ) - 1) / (1 - (2 * (x : ℝ) - 1) ^ 2) + L))) :=
        pinchFun_eq_neck P hL t hs2
      have hnL := (preglue_neck_log_mem P hL t hs2).2.2
      have hnP := pinch_neck_norm P hL t hs2
      have hdL := P.hρ_dom t _ (hnL.trans (by linarith [P.hρ_pos]))
      have hdP := P.hρ_dom t _ (hnP.trans (by linarith [P.hρ_pos]))
      rw [huL, huP]
      exact ⟨(A.log_exp t _ hdL).1, (A.log_exp t _ hdP).1,
        by rw [(A.log_exp t _ hdL).2]; exact hnL,
        by rw [(A.log_exp t _ hdP).2]; exact hnP⟩
  -- Step 2: Split `uP.toLoopSpacePath` at `1/2` into `γ₂.trans γ₁`
  have hmid_val : uP.toLoopSpacePath ⟨1 / 2, by norm_num⟩ = q.toLoopSpacePoint := by
    refine ContinuousMap.ext fun t => ?_
    change uP.compactify (t, 2 * (1 / 2 : ℝ) - 1) = q.loop t
    have h0 : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
    rw [h0]
    simp only [FloerCylinderMap.compactify, show ¬ ((0 : ℝ) ≤ -1) by norm_num,
      show ¬ ((1 : ℝ) ≤ 0) by norm_num, if_false, zero_div]
    change pinchFun (A := A) (m₁ := m₁) (m₂ := m₂) L (t, 0) = q.loop t
    rw [pinchFun_eq_neck P hL t (by norm_num)]
    rw [pinchPos_zero (by norm_num), pinchNeg_zero (by norm_num), zero_smul, zero_smul, add_zero, A.center]
  let γ₂ : Path r.toLoopSpacePoint q.toLoopSpacePoint :=
    { toFun := fun x => uP.toLoopSpacePath ⟨(x : ℝ) / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩
      continuous_toFun := uP.toLoopSpacePath.continuous.comp
        (Continuous.subtype_mk ((continuous_subtype_val).div_const 2) _)
      source' := by
        have : (⟨(0 : ℝ) / 2, ⟨by norm_num, by norm_num⟩⟩ : unitInterval) = 0 := Subtype.ext (by norm_num)
        change uP.toLoopSpacePath ⟨(0 : ℝ) / 2, _⟩ = r.toLoopSpacePoint
        rw [this, uP.toLoopSpacePath.source]
      target' := by
        have : (⟨(1 : ℝ) / 2, ⟨by norm_num, by norm_num⟩⟩ : unitInterval) = ⟨1 / 2, by norm_num⟩ := rfl
        change uP.toLoopSpacePath ⟨(1 : ℝ) / 2, _⟩ = q.toLoopSpacePoint
        rw [this, hmid_val] }
  let γ₁ : Path q.toLoopSpacePoint p.toLoopSpacePoint :=
    { toFun := fun x => uP.toLoopSpacePath ⟨((x : ℝ) + 1) / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩
      continuous_toFun := uP.toLoopSpacePath.continuous.comp
        (Continuous.subtype_mk (((continuous_subtype_val).add continuous_const).div_const 2) _)
      source' := by
        have : (⟨((0 : ℝ) + 1) / 2, ⟨by norm_num, by norm_num⟩⟩ : unitInterval) = ⟨1 / 2, by norm_num⟩ :=
          Subtype.ext (by norm_num)
        change uP.toLoopSpacePath ⟨((0 : ℝ) + 1) / 2, _⟩ = q.toLoopSpacePoint
        rw [this, hmid_val]
      target' := by
        have : (⟨((1 : ℝ) + 1) / 2, ⟨by norm_num, by norm_num⟩⟩ : unitInterval) = 1 :=
          Subtype.ext (by norm_num)
        change uP.toLoopSpacePath ⟨((1 : ℝ) + 1) / 2, _⟩ = p.toLoopSpacePoint
        rw [this, uP.toLoopSpacePath.target] }
  have hsplit : uP.toLoopSpacePath = γ₂.trans γ₁ := by
    refine Path.ext (funext fun x => ?_)
    rw [Path.trans_apply]
    split_ifs with hx
    · change uP.toLoopSpacePath x = uP.toLoopSpacePath ⟨(2 * (x : ℝ)) / 2, _⟩
      congr 1; exact Subtype.ext (by ring)
    · change uP.toLoopSpacePath x = uP.toLoopSpacePath ⟨((2 * (x : ℝ) - 1) + 1) / 2, _⟩
      congr 1; exact Subtype.ext (by ring)
  -- Step 3a: Homotopy `γ₁` ~ `m₁.stage.map.toLoopSpacePath`
  let u₁s := shiftCylinderMap m₁.stage.map (-L)
  let α₁ : C(unitInterval, unitInterval) :=
    ⟨fun x =>
      ⟨if (x : ℝ) ≤ s₁ then ((s₁ + 1) / (2 * s₁)) * (x : ℝ) else ((x : ℝ) + 1) / 2,
        ⟨by
          split_ifs with h
          · exact mul_nonneg (by positivity) x.2.1
          · linarith [x.2.1],
         by
          split_ifs with h
          · have h1 : ((s₁ + 1) / (2 * s₁)) * (x : ℝ) ≤ ((s₁ + 1) / (2 * s₁)) * s₁ :=
              mul_le_mul_of_nonneg_left h (by positivity)
            have h2 : ((s₁ + 1) / (2 * s₁)) * s₁ = (s₁ + 1) / 2 := by field_simp [hs₁_pos.ne']; ring
            linarith
          · linarith [x.2.2]⟩⟩,
      Continuous.subtype_mk
        (continuous_if_le continuous_subtype_val continuous_const
          (continuous_const.mul continuous_subtype_val).continuousOn
          ((continuous_subtype_val.add continuous_const).div_const (2 : ℝ)).continuousOn
          (fun x hx => by rw [hx]; field_simp [hs₁_pos.ne']; ring)) _⟩
  have hα₁0 : α₁ 0 = 0 := Subtype.ext (by simp [α₁, hs₁_pos.le])
  have hα₁1 : α₁ 1 = 1 := Subtype.ext (by
    change (if (1 : ℝ) ≤ s₁ then _ else ((1 : ℝ) + 1) / 2) = 1
    rw [if_neg (not_le.2 hs₁_lt1)]; norm_num)
  let γ₁' : Path q.toLoopSpacePoint p.toLoopSpacePoint :=
    { toFun := fun x => u₁s.toLoopSpacePath (α₁ x)
      continuous_toFun := u₁s.toLoopSpacePath.continuous.comp α₁.continuous
      source' := by simp [hα₁0]
      target' := by simp [hα₁1] }
  have hγ₁_tube : γ₁.Homotopy γ₁' := by
    refine path_homotopy_in_tube A P.hρ_pos P.hρ_dom γ₁ γ₁' 0 s₁ ?_ ?_
    · intro x hx
      rcases hx with hle | hge
      · have hx0 : x = 0 := Subtype.ext (le_antisymm hle x.2.1)
        subst hx0; rw [γ₁.source, γ₁'.source]
      · refine ContinuousMap.ext fun t => ?_
        have hαx : (α₁ x : ℝ) = ((x : ℝ) + 1) / 2 := by
          change (if (x : ℝ) ≤ s₁ then _ else ((x : ℝ) + 1) / 2) = _
          split_ifs with h
          · have heq : (x : ℝ) = s₁ := le_antisymm h hge
            rw [heq]; field_simp [hs₁_pos.ne']; ring
          · rfl
        have h2α : 2 * (α₁ x : ℝ) - 1 = (x : ℝ) := by rw [hαx]; ring
        have h2g : 2 * (((x : ℝ) + 1) / 2) - 1 = (x : ℝ) := by ring
        change uP.compactify (t, 2 * (((x : ℝ) + 1) / 2) - 1) = u₁s.compactify (t, 2 * (α₁ x : ℝ) - 1)
        rw [h2α, h2g]
        dsimp only [FloerCylinderMap.compactify]
        split_ifs with ha hb
        · linarith [x.2.1]
        · rfl
        · have hρ : -1 < (x : ℝ) ∧ (x : ℝ) < 1 := ⟨by linarith [x.2.1], not_le.1 hb⟩
          have hs_ge : 1 ≤ (x : ℝ) / (1 - (x : ℝ) ^ 2) := by
            by_cases heq : (x : ℝ) = s₁
            · rw [heq]; exact (floerCylSection_cyl 1).ge
            · exact le_of_not_ge (mt (cylCoord_le_one_iff hρ).1 (not_le.2 (lt_of_le_of_ne hge (Ne.symm heq))))
          change pinchFun (A := A) (m₁ := m₁) (m₂ := m₂) L (t, _) =
            m₁.stage.map.u (t, _ + (-L))
          simp only [pinchFun, if_pos hs_ge]
          rw [sub_eq_add_neg]
    · intro x hx t
      have hαx : (α₁ x : ℝ) = ((s₁ + 1) / (2 * s₁)) * (x : ℝ) := by
        change (if (x : ℝ) ≤ s₁ then _ else _) = _
        rw [if_pos hx.2]
      have h2g : 2 * (((x : ℝ) + 1) / 2) - 1 = (x : ℝ) := by ring
      change uP.compactify (t, 2 * (((x : ℝ) + 1) / 2) - 1) ∈ A.image t ∧
        u₁s.compactify (t, 2 * (α₁ x : ℝ) - 1) ∈ A.image t ∧
        ‖A.log t (uP.compactify (t, 2 * (((x : ℝ) + 1) / 2) - 1))‖ ≤ P.ρ / 2 ∧
        ‖A.log t (u₁s.compactify (t, 2 * (α₁ x : ℝ) - 1))‖ ≤ P.ρ / 2
      rw [h2g]
      have hpart1 : uP.compactify (t, (x : ℝ)) ∈ A.image t ∧ ‖A.log t (uP.compactify (t, (x : ℝ)))‖ ≤ P.ρ / 2 := by
        have hρ : -1 < (x : ℝ) ∧ (x : ℝ) < 1 := ⟨by linarith [x.2.1], hx.2.trans_lt hs₁_lt1⟩
        simp only [FloerCylinderMap.compactify, not_le.2 hρ.1, not_le.2 hρ.2, if_false]
        have hs_le : (x : ℝ) / (1 - (x : ℝ) ^ 2) ≤ 1 := (cylCoord_le_one_iff hρ).2 hx.2
        have hs_nn : 0 ≤ (x : ℝ) / (1 - (x : ℝ) ^ 2) := div_nonneg x.2.1 (by nlinarith [hρ.1, hρ.2])
        have hs2 : |(x : ℝ) / (1 - (x : ℝ) ^ 2)| < 2 := by rw [abs_of_nonneg hs_nn]; linarith
        change pinchFun (A := A) (m₁ := m₁) (m₂ := m₂) L (t, _) ∈ A.image t ∧
          ‖A.log t (pinchFun (A := A) (m₁ := m₁) (m₂ := m₂) L (t, _))‖ ≤ P.ρ / 2
        rw [pinchFun_eq_neck P hL t hs2]
        have hn := pinch_neck_norm P hL t hs2
        have hd := P.hρ_dom t _ (hn.trans (by linarith [P.hρ_pos]))
        exact ⟨(A.log_exp t _ hd).1, by rw [(A.log_exp t _ hd).2]; exact hn⟩
      have hpart2 : u₁s.compactify (t, 2 * (α₁ x : ℝ) - 1) ∈ A.image t ∧
          ‖A.log t (u₁s.compactify (t, 2 * (α₁ x : ℝ) - 1))‖ ≤ P.ρ / 2 := by
        have hρ_le : 2 * (α₁ x : ℝ) - 1 ≤ s₁ := by
          rw [hαx]
          have h1 : ((s₁ + 1) / (2 * s₁)) * (x : ℝ) ≤ ((s₁ + 1) / (2 * s₁)) * s₁ :=
            mul_le_mul_of_nonneg_left hx.2 (by positivity)
          have h2 : ((s₁ + 1) / (2 * s₁)) * s₁ = (s₁ + 1) / 2 := by field_simp [hs₁_pos.ne']; ring
          linarith
        dsimp only [FloerCylinderMap.compactify]
        split_ifs with ha hb
        · refine ⟨by rw [← A.center]; exact (A.log_exp t 0 (A.zero t)).1,
            by rw [A.log_center, norm_zero]; linarith [P.hρ_pos]⟩
        · linarith
        · have hρ : -1 < 2 * (α₁ x : ℝ) - 1 ∧ 2 * (α₁ x : ℝ) - 1 < 1 := ⟨not_le.1 ha, not_le.1 hb⟩
          have hs_le : (2 * (α₁ x : ℝ) - 1) / (1 - (2 * (α₁ x : ℝ) - 1) ^ 2) ≤ 1 :=
            (cylCoord_le_one_iff hρ).2 hρ_le
          have hLN : P.N + 3 ≤ L := (le_max_right _ _).trans hL
          have harg : P.N ≤ -((2 * (α₁ x : ℝ) - 1) / (1 - (2 * (α₁ x : ℝ) - 1) ^ 2) + (-L)) := by linarith
          have hm1 := P.h₁_small t _ harg
          rw [neg_neg] at hm1
          exact hm1
      exact ⟨hpart1.1, hpart2.1, hpart1.2, hpart2.2⟩
  have hγ₁ : γ₁.Homotopy m₁.stage.map.toLoopSpacePath :=
    (hγ₁_tube.trans (path_homotopy_reparam u₁s.toLoopSpacePath α₁ hα₁0 hα₁1)).trans
      (shiftCylinderMap_homotopy m₁.stage.map (-L))
  -- Step 3b: Homotopy `γ₂` ~ `m₂.stage.map.toLoopSpacePath`
  let u₂s := shiftCylinderMap m₂.stage.map L
  let α₂ : C(unitInterval, unitInterval) :=
    ⟨fun x =>
      ⟨if 1 - s₁ ≤ (x : ℝ) then 1 - ((s₁ + 1) / (2 * s₁)) * (1 - (x : ℝ)) else (x : ℝ) / 2,
        ⟨by
          split_ifs with h
          · have h1 : ((s₁ + 1) / (2 * s₁)) * (1 - (x : ℝ)) ≤ ((s₁ + 1) / (2 * s₁)) * s₁ :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            have h2 : ((s₁ + 1) / (2 * s₁)) * s₁ = (s₁ + 1) / 2 := by field_simp [hs₁_pos.ne']; ring
            linarith
          · linarith [x.2.1],
         by
          split_ifs with h
          · have h1 : 0 ≤ ((s₁ + 1) / (2 * s₁)) * (1 - (x : ℝ)) :=
              mul_nonneg (by positivity) (by linarith [x.2.2])
            linarith
          · linarith [x.2.2]⟩⟩,
      Continuous.subtype_mk
        (continuous_if_le continuous_const continuous_subtype_val
          (continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_subtype_val))).continuousOn
          (continuous_subtype_val.div_const (2 : ℝ)).continuousOn
          (fun x hx => by
            have h1 : 1 - (x : ℝ) = s₁ := by linarith
            rw [h1, ← hx]
            field_simp [hs₁_pos.ne']; ring)) _⟩
  have hα₂0 : α₂ 0 = 0 := Subtype.ext (by
    change (if 1 - s₁ ≤ (0 : ℝ) then _ else (0 : ℝ) / 2) = 0
    rw [if_neg (by linarith)]; norm_num)
  have hα₂1 : α₂ 1 = 1 := Subtype.ext (by
    change (if 1 - s₁ ≤ (1 : ℝ) then 1 - ((s₁ + 1) / (2 * s₁)) * (1 - 1) else _) = 1
    rw [if_pos (by linarith)]; ring)
  let γ₂' : Path r.toLoopSpacePoint q.toLoopSpacePoint :=
    { toFun := fun x => u₂s.toLoopSpacePath (α₂ x)
      continuous_toFun := u₂s.toLoopSpacePath.continuous.comp α₂.continuous
      source' := by simp [hα₂0]
      target' := by simp [hα₂1] }
  have hγ₂_tube : γ₂.Homotopy γ₂' := by
    refine path_homotopy_in_tube A P.hρ_pos P.hρ_dom γ₂ γ₂' (1 - s₁) 1 ?_ ?_
    · intro x hx
      rcases hx with hle | hge
      · refine ContinuousMap.ext fun t => ?_
        have hαx : (α₂ x : ℝ) = (x : ℝ) / 2 := by
          change (if 1 - s₁ ≤ (x : ℝ) then _ else (x : ℝ) / 2) = _
          split_ifs with h
          · have heq : (x : ℝ) = 1 - s₁ := le_antisymm hle h
            rw [heq]; field_simp [hs₁_pos.ne']; ring
          · rfl
        have h2α : 2 * (α₂ x : ℝ) - 1 = (x : ℝ) - 1 := by rw [hαx]; ring
        have h2g : 2 * ((x : ℝ) / 2) - 1 = (x : ℝ) - 1 := by ring
        change uP.compactify (t, 2 * ((x : ℝ) / 2) - 1) = u₂s.compactify (t, 2 * (α₂ x : ℝ) - 1)
        rw [h2α, h2g]
        dsimp only [FloerCylinderMap.compactify]
        split_ifs with ha hb
        · rfl
        · linarith [x.2.2]
        · have hρ : -1 < (x : ℝ) - 1 ∧ (x : ℝ) - 1 < 1 := ⟨not_le.1 ha, by linarith [x.2.2]⟩
          have hs_le : ((x : ℝ) - 1) / (1 - ((x : ℝ) - 1) ^ 2) ≤ -1 := by
            by_cases heq : (x : ℝ) - 1 = -s₁
            · rw [heq, neg_sq, neg_div]
              have := floerCylSection_cyl 1
              change s₁ / (1 - s₁ ^ 2) = 1 at this
              linarith
            · have hlt : (x : ℝ) - 1 < -s₁ := lt_of_le_of_ne (by linarith) heq
              have := mt (cylCoord_neg_one_le_iff hρ).1 (not_le.2 hlt)
              linarith
          change pinchFun (A := A) (m₁ := m₁) (m₂ := m₂) L (t, _) =
            m₂.stage.map.u (t, _ + L)
          simp only [pinchFun, if_neg (show ¬ (1 ≤ ((x : ℝ) - 1) / (1 - ((x : ℝ) - 1) ^ 2)) by linarith),
            if_pos hs_le]
      · have hx1 : x = 1 := Subtype.ext (le_antisymm x.2.2 hge)
        subst hx1; rw [γ₂.target, γ₂'.target]
    · intro x hx t
      have hαx : (α₂ x : ℝ) = 1 - ((s₁ + 1) / (2 * s₁)) * (1 - (x : ℝ)) := by
        change (if 1 - s₁ ≤ (x : ℝ) then _ else _) = _
        rw [if_pos hx.1]
      have h2g : 2 * ((x : ℝ) / 2) - 1 = (x : ℝ) - 1 := by ring
      change uP.compactify (t, 2 * ((x : ℝ) / 2) - 1) ∈ A.image t ∧
        u₂s.compactify (t, 2 * (α₂ x : ℝ) - 1) ∈ A.image t ∧
        ‖A.log t (uP.compactify (t, 2 * ((x : ℝ) / 2) - 1))‖ ≤ P.ρ / 2 ∧
        ‖A.log t (u₂s.compactify (t, 2 * (α₂ x : ℝ) - 1))‖ ≤ P.ρ / 2
      rw [h2g]
      have hpart1 : uP.compactify (t, (x : ℝ) - 1) ∈ A.image t ∧
          ‖A.log t (uP.compactify (t, (x : ℝ) - 1))‖ ≤ P.ρ / 2 := by
        have hρ : -1 < (x : ℝ) - 1 ∧ (x : ℝ) - 1 < 1 := ⟨by linarith [hx.1], by linarith [x.2.2]⟩
        simp only [FloerCylinderMap.compactify, not_le.2 hρ.1, not_le.2 hρ.2, if_false]
        have hs_ge : -1 ≤ ((x : ℝ) - 1) / (1 - ((x : ℝ) - 1) ^ 2) :=
          (cylCoord_neg_one_le_iff hρ).2 (by linarith [hx.1])
        have hs_np : ((x : ℝ) - 1) / (1 - ((x : ℝ) - 1) ^ 2) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith [x.2.2]) (by nlinarith [hρ.1, hρ.2])
        have hs2 : |((x : ℝ) - 1) / (1 - ((x : ℝ) - 1) ^ 2)| < 2 := by
          rw [abs_of_nonpos hs_np]; linarith
        change pinchFun (A := A) (m₁ := m₁) (m₂ := m₂) L (t, _) ∈ A.image t ∧
          ‖A.log t (pinchFun (A := A) (m₁ := m₁) (m₂ := m₂) L (t, _))‖ ≤ P.ρ / 2
        rw [pinchFun_eq_neck P hL t hs2]
        have hn := pinch_neck_norm P hL t hs2
        have hd := P.hρ_dom t _ (hn.trans (by linarith [P.hρ_pos]))
        exact ⟨(A.log_exp t _ hd).1, by rw [(A.log_exp t _ hd).2]; exact hn⟩
      have hpart2 : u₂s.compactify (t, 2 * (α₂ x : ℝ) - 1) ∈ A.image t ∧
          ‖A.log t (u₂s.compactify (t, 2 * (α₂ x : ℝ) - 1))‖ ≤ P.ρ / 2 := by
        have hρ_ge : -s₁ ≤ 2 * (α₂ x : ℝ) - 1 := by
          rw [hαx]
          have h1 : ((s₁ + 1) / (2 * s₁)) * (1 - (x : ℝ)) ≤ ((s₁ + 1) / (2 * s₁)) * s₁ :=
            mul_le_mul_of_nonneg_left (by linarith [hx.1]) (by positivity)
          have h2 : ((s₁ + 1) / (2 * s₁)) * s₁ = (s₁ + 1) / 2 := by field_simp [hs₁_pos.ne']; ring
          linarith
        dsimp only [FloerCylinderMap.compactify]
        split_ifs with ha hb
        · linarith
        · refine ⟨by rw [← A.center]; exact (A.log_exp t 0 (A.zero t)).1,
            by rw [A.log_center, norm_zero]; linarith [P.hρ_pos]⟩
        · have hρ : -1 < 2 * (α₂ x : ℝ) - 1 ∧ 2 * (α₂ x : ℝ) - 1 < 1 := ⟨not_le.1 ha, not_le.1 hb⟩
          have hs_ge : -1 ≤ (2 * (α₂ x : ℝ) - 1) / (1 - (2 * (α₂ x : ℝ) - 1) ^ 2) :=
            (cylCoord_neg_one_le_iff hρ).2 hρ_ge
          have hLN : P.N + 3 ≤ L := (le_max_right _ _).trans hL
          have harg : P.N ≤ (2 * (α₂ x : ℝ) - 1) / (1 - (2 * (α₂ x : ℝ) - 1) ^ 2) + L := by linarith
          exact P.h₂_small t _ harg
      exact ⟨hpart1.1, hpart2.1, hpart1.2, hpart2.2⟩
  have hγ₂ : γ₂.Homotopy m₂.stage.map.toLoopSpacePath :=
    (hγ₂_tube.trans (path_homotopy_reparam u₂s.toLoopSpacePath α₂ hα₂0 hα₂1)).trans
      (shiftCylinderMap_homotopy m₂.stage.map L)
  -- Assemble `uL ~ uP = γ₂.trans γ₁ ~ u₂.trans u₁`
  exact ⟨h1.trans (hsplit ▸ hγ₂.hcomp hγ₁)⟩

end PreglueClass

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue

end
