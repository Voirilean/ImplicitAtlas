import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Back.DirDerivHelpers

/-! # Uniform `C^k` Derivative Bounds for `backNeckMat` (Pardon B.7.3) -/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open Set Topology Filter MeasureTheory AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Back

section NeckUniform

variable {I : Context} (g : G I)

private lemma exists_neckHol_compact_bound
    (U_par K_par : Set (ℝ × PlaneCoord)) (hU_par : IsOpen U_par) (hK_par : IsCompact K_par)
    (hK_sub : K_par ⊆ U_par)
    (H_fun G_fun : G.UnitFrame (I := I) → G.UnitFrame (I := I) → ℝ × PlaneCoord → ℝ)
    (hH_cd : ∀ r c, ContDiffOn ℝ ∞ (H_fun r c) U_par)
    (hG_cd : ∀ r c, ContDiffOn ℝ ∞ (G_fun r c) U_par) (k : ℕ) :
    ∃ B_hol : ℝ, 1 ≤ B_hol ∧
      ∀ w : List (Fin 2), w.length ≤ k → ∀ r c, ∀ q ∈ K_par,
        |dirDerivWordParam w (H_fun r c) q| ≤ B_hol ∧
        |dirDerivWordParam w (G_fun r c) q| ≤ B_hol := by
  let words : Finset (List (Fin 2)) :=
    (Finset.range (k + 1)).biUnion fun l => Finset.univ.image (fun u : Fin l → Fin 2 => List.ofFn u)
  have hmem : ∀ w : List (Fin 2), w.length ≤ k → w ∈ words := fun w hw => by
    simp only [words, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨w.length, Nat.lt_succ_of_le hw, fun m => w.get m, List.ofFn_get w⟩
  choose BH hBH using fun (w : List (Fin 2)) (r c : G.UnitFrame (I := I)) =>
    hK_par.exists_bound_of_continuousOn
      ((contDiffOn_dirDerivWordParam hU_par (hH_cd r c) w).continuousOn.mono hK_sub)
  choose BG hBG using fun (w : List (Fin 2)) (r c : G.UnitFrame (I := I)) =>
    hK_par.exists_bound_of_continuousOn
      ((contDiffOn_dirDerivWordParam hU_par (hG_cd r c) w).continuousOn.mono hK_sub)
  have hterm : ∀ w' r' c', (0 : ℝ) ≤ |BH w' r' c'| + |BG w' r' c'| := fun _ _ _ => by positivity
  refine ⟨1 + ∑ w ∈ words, ∑ r : G.UnitFrame (I := I), ∑ c : G.UnitFrame (I := I),
    (|BH w r c| + |BG w r c|), ?_, fun w hw r c q hq => ?_⟩
  · have : 0 ≤ ∑ w ∈ words, ∑ r : G.UnitFrame (I := I), ∑ c : G.UnitFrame (I := I),
        (|BH w r c| + |BG w r c|) :=
      Finset.sum_nonneg fun w' _ => Finset.sum_nonneg fun r' _ =>
        Finset.sum_nonneg fun c' _ => hterm w' r' c'
    linarith
  · have h1 : |BH w r c| + |BG w r c| ≤ ∑ w' ∈ words, ∑ r' : G.UnitFrame (I := I),
        ∑ c' : G.UnitFrame (I := I), (|BH w' r' c'| + |BG w' r' c'|) := by
      calc |BH w r c| + |BG w r c|
          ≤ ∑ c' : G.UnitFrame (I := I), (|BH w r c'| + |BG w r c'|) :=
            Finset.single_le_sum (fun c' _ => hterm w r c') (Finset.mem_univ c)
        _ ≤ ∑ r' : G.UnitFrame (I := I), ∑ c' : G.UnitFrame (I := I), (|BH w r' c'| + |BG w r' c'|) :=
            Finset.single_le_sum (fun r' _ => Finset.sum_nonneg fun c' _ => hterm w r' c') (Finset.mem_univ r)
        _ ≤ ∑ w' ∈ words, ∑ r' : G.UnitFrame (I := I), ∑ c' : G.UnitFrame (I := I),
              (|BH w' r' c'| + |BG w' r' c'|) :=
            Finset.single_le_sum (fun w' _ => Finset.sum_nonneg fun r' _ =>
              Finset.sum_nonneg fun c' _ => hterm w' r' c') (hmem w hw)
    have hHq : |dirDerivWordParam w (H_fun r c) q| ≤ BH w r c := by
      simpa [Real.norm_eq_abs] using hBH w r c q hq
    have hGq : |dirDerivWordParam w (G_fun r c) q| ≤ BG w r c := by
      simpa [Real.norm_eq_abs] using hBG w r c q hq
    exact ⟨by linarith [le_abs_self (BH w r c), abs_nonneg (BG w r c)],
           by linarith [le_abs_self (BG w r c), abs_nonneg (BH w r c)]⟩

private lemma backHolonomy_contDiffOn (hg : g.Good) (j : Fin g.D.N) (b : Bool)
    {r₀ : ℝ} (hr₀_pos : 0 < r₀)
    (hmodel_cd : ∀ r c : G.UnitFrame (I := I),
      ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => backHolonomyModel g j b q.1 q.2 (Pi.single c 1) r)
        (Ioo (-(1 : ℝ) / 2) (3 / 2) ×ˢ Metric.ball (0 : ℂ) r₀))
    {p : g.D.P} (hp : p ∈ g.D.Ω) (ha : p.1 j ≠ 0)
    (hS4 : 4 < length (p.1 j)) (hSlog : 1 - Real.log (r₀ / Real.exp 2 / 2) ≤ length (p.1 j)) :
    ∀ r c : G.UnitFrame (I := I),
      ContDiffOn ℝ ∞ (fun y => backHolonomy g p j b y (Pi.single c 1) r)
        {y : PlaneCoord | 0 < y 1 ∧ y 1 < 4 * length (p.1 j)} := by
  set r₁ : ℝ := r₀ / Real.exp 2
  have hr₁_pos : 0 < r₁ := div_pos hr₀_pos (Real.exp_pos 2)
  set S := length (p.1 j)
  intro r c y hy
  by_cases h1 : y 1 < S - 1
  · have hopen : IsOpen {z : PlaneCoord | 0 < z 1 ∧ z 1 < S - 1} :=
      (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous).inter (isOpen_lt (EuclideanSpace.proj 1).continuous continuous_const)
    have heq : (fun z => backHolonomy g p j b z (Pi.single c 1) r) =ᶠ[𝓝 y] fun _ => (Pi.single c (1 : ℝ) : I.R) r := by
      filter_upwards [hopen.mem_nhds ⟨hy.1, h1⟩] with z hz
      rw [backHolonomy_eq_id_of_le g hg hp j ha b hz.1.le hz.2.le]; rfl
    exact (contDiffAt_const.congr_of_eventuallyEq heq).contDiffWithinAt
  · push_neg at h1
    have hopen : IsOpen {z : PlaneCoord | S - 3 / 2 < z 1 ∧ z 1 < 4 * S} :=
      (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous).inter (isOpen_lt (EuclideanSpace.proj 1).continuous continuous_const)
    have heq : (fun z => backHolonomy g p j b z (Pi.single c 1) r) =ᶠ[𝓝 y]
        fun z => backHolonomyModel g j b (g.blend.χ (S - z 1)) (disc z) (Pi.single c 1) r := by
      filter_upwards [hopen.mem_nhds ⟨by linarith, hy.2⟩] with z hz
      rw [backHolonomy_eq_model g hg hp j ha b (by linarith) hz.2.le]
    have hcd_rhs : ContDiffAt ℝ ∞
        (fun z => backHolonomyModel g j b (g.blend.χ (S - z 1)) (disc z) (Pi.single c 1) r) y := by
      have h1' : ContDiffAt ℝ ∞ (fun z : PlaneCoord => g.blend.χ (S - z 1)) y :=
        (g.blend.smooth.comp (contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)).contDiffAt
      have hmem_m : (g.blend.χ (S - y 1), disc y) ∈ Ioo (-(1 : ℝ) / 2) (3 / 2) ×ˢ Metric.ball (0 : ℂ) r₀ := by
        refine ⟨⟨by linarith [g.blend.nonneg (S - y 1)], by linarith [g.blend.le_one (S - y 1)]⟩, ?_⟩
        rw [Metric.mem_ball, dist_zero_right, norm_disc]
        calc Real.exp (-y 1) ≤ Real.exp (Real.log (r₁ / 2) + 1) := Real.exp_le_exp.mpr (by linarith)
          _ = (r₁ / 2) * Real.exp 1 := by rw [Real.exp_add, Real.exp_log (half_pos hr₁_pos)]
          _ < r₁ * Real.exp 2 := by nlinarith [Real.exp_pos 1, Real.exp_lt_exp.mpr (show (1 : ℝ) < 2 by norm_num)]
          _ = r₀ := div_mul_cancel₀ r₀ (Real.exp_pos 2).ne'
      exact ((hmodel_cd r c).contDiffAt ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds hmem_m)).comp y
        (h1'.prod contDiff_disc.contDiffAt)
    exact (hcd_rhs.congr_of_eventuallyEq heq).contDiffWithinAt

private lemma backHolonomy_dirDerivWord_le (hg : g.Good) (j : Fin g.D.N) (b : Bool) (k : ℕ)
    {r₁ B_hol : ℝ} (hB_hol1 : 1 ≤ B_hol)
    (U_par K_par : Set (ℝ × PlaneCoord)) (K_z : Set PlaneCoord)
    (hU_par : IsOpen U_par) (hK_sub : K_par ⊆ U_par)
    (hK_par_def : K_par = Icc 0 (r₁ / 2) ×ˢ K_z)
    (hK_z_def : K_z = (fun p : ℝ × ℝ => !₂[p.1, p.2]) '' (Icc 0 1 ×ˢ Icc (-(3 : ℝ) / 2) (1 / 2)))
    (H_fun G_fun : G.UnitFrame (I := I) → G.UnitFrame (I := I) → ℝ × PlaneCoord → ℝ)
    (hH_def : ∀ r c q, H_fun r c q = backHolonomyModel g j b (g.blend.χ (-q.2 1)) (q.1 • disc q.2) (Pi.single c 1) r)
    (hG_def : ∀ r c q, G_fun r c q = backHolonomyModel g j b 0 (q.1 • disc q.2) (Pi.single c 1) r)
    (hH_cd : ∀ r c, ContDiffOn ℝ ∞ (H_fun r c) U_par)
    (hG_cd : ∀ r c, ContDiffOn ℝ ∞ (G_fun r c) U_par)
    (hHG_bd : ∀ w : List (Fin 2), w.length ≤ k → ∀ r c, ∀ q ∈ K_par,
      |dirDerivWordParam w (H_fun r c) q| ≤ B_hol ∧ |dirDerivWordParam w (G_fun r c) q| ≤ B_hol)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (ha : p.1 j ≠ 0)
    (hS4 : 4 < length (p.1 j)) (hεS : Real.exp (-length (p.1 j)) ≤ r₁ / 2) :
    ∀ w : List (Fin 2), w.length ≤ k →
      ∀ y : PlaneCoord, 0 < y 1 → y 1 < 3 * length (p.1 j) + 2 →
        ∀ r c : G.UnitFrame (I := I),
          |dirDerivWord w (fun z => backHolonomy g p j b z (Pi.single c 1) r) y| ≤ B_hol := by
  set S := length (p.1 j)
  set U_strip : Set PlaneCoord := {y : PlaneCoord | 0 < y 1 ∧ y 1 < 4 * S}
  have hU_strip : IsOpen U_strip := (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous).inter
    (isOpen_lt (EuclideanSpace.proj 1).continuous continuous_const)
  intro w hw y hy0 hy1 r c
  by_cases h1 : y 1 < S - 1
  · have hopen : IsOpen {z : PlaneCoord | 0 < z 1 ∧ z 1 < S - 1} :=
      (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous).inter (isOpen_lt (EuclideanSpace.proj 1).continuous continuous_const)
    have heq : (fun z => backHolonomy g p j b z (Pi.single c 1) r) =ᶠ[𝓝 y] fun _ => (Pi.single c (1 : ℝ) : I.R) r := by
      filter_upwards [hopen.mem_nhds ⟨hy0, h1⟩] with z hz
      rw [backHolonomy_eq_id_of_le g hg hp j ha b hz.1.le hz.2.le]; rfl
    rw [dirDerivWord_eq_of_eventuallyEq heq w, dirDerivWord_const]
    split_ifs
    · by_cases hrc : r = c <;> simp [Pi.single_apply, hrc] <;> linarith
    · simp; linarith
  · by_cases h2 : y 1 ≤ S + 1 / 2
    · push_neg at h1
      set m : ℤ := ⌊y 0⌋
      set z₀ : PlaneCoord := !₂[y 0 - m, y 1 - S]
      let v : PlaneCoord := (-(m : ℝ)) • planeDir 0 + (-S) • planeDir 1
      have hz₀ : z₀ ∈ K_z := by
        rw [hK_z_def]
        exact ⟨(y 0 - m, y 1 - S),
          ⟨⟨by dsimp only; linarith [Int.floor_le (y 0)], by dsimp only; linarith [Int.lt_floor_add_one (y 0)]⟩,
           ⟨by dsimp only; linarith, by dsimp only; linarith⟩⟩, rfl⟩
      have hq : (Real.exp (-S), z₀) ∈ K_par := by
        rw [hK_par_def]; exact ⟨⟨(Real.exp_pos _).le, hεS⟩, hz₀⟩
      have heq : (fun z => backHolonomy g p j b z (Pi.single c 1) r) =ᶠ[𝓝 y]
          fun z => H_fun r c (Real.exp (-S), z + v) := by
        filter_upwards [hU_strip.mem_nhds ⟨hy0, by linarith⟩] with z hz
        rw [backHolonomy_eq_model g hg hp j ha b hz.1.le hz.2.le]
        have hsc : Real.exp (-S) • disc (z + v) = disc z := by
          have := disc_add_shift (z + v) m S
          have hcan : z + v + (m : ℝ) • planeDir 0 + S • planeDir 1 = z := by
            dsimp only [v]; simp only [neg_smul]; abel
          rw [hcan] at this; exact this.symm
        have harg : -((z + v) 1) = S - z 1 := by
          simp [v, planeDir_zero_apply, planeDir_one_apply]; ring
        rw [hH_def, hsc, harg]
      rw [dirDerivWord_eq_of_eventuallyEq heq w,
        dirDerivWord_comp_add_right v w (fun z => H_fun r c (Real.exp (-S), z)) y]
      have hyz : y + v = z₀ := by
        ext i; fin_cases i <;> simp [z₀, v, planeDir_zero_apply, planeDir_one_apply] <;> ring
      rw [hyz, ← dirDerivWordParam_eq hU_par (hH_cd r c) w (hK_sub hq)]
      exact (hHG_bd w hw r c (Real.exp (-S), z₀) hq).1
    · push_neg at h2
      set m : ℤ := ⌊y 0⌋
      set t : ℝ := y 1
      set z₀ : PlaneCoord := !₂[y 0 - m, 0]
      let v : PlaneCoord := (-(m : ℝ)) • planeDir 0 + (-t) • planeDir 1
      have hz₀ : z₀ ∈ K_z := by
        rw [hK_z_def]
        exact ⟨(y 0 - m, 0),
          ⟨⟨by dsimp only; linarith [Int.floor_le (y 0)], by dsimp only; linarith [Int.lt_floor_add_one (y 0)]⟩,
           ⟨by dsimp only; norm_num, by dsimp only; norm_num⟩⟩, rfl⟩
      have hεt : Real.exp (-t) ≤ r₁ / 2 := (Real.exp_le_exp.mpr (by linarith)).trans hεS
      have hq : (Real.exp (-t), z₀) ∈ K_par := by
        rw [hK_par_def]; exact ⟨⟨(Real.exp_pos _).le, hεt⟩, hz₀⟩
      have hopen : IsOpen {z : PlaneCoord | S < z 1 ∧ z 1 < 4 * S} :=
        (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous).inter
          (isOpen_lt (EuclideanSpace.proj 1).continuous continuous_const)
      have heq : (fun z => backHolonomy g p j b z (Pi.single c 1) r) =ᶠ[𝓝 y]
          fun z => G_fun r c (Real.exp (-t), z + v) := by
        filter_upwards [hopen.mem_nhds ⟨by linarith, by linarith⟩] with z hz
        rw [backHolonomy_eq_model g hg hp j ha b (by linarith) hz.2.le,
          g.blend.zero_of_nonpos _ (by linarith [hz.1])]
        have hsc : Real.exp (-t) • disc (z + v) = disc z := by
          have := disc_add_shift (z + v) m t
          have hcan : z + v + (m : ℝ) • planeDir 0 + t • planeDir 1 = z := by
            dsimp only [v]; simp only [neg_smul]; abel
          rw [hcan] at this; exact this.symm
        rw [hG_def, hsc]
      rw [dirDerivWord_eq_of_eventuallyEq heq w,
        dirDerivWord_comp_add_right v w (fun z => G_fun r c (Real.exp (-t), z)) y]
      have hyz : y + v = z₀ := by
        ext i; fin_cases i
        · simp [z₀, v, planeDir_zero_apply, planeDir_one_apply]; ring
        · simp [z₀, v, t, planeDir_zero_apply, planeDir_one_apply]
      rw [hyz, ← dirDerivWordParam_eq hU_par (hG_cd r c) w (hK_sub hq)]
      exact (hHG_bd w hw r c (Real.exp (-t), z₀) hq).2

private lemma neckHol_model_setup (j : Fin g.D.N) (b : Bool)
    {r₀ : ℝ} (hr₀_pos : 0 < r₀)
    (hmodel_cd : ∀ r c : G.UnitFrame (I := I),
      ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => backHolonomyModel g j b q.1 q.2 (Pi.single c 1) r)
        (Ioo (-(1 : ℝ) / 2) (3 / 2) ×ˢ Metric.ball (0 : ℂ) r₀)) :
    let r₁ : ℝ := r₀ / Real.exp 2
    let U_par : Set (ℝ × PlaneCoord) := Ioo (-r₁) r₁ ×ˢ {z : PlaneCoord | -2 < z 1 ∧ z 1 < 1}
    let K_z : Set PlaneCoord := (fun p : ℝ × ℝ => !₂[p.1, p.2]) '' (Icc 0 1 ×ˢ Icc (-(3 : ℝ) / 2) (1 / 2))
    let K_par : Set (ℝ × PlaneCoord) := Icc 0 (r₁ / 2) ×ˢ K_z
    IsOpen U_par ∧ IsCompact K_par ∧ K_par ⊆ U_par ∧
      (∀ r c : G.UnitFrame (I := I),
        ContDiffOn ℝ ∞
          (fun q : ℝ × PlaneCoord => backHolonomyModel g j b (g.blend.χ (-q.2 1)) (q.1 • disc q.2) (Pi.single c 1) r)
          U_par) ∧
      (∀ r c : G.UnitFrame (I := I),
        ContDiffOn ℝ ∞
          (fun q : ℝ × PlaneCoord => backHolonomyModel g j b 0 (q.1 • disc q.2) (Pi.single c 1) r)
          U_par) := by
  intro r₁ U_par K_z K_par
  have hr₁_pos : 0 < r₁ := div_pos hr₀_pos (Real.exp_pos 2)
  have hU_par : IsOpen U_par := isOpen_Ioo.prod ((isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous).inter
    (isOpen_lt (EuclideanSpace.proj 1).continuous continuous_const))
  have hpair_cont : Continuous (fun p : ℝ × ℝ => (!₂[p.1, p.2] : PlaneCoord)) := by
    have heq : (fun p : ℝ × ℝ => (!₂[p.1, p.2] : PlaneCoord)) =
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘ (fun p : ℝ × ℝ => ![p.1, p.2]) := by ext p i; fin_cases i <;> rfl
    rw [heq]; refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
    rw [continuous_pi_iff]; intro i; fin_cases i <;> [exact continuous_fst; exact continuous_snd]
  have hK_par : IsCompact K_par := isCompact_Icc.prod ((isCompact_Icc.prod isCompact_Icc).image hpair_cont)
  have hK_sub : K_par ⊆ U_par := by
    rintro ⟨ε, z⟩ ⟨⟨hε0, hε1⟩, ⟨⟨t, s⟩, ⟨_, hs⟩, rfl⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, by simp; constructor <;> linarith [hs.1, hs.2]⟩
  have h2_cd : ContDiffOn ℝ ∞ (fun q : ℝ × PlaneCoord => q.1 • disc q.2) U_par :=
    contDiff_fst.contDiffOn.smul (contDiff_disc.comp contDiff_snd).contDiffOn
  have hball : ∀ q ∈ U_par, q.1 • disc q.2 ∈ Metric.ball (0 : ℂ) r₀ := fun q hq => by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, norm_disc]
    calc |q.1| * Real.exp (-q.2 1) < r₁ * Real.exp 2 :=
          mul_lt_mul'' (abs_lt.mpr hq.1) (Real.exp_lt_exp.mpr (by linarith [hq.2.1])) (abs_nonneg _) (Real.exp_pos _).le
      _ = r₀ := div_mul_cancel₀ r₀ (Real.exp_pos 2).ne'
  refine ⟨hU_par, hK_par, hK_sub, fun r c => ?_, fun r c => ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × PlaneCoord => g.blend.χ (-q.2 1)) U_par :=
      (g.blend.smooth.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd).neg).contDiffOn
    change ContDiffOn ℝ ∞
      ((fun p : ℝ × ℂ => backHolonomyModel g j b p.1 p.2 (Pi.single c 1) r) ∘
        fun q : ℝ × PlaneCoord => (g.blend.χ (-q.2 1), q.1 • disc q.2)) U_par
    exact (hmodel_cd r c).comp (h1.prod h2_cd)
      fun q hq => ⟨⟨by linarith [g.blend.nonneg (-q.2 1)], by linarith [g.blend.le_one (-q.2 1)]⟩, hball q hq⟩
  · change ContDiffOn ℝ ∞
      ((fun p : ℝ × ℂ => backHolonomyModel g j b p.1 p.2 (Pi.single c 1) r) ∘
        fun q : ℝ × PlaneCoord => ((0 : ℝ), q.1 • disc q.2)) U_par
    exact (hmodel_cd r c).comp (contDiffOn_const.prod h2_cd) fun q hq => ⟨by norm_num, hball q hq⟩

private lemma exists_backHolonomy_uniform_bound (hg : g.Good) (j : Fin g.D.N) (b : Bool) (k : ℕ) :
    ∃ S₀ B_hol : ℝ, 4 < S₀ ∧ 1 ≤ B_hol ∧
      ∀ p ∈ g.D.Ω, p.1 j ≠ 0 → S₀ ≤ length (p.1 j) →
        (∀ r c : G.UnitFrame (I := I),
          ContDiffOn ℝ ∞ (fun y => backHolonomy g p j b y (Pi.single c 1) r)
            {y : PlaneCoord | 0 < y 1 ∧ y 1 < 4 * length (p.1 j)}) ∧
        (∀ w : List (Fin 2), w.length ≤ k →
          ∀ y : PlaneCoord, 0 < y 1 → y 1 < 3 * length (p.1 j) + 2 →
            ∀ r c : G.UnitFrame (I := I),
              |dirDerivWord w (fun z => backHolonomy g p j b z (Pi.single c 1) r) y| ≤ B_hol) := by
  obtain ⟨r₀, hr₀_pos, _, hmodel_cd⟩ := exists_radius_backHolonomyModel g hg j b
  set r₁ : ℝ := r₀ / Real.exp 2
  have hr₁_pos : 0 < r₁ := div_pos hr₀_pos (Real.exp_pos 2)
  set S₀ : ℝ := max 5 (1 - Real.log (r₁ / 2))
  have hS₀_gt4 : 4 < S₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hS₀_log : 1 - Real.log (r₁ / 2) ≤ S₀ := le_max_right _ _
  obtain ⟨hU_par, hK_par, hK_sub, hH_cd, hG_cd⟩ := neckHol_model_setup g j b hr₀_pos hmodel_cd
  obtain ⟨B_hol, hB_hol1, hHG_bd⟩ := exists_neckHol_compact_bound _ _ hU_par hK_par hK_sub _ _ hH_cd hG_cd k
  refine ⟨S₀, B_hol, hS₀_gt4, hB_hol1, fun p hp ha hS => ?_⟩
  have hεS : Real.exp (-length (p.1 j)) ≤ r₁ / 2 := by
    have : -length (p.1 j) ≤ Real.log (r₁ / 2) := by linarith
    calc Real.exp (-length (p.1 j)) ≤ Real.exp (Real.log (r₁ / 2)) := Real.exp_le_exp.mpr this
      _ = r₁ / 2 := Real.exp_log (half_pos hr₁_pos)
  exact ⟨backHolonomy_contDiffOn g hg j b hr₀_pos hmodel_cd hp ha (by linarith) (by linarith),
    backHolonomy_dirDerivWord_le g hg j b k hB_hol1 _ _ _ hU_par hK_sub
      rfl rfl _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl) hH_cd hG_cd hHG_bd hp ha (by linarith) hεS⟩

private lemma abs_list_sum_le : ∀ L : List ℝ, |L.sum| ≤ (L.map abs).sum
  | [] => by simp
  | a :: t => by simpa [List.sum_cons, List.map_cons] using (abs_add_le a t.sum).trans (add_le_add_left (abs_list_sum_le t) _)

private lemma list_sum_le_const {α : Type*} (f : α → ℝ) (c : ℝ) :
    ∀ L : List α, (∀ x ∈ L, f x ≤ c) → (L.map f).sum ≤ (L.length : ℝ) * c
  | [], _ => by simp
  | a :: t, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [h a (List.mem_cons_self _ _), list_sum_le_const f c t (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private lemma wordSplits_len : ∀ w : List (Fin 2), (wordSplits w).length = 2 ^ w.length
  | [] => rfl
  | _ :: w => by
    simp [wordSplits, Function.comp_def, List.map_const', List.sum_replicate, smul_eq_mul,
      wordSplits_len w, pow_succ, two_mul]

/-- Uniform `C^∞` smoothness and `p`-independent `dirDerivWord` bounds for `backNeckMat g p j b`. -/
theorem exists_neck_uniform_bound (hg : g.Good) (j : Fin g.D.N) (b : Bool) :
    ∃ S₀ B : ℝ, 4 < S₀ ∧ 1 ≤ B ∧
      ∀ p ∈ g.D.Ω, p.1 j ≠ 0 → S₀ ≤ length (p.1 j) →
        (∀ r c, ContDiffOn ℝ ∞ (fun y => backNeckMat g p j b y r c) {y : PlaneCoord | 0 < y 1 ∧ y 1 < 4 * length (p.1 j)}) ∧
        (∀ w : List (Fin 2), w.length ≤ g.D.k - 1 → ∀ y : PlaneCoord, 0 < y 1 → y 1 < 3 * length (p.1 j) + 2 →
          ∀ r c, |dirDerivWord w (fun z => backNeckMat g p j b z r c) y| ≤ B) := by
  set k := g.D.k - 1
  obtain ⟨S₀, B_hol, hS₀_gt4, hB_hol1, hhol⟩ := exists_backHolonomy_uniform_bound g hg j b k
  obtain ⟨B_cut, hB_cut1, hB_cut⟩ := exists_cut_dirDerivWord_bound g k
  set B : ℝ := (2 ^ k : ℝ) * B_cut * B_hol
  have hB1 : 1 ≤ B := by
    have h2k : (1 : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have hcb : 1 ≤ B_cut * B_hol := by nlinarith
    dsimp only [B]; nlinarith
  refine ⟨S₀, B, hS₀_gt4, hB1, fun p hp ha hS => ?_⟩
  obtain ⟨hhol_cd, hhol_bd⟩ := hhol p hp ha hS
  set S := length (p.1 j)
  set U_strip : Set PlaneCoord := {y : PlaneCoord | 0 < y 1 ∧ y 1 < 4 * S}
  have hU_strip : IsOpen U_strip := (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous).inter
    (isOpen_lt (EuclideanSpace.proj 1).continuous continuous_const)
  have hcut_cd : ContDiffOn ℝ ∞ (fun y : PlaneCoord => g.cut.b (y 1 - 3 * S)) U_strip :=
    (g.cut.smooth.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const)).contDiffOn
  refine ⟨fun r c => ?_, fun w hw y hy0 hy1 r c => ?_⟩
  · unfold backNeckMat; split_ifs
    · exact hcut_cd.mul (hhol_cd r.2 c.2)
    · exact contDiffOn_const
  · unfold backNeckMat; split_ifs
    · rw [dirDerivWord_mul hU_strip hcut_cd (hhol_cd r.2 c.2) w ⟨hy0, by linarith⟩]
      have htri : |((wordSplits w).map fun q =>
          dirDerivWord q.1 (fun z => g.cut.b (z 1 - 3 * S)) y *
          dirDerivWord q.2 (fun z => backHolonomy g p j b z (Pi.single c.2 1) r.2) y).sum| ≤
          ((wordSplits w).length : ℝ) * (B_cut * B_hol) := by
        refine (abs_list_sum_le _).trans ?_; rw [List.map_map]
        refine list_sum_le_const _ _ (wordSplits w) fun q hq => ?_
        have hlen := wordSplits_length_sum w q hq; rw [Function.comp_apply, abs_mul]
        exact mul_le_mul (hB_cut S q.1 (by omega) y) (hhol_bd q.2 (by omega) y hy0 hy1 r.2 c.2) (abs_nonneg _) (by linarith)
      rw [wordSplits_len] at htri
      have h2k : ((2 ^ w.length : ℕ) : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hw
      calc _ ≤ ((2 ^ w.length : ℕ) : ℝ) * (B_cut * B_hol) := htri
        _ ≤ (2 ^ k : ℝ) * (B_cut * B_hol) := mul_le_mul_of_nonneg_right h2k (by positivity)
        _ = B := by dsimp only [B]; ring
    · rw [dirDerivWord_const]; split_ifs <;> simp <;> linarith

end NeckUniform

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Back
