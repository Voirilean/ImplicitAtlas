import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails.MapDecay

/-!
# Uniform decay of the preglued maps on the necks

On the near half of a neck the preglued map is the exponential of the cut-off logarithm of the
central map. The central map decays exponentially towards the node, hence so does the preglued map,
with all derivatives and uniformly in the gluing parameter.
-/

noncomputable section

open Set Filter Metric Bundle MeasureTheory
open scoped Topology Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.FibreChart
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails

local instance pregluedManifold (I : Context) : IsManifold 𝓘(ℝ, I.V) ∞ I.X := I.J.ac.manifold

local instance pregluedFinite (I : Context) : FiniteDimensional ℝ I.V := I.J.ac.finite

theorem exists_uniform {P : ℕ → ℝ → Prop} (hmono : ∀ j C C', C ≤ C' → P j C → P j C')
    (h : ∀ j, ∃ C ≥ (0:ℝ), P j C) (m : ℕ) : ∃ C ≥ (0:ℝ), ∀ j ≤ m, P j C := by
  induction m with
  | zero =>
    obtain ⟨C, hC, h0⟩ := h 0
    refine ⟨C, hC, fun j hj => ?_⟩
    rw [Nat.le_zero.1 hj]
    exact h0
  | succ m ih =>
    obtain ⟨C, hC, h1⟩ := ih
    obtain ⟨C', -, h2⟩ := h (m+1)
    refine ⟨max C C', le_max_of_le_left hC, fun j hj => ?_⟩
    rcases Nat.of_le_succ hj with hj' | hj'
    · exact hmono _ _ _ (le_max_left _ _) (h1 j hj')
    · subst hj'
      exact hmono _ _ _ (le_max_right _ _) h2

theorem iteratedFDeriv_congr_open {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f h : E → F} {s : Set E} (hs : IsOpen s) {y : E}
    (hy : y ∈ s) (heq : EqOn f h s) (n : ℕ) :
    iteratedFDeriv ℝ n f y = iteratedFDeriv ℝ n h y := by
  rw [← iteratedFDerivWithin_of_isOpen n hs hy, ← iteratedFDerivWithin_of_isOpen n hs hy]
  exact iteratedFDerivWithin_congr heq hy n

theorem compose_small_le {E G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {Ψ : G → W} {O : Set G} (hO : IsOpen O) (hΨ : ContDiffOn ℝ ∞ Ψ O) {z0 : G}
    (hz0 : z0 ∈ O) (m : ℕ) :
    ∃ r > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ (g : E → G) (s : Set E) (x : E) (z : G) (ε : ℝ),
      IsOpen s → ContDiffOn ℝ ∞ g s → x ∈ s → ‖z - z0‖ ≤ r → ‖g x - z0‖ ≤ r → 0 ≤ ε → ε ≤ r →
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j (fun y => g y - z) x‖ ≤ ε) →
      ∀ n ≤ m, ‖iteratedFDeriv ℝ n (fun y => Ψ (g y) - Ψ z) x‖ ≤ C * ε := by
  have h : ∀ n : ℕ, ∃ r > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ (g : E → G) (s : Set E) (x : E) (z : G) (ε : ℝ),
      IsOpen s → ContDiffOn ℝ ∞ g s → x ∈ s → ‖z - z0‖ ≤ r → ‖g x - z0‖ ≤ r → 0 ≤ ε → ε ≤ r →
      (∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun y => g y - z) x‖ ≤ ε) →
      ‖iteratedFDeriv ℝ n (fun y => Ψ (g y) - Ψ z) x‖ ≤ C * ε :=
    fun n => compose_small (E := E) hO hΨ hz0 n
  induction m with
  | zero =>
    obtain ⟨r, hr, C, hC, h0⟩ := h 0
    refine ⟨r, hr, C, hC, fun g s x z ε hs hg hx hz hgx hε hεr hj n hn => ?_⟩
    rw [Nat.le_zero.1 hn]
    exact h0 g s x z ε hs hg hx hz hgx hε hεr hj
  | succ m ih =>
    obtain ⟨r1, hr1, C1, hC1, h1⟩ := ih
    obtain ⟨r2, hr2, C2, -, h2⟩ := h (m+1)
    refine ⟨min r1 r2, lt_min hr1 hr2, max C1 C2, le_max_of_le_left hC1,
      fun g s x z ε hs hg hx hz hgx hε hεr hj n hn => ?_⟩
    rcases Nat.of_le_succ hn with hn' | hn'
    · refine (h1 g s x z ε hs hg hx (hz.trans (min_le_left _ _)) (hgx.trans (min_le_left _ _)) hε
        (hεr.trans (min_le_left _ _)) (fun j hj' => hj j (hj'.trans (Nat.le_succ _))) n hn').trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hε
    · subst hn'
      refine (h2 g s x z ε hs hg hx (hz.trans (min_le_right _ _)) (hgx.trans (min_le_right _ _)) hε
        (hεr.trans (min_le_right _ _)) hj).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hε

theorem norm_iteratedFDeriv_smul_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {c : E → ℝ} {h : E → F} {s : Set E} (hs : IsOpen s)
    (hc : ContDiffOn ℝ ∞ c s) (hh : ContDiffOn ℝ ∞ h s) {y : E} (hy : y ∈ s) {m : ℕ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hcb : ∀ i ≤ m, ‖iteratedFDeriv ℝ i c y‖ ≤ A)
    (hhb : ∀ i ≤ m, ‖iteratedFDeriv ℝ i h y‖ ≤ B) :
    ∀ n ≤ m, ‖iteratedFDeriv ℝ n (fun z => c z • h z) y‖ ≤ 2^m * A * B := by
  intro n hn
  have e := norm_iteratedFDerivWithin_smul_le (𝕜 := ℝ) (𝕜' := ℝ) hc hh hs.uniqueDiffOn hy (n := n)
    (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen n hs hy] at e
  refine e.trans ?_
  calc _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * (A * B) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [iteratedFDerivWithin_of_isOpen i hs hy, iteratedFDerivWithin_of_isOpen (n-i) hs hy,
          mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hcb i (hi'.trans hn))
          (hhb _ ((Nat.sub_le _ _).trans hn)) (norm_nonneg _) hA) (Nat.cast_nonneg _)
    _ = (2:ℝ)^n * (A * B) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose n
    _ ≤ 2^m * A * B := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hn) (mul_nonneg hA hB)

theorem cutoff_bound (χ : PregluingCutoff) (i : ℕ) :
    ∃ A ≥ (0:ℝ), ∀ x, ‖iteratedFDeriv ℝ i χ.χ x‖ ≤ A := by
  have hc : Continuous (iteratedFDeriv ℝ i χ.χ) :=
    χ.smooth.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc.continuousOn
  have hconst : ∀ (c : ℝ) (O : Set ℝ), IsOpen O → (∀ z ∈ O, χ.χ z = c) → ‖c‖ ≤ 1 →
      ∀ x ∈ O, ‖iteratedFDeriv ℝ i χ.χ x‖ ≤ 1 := by
    intro c O hO h hc1 x hx
    rw [iteratedFDeriv_congr_open (h := fun _ => c) hO hx h i]
    cases i with
    | zero => rwa [norm_iteratedFDeriv_zero]
    | succ k =>
      rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      exact zero_le_one
  refine ⟨max B 1, le_max_of_le_right zero_le_one, fun x => ?_⟩
  by_cases h1 : x < -1
  · refine (hconst 0 (Iio 0) isOpen_Iio (fun z hz => χ.zero_of_nonpos z (le_of_lt hz))
      (by simp) x ?_).trans (le_max_right _ _)
    exact lt_trans h1 (by norm_num)
  by_cases h2 : 2 < x
  · refine (hconst 1 (Ioi 1) isOpen_Ioi (fun z hz => χ.one_of_one_le z (le_of_lt hz))
      (by simp) x ?_).trans (le_max_right _ _)
    exact lt_trans (by norm_num : (1:ℝ) < 2) h2
  exact (hB x ⟨not_lt.1 h1, not_lt.1 h2⟩).trans (le_max_left _ _)

theorem abs_coord_le (v : PlaneCoord) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq]
  apply Real.abs_le_sqrt
  have := Finset.single_le_sum (f := fun j => ‖v j‖^2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)
  simpa only [Real.norm_eq_abs, sq_abs] using this

theorem contDiff_height : ContDiff ℝ ∞ fun y : PlaneCoord => y 1 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff

theorem cutoff_height_bound (χ : PregluingCutoff) (S : ℝ) {i : ℕ} {A : ℝ}
    (hA : ∀ x, ‖iteratedFDeriv ℝ i χ.χ x‖ ≤ A) (y : PlaneCoord) :
    ‖iteratedFDeriv ℝ i (fun z : PlaneCoord => χ.χ (S - z 1)) y‖ ≤ A := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  set L : PlaneCoord →L[ℝ] ℝ := -(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) with hL
  have hLv : ∀ v, L v = -(v 1) := fun v => rfl
  have hLn : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul, hLv, Real.norm_eq_abs, abs_neg]
    exact abs_coord_le v 1
  have h := norm_iteratedFDeriv_affine (E := PlaneCoord) (F := ℝ) (W := ℝ) L
    (β := fun z : PlaneCoord => χ.χ (S - z 1)) (g := fun t => χ.χ (S - y 1 + t)) y isOpen_univ
    (mem_univ _)
    ((χ.smooth.comp (contDiff_const.add contDiff_id)).contDiffOn)
    (Eventually.of_forall fun z => by
      show χ.χ (S - z 1) = χ.χ (S - y 1 + L (z - y))
      rw [hLv]
      congr 1
      show S - z 1 = S - y 1 + -(z 1 - y 1)
      ring) i
  refine h.trans ?_
  rw [iteratedFDeriv_comp_add_left, add_zero]
  calc _ ≤ A * 1 := mul_le_mul (hA _) (pow_le_one₀ (norm_nonneg _) hLn)
        (pow_nonneg (norm_nonneg _) _) hA0
    _ = A := mul_one A

theorem eventually_exp_small {ν : ℝ} (hν : 0 < ν) (M : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ t in atTop, M * Real.exp (-ν * t) ≤ r := by
  have h : Tendsto (fun t => M * Real.exp (-ν * t)) atTop (𝓝 (M * 0)) := by
    refine Tendsto.const_mul M ?_
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hν)
    simpa only [Function.comp_def, neg_mul, id_eq] using this
  rw [mul_zero] at h
  exact h.eventually (Iic_mem_nhds hr)

theorem contMDiff_fibre {I : Context} (x : I.X) :
    ContMDiff 𝓘(ℝ, I.V) 𝓘(ℝ, I.V).tangent ∞ (fun v : I.V => (⟨x, v⟩ : I.TX)) := by
  intro v0
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_const, ?_⟩
  have hx : x ∈ (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V) (M := I.X)) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x
  set L : I.V →L[ℝ] I.V :=
    ((trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V) (M := I.X)) x).continuousLinearEquivAt ℝ x hx :
      TangentSpace 𝓘(ℝ, I.V) x →L[ℝ] I.V) with hL
  have e : (fun v : I.V => (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V) (M := I.X)) x
      (⟨x, v⟩ : I.TX)).2) = fun v => L v := by
    funext v
    rfl
  change ContMDiffAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ∞ (fun v : I.V =>
    (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V) (M := I.X)) x (⟨x, v⟩ : I.TX)).2) v0
  rw [e]
  exact L.contDiff.contMDiff v0

/-- The constant sequence at the centre. -/
def centerSeq {I : Context} {g : G I} (hg : g.Good) : Seq g where
  p _ := 0
  map _ q := g.u 0 q
  pts _ a := ⟨(g.D.S.center.pts a).val, by rw [base_zero hg]; exact (g.D.S.center.pts a).2⟩
  param _ := g.D.S.center.param
  hp := tendsto_const_nhds
  hΩ := Eventually.of_forall fun _ => zero_mem_dom hg

theorem centerSeq_tuple {I : Context} {g : G I} (hg : g.Good) (i : ℕ) :
    (centerSeq hg).tuple i = g.D.S.center := by
  have key : ∀ (t : GWTuple g.D.S.input) (b : g.D.S.P.B), b = t.base →
      ∀ (m : g.D.S.input.family.fibre b → I.X) (pt : _ → g.D.S.input.family.fibre b),
      (∀ (q : g.D.S.input.family.fibre b) (h : q.val ∈ g.D.S.input.family.fibre t.base),
        m q = t.map ⟨q.val, h⟩) →
      (∀ a, (pt a).val = (t.pts a).val) →
      (⟨b, m, pt, t.param⟩ : GWTuple g.D.S.input) = t := by
    intro t b hb m pt hm hpt
    obtain ⟨tb, tm, tp, tpar⟩ := t
    change b = tb at hb
    subst hb
    have h1 : m = tm := funext fun q => hm q q.2
    have h2 : pt = tp := funext fun a => Subtype.ext (hpt a)
    rw [h1, h2]
  refine key g.D.S.center (g.D.base 0) (base_zero hg) _ _ (fun q h => ?_) (fun a => rfl)
  exact hg.2.2.2.2.1.1 ⟨q.val, h⟩ q rfl

/-- The decay of the central map on the neck `j` towards the node. -/
theorem center_decay {I : Context} {g : G I} (hg : g.Good) (j : Fin g.D.N) (b : Bool)
    {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν < 1) :
    ∃ T0 : ℝ, 4 ≤ T0 ∧
      ContDiffOn ℝ ∞ (fun z => chartAt I.V (g.node j) (g.u 0 (g.c.endPt 0 j b z)))
        {y : PlaneCoord | T0 - 3 < y 1} ∧
      (∀ y : PlaneCoord, T0 - 3 < y 1 →
        g.u 0 (g.c.endPt 0 j b y) ∈ (chartAt I.V (g.node j)).source) ∧
      ∀ m : ℕ, ∃ C ≥ (0:ℝ), ∀ y : PlaneCoord, T0 ≤ y 1 →
        ‖iteratedFDeriv ℝ m (fun z => chartAt I.V (g.node j) (g.u 0 (g.c.endPt 0 j b z))
          - chartAt I.V (g.node j) (g.node j)) y‖ ≤ C * Real.exp (-ν * y 1) := by
  have hconv : Tendsto (centerSeq hg).tuple atTop (𝓝 g.D.S.center) :=
    tendsto_const_nhds.congr fun i => (centerSeq_tuple hg i).symm
  have hmod : ∀ᶠ i in atTop, ((centerSeq hg).tuple i).IsModuliPoint g.D.S.input :=
    Eventually.of_forall fun i => (centerSeq_tuple hg i).symm ▸ center_moduli hg
  obtain ⟨T0, hT0, -, hsm, hbd⟩ := map_decay hg (centerSeq hg) hconv hmod j b hν0 hν1
  obtain ⟨i, hi⟩ := hsm.exists
  have hreg : neckReg (((centerSeq hg).p i).1 j) (T0 - 3) = {y : PlaneCoord | T0 - 3 < y 1} := by
    have h0 : ((centerSeq hg).p i).1 j = 0 := rfl
    ext y
    simp [neckReg, h0]
  rw [hreg] at hi
  refine ⟨T0, hT0, hi.1, fun y hy => hi.2 y hy, fun m => ?_⟩
  obtain ⟨C, hC, h⟩ := hbd m
  obtain ⟨k, hk⟩ := h.exists
  refine ⟨C, hC, fun y hy => ?_⟩
  have h0 : ((centerSeq hg).p k).1 j = 0 := rfl
  have h1 := hk y hy (Or.inl h0)
  have e : mapLimit g (centerSeq hg) j b k = chartAt I.V (g.node j) (g.node j) := by
    rw [mapLimit, if_pos h0]
    rfl
  rw [e] at h1
  exact h1

theorem flat_eq_cutoff {I : Context} (g : G I) (p : g.D.P) (j : Fin g.D.N) (b : Bool) (q : ℝ × ℝ)
    (ha : p.1 j ≠ 0) (hq : q.1 ≤ 5 * length (p.1 j)) :
    g.flat p j b q = g.blend.χ (length (p.1 j) - q.1) • g.old j b q := by
  have hflat : g.flat p j b q = pregluedBubbleMap g.blend.χ (length (p.1 j)) (twist (p.1 j))
      (g.old j b) (g.old j (!b)) q := if_neg ha
  rw [hflat, pregluedBubbleMap_eq_flattened_left hq]
  split_ifs with h1 h2
  · rw [g.blend.one_of_one_le _ (by linarith), one_smul]
  · rfl
  · rw [g.blend.zero_of_nonpos _ (by linarith), zero_smul]

/-- The part of the neck with parameter `a` on which the preglued map is estimated. -/
def nearReg (a : ℂ) (T : ℝ) : Set PlaneCoord := {y | T < y 1 ∧ (a = 0 ∨ y 1 < 4 * length a)}

theorem isOpen_nearReg (a : ℂ) (T : ℝ) : IsOpen (nearReg a T) := by
  have hc : Continuous fun y : PlaneCoord => y 1 := contDiff_height.continuous
  by_cases ha : a = 0
  · have e : nearReg a T = {y : PlaneCoord | T < y 1} := by
      ext y
      simp [nearReg, ha]
    rw [e]
    exact isOpen_lt continuous_const hc
  · have e : nearReg a T = {y : PlaneCoord | T < y 1} ∩ {y | y 1 < 4 * length a} := by
      ext y
      simp [nearReg, ha]
    rw [e]
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

set_option maxHeartbeats 1600000 in
theorem preglued_decay {I : Context} {g : G I} (hg : g.Good) (σ : Seq g) (j : Fin g.D.N)
    (b : Bool) {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (m : ℕ) :
    ∃ C ≥ (0:ℝ), ∃ T ≥ (4:ℝ), ∀ᶠ i in atTop,
      ContDiffOn ℝ ∞ (fun z => chartAt I.V (g.node j)
        (g.u (σ.p i) (g.c.endPt (σ.p i) j b z))) (nearReg ((σ.p i).1 j) T) ∧
      (∀ y ∈ nearReg ((σ.p i).1 j) T,
        g.u (σ.p i) (g.c.endPt (σ.p i) j b y) ∈ (chartAt I.V (g.node j)).source) ∧
      ∀ n ≤ m, ∀ y ∈ nearReg ((σ.p i).1 j) T,
        ‖iteratedFDeriv ℝ n (fun z => chartAt I.V (g.node j)
          (g.u (σ.p i) (g.c.endPt (σ.p i) j b z)) - chartAt I.V (g.node j) (g.node j)) y‖ ≤
          C * Real.exp (-ν * y 1) := by
  have : T2Space I.X := I.M.hausdorff
  obtain ⟨T0, hT0, hβsm, hβsrc, hβbd⟩ := center_decay hg j b hν0.le hν1
  obtain ⟨φ, hφdef⟩ : ∃ φ : PartialHomeomorph I.X I.V, φ = chartAt I.V (g.node j) := ⟨_, rfl⟩
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, I.V) ∞ I.X := by
    rw [hφdef]
    exact IsManifold.subset_maximalAtlas (chart_mem_atlas I.V (g.node j))
  have hn : g.node j ∈ φ.source := by
    rw [hφdef]
    exact mem_chart_source I.V (g.node j)
  rw [← hφdef]
  rw [← hφdef] at hβsm hβsrc hβbd
  obtain ⟨A0, hA0⟩ : ∃ A0 : I.V, A0 = φ (g.node j) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : PlaneCoord → I.V,
      β = fun z => φ (g.u 0 (g.c.endPt 0 j b z)) := ⟨_, rfl⟩
  have hβy : ∀ z, β z = φ (g.u 0 (g.c.endPt 0 j b z)) := fun z => by rw [hβ]
  rw [← hβ] at hβsm
  rw [← hA0]
  have hβbd' : ∀ n : ℕ, ∃ C ≥ (0:ℝ), ∀ y : PlaneCoord, T0 ≤ y 1 →
      ‖iteratedFDeriv ℝ n (fun z => β z - A0) y‖ ≤ C * Real.exp (-ν * y 1) := by
    intro n
    rw [hβ, hA0]
    exact hβbd n
  obtain ⟨C0, hC0, hC0b⟩ := exists_uniform
    (P := fun n C => ∀ y : PlaneCoord, T0 ≤ y 1 →
      ‖iteratedFDeriv ℝ n (fun z => β z - A0) y‖ ≤ C * Real.exp (-ν * y 1))
    (fun n C C' hCC h y hy => (h y hy).trans
      (mul_le_mul_of_nonneg_right hCC (Real.exp_pos _).le)) hβbd' m
  -- the logarithm at the node, read in the chart
  obtain ⟨hso, hto, hexp, -, -, hzero, -, -⟩ := hg.2.2.2.1
  have hz := tube_zero g.tube hg.2.2.2.1 (g.node j)
  set LV : I.V → I.V := fun B => g.tube.log (g.node j) (φ.symm B) with hLV
  set OL : Set I.V := φ.target ∩ φ.symm ⁻¹' {x | (g.node j, x) ∈ g.tube.target} with hOL
  have hOLo : IsOpen OL := φ.continuousOn_symm.isOpen_inter_preimage φ.open_target
    (hto.preimage (continuous_const.prod_mk continuous_id))
  have hLVsm : ContDiffOn ℝ ∞ LV OL := by
    have h := contDiffOn_ptLog hg j (N := I.V) hOLo (f := fun _ => g.node j) (h := φ.symm)
      contMDiffOn_const ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mono inter_subset_left)
      (fun B hB => hB.2) (fun _ _ => hz.2.1)
    obtain ⟨e, he⟩ : ∃ e : I.R →L[ℝ] I.V, ∀ v, e v = (g.nodeFrame j).symm v :=
      ⟨(g.nodeFrame j).symm.toLinearMap.toContinuousLinearMap, fun _ => rfl⟩
    refine (e.contDiff.comp_contDiffOn h).congr fun B _ => ?_
    have hpt : ∀ v : I.V, g.tube.pt (g.node j) (g.node j) v = v := (hzero (g.node j)).2.2.2
    show LV B = e (g.nodeFrame j (g.tube.pt (g.node j) (g.node j)
      (g.tube.log (g.node j) (φ.symm B))))
    rw [he, hpt, LinearEquiv.symm_apply_apply]
  have hA0L : A0 ∈ OL := by
    refine ⟨hA0 ▸ φ.map_source hn, ?_⟩
    show (g.node j, φ.symm A0) ∈ g.tube.target
    rw [hA0, φ.left_inv hn]
    exact hz.2.1
  have hLV0 : LV A0 = 0 := by
    show g.tube.log (g.node j) (φ.symm A0) = (0 : I.V)
    rw [hA0, φ.left_inv hn]
    exact hz.2.2
  -- the exponential at the node, read in the chart
  set EV : I.V → I.V := fun v => φ (g.tube.exp (g.node j) v) with hEV
  set OE1 : Set I.V := (fun v : I.V => (⟨g.node j, v⟩ : I.TX)) ⁻¹' g.tube.source with hOE1
  have hOE1o : IsOpen OE1 := hso.preimage (contMDiff_fibre (g.node j)).continuous
  have hexpV : ContMDiffOn 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ∞
      (fun v : I.V => g.tube.exp (g.node j) v) OE1 :=
    hexp.comp (contMDiff_fibre (g.node j)).contMDiffOn (fun v hv => hv)
  set OE : Set I.V := OE1 ∩ (fun v : I.V => g.tube.exp (g.node j) v) ⁻¹' φ.source with hOE
  have hOEo : IsOpen OE := hexpV.continuousOn.isOpen_inter_preimage hOE1o φ.open_source
  have hEVsm : ContDiffOn ℝ ∞ EV OE := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (contMDiffOn_of_mem_maximalAtlas hφ).comp (hexpV.mono inter_subset_left)
      (fun v hv => hv.2)
  have h0E : (0 : I.V) ∈ OE := by
    refine ⟨(hzero (g.node j)).1, ?_⟩
    show g.tube.exp (g.node j) 0 ∈ φ.source
    rw [show g.tube.exp (g.node j) 0 = g.node j from hz.1]
    exact hn
  have hEV0 : EV 0 = A0 := by
    show φ (g.tube.exp (g.node j) 0) = A0
    rw [hA0, show g.tube.exp (g.node j) 0 = g.node j from hz.1]
  -- the constants
  obtain ⟨rL, hrL, CL, hCL, hL⟩ := compose_small_le (E := PlaneCoord) hOLo hLVsm hA0L m
  obtain ⟨rE, hrE, CE, hCE, hE⟩ := compose_small_le (E := PlaneCoord) hOEo hEVsm h0E m
  obtain ⟨r2, hr2, hball⟩ := Metric.isOpen_iff.1 hOEo 0 h0E
  obtain ⟨A, hA, hAb⟩ := exists_uniform
    (P := fun n C => ∀ x, ‖iteratedFDeriv ℝ n g.blend.χ x‖ ≤ C)
    (fun n C C' hCC h x => (h x).trans hCC) (cutoff_bound g.blend) m
  set K : ℝ := 2^m * A * (CL * C0) with hK
  have hK0 : 0 ≤ K := by positivity
  have hev : ∀ᶠ t in atTop, C0 * Real.exp (-ν * t) ≤ rL ∧ K * Real.exp (-ν * t) ≤ rE ∧
      K * Real.exp (-ν * t) ≤ r2 / 2 ∧ T0 ≤ t :=
    (eventually_exp_small hν0 C0 hrL).and ((eventually_exp_small hν0 K hrE).and
      ((eventually_exp_small hν0 K (half_pos hr2)).and (eventually_ge_atTop T0)))
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  have hTT0 : T0 ≤ max T T0 := le_max_right _ _
  refine ⟨max C0 (CE * K), le_max_of_le_left hC0, max T T0, hT0.trans hTT0, ?_⟩
  filter_upwards [σ.hΩ] with i hΩ
  set a : ℂ := (σ.p i).1 j with ha
  set s : Set PlaneCoord := nearReg a (max T T0) with hs
  have hso' : IsOpen s := isOpen_nearReg _ _
  have hy1 : ∀ y ∈ s, T0 ≤ y 1 ∧ T ≤ y 1 := fun y hy =>
    ⟨hTT0.trans (le_of_lt hy.1), (le_max_left _ _).trans (le_of_lt hy.1)⟩
  have hsβ : s ⊆ {y : PlaneCoord | T0 - 3 < y 1} := fun y hy => by
    have := (hy1 y hy).1
    show T0 - 3 < y 1
    linarith
  have hβs : ContDiffOn ℝ ∞ β s := hβsm.mono hsβ
  have hsrc : ∀ y ∈ s, g.u 0 (g.c.endPt 0 j b y) ∈ φ.source := fun y hy => hβsrc y (hsβ hy)
  have hsymm : ∀ y ∈ s, φ.symm (β y) = g.u 0 (g.c.endPt 0 j b y) := fun y hy => by
    rw [hβy, φ.left_inv (hsrc y hy)]
  by_cases ha0 : a = 0
  · have heq : ∀ y ∈ s, g.u (σ.p i) (g.c.endPt (σ.p i) j b y) = g.u 0 (g.c.endPt 0 j b y) := by
      intro y hy
      have := (hy1 y hy).1
      exact collar_u hg hΩ j b (by linarith) (Or.inl ha0)
    have heqφ : EqOn (fun z => φ (g.u (σ.p i) (g.c.endPt (σ.p i) j b z))) β s := fun y hy => by
      show φ (g.u (σ.p i) (g.c.endPt (σ.p i) j b y)) = β y
      rw [heq y hy, hβy]
    refine ⟨hβs.congr heqφ, fun y hy => by rw [heq y hy]; exact hsrc y hy, fun n hn y hy => ?_⟩
    rw [iteratedFDeriv_congr_open (h := fun z => β z - A0) hso' hy
      (fun z hz => by
        show φ (g.u (σ.p i) (g.c.endPt (σ.p i) j b z)) - A0 = β z - A0
        exact congrArg (fun w => w - A0) (heqφ hz)) n]
    exact (hC0b n hn y (hy1 y hy).1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · set S : ℝ := length a with hS
    have hS4 : 4 < S := (((hg.2.2.1.2 _ hΩ).2.2 j).1) ha0
    set κ : PlaneCoord → ℝ := fun z => g.blend.χ (S - z 1) with hκ
    set h : PlaneCoord → I.V := fun z => LV (β z) with hh
    set g1 : PlaneCoord → I.V := fun z => κ z • h z with hg1
    have hmaps : MapsTo β s OL := by
      intro y hy
      refine ⟨?_, ?_⟩
      · rw [hβy]
        exact φ.map_source (hsrc y hy)
      · show (g.node j, φ.symm (β y)) ∈ g.tube.target
        rw [hsymm y hy]
        have := (hy1 y hy).1
        exact node_mem_target hg (zero_mem_dom hg) j b (y := y) ⟨by linarith, Or.inl rfl⟩
    have hhs : ContDiffOn ℝ ∞ h s := hLVsm.comp hβs hmaps
    have hκs : ContDiffOn ℝ ∞ κ s :=
      (g.blend.smooth.comp (contDiff_const.sub contDiff_height)).contDiffOn
    have hg1s : ContDiffOn ℝ ∞ g1 s := hκs.smul hhs
    have hhb : ∀ y ∈ s, ∀ n ≤ m, ‖iteratedFDeriv ℝ n h y‖ ≤ CL * C0 * Real.exp (-ν * y 1) := by
      intro y hy n hn
      have hT' := hT (y 1) (hy1 y hy).2
      have hε0 : 0 ≤ C0 * Real.exp (-ν * y 1) := mul_nonneg hC0 (Real.exp_pos _).le
      have h0 : ‖β y - A0‖ ≤ rL := by
        have h1 := hC0b 0 (Nat.zero_le _) y (hy1 y hy).1
        rw [norm_iteratedFDeriv_zero] at h1
        exact h1.trans hT'.1
      have h2 := hL β s y A0 (C0 * Real.exp (-ν * y 1)) hso' hβs hy
        (by rw [sub_self, norm_zero]; exact hrL.le) h0 hε0 hT'.1
        (fun k hk => hC0b k hk y (hy1 y hy).1) n hn
      have e : (fun z => LV (β z) - LV A0) = h := funext fun z => by rw [hLV0, sub_zero]
      rw [e, ← mul_assoc] at h2
      exact h2
    have hg1b : ∀ y ∈ s, ∀ n ≤ m, ‖iteratedFDeriv ℝ n g1 y‖ ≤ K * Real.exp (-ν * y 1) := by
      intro y hy n hn
      have h1 := norm_iteratedFDeriv_smul_bound hso' hκs hhs hy (m := m) (A := A)
        (B := CL * C0 * Real.exp (-ν * y 1)) hA
        (mul_nonneg (mul_nonneg hCL hC0) (Real.exp_pos _).le)
        (fun k hk => cutoff_height_bound g.blend S (hAb k hk) y) (hhb y hy) n hn
      refine h1.trans (le_of_eq ?_)
      rw [hK]
      ring
    have hg1n : ∀ y ∈ s, ‖g1 y‖ ≤ K * Real.exp (-ν * y 1) := fun y hy => by
      have h1 := hg1b y hy 0 (Nat.zero_le _)
      rwa [norm_iteratedFDeriv_zero] at h1
    have hg1E : MapsTo g1 s OE := by
      intro y hy
      apply hball
      rw [mem_ball_zero_iff]
      have h1 := (hT (y 1) (hy1 y hy).2).2.2.1
      exact lt_of_le_of_lt ((hg1n y hy).trans h1) (half_lt_self hr2)
    have heq : ∀ y ∈ s, g.u (σ.p i) (g.c.endPt (σ.p i) j b y) = g.tube.exp (g.node j) (g1 y) := by
      intro y hy
      have h1 := (hy1 y hy).1
      have h4 : y 1 < 4 * S := by
        rcases hy.2 with h | h
        · exact absurd h ha0
        · exact h
      have hv : valid ((σ.p i).1 j) (y 1) := by
        refine ⟨by linarith, Or.inr ?_⟩
        change y 1 ≤ 6 * S
        linarith
      have hp := ((((hg.2.2.2.2.1.2.2 _ hΩ).2.2.2 j).2) b y hv).1
      have hflat : g.flat (σ.p i) j b (y 1, y 0) = g1 y := by
        rw [flat_eq_cutoff g (σ.p i) j b (y 1, y 0) ha0 (by change y 1 ≤ 5 * S; linarith)]
        have hold : g.old j b (y 1, y 0) = h y := by
          show g.tube.log (g.node j) (g.u 0 (g.c.endPt 0 j b (plane (y 1) (y 0)))) =
            g.tube.log (g.node j) (φ.symm (β y))
          rw [plane_eta, hsymm y hy]
        rw [hold]
      rw [hflat] at hp
      exact hp
    have heqφ : EqOn (fun z => φ (g.u (σ.p i) (g.c.endPt (σ.p i) j b z))) (fun z => EV (g1 z)) s :=
      fun y hy => by
        show φ (g.u (σ.p i) (g.c.endPt (σ.p i) j b y)) = φ (g.tube.exp (g.node j) (g1 y))
        rw [heq y hy]
    refine ⟨(hEVsm.comp hg1s hg1E).congr heqφ, fun y hy => ?_, fun n hn y hy => ?_⟩
    · rw [heq y hy]
      exact (hg1E hy).2
    rw [iteratedFDeriv_congr_open (h := fun z => EV (g1 z) - EV 0) hso' hy
      (fun z hz => by
        show φ (g.u (σ.p i) (g.c.endPt (σ.p i) j b z)) - A0 = EV (g1 z) - EV 0
        rw [hEV0]
        exact congrArg (fun w => w - A0) (heqφ hz)) n]
    have hT' := hT (y 1) (hy1 y hy).2
    have hε0 : 0 ≤ K * Real.exp (-ν * y 1) := mul_nonneg hK0 (Real.exp_pos _).le
    have h2 := hE g1 s y 0 (K * Real.exp (-ν * y 1)) hso' hg1s hy
      (by rw [sub_self, norm_zero]; exact hrE.le)
      (by rw [sub_zero]; exact (hg1n y hy).trans hT'.2.1) hε0 hT'.2.1
      (fun k hk => by
        have e : (fun z => g1 z - 0) = g1 := funext fun z => sub_zero _
        rw [e]
        exact hg1b y hy k hk) n hn
    refine h2.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails
