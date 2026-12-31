import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Back.NeckModel

/-!
# `dirDerivWord` Calculus Helpers and Cutoff Derivative Bounds (Pardon B.7.3)

Provides translation invariance, local equality, constant rule, Leibniz rule, parameterized
`dirDerivWordParam`, `disc` periodicity/scaling, and uniform derivative bounds for `g.cut.b`.
-/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open Set Topology Filter MeasureTheory AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Back

section DirDerivHelpers

/-- Translation invariance of `dirDerivWord`. -/
theorem dirDerivWord_comp_add_right (v : PlaneCoord) :
    ∀ (w : List (Fin 2)) (f : PlaneCoord → ℝ) (z : PlaneCoord),
      dirDerivWord w (fun y => f (y + v)) z = dirDerivWord w f (z + v)
  | [], _, _ => rfl
  | d :: w, f, z => by
    have ih : dirDerivWord w (fun y => f (y + v)) = fun y => dirDerivWord w f (y + v) :=
      funext (dirDerivWord_comp_add_right v w f)
    simp only [dirDerivWord, ih]
    rw [fderiv_comp_add_right]

/-- `dirDerivWord` depends only on the germ at `z`. -/
theorem dirDerivWord_eq_of_eventuallyEq {f₁ f₂ : PlaneCoord → ℝ} {z : PlaneCoord}
    (h : f₁ =ᶠ[𝓝 z] f₂) : ∀ w : List (Fin 2), dirDerivWord w f₁ z = dirDerivWord w f₂ z
  | [] => h.eq_of_nhds
  | d :: w => by
    have hnhds : dirDerivWord w f₁ =ᶠ[𝓝 z] dirDerivWord w f₂ := by
      filter_upwards [h.eventually_nhds] with y hy
      exact dirDerivWord_eq_of_eventuallyEq hy w
    simp only [dirDerivWord, hnhds.fderiv_eq]

theorem dirDerivWord_const (c : ℝ) (z : PlaneCoord) :
    ∀ w : List (Fin 2), dirDerivWord w (fun _ => c) z = if w = [] then c else 0
  | [] => rfl
  | d :: w => by
    have ih : dirDerivWord w (fun _ => c) = fun _ => if w = [] then c else 0 :=
      funext fun y => dirDerivWord_const c y w
    simp [dirDerivWord, ih, fderiv_const]

/-- Leibniz rule for `dirDerivWord` of a pointwise product of `C^∞` functions on an open set. -/
theorem dirDerivWord_mul {U : Set PlaneCoord} (hU : IsOpen U) {a b : PlaneCoord → ℝ}
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    ∀ (w : List (Fin 2)) {z : PlaneCoord}, z ∈ U →
      dirDerivWord w (fun y => a y * b y) z =
        ((wordSplits w).map fun q => dirDerivWord q.1 a z * dirDerivWord q.2 b z).sum
  | [], z, _ => by simp [dirDerivWord, wordSplits]
  | d :: w, z, hz => by
    have heq : dirDerivWord w (fun y => a y * b y) =ᶠ[𝓝 z]
        fun y => ((wordSplits w).map fun q => dirDerivWord q.1 a y * dirDerivWord q.2 b y).sum := by
      filter_upwards [hU.mem_nhds hz] with y hy
      exact dirDerivWord_mul hU ha hb w hy
    simp only [dirDerivWord, heq.fderiv_eq]
    rw [wordSplits_cons_map_sum]
    have hlist : ∀ L : List (List (Fin 2) × List (Fin 2)),
        fderiv ℝ (fun y => (L.map fun q => dirDerivWord q.1 a y * dirDerivWord q.2 b y).sum) z (planeDir d) =
        (L.map fun q =>
          dirDerivWord (d :: q.1) a z * dirDerivWord q.2 b z +
          dirDerivWord q.1 a z * dirDerivWord (d :: q.2) b z).sum := by
      intro L
      induction L with
      | nil => simp [fderiv_const]
      | cons q t ih =>
        have hqa : DifferentiableAt ℝ (dirDerivWord q.1 a) z :=
          ((contDiffOn_dirDerivWord hU ha q.1).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
        have hqb : DifferentiableAt ℝ (dirDerivWord q.2 b) z :=
          ((contDiffOn_dirDerivWord hU hb q.2).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
        have hq : DifferentiableAt ℝ (fun y => dirDerivWord q.1 a y * dirDerivWord q.2 b y) z :=
          hqa.mul hqb
        have ht : DifferentiableAt ℝ
            (fun y => (t.map fun p => dirDerivWord p.1 a y * dirDerivWord p.2 b y).sum) z := by
          clear ih
          induction t with
          | nil => exact differentiableAt_const 0
          | cons p ps ihps =>
            simp only [List.map_cons, List.sum_cons]
            exact (((contDiffOn_dirDerivWord hU ha p.1).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp) |>.mul
              (((contDiffOn_dirDerivWord hU hb p.2).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))).add ihps
        simp only [List.map_cons, List.sum_cons]
        rw [fderiv_add hq ht, ContinuousLinearMap.add_apply, ih,
          fderiv_mul hqa hqb, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
        simp only [dirDerivWord]; ring
    exact hlist (wordSplits w)

/-- Parameterized directional derivative along `PlaneCoord` in `ℝ × PlaneCoord`. -/
def dirDerivWordParam : List (Fin 2) → (ℝ × PlaneCoord → ℝ) → ℝ × PlaneCoord → ℝ
  | [], H => H
  | d :: w, H => fun q => fderiv ℝ (dirDerivWordParam w H) q (0, planeDir d)

theorem contDiffOn_dirDerivWordParam {U : Set (ℝ × PlaneCoord)} (hU : IsOpen U)
    {H : ℝ × PlaneCoord → ℝ} (hH : ContDiffOn ℝ ∞ H U) :
    ∀ w : List (Fin 2), ContDiffOn ℝ ∞ (dirDerivWordParam w H) U
  | [] => hH
  | d :: w => by
    have hw := contDiffOn_dirDerivWordParam hU hH w
    have hfd := hw.fderivWithin hU.uniqueDiffOn (m := ∞) (by simp)
    exact (hfd.congr fun q hq => (fderivWithin_of_isOpen hU hq).symm).clm_apply contDiffOn_const

theorem dirDerivWordParam_eq {U : Set (ℝ × PlaneCoord)} (hU : IsOpen U)
    {H : ℝ × PlaneCoord → ℝ} (hH : ContDiffOn ℝ ∞ H U) :
    ∀ (w : List (Fin 2)) {ε : ℝ} {z : PlaneCoord}, (ε, z) ∈ U →
      dirDerivWordParam w H (ε, z) = dirDerivWord w (fun y => H (ε, y)) z
  | [], _, _, _ => rfl
  | d :: w, ε, z, hmem => by
    have hnhds : ∀ᶠ y in 𝓝 z, (ε, y) ∈ U :=
      (continuousAt_const.prod continuousAt_id).preimage_mem_nhds (hU.mem_nhds hmem)
    have heq : (fun y => dirDerivWordParam w H (ε, y)) =ᶠ[𝓝 z]
        dirDerivWord w (fun y => H (ε, y)) := by
      filter_upwards [hnhds] with y hy
      exact dirDerivWordParam_eq hU hH w hy
    have hfd_H : HasFDerivAt (dirDerivWordParam w H)
        (fderiv ℝ (dirDerivWordParam w H) (ε, z)) (ε, z) :=
      (((contDiffOn_dirDerivWordParam hU hH w).contDiffAt (hU.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
    have hfd_ins : HasFDerivAt (fun y : PlaneCoord => (ε, y))
        ((0 : PlaneCoord →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ PlaneCoord)) z :=
      (hasFDerivAt_const ε z).prod (hasFDerivAt_id z)
    have hcomp := hfd_H.comp z hfd_ins
    simp only [dirDerivWord, dirDerivWordParam, ← heq.fderiv_eq]
    change (fderiv ℝ (dirDerivWordParam w H) (ε, z)) (0, planeDir d) =
      (fderiv ℝ (dirDerivWordParam w H ∘ fun y => (ε, y)) z) (planeDir d)
    rw [hcomp.fderiv]
    simp

/-- Periodicity and exponential scaling of `disc`. -/
theorem disc_add_shift (y : PlaneCoord) (m : ℤ) (t : ℝ) :
    disc (y + (m : ℝ) • planeDir 0 + t • planeDir 1) = Real.exp (-t) • disc y := by
  have h0v : (y + (m : ℝ) • planeDir 0 + t • planeDir 1) 0 = y 0 + (m : ℝ) := by
    simp [planeDir, EuclideanSpace.single_apply]
  have h1v : (y + (m : ℝ) • planeDir 0 + t • planeDir 1) 1 = y 1 + t := by
    simp [planeDir, EuclideanSpace.single_apply]
  have h0 : 2 * Real.pi * (y 0 + (m : ℝ)) = 2 * Real.pi * y 0 + (m : ℤ) * (2 * Real.pi) := by ring
  have h1 : -(y 1 + t) = -t + -(y 1) := by ring
  apply Complex.ext
  · simp only [disc, endToDisc, h0v, h1v, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change Real.exp (-(y 1 + t)) * Real.cos (2 * Real.pi * (y 0 + (m : ℝ))) =
      Real.exp (-t) * (Real.exp (-(y 1)) * Real.cos (2 * Real.pi * y 0))
    rw [h0, Real.cos_add_int_mul_two_pi, h1, Real.exp_add]; ring
  · simp only [disc, endToDisc, h0v, h1v, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    change -(Real.exp (-(y 1 + t)) * Real.sin (2 * Real.pi * (y 0 + (m : ℝ)))) =
      Real.exp (-t) * -(Real.exp (-(y 1)) * Real.sin (2 * Real.pi * y 0))
    rw [h0, Real.sin_add_int_mul_two_pi, h1, Real.exp_add]; ring

theorem norm_disc (y : PlaneCoord) : ‖disc y‖ = Real.exp (-(y 1)) := by
  have hsq : ‖disc y‖ ^ 2 = (Real.exp (-(y 1))) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    change (Real.exp (-(y 1)) * Real.cos (2 * Real.pi * y 0)) *
        (Real.exp (-(y 1)) * Real.cos (2 * Real.pi * y 0)) +
      (-(Real.exp (-(y 1)) * Real.sin (2 * Real.pi * y 0))) *
        (-(Real.exp (-(y 1)) * Real.sin (2 * Real.pi * y 0))) = (Real.exp (-(y 1))) ^ 2
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * y 0)
    nlinarith [sq_nonneg (Real.exp (-(y 1)))]
  have hnn : 0 ≤ Real.exp (-(y 1)) := (Real.exp_pos _).le
  nlinarith [norm_nonneg (disc y), sq_nonneg (‖disc y‖ - Real.exp (-(y 1)))]

theorem contDiff_disc : ContDiff ℝ ∞ disc := by
  have h0 : ContDiff ℝ ∞ (fun y : PlaneCoord => y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ ∞ (fun y : PlaneCoord => y 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hre : ContDiff ℝ ∞ (fun y : PlaneCoord => Real.exp (-(y 1)) * Real.cos (2 * Real.pi * y 0)) :=
    (Real.contDiff_exp.comp h1.neg).mul (Real.contDiff_cos.comp (contDiff_const.mul h0))
  have him : ContDiff ℝ ∞ (fun y : PlaneCoord => -(Real.exp (-(y 1)) * Real.sin (2 * Real.pi * y 0))) :=
    ((Real.contDiff_exp.comp h1.neg).mul (Real.contDiff_sin.comp (contDiff_const.mul h0))).neg
  have heq : disc = fun y =>
      Complex.ofRealCLM (Real.exp (-(y 1)) * Real.cos (2 * Real.pi * y 0)) +
      Complex.ofRealCLM (-(Real.exp (-(y 1)) * Real.sin (2 * Real.pi * y 0))) * Complex.I := by
    funext y; apply Complex.ext <;>
      simp only [disc, endToDisc, Complex.ofRealCLM_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, sub_zero, mul_one, zero_mul, add_zero, zero_add] <;> rfl
  rw [heq]
  exact (Complex.ofRealCLM.contDiff.comp hre).add
    ((Complex.ofRealCLM.contDiff.comp him).mul contDiff_const)

/-- Uniform `dirDerivWord` bound for `y ↦ g.cut.b (y 1 - 3 * S)` independent of `S`. -/
theorem exists_cut_dirDerivWord_bound {I : Context} (g : G I) (k : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (S : ℝ) (w : List (Fin 2)), w.length ≤ k →
      ∀ y : PlaneCoord, |dirDerivWord w (fun z => g.cut.b (z 1 - 3 * S)) y| ≤ B := by
  let f : PlaneCoord → ℝ := fun z => g.cut.b (z 1)
  have hf_cd : ContDiff ℝ ∞ f :=
    g.cut.smooth.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  let K : Set PlaneCoord := (fun s : ℝ => !₂[(0 : ℝ), s]) '' Icc (-(3 : ℝ) / 2) (3 / 2)
  have hK : IsCompact K := isCompact_Icc.image (by
    rw [continuous_pi_iff]; intro i; fin_cases i
    · exact continuous_const
    · exact continuous_id)
  let words : Finset (List (Fin 2)) :=
    (Finset.range (k + 1)).biUnion fun l => Finset.univ.image (fun u : Fin l → Fin 2 => List.ofFn u)
  have hmem : ∀ w : List (Fin 2), w.length ≤ k → w ∈ words := fun w hw => by
    simp only [words, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨w.length, Nat.lt_succ_of_le hw, fun m => w.get m, List.ofFn_get w⟩
  choose Bw hBw0 hBw using fun w : List (Fin 2) =>
    compact_bound_dirDerivWord isOpen_univ hK (subset_univ K) hf_cd.contDiffOn w
  let B : ℝ := 1 + ∑ w ∈ words, Bw w
  refine ⟨B, ?_, fun S w hw y => ?_⟩
  · have : 0 ≤ ∑ w ∈ words, Bw w := Finset.sum_nonneg fun _ _ => hBw0 _
    dsimp only [B]; linarith
  · by_cases h1 : y 1 < 3 * S - 1
    · have hnhds : (fun z : PlaneCoord => g.cut.b (z 1 - 3 * S)) =ᶠ[𝓝 y] fun _ => 1 := by
        have hopen : IsOpen {z : PlaneCoord | z 1 < 3 * S - 1} :=
          isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous continuous_const
        filter_upwards [hopen.mem_nhds h1] with z hz
        exact g.cut.left _ (by linarith)
      rw [dirDerivWord_eq_of_eventuallyEq hnhds w, dirDerivWord_const]
      dsimp only [B]
      split_ifs <;> norm_num <;> linarith [Finset.sum_nonneg (s := words) fun u _ => hBw0 u]
    · by_cases h2 : 3 * S + 1 < y 1
      · have hnhds : (fun z : PlaneCoord => g.cut.b (z 1 - 3 * S)) =ᶠ[𝓝 y] fun _ => 0 := by
          have hopen : IsOpen {z : PlaneCoord | 3 * S + 1 < z 1} :=
            isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
          filter_upwards [hopen.mem_nhds h2] with z hz
          exact g.cut.right _ (by linarith)
        rw [dirDerivWord_eq_of_eventuallyEq hnhds w, dirDerivWord_const]
        dsimp only [B]
        split_ifs <;> norm_num <;> linarith [Finset.sum_nonneg (s := words) fun u _ => hBw0 u]
      · push_neg at h1 h2
        set z₀ : PlaneCoord := !₂[0, y 1 - 3 * S]
        have hz₀K : z₀ ∈ K := ⟨y 1 - 3 * S, ⟨by linarith, by linarith⟩, rfl⟩
        let v : PlaneCoord := (-(y 0)) • planeDir 0 + (-(3 * S)) • planeDir 1
        have hshift : (fun z : PlaneCoord => g.cut.b (z 1 - 3 * S)) = fun z => f (z + v) := by
          ext z; simp [f, v, planeDir_zero_apply, planeDir_one_apply]; ring_nf
        have hyz : y + v = z₀ := by
          ext i; fin_cases i <;> simp [z₀, v, planeDir_zero_apply, planeDir_one_apply, sub_eq_add_neg]
        rw [hshift, dirDerivWord_comp_add_right, hyz]
        have hle := hBw w z₀ hz₀K
        have hsum := Finset.single_le_sum (fun u _ => hBw0 u) (hmem w hw)
        dsimp only [B]; linarith

end DirDerivHelpers

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Back
