import ImplicitAtlas.Specs.Full.EL.DeterminantFamilies
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.PathConjugation

/-!
# Homotopy invariance on squares, dyadic Lebesgue grids, and grid strip algebra

Provides the topological and algebraic building blocks for `FloerStageLoopHomotopyInvariance`:
1. `pathTransport_homotopic`: homotopy invariance of `FamilyDet.pathTransport h` for any
   `h : FamilyDet.PathLifting`, obtained from `DeterminantFamily.determinantFamilyAnalysis`
   and `FamilyDet.carries_unique`.
2. `square_paths_homotopic`: for any continuous map `F : C(unitInterval × unitInterval, X)`,
   the bottom-then-right boundary path is homotopic rel endpoints to the left-then-top path.
3. `pow2`, `gridPt`, `grid_lebesgue_dyadic`: Lebesgue number refinement of any open cover of
   `unitInterval × unitInterval` by a uniform `pow2 n × pow2 n` dyadic grid.
4. `idxEquiv`, `seqOrient`, `seqOrient0`, `seqOrient_add`, `grid_strip_invariance`: sequential
   composition of `ℤ`-linear equivalences along a grid and row-by-row homotopy transfer when
   vertical boundary edges are the identity.
-/

noncomputable section

universe u

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily

/-! ### 1. Homotopy invariance of `FamilyDet.pathTransport` -/

theorem pathTransport_homotopic (h : PathLifting) {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {a b : Locus W Y} {p q : Path a b} (hpq : p.Homotopic q) :
    pathTransport h p = pathTransport h q := by
  obtain ⟨_, _, _, h₀, _, hLaws⟩ := determinantFamilyAnalysis
  have hp : pathTransport h p = pathTransport h₀ p :=
    carries_unique (pathTransport_spec h p) (pathTransport_spec h₀ p)
  have hq : pathTransport h q = pathTransport h₀ q :=
    carries_unique (pathTransport_spec h q) (pathTransport_spec h₀ q)
  rw [hp, hq]
  exact (hLaws a b p).2.1 q hpq

/-! ### 2. Boundary homotopy on a continuous square -/

/-- Convex interpolation in `unitInterval`. -/
def mixUnit (a x y : unitInterval) : unitInterval :=
  ⟨(1 - (a : ℝ)) * (x : ℝ) + (a : ℝ) * (y : ℝ), by
    have ha0 : 0 ≤ (a : ℝ) := a.2.1
    have ha1 : 0 ≤ 1 - (a : ℝ) := sub_nonneg.mpr a.2.2
    exact ⟨by nlinarith [x.2.1, y.2.1], by nlinarith [x.2.2, y.2.2]⟩⟩

theorem continuous_mixUnit :
    Continuous (fun z : unitInterval × unitInterval × unitInterval => mixUnit z.1 z.2.1 z.2.2) := by
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).add
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))

theorem mixUnit_zero (x y : unitInterval) : mixUnit 0 x y = x := by
  apply Subtype.ext; simp [mixUnit]

theorem mixUnit_one (x y : unitInterval) : mixUnit 1 x y = y := by
  apply Subtype.ext; simp [mixUnit]

theorem mixUnit_same (a x : unitInterval) : mixUnit a x x = x := by
  apply Subtype.ext; dsimp only [mixUnit]; ring

/-- Bottom boundary path of the unit square. -/
def sqBotPath : Path ((0 : unitInterval), (0 : unitInterval)) ((0 : unitInterval), (1 : unitInterval)) where
  toFun τ := (0, τ)
  continuous_toFun := continuous_const.prod_mk continuous_id
  source' := rfl
  target' := rfl

def sqRightPath : Path ((0 : unitInterval), (1 : unitInterval)) ((1 : unitInterval), (1 : unitInterval)) where
  toFun τ := (τ, 1)
  continuous_toFun := continuous_id.prod_mk continuous_const
  source' := rfl
  target' := rfl

def sqLeftPath : Path ((0 : unitInterval), (0 : unitInterval)) ((1 : unitInterval), (0 : unitInterval)) where
  toFun τ := (τ, 0)
  continuous_toFun := continuous_id.prod_mk continuous_const
  source' := rfl
  target' := rfl

def sqTopPath : Path ((1 : unitInterval), (0 : unitInterval)) ((1 : unitInterval), (1 : unitInterval)) where
  toFun τ := (1, τ)
  continuous_toFun := continuous_const.prod_mk continuous_id
  source' := rfl
  target' := rfl

/-- On any continuous map from the unit square, traversing bottom-then-right is homotopic
rel endpoints to traversing left-then-top. -/
theorem square_paths_homotopic {X : Type*} [TopologicalSpace X]
    (F : C(unitInterval × unitInterval, X)) :
    let pBot : Path (F (0, 0)) (F (0, 1)) := sqBotPath.map F.continuous
    let pRight : Path (F (0, 1)) (F (1, 1)) := sqRightPath.map F.continuous
    let pLeft : Path (F (0, 0)) (F (1, 0)) := sqLeftPath.map F.continuous
    let pTop : Path (F (1, 0)) (F (1, 1)) := sqTopPath.map F.continuous
    (pBot.trans pRight).Homotopic (pLeft.trans pTop) := by
  intro pBot pRight pLeft pTop
  let q₁ := sqBotPath.trans sqRightPath
  let q₂ := sqLeftPath.trans sqTopPath
  have h1 : ∀ τ : unitInterval, (pBot.trans pRight) τ = F (q₁ τ) := by
    intro τ
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs <;> rfl
  have h2 : ∀ τ : unitInterval, (pLeft.trans pTop) τ = F (q₂ τ) := by
    intro τ
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs <;> rfl
  refine ⟨{
    toFun := fun z => F (mixUnit z.1 (q₁ z.2).1 (q₂ z.2).1, mixUnit z.1 (q₁ z.2).2 (q₂ z.2).2)
    continuous_toFun := by
      refine F.continuous.comp ?_
      have hc1 : Continuous (fun z : unitInterval × unitInterval =>
          mixUnit z.1 (q₁ z.2).1 (q₂ z.2).1) :=
        continuous_mixUnit.comp (continuous_fst.prod_mk
          ((continuous_fst.comp (q₁.continuous.comp continuous_snd)).prod_mk
            (continuous_fst.comp (q₂.continuous.comp continuous_snd))))
      have hc2 : Continuous (fun z : unitInterval × unitInterval =>
          mixUnit z.1 (q₁ z.2).2 (q₂ z.2).2) :=
        continuous_mixUnit.comp (continuous_fst.prod_mk
          ((continuous_snd.comp (q₁.continuous.comp continuous_snd)).prod_mk
            (continuous_snd.comp (q₂.continuous.comp continuous_snd))))
      exact hc1.prod_mk hc2
    map_zero_left := fun τ => by
      change F (mixUnit 0 (q₁ τ).1 (q₂ τ).1, mixUnit 0 (q₁ τ).2 (q₂ τ).2) = (pBot.trans pRight) τ
      rw [mixUnit_zero, mixUnit_zero, h1 τ]
    map_one_left := fun τ => by
      change F (mixUnit 1 (q₁ τ).1 (q₂ τ).1, mixUnit 1 (q₁ τ).2 (q₂ τ).2) = (pLeft.trans pTop) τ
      rw [mixUnit_one, mixUnit_one, h2 τ]
    prop' := fun t τ hτ => by
      rcases hτ with rfl | rfl
      · change F (mixUnit t (q₁ 0).1 (q₂ 0).1, mixUnit t (q₁ 0).2 (q₂ 0).2) = (pBot.trans pRight) 0
        have hq1 : q₁ 0 = (0, 0) := q₁.source
        have hq2 : q₂ 0 = (0, 0) := q₂.source
        rw [hq1, hq2, mixUnit_same, h1 0, hq1]
      · change F (mixUnit t (q₁ 1).1 (q₂ 1).1, mixUnit t (q₁ 1).2 (q₂ 1).2) = (pBot.trans pRight) 1
        have hq1 : q₁ 1 = (1, 1) := q₁.target
        have hq2 : q₂ 1 = (1, 1) := q₂.target
        rw [hq1, hq2, mixUnit_same, h1 1, hq1]
  }⟩

/-! ### 3. Dyadic grids and Lebesgue refinement -/

/-- Additive power of two so that `pow2 (n + 1) = pow2 n + pow2 n` holds definitionally. -/
def pow2 : ℕ → ℕ
  | 0 => 1
  | n + 1 => pow2 n + pow2 n

theorem pow2_pos (n : ℕ) : 0 < pow2 n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => exact Nat.add_pos_left ih _

theorem pow2_eq_two_pow (n : ℕ) : pow2 n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pow2, ih, pow_succ]
    omega

/-- Dyadic grid point `min (i / pow2 n) 1` in `unitInterval`. -/
def gridPt (n i : ℕ) : unitInterval :=
  ⟨min ((i : ℝ) / (pow2 n : ℝ)) 1,
    le_min (div_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg _)) zero_le_one,
    min_le_right _ _⟩

theorem gridPt_val {n i : ℕ} (hi : i ≤ pow2 n) :
    (gridPt n i : ℝ) = (i : ℝ) / (pow2 n : ℝ) := by
  have hpos : (0 : ℝ) < (pow2 n : ℝ) := Nat.cast_pos.mpr (pow2_pos n)
  have hle : (i : ℝ) / (pow2 n : ℝ) ≤ 1 := (div_le_one hpos).mpr (Nat.cast_le.mpr hi)
  exact min_eq_left hle

theorem gridPt_zero (n : ℕ) : gridPt n 0 = 0 := by
  apply Subtype.ext
  rw [gridPt_val (Nat.zero_le _)]
  simp

theorem gridPt_last (n : ℕ) : gridPt n (pow2 n) = 1 := by
  apply Subtype.ext
  rw [gridPt_val le_rfl]
  have hpos : (pow2 n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow2_pos n).ne'
  exact div_self hpos

/-- Affine segment between `a` and `b` in `unitInterval`. -/
def segPt (a b τ : unitInterval) : unitInterval :=
  mixUnit τ a b

theorem continuous_segPt (a b : unitInterval) : Continuous (segPt a b) :=
  continuous_mixUnit.comp (continuous_id.prod_mk (continuous_const.prod_mk continuous_const))

theorem segPt_zero (a b : unitInterval) : segPt a b 0 = a := mixUnit_zero a b

theorem segPt_one (a b : unitInterval) : segPt a b 1 = b := mixUnit_one a b

/-- The `(i, j)`-th dyadic subsquare map `unitInterval × unitInterval → unitInterval × unitInterval`. -/
def dyadicSquare (n i j : ℕ) (z : unitInterval × unitInterval) : unitInterval × unitInterval :=
  (segPt (gridPt n i) (gridPt n (i + 1)) z.1, segPt (gridPt n j) (gridPt n (j + 1)) z.2)

theorem continuous_dyadicSquare (n i j : ℕ) : Continuous (dyadicSquare n i j) :=
  ((continuous_segPt _ _).comp continuous_fst).prod_mk ((continuous_segPt _ _).comp continuous_snd)

/-- Lebesgue number refinement of any open cover of `unitInterval × unitInterval` by a uniform
`pow2 n × pow2 n` dyadic grid. -/
theorem grid_lebesgue_dyadic {P : Set (unitInterval × unitInterval) → Prop}
    (hcov : ∀ z : unitInterval × unitInterval, ∃ U, IsOpen U ∧ z ∈ U ∧ P U) :
    ∃ n : ℕ, ∀ i j : ℕ, i < pow2 n → j < pow2 n →
      ∃ U, IsOpen U ∧ P U ∧ ∀ z : unitInterval × unitInterval, dyadicSquare n i j z ∈ U := by
  choose U_of hopen hmem hP using hcov
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric
    (isCompact_univ (X := unitInterval × unitInterval)) hopen
    (fun z _ => Set.mem_iUnion.mpr ⟨z, hmem z⟩)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨n, fun i j hi hj => ?_⟩
  let c : unitInterval × unitInterval := (gridPt n i, gridPt n j)
  obtain ⟨z₀, hz₀⟩ := hleb c (Set.mem_univ c)
  refine ⟨U_of z₀, hopen z₀, hP z₀, fun z => hz₀ ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq]
  have hpow : (1 : ℝ) / (pow2 n : ℝ) < δ := by
    rw [pow2_eq_two_pow]
    simpa only [one_div, inv_pow, Nat.cast_pow, Nat.cast_ofNat] using hn
  have hseg : ∀ (k : ℕ) (hk : k < pow2 n) (τ : unitInterval),
      dist (segPt (gridPt n k) (gridPt n (k + 1)) τ) (gridPt n k) ≤ 1 / (pow2 n : ℝ) := by
    intro k hk τ
    rw [Subtype.dist_eq, Real.dist_eq]
    have h1 : (gridPt n k : ℝ) = (k : ℝ) / (pow2 n : ℝ) := gridPt_val (Nat.le_of_lt hk)
    have h2 : (gridPt n (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) / (pow2 n : ℝ) := gridPt_val hk
    have hdiff : (segPt (gridPt n k) (gridPt n (k + 1)) τ : ℝ) - (gridPt n k : ℝ) =
        (τ : ℝ) * (1 / (pow2 n : ℝ)) := by
      change (1 - (τ : ℝ)) * (gridPt n k : ℝ) + (τ : ℝ) * (gridPt n (k + 1) : ℝ) -
        (gridPt n k : ℝ) = (τ : ℝ) * (1 / (pow2 n : ℝ))
      rw [h1, h2, Nat.cast_add, Nat.cast_one]
      ring
    rw [hdiff, abs_of_nonneg (mul_nonneg τ.2.1 (by positivity))]
    exact mul_le_of_le_one_left (by positivity) τ.2.2
  exact max_lt ((hseg i hi z.1).trans_lt hpow) ((hseg j hj z.2).trans_lt hpow)

/-! ### 4. Indexed `ℤ`-linear equivalence transport and grid strip invariance -/

/-- Canonical `ℤ`-linear equivalence `O i ≃ₗ[ℤ] O j` induced by an equality of indices `i = j`. -/
def idxEquiv {ι : Type*} (O : ι → Type u) [∀ i, AddCommGroup (O i)] [∀ i, Module ℤ (O i)]
    {i j : ι} (h : i = j) : O i ≃ₗ[ℤ] O j := by
  subst h
  exact LinearEquiv.refl ℤ (O i)

theorem idxEquiv_refl {ι : Type*} (O : ι → Type u) [∀ i, AddCommGroup (O i)] [∀ i, Module ℤ (O i)]
    (i : ι) : idxEquiv O (rfl : i = i) = LinearEquiv.refl ℤ (O i) := rfl

theorem idxEquiv_trans {ι : Type*} (O : ι → Type u) [∀ i, AddCommGroup (O i)] [∀ i, Module ℤ (O i)]
    {i j k : ι} (h₁ : i = j) (h₂ : j = k) :
    (idxEquiv O h₁).trans (idxEquiv O h₂) = idxEquiv O (h₁.trans h₂) := by
  subst h₁; subst h₂; rfl

theorem idxEquiv_symm {ι : Type*} (O : ι → Type u) [∀ i, AddCommGroup (O i)] [∀ i, Module ℤ (O i)]
    {i j : ι} (h : i = j) : (idxEquiv O h).symm = idxEquiv O h.symm := by
  subst h; rfl

theorem idxEquiv_comm_step (O : ℕ → Type u) [∀ j, AddCommGroup (O j)] [∀ j, Module ℤ (O j)]
    {P : ℕ → Prop} (H : ∀ j, P j → O j ≃ₗ[ℤ] O (j + 1))
    {p q : ℕ} (hpq : p = q) (hp : P p) (hq : P q) :
    (idxEquiv O hpq).trans (H q hq) = (H p hp).trans (idxEquiv O (congrArg (· + 1) hpq)) := by
  subst hpq
  ext x; rfl

/-- Sequential composition of `ℤ`-linear equivalences `O a ≃ O (a + 1) ≃ ... ≃ O (a + d)`. -/
def seqOrient (O : ℕ → Type u) [∀ j, AddCommGroup (O j)] [∀ j, Module ℤ (O j)]
    (a : ℕ) : ∀ d : ℕ, (∀ j, a ≤ j → j < a + d → O j ≃ₗ[ℤ] O (j + 1)) → O a ≃ₗ[ℤ] O (a + d)
  | 0, _ => LinearEquiv.refl ℤ (O a)
  | d + 1, H =>
      (seqOrient O a d (fun j hj hlt => H j hj (Nat.lt_succ_of_lt hlt))).trans
        (H (a + d) (Nat.le_add_right a d) (Nat.lt_succ_self (a + d)))

/-- Sequential composition starting from `0`: `O 0 ≃ O 1 ≃ ... ≃ O d`. -/
def seqOrient0 (O : ℕ → Type u) [∀ j, AddCommGroup (O j)] [∀ j, Module ℤ (O j)] :
    ∀ d : ℕ, (∀ j, j < d → O j ≃ₗ[ℤ] O (j + 1)) → O 0 ≃ₗ[ℤ] O d
  | 0, _ => LinearEquiv.refl ℤ (O 0)
  | d + 1, H =>
      (seqOrient0 O d (fun j hlt => H j (Nat.lt_succ_of_lt hlt))).trans
        (H d (Nat.lt_succ_self d))

theorem seqOrient0_congr (O : ℕ → Type u) [∀ j, AddCommGroup (O j)] [∀ j, Module ℤ (O j)] :
    ∀ (d : ℕ) (H₁ H₂ : ∀ j, j < d → O j ≃ₗ[ℤ] O (j + 1)),
      (∀ j hlt, H₁ j hlt = H₂ j hlt) → seqOrient0 O d H₁ = seqOrient0 O d H₂
  | 0, _, _, _ => rfl
  | d + 1, H₁, H₂, heq => by
      dsimp only [seqOrient0]
      rw [seqOrient0_congr O d _ _ (fun j hlt => heq j (Nat.lt_succ_of_lt hlt)),
        heq d (Nat.lt_succ_self d)]

theorem seqOrient_zero_eq (O : ℕ → Type u) [∀ j, AddCommGroup (O j)] [∀ j, Module ℤ (O j)] :
    ∀ (d : ℕ) (H : ∀ j, j < d → O j ≃ₗ[ℤ] O (j + 1)),
      seqOrient O 0 d (fun j _ hlt => H j (by omega)) =
        (seqOrient0 O d H).trans (idxEquiv O (Nat.zero_add d).symm)
  | 0, _ => by ext x; rfl
  | d + 1, H => by
      have ih := seqOrient_zero_eq O d (fun j hlt => H j (Nat.lt_succ_of_lt hlt))
      have hlast : (idxEquiv O (Nat.zero_add d).symm).trans (H (0 + d) (by omega)) =
          (H d (Nat.lt_succ_self d)).trans (idxEquiv O (Nat.zero_add (d + 1)).symm) :=
        idxEquiv_comm_step O H (Nat.zero_add d).symm (Nat.lt_succ_self d) (by omega)
      dsimp only [seqOrient, seqOrient0]
      rw [ih]
      calc
        ((seqOrient0 O d _).trans (idxEquiv O _)).trans (H (0 + d) _)
            = (seqOrient0 O d _).trans ((idxEquiv O _).trans (H (0 + d) _)) := by ext x; rfl
        _ = (seqOrient0 O d _).trans ((H d _).trans (idxEquiv O _)) := by rw [hlast]
        _ = ((seqOrient0 O d _).trans (H d _)).trans (idxEquiv O _) := by ext x; rfl

theorem seqOrient_one (O : ℕ → Type u) [∀ j, AddCommGroup (O j)] [∀ j, Module ℤ (O j)]
    (a : ℕ) (H : ∀ j, a ≤ j → j < a + 1 → O j ≃ₗ[ℤ] O (j + 1)) :
    seqOrient O a 1 H = H a le_rfl (Nat.lt_succ_self a) := by
  ext x; rfl

theorem seqOrient_add (O : ℕ → Type u) [∀ j, AddCommGroup (O j)] [∀ j, Module ℤ (O j)]
    (a d₁ : ℕ) : ∀ (d₂ : ℕ)
    (H : ∀ j, a ≤ j → j < a + (d₁ + d₂) → O j ≃ₗ[ℤ] O (j + 1)),
    (seqOrient O a d₁ (fun j hj hlt => H j hj (lt_of_lt_of_le hlt (by omega)))).trans
      (seqOrient O (a + d₁) d₂ (fun j hj hlt => H j (le_trans (Nat.le_add_right a d₁) hj) (by omega))) =
      (seqOrient O a (d₁ + d₂) H).trans (idxEquiv O (Nat.add_assoc a d₁ d₂).symm)
  | 0, H => by
      ext x; rfl
  | d₂ + 1, H => by
      have ih := seqOrient_add O a d₁ d₂
        (fun j hj hlt => H j hj (Nat.lt_succ_of_lt hlt))
      have hlast :
          (idxEquiv O (Nat.add_assoc a d₁ d₂).symm).trans (H (a + d₁ + d₂) (by omega) (by omega)) =
          (H (a + (d₁ + d₂)) (by omega) (by omega)).trans
            (idxEquiv O (Nat.add_assoc a d₁ (d₂ + 1)).symm) :=
        idxEquiv_comm_step O (P := fun j => a ≤ j ∧ j < a + (d₁ + (d₂ + 1)))
          (fun j hj => H j hj.1 hj.2) (Nat.add_assoc a d₁ d₂).symm
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      dsimp only [seqOrient]
      let e1 := seqOrient O a d₁ (fun j hj hlt => H j hj (lt_of_lt_of_le hlt (by omega)))
      let e2 := seqOrient O (a + d₁) d₂ (fun j hj hlt => H j (le_trans (Nat.le_add_right a d₁) hj) (by omega))
      let e12 := seqOrient O a (d₁ + d₂) (fun j hj hlt => H j hj (Nat.lt_succ_of_lt hlt))
      let fR := H (a + d₁ + d₂) (by omega) (by omega)
      let fL := H (a + (d₁ + d₂)) (by omega) (by omega)
      let eq0 := idxEquiv O (Nat.add_assoc a d₁ d₂).symm
      let eq1 := idxEquiv O (Nat.add_assoc a d₁ (d₂ + 1)).symm
      change e1.trans (e2.trans fR) = (e12.trans fL).trans eq1
      calc
        e1.trans (e2.trans fR)
            = (e1.trans e2).trans fR := by ext x; rfl
        _ = (e12.trans eq0).trans fR := by rw [ih]
        _ = e12.trans (eq0.trans fR) := by ext x; rfl
        _ = e12.trans (fL.trans eq1) := by rw [hlast]
        _ = (e12.trans fL).trans eq1 := by ext x; rfl

/-- Single-strip commutation: if every square `(H₀ j) ∘ (V (j+1)) = (V j) ∘ (H₁ j)` commutes,
then `(seqOrient0 H₀) ∘ (V d) = (V 0) ∘ (seqOrient0 H₁)`. -/
theorem strip_comm (O₀ O₁ : ℕ → Type u)
    [∀ j, AddCommGroup (O₀ j)] [∀ j, Module ℤ (O₀ j)]
    [∀ j, AddCommGroup (O₁ j)] [∀ j, Module ℤ (O₁ j)] :
    ∀ (d : ℕ)
      (H₀ : ∀ j, j < d → O₀ j ≃ₗ[ℤ] O₀ (j + 1))
      (H₁ : ∀ j, j < d → O₁ j ≃ₗ[ℤ] O₁ (j + 1))
      (V : ∀ j, j ≤ d → O₀ j ≃ₗ[ℤ] O₁ j),
      (∀ j (hj : j < d),
        (H₀ j hj).trans (V (j + 1) hj) = (V j (Nat.le_of_lt hj)).trans (H₁ j hj)) →
      (seqOrient0 O₀ d H₀).trans (V d le_rfl) =
        (V 0 (Nat.zero_le d)).trans (seqOrient0 O₁ d H₁)
  | 0, _, _, _, _ => by
      ext x; rfl
  | d + 1, H₀, H₁, V, hsq => by
      have ih := strip_comm O₀ O₁ d
        (fun j hlt => H₀ j (Nat.lt_succ_of_lt hlt))
        (fun j hlt => H₁ j (Nat.lt_succ_of_lt hlt))
        (fun j hj => V j (Nat.le_succ_of_le hj))
        (fun j hj => hsq j (Nat.lt_succ_of_lt hj))
      have hlast := hsq d (Nat.lt_succ_self d)
      dsimp only [seqOrient0]
      let s0 := seqOrient0 O₀ d (fun j hlt => H₀ j (Nat.lt_succ_of_lt hlt))
      let s1 := seqOrient0 O₁ d (fun j hlt => H₁ j (Nat.lt_succ_of_lt hlt))
      let h0d := H₀ d (Nat.lt_succ_self d)
      let h1d := H₁ d (Nat.lt_succ_self d)
      let vd := V d (Nat.le_succ_of_le le_rfl)
      let vd1 := V (d + 1) le_rfl
      let v0 := V 0 (Nat.zero_le (d + 1))
      change (s0.trans h0d).trans vd1 = v0.trans (s1.trans h1d)
      calc
        (s0.trans h0d).trans vd1
            = s0.trans (h0d.trans vd1) := by ext x; rfl
        _ = s0.trans (vd.trans h1d) := by rw [hlast]
        _ = (s0.trans vd).trans h1d := by ext x; rfl
        _ = (v0.trans s1).trans h1d := by rw [ih]
        _ = v0.trans (s1.trans h1d) := by ext x; rfl

/-- Multi-row grid invariance for a grid of vertices `mv : ℕ → ℕ → α` carrying modules `O : α → Type u`,
where the left (`j = 0`) and right (`j = N`) columns all equal a fixed vertex `m₀ : α` and carry
identity vertical maps. -/
theorem grid_strip_invariance {α : Type*} (O : α → Type u)
    [∀ a, AddCommGroup (O a)] [∀ a, Module ℤ (O a)]
    (R N : ℕ) (m₀ : α) (mv : ℕ → ℕ → α)
    (hmv0 : ∀ i, i ≤ R → mv i 0 = m₀)
    (hmvN : ∀ i, i ≤ R → mv i N = m₀)
    (H : ∀ i, i ≤ R → ∀ j, j < N → O (mv i j) ≃ₗ[ℤ] O (mv i (j + 1)))
    (V : ∀ i, i < R → ∀ j, j ≤ N → O (mv i j) ≃ₗ[ℤ] O (mv (i + 1) j))
    (hsq : ∀ i (hi : i < R) j (hj : j < N),
      (H i (Nat.le_of_lt hi) j hj).trans (V i hi (j + 1) hj) =
        (V i hi j (Nat.le_of_lt hj)).trans (H (i + 1) hi j hj))
    (hV0 : ∀ i (hi : i < R),
      V i hi 0 (Nat.zero_le N) =
        idxEquiv O ((hmv0 i (Nat.le_of_lt hi)).trans (hmv0 (i + 1) hi).symm))
    (hVN : ∀ i (hi : i < R),
      V i hi N le_rfl =
        idxEquiv O ((hmvN i (Nat.le_of_lt hi)).trans (hmvN (i + 1) hi).symm)) :
    (idxEquiv O (hmv0 0 (Nat.zero_le R)).symm).trans
        ((seqOrient0 (fun j => O (mv 0 j)) N (H 0 (Nat.zero_le R))).trans
          (idxEquiv O (hmvN 0 (Nat.zero_le R)))) =
      (idxEquiv O (hmv0 R le_rfl).symm).trans
        ((seqOrient0 (fun j => O (mv R j)) N (H R le_rfl)).trans
          (idxEquiv O (hmvN R le_rfl))) := by
  suffices hstep : ∀ k (hk : k ≤ R),
      (idxEquiv O (hmv0 0 (Nat.zero_le R)).symm).trans
        ((seqOrient0 (fun j => O (mv 0 j)) N (H 0 (Nat.zero_le R))).trans
          (idxEquiv O (hmvN 0 (Nat.zero_le R)))) =
      (idxEquiv O (hmv0 k hk).symm).trans
        ((seqOrient0 (fun j => O (mv k j)) N (H k hk)).trans
          (idxEquiv O (hmvN k hk))) from hstep R le_rfl
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hk' : k ≤ R := Nat.le_of_succ_le hk
    rw [ih hk']
    have hsc := strip_comm (fun j => O (mv k j)) (fun j => O (mv (k + 1) j))
      N (H k hk') (H (k + 1) hk) (V k hk) (hsq k hk)
    rw [hV0 k hk, hVN k hk] at hsc
    have hL : (idxEquiv O (hmv0 k hk').symm).trans
        (idxEquiv O ((hmv0 k hk').trans (hmv0 (k + 1) hk).symm)) =
        idxEquiv O (hmv0 (k + 1) hk).symm := by
      rw [idxEquiv_trans]
    have hR : (idxEquiv O ((hmvN k hk').trans (hmvN (k + 1) hk).symm)).trans
        (idxEquiv O (hmvN (k + 1) hk)) =
        idxEquiv O (hmvN k hk') := by
      rw [idxEquiv_trans]
    calc
      (idxEquiv O (hmv0 k hk').symm).trans
          ((seqOrient0 (fun j => O (mv k j)) N (H k hk')).trans (idxEquiv O (hmvN k hk')))
          = (idxEquiv O (hmv0 k hk').symm).trans
              ((seqOrient0 (fun j => O (mv k j)) N (H k hk')).trans
                ((idxEquiv O ((hmvN k hk').trans (hmvN (k + 1) hk).symm)).trans
                  (idxEquiv O (hmvN (k + 1) hk)))) := by rw [hR]
      _ = (idxEquiv O (hmv0 k hk').symm).trans
            (((seqOrient0 (fun j => O (mv k j)) N (H k hk')).trans
                (idxEquiv O ((hmvN k hk').trans (hmvN (k + 1) hk).symm))).trans
              (idxEquiv O (hmvN (k + 1) hk))) := by ext x; rfl
      _ = (idxEquiv O (hmv0 k hk').symm).trans
            (((idxEquiv O ((hmv0 k hk').trans (hmv0 (k + 1) hk).symm)).trans
                (seqOrient0 (fun j => O (mv (k + 1) j)) N (H (k + 1) hk))).trans
              (idxEquiv O (hmvN (k + 1) hk))) := by rw [hsc]
      _ = ((idxEquiv O (hmv0 k hk').symm).trans
              (idxEquiv O ((hmv0 k hk').trans (hmv0 (k + 1) hk).symm))).trans
            ((seqOrient0 (fun j => O (mv (k + 1) j)) N (H (k + 1) hk)).trans
              (idxEquiv O (hmvN (k + 1) hk))) := by ext x; rfl
      _ = (idxEquiv O (hmv0 (k + 1) hk).symm).trans
            ((seqOrient0 (fun j => O (mv (k + 1) j)) N (H (k + 1) hk)).trans
              (idxEquiv O (hmvN (k + 1) hk))) := by rw [hL]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy
end
