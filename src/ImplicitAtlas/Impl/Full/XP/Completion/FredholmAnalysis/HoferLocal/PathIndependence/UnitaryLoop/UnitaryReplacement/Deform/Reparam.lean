import ImplicitAtlas.Specs.Full.XP.HoferLocalUnitaryReplacement
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.FamilyOps

/-!
# Reparametrization, homotopy concatenation, and weight/cutoff shrinking for Floer stage loops
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform

open Set Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped unitInterval

theorem floerStage_ext {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {s₁ s₂ : FloerStage T p q k δ R}
    (hp : s₁.path = s₂.path) (hm : s₁.map = s₂.map) : s₁ = s₂ := by
  cases s₁; cases s₂
  dsimp only at hp hm
  subst hp; subst hm; rfl

/-- Shrink the weight from `δ₀` to `δ'` (`0 < δ' ≤ δ₀`) and enlarge the path cutoff from `R` to
`R'` (`R ≤ R'`). -/
def shrinkEnlargeStage {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ₀ δ' : ℝ} {R R' : ℕ}
    (hδ' : 0 < δ') (hle : δ' ≤ δ₀) (hR : R ≤ R')
    (x : FloerStage T p q k δ₀ R) : FloerStage T p q k δ' R' where
  path := x.path
  small := x.path.shrink x.small hδ' hle
  map := x.map
  weighted := floerCylinderMap_weighted_of_le hle x.weighted
  left := fun s hs => x.left s (hs.trans (neg_le_neg (Nat.cast_le.mpr hR)))
  right := fun s hs => x.right s ((Nat.cast_le.mpr hR).trans hs)

theorem continuous_shrinkEnlarge_loop {T : FloerTarget} {p q : FloerEnd T} {k : ℕ}
    {δ₀ δ' : ℝ} {R R' : ℕ} (hδ' : 0 < δ') (hle : δ' ≤ δ₀) (hR : R ≤ R')
    (γ : unitInterval → FloerStage T p q k δ₀ R)
    (hγ : @Continuous unitInterval (FloerStage T p q k δ₀ R) inferInstance
      (FloerStage.standard T p q k δ₀ R) γ) :
    @Continuous unitInterval (FloerStage T p q k δ' R') inferInstance
      (FloerStage.standard T p q k δ' R') (fun s => shrinkEnlargeStage hδ' hle hR (γ s)) := by
  letI : TopologicalSpace (FloerStage T p q k δ₀ R) := FloerStage.standard T p q k δ₀ R
  letI : TopologicalSpace (FloerStage T p q k δ' R') := FloerStage.standard T p q k δ' R'
  have hview : @Continuous unitInterval (FloerPair T p q) inferInstance
      (TopologicalSpace.generateFrom
        {s | FloerBasic (T := T) (p := p) (q := q) k δ₀ (fun _ => Set.univ) 0 s})
      (fun s => (γ s).view) := by
    exact continuous_induced_rng.mp hγ
  have hlow := continuous_data_of_le_weight hle (fun s => (γ s).view) hview
    (fun s => (γ s).small) (fun s => (γ s).weighted)
  exact continuous_induced_rng.mpr hlow

/-- Linear homotopy from `s ↦ s` to the piece-wise linear reparametrization constant on
`[0, 1/3]` and `[2/3, 1]`. -/
def reparamReal (r s : ℝ) : ℝ :=
  (1 - r) * s + r * max 0 (min 1 (3 * s - 1))

theorem reparamReal_mem (r s : unitInterval) : reparamReal r.1 s.1 ∈ Icc (0 : ℝ) 1 := by
  have hr0 : 0 ≤ (r : ℝ) := r.2.1
  have hr1 : (r : ℝ) ≤ 1 := r.2.2
  have hs0 : 0 ≤ (s : ℝ) := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  have hm0 : 0 ≤ max (0 : ℝ) (min 1 (3 * s.1 - 1)) := le_max_left _ _
  have hm1 : max (0 : ℝ) (min 1 (3 * s.1 - 1)) ≤ 1 :=
    max_le (by norm_num) (min_le_left _ _)
  unfold reparamReal
  constructor <;> nlinarith

def reparamMap (p : unitInterval × unitInterval) : unitInterval :=
  ⟨reparamReal p.1.1 p.2.1, reparamReal_mem p.1 p.2⟩

theorem continuous_reparamMap : Continuous reparamMap := by
  refine Continuous.subtype_mk ?_ _
  have hr : Continuous (fun p : unitInterval × unitInterval => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hs : Continuous (fun p : unitInterval × unitInterval => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  unfold reparamReal
  exact ((continuous_const.sub hr).mul hs).add
    (hr.mul (continuous_const.max (continuous_const.min ((continuous_const.mul hs).sub continuous_const))))

theorem reparamMap_zero_left (s : unitInterval) : reparamMap (0, s) = s := by
  ext; simp [reparamMap, reparamReal]

theorem reparamMap_zero_right (r : unitInterval) : reparamMap (r, 0) = 0 := by
  ext
  change (1 - (r : ℝ)) * 0 + (r : ℝ) * max 0 (min 1 (3 * 0 - 1)) = 0
  have h : min (1 : ℝ) (3 * 0 - 1) = -1 := by norm_num
  rw [h, max_eq_left (by norm_num : (-1 : ℝ) ≤ 0)]
  ring

theorem reparamMap_one_right (r : unitInterval) : reparamMap (r, 1) = 1 := by
  ext
  change (1 - (r : ℝ)) * 1 + (r : ℝ) * max 0 (min 1 (3 * 1 - 1)) = 1
  have h : min (1 : ℝ) (3 * 1 - 1) = 1 := by norm_num
  rw [h, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
  ring

theorem reparamMap_one_left_of_le (s : unitInterval) (hs : (s : ℝ) ≤ 1 / 3) :
    reparamMap (1, s) = 0 := by
  ext
  change (1 - 1) * (s : ℝ) + 1 * max 0 (min 1 (3 * (s : ℝ) - 1)) = 0
  have h1 : min (1 : ℝ) (3 * (s : ℝ) - 1) ≤ 0 := (min_le_right _ _).trans (by linarith)
  rw [max_eq_left h1]
  ring

theorem reparamMap_one_left_of_ge (s : unitInterval) (hs : 2 / 3 ≤ (s : ℝ)) :
    reparamMap (1, s) = 1 := by
  ext
  change (1 - 1) * (s : ℝ) + 1 * max 0 (min 1 (3 * (s : ℝ) - 1)) = 1
  have h1 : min (1 : ℝ) (3 * (s : ℝ) - 1) = 1 := min_eq_left (by linarith)
  rw [h1, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
  ring

/-- Reparametrize a continuous loop `γ` via a continuous 2D homotopy fixing `s = 0, 1`, ending at
a loop constant on `[0, 1/3]` and `[2/3, 1]`. -/
theorem reparam_stage_homotopy {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    (γ : unitInterval → FloerStage T p q k δ R)
    (hγ : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) γ) :
    let Γ : unitInterval × unitInterval → FloerStage T p q k δ R := fun z => γ (reparamMap z)
    @Continuous (unitInterval × unitInterval) (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) Γ ∧
    (∀ s : unitInterval, Γ (0, s) = γ s) ∧
    (∀ r : unitInterval, Γ (r, 0) = γ 0) ∧
    (∀ r : unitInterval, Γ (r, 1) = γ 1) ∧
    (∀ s : unitInterval, (s : ℝ) ≤ 1 / 3 → Γ (1, s) = γ 0) ∧
    (∀ s : unitInterval, 2 / 3 ≤ (s : ℝ) → Γ (1, s) = γ 1) := by
  letI : TopologicalSpace (FloerStage T p q k δ R) := FloerStage.standard T p q k δ R
  refine ⟨hγ.comp continuous_reparamMap, fun s => ?_, fun r => ?_, fun r => ?_,
    fun s hs => ?_, fun s hs => ?_⟩
  · dsimp only; rw [reparamMap_zero_left]
  · dsimp only; rw [reparamMap_zero_right]
  · dsimp only; rw [reparamMap_one_right]
  · dsimp only; rw [reparamMap_one_left_of_le s hs]
  · dsimp only; rw [reparamMap_one_left_of_ge s hs]

/-- Concatenate two 2D stage homotopies along the first parameter `r ∈ [0, 1]`. -/
def concatHomotopy {X : Type*} (Γ₁ Γ₂ : unitInterval × unitInterval → X)
    (z : unitInterval × unitInterval) : X :=
  if (z.1 : ℝ) ≤ 1 / 2 then
    Γ₁ (⟨max 0 (min 1 (2 * (z.1 : ℝ))), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩, z.2)
  else
    Γ₂ (⟨max 0 (min 1 (2 * (z.1 : ℝ) - 1)), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩, z.2)

theorem continuous_concatHomotopy {X : Type*} [TopologicalSpace X]
    {Γ₁ Γ₂ : unitInterval × unitInterval → X}
    (h₁ : Continuous Γ₁) (h₂ : Continuous Γ₂)
    (hmatch : ∀ s : unitInterval, Γ₁ (1, s) = Γ₂ (0, s)) :
    Continuous (concatHomotopy Γ₁ Γ₂) := by
  have hr : Continuous (fun z : unitInterval × unitInterval => (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hf₁ : Continuous (fun z : unitInterval × unitInterval =>
      Γ₁ (⟨max 0 (min 1 (2 * (z.1 : ℝ))), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩, z.2)) :=
    h₁.comp ((Continuous.subtype_mk
      (continuous_const.max (continuous_const.min (continuous_const.mul hr))) _).prod_mk continuous_snd)
  have hf₂ : Continuous (fun z : unitInterval × unitInterval =>
      Γ₂ (⟨max 0 (min 1 (2 * (z.1 : ℝ) - 1)), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩, z.2)) :=
    h₂.comp ((Continuous.subtype_mk
      (continuous_const.max (continuous_const.min ((continuous_const.mul hr).sub continuous_const))) _).prod_mk
      continuous_snd)
  refine continuous_if_le hr continuous_const hf₁.continuousOn hf₂.continuousOn ?_
  intro z hz
  have hz' : (z.1 : ℝ) = 1 / 2 := hz
  have hleft : (⟨max 0 (min 1 (2 * (z.1 : ℝ))),
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩ : unitInterval) = 1 := by
    ext; simp [hz']
  have hright : (⟨max 0 (min 1 (2 * (z.1 : ℝ) - 1)),
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩ : unitInterval) = 0 := by
    ext; simp [hz']
  rw [hleft, hright]
  exact hmatch z.2

theorem concatHomotopy_zero {X : Type*} (Γ₁ Γ₂ : unitInterval × unitInterval → X)
    (s : unitInterval) : concatHomotopy Γ₁ Γ₂ (0, s) = Γ₁ (0, s) := by
  unfold concatHomotopy
  have hle : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
  rw [if_pos hle]
  congr 1; exact Prod.ext (Subtype.ext (by simp)) rfl

theorem concatHomotopy_one {X : Type*} (Γ₁ Γ₂ : unitInterval × unitInterval → X)
    (s : unitInterval) : concatHomotopy Γ₁ Γ₂ (1, s) = Γ₂ (1, s) := by
  unfold concatHomotopy
  have hgt : ¬(((1 : unitInterval) : ℝ) ≤ 1 / 2) := by norm_num
  rw [if_neg hgt]
  congr 1; exact Prod.ext (Subtype.ext (by norm_num)) rfl

theorem concatHomotopy_endpoints {X : Type*} (Γ₁ Γ₂ : unitInterval × unitInterval → X)
    {x₀ : X} {s : unitInterval} (h₁ : ∀ r, Γ₁ (r, s) = x₀) (h₂ : ∀ r, Γ₂ (r, s) = x₀)
    (r : unitInterval) : concatHomotopy Γ₁ Γ₂ (r, s) = x₀ := by
  unfold concatHomotopy
  split_ifs
  · exact h₁ _
  · exact h₂ _

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform
