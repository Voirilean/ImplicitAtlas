import Mathlib
import ImplicitAtlas.Specs.Full.EL.SobolevBundle

/-!
# Satisfiability witnesses for `Specs.Full.EL.SobolevBundle` (card EL02)

The structures of the specification (`ExpTransportData`, `BundleCocycle`, `BundleConnection`,
`LocalBanachSection`, ...) are not empty: the flat exponential map, the trivial bundle with the
trivial connection and the identity section are instances, and the numerical conditions of Pardon
(B.1, C.1.6) take the expected values on small examples.  The statements are sanity checks of the
definitions; none of them is a Sobolev embedding or regularity theorem.
-/

noncomputable section
namespace ImplicitAtlas.Full.EL

/-! ### The numerical conditions -/

theorem evaluationOrder_six_four_two : evaluationOrder 6 4 2 := by
  unfold evaluationOrder
  constructor <;> norm_num

/-- `W^{4,2} ↪ C^3` fails in dimension two: `(4 - 3) · 2 = 2 ≯ 2`. -/
theorem not_evaluationOrder_four_three_two : ¬ evaluationOrder 4 3 2 := by
  unfold evaluationOrder
  norm_num

/-- With the standing order `k ≥ 6` and `p = 2`, `W^{k,2} ↪ C^{k-2}` (Pardon C.1.6, p. 170: the
intersection points are of class `C^{k-2}`). -/
theorem evaluationOrder_standing (k : ℕ) (hk : IsStandingOrder k) :
    evaluationOrder k (k - 2) 2 := by
  unfold IsStandingOrder at hk
  refine ⟨by norm_num, ?_⟩
  have h2 : 2 ≤ k := by omega
  rw [Nat.cast_sub h2]
  push_cast
  norm_num

/-- `W^{k,2}` sections have continuous representatives as soon as `k ≥ 2`. -/
theorem evaluationOrder_zero_two {k : ℕ} (hk : 2 ≤ k) : evaluationOrder k 0 2 := by
  unfold evaluationOrder
  refine ⟨by norm_num, ?_⟩
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  push_cast
  linarith

/-! ### `matchedSections` on a small example -/

/-- Matching `ξ₁ = ξ₂` on `ℝ²` with no tangent conditions is the diagonal. -/
theorem mem_matchedSections_diagonal (ξ : ℝ × ℝ) :
    ξ ∈ matchedSections (fun _ : Unit => LinearMap.fst ℝ ℝ ℝ)
        (fun _ : Unit => LinearMap.snd ℝ ℝ ℝ) (fun j : Empty => (nomatch j))
        (fun j : Empty => (nomatch j)) ↔ ξ.1 = ξ.2 := by
  rw [mem_matchedSections]
  simp

/-- Tangent conditions cut a proper subspace: `ξ₁ ∈ {0}` on the first coordinate. -/
theorem mem_matchedSections_tangent (ξ : ℝ × ℝ) :
    ξ ∈ matchedSections (fun i : Empty => (nomatch i)) (fun i : Empty => (nomatch i))
        (fun _ : Unit => LinearMap.fst ℝ ℝ ℝ) (fun _ : Unit => (⊥ : Submodule ℝ ℝ)) ↔
      ξ.1 = 0 := by
  rw [mem_matchedSections]
  simp

/-! ### The flat exponential map: `ExpTransportData` is satisfiable -/

/-- The flat model `exp_x ξ = x + ξ`, `exp_x^{-1} y = y - x`, `PT = id`, on the whole space, of any
smoothness `r`. -/
def flatExpTransport (ι : Type*) [Fintype ι] [DecidableEq ι] (r : ℕ) : ExpTransportData ι where
  expDom := Set.univ
  logDom := Set.univ
  exp := fun x ξ => x + ξ
  log := fun x y => y - x
  pt := fun _ _ => 1
  regularity := r
  isOpen_expDom := isOpen_univ
  isOpen_logDom := isOpen_univ
  zero_mem := fun _ => Set.mem_univ _
  self_mem := fun _ => Set.mem_univ _
  exp_zero := fun x => add_zero x
  hasFDerivAt_exp := fun x => (hasFDerivAt_id (0 : ι → ℝ)).const_add x
  log_exp := fun x ξ _ => by simp
  exp_log := fun x y _ => ⟨Set.mem_univ _, by simp⟩
  pt_self := fun _ => rfl
  contDiffOn_exp := (contDiff_fst.add contDiff_snd).contDiffOn
  contDiffOn_log := (contDiff_snd.sub contDiff_fst).contDiffOn
  contDiffOn_pt := contDiffOn_const

/-- In the flat model every subspace-closed set is totally geodesic: a set stable under adding
its tangent vectors, e.g. a linear subspace, is totally geodesic. -/
theorem flatExpTransport_totallyGeodesic_univ (ι : Type*) [Fintype ι] [DecidableEq ι] (r : ℕ) :
    IsTotallyGeodesic (flatExpTransport ι r) (Set.univ : Set (ι → ℝ)) :=
  fun _ _ _ _ _ => Set.mem_univ _

/-! ### The trivial bundle with the trivial connection -/

section Trivial

variable {Surf A : Type*} (S : ChartSystem Surf A) (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The trivial bundle: all transition matrices are the identity. -/
def trivialCocycle : BundleCocycle S ι where
  trans := fun _ _ _ => 1
  trans_self := fun _ _ _ => rfl
  trans_comp := fun _ _ _ _ _ _ _ => by simp
  contDiffOn_trans := fun _ _ => contDiffOn_const

/-- The trivial connection `∇ = d` on the trivial bundle. -/
def trivialConnection : BundleConnection S (trivialCocycle S ι) where
  gamma := fun _ _ _ => 0
  contDiffOn_gamma := fun _ => contDiffOn_const
  transformation := by
    intro a b y _ v
    simp [trivialCocycle]

/-- For the trivial connection the covariant derivative is the ordinary derivative. -/
theorem trivialConnection_covariantDeriv (a : A) (s : PlaneCoord → ι → ℝ) (y v : PlaneCoord) :
    (trivialConnection S ι).covariantDeriv a s y v = fderiv ℝ s y v := by
  simp [BundleConnection.covariantDeriv, trivialConnection]

end Trivial

/-! ### A regular, Fredholm local section -/

/-- The identity section of the trivial bundle over `ℝ`. -/
def identityBanachSection : LocalBanachSection ℝ ℝ where
  dom := Set.univ
  isOpen_dom := isOpen_univ
  base := 0
  base_mem := Set.mem_univ _
  toFun := id
  regularity := 1
  contDiffOn := contDiff_id.contDiffOn

theorem identityBanachSection_isRegularAt : identityBanachSection.IsRegularAt := by
  refine ⟨le_rfl, rfl, ?_⟩
  have h : fderiv ℝ (id : ℝ → ℝ) 0 = ContinuousLinearMap.id ℝ ℝ := fderiv_id
  show Function.Surjective (fderiv ℝ (id : ℝ → ℝ) 0)
  rw [h]
  exact fun y => ⟨y, rfl⟩

end ImplicitAtlas.Full.EL
end
