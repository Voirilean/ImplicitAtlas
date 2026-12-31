import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingClassCont
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingLiftRight
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingLiftLeft

set_option synthInstance.maxHeartbeats 200000

/-!
# Auxiliary transport lemmas for `ClutchingPointCont` (`ClutchingPointAux`)
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.HF.TrajectoriesSplit
open ImplicitAtlas.Impl.Full.GW.GromovSeparated
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutching
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutchingMap
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingClassCont
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingLiftRight
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingLiftLeft

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingPointCont

def moveToEndPerm (r_a r_b : ℕ) : Equiv.Perm (Fin ((r_a + 1) + r_b)) :=
  { toFun := fun k =>
      if hk : k.val < r_a then ⟨k.val, by omega⟩
      else if hk2 : k.val = r_a then ⟨r_a + r_b, by omega⟩
      else ⟨k.val - 1, by omega⟩
    invFun := fun k =>
      if hk : k.val < r_a then ⟨k.val, by omega⟩
      else if hk2 : k.val < r_a + r_b then ⟨k.val + 1, by omega⟩
      else ⟨r_a, by omega⟩
    left_inv := fun k => by
      ext; dsimp only
      by_cases h1 : k.val < r_a
      · simp [h1]
      · by_cases h2 : k.val = r_a
        · simp [h1, h2]
        · have h3 : ¬ (k.val - 1 < r_a) := by omega
          have h4 : k.val - 1 < r_a + r_b := by omega
          simp [h1, h2, h3, h4]; omega
    right_inv := fun k => by
      ext; dsimp only
      by_cases h1 : k.val < r_a
      · simp [h1]
      · by_cases h2 : k.val < r_a + r_b
        · have h3 : ¬ (k.val + 1 < r_a) := by omega
          have h4 : ¬ (k.val + 1 = r_a) := by omega
          simp [h1, h2, h3, h4]
        · have h3 : ¬ (r_a < r_a) := by omega
          have hk : k.val = r_a + r_b := by omega
          simp [h1, h2, h3, hk] }

def castMarked {g m m' : ℕ} (h : m = m') (M : MarkedCurve g m) : MarkedCurve g m' :=
  { curve := M.curve, mark := fun i => M.mark (Fin.cast h.symm i)
    legal := by subst h; exact M.legal, genus_eq := M.genus_eq }

theorem castStableMarked_val {m m' : ℕ} (h : m = m') (X : StableMarked 0 m) :
    (castStableMarked h X).val = castMarked h X.val := by subst h; rfl

theorem mark_of_eq {g m : ℕ} {M₁ M₂ : MarkedCurve g m} (h : M₁ = M₂) (i : Fin m) :
    M₁.mark i = cast (congrArg (fun M : MarkedCurve g m => M.curve.C) h.symm) (M₂.mark i) := by
  subst h; rfl

theorem contraction_of_eq {g m : ℕ} {M₁ M₂ T : MarkedCurve g m} (h : M₁ = M₂)
    {f : M₂.curve.C → T.curve.C} (hf : Contraction M₂ T f) :
    Contraction M₁ T (fun q => f (cast (congrArg (fun M : MarkedCurve g m => M.curve.C) h) q)) := by
  subst h; exact hf

theorem markedCurve_ext {g m : ℕ} {M₁ M₂ : MarkedCurve g m}
    (hc : M₁.curve = M₂.curve) (hm : ∀ i, HEq (M₁.mark i) (M₂.mark i)) : M₁ = M₂ := by
  cases M₁; cases M₂; dsimp only at hc hm; subst hc
  congr 1; funext i; exact eq_of_heq (hm i)

theorem nodalCurve_eq_of_setoid {N : Type} [TopologicalSpace N] [T2Space N]
    [CompactSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]
    {s₁ s₂ : Setoid N} (hs : s₁ = s₂) {h1₁ h2₁ h3₁ h4₁ h1₂ h2₂ h3₂ h4₂} :
    NodalCurve.mk N (Quotient s₁) (Quotient.mk s₁) h1₁ h2₁ h3₁ h4₁ =
    NodalCurve.mk N (Quotient s₂) (Quotient.mk s₂) h1₂ h2₂ h3₂ h4₂ := by
  subst hs; rfl

theorem quotient_mk_heq {α : Type _} {s₁ s₂ : Setoid α} (hs : s₁ = s₂)
    {a b : α} (hab : a = b) : HEq (Quotient.mk s₁ a) (Quotient.mk s₂ b) := by
  subst hs; subst hab; rfl

theorem clutchSetoid_eq_right {r_a r₁ r₂ : ℕ} (X : MarkedCurve 0 (2 + r_a))
    {c : NodalCurve} {m₁ : Fin (2 + r₁) → c.C} {m₂ : Fin (2 + r₂) → c.C}
    (l₁ : legalMarks c.ν m₁) (l₂ : legalMarks c.ν m₂) (g₁ g₂ : c.arithmeticGenus = 0)
    (hm : m₁ ⟨0, by omega⟩ = m₂ ⟨0, by omega⟩) :
    clutchSetoid X ⟨c, m₁, l₁, g₁⟩ = clutchSetoid X ⟨c, m₂, l₂, g₂⟩ :=
  Setoid.ext fun p q => by rcases p with a | b <;> rcases q with a' | b' <;> simp [clutchSetoid, clutchRel, hm]

theorem clutchSetoid_eq_left {r₁ r₂ r_b : ℕ}
    {c : NodalCurve} {m₁ : Fin (2 + r₁) → c.C} {m₂ : Fin (2 + r₂) → c.C}
    (l₁ : legalMarks c.ν m₁) (l₂ : legalMarks c.ν m₂) (g₁ g₂ : c.arithmeticGenus = 0)
    (Y : MarkedCurve 0 (2 + r_b)) (hm : m₁ ⟨1, by omega⟩ = m₂ ⟨1, by omega⟩) :
    clutchSetoid ⟨c, m₁, l₁, g₁⟩ Y = clutchSetoid ⟨c, m₂, l₂, g₂⟩ Y :=
  Setoid.ext fun p q => by rcases p with a | b <;> rcases q with a' | b' <;> simp [clutchSetoid, clutchRel, hm]

theorem clutchNodalCurve_eq_right {r_a r₁ r₂ : ℕ} (X : MarkedCurve 0 (2 + r_a))
    {Y₁ : MarkedCurve 0 (2 + r₁)} {Y₂ : MarkedCurve 0 (2 + r₂)}
    (hc : Y₁.curve = Y₂.curve) (hm : HEq (Y₁.mark ⟨0, by omega⟩) (Y₂.mark ⟨0, by omega⟩)) :
    clutchNodalCurve X Y₁ = clutchNodalCurve X Y₂ := by
  cases Y₁ with | mk c₁ m₁ l₁ g₁ => cases Y₂ with | mk c₂ m₂ l₂ g₂ =>
  dsimp only at hc hm; subst hc
  exact nodalCurve_eq_of_setoid (clutchSetoid_eq_right X l₁ l₂ g₁ g₂ (eq_of_heq hm))

theorem clutchInl_heq_right {r_a r₁ r₂ : ℕ} (X : MarkedCurve 0 (2 + r_a))
    {Y₁ : MarkedCurve 0 (2 + r₁)} {Y₂ : MarkedCurve 0 (2 + r₂)}
    (hc : Y₁.curve = Y₂.curve) (hm : HEq (Y₁.mark ⟨0, by omega⟩) (Y₂.mark ⟨0, by omega⟩))
    (pt : X.curve.C) : HEq (clutchInl X Y₁ pt) (clutchInl X Y₂ pt) := by
  cases Y₁ with | mk c₁ m₁ l₁ g₁ => cases Y₂ with | mk c₂ m₂ l₂ g₂ =>
  dsimp only at hc hm; subst hc
  exact quotient_mk_heq (clutchSetoid_eq_right X l₁ l₂ g₁ g₂ (eq_of_heq hm)) rfl

theorem clutchInr_heq_right {r_a r₁ r₂ : ℕ} (X : MarkedCurve 0 (2 + r_a))
    {Y₁ : MarkedCurve 0 (2 + r₁)} {Y₂ : MarkedCurve 0 (2 + r₂)}
    (hc : Y₁.curve = Y₂.curve) (hm : HEq (Y₁.mark ⟨0, by omega⟩) (Y₂.mark ⟨0, by omega⟩))
    {p₁ : Y₁.curve.C} {p₂ : Y₂.curve.C} (hp : HEq p₁ p₂) :
    HEq (clutchInr X Y₁ p₁) (clutchInr X Y₂ p₂) := by
  cases Y₁ with | mk c₁ m₁ l₁ g₁ => cases Y₂ with | mk c₂ m₂ l₂ g₂ =>
  dsimp only at hc hm hp; subst hc; cases eq_of_heq hp
  exact quotient_mk_heq (clutchSetoid_eq_right X l₁ l₂ g₁ g₂ (eq_of_heq hm)) rfl

theorem clutchNodalCurve_eq_left {r₁ r₂ r_b : ℕ}
    {X₁ : MarkedCurve 0 (2 + r₁)} {X₂ : MarkedCurve 0 (2 + r₂)} (Y : MarkedCurve 0 (2 + r_b))
    (hc : X₁.curve = X₂.curve) (hm : HEq (X₁.mark ⟨1, by omega⟩) (X₂.mark ⟨1, by omega⟩)) :
    clutchNodalCurve X₁ Y = clutchNodalCurve X₂ Y := by
  cases X₁ with | mk c₁ m₁ l₁ g₁ => cases X₂ with | mk c₂ m₂ l₂ g₂ =>
  dsimp only at hc hm; subst hc
  exact nodalCurve_eq_of_setoid (clutchSetoid_eq_left l₁ l₂ g₁ g₂ Y (eq_of_heq hm))

theorem clutchInl_heq_left {r₁ r₂ r_b : ℕ}
    {X₁ : MarkedCurve 0 (2 + r₁)} {X₂ : MarkedCurve 0 (2 + r₂)} (Y : MarkedCurve 0 (2 + r_b))
    (hc : X₁.curve = X₂.curve) (hm : HEq (X₁.mark ⟨1, by omega⟩) (X₂.mark ⟨1, by omega⟩))
    {p₁ : X₁.curve.C} {p₂ : X₂.curve.C} (hp : HEq p₁ p₂) :
    HEq (clutchInl X₁ Y p₁) (clutchInl X₂ Y p₂) := by
  cases X₁ with | mk c₁ m₁ l₁ g₁ => cases X₂ with | mk c₂ m₂ l₂ g₂ =>
  dsimp only at hc hm hp; subst hc; cases eq_of_heq hp
  exact quotient_mk_heq (clutchSetoid_eq_left l₁ l₂ g₁ g₂ Y (eq_of_heq hm)) rfl

theorem clutchInr_heq_left {r₁ r₂ r_b : ℕ}
    {X₁ : MarkedCurve 0 (2 + r₁)} {X₂ : MarkedCurve 0 (2 + r₂)} (Y : MarkedCurve 0 (2 + r_b))
    (hc : X₁.curve = X₂.curve) (hm : HEq (X₁.mark ⟨1, by omega⟩) (X₂.mark ⟨1, by omega⟩))
    (pt : Y.curve.C) : HEq (clutchInr X₁ Y pt) (clutchInr X₂ Y pt) := by
  cases X₁ with | mk c₁ m₁ l₁ g₁ => cases X₂ with | mk c₂ m₂ l₂ g₂ =>
  dsimp only at hc hm; subst hc
  exact quotient_mk_heq (clutchSetoid_eq_left l₁ l₂ g₁ g₂ Y (eq_of_heq hm)) rfl

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingPointCont
end
