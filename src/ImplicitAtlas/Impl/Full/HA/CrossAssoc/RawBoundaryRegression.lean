import ImplicitAtlas.Impl.Full.HA.CrossAssoc.RawBoundary

/-!
# Regression for the raw Leibniz rule `shuffleChain_bd` (card `FIX_HA_EZ_RAW_LEIBNIZ`)

The locked target `PRATLAS-ORI-CMP-ASSOC-EZ` used to state the raw Leibniz rule as

`bd (sh (p+1) (q+1) a b) = cast _ (sh p (q+1) (bd a) b) + (-1)^(p+1) • sh (p+1) q a (bd b)`,

which is false: for `p = q = 0`, `R = X = Y = ℝ` and the 1-simplex `σ : t ↦ t` the cochain
`Φ` (`x dy` on straight edges) takes the value `-1` on the left-hand side and `1` on the
right-hand side (`shuffle_bd_old_false`, the counterexample from
`docs/shared/notes/PRATLAS-ORI-CMP-ASSOC-EZ-drafts/Counterexample.lean`).

The corrected rule proved in `CrossAssoc.RawBoundary` is

`bd (sh (p+1) (q+1) a b) = (-1)^(q+1) • cast _ (sh p (q+1) (bd a) b) + sh (p+1) q a (bd b)`,

and `shuffle_bd_new_consistent` shows that both sides evaluate to `-1` on the same cochain.
The degree-zero formulas `shuffleChain_bd_zero_left/right` are unchanged; they are
instantiated at the degree-zero chain `ω` and the 1-simplex `σ`
(`zero_left_apply`, `zero_right_apply`).
-/

open CategoryTheory
open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.CrossAssoc.RawBoundary

namespace ImplicitAtlas.Full.HA.Impl.CrossAssoc.RawBoundaryRegression

def σ : C(Pt 1, ℝ) :=
  ⟨fun u => ((u.val (1 : Fin 2) : NNReal) : ℝ),
    NNReal.continuous_coe.comp ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val)⟩

theorem σ_vertex (j : Fin 2) : σ (vertexPt (n := 1) j) = if (1 : Fin 2) = j then 1 else 0 := by
  show (((vertexPt (n := 1) j).val (1 : Fin 2) : NNReal) : ℝ) = _
  have h : (vertexPt (n := 1) j).val (1 : Fin 2) = (if (1 : Fin 2) = j then (1 : NNReal) else 0) :=
    rfl
  rw [h]
  split_ifs <;> simp

/-- The cochain `x dy` on straight edges. -/
def φ (s : C(Pt 1, ℝ × ℝ)) : ℝ :=
  ((s (vertexPt 1)).2 - (s (vertexPt 0)).2) * (s (vertexPt 0)).1

noncomputable def Φ : singularChain ℝ (ℝ × ℝ) 1 →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ φ : (C(Pt 1, ℝ × ℝ) →₀ ℝ) →ₗ[ℝ] ℝ)

theorem Φ_single (s : C(Pt 1, ℝ × ℝ)) (c : ℝ) : Φ (single ℝ s c) = c * φ s :=
  Finsupp.linearCombination_single (v := φ) ℝ c s

theorem coface_vertex (q : ℕ) (i : Fin (q + 2)) (m : Fin (q + 1)) :
    coface q i (vertexPt m) = vertexPt (i.succAbove m) := by
  refine Subtype.ext (funext fun (j : Fin (q + 2)) => ?_)
  rw [coface_val]
  show (∑ l : Fin (q + 1), if i.succAbove l = j then (if l = m then (1 : NNReal) else 0) else 0) =
    if j = i.succAbove m then 1 else 0
  rw [Finset.sum_eq_single m]
  · simp [eq_comm]
  · intro b _ hb
    simp [hb]
  · simp

theorem shuffle_vertex {p q : ℕ} (π : LatticePath p q) (f : C(Pt p, ℝ)) (g : C(Pt q, ℝ))
    (k : Fin (p + q + 1)) :
    shuffleSimplex π f g (vertexPt (n := p + q) k) =
      (f (vertexPt (π.pos k).1), g (vertexPt (π.pos k).2)) := by
  have key : ∀ (r : ℕ) (w : Fin (p + q + 1) → Fin (r + 1)) (i : Fin (r + 1)),
      pathBary π w i (vertexPt (n := p + q) k) = if i = w k then 1 else 0 := by
    intro r w i
    show (∑ j : Fin (p + q + 1), (if j = k then (1 : NNReal) else 0) * (if w j = i then 1 else 0)) =
      _
    rw [Finset.sum_eq_single k]
    · simp [eq_comm]
    · intro b _ hb
      simp [hb]
    · simp
  refine Prod.ext (congrArg f ?_) (congrArg g ?_)
  · exact Subtype.ext (funext fun i => key p _ i)
  · exact Subtype.ext (funext fun j => key q _ j)

def pXY : LatticePath 1 1 where
  pos := ![(0, 0), (1, 0), (1, 1)]
  start := rfl
  stop := rfl
  step := by decide

def pYX : LatticePath 1 1 where
  pos := ![(0, 0), (0, 1), (1, 1)]
  start := rfl
  stop := rfl
  step := by decide

def p01 : LatticePath 0 1 where
  pos := ![(0, 0), (0, 1)]
  start := rfl
  stop := rfl
  step := by decide

def p10 : LatticePath 1 0 where
  pos := ![(0, 0), (1, 0)]
  start := rfl
  stop := rfl
  step := by decide

theorem path_ext {p q : ℕ} {π ρ : LatticePath p q} (h : π.pos = ρ.pos) : π = ρ := by
  cases π
  cases ρ
  cases h
  rfl

instance instDecEqPath (p q : ℕ) : DecidableEq (LatticePath p q) := fun a b =>
  decidable_of_iff (a.pos = b.pos) ⟨path_ext, fun h => congrArg LatticePath.pos h⟩

theorem univ11 : (Finset.univ : Finset (LatticePath 1 1)) = {pXY, pYX} := by
  ext π
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have h0 : π.pos 0 = (0, 0) := π.start
  have h2 : π.pos 2 = (1, 1) := π.stop
  have s0 : ((π.pos 1).1.val = (π.pos 0).1.val + 1 ∧ (π.pos 1).2.val = (π.pos 0).2.val) ∨
      ((π.pos 1).1.val = (π.pos 0).1.val ∧ (π.pos 1).2.val = (π.pos 0).2.val + 1) :=
    π.step (0 : Fin 2)
  rw [h0] at s0
  rcases s0 with ⟨a, b⟩ | ⟨a, b⟩
  · have h1 : π.pos 1 = (1, 0) := Prod.ext (Fin.ext a) (Fin.ext b)
    refine Or.inl (path_ext (funext fun k => ?_))
    fin_cases k
    exacts [h0, h1, h2]
  · have h1 : π.pos 1 = (0, 1) := Prod.ext (Fin.ext a) (Fin.ext b)
    refine Or.inr (path_ext (funext fun k => ?_))
    fin_cases k
    exacts [h0, h1, h2]

theorem univ01 : (Finset.univ : Finset (LatticePath 0 1)) = {p01} := by
  ext π
  simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
  have h0 : π.pos 0 = (0, 0) := π.start
  have h1 : π.pos 1 = (0, 1) := π.stop
  refine path_ext (funext fun k => ?_)
  fin_cases k
  exacts [h0, h1]

theorem univ10 : (Finset.univ : Finset (LatticePath 1 0)) = {p10} := by
  ext π
  simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
  have h0 : π.pos 0 = (0, 0) := π.start
  have h1 : π.pos 1 = (1, 0) := π.stop
  refine path_ext (funext fun k => ?_)
  fin_cases k
  exacts [h0, h1]

theorem pXY_ne : pXY ≠ pYX := by
  intro h
  have := congrArg (fun π : LatticePath 1 1 => (π.pos (1 : Fin 3)).1) h
  exact absurd this (by decide)

theorem inv_XY : pXY.invCount = 1 := by decide

theorem inv_YX : pYX.invCount = 0 := by decide

theorem inv_01 : p01.invCount = 0 := by decide

theorem inv_10 : p10.invCount = 0 := by decide

theorem Φ_bd (s : C(Pt 2, ℝ × ℝ)) (c : ℝ) :
    Φ (bd ℝ 1 (single ℝ s c)) =
      c * (((s (vertexPt 2)).2 - (s (vertexPt 1)).2) * (s (vertexPt 1)).1
        - ((s (vertexPt 2)).2 - (s (vertexPt 0)).2) * (s (vertexPt 0)).1
        + ((s (vertexPt 1)).2 - (s (vertexPt 0)).2) * (s (vertexPt 0)).1) := by
  have h : ∀ i : Fin 3, φ (s.comp (coface 1 i)) =
      ((s (vertexPt (i.succAbove 1))).2 - (s (vertexPt (i.succAbove 0))).2) *
        (s (vertexPt (i.succAbove 0))).1 := by
    intro i
    simp only [φ, ContinuousMap.comp_apply, coface_vertex]
  rw [bd_single', map_sum, Fin.sum_univ_three]
  simp only [map_smul, Φ_single, h, smul_eq_mul]
  have e1 : (0 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
  have e2 : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := by decide
  have e3 : (1 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
  have e4 : (1 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
  have e5 : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := by decide
  have e6 : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
  simp only [e1, e2, e3, e4, e5, e6, Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

theorem Φ_bd' (s : C(Pt 2, ℝ × ℝ)) (c : ℝ) (v0 v1 v2 : ℝ × ℝ) (h0 : s (vertexPt 0) = v0)
    (h1 : s (vertexPt 1) = v1) (h2 : s (vertexPt 2) = v2) :
    Φ (bd ℝ 1 (single ℝ s c)) =
      c * ((v2.2 - v1.2) * v1.1 - (v2.2 - v0.2) * v0.1 + (v1.2 - v0.2) * v0.1) := by
  rw [Φ_bd, h0, h1, h2]

theorem φ_eq (s : C(Pt 1, ℝ × ℝ)) (v0 v1 : ℝ × ℝ) (h0 : s (vertexPt 0) = v0)
    (h1 : s (vertexPt 1) = v1) : φ s = (v1.2 - v0.2) * v0.1 := by
  unfold φ
  rw [h0, h1]

theorem lhs : Φ (bd ℝ 1 (shuffleChain ℝ 1 1 (single ℝ σ 1) (single ℝ σ 1))) = -1 := by
  have h : shuffleChain ℝ 1 1 (single ℝ σ 1) (single ℝ σ 1) =
      ∑ π : LatticePath 1 1, single ℝ (shuffleSimplex π σ σ) (1 * 1 * (-1) ^ π.invCount) :=
    shuffleChain_apply_single ℝ 1 1 σ σ 1 1
  rw [h, univ11, Finset.sum_pair pXY_ne, map_add, map_add]
  have hv : ∀ (π : LatticePath 1 1) (k : Fin 3), shuffleSimplex π σ σ (vertexPt (n := 2) k) =
      (σ (vertexPt (π.pos k).1), σ (vertexPt (π.pos k).2)) := fun π k =>
    shuffle_vertex π σ σ k
  have x0 : pXY.pos (0 : Fin 3) = (0, 0) := rfl
  have x1 : pXY.pos (1 : Fin 3) = (1, 0) := rfl
  have x2 : pXY.pos (2 : Fin 3) = (1, 1) := rfl
  have y0 : pYX.pos (0 : Fin 3) = (0, 0) := rfl
  have y1 : pYX.pos (1 : Fin 3) = (0, 1) := rfl
  have y2 : pYX.pos (2 : Fin 3) = (1, 1) := rfl
  have z : σ (vertexPt (n := 1) 0) = 0 := by rw [σ_vertex]; exact if_neg (by decide)
  have o : σ (vertexPt (n := 1) 1) = 1 := by rw [σ_vertex]; exact if_pos rfl
  have A : Φ (bd ℝ 1 (single ℝ (shuffleSimplex pXY σ σ) (1 * 1 * (-1) ^ pXY.invCount))) = -1 := by
    refine (Φ_bd' _ _ _ _ _ (hv pXY 0) (hv pXY 1) (hv pXY 2)).trans ?_
    simp [x0, x1, x2, inv_XY, z, o]
  have B : Φ (bd ℝ 1 (single ℝ (shuffleSimplex pYX σ σ) (1 * 1 * (-1) ^ pYX.invCount))) = 0 := by
    refine (Φ_bd' _ _ _ _ _ (hv pYX 0) (hv pYX 1) (hv pYX 2)).trans ?_
    simp [y0, y1, y2, inv_YX, z, o]
  show Φ (bd ℝ 1 (single ℝ (shuffleSimplex pXY σ σ) (1 * 1 * (-1) ^ pXY.invCount))) +
    Φ (bd ℝ 1 (single ℝ (shuffleSimplex pYX σ σ) (1 * 1 * (-1) ^ pYX.invCount))) = -1
  rw [A, B, add_zero]

theorem bd_σ : bd ℝ 0 (single ℝ σ 1) =
    single ℝ (σ.comp (coface 0 0)) 1 - single ℝ (σ.comp (coface 0 1)) 1 := by
  rw [bd_single, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

theorem face (i m : ℕ) (hi : i < 2) (hm : m < 1) :
    (σ.comp (coface 0 ⟨i, hi⟩)) (vertexPt ⟨m, hm⟩) =
      if (1 : Fin 2) = (⟨i, hi⟩ : Fin 2).succAbove ⟨m, hm⟩ then 1 else 0 := by
  rw [ContinuousMap.comp_apply, coface_vertex]
  exact σ_vertex _

theorem f0 : (σ.comp (coface 0 0)) (vertexPt 0) = 1 := by
  rw [ContinuousMap.comp_apply, coface_vertex, σ_vertex]
  exact if_pos (by decide)

theorem f1 : (σ.comp (coface 0 1)) (vertexPt 0) = 0 := by
  rw [ContinuousMap.comp_apply, coface_vertex, σ_vertex]
  exact if_neg (by decide)

theorem Φ01 (c : C(Pt 0, ℝ)) :
    Φ (shuffleChain ℝ 0 1 (single ℝ c 1) (single ℝ σ 1)) = c (vertexPt 0) := by
  have h : shuffleChain ℝ 0 1 (single ℝ c 1) (single ℝ σ 1) =
      ∑ π : LatticePath 0 1, single ℝ (shuffleSimplex π c σ) (1 * 1 * (-1) ^ π.invCount) :=
    shuffleChain_apply_single ℝ 0 1 c σ 1 1
  rw [h, univ01, Finset.sum_singleton]
  have hv : ∀ k : Fin 2, shuffleSimplex p01 c σ (vertexPt (n := 1) k) =
      (c (vertexPt (p01.pos k).1), σ (vertexPt (p01.pos k).2)) := fun k =>
    shuffle_vertex p01 c σ k
  have x0 : p01.pos (0 : Fin 2) = (0, 0) := rfl
  have x1 : p01.pos (1 : Fin 2) = (0, 1) := rfl
  have z : σ (vertexPt (n := 1) 0) = 0 := by rw [σ_vertex]; exact if_neg (by decide)
  have o : σ (vertexPt (n := 1) 1) = 1 := by rw [σ_vertex]; exact if_pos rfl
  have key : Φ (single ℝ (shuffleSimplex p01 c σ) (1 * 1 * (-1) ^ p01.invCount)) =
      c (vertexPt 0) := by
    refine (Φ_single _ _).trans ?_
    rw [φ_eq _ _ _ (hv 0) (hv 1)]
    simp [x0, x1, inv_01, z, o]
  exact key

theorem Φ10 (c : C(Pt 0, ℝ)) :
    Φ (shuffleChain ℝ 1 0 (single ℝ σ 1) (single ℝ c 1)) = 0 := by
  have h : shuffleChain ℝ 1 0 (single ℝ σ 1) (single ℝ c 1) =
      ∑ π : LatticePath 1 0, single ℝ (shuffleSimplex π σ c) (1 * 1 * (-1) ^ π.invCount) :=
    shuffleChain_apply_single ℝ 1 0 σ c 1 1
  rw [h, univ10, Finset.sum_singleton]
  have hv : ∀ k : Fin 2, shuffleSimplex p10 σ c (vertexPt (n := 1) k) =
      (σ (vertexPt (p10.pos k).1), c (vertexPt (p10.pos k).2)) := fun k =>
    shuffle_vertex p10 σ c k
  have x0 : p10.pos (0 : Fin 2) = (0, 0) := rfl
  have x1 : p10.pos (1 : Fin 2) = (1, 0) := rfl
  have key : Φ (single ℝ (shuffleSimplex p10 σ c) (1 * 1 * (-1) ^ p10.invCount)) = 0 := by
    refine (Φ_single _ _).trans ?_
    rw [φ_eq _ _ _ (hv 0) (hv 1)]
    simp [x0, x1]
  exact key

theorem rhs : Φ (shuffleChain ℝ 0 1 (bd ℝ 0 (single ℝ σ 1)) (single ℝ σ 1)
    + (-1 : ℝ) ^ (0 + 1) • shuffleChain ℝ 1 0 (single ℝ σ 1) (bd ℝ 0 (single ℝ σ 1))) = 1 := by
  have a : Φ (shuffleChain ℝ 0 1 (bd ℝ 0 (single ℝ σ 1)) (single ℝ σ 1)) = 1 := by
    rw [bd_σ, map_sub, LinearMap.sub_apply, map_sub]
    refine (congrArg₂ (· - ·) (Φ01 _) (Φ01 _)).trans ?_
    rw [f0, f1, sub_zero]
  have b : Φ (shuffleChain ℝ 1 0 (single ℝ σ 1) (bd ℝ 0 (single ℝ σ 1))) = 0 := by
    rw [bd_σ, map_sub, map_sub]
    refine (congrArg₂ (· - ·) (Φ10 _) (Φ10 _)).trans ?_
    rw [sub_zero]
  rw [map_add, map_smul]
  refine (congrArg₂ (fun x y : ℝ => x + (-1 : ℝ) ^ (0 + 1) • y) a b).trans ?_
  simp

/-! ### The fixed raw Leibniz rule at `p = q = 0` -/

/-- Instance of the fixed theorem `shuffleChain_bd` at `p = q = 0`. -/
theorem shuffle_bd_new_apply :
    bd ℝ ((0 + 1) + 0) (shuffleChain ℝ (0 + 1) (0 + 1) (single ℝ σ 1) (single ℝ σ 1))
      = (-1 : ℝ) ^ (0 + 1) • cast (congrArg (singularChain ℝ (ℝ × ℝ))
          ((Nat.add_assoc 0 0 1).symm.trans (Nat.add_right_comm 0 0 1)))
          (shuffleChain ℝ 0 (0 + 1) (bd ℝ 0 (single ℝ σ 1)) (single ℝ σ 1))
        + shuffleChain ℝ (0 + 1) 0 (single ℝ σ 1) (bd ℝ 0 (single ℝ σ 1)) :=
  shuffleChain_bd ℝ 0 0 (single ℝ σ 1) (single ℝ σ 1)

/-- The right-hand side of the fixed rule, evaluated on the cochain `Φ`, gives `-1`,
which agrees with the left-hand side (`lhs`). -/
theorem rhs_new : Φ ((-1 : ℝ) ^ (0 + 1) • cast (congrArg (singularChain ℝ (ℝ × ℝ))
    ((Nat.add_assoc 0 0 1).symm.trans (Nat.add_right_comm 0 0 1)))
    (shuffleChain ℝ 0 (0 + 1) (bd ℝ 0 (single ℝ σ 1)) (single ℝ σ 1))
    + shuffleChain ℝ (0 + 1) 0 (single ℝ σ 1) (bd ℝ 0 (single ℝ σ 1))) = -1 := by
  show Φ ((-1 : ℝ) ^ (0 + 1) • shuffleChain ℝ 0 1 (bd ℝ 0 (single ℝ σ 1)) (single ℝ σ 1)
      + shuffleChain ℝ 1 0 (single ℝ σ 1) (bd ℝ 0 (single ℝ σ 1))) = -1
  have a : Φ (shuffleChain ℝ 0 1 (bd ℝ 0 (single ℝ σ 1)) (single ℝ σ 1)) = 1 := by
    rw [bd_σ, map_sub, LinearMap.sub_apply, map_sub]
    refine (congrArg₂ (· - ·) (Φ01 _) (Φ01 _)).trans ?_
    rw [f0, f1, sub_zero]
  have b : Φ (shuffleChain ℝ 1 0 (single ℝ σ 1) (bd ℝ 0 (single ℝ σ 1))) = 0 := by
    rw [bd_σ, map_sub, map_sub]
    refine (congrArg₂ (· - ·) (Φ10 _) (Φ10 _)).trans ?_
    rw [sub_zero]
  rw [map_add, map_smul]
  refine (congrArg₂ (fun x y : ℝ => (-1 : ℝ) ^ (0 + 1) • x + y) a b).trans ?_
  norm_num

/-- The fixed statement is consistent with the counterexample cochain: both sides
evaluate to `-1`. -/
theorem shuffle_bd_new_consistent :
    Φ (bd ℝ ((0 + 1) + 0) (shuffleChain ℝ (0 + 1) (0 + 1) (single ℝ σ 1) (single ℝ σ 1)))
      = Φ ((-1 : ℝ) ^ (0 + 1) • cast (congrArg (singularChain ℝ (ℝ × ℝ))
          ((Nat.add_assoc 0 0 1).symm.trans (Nat.add_right_comm 0 0 1)))
          (shuffleChain ℝ 0 (0 + 1) (bd ℝ 0 (single ℝ σ 1)) (single ℝ σ 1))
        + shuffleChain ℝ (0 + 1) 0 (single ℝ σ 1) (bd ℝ 0 (single ℝ σ 1))) := by
  rw [shuffle_bd_new_apply]

/-- Both sides of the fixed rule take the value `-1`; in particular the fixed rule is not
refuted by the counterexample. -/
theorem shuffle_bd_new_value :
    Φ (bd ℝ ((0 + 1) + 0) (shuffleChain ℝ (0 + 1) (0 + 1) (single ℝ σ 1) (single ℝ σ 1))) = -1 :=
  lhs

/-- The previous locked statement (sign `(-1) ^ (p + 1)` on the second summand only, no
sign on the first summand) is false: the cochain gives `-1` on the left and `1` on the
right. -/
theorem shuffle_bd_old_false :
    ¬ ∀ (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (p q : ℕ)
      (a : singularChain R X (p + 1)) (b : singularChain R Y (q + 1)),
      bd R ((p + 1) + q) (shuffleChain R (p + 1) (q + 1) a b)
        = cast (congrArg (singularChain R (X × Y))
            ((Nat.add_assoc p q 1).symm.trans (Nat.add_right_comm p q 1)))
            (shuffleChain R p (q + 1) (bd R p a) b)
          + (-1 : R) ^ (p + 1) • shuffleChain R (p + 1) q a (bd R q b) := by
  intro h
  have h0 : bd ℝ 1 (shuffleChain ℝ 1 1 (single ℝ σ 1) (single ℝ σ 1))
      = shuffleChain ℝ 0 1 (bd ℝ 0 (single ℝ σ 1)) (single ℝ σ 1)
        + (-1 : ℝ) ^ (0 + 1) • shuffleChain ℝ 1 0 (single ℝ σ 1) (bd ℝ 0 (single ℝ σ 1)) :=
    h ℝ 0 0 (single ℝ σ 1) (single ℝ σ 1)
  have h1 := congrArg Φ h0
  rw [lhs, rhs] at h1
  norm_num at h1

/-! ### The degree-zero formulas are unchanged -/

/-- A degree-zero singular chain on `ℝ`: the constant `0` map on the one-point space `Pt 0`. -/
def ω : C(Pt 0, ℝ) := ⟨fun _ => (0 : ℝ), continuous_const⟩

theorem zero_left_apply :
    bd ℝ (0 + 0) (shuffleChain ℝ 0 (0 + 1) (single ℝ ω 1) (single ℝ σ 1))
      = shuffleChain ℝ 0 0 (single ℝ ω 1) (bd ℝ 0 (single ℝ σ 1)) :=
  shuffleChain_bd_zero_left ℝ 0 (single ℝ ω 1) (single ℝ σ 1)

theorem zero_right_apply :
    bd ℝ 0 (shuffleChain ℝ (0 + 1) 0 (single ℝ σ 1) (single ℝ ω 1))
      = shuffleChain ℝ 0 0 (bd ℝ 0 (single ℝ σ 1)) (single ℝ ω 1) :=
  shuffleChain_bd_zero_right ℝ 0 (single ℝ σ 1) (single ℝ ω 1)


end ImplicitAtlas.Full.HA.Impl.CrossAssoc.RawBoundaryRegression
