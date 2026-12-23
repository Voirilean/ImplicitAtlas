import Mathlib
import ImplicitAtlas.Specs.Full.FA.DegenerateDescent

/-!
# Basic algebraic and simplicial lemmas for `DegenerateDescent` (card FA08-A)

Compilable implementation lemmas accompanying `Specs/Full/FA/DegenerateDescent.lean`:
- constant-degree `GradedRingStr R` (concentrated in degree `0`);
- `MulAction H` on pulled-back generators from `GeneratorAction`;
- chain-map category laws (`id_comp`, `comp_id`, `comp_assoc`) and compatibility of
  `ChainHomotopic` with left/right composition;
- equivalence relation properties of `H0DiagramIso` (`refl`, `symm`, `trans`);
- elementary properties of `catalanNumber` and `twistedCoefficientAt`.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA

open scoped Classical

/-! ## Constant-degree graded ring structure -/

/-- The trivial grading on a ring `R`, concentrated in degree `0`. -/
def constGradedRingStr (R : Type*) [Ring R] : GradedRingStr R where
  piece i := if i = 0 then ⊤ else ⊥
  isInternal := by
    let p : ℤ → AddSubgroup R := fun i => if i = 0 then ⊤ else ⊥
    show Function.Bijective (DirectSum.coeAddMonoidHom p)
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun r => DirectSum.of (fun i => ↥(p i)) 0 ⟨r, by simp [p]⟩, ?_, ?_⟩
    · intro x
      induction x using DirectSum.induction_on with
      | H_zero =>
        simp only [map_zero]
        exact (DirectSum.of (fun i => ↥(p i)) 0).map_zero
      | H_basic i y =>
        by_cases hi : i = 0
        · subst hi
          simp
        · have hy : (y : R) = 0 := by
            have := y.2
            simpa [p, hi] using this
          have hy0 : y = 0 := Subtype.ext hy
          subst hy0
          simp only [map_zero]
          exact (DirectSum.of (fun i => ↥(p i)) 0).map_zero
      | H_plus x y hx hy =>
        rw [map_add]
        dsimp only at hx hy ⊢
        have hadd : (⟨(DirectSum.coeAddMonoidHom p) x + (DirectSum.coeAddMonoidHom p) y,
            by simp [p]⟩ : ↥(p 0)) =
            ⟨(DirectSum.coeAddMonoidHom p) x, by simp [p]⟩ +
            ⟨(DirectSum.coeAddMonoidHom p) y, by simp [p]⟩ := rfl
        rw [hadd, map_add, hx, hy]
    · intro r
      simp
  one_mem := by simp
  mul_mem := by
    intro i j x y hx hy
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi; subst hj; simp
      · have hy0 : y = 0 := by simpa [hj] using hy
        subst hy0; rw [mul_zero]; exact zero_mem _
    · have hx0 : x = 0 := by simpa [hi] using hx
      subst hx0; rw [zero_mul]; exact zero_mem _

/-! ## `MulAction` from `GeneratorAction` -/

/-- Every `GeneratorAction` induces a `MulAction H` on each vertex fiber `P.gen z`. -/
def GeneratorAction.mulAction {Z : SemiBase} {P : Generators Z} {H : Type} [Group H]
    (ga : GeneratorAction Z P H) (z : Z.cell 0) : MulAction H (P.gen z) where
  smul g p := ga.act z g p
  one_smul p := ga.act_one z p
  mul_smul g h p := ga.act_mul z g h p

theorem pullbackGenAction_smul {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
    {ω : CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R] {n : ℕ}
    (ρ : ResolutionData E A ω R n) (v : (SemiBase.stdSimplex n).cell 0)
    (g : H) (p : (Generators.pullback ρ.toSemiMap.toHom P).gen v) :
    letI := pullbackGenAction ρ v
    g • p = ρ.pullbackDiagram.gen.act v g p := rfl

/-! ## Chain-map category laws and homotopy congruence -/

namespace DgModule

variable {S : Type*} [Ring S] {G : GradedRingStr S}

@[ext]
theorem ChainMap.ext {A B : DgModule S G} {f g : ChainMap A B}
    (h : ∀ x, f.toHom.toLinearMap x = g.toHom.toLinearMap x) : f = g := by
  cases f with
  | mk hf hfc =>
    cases g with
    | mk hg hgc =>
      cases hf with
      | mk lf hlf =>
        cases hg with
        | mk lg hlg =>
          have hl : lf = lg := LinearMap.ext h
          subst hl
          rfl

theorem ChainMap.id_comp {A B : DgModule S G} (f : ChainMap A B) :
    (ChainMap.id B).comp f = f := by
  ext x; rfl

theorem ChainMap.comp_id {A B : DgModule S G} (f : ChainMap A B) :
    f.comp (ChainMap.id A) = f := by
  ext x; rfl

theorem ChainMap.comp_assoc {A B C D : DgModule S G}
    (h : ChainMap C D) (g : ChainMap B C) (f : ChainMap A B) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext x; rfl

/-- Left composition preserves chain homotopy. -/
theorem chainHomotopic_comp_left {A B C : DgModule S G}
    (k : ChainMap B C) {f g : ChainMap A B} (hfg : ChainHomotopic f g) :
    ChainHomotopic (k.comp f) (k.comp g) := by
  rcases hfg with ⟨h, hh, hx⟩
  refine ⟨k.toHom.toLinearMap.comp h, fun {i} {x} hxi => ?_, fun x => ?_⟩
  · have h1 := hh hxi
    have h2 := k.toHom.homogeneous h1
    simpa using h2
  · have hstep := hx x
    show k.toHom.toLinearMap (f.toHom.toLinearMap x) -
        k.toHom.toLinearMap (g.toHom.toLinearMap x) =
      C.d.toLinearMap (k.toHom.toLinearMap (h x)) +
        k.toHom.toLinearMap (h (A.d.toLinearMap x))
    rw [← map_sub, hstep, map_add, k.comm]

/-- Right composition preserves chain homotopy. -/
theorem chainHomotopic_comp_right {A B C : DgModule S G}
    {f g : ChainMap B C} (hfg : ChainHomotopic f g) (k : ChainMap A B) :
    ChainHomotopic (f.comp k) (g.comp k) := by
  rcases hfg with ⟨h, hh, hx⟩
  refine ⟨h.comp k.toHom.toLinearMap, fun {i} {x} hxi => ?_, fun x => ?_⟩
  · have h1 : k.toHom.toLinearMap x ∈ B.toGradedModule.piece (i + 0) := k.toHom.homogeneous hxi
    have h2 := hh h1
    simpa using h2
  · have hstep := hx (k.toHom.toLinearMap x)
    show f.toHom.toLinearMap (k.toHom.toLinearMap x) -
        g.toHom.toLinearMap (k.toHom.toLinearMap x) =
      C.d.toLinearMap (h (k.toHom.toLinearMap x)) +
        h (k.toHom.toLinearMap (A.d.toLinearMap x))
    rw [k.comm]
    exact hstep

/-- Identity `H0Iso`. -/
def H0Iso.refl (A : DgModule S G) : H0Iso A A where
  toFun := ChainMap.id A
  invFun := ChainMap.id A
  left_inv := by rw [ChainMap.id_comp]; exact chainHomotopic_refl _
  right_inv := by rw [ChainMap.id_comp]; exact chainHomotopic_refl _

/-- Inverse of an `H0Iso`. -/
def H0Iso.symm {A B : DgModule S G} (e : H0Iso A B) : H0Iso B A where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

/-- Composition of `H0Iso`s. -/
def H0Iso.trans {A B C : DgModule S G} (e₁ : H0Iso A B) (e₂ : H0Iso B C) : H0Iso A C where
  toFun := e₂.toFun.comp e₁.toFun
  invFun := e₁.invFun.comp e₂.invFun
  left_inv := by
    have h1 : (e₁.invFun.comp e₂.invFun).comp (e₂.toFun.comp e₁.toFun) =
        e₁.invFun.comp ((e₂.invFun.comp e₂.toFun).comp e₁.toFun) := by
      simp [ChainMap.comp_assoc]
    rw [h1]
    have h2 : ChainHomotopic ((e₂.invFun.comp e₂.toFun).comp e₁.toFun)
        ((ChainMap.id B).comp e₁.toFun) :=
      chainHomotopic_comp_right e₂.left_inv e₁.toFun
    rw [ChainMap.id_comp] at h2
    exact chainHomotopic_trans (chainHomotopic_comp_left e₁.invFun h2) e₁.left_inv
  right_inv := by
    have h1 : (e₂.toFun.comp e₁.toFun).comp (e₁.invFun.comp e₂.invFun) =
        e₂.toFun.comp ((e₁.toFun.comp e₁.invFun).comp e₂.invFun) := by
      simp [ChainMap.comp_assoc]
    rw [h1]
    have h2 : ChainHomotopic ((e₁.toFun.comp e₁.invFun).comp e₂.invFun)
        ((ChainMap.id B).comp e₂.invFun) :=
      chainHomotopic_comp_right e₁.right_inv e₂.invFun
    rw [ChainMap.id_comp] at h2
    exact chainHomotopic_trans (chainHomotopic_comp_left e₂.toFun h2) e₂.right_inv

end DgModule

/-! ## Elementary lemmas on `H0DiagramIso`, `catalanNumber`, and `twistedCoefficientAt` -/

theorem H0DiagramIso.equiv_refl {Z : SemiBase} {S : Type*} [Ring S] {G : GradedRingStr S}
    {H₁ H₂ : H0Diagram Z S G} (φ : H0DiagramIso H₁ H₂) :
    H0DiagramIso.Equiv φ φ :=
  fun v => DgModule.chainHomotopic_refl (φ.vertexIso v).toFun

theorem H0DiagramIso.equiv_symm {Z : SemiBase} {S : Type*} [Ring S] {G : GradedRingStr S}
    {H₁ H₂ : H0Diagram Z S G} {φ ψ : H0DiagramIso H₁ H₂}
    (h : H0DiagramIso.Equiv φ ψ) : H0DiagramIso.Equiv ψ φ :=
  fun v => DgModule.chainHomotopic_symm (h v)

theorem H0DiagramIso.equiv_trans {Z : SemiBase} {S : Type*} [Ring S] {G : GradedRingStr S}
    {H₁ H₂ : H0Diagram Z S G} {φ ψ χ : H0DiagramIso H₁ H₂}
    (h₁ : H0DiagramIso.Equiv φ ψ) (h₂ : H0DiagramIso.Equiv ψ χ) :
    H0DiagramIso.Equiv φ χ :=
  fun v => DgModule.chainHomotopic_trans (h₁ v) (h₂ v)

theorem catalanNumber_zero : catalanNumber 0 = 1 := by
  simp [catalanNumber]

theorem catalanNumber_one : catalanNumber 1 = 1 := by
  simp [catalanNumber]

theorem catalanNumber_two : catalanNumber 2 = 2 := by
  simp [catalanNumber, Fin.sum_univ_two]

theorem catalanNumber_three : catalanNumber 3 = 5 := by
  simp [catalanNumber, Fin.sum_univ_three, catalanNumber_two]

theorem twistedCoefficientAt_of_inadmissible {Z : SemiBase.{0}} {P : Generators.{0, 0} Z}
    {H : Type} [Group H] {E : EquivariantFlowCategoryDiagram Z P H}
    {A : EquivariantCornerAtlas E} {ω : CornerAtlas.EquivariantCoherentOrientation E A}
    {R : Type} [CommRing R] {n : ℕ} (ρ : ResolutionData E A ω R n) {m : ℕ}
    (σ : (SemiBase.stdSimplex n).cell m)
    (p : (Generators.pullback ρ.toSemiMap.toHom P).gen ((SemiBase.stdSimplex n).vertex σ))
    (q : (Generators.pullback ρ.toSemiMap.toHom P).gen ((SemiBase.stdSimplex n).lastVertex σ))
    (h : ¬ (0 < m ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ p <
      (Generators.pullback ρ.toSemiMap.toHom P).action _ q)) :
    twistedCoefficientAt ρ σ p q = 0 := by
  simp [twistedCoefficientAt, h]

end ImplicitAtlas.Full.FA
end
