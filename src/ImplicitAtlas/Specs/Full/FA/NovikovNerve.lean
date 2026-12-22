/-
FA07 · Pardon, "Implicit atlases and integral virtual fundamental classes" (arXiv:1309.2370v6),
§7.6 (Def. 7.6.1–7.6.5, pp. 67–68) and §7.7 (Def. 7.7.2, p. 69).

Novikov series `R[[T]]`, the convolution ring `R[[H]]` and its action on `R[[P]]`, differential
graded modules over graded rings, chain maps, the chain-homotopy quotient `H⁰(Ch_S)`, and the
differential graded nerve diagrams `Z• → N_dg(Ch_S)` over the semisimplicial sets of FA01, with the
identity (7.6.1) written on the real face maps of FA01 and (7.6.2) for simplicial sets.

Definitions, statement-`Prop`s and elementary lemmas only; no `axiom`.  The finiteness/ring/module
statements about `R[[H]]` are proved in `Impl/Full/FA/NovikovNerve/`.
-/
import Mathlib
import ImplicitAtlas.Specs.Full.FA.FlowIndex

noncomputable section
namespace ImplicitAtlas.Full.FA

/-! ## Definition 7.7.2: Novikov series -/

section NovikovSeries

variable {R T : Type*}

/-- Pardon Def. 7.7.2: formal sums `∑ c_t t` with finitely many degrees and finitely many terms of
action below any bound. -/
def novikovSeries [Zero R] (gr : T → ℤ) (a : T → ℝ) : Set (T → R) :=
  {c | {n : ℤ | ∃ t, c t ≠ 0 ∧ gr t = n}.Finite ∧ ∀ M : ℝ, {t | c t ≠ 0 ∧ a t < M}.Finite}

/-- `R[[T]]` is an `R`-submodule of all formal sums. -/
def novikovSubmodule (R : Type*) [Semiring R] {T : Type*} (gr : T → ℤ) (a : T → ℝ) :
    Submodule R (T → R) where
  carrier := novikovSeries gr a
  zero_mem' := by
    refine ⟨?_, fun M => ?_⟩
    · simp
    · simp
  add_mem' := by
    intro c c' hc hc'
    refine ⟨(hc.1.union hc'.1).subset ?_, fun M => ((hc.2 M).union (hc'.2 M)).subset ?_⟩
    · rintro n ⟨t, ht, rfl⟩
      by_cases h : c t = 0
      · right
        refine ⟨t, fun h' => ht ?_, rfl⟩
        simp [h, h']
      · left; exact ⟨t, h, rfl⟩
    · rintro t ⟨ht, hM⟩
      by_cases h : c t = 0
      · right
        refine ⟨fun h' => ht ?_, hM⟩
        simp [h, h']
      · left; exact ⟨h, hM⟩
  smul_mem' := by
    intro r c hc
    refine ⟨hc.1.subset ?_, fun M => (hc.2 M).subset ?_⟩
    · rintro n ⟨t, ht, rfl⟩
      exact ⟨t, fun h => ht (by simp [h]), rfl⟩
    · rintro t ⟨ht, hM⟩
      exact ⟨fun h => ht (by simp [h]), hM⟩

/-- The degree-`n` piece of `R[[T]]`: formal sums in `R[[T]]` supported on `{t : gr t = n}`. -/
def novikovPiece (R : Type*) [Semiring R] {T : Type*} (gr : T → ℤ) (a : T → ℝ) (n : ℤ) :
    Submodule R (T → R) where
  carrier := {c | c ∈ novikovSeries gr a ∧ ∀ t, gr t ≠ n → c t = 0}
  zero_mem' := ⟨(novikovSubmodule R gr a).zero_mem, fun _ _ => rfl⟩
  add_mem' := by
    rintro c c' ⟨hc, hc'⟩ ⟨hd, hd'⟩
    exact ⟨(novikovSubmodule R gr a).add_mem hc hd, fun t ht => by simp [hc' t ht, hd' t ht]⟩
  smul_mem' := by
    rintro r c ⟨hc, hc'⟩
    exact ⟨(novikovSubmodule R gr a).smul_mem r hc, fun t ht => by simp [hc' t ht]⟩

/-- **Statement** (Def. 7.7.2, "the graded `R`-module `R[[T]]`"): `R[[T]]` is the internal direct
sum of its degree pieces (finiteness condition (i) is exactly what makes the sum direct, not a
product); proved as `novikovGraded`. -/
def NovikovGraded (R : Type*) [Semiring R] {T : Type*} (gr : T → ℤ) (a : T → ℝ) : Prop :=
  DirectSum.IsInternal fun n : ℤ => (novikovPiece R gr a n).comap (novikovSubmodule R gr a).subtype

theorem exists_lowerBound [Zero R] {a : T → ℝ} {c : T → R}
    (hc : ∀ M : ℝ, {t | c t ≠ 0 ∧ a t < M}.Finite) : ∃ m : ℝ, ∀ t, c t ≠ 0 → m ≤ a t := by
  classical
  have hf := hc 0
  refine ⟨-(∑ t ∈ hf.toFinset, |a t|), fun t ht => ?_⟩
  by_cases h0 : 0 ≤ a t
  · have : 0 ≤ ∑ t ∈ hf.toFinset, |a t| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  · have h0' : a t < 0 := not_le.mp h0
    have hmem : t ∈ hf.toFinset := by simp [Set.Finite.mem_toFinset, ht, h0']
    have h1 : |a t| ≤ ∑ t ∈ hf.toFinset, |a t| :=
      Finset.single_le_sum (f := fun t => |a t|) (fun _ _ => abs_nonneg _) hmem
    have h2 := neg_abs_le (a t)
    linarith

end NovikovSeries


/-! ## Definition 7.7.2 for a group `H`: the convolution ring `R[[H]]` and its action on `R[[P]]`

Pardon: "If `T` is a group and `gr`, `a` are group homomorphisms, then `R[[T]]` is a graded ring"
(p. 69), and for a free `H`-set `P` with `gr(hp) = gr(h) + gr(p)`, `a(hp) = a(h) + a(p)`
(Def. 7.2.1 (vi)–(viii)) the module `R[[P]]` is a graded `R[[H]]`-module (Def. 7.7.3).  We define
the operations (convolution via `finsum`, which is the honest finite sum on Novikov series) and
record closure/ring/module axioms as statement-`Prop`s.  These statements are *proved* in
`ImplicitAtlas/Impl/Full/FA/NovikovNerve/Convolution.lean` (`novikovConvClosed`,
`novikovConvRingAxioms`, `novikovModuleAxioms`, `novikovConvGraded`), which also builds the ring
`NovikovRing R Γ` and the module `R[[P]]` over it. -/

/-- Homomorphisms `gr : H → ℤ` and `a : H → ℝ` on a group `H` (Def. 7.2.1 (viii)). -/
structure GradedActionGroup (H : Type*) [Group H] where
  gr : H → ℤ
  a : H → ℝ
  gr_mul : ∀ g h : H, gr (g * h) = gr g + gr h
  a_mul : ∀ g h : H, a (g * h) = a g + a h

/-- A free `H`-set `P` with grading `gr : P → ℤ` and action `a : P → ℝ` compatible with the
homomorphisms of `H` (Def. 7.2.1 (vi), (viii)). -/
structure GradedActionSet {H : Type*} [Group H] (Γ : GradedActionGroup H) (P : Type*)
    [MulAction H P] where
  gr : P → ℤ
  a : P → ℝ
  gr_smul : ∀ (h : H) (p : P), gr (h • p) = Γ.gr h + gr p
  a_smul : ∀ (h : H) (p : P), a (h • p) = Γ.a h + a p
  free : ∀ (h : H) (p : P), h • p = p → h = 1

section Convolution

variable {H : Type*} [Group H] {R : Type*} [Semiring R]

/-- Convolution `(c * d)_t = ∑_{g h = t} c_g d_h` of formal sums on a group `H`. -/
def novikovConv (c d : H → R) : H → R := fun t => ∑ᶠ g : H, c g * d (g⁻¹ * t)

open scoped Classical in
/-- The formal sum `δ_{1}`: coefficient `1` at the identity. -/
def novikovOne : H → R := fun t => if t = 1 then 1 else 0

variable (R) in
/-- **Statement** (p. 69): `R[[H]]` is closed under convolution (proved: `novikovConvClosed`). -/
def NovikovConvClosed (Γ : GradedActionGroup H) : Prop :=
  ∀ c ∈ novikovSeries (R := R) Γ.gr Γ.a, ∀ d ∈ novikovSeries (R := R) Γ.gr Γ.a,
    novikovConv c d ∈ novikovSeries (R := R) Γ.gr Γ.a

variable (R) in
/-- **Statement**: convolution makes `R[[H]]` a ring with unit `novikovOne`:
associativity, unit laws and distributivity on `R[[H]]` (proved: `novikovConvRingAxioms`). -/
def NovikovConvRingAxioms (Γ : GradedActionGroup H) : Prop :=
  (∀ c ∈ novikovSeries (R := R) Γ.gr Γ.a, ∀ d ∈ novikovSeries (R := R) Γ.gr Γ.a,
    ∀ e ∈ novikovSeries (R := R) Γ.gr Γ.a,
      novikovConv (novikovConv c d) e = novikovConv c (novikovConv d e)) ∧
  (∀ c ∈ novikovSeries (R := R) Γ.gr Γ.a, novikovConv novikovOne c = c ∧
      novikovConv c novikovOne = c) ∧
  (∀ c ∈ novikovSeries (R := R) Γ.gr Γ.a, ∀ d ∈ novikovSeries (R := R) Γ.gr Γ.a,
    ∀ e ∈ novikovSeries (R := R) Γ.gr Γ.a,
      novikovConv c (d + e) = novikovConv c d + novikovConv c e ∧
      novikovConv (c + d) e = novikovConv c e + novikovConv d e)

variable (R) in
/-- **Statement**: the convolution ring is graded, `R[[H]]_m · R[[H]]_n ⊆ R[[H]]_{m+n}`
(proved: `novikovConvGraded`). -/
def NovikovConvGraded (Γ : GradedActionGroup H) : Prop :=
  ∀ (m n : ℤ) (c d : H → R),
    c ∈ novikovSeries (R := R) Γ.gr Γ.a → (∀ t, Γ.gr t ≠ m → c t = 0) →
    d ∈ novikovSeries (R := R) Γ.gr Γ.a → (∀ t, Γ.gr t ≠ n → d t = 0) →
      ∀ t, Γ.gr t ≠ m + n → novikovConv c d t = 0

variable {P : Type*} [MulAction H P]

/-- The action `(c · x)_p = ∑_h c_h x_{h⁻¹ p}` of `R[[H]]` on formal sums `R[[P]]` over an
`H`-set `P`: coefficient of `h q` in `(∑ c_h h) (∑ x_q q)`. -/
def novikovAct (c : H → R) (x : P → R) : P → R := fun p => ∑ᶠ h : H, c h * x (h⁻¹ • p)

variable (R) in
/-- **Statement**: `R[[P]]` is stable under the `R[[H]]`-action (proved: `novikovActClosed`). -/
def NovikovActClosed {Γ : GradedActionGroup H} (Pset : GradedActionSet Γ P) : Prop :=
  ∀ c ∈ novikovSeries (R := R) Γ.gr Γ.a, ∀ x ∈ novikovSeries (R := R) Pset.gr Pset.a,
    novikovAct c x ∈ novikovSeries (R := R) Pset.gr Pset.a

variable (R) in
/-- **Statement**: `R[[P]]` is a left `R[[H]]`-module: compatibility with convolution, the unit
and both additions (proved: `novikovModuleAxioms`). -/
def NovikovModuleAxioms {Γ : GradedActionGroup H} (Pset : GradedActionSet Γ P) : Prop :=
  (∀ c ∈ novikovSeries (R := R) Γ.gr Γ.a, ∀ d ∈ novikovSeries (R := R) Γ.gr Γ.a,
    ∀ x ∈ novikovSeries (R := R) Pset.gr Pset.a,
      novikovAct (novikovConv c d) x = novikovAct c (novikovAct d x)) ∧
  (∀ x ∈ novikovSeries (R := R) Pset.gr Pset.a, novikovAct (novikovOne : H → R) x = x) ∧
  (∀ c ∈ novikovSeries (R := R) Γ.gr Γ.a, ∀ x ∈ novikovSeries (R := R) Pset.gr Pset.a,
    ∀ y ∈ novikovSeries (R := R) Pset.gr Pset.a,
      novikovAct c (x + y) = novikovAct c x + novikovAct c y) ∧
  (∀ c ∈ novikovSeries (R := R) Γ.gr Γ.a, ∀ d ∈ novikovSeries (R := R) Γ.gr Γ.a,
    ∀ x ∈ novikovSeries (R := R) Pset.gr Pset.a,
      novikovAct (c + d) x = novikovAct c x + novikovAct d x)

end Convolution

/-! ## The action topology (a-adic filtration) on `R[[T]]`

`R[[T]]` is the graded completion of `R[T]` for the non-archimedean norm `|t|_a = e^{-a(t)}`
(Def. 7.7.2).  The topology is generated by the submodules `F_M` of series supported in
`{a ≥ M}`; a linear map is *bounded* (Def. 7.7.3 "`|f_σ(p)|_a ≤ M |p|_a`") if it shifts
the filtration by a fixed amount. -/

section Filtration

variable {R T : Type*} [Semiring R]

/-- The filtration step `F_M R[[T]]`: formal sums supported on `{t : a t ≥ M}`. -/
def novikovFiltration (R : Type*) [Semiring R] {T : Type*} (gr : T → ℤ) (a : T → ℝ) (M : ℝ) :
    Submodule R (T → R) where
  carrier := {c | c ∈ novikovSeries gr a ∧ ∀ t, c t ≠ 0 → M ≤ a t}
  zero_mem' := ⟨(novikovSubmodule R gr a).zero_mem, fun t ht => absurd rfl ht⟩
  add_mem' := by
    rintro c c' ⟨hc, hc'⟩ ⟨hd, hd'⟩
    refine ⟨(novikovSubmodule R gr a).add_mem hc hd, fun t ht => ?_⟩
    by_cases h : c t = 0
    · exact hd' t (fun h' => ht (by simp [h, h']))
    · exact hc' t h
  smul_mem' := by
    rintro r c ⟨hc, hc'⟩
    refine ⟨(novikovSubmodule R gr a).smul_mem r hc, fun t ht => hc' t (fun h => ht (by simp [h]))⟩

/-- A linear map `R[[T]] → R[[T']]` is **bounded** for the action topology if for some `C` it
maps `F_M` into `F_{M - C}` for all `M` (so it is continuous, and `|f x|_a ≤ e^{C} |x|_a`). -/
def IsActionBounded {T' : Type*} (grT : T → ℤ) (aT : T → ℝ) (grT' : T' → ℤ) (aT' : T' → ℝ)
    (f : (T → R) →ₗ[R] (T' → R)) : Prop :=
  ∃ C : ℝ, ∀ M : ℝ, ∀ c ∈ novikovFiltration R grT aT M, f c ∈ novikovFiltration R grT' aT' (M - C)

end Filtration

/-! ## Graded rings, graded modules, dg modules (Def. 7.6.1–3) -/

/-- A grading of a ring `S` over `ℤ`: an internal direct-sum decomposition by additive subgroups
with `1 ∈ S₀` and `Sᵢ Sⱼ ⊆ Sᵢ₊ⱼ`. -/
structure GradedRingStr (S : Type*) [Ring S] where
  piece : ℤ → AddSubgroup S
  isInternal : DirectSum.IsInternal piece
  one_mem : (1 : S) ∈ piece 0
  mul_mem : ∀ {i j : ℤ} {x y : S}, x ∈ piece i → y ∈ piece j → x * y ∈ piece (i + j)

/-- A graded module over a graded ring. -/
structure GradedModule (S : Type*) [Ring S] (G : GradedRingStr S) where
  carrier : Type*
  [addCommGroup : AddCommGroup carrier]
  [module : Module S carrier]
  piece : ℤ → AddSubgroup carrier
  isInternal : DirectSum.IsInternal piece
  smul_mem : ∀ {i j : ℤ} {s : S} {x : carrier}, s ∈ G.piece i → x ∈ piece j → s • x ∈ piece (i + j)

attribute [instance] GradedModule.addCommGroup GradedModule.module

namespace GradedModule

variable {S : Type*} [Ring S] {G : GradedRingStr S}

/-- A linear map is homogeneous of degree `k`. -/
def IsHomogeneousMap (A B : GradedModule S G) (k : ℤ) (f : A.carrier →ₗ[S] B.carrier) : Prop :=
  ∀ {i : ℤ} {x : A.carrier}, x ∈ A.piece i → f x ∈ B.piece (i + k)

/-- `S`-linear maps of homogeneous degree `k`. -/
structure Hom (A B : GradedModule S G) (k : ℤ) where
  toLinearMap : A.carrier →ₗ[S] B.carrier
  homogeneous : IsHomogeneousMap A B k toLinearMap

end GradedModule

/-- Def. 7.6.1: a differential graded `S`-module. -/
structure DgModule (S : Type*) [Ring S] (G : GradedRingStr S) where
  toGradedModule : GradedModule S G
  d : GradedModule.Hom toGradedModule toGradedModule 1
  d_sq : ∀ x, d.toLinearMap (d.toLinearMap x) = 0

namespace DgModule

variable {S : Type*} [Ring S] {G : GradedRingStr S}

/-- Chain maps (Def. 7.6.2). -/
structure ChainMap (A B : DgModule S G) where
  toHom : GradedModule.Hom A.toGradedModule B.toGradedModule 0
  comm : ∀ x, toHom.toLinearMap (A.d.toLinearMap x) = B.d.toLinearMap (toHom.toLinearMap x)

/-- `h` is a chain homotopy between `f` and `g`: homogeneous of degree `-1` with
`f - g = d h + h d`. -/
def ChainHomotopic {A B : DgModule S G} (f g : ChainMap A B) : Prop :=
  ∃ h : A.toGradedModule.carrier →ₗ[S] B.toGradedModule.carrier,
    GradedModule.IsHomogeneousMap A.toGradedModule B.toGradedModule (-1) h ∧
    ∀ x, f.toHom.toLinearMap x - g.toHom.toLinearMap x =
      B.d.toLinearMap (h x) + h (A.d.toLinearMap x)

theorem chainHomotopic_refl {A B : DgModule S G} (f : ChainMap A B) : ChainHomotopic f f := by
  refine ⟨0, fun {i} {x} _ => ?_, fun x => ?_⟩
  · simpa using (B.toGradedModule.piece (i + -1)).zero_mem
  · simp

theorem chainHomotopic_symm {A B : DgModule S G} {f g : ChainMap A B} :
    ChainHomotopic f g → ChainHomotopic g f := by
  rintro ⟨h, hh, hx⟩
  refine ⟨-h, fun {i} {x} hx' => ?_, fun x => ?_⟩
  · simpa using (B.toGradedModule.piece (i + -1)).neg_mem (hh hx')
  · have := hx x
    simp only [LinearMap.neg_apply, map_neg]
    rw [← neg_add, ← this]
    abel

theorem chainHomotopic_trans {A B : DgModule S G} {f g k : ChainMap A B} :
    ChainHomotopic f g → ChainHomotopic g k → ChainHomotopic f k := by
  rintro ⟨h₁, hh₁, hx₁⟩ ⟨h₂, hh₂, hx₂⟩
  refine ⟨h₁ + h₂, fun {i} {x} hx' => ?_, fun x => ?_⟩
  · simpa using (B.toGradedModule.piece (i + -1)).add_mem (hh₁ hx') (hh₂ hx')
  · simp only [LinearMap.add_apply, map_add]
    rw [show f.toHom.toLinearMap x - k.toHom.toLinearMap x =
      (f.toHom.toLinearMap x - g.toHom.toLinearMap x) +
        (g.toHom.toLinearMap x - k.toHom.toLinearMap x) by abel, hx₁ x, hx₂ x]
    abel

/-- Chain homotopy is an equivalence relation on chain maps. -/
def homotopySetoid (A B : DgModule S G) : Setoid (ChainMap A B) where
  r := ChainHomotopic
  iseqv := ⟨chainHomotopic_refl, chainHomotopic_symm, chainHomotopic_trans⟩

/-- Morphisms of `H⁰(Ch_S)` (Def. 7.6.3): chain maps modulo chain homotopy. -/
def H0Hom (A B : DgModule S G) : Type _ := Quotient (homotopySetoid A B)

end DgModule


/-! ## Definition 7.6.5: the compatibility (7.6.1) and the differential graded nerve -/

/-- The shape of the identity (7.6.1): for an `n`-simplex with vertices `v₀,…,vₙ`,
`∑_{k=0}^n (-1)^k f_{σ|[k…n]} ∘ f_{σ|[0…k]} = ∑_{k=1}^{n-1} (-1)^k f_{σ|[0…k̂…n]}`.
Here `left k = f_{σ|[0…k]} : A_{v₀} → A_{v_k}` (`B k = A_{v_k}`), `right k = f_{σ|[k…n]} :
A_{v_k} → A_{vₙ}` and `face k = f_{σ|[0…k̂…n]} : A_{v₀} → A_{vₙ}`. -/
def dgCompatibility {A C : Type*} [AddCommGroup C] {B : ℕ → Type*} (n : ℕ)
    (left : ∀ k, A → B k) (right : ∀ k, B k → C) (face : ℕ → A → C) : Prop :=
  ∀ x : A, (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k • right k (left k x)) =
    ∑ k ∈ Finset.Ico 1 n, (-1 : ℤ) ^ k • face k x

section Nerve

variable {Z : SemiBase} {S : Type*} [Ring S] {G : GradedRingStr S}

/-- Clamping `k : ℕ` to a vertex index `min k n : Fin (n+1)`. -/
def clampFin (n k : ℕ) : Fin (n + 1) := ⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩

/-- The increasing embedding `t ↦ i + t` of the interval `[i, j]` into `Fin (n+1)`
(`i + t ≤ max i j` always, so no hypothesis `i ≤ j` is needed). -/
def intervalEmb {n : ℕ} (i j : Fin (n + 1)) : Fin (j.val - i.val + 1) → Fin (n + 1) :=
  fun t => ⟨i.val + t.val, by have := t.isLt; have := j.isLt; have := i.isLt; omega⟩

theorem intervalEmb_strictMono {n : ℕ} (i j : Fin (n + 1)) : StrictMono (intervalEmb i j) := by
  intro s t hst
  rw [Fin.lt_def] at hst ⊢
  show i.val + s.val < i.val + t.val
  omega

theorem intervalEmb_zero {n : ℕ} (i j : Fin (n + 1)) : intervalEmb i j 0 = i :=
  Fin.ext (by simp [intervalEmb])

theorem intervalEmb_last {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    intervalEmb i j (Fin.last _) = j := by
  have h' : i.val ≤ j.val := h
  apply Fin.ext
  show i.val + (j.val - i.val) = j.val
  omega

theorem clampFin_zero_le {n : ℕ} (k : ℕ) : (0 : Fin (n + 1)) ≤ clampFin n k := by
  rw [Fin.le_def]; exact Nat.zero_le _

theorem clampFin_le_last {n : ℕ} (k : ℕ) : clampFin n k ≤ Fin.last n := by
  rw [Fin.le_def]; exact Nat.le_of_lt_succ (clampFin n k).isLt

/-- Transport of elements along an equality of vertices. -/
def vertexCast (obj : Z.cell 0 → GradedModule S G) {v w : Z.cell 0} (h : v = w) :
    (obj v).carrier → (obj w).carrier :=
  cast (congrArg (fun u => (obj u).carrier) h)

theorem SemiBase.lastVertex_zero (Z : SemiBase) (v : Z.cell 0) : Z.lastVertex v = Z.vertex v :=
  congrArg (Z.vertexAt v) (Fin.ext (by simp))

/-- `f_{σ|[f(0)…f(m)]}`: the structure map of the face `σ|[f 0 … f m]` of `σ`, regarded as a map
`A_{σ(i)} → A_{σ(j)}` for `i = f 0`, `j = f m` (the equalities `vertex (σ|f) = σ(f 0)`,
`lastVertex (σ|f) = σ(f m)` of FA01 are used to transport). -/
def faceEdge (obj : Z.cell 0 → GradedModule S G)
    (map : ∀ {n : ℕ} (σ : Z.cell n),
      GradedModule.Hom (obj (Z.vertex σ)) (obj (Z.lastVertex σ)) (1 - (n : ℤ)))
    {n m : ℕ} (σ : Z.cell n) (f : Fin (m + 1) → Fin (n + 1)) (hf : StrictMono f)
    {i j : Fin (n + 1)} (hi : f 0 = i) (hj : f (Fin.last m) = j) :
    (obj (Z.vertexAt σ i)).carrier → (obj (Z.vertexAt σ j)).carrier :=
  fun x =>
    vertexCast obj ((Z.lastVertex_face σ f hf).trans (congrArg (Z.vertexAt σ) hj))
      ((map (Z.face σ f hf)).toLinearMap
        (vertexCast obj
          ((congrArg (Z.vertexAt σ) hi).symm.trans (Z.vertex_face σ f hf).symm) x))

/-- `f_{σ|[0…k]} : A_{v₀} → A_{v_k}` (`k` clamped to `n`). -/
def leftEdge (obj : Z.cell 0 → GradedModule S G)
    (map : ∀ {n : ℕ} (σ : Z.cell n),
      GradedModule.Hom (obj (Z.vertex σ)) (obj (Z.lastVertex σ)) (1 - (n : ℤ)))
    {n : ℕ} (σ : Z.cell n) (k : ℕ) :
    (obj (Z.vertex σ)).carrier → (obj (Z.vertexAt σ (clampFin n k))).carrier :=
  faceEdge obj map σ (intervalEmb 0 (clampFin n k)) (intervalEmb_strictMono _ _)
    (intervalEmb_zero _ _) (intervalEmb_last (clampFin_zero_le k))

/-- `f_{σ|[k…n]} : A_{v_k} → A_{vₙ}` (`k` clamped to `n`). -/
def rightEdge (obj : Z.cell 0 → GradedModule S G)
    (map : ∀ {n : ℕ} (σ : Z.cell n),
      GradedModule.Hom (obj (Z.vertex σ)) (obj (Z.lastVertex σ)) (1 - (n : ℤ)))
    {n : ℕ} (σ : Z.cell n) (k : ℕ) :
    (obj (Z.vertexAt σ (clampFin n k))).carrier → (obj (Z.lastVertex σ)).carrier :=
  faceEdge obj map σ (intervalEmb (clampFin n k) (Fin.last n)) (intervalEmb_strictMono _ _)
    (intervalEmb_zero _ _) (intervalEmb_last (clampFin_le_last k))

theorem succAbove_zero_of_pos {m : ℕ} (p : Fin (m + 2)) (hp : 0 < p.val) : p.succAbove 0 = 0 := by
  rw [Fin.succAbove_of_castSucc_lt]
  · simp
  · rw [Fin.lt_def]; simpa using hp

theorem succAbove_last_of_lt {m : ℕ} (p : Fin (m + 2)) (hp : p.val < m + 1) :
    p.succAbove (Fin.last m) = Fin.last (m + 1) := by
  rw [Fin.succAbove_of_le_castSucc]
  · simp
  · rw [Fin.le_def]; simpa using Nat.le_of_lt_succ hp

/-- `f_{σ|[0…k̂…n]} : A_{v₀} → A_{vₙ}` for `1 ≤ k ≤ n - 1` (the face omitting only the interior
vertex `k`), and `0` outside this range (where it is not used in (7.6.1)). -/
def skipEdge (obj : Z.cell 0 → GradedModule S G)
    (map : ∀ {n : ℕ} (σ : Z.cell n),
      GradedModule.Hom (obj (Z.vertex σ)) (obj (Z.lastVertex σ)) (1 - (n : ℤ)))
    {n : ℕ} (σ : Z.cell n) (k : ℕ) :
    (obj (Z.vertex σ)).carrier → (obj (Z.lastVertex σ)).carrier :=
  match n, σ with
  | 0, _ => fun _ => 0
  | m + 1, σ => fun x =>
      if h : 1 ≤ k ∧ k < m + 1 then
        faceEdge obj map σ (Fin.succAbove (⟨k, by omega⟩ : Fin (m + 2)))
          (Fin.strictMono_succAbove _)
          (succAbove_zero_of_pos _ (by simp; omega)) (succAbove_last_of_lt _ (by simp; omega)) x
      else 0

end Nerve

section NerveDef

variable {Z : SemiBase} {S : Type*} [Ring S] {G : GradedRingStr S}

/-- **(7.6.1)** for the `n`-simplex `σ`, expressed through the real face maps of `σ`:
the left side composes `f_{σ|[0…k]}` followed by `f_{σ|[k…n]}`, the right side only uses the faces
omitting a single interior vertex. -/
def DgRelation (obj : Z.cell 0 → GradedModule S G)
    (map : ∀ {n : ℕ} (σ : Z.cell n),
      GradedModule.Hom (obj (Z.vertex σ)) (obj (Z.lastVertex σ)) (1 - (n : ℤ)))
    {n : ℕ} (σ : Z.cell n) : Prop :=
  dgCompatibility (A := (obj (Z.vertex σ)).carrier) (C := (obj (Z.lastVertex σ)).carrier)
    (B := fun k => (obj (Z.vertexAt σ (clampFin n k))).carrier) n
    (leftEdge obj map σ) (rightEdge obj map σ) (skipEdge obj map σ)

/-- **Definition 7.6.5 (i)–(ii), (7.6.1)**: a diagram `Z• → N_dg(Ch_S)` over a semisimplicial set:
a graded `S`-module `A_v` for each vertex, and for every `n`-simplex `σ` a degree `1 - n` map
`f_σ : A_{σ(0)} → A_{σ(n)}`, subject to (7.6.1) for every simplex. -/
structure DgNerveDiagram (Z : SemiBase) (S : Type*) [Ring S] (G : GradedRingStr S) where
  obj : Z.cell 0 → GradedModule S G
  map : ∀ {n : ℕ} (σ : Z.cell n),
    GradedModule.Hom (obj (Z.vertex σ)) (obj (Z.lastVertex σ)) (1 - (n : ℤ))
  relation : ∀ {n : ℕ} (σ : Z.cell n), DgRelation obj (fun {_} σ => map σ) σ

/-- A simplex of a simplicial set is *degenerate* if it is the image of a lower-dimensional simplex
along a surjection `Δⁿ → Δᵐ`, `m < n`. -/
def IsDegenerate (X : SimpBase) {n : ℕ} (σ : X.cell n) : Prop :=
  ∃ (m : ℕ) (_ : m < n) (s : Fin (n + 1) → Fin (m + 1)) (hs : Monotone s),
    Function.Surjective s ∧ ∃ τ : X.cell m, σ = X.map τ s hs

/-- **Definition 7.6.5 (7.6.2)**: for a *simplicial* set, additionally `f_σ = id` for a degenerate
`1`-simplex (a loop at a vertex `v`, so `A_{σ(0)} = A_{σ(1)} = A_v`) and `f_σ = 0` for every other
degenerate simplex.  (For a semisimplicial set (7.6.2) is ignored.) -/
structure SimpDgNerveDiagram (X : SimpBase) (S : Type*) [Ring S] (G : GradedRingStr S) extends
    DgNerveDiagram X.toSemiBase S G where
  degenerate_one : ∀ σ : X.cell 1, IsDegenerate X σ →
    ∀ h : X.toSemiBase.vertex σ = X.toSemiBase.lastVertex σ, ∀ x,
      (map σ).toLinearMap x = vertexCast obj h x
  degenerate_zero : ∀ {n : ℕ} (σ : X.cell n), n ≠ 1 → IsDegenerate X σ →
    ∀ x, (map σ).toLinearMap x = 0

end NerveDef


/-! ## Low-dimensional readings of (7.6.1) (Pardon p. 68, i–iii) -/

section LowDim

variable {Z : SemiBase} {S : Type*} [Ring S] {G : GradedRingStr S}
  (obj : Z.cell 0 → GradedModule S G)
  (map : ∀ {n : ℕ} (σ : Z.cell n),
    GradedModule.Hom (obj (Z.vertex σ)) (obj (Z.lastVertex σ)) (1 - (n : ℤ)))

/-- `n = 0`: (7.6.1) says `f₀ ∘ f₀ = 0`, so `(A_v, f₀)` is a complex. Here `f₀ = f_{σ|[0]}` and the
two factors are the left and right edge of the trivial decomposition of the vertex `σ`. -/
theorem dgRelation_zero (σ : Z.cell 0) :
    DgRelation obj map σ ↔ ∀ x, rightEdge obj map σ 0 (leftEdge obj map σ 0 x) = 0 := by
  simp [DgRelation, dgCompatibility]

/-- `n = 1`: (7.6.1) says `f₀₁ ∘ f₀ = f₁ ∘ f₀₁`, i.e. `f₀₁ : (A₀, f₀) → (A₁, f₁)` is a chain map. -/
theorem dgRelation_one (σ : Z.cell 1) :
    DgRelation obj map σ ↔
      ∀ x, rightEdge obj map σ 0 (leftEdge obj map σ 0 x) =
        rightEdge obj map σ 1 (leftEdge obj map σ 1 x) := by
  have h : Finset.Ico 1 1 = ∅ := by decide
  simp [DgRelation, dgCompatibility, Finset.sum_range_succ, h, add_neg_eq_zero]

/-- `n = 2`: (7.6.1) says `f₀₁₂ f₀ − f₁₂ f₀₁ + f₂ f₀₁₂ = −f₀₂`, i.e. `f₀₁₂` is a chain homotopy
between `f₀₂` and `f₁₂ ∘ f₀₁`. -/
theorem dgRelation_two (σ : Z.cell 2) :
    DgRelation obj map σ ↔
      ∀ x, rightEdge obj map σ 0 (leftEdge obj map σ 0 x) -
          rightEdge obj map σ 1 (leftEdge obj map σ 1 x) +
          rightEdge obj map σ 2 (leftEdge obj map σ 2 x) = -skipEdge obj map σ 1 x := by
  have h : Finset.Ico 1 2 = {1} := by decide
  simp [DgRelation, dgCompatibility, Finset.sum_range_succ, h, sub_eq_add_neg]

end LowDim

/-! ## The forgetful maps (7.6.3) `Ch_S → N_dg(Ch_S) → H⁰(Ch_S)` on diagrams -/

namespace GradedModule.Hom

variable {S : Type*} [Ring S] {G : GradedRingStr S} {A B : GradedModule S G}

/-- Reindexing the degree of a homogeneous map along an equality of degrees. -/
def cast {k k' : ℤ} (h : k = k') (f : Hom A B k) : Hom A B k' :=
  ⟨f.toLinearMap, by subst h; exact f.homogeneous⟩

/-- The zero map is homogeneous of every degree. -/
def zero (A B : GradedModule S G) (k : ℤ) : Hom A B k :=
  ⟨0, fun {i} {x} _ => by simpa using (B.piece (i + k)).zero_mem⟩

end GradedModule.Hom

section ChDiagram

variable {Z : SemiBase} {S : Type*} [Ring S] {G : GradedRingStr S}

/-- The data of (7.6.1) attached to a diagram `Z• → Ch_S` as in the `N_dg` description:
`f_σ = d_v` for `σ = v`, `f_σ = f_e` (a chain map) for an edge, and `f_σ = 0` for `dim σ ≥ 2`
("the higher homotopies `{f_σ}_{dim σ ≥ 2}` are all zero"). -/
def chMapData (obj : Z.cell 0 → DgModule S G)
    (edge : ∀ e : Z.cell 1, DgModule.ChainMap (obj (Z.vertex e)) (obj (Z.lastVertex e))) :
    ∀ {n : ℕ} (σ : Z.cell n), GradedModule.Hom (obj (Z.vertex σ)).toGradedModule
      (obj (Z.lastVertex σ)).toGradedModule (1 - (n : ℤ)) :=
  fun {n} σ =>
    match n, σ with
    | 0, σ => by
        rw [Z.lastVertex_zero σ]
        exact GradedModule.Hom.cast (by simp) (obj (Z.vertex σ)).d
    | 1, σ => GradedModule.Hom.cast (by simp) (edge σ).toHom
    | _ + 2, _ => GradedModule.Hom.zero _ _ _

/-- A diagram `Z• → Ch_S` over a semisimplicial set (Pardon p. 67, i, ii, iv): dg modules `A_v`,
chain maps `f_e` for edges, and `f_{e₁₂} ∘ f_{e₀₁} = f_{e₀₂}` for every `2`-simplex (written on
the real faces of `τ`; the sign `k = 1` term of `dgRelation_two` with zero homotopy). -/
structure ChDiagram (Z : SemiBase) (S : Type*) [Ring S] (G : GradedRingStr S) where
  obj : Z.cell 0 → DgModule S G
  edge : ∀ e : Z.cell 1, DgModule.ChainMap (obj (Z.vertex e)) (obj (Z.lastVertex e))
  triangle : ∀ (τ : Z.cell 2) x,
    rightEdge (fun v => (obj v).toGradedModule) (chMapData obj edge) τ 1
        (leftEdge (fun v => (obj v).toGradedModule) (chMapData obj edge) τ 1 x) =
      skipEdge (fun v => (obj v).toGradedModule) (chMapData obj edge) τ 1 x

/-- **Statement** (7.6.3, first arrow): the data `chMapData` of a diagram `Z• → Ch_S` satisfies
(7.6.1) in every dimension (vacuous for `n ≥ 3` and `n = 2` reduces to `triangle`, `n = 1` to the
chain-map property, `n = 0` to `d² = 0`). -/
def ChDiagram.NerveRelations (D : ChDiagram Z S G) : Prop :=
  ∀ {n : ℕ} (σ : Z.cell n),
    DgRelation (fun v => (D.obj v).toGradedModule) (chMapData D.obj D.edge) σ

/-- The forgetful map `Ch_S → N_dg(Ch_S)` on diagrams, assuming the verification of (7.6.1). -/
def ChDiagram.toDgNerveDiagram (D : ChDiagram Z S G) (h : D.NerveRelations) :
    DgNerveDiagram Z S G where
  obj v := (D.obj v).toGradedModule
  map σ := chMapData D.obj D.edge σ
  relation σ := h σ

/-- A diagram `Z• → Ch_S` over a simplicial set also asks (iii): degenerate edges are
identities. -/
structure SimpChDiagram (X : SimpBase) (S : Type*) [Ring S] (G : GradedRingStr S) extends
    ChDiagram X.toSemiBase S G where
  degenerate_edge : ∀ e : X.cell 1, IsDegenerate X e →
    ∀ h : X.toSemiBase.vertex e = X.toSemiBase.lastVertex e, ∀ x,
      (edge e).toHom.toLinearMap x = vertexCast (fun v => (obj v).toGradedModule) h x

/-- A diagram `Z• → H⁰(Ch_S)` (the nerve of `H⁰(Ch_S)`, Def. 7.6.3): dg modules `A_v`, a
representative chain map for every edge, and for every `2`-simplex `τ` the *existence* of a
chain homotopy between `f_{τ|[1 2]} ∘ f_{τ|[0 1]}` and `f_{τ|[0 2]}`, i.e. the relation
`[f₁₂]∘[f₀₁] = [f₀₂]` in `H⁰(Ch_S)`; the homotopy `f_τ` (degree `-1`) is not remembered as data
(it is the `n = 2` case of (7.6.1), see `dgRelation_two`). -/
structure H0Diagram (Z : SemiBase) (S : Type*) [Ring S] (G : GradedRingStr S) where
  obj : Z.cell 0 → DgModule S G
  edge : ∀ e : Z.cell 1, DgModule.ChainMap (obj (Z.vertex e)) (obj (Z.lastVertex e))
  homotopic : ∀ τ : Z.cell 2,
    ∃ h : (obj (Z.vertex τ)).toGradedModule.carrier →ₗ[S]
        (obj (Z.lastVertex τ)).toGradedModule.carrier,
      GradedModule.IsHomogeneousMap (obj (Z.vertex τ)).toGradedModule
        (obj (Z.lastVertex τ)).toGradedModule (-1) h ∧
      ∀ x, rightEdge (fun v => (obj v).toGradedModule) (chMapData obj edge) τ 1
            (leftEdge (fun v => (obj v).toGradedModule) (chMapData obj edge) τ 1 x) -
          skipEdge (fun v => (obj v).toGradedModule) (chMapData obj edge) τ 1 x =
        (obj (Z.lastVertex τ)).d.toLinearMap (h x) + h ((obj (Z.vertex τ)).d.toLinearMap x)

/-- The composite forgetful map `Ch_S → H⁰(Ch_S)` on diagrams (take the zero homotopy). -/
def ChDiagram.toH0Diagram (D : ChDiagram Z S G) : H0Diagram Z S G where
  obj := D.obj
  edge := D.edge
  homotopic τ :=
    ⟨0, fun {i} {x} _ => by
        simpa using ((D.obj (Z.lastVertex τ)).toGradedModule.piece (i + -1)).zero_mem,
      fun x => by rw [D.triangle τ x]; simp⟩

end ChDiagram

end ImplicitAtlas.Full.FA
end
