import ImplicitAtlas.Specs.Full.EQ.CircleVirtual

/-!
# Elementary facts for Def. 8.4.2 (8.4.7)–(8.4.16)

Unfolding lemmas for the target-level definitions of `ImplicitAtlas.Full.EQ.CircleVirtual`:
the inverse images `orbitSupport a K = π⁻¹(K)` are S¹-invariant and commute with union,
the chain degree `circleChainDegree`, and the pasting laws of the canonical square `pushGysinSquare`
of (8.0.3).
-/

open CategoryTheory

namespace ImplicitAtlas.Full.EQ

noncomputable section

/-! ## Inverse images under π : X → X/S¹ -/

section OrbitSupport

variable {X : Type} [TopologicalSpace X] (a : Rotation X)

theorem orbitSupport_mono {K L : Set (Orbits a)} (h : K ⊆ L) :
    orbitSupport a K ⊆ orbitSupport a L := fun x hx => h hx

theorem orbitSupport_empty : orbitSupport a ∅ = ∅ := by
  ext x
  simp [mem_orbitSupport]

theorem orbitSupport_union (K L : Set (Orbits a)) :
    orbitSupport a (K ∪ L) = orbitSupport a K ∪ orbitSupport a L := by
  ext x
  simp [mem_orbitSupport]

theorem orbitSupport_inter (K L : Set (Orbits a)) :
    orbitSupport a (K ∩ L) = orbitSupport a K ∩ orbitSupport a L := by
  ext x
  simp [mem_orbitSupport]

@[simp]
theorem orbitSupport_full : orbitSupport a Set.univ = Set.univ := rfl

/-- `π⁻¹(K)` is S¹-invariant. -/
theorem orbitSupport_act {K : Set (Orbits a)} (t : Circle) {x : X}
    (hx : x ∈ orbitSupport a K) : a.act t x ∈ orbitSupport a K := by
  have e : (Quot.mk (fun x y : X => ∃ t : Circle, a.act t x = y) x : Orbits a) =
      Quot.mk (fun x y : X => ∃ t : Circle, a.act t x = y) (a.act t x) :=
    Quot.sound ⟨t, rfl⟩
  rw [mem_orbitSupport, ← e]
  exact hx

/-- The image of `π⁻¹(K)` is contained in `K`. -/
theorem orbitProjection_mem_orbitSupport {K : Set (Orbits a)} {x : X}
    (hx : x ∈ orbitSupport a K) :
    (Quot.mk (fun x y : X => ∃ t : Circle, a.act t x = y) x : Orbits a) ∈ K := hx

end OrbitSupport

/-! ## The chain degree of `C^{S¹}_{•−1}` in (8.4.7) -/

theorem circleChainDegree_eq (d : ℤ) (n : ℕ) (q q' : ℤ) :
    circleChainDegree d n q = q' ↔ d + (n : ℤ) - q - 1 = q' := Iff.rfl

theorem circleChainDegree_sub_one (d : ℤ) (n : ℕ) (q : ℤ) :
    circleChainDegree d n (q + 1) = circleChainDegree d n q - 1 := by
  simp only [circleChainDegree]
  omega

theorem circleChainDegree_nonneg_iff (d : ℤ) (n : ℕ) (q : ℤ) :
    0 ≤ circleChainDegree d n q ↔ d + (n : ℤ) - 1 ≥ q := by
  simp only [circleChainDegree]
  omega

/-- Degree range of (8.4.7): in cochain degree `q ≥ d + dimE_A` the complex
`C^{S¹,vir}(− rel ∂;A)^{IJ}` has no chains left (`CircleDegreeShapeStatement` applies). -/
theorem circleChainDegree_neg_of_le (d : ℤ) (n : ℕ) {q : ℤ} (h : d + (n : ℤ) ≤ q) :
    circleChainDegree d n q < 0 := by
  simp only [circleChainDegree]
  omega

/-! ## Pasting laws for the canonical square (8.0.3) -/

theorem pushGysinSquare_flip {A B C D : Type} {f : A → B} {g : A → C} {h : B → D} {l : C → D}
    (s : pushGysinSquare f g h l) : pushGysinSquare g f l h := fun z => (s z).symm

theorem pushGysinSquare_id {A B : Type} (f : A → B) : pushGysinSquare f f id id := fun _ => rfl

/-- Paste a square below (8.0.3) along its bottom edge `l : C → D`. -/
theorem pushGysinSquare_paste {A B C D C' D' : Type} {f : A → B} {g : A → C} {h : B → D}
    {l : C → D} {g' : C → C'} {l' : D → D'} {h' : C' → D'}
    (s₁ : pushGysinSquare f g h l) (s₂ : pushGysinSquare l g' l' h') :
    pushGysinSquare f (g' ∘ g) (l' ∘ h) h' := fun z => by
  simp only [Function.comp_apply, s₁ z, s₂ (g z)]

/-- Paste a square to the right of (8.0.3) along its right edge `h : B → D`. -/
theorem pushGysinSquare_paste_right {A B C D B' D' : Type} {f : A → B} {g : A → C} {h : B → D}
    {l : C → D} {f₂ : B → B'} {h₂ : B' → D'} {l₂ : D → D'}
    (s₁ : pushGysinSquare f g h l) (s₂ : pushGysinSquare f₂ h h₂ l₂) :
    pushGysinSquare (f₂ ∘ f) g h₂ (l₂ ∘ l) := fun z => by
  simp only [Function.comp_apply, s₁ z, s₂ (f z)]

/-- Degree-wise commutativity of (8.0.3) is equivalent to commutativity of the square of graded
maps, degreewise. -/
theorem pushGysinDegreeStatement_iff' {R : Type} [CommRing R]
    {Sc Tc Uc Vc : CochainComplex (ModuleCat.{0} R) ℤ}
    (top : Sc ⟶ Tc) (left : Sc ⟶ Uc) (right : Tc ⟶ Vc) (bottom : Uc ⟶ Vc) (q : ℤ) :
    PushGysinDegreeStatement R top left right bottom q ↔
      ∀ z : Sc.X q, (right.f q).hom ((top.f q).hom z) = (bottom.f q).hom ((left.f q).hom z) :=
  Iff.rfl

end

end ImplicitAtlas.Full.EQ
