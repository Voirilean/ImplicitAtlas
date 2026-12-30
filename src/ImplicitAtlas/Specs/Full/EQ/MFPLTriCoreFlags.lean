import ImplicitAtlas.Specs.Full.EQ.SimplexModelSplit

/-! Finite sign arrangements for the interior subdivision in Pardon §8.7.
Profiles record *weak* signs, so inclusion goes from a cell to a face.
The first vertex of a flag is the centre of the largest cell. -/

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFPLTriCore

open Set
open scoped Classical

abbrev Tests (a : ℕ) := Finset (Euc a →ᵃ[ℝ] ℝ)
abbrev Flag (a : ℕ) := (n : ℕ) × (Fin (n + 1) → Euc a)
abbrev Simplex (n : ℕ) := (simplexCells n).space

variable {a : ℕ}

def profile (H : Tests a) (x : Euc a) : Set (↥H × Bool) :=
  {p | if p.2 then 0 ≤ p.1.val x else p.1.val x ≤ 0}

def Respects (H : Tests a) (P : Set (Euc a)) : Prop :=
  ∀ x ∈ P, ∀ y, profile H x ⊆ profile H y → y ∈ P

def Centres (H : Tests a) (P C : Set (Euc a)) : Prop :=
  C.Finite ∧ C ⊆ P ∧ ∀ x ∈ P, ∃! c, c ∈ C ∧ profile H c = profile H x

def flags (H : Tests a) (C : Set (Euc a)) : Set (Flag a) :=
  {p | (∀ i, p.2 i ∈ C) ∧ StrictMono fun i => profile H (p.2 i)}

def point (p : Flag a) (v : Simplex p.1) : Euc a :=
  ∑ i, v.val i • p.2 i

def HullTests : Prop :=
  ∀ (b : ℕ) (A : Finset (Euc b)), ∃ H : Tests b, Respects H (convexHull ℝ (A : Set (Euc b)))

def RayExit : Prop :=
  ∀ (b : ℕ) (H : Tests b) (P : Set (Euc b)), IsCompact P → Respects H P →
    ∀ x ∈ P, ∀ c ∈ P, profile H c = profile H x → x ≠ c →
      ∃! u : ℝ × Euc b, u.1 ∈ Ioo (0 : ℝ) 1 ∧ u.2 ∈ P ∧
        profile H x ⊂ profile H u.2 ∧ x = (1 - u.1) • c + u.1 • u.2

def FlagGeometry : Prop :=
  ∀ (b : ℕ) (H : Tests b) (C : Set (Euc b)), C.Finite →
    (flags H C).Finite ∧ ∀ p ∈ flags H C,
      (∀ v, profile H (p.2 0) ⊆ profile H (point p v)) ∧
      (∀ v : Simplex p.1, (∀ j, 0 < v.val j) → profile H (point p v) = profile H (p.2 0)) ∧
      ∃ L : Euc (p.1 + 1) →ᵃ[ℝ] Euc b, ∃ R : Euc b →ᵃ[ℝ] Euc (p.1 + 1),
        ∀ v, point p v = L v.val ∧ R (point p v) = v.val

def OpenPartition : Prop :=
  ∀ (b : ℕ) (H : Tests b) (P C : Set (Euc b)), IsCompact P → Respects H P →
    Centres H P C → ∀ x ∈ P, ∃! p, p ∈ flags H C ∧
      ∃ v : Simplex p.1, (∀ j, 0 < v.val j) ∧ point p v = x

end ImplicitAtlas.Full.EQ.MFPLTriCore
