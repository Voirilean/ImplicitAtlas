import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
open ImplicitAtlas.Full.EL
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz
/-- Each position in the ordered derivative word is assigned to one factor.
Repeated entries encode the integer Leibniz multiplicity. -/
def bumpAllocation {m : ℕ} (d : Fin 2) (i : Fin m) (ω : Fin m → ℕ × ℕ) : Fin m → ℕ × ℕ :=
  fun j => if j = i then ((ω j).1 + if d = 0 then 1 else 0,
                          (ω j).2 + if d = 1 then 1 else 0) else ω j

def extendAllocations (m : ℕ) (d : Fin 2) (L : List (Fin m → ℕ × ℕ)) : List (Fin m → ℕ × ℕ) :=
  L.flatMap (fun ω => List.ofFn (fun i : Fin m => bumpAllocation d i ω))

def onesAllocations (m : ℕ) : ℕ → List (Fin m → ℕ × ℕ)
  | 0 => [fun _ => (0,0)]
  | b+1 => extendAllocations m 1 (onesAllocations m b)

def leibnizAllocations (m : ℕ) : ℕ → ℕ → List (Fin m → ℕ × ℕ)
  | 0, b => onesAllocations m b
  | a+1, b => extendAllocations m 0 (leibnizAllocations m a b)

def multiLeibnizJet (m : ℕ) (G : Fin m → (ℕ × ℕ → PlaneCoord → ℝ))
    (α : ℕ × ℕ) : PlaneCoord → ℝ :=
  fun y => ((leibnizAllocations m α.1 α.2).map (fun ω => ∏ i, G i (ω i) y)).sum

def AllocatedHolder (V : Set PlaneCoord) (m : ℕ) (p : ℝ≥0∞)
    (G : Fin m → (ℕ × ℕ → PlaneCoord → ℝ)) (α : ℕ × ℕ)
    (q : (Fin m → ℕ × ℕ) → Fin m → ℝ≥0∞) : Prop :=
  ∀ ω : Fin m → ℕ × ℕ, (∑ i, (ω i).1) ≤ α.1 → (∑ i, (ω i).2) ≤ α.2 →
    (∀ i : Fin m, p ≤ q ω i) ∧ (∑ i, 1 / (q ω i).toReal = 1 / p.toReal) ∧
    (∀ i : Fin m, Memℒp (G i (ω i)) (q ω i) (volume.restrict V))

/-- Extending the derivative word chooses exactly one of `m` factors for each old occurrence. -/
theorem extendAllocations_length (m : ℕ) (d : Fin 2) (L : List (Fin m → ℕ × ℕ)) :
    (extendAllocations m d L).length = L.length * m := by
  induction L with
  | nil => simp [extendAllocations]
  | cons ω L ih =>
    simp only [extendAllocations, List.flatMap_cons, List.length_append, List.length_ofFn, List.length_cons] at *
    rw [ih, Nat.succ_mul, Nat.add_comm]

/-- Adding an ordered derivative increases its total count by exactly one. -/
theorem bumpAllocation_sums {m : ℕ} (d : Fin 2) (i : Fin m) (ω : Fin m → ℕ × ℕ) :
    (∑ j, (bumpAllocation d i ω j).1) = (∑ j, (ω j).1) + (if d = 0 then 1 else 0) ∧
    (∑ j, (bumpAllocation d i ω j).2) = (∑ j, (ω j).2) + (if d = 1 then 1 else 0) := by
  classical
  have h1 : ∀ j : Fin m, (bumpAllocation d i ω j).1 = (ω j).1 + (if j = i then (if d = 0 then 1 else 0) else 0) := by
    intro j; by_cases h : j = i <;> simp [bumpAllocation,h]
  have h2 : ∀ j : Fin m, (bumpAllocation d i ω j).2 = (ω j).2 + (if j = i then (if d = 1 then 1 else 0) else 0) := by
    intro j; by_cases h : j = i <;> simp [bumpAllocation,h]
  constructor
  · simp only [h1, Finset.sum_add_distrib]; simp
  · simp only [h2, Finset.sum_add_distrib]; simp

/-- Every occurrence in the extended list comes from an actual factor choice. -/
theorem extendAllocations_sums (m : ℕ) (d : Fin 2) (L : List (Fin m → ℕ × ℕ))
    (a b : ℕ) (hL : ∀ ω ∈ L, (∑ i, (ω i).1) = a ∧ (∑ i, (ω i).2) = b) :
    ∀ ω ∈ extendAllocations m d L,
      (∑ i, (ω i).1) = a + (if d = 0 then 1 else 0) ∧
      (∑ i, (ω i).2) = b + (if d = 1 then 1 else 0) := by
  intro z hz
  obtain ⟨ω,hω,hz'⟩ := List.mem_flatMap.mp hz
  obtain ⟨i,hi⟩ := (List.mem_ofFn _ _).mp hz'
  obtain ⟨ha,hb⟩ := hL ω hω
  obtain ⟨ha',hb'⟩ := bumpAllocation_sums d i ω
  rw [ha] at ha'
  rw [hb] at hb'
  rw [← hi]
  exact ⟨ha',hb'⟩

private theorem onesFacts (m b : ℕ) :
    (onesAllocations m b).length = m^b ∧
    ∀ ω ∈ onesAllocations m b, (∑ i, (ω i).1) = 0 ∧ (∑ i, (ω i).2) = b := by
  induction b with
  | zero =>
    constructor
    · simp [onesAllocations]
    · intro ω hω; simp [onesAllocations] at hω; subst ω; simp
  | succ b ih =>
    constructor
    · rw [onesAllocations, extendAllocations_length, ih.1, pow_succ]
    · simpa [onesAllocations] using extendAllocations_sums m 1 (onesAllocations m b) 0 b ih.2

theorem allocationFacts (m : ℕ) (a b : ℕ) :
    (leibnizAllocations m a b).length = m ^ (a+b) ∧
    ∀ ω ∈ leibnizAllocations m a b,
      (∑ i, (ω i).1) = a ∧ (∑ i, (ω i).2) = b := by
  induction a with
  | zero => simpa [leibnizAllocations] using onesFacts m b
  | succ a ih =>
    constructor
    · rw [leibnizAllocations, extendAllocations_length, ih.1, show a+1+b = (a+b)+1 by omega, pow_succ]
    · simpa [leibnizAllocations] using extendAllocations_sums m 0 (leibnizAllocations m a b) a b ih.2

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz
