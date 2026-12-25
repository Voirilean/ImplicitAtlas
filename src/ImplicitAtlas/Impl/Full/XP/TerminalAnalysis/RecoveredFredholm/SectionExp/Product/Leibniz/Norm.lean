import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz.Terms
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Hoelder.Basic
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
open ImplicitAtlas.Full.EL
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz

/-- A list sum of `Lᵖ` functions with a common norm bound. -/
private theorem listSumNorm {ι : Type*} (μ : Measure PlaneCoord) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (f : ι → PlaneCoord → ℝ) (B : ℝ≥0∞) (L : List ι)
    (hf : ∀ ω ∈ L, Memℒp (f ω) p μ) (hB : ∀ ω ∈ L, eLpNorm (f ω) p μ ≤ B) :
    Memℒp (fun y => (L.map (fun ω => f ω y)).sum) p μ ∧
    eLpNorm (fun y => (L.map (fun ω => f ω y)).sum) p μ ≤ (L.length : ℝ≥0∞) * B := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    refine ⟨⟨aestronglyMeasurable_const, ?_⟩, ?_⟩
    · rw [eLpNorm_zero']
      exact ENNReal.zero_lt_top
    · rw [eLpNorm_zero']
      exact bot_le
  | cons ω L ih =>
    have hω : ω ∈ ω :: L := List.mem_cons.2 (Or.inl rfl)
    obtain ⟨h1, h2⟩ := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
      (fun x hx => hB x (List.mem_cons_of_mem _ hx))
    have h0 := hf ω hω
    have hsum : (fun y => ((ω :: L).map (fun ω => f ω y)).sum) =
        f ω + fun y => (L.map (fun ω => f ω y)).sum := by
      funext y
      simp
    rw [hsum]
    refine ⟨h0.add h1, ?_⟩
    refine (eLpNorm_add_le h0.aestronglyMeasurable h1.aestronglyMeasurable hp).trans ?_
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact add_le_add h2 (hB ω hω)

/-- Generalized Hölder for one Leibniz term. -/
private theorem termNorm (V : Set PlaneCoord) (m : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (G : Fin m → (ℕ × ℕ → PlaneCoord → ℝ)) (ω : Fin m → ℕ × ℕ) (r : Fin m → ℝ≥0∞)
    (hr : ∀ i, p ≤ r i) (hs : (∑ i, 1 / (r i).toReal) = 1 / p.toReal)
    (hG : ∀ i, Memℒp (G i (ω i)) (r i) (volume.restrict V)) :
    Memℒp (fun y => ∏ i, G i (ω i) y) p (volume.restrict V) ∧
    eLpNorm (fun y => ∏ i, G i (ω i) y) p (volume.restrict V) ≤
      ∏ i, eLpNorm (G i (ω i)) (r i) (volume.restrict V) := by
  have h := Hoelder.eLpNorm_prod_le m V p hp r (fun i => hp.trans (hr i)) hs
    (fun i => G i (ω i)) hG
  refine ⟨⟨?_, h.trans_lt (ENNReal.prod_lt_top fun i _ => (hG i).eLpNorm_lt_top)⟩, h⟩
  have hm := Finset.aestronglyMeasurable_prod (Finset.univ : Finset (Fin m))
    (f := fun i => G i (ω i)) (μ := volume.restrict V) (fun i _ => (hG i).aestronglyMeasurable)
  exact hm

/-- Every actual Leibniz term is `Lᵖ`, and the whole jet obeys the multinomial bound. -/
theorem allocatedJetNorm (V : Set PlaneCoord) (m : ℕ) (p : ℝ≥0∞) (hp : IsSobolevExponent p)
    (G : Fin m → (ℕ × ℕ → PlaneCoord → ℝ)) (α : ℕ × ℕ)
    (q : (Fin m → ℕ × ℕ) → Fin m → ℝ≥0∞) (hq : AllocatedHolder V m p G α q) :
    Memℒp (multiLeibnizJet m G α) p (volume.restrict V) ∧
    ∀ M : Fin m → ℝ≥0∞,
      (∀ ω : Fin m → ℕ × ℕ, (∑ i, (ω i).1) ≤ α.1 → (∑ i, (ω i).2) ≤ α.2 →
        ∀ i : Fin m, eLpNorm (G i (ω i)) (q ω i) (volume.restrict V) ≤ M i) →
      eLpNorm (multiLeibnizJet m G α) p (volume.restrict V) ≤
        ENNReal.ofReal ((m : ℝ) ^ (α.1 + α.2)) * ∏ i, M i := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := hp.1.le
  have facts := allocationFacts m α.1 α.2
  have term : ∀ ω ∈ leibnizAllocations m α.1 α.2,
      Memℒp (fun y => ∏ i, G i (ω i) y) p (volume.restrict V) ∧
      eLpNorm (fun y => ∏ i, G i (ω i) y) p (volume.restrict V) ≤
        ∏ i, eLpNorm (G i (ω i)) (q ω i) (volume.restrict V) := by
    intro ω hω
    obtain ⟨ha, hb⟩ := facts.2 ω hω
    obtain ⟨h1, h2, h3⟩ := hq ω ha.le hb.le
    exact termNorm V m p hp1 G ω (q ω) h1 h2 h3
  have e : multiLeibnizJet m G α = fun y =>
      ((leibnizAllocations m α.1 α.2).map (fun ω => ∏ i, G i (ω i) y)).sum := rfl
  rw [e]
  refine ⟨?_, fun M hM => ?_⟩
  · exact (listSumNorm (volume.restrict V) p hp1 (fun (ω : Fin m → ℕ × ℕ) (y : PlaneCoord) => ∏ i, G i (ω i) y) ⊤
      (leibnizAllocations m α.1 α.2) (fun ω hω => (term ω hω).1) (fun _ _ => le_top)).1
  · have hb : ∀ ω ∈ leibnizAllocations m α.1 α.2,
        eLpNorm (fun y => ∏ i, G i (ω i) y) p (volume.restrict V) ≤ ∏ i, M i := by
      intro ω hω
      obtain ⟨ha, hb⟩ := facts.2 ω hω
      exact (term ω hω).2.trans (Finset.prod_le_prod' fun i _ => hM ω ha.le hb.le i)
    have h := (listSumNorm (volume.restrict V) p hp1 (fun (ω : Fin m → ℕ × ℕ) (y : PlaneCoord) => ∏ i, G i (ω i) y) (∏ i, M i)
      (leibnizAllocations m α.1 α.2) (fun ω hω => (term ω hω).1) hb).2
    refine h.trans (le_of_eq ?_)
    rw [facts.1, Nat.cast_pow, ENNReal.ofReal_pow (Nat.cast_nonneg m), ENNReal.ofReal_natCast]

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz
