import ImplicitAtlas.Specs.Full.HF.ArnoldFlow
import ImplicitAtlas.Specs.Full.MC.MorseSingularComparison

/-! Algebraic finiteness and support consequences of the ordinary Morse
comparison, without assuming MC's separately listed Betti conditions. -/
noncomputable section
open scoped Classical Manifold Topology
namespace ImplicitAtlas.Full.HF

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}

theorem morseIndex_le_dim [FiniteDimensional ℝ E] (f : X → ℝ) (x : X) :
    MC.morseIndex E f x ≤ Module.finrank ℝ E := by
  unfold MC.morseIndex
  apply csSup_le
  · refine ⟨0, ⊥, by simp, ?_⟩
    intro v hv hne
    simp at hv
    exact (hne hv).elim
  · rintro k ⟨W, rfl, _⟩
    exact Submodule.finrank_le W

section Morse
variable {P : Type} [Fintype P] {ind : P → ℤ} (D : MC.RigidTrajectoryData P ind)

/-- Rational Morse homology is a quotient of a submodule of a finite vector space. -/
theorem rationalMorseFinite (k : ℕ) : FiniteDimensional ℚ (MC.Comparison.QH D k) := by infer_instance

/-- There are no homogeneous cycles, and hence no homology, outside
the range of actual Morse indices. -/
theorem rationalMorseZero (k : ℕ) (h : ∀ p, ind p ≠ (k : ℤ)) :
    Subsingleton (MC.Comparison.QH D k) := by
  letI : Subsingleton (MC.Comparison.qCycles D k) :=
    ⟨fun a b => Subtype.ext (funext fun p => by
      exact (a.property.2 p (h p)).trans (b.property.2 p (h p)).symm)⟩
  exact (Submodule.Quotient.mk_surjective (MC.Comparison.qBoundaries D k)).subsingleton

/-- Finite-dimensionality of the dual yields finite-dimensionality of
the original vector space; no prior finiteness of ordinary homology used. -/
theorem rationalEval_injective (V : Type) [AddCommGroup V] [Module ℚ V] :
    Function.Injective (Module.Dual.eval ℚ V) := by
  let b := Basis.ofVectorSpace ℚ V
  intro x y h
  apply b.repr.injective
  ext i
  exact congrArg (fun g : Module.Dual ℚ (Module.Dual ℚ V) => g (b.coord i)) h

theorem finiteDualOriginal (V : Type) [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ (Module.Dual ℚ V)] : FiniteDimensional ℚ V :=
  FiniteDimensional.of_injective (Module.Dual.eval ℚ V) (rationalEval_injective V)

/-- The actual MC04 comparison is with the rational dual. Finite
dimensions and the high-degree vanishing follow without reading
MC.Comparison.Computation's Betti conditions as a premise. -/
theorem bettiFinite_of_MorseComparison (M : GW.ClosedSymplectic E X)
    (hc : MC.Comparison.RationalComparison D X)
    (hbound : ∀ p, ind p ≤ (Module.finrank ℝ E : ℤ)) :
    HF08BettiFinite M := by
  constructor
  · intro k
    let e := (hc k).some
    letI := rationalMorseFinite D k
    letI : FiniteDimensional ℚ (Module.Dual ℚ ↥(VFC.HQ k X)) :=
      FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
    exact finiteDualOriginal _
  · intro k hk
    have hne (p : P) : ind p ≠ (k : ℤ) := by
      have hp := hbound p
      exact ne_of_lt (lt_of_le_of_lt hp (by exact_mod_cast hk))
    letI := rationalMorseZero D k hne
    let e := (hc k).some
    letI : Subsingleton (Module.Dual ℚ ↥(VFC.HQ k X)) :=
      e.symm.injective.subsingleton
    have hh := rationalEval_injective ↥(VFC.HQ k X)
    exact hh.subsingleton

end Morse

theorem bettiSum_fin :
    HF08BettiSum E X = MC.Comparison.bettiSum X (Module.finrank ℝ E) := by
  unfold HF08BettiSum MC.Comparison.bettiSum
  exact (Fin.sum_univ_eq_sum_range (fun k => Module.finrank ℚ (VFC.HQ k X)) (Module.finrank ℝ E + 1)).symm

/-- Actual Morse input and a single geometric comparison, not a proposed
dimension or unrelated homology equivalence. This is the remaining
ordinary Morse theorem (with existence of a Morse–Smale function). -/
def HF08MorseBettiConstruction (M : GW.ClosedSymplectic E X) : Prop :=
  ∃ (J : MC.CompatibleJ M) (f : X → ℝ) (F : MC.GradientFlow J f),
    MC.IsMorse E f ∧ MC.IsMorseSmale F ∧
    ∃ (P : Type) (inst : Fintype P),
      letI := inst
      ∃ e : P ≃ ↥(MC.criticalLocus E f),
        ∃ T : MC.Comparison.Descents J f (fun p => ((e p).val, PUnit.unit)),
          MC.Comparison.RationalComparison T.data X

theorem bettiFinite_of_geometricMorse [FiniteDimensional ℝ E]
    (M : GW.ClosedSymplectic E X) (h : HF08MorseBettiConstruction M) :
    HF08BettiFinite M := by
  obtain ⟨J,f,F,_,_,P,inst,e,T,hT⟩ := h
  letI := inst
  apply bettiFinite_of_MorseComparison T.data M hT
  intro p
  change (MC.morseIndex E f (e p).val : ℤ) ≤ (Module.finrank ℝ E : ℤ)
  exact_mod_cast morseIndex_le_dim (E := E) f (e p).val

theorem morseBettiConstruction_of_standard (M : GW.ClosedSymplectic E X)
    (hex : ∃ (J : MC.CompatibleJ M) (f : X → ℝ) (F : MC.GradientFlow J f),
      MC.IsMorse E f ∧ MC.IsMorseSmale F)
    (h : MC.Comparison.StandardMorse M) :
    HF08MorseBettiConstruction M := by
  obtain ⟨J,f,F,hm,hs⟩ := hex
  let P := ↥(MC.criticalLocus E f)
  letI : Fintype P := (h.2 J f F hs).1.fintype
  refine ⟨J,f,F,hm,hs,P,inferInstance,Equiv.refl P,?_⟩
  obtain ⟨T,hT⟩ := (h.2 J f F hs).2 P PUnit
    (fun p => (p.val, PUnit.unit)) (Equiv.refl P) (fun _ => rfl) (fun _ _ => rfl)
  obtain ⟨hc,hi,hd⟩ := hT.1
  exact ⟨T, MC.Comparison.rational_of_integral T.data X hc hi h.1 hd⟩

end ImplicitAtlas.Full.HF
end

