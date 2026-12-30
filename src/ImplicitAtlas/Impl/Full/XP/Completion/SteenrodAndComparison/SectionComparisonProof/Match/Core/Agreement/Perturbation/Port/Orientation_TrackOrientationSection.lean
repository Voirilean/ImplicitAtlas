import VirtualFundamentalClass.Specs.RelativeOrientation
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Prelim
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_TrackChartSign
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_TrackInterior
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_TrackEnds
import VirtualFundamentalClass.Impl.Homology.SimplexOrientationSheet
import VirtualFundamentalClass.Impl.Homology.PunctureCongruence
import VirtualFundamentalClass.Impl.Homology.RelativeRestrictions

open VFC
/-!
# The interior orientation germ section of the track (card `P07CA`, second part)

MW Prop. 8.1.13 (ii), MIT 18.905 Def. 31.8.  On the interior points `0 < t < 1` of the zero set
`track s P` of the parametrized section, the family of conditions
`F x z := ∀ φ a, trackChart oB oE s P x φ a → atPoint z x φ a`
is a `germSection` (relative orientation germ section, `Specs.RelativeOrientation`).

* well-definedness over `{x}` (first clause): `track_interior_geometry` (P07B) gives one chart at `x`;
  by `at_point_congruence` (P06C) `atPoint` is invariant, and exactly invariant, under
  `sameOver {x}`;
* local witnesses (second clause): in an interior chart `φ` at `x` with sign `a`,
  `simplex_orientation_sheet` (P06B) gives a chain `z` and an open `U₁`, the boundary of `z` lies
  off `U₁`, and `z` is `atPoint` at each `y ∈ U₁` for every chart `ψ` whose transition derivative
  `L` is invertible with sign `sgn det L`.  `track_chart_sign_near` supplies such an `L` for all
  interior charts `ψ` at `y` in a smaller neighbourhood `U₂`, with `b = sgn det L · a`.
Compactness of the track (P07A) gives the `CompactSpace` needed by P06B and P06C.
-/

open CategoryTheory TopCat Bundle AlgebraicTopology
open scoped Manifold ContDiff
noncomputable section
namespace XT3PertGen

theorem track_orientation_section :
    ∀ {B : Type} [TopologicalSpace B] [T2Space B] 
    {n r : ℕ} [ChartedSpace (Rn n) B] [IsManifold 𝓘(ℝ, Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Rn r) E] [VectorBundle ℝ (Rn r) E]
    [ContMDiffVectorBundle ∞ (Rn r) E 𝓘(ℝ, Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)), orientedPair oB oE →
    ∀ s : Sec n r E, ∀ d : ℕ, d + r = n → IsCompact (zeros s) →
  ∀ (W : Windows (zeros s)) (p q : Sec n r E)
    (hp : localized s p W.val) (hq : localized s q W.val)
    (c₀ : HQ d ↥(zeros (s+p))) (c₁ : HQ d ↥(zeros (s+q))),
    fundamental oB oE (s+p) c₀ → fundamental oB oE (s+q) c₁ →
      ∀ P, Collared s p q W.val P → 
    germSection {x : ↥(track s P) | x.val.1 ∈ Set.Ioo (0 : ℝ) 1}
      (fun (x : ↥(track s P)) (z : (CQ ↥(track s P)).X (d+1)) =>
        ∀ (φ : PartialHomeomorph (Rn (d+1)) ↥(track s P)) (a : ℚ),
          trackChart oB oE s P x φ a → atPoint z x φ a) := by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE hor s d hd hcs W p q hp hq c₀ c₁ h₀ h₁ P hP
  have hcomp : IsCompact (track s P) :=
    (compact_track_with_ends oB oE hor s d hd hcs W p q hp hq c₀ c₁ h₀ h₁ P hP).1
  haveI : CompactSpace ↥(track s P) := isCompact_iff_compactSpace.mp hcomp
  haveI : SecondCountableTopology ↥(track s P) := secondCountable_compact_subset_prod (n := n) hcomp
  have hchart := track_interior_geometry oB oE hor s d hd W p q hp hq c₀ c₁ h₀ h₁ P hP
  constructor
  · intro x hx z w hFz
    obtain ⟨φ, a, hφ⟩ := hchart x hx
    have key := at_point_congruence (d+1) x φ a hφ.1 hφ.2.1 z w (hFz φ a hφ)
    constructor
    · intro hFw
      exact key.1 (hFw φ a hφ)
    · intro hsame φ' a' hφ'
      exact (at_point_congruence (d+1) x φ' a' hφ'.1 hφ'.2.1 z w (hFz φ' a' hφ')).2 hsame
  · intro x hx
    obtain ⟨φ, a, hφ⟩ := hchart x hx
    obtain ⟨U₁, z, hU₁o, hxU₁, -, hbd, hsheet⟩ :=
      simplex_orientation_sheet (d+1) x φ a hφ.1 hφ.2.1
    obtain ⟨U₂, hU₂o, hxU₂, -, hsign⟩ :=
      track_chart_sign_near oB oE hor s d hd W p q hp hq c₀ c₁ h₀ h₁ P hP x hx φ a hφ
    refine ⟨U₁ ∩ U₂, z, hU₁o.inter hU₂o, ⟨hxU₁, hxU₂⟩, ?_, ?_⟩
    · exact cycleOver_restrict_subset Set.inter_subset_left z hbd
    · intro y hy hyU φ' a' hφ'
      obtain ⟨L, hL, hdet, hb⟩ := hsign y hyU.2 hy φ' a' hφ'
      rw [hb]
      exact hsheet y hyU.1 φ' L hφ'.1 hφ'.2.1 hL hdet

end XT3PertGen
end
