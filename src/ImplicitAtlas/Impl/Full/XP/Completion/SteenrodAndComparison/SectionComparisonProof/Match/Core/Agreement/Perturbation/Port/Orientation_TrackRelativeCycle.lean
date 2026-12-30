import VirtualFundamentalClass.Specs.RelativeOrientation
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Prelim
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_TrackEnds
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_TrackInterior
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_TrackOrientationSection
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_TrackBoundarySplit
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_TrackCollarRetraction
import VirtualFundamentalClass.Impl.Homology.CollarRelativeComparison
import VirtualFundamentalClass.Impl.Homology.InteriorCompactOrientation
import VirtualFundamentalClass.Impl.Homology.RelativeRestrictions

open VFC
/-!
# The relative fundamental chain of the collared cylinder zero set (card `P07C`)

McDuff–Wehrheim (arXiv:1508.01560), Prop. 8.1.13 (ii) and (8.2.3), p. 143.  Let `T = track s P` be
the (compact) zero set of the parametrized section, `U = {0 < time < 1}` its interior part and
`K_δ = {δ ≤ time ≤ 1 - δ}` (`0 < δ < ε`).  The orientation family `F x z := ∀ φ a, trackChart … x φ a →
atPoint z x φ a` is a `germSection` on `U` (`track_orientation_section`, `P07CA`).  Since `K_δ` is
compact and consists of interior points, `orientationOver_interior_compact` (`P07CC`) produces a
chain `z` that is a relative cycle over `K_δ` with `F` on `K_δ`; the collar retraction
(`track_collar_retraction`, `P07CD`) and `collar_relative_comparison` (`P07CC`) upgrade it to a relative
cycle `w` over `U` agreeing with `z` over `K_δ`.  For every interior point `x` we pick `δ' ≤ δ` with
`x ∈ K_δ'`, repeat the construction for `δ'`, and compare the two chains: uniqueness over `K_δ`
and injectivity of the comparison give `w ~ w'` over `U`, so `F x w` holds.  Finally
`track_boundary_split` (`P07CD`) writes `∂ w = j₁ z₁ - j₀ z₀`.
-/

open CategoryTheory TopCat Bundle AlgebraicTopology
open scoped Manifold ContDiff
noncomputable section
namespace XT3PertGen

theorem track_relative_cycle :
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
      ∀ P, Collared s p q W.val P → ∃ (j₀ : C(↥(zeros (s+p)), ↥(track s P))) (j₁ : C(↥(zeros (s+q)), ↥(track s P)))
    (z₀ : (CQ ↥(zeros (s+p))).X d) (z₁ : (CQ ↥(zeros (s+q))).X d)
    (b : (CQ ↥(track s P)).X (d+1)),
    (∀ x, (j₀ x).val = (0, x.val)) ∧ (∀ x, (j₁ x).val = (1, x.val)) ∧
    (CQ ↥(track s P)).d (d+1) d b = onChains d j₁ z₁ - onChains d j₀ z₀ ∧
    ∀ (x : ↥(track s P)), x.val.1 ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ (φ : PartialHomeomorph (Rn (d+1)) ↥(track s P)) (a : ℚ),
        trackChart oB oE s P x φ a → atPoint b x φ a := by
  classical
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE hor s d hd hcs W p q hp hq c₀ c₁ h₀ h₁ P hP
  obtain ⟨hcomp, j₀, j₁, hj₀, hj₁⟩ :=
    compact_track_with_ends oB oE hor s d hd hcs W p q hp hq c₀ c₁ h₀ h₁ P hP
  haveI : CompactSpace ↥(track s P) := isCompact_iff_compactSpace.mp hcomp
  haveI : SecondCountableTopology ↥(track s P) := secondCountable_compact_subset_prod (n := n) hcomp
  have hsec := track_orientation_section oB oE hor s d hd hcs W p q hp hq c₀ c₁ h₀ h₁ P hP
  have hchart := track_interior_geometry oB oE hor s d hd W p q hp hq c₀ c₁ h₀ h₁ P hP
  obtain ⟨ε, hε0, hε1, hεp, hεq⟩ := hP.1
  obtain ⟨F, hFdef⟩ : ∃ F : ↥(track s P) → (CQ ↥(track s P)).X (d+1) → Prop,
      ∀ x z, F x z ↔ (∀ (φ : PartialHomeomorph (Rn (d+1)) ↥(track s P)) (a : ℚ),
        trackChart oB oE s P x φ a → atPoint z x φ a) := ⟨_, fun _ _ => Iff.rfl⟩
  let U : Set ↥(track s P) := {x | x.val.1 ∈ Set.Ioo (0 : ℝ) 1}
  let Kset : ℝ → Set ↥(track s P) := fun δ => {x | x.val.1 ∈ Set.Icc δ (1 - δ)}
  have hsecF : germSection U F := by
    have hFe : F = fun x z => ∀ (φ : PartialHomeomorph (Rn (d+1)) ↥(track s P)) (a : ℚ),
        trackChart oB oE s P x φ a → atPoint z x φ a :=
      funext fun x => funext fun z => propext (hFdef x z)
    rw [hFe]
    exact hsec
  have hKU : ∀ δ : ℝ, 0 < δ → δ < ε → Kset δ ⊆ U := by
    intro δ hδ0 hδε x hx
    exact ⟨lt_of_lt_of_le hδ0 hx.1, lt_of_le_of_lt hx.2 (by linarith)⟩
  have hret : ∀ δ : ℝ, 0 < δ → δ < ε →
      ∃ (ι : C(↥(Uᶜ : Set ↥(track s P)), ↥((Kset δ)ᶜ : Set ↥(track s P))))
        (ρ : C(↥((Kset δ)ᶜ : Set ↥(track s P)), ↥(Uᶜ : Set ↥(track s P)))),
        (∀ y, (ι y).val = y.val) ∧
        ContinuousMap.Homotopic (ρ.comp ι) (ContinuousMap.id _) ∧
        ContinuousMap.Homotopic (ι.comp ρ) (ContinuousMap.id _) :=
    fun δ h0 h1 => track_collar_retraction oB oE hor s d hd W p q hp hq c₀ c₁ h₀ h₁ P hP
      ε hε0 hε1 hεp hεq δ h0 h1
  have hOri : ∀ δ : ℝ, 0 < δ → δ < ε → orientationOver (d+1) (Kset δ) := by
    intro δ hδ0 hδε
    have hKc : IsCompact (Kset δ) :=
      (isClosed_Icc.preimage (continuous_fst.comp continuous_subtype_val)).isCompact
    refine orientationOver_interior_compact (d+1) (Kset δ) hKc ?_
    intro x hx
    obtain ⟨φ, a, hφ⟩ := hchart x (hKU δ hδ0 hδε hx)
    exact ⟨φ, hφ.1, hφ.2.1⟩
  have key : ∀ δ : ℝ, 0 < δ → δ < ε →
      ∃ w : (CQ ↥(track s P)).X (d+1), cycleOver U w ∧ ∀ x ∈ Kset δ, F x w := by
    intro δ hδ0 hδε
    obtain ⟨z, hzc, hzF, -⟩ :=
      (hOri δ hδ0 hδε).2 F (germSection_restrict_subset (hKU δ hδ0 hδε) F hsecF)
    obtain ⟨ι, ρ, hi, h1, h2⟩ := hret δ hδ0 hδε
    obtain ⟨-, hsurj⟩ := collar_relative_comparison (Kset δ) U (hKU δ hδ0 hδε) ι ρ hi h1 h2 d
    obtain ⟨w, hwc, hsame⟩ := hsurj z hzc
    refine ⟨w, hwc, fun x hx => ?_⟩
    have hs : sameOver {x} z w :=
      sameOver_restrict_subset (Set.singleton_subset_iff.2 hx) z w hsame
    exact (hsecF.1 x (hKU δ hδ0 hδε hx) z w (hzF x hx)).2 hs
  obtain ⟨w, hwc, hwF⟩ := key (ε/2) (half_pos hε0) (half_lt_self hε0)
  have hall : ∀ x ∈ U, F x w := by
    intro x hx
    have hx1 : 0 < x.val.1 := hx.1
    have hx2 : 0 < 1 - x.val.1 := by linarith [hx.2]
    obtain ⟨δ', hδ'⟩ : ∃ δ' : ℝ, δ' = min (ε/2) (min x.val.1 (1 - x.val.1)) := ⟨_, rfl⟩
    have hδ'0 : 0 < δ' := by
      rw [hδ']; exact lt_min (half_pos hε0) (lt_min hx1 hx2)
    have hδ'1 : δ' ≤ ε/2 := by rw [hδ']; exact min_le_left _ _
    have hδ'2 : δ' ≤ x.val.1 := by rw [hδ']; exact (min_le_right _ _).trans (min_le_left _ _)
    have hδ'3 : δ' ≤ 1 - x.val.1 := by rw [hδ']; exact (min_le_right _ _).trans (min_le_right _ _)
    have hδ'ε : δ' < ε := lt_of_le_of_lt hδ'1 (half_lt_self hε0)
    obtain ⟨w', hw'c, hw'F⟩ := key δ' hδ'0 hδ'ε
    have hxK' : x ∈ Kset δ' := ⟨hδ'2, by linarith⟩
    have hK0K' : Kset (ε/2) ⊆ Kset δ' := by
      intro y hy
      exact ⟨le_trans hδ'1 hy.1, by linarith [hy.2]⟩
    have hK0U := hKU (ε/2) (half_pos hε0) (half_lt_self hε0)
    obtain ⟨z0, -, -, hz0u⟩ := (hOri (ε/2) (half_pos hε0) (half_lt_self hε0)).2 F
      (germSection_restrict_subset hK0U F hsecF)
    have hs1 : sameOver (Kset (ε/2)) z0 w :=
      hz0u w (cycleOver_restrict_subset hK0U w hwc) hwF
    have hs2 : sameOver (Kset (ε/2)) z0 w' :=
      hz0u w' (cycleOver_restrict_subset hK0U w' hw'c) (fun y hy => hw'F y (hK0K' hy))
    have hs3 : sameOver (Kset (ε/2)) w' w :=
      (sameOver_equiv_rel (q := d+1) (Kset (ε/2))).trans
        ((sameOver_equiv_rel (q := d+1) (Kset (ε/2))).symm hs2) hs1
    obtain ⟨ι, ρ, hi, h1, h2⟩ := hret (ε/2) (half_pos hε0) (half_lt_self hε0)
    obtain ⟨hinj, -⟩ := collar_relative_comparison (Kset (ε/2)) U hK0U ι ρ hi h1 h2 d
    have hs4 : sameOver U w' w := hinj w' w hw'c hwc hs3
    have hs5 : sameOver {x} w' w :=
      sameOver_restrict_subset (Set.singleton_subset_iff.2 hx) w' w hs4
    exact (hsecF.1 x hx w' w (hw'F x hxK')).2 hs5
  obtain ⟨z₀, z₁, hz⟩ := track_boundary_split oB oE hor s d hd W p q hp hq c₀ c₁ h₀ h₁ P hP
    j₀ j₁ hj₀ hj₁ w hwc
  exact ⟨j₀, j₁, z₀, z₁, w, hj₀, hj₁, hz,
    fun x hx φ a hφ => (hFdef x w).1 (hall x hx) φ a hφ⟩

end XT3PertGen
end
