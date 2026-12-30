import VirtualFundamentalClass.Specs.VirtualFundamentalClass
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Prelim
import VirtualFundamentalClass.Impl.Homology.EndCycles
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_CollarCharts_Main
import VirtualFundamentalClass.Impl.Homology.CollarBoundary.Main
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_EndsUnique
import VirtualFundamentalClass.Impl.Homology.ChartOrientationExcision

open VFC
/-!
# Identification of the two end classes of the relative fundamental chain (card `P07D`)

McDuff–Wehrheim (arXiv:1508.01560), Prop. 8.1.13 (ii), footnote 43 (p. 138) and (8.2.3) (p. 143).
Let `b` be a chain of the collared zero set `T = track s P` with `∂ b = j₁# z₁ − j₀# z₀` which is
`atPoint` in every interior `trackChart`.  Then `z₀`, `z₁` represent the prescribed fundamental
classes `c₀`, `c₁`:

* `end_cycles` (`P07DA`): `z₀`, `z₁` are cycles (the ends are disjoint, `j₀`, `j₁` injective);
* for each end (`σ = p, e = 0, ς = -1` and `σ = q, e = 1, ς = 1`) the other end contributes a chain
  supported on `{ε ≤ |t − e|}`, so `collar_boundary_class` (`P07DC`) applies; the product chart
  `collar_end_charts` (`P07DB`) at time `t = ε/2` (resp. `1 − ε/2`) transports the interior `atPoint`
  of `b` to `atPoint z x φ a` for every `zeroChart` at the end (outward-normal-first sign `ς`);
* `ends_unique` (`P07DD`): a cycle that is `atPoint` in every `zeroChart` of `s + σ` represents the
  prescribed fundamental class.
-/

open CategoryTheory TopCat Bundle AlgebraicTopology
open scoped Manifold ContDiff
noncomputable section
namespace XT3PertGen

open ChartExc

theorem track_boundary_classes :
    ∀ {B : Type} [TopologicalSpace B] [T2Space B] 
    {n r : ℕ} [ChartedSpace (Rn n) B] [IsManifold 𝓘(ℝ, Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Rn r) E] [VectorBundle ℝ (Rn r) E]
    [ContMDiffVectorBundle ∞ (Rn r) E 𝓘(ℝ, Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)), orientedPair oB oE →
    ∀ s : Sec n r E, ∀ d : ℕ, d + r = n →
  ∀ (W : Windows (zeros s)) (p q : Sec n r E)
    (hp : localized s p W.val) (hq : localized s q W.val)
    (c₀ : HQ d ↥(zeros (s+p))) (c₁ : HQ d ↥(zeros (s+q))),
    fundamental oB oE (s+p) c₀ → fundamental oB oE (s+q) c₁ →
      ∀ P, Collared s p q W.val P → IsCompact (track s P) →
  (∀ x : ↥(track s P), x.val.1 ∈ Set.Ioo (0 : ℝ) 1 →
    ∃ (φ : PartialHomeomorph (Rn (d+1)) ↥(track s P)) (a : ℚ),
      trackChart oB oE s P x φ a) →
  ∀ (j₀ : C(↥(zeros (s+p)), ↥(track s P))) (j₁ : C(↥(zeros (s+q)), ↥(track s P)))
    (z₀ : (CQ ↥(zeros (s+p))).X d) (z₁ : (CQ ↥(zeros (s+q))).X d)
    (b : (CQ ↥(track s P)).X (d+1)),
    (∀ x, (j₀ x).val = (0, x.val)) →
    (∀ x, (j₁ x).val = (1, x.val)) →
    (CQ ↥(track s P)).d (d+1) d b = onChains d j₁ z₁ - onChains d j₀ z₀ →
    (∀ (x : ↥(track s P)), x.val.1 ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ (φ : PartialHomeomorph (Rn (d+1)) ↥(track s P)) (a : ℚ),
        trackChart oB oE s P x φ a → atPoint b x φ a) →
    represents z₀ c₀ ∧ represents z₁ c₁  := by
  classical
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE hor s d hd W p q hp hq c₀ c₁ h₀ h₁ P hP hcomp _hch
    j₀ j₁ z₀ z₁ b hj₀ hj₁ hbd hat
  obtain ⟨ε, hε0, hε1, hεp, hεq⟩ := hP.1
  haveI : SecondCountableTopology ↥(track s P) := secondCountable_compact_subset_prod (n := n) hcomp
  -- injectivity and disjointness of the end inclusions
  have hinj₀ : Function.Injective j₀ := by
    intro x y hxy
    have h := congrArg Subtype.val hxy
    rw [hj₀, hj₀] at h
    exact Subtype.ext (Prod.mk.inj h).2
  have hinj₁ : Function.Injective j₁ := by
    intro x y hxy
    have h := congrArg Subtype.val hxy
    rw [hj₁, hj₁] at h
    exact Subtype.ext (Prod.mk.inj h).2
  have hdisj : Disjoint (Set.range j₀) (Set.range j₁) := by
    rw [Set.disjoint_left]
    rintro y ⟨x, rfl⟩ ⟨x', hx'⟩
    have h1 : (j₁ x').val.1 = (j₀ x).val.1 := congrArg (fun y : ↥(track s P) => y.val.1) hx'
    rw [hj₁, hj₀] at h1
    have h2 : (1 : ℝ) = 0 := h1
    exact one_ne_zero h2
  obtain ⟨⟨c₀', hc₀'⟩, ⟨c₁', hc₁'⟩⟩ := end_cycles d j₀ j₁ hinj₀ hinj₁ hdisj z₀ z₁ b hbd
  -- chains on an end are supported away from the other end
  have hsupp : ∀ {Z : Type} [TopologicalSpace Z] (e : ℝ) (j : C(Z, ↥(track s P))) (e' : ℝ),
      ε ≤ |e' - e| → (∀ x, (j x).val.1 = e') → ∀ z : (CQ Z).X d,
      ∃ u : (CQ ↥{y : ↥(track s P) | ε ≤ |y.val.1 - e|}).X d,
        onChains d j z = onChains d
          (⟨Subtype.val, continuous_subtype_val⟩ :
            C(↥{y : ↥(track s P) | ε ≤ |y.val.1 - e|}, ↥(track s P))) u := by
    intro Z _ e j e' he' hj z
    have hmem : ∀ x, j x ∈ {y : ↥(track s P) | ε ≤ |y.val.1 - e|} := by
      intro x
      show ε ≤ |(j x).val.1 - e|
      rw [hj x]; exact he'
    let j' : C(Z, ↥{y : ↥(track s P) | ε ≤ |y.val.1 - e|}) :=
      ⟨fun x => ⟨j x, hmem x⟩, Continuous.subtype_mk j.continuous hmem⟩
    refine ⟨onChains d j' z, ?_⟩
    have hc : (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥{y : ↥(track s P) | ε ≤ |y.val.1 - e|}, ↥(track s P))).comp j' = j :=
      ContinuousMap.ext fun x => rfl
    rw [← oc_comp, hc]
  -- one end at a time
  have endcase : ∀ (σ : Sec n r E) (e : ℝ) (ς : ℚ), ((e = 0 ∧ σ = p) ∨ (e = 1 ∧ σ = q)) →
      ((e = 0 ∧ ς = -1) ∨ (e = 1 ∧ ς = 1)) →
      ∀ (j : C(↥(zeros (s+σ)), ↥(track s P))), (∀ x, (j x).val = (e, x.val)) →
      ∀ (z : (CQ ↥(zeros (s+σ))).X d) (w : (CQ ↥(track s P)).X d),
        (∃ u : (CQ ↥{y : ↥(track s P) | ε ≤ |y.val.1 - e|}).X d,
          w = onChains d
            (⟨Subtype.val, continuous_subtype_val⟩ :
              C(↥{y : ↥(track s P) | ε ≤ |y.val.1 - e|}, ↥(track s P))) u) →
        (CQ ↥(track s P)).d (d+1) d b = w + ς • onChains d j z →
        ∀ (x : ↥(zeros (s+σ))) (φ : PartialHomeomorph (Rn d) ↥(zeros (s+σ))) (a : ℚ),
          zeroChart oB oE (s+σ) x φ a → atPoint z x φ a := by
    intro σ e ς hσe hς j hj z w hw hdb x φ a hzc
    have hPσ : ∀ t : ℝ, |t - e| < ε → P t = σ := by
      intro t ht
      rcases hσe with ⟨he, hσ⟩ | ⟨he, hσ⟩
      · rw [hσ]; rw [he] at ht
        exact hεp t (by have := (abs_lt.1 ht).2; linarith)
      · rw [hσ]; rw [he] at ht
        exact hεq t (by have := (abs_lt.1 ht).1; linarith)
    have hT : ∀ y : ℝ × B, |y.1 - e| < ε →
        (y ∈ track s P ↔ y.1 ∈ Set.Icc (0 : ℝ) 1 ∧ y.2 ∈ zeros (s + σ)) := by
      intro y hy
      have h := hPσ y.1 hy
      change (y.1 ∈ Set.Icc (0 : ℝ) 1 ∧ y.2 ∈ zeros (s + P y.1)) ↔ _
      rw [h]
    obtain ⟨t, ht01, hte⟩ : ∃ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 ∧ |t - e| < ε := by
      rcases hσe with ⟨he, -⟩ | ⟨he, -⟩
      · refine ⟨ε / 2, ⟨by linarith, by linarith⟩, ?_⟩
        rw [he]; exact abs_lt.2 ⟨by linarith, by linarith⟩
      · refine ⟨1 - ε / 2, ⟨by linarith, by linarith⟩, ?_⟩
        rw [he]; exact abs_lt.2 ⟨by linarith, by linarith⟩
    obtain ⟨hy, φ', hφ'chart, hφ'prod⟩ :=
      collar_end_charts oB oE hor s d hd p q P ε hε0 hε1 hεp hεq σ e hσe x φ a hzc t ht01 hte
    have hatb := hat ⟨(t, x.val), hy⟩ ht01 φ' a hφ'chart
    exact collar_boundary_class d (track s P) (zeros (s+σ)) e ε ς hε0 hε1 hς hT j hj z w b hw
      hdb x φ a hzc.1 hzc.2.1 t ht01 hte hy φ' hφ'chart.1 hφ'chart.2.1 hφ'prod hatb
  -- the initial end
  have hz₀ : represents z₀ c₀ := by
    have hsp : ∃ u : (CQ ↥{y : ↥(track s P) | ε ≤ |y.val.1 - (0 : ℝ)|}).X d,
        onChains d j₁ z₁ = onChains d
          (⟨Subtype.val, continuous_subtype_val⟩ :
            C(↥{y : ↥(track s P) | ε ≤ |y.val.1 - (0 : ℝ)|}, ↥(track s P))) u :=
      hsupp 0 j₁ 1 (by rw [sub_zero, abs_one]; linarith) (fun x => by rw [hj₁]) z₁
    refine ends_unique oB oE hor (s+p) d hd c₀ h₀ z₀ ⟨c₀', hc₀'⟩ ?_
    exact endcase p 0 (-1) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) j₀ hj₀ z₀ (onChains d j₁ z₁)
      hsp (by rw [hbd, neg_one_smul]; abel)
  -- the final end
  have hz₁ : represents z₁ c₁ := by
    have hsp : ∃ u : (CQ ↥{y : ↥(track s P) | ε ≤ |y.val.1 - (1 : ℝ)|}).X d,
        onChains d j₀ (-z₀) = onChains d
          (⟨Subtype.val, continuous_subtype_val⟩ :
            C(↥{y : ↥(track s P) | ε ≤ |y.val.1 - (1 : ℝ)|}, ↥(track s P))) u :=
      hsupp 1 j₀ 0 (by rw [zero_sub, abs_neg, abs_one]; linarith) (fun x => by rw [hj₀]) (-z₀)
    have hneg : onChains d j₀ (-z₀) = - onChains d j₀ z₀ := by simp only [onChains, map_neg]
    refine ends_unique oB oE hor (s+q) d hd c₁ h₁ z₁ ⟨c₁', hc₁'⟩ ?_
    exact endcase q 1 1 (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) j₁ hj₁ z₁ (onChains d j₀ (-z₀))
      hsp (by rw [hbd, hneg, one_smul]; abel)
  exact ⟨hz₀, hz₁⟩

end XT3PertGen
end
