import ImplicitAtlas.Specs.Full.GW.GromovBubblingData
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks.Marking

/-!
# Gromov compactness: adding marked points and taking a Deligne--Mumford limit

McDuff--Salamon, Chapter 5, Theorem 5.3.1 (first step): given a sequence of stable maps,
one can pass to a subsequence, add a uniform finite number `ℓ` of extra marked points so that
the marked domains become stable, and arrange that the resulting stable marked curves converge
in the Deligne--Mumford coarse space.

The uniform bound on the number of marks comes from the energy bound divided by the energy gap
(`card_unstable_le`), the stabilization of marked domains comes from
`exists_stable_marks_of_card_le`, and compactness of the Deligne--Mumford coarse space is part
of `D.DMCompatible`.
-/

noncomputable section
open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks.Basic

/-- **Gromov compactness, Deligne--Mumford marking step**: after adding a uniform number of
marked points and passing to a subsequence, the marked domains converge in the
Deligne--Mumford coarse space. -/
theorem proved :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
      [ChartedSpace E X] (M : ClosedSymplectic E X) (D : GraphMetrics X), D.DMCompatible →
    (∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ)) →
    ∀ (J : TameJ M) (β : H₂ X) (g n : ℕ), EnergyFacts J → LocalFacts J →
      ∀ a : ℕ → StableMap J β g n,
      Nonempty (Bubbling.Marked D a) := by
  intro E X _ _ _ _ M D hDM _hReord J β g n hEF _hLF a
  obtain ⟨C, hC⟩ := hEF.bound β g n
  obtain ⟨δ, hδ, hgap⟩ := hEF.gap
  let B : ℕ := Nat.ceil (2 * (C : ℝ) / δ)
  have hcard_all : ∀ k : ℕ, (unstableFinset (a k).domain).card ≤ B := fun k =>
    card_unstable_le (M := M) (J := J) hδ hgap C (fun c => hC c) (a k)
  let ℓ : ℕ := max (3 * B) 3
  have hℓB : 3 * B ≤ ℓ := le_max_left _ _
  have hℓ3 : 3 ≤ ℓ := le_max_right _ _
  have hℓpos : 0 < ℓ := by omega
  have hmarks : ∀ k : ℕ,
      ∃ (y : Fin ℓ → (a k).domain.curve.C)
        (hy : legalMarks (a k).domain.curve.ν
          (Sum.elim (a k).domain.mark y ∘ finSumFinEquiv.symm)),
        IsStable (markedRelation g (n + ℓ)) (addMarks (a k).domain ℓ y hy) := by
    intro k
    exact exists_stable_marks_of_card_le (a k).domain B ℓ (hcard_all k) hℓB hℓpos
  choose y hy hstable using hmarks
  let Lall (k : ℕ) : ExtraMarks (a k) ℓ := ⟨y k, hy k, hstable k⟩
  -- compactness of the Deligne--Mumford coarse space in the stable range
  obtain ⟨⟨Acharts, hA⟩, _hcf⟩ := hDM
  have hsr : DM.stableRange g (n + ℓ) := by
    unfold DM.stableRange
    omega
  letI : MetricSpace (DM.StableClasses g (n + ℓ)) := D.curves.curves g (n + ℓ)
  have hAtlas := (hA g (n + ℓ) hsr).2.1
  haveI : CompactSpace (DM.StableClasses g (n + ℓ)) := hAtlas.1
  let seq : ℕ → DM.StableClasses g (n + ℓ) := fun k =>
    DM.DMcoarsePoint (DM.markedRelation g (n + ℓ)) (Lall k).curve
  obtain ⟨x, χ, hχ, hlim⟩ := CompactSpace.tendsto_subseq seq
  obtain ⟨Clim, hClim⟩ := DMcoarsePoint_surjective (DM.markedRelation g (n + ℓ)) x
  refine ⟨{
    idx := χ
    mono := hχ
    ℓ := ℓ
    L := fun k => Lall (χ k)
    C := Clim
    conv := ?_ }⟩
  have hlim' : Tendsto (fun k => DM.DMcoarsePoint (DM.markedRelation g (n + ℓ))
      (Lall (χ k)).curve) atTop (𝓝 (DM.DMcoarsePoint (DM.markedRelation g (n + ℓ)) Clim)) := by
    rw [show DM.DMcoarsePoint (DM.markedRelation g (n + ℓ)) Clim = x from hClim]
    simpa [seq, Function.comp_def] using hlim
  exact hlim'

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks.Basic
