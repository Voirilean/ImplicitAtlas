import ImplicitAtlas.Specs.Full.GW.GromovAnalysis
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Basic
import ImplicitAtlas.Impl.Full.GW.GromovEnergy.Basic
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Basic

/-!
# Gromov compactness from the existence of convergent subsequences

The Gromov neighbourhood basis is countably generated: graphs with extra marks
are compact subsets of compact metric spaces, so countably many centres suffice.
Hence every open cover has a countable subcover, and cluster points of sequences
(McDuff–Salamon Theorem 5.3.1, supplied by the bubbling analysis) give
compactness.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open private stableRange_of_rigid from ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Choice

namespace ImplicitAtlas.Impl.Full.GW.GromovCompactness

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} {J : TameJ M} {β : H₂ X} {g n : ℕ}

private theorem compactSpace_graphProduct (M : ClosedSymplectic E X) (D : GraphMetrics X)
    (hD : D.DMCompatible) {k : ℕ} (hk : DM.stableRange g k) :
    letI := D.product g k
    CompactSpace (X × DM.PointedClasses g k) := by
  obtain ⟨⟨A, hA⟩, _⟩ := hD
  have hP : @CompactSpace (PointedClasses g k)
      (D.curves.points g k).toUniformSpace.toTopologicalSpace := (hA g k hk).2.1.2.2.1
  letI : CompactSpace X := M.compact
  letI : MetricSpace (PointedClasses g k) := D.curves.points g k
  haveI : CompactSpace (X × PointedClasses g k) := inferInstance
  have htop : graphMetricTopology (D.product g k) =
      (inferInstance : TopologicalSpace (X × PointedClasses g k)) := D.compatible g k
  change @CompactSpace _ (graphMetricTopology (D.product g k))
  rw [htop]
  infer_instance

/-- Countably many stable maps with `ℓ` extra marks have graphs dense among all
such graphs, in the Hausdorff distance. -/
private theorem exists_countable_centres (M : ClosedSymplectic E X) (D : GraphMetrics X)
    (hD : D.DMCompatible) (ℓ : ℕ)
    (hℓ : DM.stableRange g (n + ℓ)) :
    ∃ C : Set (Σ a : StableMap J β g n, ExtraMarks a ℓ), C.Countable ∧
      ∀ (a : StableMap J β g n) (L : ExtraMarks a ℓ) (δ : ℝ), 0 < δ →
        ∃ c ∈ C, letI := D.product g (n + ℓ); Metric.hausdorffDist c.2.image L.image < δ := by
  letI := D.product g (n + ℓ)
  haveI : CompactSpace (X × DM.PointedClasses g (n + ℓ)) := compactSpace_graphProduct M D hD hℓ
  let f : (Σ a : StableMap J β g n, ExtraMarks a ℓ) →
      TopologicalSpace.NonemptyCompacts (X × DM.PointedClasses g (n + ℓ)) := fun p =>
    ⟨⟨p.2.image, p.2.image_compact D hD.2⟩, p.2.image_nonempty⟩
  have hsep : TopologicalSpace.IsSeparable (Set.range f) :=
    TopologicalSpace.IsSeparable.of_separableSpace _
  obtain ⟨c, hcsub, hc, hdense⟩ := hsep.exists_countable_dense_subset
  have hpre : ∀ y ∈ c, ∃ p, f p = y := fun y hy => hcsub hy
  choose pick hpick using hpre
  have : Countable c := hc.to_subtype
  refine ⟨Set.range fun y : c => pick y.1 y.2, Set.countable_range _, fun a L δ hδ => ?_⟩
  have hmem : f ⟨a, L⟩ ∈ closure c := hdense (Set.mem_range_self _)
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hmem δ hδ
  refine ⟨pick y hy, ⟨⟨y, hy⟩, rfl⟩, ?_⟩
  have : dist (f ⟨a, L⟩) (f (pick y hy)) < δ := by rw [hpick]; exact hdist
  rw [dist_comm] at this
  exact this

private def ball (D : GraphMetrics X) {ℓ : ℕ} (c : Σ a : StableMap J β g n, ExtraMarks a ℓ)
    (ε : ℝ) : Set (StableMapSpace J β g n) :=
  {x | ∃ b : StableMap J β g n, b.classOf = x ∧
    ∃ L : ExtraMarks b ℓ, ExtraMarks.close D L c.2 ε}

/-- Every open cover of the stable map space has a countable subcover. -/
private theorem exists_countable_subcover (M : ClosedSymplectic E X) (D : GraphMetrics X)
    (hD : D.DMCompatible)
    (hr : ∀ a : StableMap J β g n, Nonempty (DM.Rigidification a.domain))
    {ι : Type*} (U : ι → Set (StableMapSpace J β g n))
    (hU : ∀ i, DM.localOpen (gromovBasis (J := J) (β := β) (g := g) (n := n) D) (U i))
    (hcov : Set.univ ⊆ ⋃ i, U i) :
    ∃ I : Set ι, I.Countable ∧ Set.univ ⊆ ⋃ i ∈ I, U i := by
  classical
  have hcentres : ∀ ℓ : ℕ, ∃ C : Set (Σ a : StableMap J β g n, ExtraMarks a ℓ), C.Countable ∧
      (DM.stableRange g (n + ℓ) → ∀ (a : StableMap J β g n) (L : ExtraMarks a ℓ) (δ : ℝ), 0 < δ →
        ∃ c ∈ C, letI := D.product g (n + ℓ); Metric.hausdorffDist c.2.image L.image < δ) := by
    intro ℓ
    by_cases hℓ : DM.stableRange g (n + ℓ)
    · obtain ⟨C, hC, h⟩ := exists_countable_centres (J := J) (β := β) M D hD ℓ hℓ
      exact ⟨C, hC, fun _ => h⟩
    · exact ⟨∅, Set.countable_empty, fun h => absurd h hℓ⟩
  choose C hC hdense using hcentres
  have : ∀ ℓ, Countable (C ℓ) := fun ℓ => (hC ℓ).to_subtype
  let good : (Σ ℓ : ℕ, C ℓ × ℕ) → Prop := fun t =>
    ∃ i, ball D t.2.1.1 (1 / ((t.2.2 : ℝ) + 1)) ⊆ U i
  have : Countable {t // good t} := inferInstance
  choose pick hpick using fun t : {t // good t} => t.2
  refine ⟨Set.range pick, Set.countable_range _, fun x _ => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ x))
  obtain ⟨V, ⟨a, ha, ρ, ε, hε, rfl⟩, hVU⟩ := hU i x hi
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
  have hstab : DM.stableRange g (n + ρ.ℓ) := stableRange_of_rigid _ ρ.rigid
  have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  obtain ⟨c, hc, hdist⟩ := hdense ρ.ℓ hstab a (rigidCentre a ρ) _ hpos
  letI := D.product g (n + ρ.ℓ)
  have hfin : ∀ {b₁ b₂ : StableMap J β g n} (L₁ : ExtraMarks b₁ ρ.ℓ) (L₂ : ExtraMarks b₂ ρ.ℓ),
      EMetric.hausdorffEdist L₁.image L₂.image ≠ ⊤ := fun L₁ L₂ =>
    Metric.hausdorffEdist_ne_top_of_nonempty_of_bounded L₁.image_nonempty L₂.image_nonempty
      (L₁.image_compact D hD.2).isBounded (L₂.image_compact D hD.2).isBounded
  have hsub : ball D c (1 / ((m : ℝ) + 1)) ⊆ forgottenBall D a ρ ε := by
    rintro y ⟨b, hb, L, hL⟩
    refine ⟨b, hb, L, (ExtraMarks.close_iff D hD.2 _ _ _).mpr ?_⟩
    have h1 := (ExtraMarks.close_iff D hD.2 _ _ _).mp hL
    have h2 := Metric.hausdorffDist_triangle (s := L.image) (t := c.2.image)
      (u := (rigidCentre a ρ).image) (hfin L c.2)
    linarith
  have hgood : good ⟨ρ.ℓ, ⟨c, hc⟩, m⟩ := ⟨i, hsub.trans hVU⟩
  have hx : x ∈ ball D c (1 / ((m : ℝ) + 1)) := by
    refine ⟨a, ha, rigidCentre a ρ, (ExtraMarks.close_iff D hD.2 _ _ _).mpr ?_⟩
    rwa [Metric.hausdorffDist_comm]
  exact Set.mem_iUnion₂.mpr ⟨pick ⟨_, hgood⟩, Set.mem_range_self _, hpick ⟨_, hgood⟩ hx⟩

/-- Cluster points for sequences give compactness of the neighbourhood basis. -/
theorem basisCompact_of_cluster (M : ClosedSymplectic E X) (D : GraphMetrics X)
    (hD : D.DMCompatible)
    (hr : ∀ a : StableMap J β g n, Nonempty (DM.Rigidification a.domain))
    (hi : ChoiceIndependent D J β g n)
    (hcl : ∀ a : ℕ → StableMap J β g n, ∃ (b : StableMap J β g n)
      (ρ : DM.Rigidification b.domain), ∀ ε : ℝ, 0 < ε → ∀ k, ∃ m, k ≤ m ∧
        (a m).classOf ∈ forgottenBall D b ρ ε) :
    DM.basisCompact (gromovBasis (J := J) (β := β) (g := g) (n := n) D) := by
  classical
  intro ι U hU hcov
  obtain ⟨I, hI, hIcov⟩ := exists_countable_subcover M D hD hr U hU hcov
  by_contra hno
  push_neg at hno
  rcases I.eq_empty_or_nonempty with hIe | hIne
  · refine hno ∅ (hIcov.trans ?_)
    simp [hIe]
  obtain ⟨e, he⟩ := hI.exists_eq_range hIne
  have hmiss : ∀ m : ℕ, ∃ x : StableMapSpace J β g n, ∀ j ≤ m, x ∉ U (e j) := by
    intro m
    obtain ⟨x, -, hx⟩ := Set.not_subset.mp (hno ((Finset.range (m + 1)).image e))
    refine ⟨x, fun j hj hxj => hx (Set.mem_iUnion₂.mpr ⟨e j, ?_, hxj⟩)⟩
    exact Finset.mem_image_of_mem e (Finset.mem_range.mpr (by omega))
  choose x hx using hmiss
  have hrep : ∀ m, ∃ a : StableMap J β g n, a.classOf = x m := fun m =>
    Quotient.exists_rep (x m)
  choose a ha using hrep
  obtain ⟨b, ρ, hb⟩ := hcl a
  obtain ⟨i, hiI, hbi⟩ := Set.mem_iUnion₂.mp (hIcov (Set.mem_univ b.classOf))
  obtain ⟨J₀, rfl⟩ : ∃ J₀, e J₀ = i := by rwa [he] at hiI
  obtain ⟨V, ⟨b', hb', σ, ε, hε, rfl⟩, hVU⟩ := hU (e J₀) b.classOf hbi
  obtain ⟨δ, hδ, hsub⟩ := hi b' b hb' σ ρ ε hε
  obtain ⟨m, hm, hmem⟩ := hb δ hδ J₀
  rw [ha] at hmem
  exact hx m J₀ hm (hVU (hsub hmem))

end ImplicitAtlas.Impl.Full.GW.GromovCompactness

namespace ImplicitAtlas.Impl.Full.GW.GromovCompactness.Basic

/-- Gromov compactness of the stable map space. -/
theorem proved :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    (M : ClosedSymplectic E X) (D : GraphMetrics X), D.DMCompatible →
    (∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ)) →
    ∀ (J : TameJ M) (β : H₂ X) (g n : ℕ),
      DM.basisCompact (gromovBasis (J := J) (β := β) (g := g) (n := n) D) := by
  intro E X _ _ _ _ M D hD hre J β g n
  have laws := ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Basic.proved M D hD hre J β g n
  intro ι U hU hcov
  refine ImplicitAtlas.Impl.Full.GW.GromovCompactness.basisCompact_of_cluster M D hD laws.1 laws.2.1
    ?_ U hU hcov
  exact ImplicitAtlas.Impl.Full.GW.GromovBubbling.Basic.proved M D hD hre J β g n
    (ImplicitAtlas.Impl.Full.GW.GromovEnergy.Basic.proved M J)
    (ImplicitAtlas.Impl.Full.GW.GromovLocal.Basic.proved M J)

end ImplicitAtlas.Impl.Full.GW.GromovCompactness.Basic
