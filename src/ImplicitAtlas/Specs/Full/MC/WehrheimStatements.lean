import ImplicitAtlas.Specs.Full.MC.BrokenLineTopology

/-! Pardon, Prop. 10.5.2 and §C.13.1. Wehrheim, Def. 2.2 and Thm. 2.3.
Only topological charts with a specified stratification are needed here. -/
noncomputable section
open Set Classical
open scoped NNReal
namespace ImplicitAtlas.Full.MC

/-- An orthant chart. Some local faces record breaking, the others come
from simplex faces. Both kinds contribute to the ordinary corner depth. -/
structure CornersChart (Y : Type) [TopologicalSpace Y] (m : ℕ) where
  e : PartialHomeomorph Y (Fin m → ℝ≥0)
  breaking : Set (Fin m)

variable {Y : Type} [TopologicalSpace Y] {m : ℕ}

def CornersChart.depth (c : CornersChart Y m) (y : Y) : ℕ :=
  {i | c.e y i = 0}.ncard

def CornersChart.breaks (c : CornersChart Y m) (y : Y) : ℕ :=
  {i | i ∈ c.breaking ∧ c.e y i = 0}.ncard

theorem CornersChart.depth_le (c : CornersChart Y m) (y : Y) : c.depth y ≤ m := by
  simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using Set.ncard_le_ncard (Set.subset_univ {i : Fin m | c.e y i = 0})

/-- Depth preservation is part of the atlas. General homeomorphisms of
orthants need not preserve the number of vanishing coordinates. -/
structure TopologicalManifoldWithCorners (Y : Type) [TopologicalSpace Y] (m : ℕ) where
  hausdorff : T2Space Y
  countable : SecondCountableTopology Y
  charts : Set (CornersChart Y m)
  covers : ∀ y : Y, ∃ c ∈ charts, y ∈ c.e.source
  compatible : ∀ c ∈ charts, ∀ d ∈ charts, ∀ y ∈ c.e.source ∩ d.e.source,
    c.depth y = d.depth y ∧ c.breaks y = d.breaks y

/-- A choice for the bare-space notation only. No comparison between
different atlases is implied. All trajectory statements supply an atlas. -/
def chosenCornerCharts (Y : Type) [TopologicalSpace Y] (m : ℕ) : Set (CornersChart Y m) :=
  if h : Nonempty (TopologicalManifoldWithCorners Y m) then
    (Classical.choice h).charts else ∅

def cornerStratum (Y : Type) [TopologicalSpace Y] (m k : ℕ)
    (charts : Set (CornersChart Y m) := chosenCornerCharts Y m) : Set Y :=
  {y | ∃ c ∈ charts, y ∈ c.e.source ∧ c.depth y = k}

def breakingStratum (A : TopologicalManifoldWithCorners Y m) (k : ℕ) : Set Y :=
  {y | ∃ c ∈ A.charts, y ∈ c.e.source ∧ c.breaks y = k}

def CornerDepthStatement (Y : Type) [TopologicalSpace Y] (m : ℕ) : Prop :=
  ∀ (A : TopologicalManifoldWithCorners Y m) (y : Y),
    ∃! k : ℕ, k ≤ m ∧ y ∈ cornerStratum Y m k A.charts

theorem cornerDepthStatement (Y : Type) [TopologicalSpace Y] (m : ℕ) :
    CornerDepthStatement Y m := by
  intro A y
  obtain ⟨c, hc, hy⟩ := A.covers y
  refine ⟨c.depth y, ⟨c.depth_le y, c, hc, hy, rfl⟩, ?_⟩
  rintro k ⟨_, d, hd, hz, rfl⟩
  exact (A.compatible d hd c hc y ⟨hz, hy⟩).1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {M : GW.ClosedSymplectic E X} (J : CompatibleJ M) (f : X → ℝ) (n : ℕ)
  (Λ : Type) (p q : X × Λ)

/-- MC02A uses descent for H and (10.1.2) for the simplex potential.
The product index drop includes n, and the common translation costs one. -/
def trajectoryDimension (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] (f : X → ℝ) (n : ℕ) (x y : X) : ℤ :=
  (morseIndex E f x : ℤ) + n - morseIndex E f y - 1

/-- The middle-vertex deletion faces (10.1.4), §C.13.1. In ordered
coordinates, a face is seen by equality of two consecutive coordinates
on the entire image, including the limiting vertices. -/
def MorseSpace.faceDepth {J : CompatibleJ M} {f : X → ℝ} {n : ℕ} {Λ : Type}
    {p q : X × Λ} (x : MorseSpace J f n Λ p q) : ℕ :=
  {i : Fin n | ∃ j : Fin n, j.val = i.val + 1 ∧
    ∀ z ∈ x.image, z.2.val i = z.2.val j}.ncard

theorem MorseSpace.faceDepth_eq_zero {J : CompatibleJ M} {f : X → ℝ} {n : ℕ} {Λ : Type}
    {p q : X × Λ} (x : MorseSpace J f n Λ p q) (hn : n ≤ 1) : x.faceDepth = 0 := by
  unfold faceDepth
  have he : {i : Fin n | ∃ j : Fin n, j.val = i.val + 1 ∧
      ∀ z ∈ x.image, z.2.val i = z.2.val j} = ∅ := by
    ext i
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
    rintro ⟨j, hj, _⟩
    omega
  rw [he, Set.ncard_empty]

/-- The breaking filtration has k+1 pieces at depth k. The full depth
also sees the *other* endpoints of the parameter intervals in §C.13.1. -/
def IsMorseCornerAtlas {J : CompatibleJ M} {f : X → ℝ} {n : ℕ} {Λ : Type}
    {p q : X × Λ} {m : ℕ} (A : TopologicalManifoldWithCorners (MorseSpace J f n Λ p q) m) :
    Prop :=
  ∀ c ∈ A.charts, ∀ x ∈ c.e.source,
    c.breaks x + 1 = x.pieces ∧ c.depth x = c.breaks x + x.faceDepth

/-- Pardon Prop. 10.5.2 with its index convention expressed in MC02A's
descent coordinates. The case n=0 is Wehrheim Thm. 2.3 for two critical
ends on M. For n>0 the product equations of H + f are in GradientPiece.
No smooth structure or special normal form is required of the output. -/
def WehrheimStatement (J : CompatibleJ M) (f : X → ℝ) (n : ℕ) (Λ : Type)
    (F : GradientFlow J f) (p q : X × Λ) : Prop :=
  IsMorseSmale F →
    let d := trajectoryDimension E f n p.1 q.1
    let T := MorseSpace J f n Λ p q
    CompactSpace T ∧ TopologicalSpace.MetrizableSpace T ∧
    (d < 0 → IsEmpty T) ∧
    ∃ A : TopologicalManifoldWithCorners T d.toNat, IsMorseCornerAtlas A

/-- The vertex v 1 and critical point c 1 are shared by the two pieces.
Both pieces have the same label. The quotient map D.class removes their
two independent translations. -/
abbrev brokenPairData := ConcatData J f n Λ p q 2

def brokenPairLocus : Set (MorseSpace J f n Λ p q) :=
  {x | ∃ (D : brokenPairData J f n Λ p q) (h : Stable D.trajectory), x = D.class h}

/-- In dimension one, exactly the breaking boundary consists of pairs.
For the ordinary Morse differential (n=0) there is no parameter face. -/
def BrokenPairStatement : Prop :=
  ∀ F : GradientFlow J f, IsMorseSmale F → trajectoryDimension E f n p.1 q.1 = 1 →
    ∃ A : TopologicalManifoldWithCorners (MorseSpace J f n Λ p q) 1,
      IsMorseCornerAtlas A ∧
      breakingStratum A 1 = brokenPairLocus J f n Λ p q ∧
      cornerStratum _ 1 1 A.charts =
        brokenPairLocus J f n Λ p q ∪ {x | x.pieces = 1 ∧ x.faceDepth = 1}

section Consequences
variable {J f n Λ p q} {m : ℕ}
  {A : TopologicalManifoldWithCorners (MorseSpace J f n Λ p q) m}

theorem IsMorseCornerAtlas.breaking_eq (ha : IsMorseCornerAtlas A) (k : ℕ) :
    breakingStratum A k = MorseSpace.stratum (k := k+1) := by
  ext x
  constructor
  · rintro ⟨c, hc, hx, rfl⟩
    exact (ha c hc x hx).1.symm
  · intro hx
    obtain ⟨c, hc, h⟩ := A.covers x
    exact ⟨c, hc, h, Nat.succ.inj ((ha c hc x h).1.trans hx)⟩

theorem IsMorseCornerAtlas.corner_eq (ha : IsMorseCornerAtlas A) (k : ℕ) :
    cornerStratum _ m k A.charts = {x | x.pieces + x.faceDepth = k+1} := by
  ext x
  constructor
  · rintro ⟨c, hc, hx, rfl⟩
    obtain ⟨hb, hd⟩ := ha c hc x hx
    change x.pieces + x.faceDepth = c.depth x + 1
    omega
  · intro hx
    change x.pieces + x.faceDepth = k+1 at hx
    obtain ⟨c, hc, h⟩ := A.covers x
    obtain ⟨hb, hd⟩ := ha c hc x h
    exact ⟨c, hc, h, by omega⟩

theorem IsMorseCornerAtlas.ordinary_eq (ha : IsMorseCornerAtlas A) (hn : n ≤ 1) (k : ℕ) :
    cornerStratum _ m k A.charts = MorseSpace.stratum (k := k+1) := by
  rw [ha.corner_eq]
  ext x
  simp only [MorseSpace.stratum, mem_setOf_eq, x.faceDepth_eq_zero hn, Nat.add_zero]

/-- Recover the matching pair (or k-tuple) from a stable representative.
Stability rules out a piece constant in both components. -/
theorem stratum_eq_concatenations (k : ℕ) :
    MorseSpace.stratum (J := J) (f := f) (n := n) (Λ := Λ) (p := p) (q := q) (k := k) =
      {x | ∃ (D : ConcatData J f n Λ p q k) (hs : Stable D.trajectory), x = D.class hs} := by
  ext x
  constructor
  · refine Quotient.inductionOn x (fun σ => ?_)
    rcases σ with ⟨σ, hs, rfl, rfl⟩
    intro h
    change σ.k = k at h
    subst k
    have hn : ∀ i, (σ.piece i).Nonconstant := by
      intro i
      by_contra hc
      apply not_stable_of_constantPiece (σ := σ) (i := i) _ hs
      refine ⟨(σ.u i 0, σ.line.line i 0), fun t => Prod.ext ?_ ?_⟩
      · exact Classical.byContradiction fun h => hc ⟨t, 0, Or.inl h⟩
      · exact Classical.byContradiction fun h => hc ⟨t, 0, Or.inr h⟩
    let D : ConcatData J f n Λ σ.source σ.target σ.k :=
      ⟨σ.line.vertex, ⟨σ.line.first, σ.line.last, σ.line.ordered⟩, σ.crit, σ.critLocus,
        σ.piece, hn, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩,
        rfl, rfl, σ.label_agree, σ.positive⟩
    refine ⟨D, hs, Quotient.sound ?_⟩
    exact TrajectoryIso.refl σ
  · rintro ⟨D, hs, rfl⟩
    exact D.pieces_class hs

/-- The one-dimensional boundary formula follows from topological
regularity and the two-piece case of the preceding product formula. -/
theorem brokenPair_of_wehrheim
    (hw : ∀ F : GradientFlow J f, WehrheimStatement J f n Λ F p q) :
    BrokenPairStatement J f n Λ p q := by
  intro F hF hd
  have h := (hw F hF).2.2.2
  rw [hd, show (1 : ℤ).toNat = 1 from rfl] at h
  obtain ⟨A, ha⟩ := h
  refine ⟨A, ha, (ha.breaking_eq 1).trans (stratum_eq_concatenations 2), ?_⟩
  rw [ha.corner_eq]
  have he : brokenPairLocus J f n Λ p q = MorseSpace.stratum (k := 2) := (stratum_eq_concatenations 2).symm
  rw [he]
  ext x
  obtain ⟨c, hc, hx⟩ := A.covers x
  obtain ⟨hb, ht⟩ := ha c hc x hx
  have hm := c.depth_le x
  change c.depth x ≤ 1 at hm
  simp only [MorseSpace.stratum, mem_union, mem_setOf_eq]
  omega

end Consequences
end ImplicitAtlas.Full.MC
end
