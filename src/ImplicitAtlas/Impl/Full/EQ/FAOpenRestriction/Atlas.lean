import ImplicitAtlas.Impl.Full.EQ.FAOpenRestriction.Basic
import ImplicitAtlas.Impl.Full.EQ.ClosedStratumRangeUpper.Proof
import ImplicitAtlas.Impl.Full.GA.OpenRestriction.Proof
import ImplicitAtlas.Impl.Full.VA.OpenRestriction.Proof

noncomputable section
namespace ImplicitAtlas.Full.EQ.OpenCorner
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
open FA

private theorem strat_ext {X S : Type} [TopologicalSpace X] [PartialOrder S]
    {a b : VA.Stratification X S} (h : ∀ x, a.level x = b.level x)
    (k : a.boundary = b.boundary) (l : ∀ s, a.dim s = b.dim s) : a = b := by
  have he := funext h
  have hd := funext l
  cases a
  cases b
  dsimp only at he hd k
  subst_vars
  rfl

/-- Apply both restriction theorems, eliminating the two transports before
extracting level compatibility. -/
private theorem liftAtlas {X X₀ S S₀ : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace X₀] [CompactSpace X₀] [T2Space X₀]
    [PartialOrder S] [Fintype S] [PartialOrder S₀] [Fintype S₀]
    {ι ι₀ : Type} [DecidableEq ι] [DecidableEq ι₀] {d d₀ : ℤ}
    (A : VA.StratifiedAtlas X S ι d) (f : ι₀ ≃ ι) (j : X₀ → X)
    (V : ∀ I : Finset ι, Set (A.atlas.charts.space I))
    (φ : S₀ ↪o S) (b : VA.Stratification X₀ S₀)
    (hd : d₀ = d) (hc : Continuous j) (hi : Function.Injective j)
    (hv : GA.IsSaturatedOpenFamily A.atlas j V) (hu : IsUpperSet (Set.range φ))
    (hr : ∀ I y, y ∈ V I → A.chartLevel I y ∈ Set.range φ)
    (hl : ∀ x, φ (b.level x) = A.baseStrata.level (j x))
    (hb : b.boundary = φ ⁻¹' A.baseStrata.boundary)
    (hm : ∀ s, b.dim s = A.baseStrata.dim (φ s)) :
    ∃ (N : VA.StratifiedAtlas X₀ S₀ ι₀ d₀)
      (R : GA.OpenRestriction A.atlas f N.atlas.toPre j V),
      N.baseStrata = b ∧ (∀ I y, φ (N.chartLevel I y) = A.chartLevel _ (R.e I y)) ∧
      ∃ hp : N.atlas.toPre.Valid d, VA.StratifiedRestriction A f _ hp j V R φ
        (cast (congrArg (VA.StratifiedAtlas X₀ S₀ ι₀) hd) N) := by
  subst d₀
  obtain ⟨L, M, hp, ⟨R⟩⟩ := GA.atlas_open_restrict A.atlas f j V hc hi hv
  obtain ⟨N, ha, he, hj, hk, hn, ho⟩ :=
    VA.stratified_atlas_open_restrict A f M hp j V R φ hu hr
  have eq : N.baseStrata = b := strat_ext
    (fun x => φ.injective ((hj x).trans (hl x).symm)) (hk.trans hb.symm)
    (fun s => (hn s).trans (hm s).symm)
  cases N with
  | mk Q b' c a₁ a₂ a₃ a₄ a₅ o a₆ =>
    change GA.Atlas.ofPre M hp = Q at ha
    subst Q
    exact ⟨⟨_, b', c, a₁, a₂, a₃, a₄, a₅, o, a₆⟩, R, eq, he, hp, rfl, he, hj, hk, hn, ho⟩

variable {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase}
  {H : Type} [Group H] {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
  {A : FA.EquivariantCornerAtlas E} {C : CircleFlowStructure E A}
  {B : ClosedFlowPartition C} {E0 : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}

variable (i : ClosedFlowInclusion B E0) (V : CornerDomains A)

theorem occurs (t : FlowTriple P) (s : E0.X.Strata t) (x : CornerSlot t) :
    x.OccursAbove E0.X s ↔ x.OccursAbove E.X (i.stratum t s) := by
  constructor
  · rintro ⟨u, h, h'⟩
    refine ⟨i.stratum t u, (i.stratum t).monotone h, ?_⟩
    rw [i.stratum_factors]
    exact h'
  · rintro ⟨u, h, h'⟩
    obtain ⟨v, rfl⟩ := closed_stratum_range_upper i t h ⟨s, rfl⟩
    rw [i.stratum_factors] at h'
    exact ⟨v, (i.stratum t).le_iff_le.mp h, h'⟩

def idx (t : FlowTriple P) (s : E0.X.Strata t) :
    cornerIndex E0.toFlowCategoryDiagram A.index t s ≃
      cornerIndex E.toFlowCategoryDiagram A.index t (i.stratum t s) where
  toFun a := ⟨⟨a.1.1, (occurs i t s _).mp a.1.2⟩, a.2⟩
  invFun a := ⟨⟨a.1.1, (occurs i t s _).mpr a.1.2⟩, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem dimEq (t : FlowTriple P) (s : E0.X.Strata t) :
    cornerDim E0.toFlowCategoryDiagram t s =
      cornerDim E.toFlowCategoryDiagram t (i.stratum t s) := by
  unfold cornerDim
  rw [i.codim]

theorem phiRange (t : FlowTriple P) (s : E0.X.Strata t)
    (u : CornerStrata E.toFlowCategoryDiagram t (i.stratum t s)) :
    u ∈ Set.range (i.cornerPhi t s) ↔ u.1 ∈ Set.range (i.stratum t) := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨v.1,rfl⟩
  · rintro ⟨v,hv⟩
    exact ⟨⟨v,(i.stratum t).le_iff_le.mp (hv.symm ▸ u.2 : i.stratum t v ≤ i.stratum t s)⟩,
      Subtype.ext hv⟩

theorem jRange (t : FlowTriple P) (s : E0.X.Strata t) :
    Set.range (i.cornerJ t s) = {x | (B.pieces t).side x.1 = false} := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact (i.incl t y.1).2
  · intro hx
    obtain ⟨y,hy⟩ := (i.incl t).surjective ⟨x.1,hx⟩
    have he : (i.incl t y).1 = x.1 := congrArg Subtype.val hy
    have h : (E0.stratification t).level y ≤ s := by
      apply (i.stratum t).le_iff_le.mp
      rw [i.stratum_level,he]
      exact x.2
    exact ⟨⟨y,h⟩,Subtype.ext he⟩

theorem localAtlas (hv : CompatibleOpens i V) (t : FlowTriple P) (s : E0.X.Strata t) :
    ∃ (N : VA.StratifiedAtlas (CornerSpace E0.toFlowCategoryDiagram t s)
      (CornerStrata E0.toFlowCategoryDiagram t s) (cornerIndex E0.toFlowCategoryDiagram A.index t s)
      (cornerDim E0.toFlowCategoryDiagram t s))
      (R : GA.OpenRestriction (A.atlas t (i.stratum t s)).atlas (idx i t s)
        N.atlas.toPre (i.cornerJ t s) (V t (i.stratum t s))),
      N.baseStrata = (E0.stratification t).restrictClosed s ∧
      (∀ I y, i.cornerPhi t s (N.chartLevel I y) =
        (A.atlas t (i.stratum t s)).chartLevel _ (R.e I y)) ∧
      ∃ hp : N.atlas.toPre.Valid (cornerDim E.toFlowCategoryDiagram t (i.stratum t s)),
        VA.StratifiedRestriction (A.atlas t (i.stratum t s)) (idx i t s) _ hp
          (i.cornerJ t s) (V t (i.stratum t s)) R (i.cornerPhi t s)
          (cast (congrArg (VA.StratifiedAtlas (CornerSpace E0.toFlowCategoryDiagram t s)
            (CornerStrata E0.toFlowCategoryDiagram t s) (cornerIndex E0.toFlowCategoryDiagram A.index t s))
            (dimEq i t s)) N) := by
  obtain ⟨ho,ha,hs,hb,hl,_⟩ := hv
  apply liftAtlas _ _ _ _ _ _ (dimEq i t s)
  · exact (continuous_subtype_val.comp ((i.incl t).continuous.comp continuous_subtype_val)).subtype_mk _
  · exact fun _ _ h => Subtype.ext ((i.incl t).injective (Subtype.ext (congrArg (fun z : CornerSpace E.toFlowCategoryDiagram t (i.stratum t s) => z.1) h)))
  · refine ⟨ho t _, ha t _, hs t _, ?_⟩
    rw [jRange, hb]
  · intro u v huv hu
    exact (phiRange i t s v).mpr (closed_stratum_range_upper i t (show u.1 ≤ v.1 from huv)
      ((phiRange i t s u).mp hu))
  · exact fun I y h => (phiRange i t s _).mpr (hl t _ I y h)
  · intro x
    rw [A.baseStrata_eq]
    exact Subtype.ext (i.stratum_level t x.1)
  · rw [A.baseStrata_eq]
    ext u
    exact (i.stratum t).lt_iff_lt.symm
  · intro u
    rw [A.baseStrata_eq]
    change (E0.stratification t).dim u.1 = (E.stratification t).dim (i.stratum t u.1)
    rw [E0.stratification_dim, E.stratification_dim, i.codim]

end ImplicitAtlas.Full.EQ.OpenCorner
end
