import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereAttachment.Basic

/-! Use the integrated sphere attachment quotient. Its existence theorem hides the
normalization and the marks, so we expose the genus computation needed for a family.
Adapted from private arguments in DM.UniversalProjection.Surjectivity.SphereAttachment.Basic
ll. 107–120, 391–564, SHA-256 61ea4bb584db7208833652e6c14738a43ccb1b043242fc1a92180f76a2426bda. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Function Set
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.UniversalProjection
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Attach

abbrev Joint {g n : ℕ} (Γ : StableMarked g n) := SphereAttachment.Gluing Γ

theorem finrank_H1_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) : Module.finrank ℚ (VFC.HQ 1 X) = Module.finrank ℚ (VFC.HQ 1 Y) :=
  ((VFC.rationalH 1).mapIso
    (TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of Y) h)).toLinearEquiv.finrank_eq

/-! ### The two special points and the new mark on the sphere -/

abbrev s0 : RiemannSphere := OnePoint.infty
abbrev s1 : RiemannSphere := OnePoint.some 0
abbrev s2 : RiemannSphere := OnePoint.some 1

theorem s01 : s0 ≠ s1 := OnePoint.infty_ne_coe 0
theorem s02 : s0 ≠ s2 := OnePoint.infty_ne_coe 1
theorem s12 : s1 ≠ s2 := fun h => zero_ne_one (OnePoint.coe_injective h)

namespace Joint
variable {g n : ℕ} {Γ : StableMarked g n} (G : Joint Γ)

/-! #### Components and genus -/

theorem cc_inl (a : Γ.val.curve.N) :
    connectedComponent (Sum.inl a : Γ.val.curve.N ⊕ RiemannSphere) =
      Sum.inl '' connectedComponent a := by
  refine Subset.antisymm (fun z hz => ?_) ?_
  · have h1 : connectedComponent (Sum.inl a : Γ.val.curve.N ⊕ RiemannSphere) ⊆ range Sum.inl :=
      isClopen_range_inl.connectedComponent_subset ⟨a, rfl⟩
    have h2 : IsPreconnected (Sum.inl ⁻¹'
        connectedComponent (Sum.inl a : Γ.val.curve.N ⊕ RiemannSphere)) :=
      isPreconnected_connectedComponent.preimage_of_isOpenMap Sum.inl_injective isOpenMap_inl h1
    obtain ⟨b, rfl⟩ := h1 hz
    exact ⟨b, h2.subset_connectedComponent mem_connectedComponent hz, rfl⟩
  · exact (isPreconnected_connectedComponent.image _ continuous_inl.continuousOn
      ).subset_connectedComponent ⟨a, mem_connectedComponent, rfl⟩

theorem cc_inr (s : RiemannSphere) :
    connectedComponent (Sum.inr s : Γ.val.curve.N ⊕ RiemannSphere) = range Sum.inr :=
  Subset.antisymm (isClopen_range_inr.connectedComponent_subset ⟨s, rfl⟩)
    ((isPreconnected_range continuous_inr).subset_connectedComponent ⟨s, rfl⟩)

def compMap : ConnectedComponents Γ.val.curve.N ⊕ Unit →
    ConnectedComponents (Γ.val.curve.N ⊕ RiemannSphere) :=
  Sum.elim
    (continuous_inl (X := Γ.val.curve.N) (Y := RiemannSphere)).connectedComponentsMap
    fun _ => ConnectedComponents.mk (Sum.inr s0)

theorem compMap_bijective :
    Bijective (compMap : ConnectedComponents Γ.val.curve.N ⊕ Unit → _) := by
  have hmk : ∀ a : Γ.val.curve.N, compMap (Sum.inl (ConnectedComponents.mk a)) =
      ConnectedComponents.mk (Sum.inl a : Γ.val.curve.N ⊕ RiemannSphere) := fun _ => rfl
  have hne : ∀ a : Γ.val.curve.N,
      ConnectedComponents.mk (Sum.inl a : Γ.val.curve.N ⊕ RiemannSphere) ≠
        ConnectedComponents.mk (Sum.inr s0) := by
    intro a h
    have h' := ConnectedComponents.coe_eq_coe'.mp h.symm
    rw [cc_inl] at h'
    obtain ⟨b, _, hb⟩ := h'
    exact Sum.inl_ne_inr hb
  constructor
  · rintro (L | u) (L' | u') h
    · obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe L
      obtain ⟨a', rfl⟩ := ConnectedComponents.surjective_coe L'
      rw [hmk, hmk] at h
      have h' := ConnectedComponents.coe_eq_coe.mp h
      rw [cc_inl, cc_inl] at h'
      exact congrArg _ (ConnectedComponents.coe_eq_coe.mpr
        (Sum.inl_injective.image_injective h'))
    · obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe L
      exact absurd h (hne a)
    · obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe L'
      exact absurd h.symm (hne a)
    · rfl
  · intro K
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe K
    rcases z with a | s
    · exact ⟨Sum.inl (ConnectedComponents.mk a), rfl⟩
    · refine ⟨Sum.inr (), ?_⟩
      show ConnectedComponents.mk (Sum.inr s0 : Γ.val.curve.N ⊕ RiemannSphere) =
        ConnectedComponents.mk (Sum.inr s)
      rw [ConnectedComponents.coe_eq_coe, cc_inr, cc_inr]

/-- The component of the attached sphere. -/
def sphereComp : ConnectedComponents G.curve.N :=
  ConnectedComponents.mk (Sum.inr s0 : Γ.val.curve.N ⊕ RiemannSphere)

theorem mem_sphereComp (z : Γ.val.curve.N ⊕ RiemannSphere) :
    ConnectedComponents.mk z =
      ConnectedComponents.mk (Sum.inr s0 : Γ.val.curve.N ⊕ RiemannSphere) ↔
        z ∈ range Sum.inr := by
  rw [ConnectedComponents.coe_eq_coe', cc_inr]

theorem mem_fibre_inl {a y : Γ.val.curve.N}
    (hy : ConnectedComponents.mk y = ConnectedComponents.mk a) :
    ConnectedComponents.mk (Sum.inl y : Γ.val.curve.N ⊕ RiemannSphere) =
      ConnectedComponents.mk (Sum.inl a) := by
  rw [ConnectedComponents.coe_eq_coe', cc_inl]
  exact ⟨y, ConnectedComponents.coe_eq_coe'.mp hy, rfl⟩

theorem of_fibre_inl {a : Γ.val.curve.N} {z : Γ.val.curve.N ⊕ RiemannSphere}
    (hz : ConnectedComponents.mk z =
      ConnectedComponents.mk (Sum.inl a : Γ.val.curve.N ⊕ RiemannSphere)) :
    ∃ b, z = Sum.inl b ∧ ConnectedComponents.mk b = ConnectedComponents.mk a := by
  rw [ConnectedComponents.coe_eq_coe', cc_inl] at hz
  obtain ⟨b, hb, e⟩ := hz
  exact ⟨b, e.symm, ConnectedComponents.coe_eq_coe'.mpr hb⟩

theorem elim_fibre_inl {a : Γ.val.curve.N} {z : Γ.val.curve.N ⊕ RiemannSphere}
    (hz : ConnectedComponents.mk z =
      ConnectedComponents.mk (Sum.inl a : Γ.val.curve.N ⊕ RiemannSphere)) :
    ConnectedComponents.mk (Sum.elim id (fun _ => a) z) = ConnectedComponents.mk a := by
  obtain ⟨b, e, hb⟩ := of_fibre_inl hz
  rw [e]
  exact hb

def fibreInl (a : Γ.val.curve.N) :
    {y : Γ.val.curve.N // ConnectedComponents.mk y = ConnectedComponents.mk a} ≃ₜ
      {z : Γ.val.curve.N ⊕ RiemannSphere // ConnectedComponents.mk z =
        ConnectedComponents.mk (Sum.inl a : Γ.val.curve.N ⊕ RiemannSphere)} where
  toFun y := ⟨Sum.inl y.val, mem_fibre_inl y.property⟩
  invFun z := ⟨Sum.elim id (fun _ => a) z.val, elim_fibre_inl z.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv z := by
    obtain ⟨b, e, _⟩ := of_fibre_inl z.property
    apply Subtype.ext
    show Sum.inl (Sum.elim id (fun _ => a) z.val) = z.val
    rw [e]
    rfl
  continuous_toFun :=
    (continuous_inl.comp continuous_subtype_val).subtype_mk fun y => mem_fibre_inl y.property
  continuous_invFun :=
    ((continuous_id.sum_elim continuous_const).comp continuous_subtype_val).subtype_mk
      fun z => elim_fibre_inl z.property

def fibreInr :
    RiemannSphere ≃ₜ (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk
      (Sum.inr s0 : Γ.val.curve.N ⊕ RiemannSphere)} :
        Set (Γ.val.curve.N ⊕ RiemannSphere)) where
  toFun s := ⟨Sum.inr s, (mem_sphereComp _).mpr ⟨s, rfl⟩⟩
  invFun z := Sum.elim (fun _ => s0) id z.val
  left_inv _ := rfl
  right_inv z := by
    obtain ⟨t, ht⟩ := (mem_sphereComp _).mp z.property
    apply Subtype.ext
    show Sum.inr (Sum.elim (fun _ => s0) id z.val) = z.val
    rw [← ht]
    rfl
  continuous_toFun := continuous_inr.subtype_mk _
  continuous_invFun := (continuous_const.sum_elim continuous_id).comp continuous_subtype_val

theorem genus_inl (L : ConnectedComponents Γ.val.curve.N) :
    G.curve.componentGenus (compMap (Sum.inl L)) = Γ.val.curve.componentGenus L := by
  obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe L
  unfold NodalCurve.componentGenus
  congr 1
  exact (finrank_H1_congr (fibreInl a)).symm

theorem genus_sphere : G.curve.componentGenus G.sphereComp = 0 := by
  unfold NodalCurve.componentGenus
  have h := finrank_H1_congr (fibreInr (Γ := Γ))
  rw [SphereGenus.riemannSphere_genus_zero] at h
  exact (congrArg (· / 2) h.symm).trans (Nat.zero_div 2)

theorem arithmeticGenus_eq : G.curve.arithmeticGenus = g := by
  have : LocallyConnectedSpace Γ.val.curve.N := ChartedSpace.locallyConnectedSpace ℂ _
  have : Finite (ConnectedComponents Γ.val.curve.N) :=
    ImplicitAtlas.Full.DM.Impl.ElementaryContraction.finite_connectedComponents _
  have := Fintype.ofFinite (ConnectedComponents Γ.val.curve.N)
  let E : ConnectedComponents Γ.val.curve.N ⊕ Unit ≃ ConnectedComponents G.curve.N :=
    Equiv.ofBijective compMap compMap_bijective
  have hcard : Nat.card (ConnectedComponents G.curve.N) =
      Nat.card (ConnectedComponents Γ.val.curve.N) + 1 := by
    rw [← Nat.card_congr E, Nat.card_sum, Nat.card_unique (α := Unit)]
  have : Finite (ConnectedComponents G.curve.N) := Finite.of_equiv _ E
  have := Fintype.ofFinite (ConnectedComponents G.curve.N)
  have hsum : (∑ᶠ K : ConnectedComponents G.curve.N, (G.curve.componentGenus K : ℤ)) =
      ∑ᶠ L : ConnectedComponents Γ.val.curve.N, (Γ.val.curve.componentGenus L : ℤ) := by
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    have h1 : ∑ K : ConnectedComponents G.curve.N, (G.curve.componentGenus K : ℤ) =
        ∑ i : ConnectedComponents Γ.val.curve.N ⊕ Unit, (G.curve.componentGenus (E i) : ℤ) :=
      (Equiv.sum_comp E fun K : ConnectedComponents G.curve.N =>
        (G.curve.componentGenus K : ℤ)).symm
    have h2 : ∀ L : ConnectedComponents Γ.val.curve.N,
        G.curve.componentGenus (E (Sum.inl L)) = Γ.val.curve.componentGenus L :=
      fun L => G.genus_inl L
    have h3 : ∀ u : Unit, G.curve.componentGenus (E (Sum.inr u)) = 0 := fun _ => G.genus_sphere
    rw [h1, Fintype.sum_sum_type]
    simp only [h2, h3, Nat.cast_zero, Finset.sum_const_zero, add_zero]
  have hnodes : G.curve.numNodes = Γ.val.curve.numNodes + 1 := G.nodeSet_ncard
  have h := Γ.val.genus_eq
  unfold NodalCurve.arithmeticGenus NodalCurve.numComponents at h ⊢
  rw [hsum, hnodes, hcard]
  push_cast
  omega

end Joint
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Attach
