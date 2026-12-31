import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.Genus0ThreePoint

set_option synthInstance.maxHeartbeats 200000

/-!
# Splitting a Genus-0 Curve at a Separating Node (`CurveSplit`)
Given `W : StableMarked 0 (2 + (r_a + r_b))` and a clopen bipartition `isLeft` crossed by a unique
node `q*` (`aL` left, `aR` right), constructs `sideNodalCurve D b` and proves `arithmeticGenus = 0`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Attach
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.DualTree
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.Genus0Rigidity
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutching
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutchingMap

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveSplit

/-- Data of a separating node `q*` in a genus-0 marked curve `W` splitting it into left (`r_a`)
and right (`r_b`) sides. -/
structure NodeSplitData {r_a r_b : ℕ} (W : StableMarked 0 (2 + (r_a + r_b))) where
  isLeft : ConnectedComponents W.val.curve.N → Bool
  aL : W.val.curve.N
  aR : W.val.curve.N
  haL : isLeft (ConnectedComponents.mk aL) = true
  haR : isLeft (ConnectedComponents.mk aR) = false
  hν_eq : W.val.curve.ν aL = W.val.curve.ν aR
  /-- Every node crossing between `isLeft = true` and `isLeft = false` is `W.ν aL`. -/
  hcross : ∀ x y : W.val.curve.N,
    isLeft (ConnectedComponents.mk x) = true →
    isLeft (ConnectedComponents.mk y) = false →
    W.val.curve.ν x = W.val.curve.ν y →
    x = aL ∧ y = aR
  /-- Both sides of `W.C` are preconnected. -/
  hconnL : IsPreconnected (W.val.curve.ν '' {x | isLeft (ConnectedComponents.mk x) = true})
  hconnR : IsPreconnected (W.val.curve.ν '' {x | isLeft (ConnectedComponents.mk x) = false})
  /-- Marks `0` and `2 + i` (`i < r_a`) lie on the left side. -/
  hmarkL : ∀ k : Fin (2 + r_a), k.val ≠ 1 →
    ∃ x : W.val.curve.N, isLeft (ConnectedComponents.mk x) = true ∧
      W.val.curve.ν x = W.val.mark ⟨k.val, by omega⟩
  /-- Marks `1` and `2 + r_a + j` (`j < r_b`) lie on the right side. -/
  hmarkR : ∀ k : Fin (2 + r_b), k.val ≠ 0 →
    ∃ y : W.val.curve.N, isLeft (ConnectedComponents.mk y) = false ∧
      W.val.curve.ν y = W.val.mark ⟨if k.val = 1 then 1 else k.val + r_a, by split_ifs <;> omega⟩

section Construction

variable {r_a r_b : ℕ} {W : StableMarked 0 (2 + (r_a + r_b))} (D : NodeSplitData W)

theorem isClopen_side (b : Bool) :
    IsClopen {x : W.val.curve.N | D.isLeft (ConnectedComponents.mk x) = b} := by
  haveI : LocallyConnectedSpace W.val.curve.N := ChartedSpace.locallyConnectedSpace ℂ _
  have h1 : ∀ K : ConnectedComponents W.val.curve.N,
      IsClopen (ConnectedComponents.mk ⁻¹' ({K} : Set (ConnectedComponents W.val.curve.N))) := by
    intro K
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
    have heq : (ConnectedComponents.mk ⁻¹' ({ConnectedComponents.mk x} : Set _)) =
        connectedComponent x := by
      ext y; exact ⟨fun h => ConnectedComponents.coe_eq_coe'.mp h, fun h => ConnectedComponents.coe_eq_coe'.mpr h⟩
    rw [heq]
    exact ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hset : {x : W.val.curve.N | D.isLeft (ConnectedComponents.mk x) = b} =
      ⋃ (K : {K // D.isLeft K = b}),
        (ConnectedComponents.mk ⁻¹' ({K.1} : Set (ConnectedComponents W.val.curve.N))) := by
    ext x; simp
  haveI : Finite (ConnectedComponents W.val.curve.N) :=
    DM.Impl.ElementaryContraction.finite_connectedComponents _
  rw [hset]
  exact ⟨isClosed_iUnion_of_finite fun K => (h1 K.1).1, isOpen_iUnion fun K => (h1 K.1).2⟩

/-- The open-and-closed subset of `W.N` for side `b` (`true` = left, `false` = right). -/
def sideOpens (b : Bool) : TopologicalSpace.Opens W.val.curve.N :=
  ⟨{x | D.isLeft (ConnectedComponents.mk x) = b}, (isClopen_side D b).isOpen⟩

private def sideC (b : Bool) : Set W.val.curve.C :=
  W.val.curve.ν '' (sideOpens D b : Set W.val.curve.N)

private theorem isClosed_sideC (b : Bool) : IsClosed (sideC D b) :=
  W.val.curve.isClosedMap_ν _ (isClopen_side D b).isClosed

private theorem sideC_nonempty (b : Bool) : (sideC D b).Nonempty := by
  cases b
  · exact ⟨W.val.curve.ν D.aR, D.aR, D.haR, rfl⟩
  · exact ⟨W.val.curve.ν D.aL, D.aL, D.haL, rfl⟩

/-- The sub-nodal-curve on side `b`. -/
def sideNodalCurve (b : Bool) : NodalCurve :=
  haveI : CompactSpace ↥(sideOpens D b) :=
    isCompact_iff_compactSpace.mp (isClopen_side D b).isClosed.isCompact
  { N := ↥(sideOpens D b)
    C := ↥(sideC D b)
    ν := fun x => ⟨W.val.curve.ν x.1, x.1, x.2, rfl⟩
    isQuotientMap := by
      have hcont : Continuous (fun x : ↥(sideOpens D b) => (⟨W.val.curve.ν x.1, x.1, x.2, rfl⟩ : ↥(sideC D b))) :=
        (W.val.curve.isQuotientMap.continuous.comp continuous_subtype_val).subtype_mk _
      have hsurj : Function.Surjective (fun x : ↥(sideOpens D b) => (⟨W.val.curve.ν x.1, x.1, x.2, rfl⟩ : ↥(sideC D b))) := by
        rintro ⟨z, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
      haveI := W.val.curve.t2Space_C
      exact hcont.isClosedMap.isQuotientMap hcont hsurj
    connected := by
      have hpre : IsPreconnected (sideC D b) := by cases b; exact D.hconnR; exact D.hconnL
      exact isConnected_iff_connectedSpace.mp ⟨sideC_nonempty D b, hpre⟩
    fibre_le_two := fun x y z hxy hxz => by
      rcases W.val.curve.fibre_le_two x.1 y.1 z.1 (congrArg Subtype.val hxy) (congrArg Subtype.val hxz) with
        h | h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Subtype.ext h))
    nodes_finite := by
      refine (W.val.curve.nodes_finite.preimage Subtype.val_injective.injOn).subset ?_
      rintro ⟨z, hz⟩ ⟨x, y, hne, hx, hy⟩
      exact ⟨x.1, y.1, fun h => hne (Subtype.ext h), congrArg Subtype.val hx, congrArg Subtype.val hy⟩ }

theorem sideNodalCurve_nodes_subset (b : Bool) :
    Subtype.val '' (sideNodalCurve D b).nodes ⊆ W.val.curve.nodes := by
  rintro _ ⟨⟨z, hz⟩, ⟨x, y, hne, hx, hy⟩, rfl⟩
  exact ⟨x.1, y.1, fun h => hne (Subtype.ext h), congrArg Subtype.val hx, congrArg Subtype.val hy⟩

theorem qStar_not_mem_sideNodes (b : Bool) :
    (⟨W.val.curve.ν D.aL, by
      cases b
      · exact ⟨D.aR, D.haR, D.hν_eq.symm⟩
      · exact ⟨D.aL, D.haL, rfl⟩⟩ : (sideNodalCurve D b).C) ∉ (sideNodalCurve D b).nodes := by
  rintro ⟨x, y, hne, hx, hy⟩
  have hx' : W.val.curve.ν x.1 = W.val.curve.ν D.aL := congrArg Subtype.val hx
  have hy' : W.val.curve.ν y.1 = W.val.curve.ν D.aL := congrArg Subtype.val hy
  cases b
  · -- both `x, y` on right side, `aL` on left side -> 3 distinct points in fibre of `q*`!
    have h1 := (D.hcross D.aL x.1 D.haL x.2 hx'.symm).2
    have h2 := (D.hcross D.aL y.1 D.haL y.2 hy'.symm).2
    exact hne (Subtype.ext (h1.trans h2.symm))
  · have h1 := (D.hcross x.1 D.aR x.2 D.haR (hx'.trans D.hν_eq)).1
    have h2 := (D.hcross y.1 D.aR y.2 D.haR (hy'.trans D.hν_eq)).1
    exact hne (Subtype.ext (h1.trans h2.symm))

def sideComp_equiv (b : Bool) :
    ConnectedComponents (sideNodalCurve D b).N ≃
      {K : ConnectedComponents W.val.curve.N // D.isLeft K = b} := by
  have hcl := isClopen_side D b
  let toFun : ConnectedComponents (sideNodalCurve D b).N →
      {K : ConnectedComponents W.val.curve.N // D.isLeft K = b} :=
    Quotient.lift (fun x : ↥(sideOpens D b) => ⟨ConnectedComponents.mk x.1, x.2⟩)
      (fun x y h => Subtype.ext (ConnectedComponents.coe_eq_coe'.mpr
        (continuous_subtype_val.mapsTo_connectedComponent y (ConnectedComponents.coe_eq_coe'.mp (Quotient.sound h)))))
  have hsurj : Function.Surjective toFun := by
    rintro ⟨K, hK⟩
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
    exact ⟨ConnectedComponents.mk ⟨x, hK⟩, rfl⟩
  have hinj : Function.Injective toFun := by
    intro c₁ c₂ h
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c₁
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c₂
    have hxy : x.1 ∈ connectedComponent y.1 :=
      ConnectedComponents.coe_eq_coe'.mp (congrArg Subtype.val h)
    refine ConnectedComponents.coe_eq_coe'.mpr ?_
    have hsub : connectedComponent y.1 ⊆ (sideOpens D b : Set W.val.curve.N) :=
      isPreconnected_connectedComponent.subset_isClopen hcl ⟨y.1, mem_connectedComponent, y.2⟩
    have hpre : IsPreconnected ((Subtype.val : ↥(sideOpens D b) → W.val.curve.N) ⁻¹' connectedComponent y.1) := by
      have himg : (Subtype.val : ↥(sideOpens D b) → W.val.curve.N) ''
          (Subtype.val ⁻¹' connectedComponent y.1) = connectedComponent y.1 :=
        Set.image_preimage_eq_of_subset (by rwa [Subtype.range_coe_subtype])
      rw [← hcl.isOpen.isOpenEmbedding_subtypeVal.isInducing.isPreconnected_image]
      convert isPreconnected_connectedComponent using 1
    exact hpre.subset_connectedComponent mem_connectedComponent hxy
  exact Equiv.ofBijective toFun ⟨hinj, hsurj⟩

private theorem sideComponentGenus_zero (b : Bool)
    (L : ConnectedComponents (sideNodalCurve D b).N) :
    (sideNodalCurve D b).componentGenus L = 0 := by
  have hcl := isClopen_side D b
  set K := (sideComp_equiv D b L).1 with hKdef
  have hK0 : W.val.curve.componentGenus K = 0 := genusZero_componentGenus_eq_zero W.val.genus_eq K
  unfold NodalCurve.componentGenus at hK0 ⊢
  let e : ↥(ConnectedComponents.mk ⁻¹' {L} : Set (sideNodalCurve D b).N) ≃ₜ
      ↥(ConnectedComponents.mk ⁻¹' {K} : Set W.val.curve.N) :=
    { toFun := fun x => ⟨x.1.1, by
        have h1 : sideComp_equiv D b (ConnectedComponents.mk x.1) = sideComp_equiv D b L :=
          congrArg _ x.2
        exact congrArg Subtype.val h1⟩
      invFun := fun y => ⟨⟨y.1, by
        show D.isLeft (ConnectedComponents.mk y.1) = b
        have hy : ConnectedComponents.mk y.1 = K := y.2
        rw [hy]; exact (sideComp_equiv D b L).2⟩, by
        apply (sideComp_equiv D b).injective
        exact Subtype.ext y.2⟩
      left_inv := fun x => Subtype.ext (Subtype.ext rfl)
      right_inv := fun y => Subtype.ext rfl
      continuous_toFun := by continuity
      continuous_invFun := Continuous.subtype_mk
        (Continuous.subtype_mk continuous_subtype_val (fun y => by
          show D.isLeft (ConnectedComponents.mk y.1) = b
          have hy : ConnectedComponents.mk y.1 = K := y.2
          rw [hy]; exact (sideComp_equiv D b L).2))
        (fun y => by apply (sideComp_equiv D b).injective; exact Subtype.ext y.2) }
  rw [finrank_H1_congr e]; exact hK0

private theorem sideNumNodes_le (b : Bool) :
    (sideNodalCurve D b).numNodes + 1 ≤ (sideNodalCurve D b).numComponents := by
  haveI : LocallyConnectedSpace W.val.curve.N := ChartedSpace.locallyConnectedSpace ℂ _
  haveI : Finite (ConnectedComponents W.val.curve.N) :=
    DM.Impl.ElementaryContraction.finite_connectedComponents _
  letI : Fintype (ConnectedComponents W.val.curve.N) := Fintype.ofFinite _
  letI : DecidableEq (ConnectedComponents W.val.curve.N) := Classical.decEq _
  let G := dualGraph W.val.curve
  letI : DecidableRel G.Adj := Classical.decRel _
  have hT := (genusZero_tree_facts W.val.curve W.val.genus_eq).2.2.2.2
  let U : Type := {K : ConnectedComponents W.val.curve.N // D.isLeft K = b}
  let H : SimpleGraph U := G.comap Subtype.val
  letI : DecidableRel H.Adj := Classical.decRel _
  have hHA : H.IsAcyclic := fun u c hc =>
    hT.IsAcyclic (c.map (SimpleGraph.Hom.comap Subtype.val G))
      (hc.map (f := SimpleGraph.Hom.comap Subtype.val G) Subtype.val_injective)
  have hne : Nonempty U := by
    cases b
    · exact ⟨⟨ConnectedComponents.mk D.aR, D.haR⟩⟩
    · exact ⟨⟨ConnectedComponents.mk D.aL, D.haL⟩⟩
  have hedge := Genus0ThreePoint.acyclic_edgeFinset_card_le H hHA hne
  have hcomp : (sideNodalCurve D b).numComponents = Fintype.card U := by
    unfold NodalCurve.numComponents
    rw [Nat.card_congr (sideComp_equiv D b), Nat.card_eq_fintype_card]
  have hnodes_le : (sideNodalCurve D b).numNodes ≤ H.edgeFinset.card := by
    letI : Fintype (sideNodalCurve D b).nodes := (sideNodalCurve D b).nodes_finite.fintype
    have hnc : (sideNodalCurve D b).numNodes = Fintype.card (sideNodalCurve D b).nodes :=
      (Set.ncard_eq_toFinset_card (sideNodalCurve D b).nodes (sideNodalCurve D b).nodes_finite).trans
        (Set.toFinset_card _)
    rw [hnc]
    let φ : (sideNodalCurve D b).nodes → H.edgeFinset := fun q =>
      let a := q.2.choose
      let c := q.2.choose_spec.choose
      have hac := q.2.choose_spec.choose_spec
      let u : U := ⟨ConnectedComponents.mk a.1, a.2⟩
      let v : U := ⟨ConnectedComponents.mk c.1, c.2⟩
      have hpaired : W.val.curve.Paired a.1 c.1 :=
        ⟨fun h => hac.1 (Subtype.ext h), congrArg Subtype.val (hac.2.1.trans hac.2.2.symm)⟩
      have hadj : H.Adj u v :=
        ⟨genusZero_no_self_node W.val.genus_eq hpaired, Or.inl ⟨a.1, c.1, hpaired, rfl, rfl⟩⟩
      ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj⟩
    have hφ_inj : Function.Injective φ := by
      intro q₁ q₂ h
      have h1 := q₁.2.choose_spec.choose_spec
      have h2 := q₂.2.choose_spec.choose_spec
      have hp1 : W.val.curve.Paired q₁.2.choose.1 q₁.2.choose_spec.choose.1 :=
        ⟨fun h => h1.1 (Subtype.ext h), congrArg Subtype.val (h1.2.1.trans h1.2.2.symm)⟩
      have hp2 : W.val.curve.Paired q₂.2.choose.1 q₂.2.choose_spec.choose.1 :=
        ⟨fun h => h2.1 (Subtype.ext h), congrArg Subtype.val (h2.2.1.trans h2.2.2.symm)⟩
      have heq := congrArg Subtype.val h
      simp only [φ] at heq
      rw [Sym2.eq_iff] at heq
      have hval : q₁.1.1 = q₂.1.1 := by
        rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · have heq' := genusZero_unique_node_between W.val.genus_eq hp1 hp2
            (congrArg Subtype.val hu) (congrArg Subtype.val hv)
          rw [← congrArg Subtype.val h1.2.1]
          change W.val.curve.ν _ = _
          rw [heq'.1]; exact congrArg Subtype.val h2.2.1
        · have heq' := genusZero_unique_node_between W.val.genus_eq hp1 hp2.symm
            (congrArg Subtype.val hu) (congrArg Subtype.val hv)
          rw [← congrArg Subtype.val h1.2.1]
          change W.val.curve.ν _ = _
          rw [heq'.1]; exact congrArg Subtype.val h2.2.2
      exact Subtype.ext (Subtype.ext hval)
    calc Fintype.card (sideNodalCurve D b).nodes
        ≤ Fintype.card H.edgeFinset := Fintype.card_le_of_injective φ hφ_inj
      _ = H.edgeFinset.card := Fintype.card_coe _
  omega

theorem sideArithmeticGenus_zero (b : Bool) :
    (sideNodalCurve D b).arithmeticGenus = 0 := by
  haveI : LocallyConnectedSpace W.val.curve.N := ChartedSpace.locallyConnectedSpace ℂ _
  haveI : Finite (ConnectedComponents W.val.curve.N) :=
    DM.Impl.ElementaryContraction.finite_connectedComponents _
  letI : Fintype (ConnectedComponents W.val.curve.N) := Fintype.ofFinite _
  have hL := sideNumNodes_le D true
  have hR := sideNumNodes_le D false
  let NL : Set W.val.curve.C := Subtype.val '' (sideNodalCurve D true).nodes
  let NR : Set W.val.curve.C := Subtype.val '' (sideNodalCurve D false).nodes
  let qS : W.val.curve.C := W.val.curve.ν D.aL
  have hNL_fin : NL.Finite := (sideNodalCurve D true).nodes_finite.image _
  have hNR_fin : NR.Finite := (sideNodalCurve D false).nodes_finite.image _
  have hqS_nL : qS ∉ NL := by
    rintro ⟨⟨z, hz⟩, hq, hzeq⟩
    have hzeq' : z = W.val.curve.ν D.aL := hzeq
    subst hzeq'
    exact qStar_not_mem_sideNodes D true hq
  have hqS_nR : qS ∉ NR := by
    rintro ⟨⟨z, hz⟩, hq, hzeq⟩
    have hzeq' : z = W.val.curve.ν D.aL := hzeq
    subst hzeq'
    exact qStar_not_mem_sideNodes D false hq
  have hdisj : Disjoint NL NR := by
    rw [Set.disjoint_left]
    rintro z ⟨⟨_, _⟩, ⟨x₁, x₂, hne, hx₁, hx₂⟩, rfl⟩ ⟨⟨_, _⟩, ⟨y₁, y₂, _, hy₁, _⟩, hyeq⟩
    have h1 := D.hcross x₁.1 y₁.1 x₁.2 y₁.2
      ((congrArg Subtype.val hx₁).trans (hyeq.symm.trans (congrArg Subtype.val hy₁).symm))
    have h2 := D.hcross x₂.1 y₁.1 x₂.2 y₁.2
      ((congrArg Subtype.val hx₂).trans (hyeq.symm.trans (congrArg Subtype.val hy₁).symm))
    exact hne (Subtype.ext (h1.1.trans h2.1.symm))
  have hunion : W.val.curve.nodes = NL ∪ NR ∪ {qS} := by
    ext z; constructor
    · rintro ⟨x, y, hne, hx, hy⟩
      rcases hx' : D.isLeft (ConnectedComponents.mk x) with _ | _ <;>
        rcases hy' : D.isLeft (ConnectedComponents.mk y) with _ | _
      · exact Or.inl (Or.inr ⟨⟨z, x, hx', hx⟩,
          ⟨⟨x, hx'⟩, ⟨y, hy'⟩, fun h => hne (congrArg Subtype.val h), Subtype.ext hx, Subtype.ext hy⟩, rfl⟩)
      · have h := D.hcross y x hy' hx' (hy.trans hx.symm)
        exact Or.inr (Set.mem_singleton_iff.mpr (by rw [← hy, h.1]))
      · have h := D.hcross x y hx' hy' (hx.trans hy.symm)
        exact Or.inr (Set.mem_singleton_iff.mpr (by rw [← hx, h.1]))
      · exact Or.inl (Or.inl ⟨⟨z, x, hx', hx⟩,
          ⟨⟨x, hx'⟩, ⟨y, hy'⟩, fun h => hne (congrArg Subtype.val h), Subtype.ext hx, Subtype.ext hy⟩, rfl⟩)
    · rintro ((h | h) | rfl)
      · exact sideNodalCurve_nodes_subset D true h
      · exact sideNodalCurve_nodes_subset D false h
      · exact ⟨D.aL, D.aR, fun h => by
          have := D.haL; rw [h, D.haR] at this; exact Bool.false_ne_true this, rfl, D.hν_eq.symm⟩
  have hnodes_sum : W.val.curve.numNodes =
      (sideNodalCurve D true).numNodes + (sideNodalCurve D false).numNodes + 1 := by
    unfold NodalCurve.numNodes
    rw [hunion, Set.ncard_union_eq
        (Set.disjoint_singleton_right.mpr (by rintro (h | h); exact hqS_nL h; exact hqS_nR h))
        (hNL_fin.union hNR_fin) (Set.finite_singleton _),
      Set.ncard_union_eq hdisj hNL_fin hNR_fin, Set.ncard_singleton,
      Set.ncard_image_of_injective _ Subtype.val_injective,
      Set.ncard_image_of_injective _ Subtype.val_injective]
  have hcomp_sum : W.val.curve.numComponents =
      (sideNodalCurve D true).numComponents + (sideNodalCurve D false).numComponents := by
    unfold NodalCurve.numComponents
    rw [Nat.card_congr (sideComp_equiv D true), Nat.card_congr (sideComp_equiv D false)]
    have he : ConnectedComponents W.val.curve.N ≃
        {K // D.isLeft K = true} ⊕ {K // D.isLeft K = false} :=
      { toFun := fun K => if h : D.isLeft K = true then Sum.inl ⟨K, h⟩
          else Sum.inr ⟨K, Bool.eq_false_iff.mpr h⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun K => by by_cases h : D.isLeft K = true <;> simp [h]
        right_inv := by rintro (⟨K, h⟩ | ⟨K, h⟩) <;> simp [h] }
    rw [Nat.card_congr he, Nat.card_sum]
  have hW := genusZero_numComponents_eq W.val.genus_eq
  unfold NodalCurve.arithmeticGenus
  simp only [sideComponentGenus_zero, Nat.cast_zero, finsum_zero]
  cases b <;> omega

end Construction

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveSplit
end
