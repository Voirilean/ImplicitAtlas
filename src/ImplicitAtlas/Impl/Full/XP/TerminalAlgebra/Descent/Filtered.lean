import ImplicitAtlas.Impl.Full.HA.HomotopyDescent.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SignsAndCones.Proof

noncomputable section
open CategoryTheory Set
open scoped Topology
namespace ImplicitAtlas.Full.HA
set_option maxHeartbeats 1000000

variable {R X : Type} [CommRing R] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

/-- A.2.13: a shrinking family of compact subsets with intersection K
is cofinal among its open neighborhoods. -/
theorem filtered_compact_cofinal (S : Set (KSet X)) (hne : S.Nonempty)
    (hd : ∀ A ∈ S, ∀ B ∈ S, ∃ C ∈ S, C.1 ⊆ A.1 ∩ B.1)
    (K : KSet X) (hK : K.1 = ⋂ L ∈ S, L.1) (V : Set X) (ho : IsOpen V)
    (hV : K.1 ⊆ V) : ∃ L ∈ S, L.1 ⊆ V := by
  letI : Nonempty S := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  let family : S → Set X := fun L => L.val.val
  have hdir : Directed (· ⊇ ·) family := by
    intro a b
    obtain ⟨c,hc,hsub⟩ := hd a.val a.property b.val b.property
    exact ⟨⟨c,hc⟩, hsub.trans inter_subset_left,hsub.trans inter_subset_right⟩
  have hmem : ∀ x ∈ ⋂ j, family j, V ∈ 𝓝 x := by
    intro x hx
    apply ho.mem_nhds
    apply hV
    rw [hK]
    exact mem_iInter₂.mpr fun L hL => mem_iInter.mp hx ⟨L,hL⟩
  obtain ⟨j,hj⟩ := exists_subset_nhds_of_isCompact' hdir
    (fun j => j.val.property) (fun j => j.val.property.isClosed) hmem
  exact ⟨j.val,j.property,hj⟩

theorem intersection_subset_family (S : Set (KSet X)) (K : KSet X)
    (hK : K.1 = ⋂ L ∈ S, L.1) {L : KSet X} (hL : L ∈ S) : K.1 ⊆ L.1 := by
  rw [hK]
  exact biInter_subset_of_mem hL

theorem resH_comp_apply (F : KComplex R X) (i : ℤ) (A B C : KSet X)
    (h : B.1 ⊆ A.1) (g : C.1 ⊆ B.1) (z : (F.obj A).homology i) :
    resH F i B C g (resH F i A B h z) = resH F i A C (g.trans h) z :=
  congrArg (fun f : (F.obj A).homology i ⟶ (F.obj C).homology i => f z)
    (resH_comp F i A B C h g)

/-- The actual cohomology comparison for a filtered compact intersection.
Both surjectivity and the zero-kernel condition follow from compact
continuity at K and at the original member containing the class. -/
theorem filtered_intersection_proof (F : KComplex R X) : DescentStatement.filteredIntersection F := by
  intro hcont S hne hd K hK i
  have hsub : ∀ L ∈ S, K.1 ⊆ L.1 := fun L hL => intersection_subset_family S K hK hL
  refine ⟨?_,?_⟩
  · intro a
    obtain ⟨L,hL,hKL,b,hb⟩ := (hcont K i).1 a
    obtain ⟨M,hM,hML⟩ := filtered_compact_cofinal S hne hd K hK
      (interior L.1) isOpen_interior hL
    refine ⟨M,hM,hsub M hM,resH F i L M (hML.trans interior_subset) b,?_⟩
    rw [resH_comp_apply]
    exact hb
  · intro L hL hKL b hb
    obtain ⟨N,hN,hLN,c,hc⟩ := (hcont L i).1 b
    have hKN : K.1 ⊆ interior N.1 := hKL.trans hN
    have hzero : resH F i N K (hKN.trans interior_subset) c = 0 := by
      rw [← resH_comp_apply F i N L K hLN hKL c,hc,hb]
    obtain ⟨T,hT,hTN,ht⟩ := (hcont K i).2 N hKN (hKN.trans interior_subset) c hzero
    obtain ⟨M,hM,hMT⟩ := filtered_compact_cofinal S hne hd K hK
      (interior T.1) isOpen_interior hT
    obtain ⟨P,hP,hPLM⟩ := hd L hL M hM
    have hPL : P.1 ⊆ L.1 := hPLM.trans inter_subset_left
    have hPT : P.1 ⊆ T.1 := hPLM.trans (inter_subset_right.trans (hMT.trans interior_subset))
    refine ⟨P,hP,hPL,?_⟩
    rw [← hc,resH_comp_apply,← resH_comp_apply F i N T P hTN hPT c,ht,map_zero]

end ImplicitAtlas.Full.HA
end
