import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks.Energy
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.Collapse

/-!
# Stabilizing a marked curve by adding finitely many marks

If a marked curve has at most `M` unstable rational components, then it can be stabilized by
adding a fixed number of marks: put enough marks on each unstable rational component to bring
its number of special points to three, and then add arbitrary extra legal marks.
-/

noncomputable section
open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Impl.Full.GW.GromovSeparated
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks
open ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.Collapse

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks

variable {g m : ℕ} (A : MarkedCurve g m)

/-- A point of the normalization outside `bad A` is not a node. -/
theorem not_mem_nodes_of_not_mem_bad {z : A.curve.N} (hz : z ∉ bad A) :
    A.curve.ν z ∉ A.curve.nodes := by
  rintro ⟨a, b, hne, ha, hb⟩
  rcases A.curve.fibre_le_two z a b ha.symm hb.symm with hza | hzb | hab
  · exact hz (Or.inl ⟨b, fun h => hne (hza.symm.trans h), hb.symm⟩)
  · exact hz (Or.inl ⟨a, fun h => hne (hzb.symm.trans h).symm, ha.symm⟩)
  · exact hne hab

/-- Adding marks enlarges the special set: the same normalization and the old marks are
still present. -/
theorem specialOn_mono_addMarks {ℓ : ℕ} (y : Fin ℓ → A.curve.C)
    (hy : legalMarks A.curve.ν (Sum.elim A.mark y ∘ finSumFinEquiv.symm))
    (K : ConnectedComponents A.curve.N) :
    specialOn A K ⊆ specialOn (addMarks A ℓ y hy) K := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  rcases hx.2 with hb | ⟨i, hi⟩
  · exact Or.inl hb
  · right
    refine ⟨finSumFinEquiv (Sum.inl i), ?_⟩
    rw [addMarks_old]
    exact hi

/-- A curve which had no unstable rational component does not acquire one after adding marks. -/
theorem not_unstable_addMarks_of_not_unstable {ℓ : ℕ} (y : Fin ℓ → A.curve.C)
    (hy : legalMarks A.curve.ν (Sum.elim A.mark y ∘ finSumFinEquiv.symm))
    (K : ConnectedComponents A.curve.N)
    (hK : ¬ unstableRational A K) :
    ¬ unstableRational (addMarks A ℓ y hy) K := by
  intro h
  have hfinA := specialOn_finite A K
  have hfinB := specialOn_finite (addMarks A ℓ y hy) K
  apply hK
  refine ⟨h.1, hfinA, ?_⟩
  have hsub := specialOn_mono_addMarks A y hy K
  exact (Set.ncard_le_ncard hsub hfinB).trans h.2.2

/-- If the marked curve has at most `M` unstable rational components and `ℓ ≥ 3 M` is
positive, then it admits exactly `ℓ` extra legal marks making it stable. -/
theorem exists_stable_marks_of_card_le (M ℓ : ℕ)
    (hcard : (unstableFinset A).card ≤ M) (hℓ : 3 * M ≤ ℓ) (hℓpos : 0 < ℓ) :
    ∃ (y : Fin ℓ → A.curve.C)
      (hy : legalMarks A.curve.ν (Sum.elim A.mark y ∘ finSumFinEquiv.symm)),
      IsStable (markedRelation g (m + ℓ)) (addMarks A ℓ y hy) := by
  classical
  set S : Finset (ConnectedComponents A.curve.N) := unstableFinset A
  let r (K : ConnectedComponents A.curve.N) : ℕ := 3 - (specialOn A K).ncard
  have hr_le (K : ConnectedComponents A.curve.N) : r K ≤ 3 := Nat.sub_le 3 _
  have hTK_ex (K : ConnectedComponents A.curve.N) (hK : K ∈ S) :
      ∃ T : Finset A.curve.N, (T : Set A.curve.N) ⊆ E A K \ bad A ∧ T.card = r K := by
    have hinfE : (E A K).Infinite := by
      obtain ⟨x, hx⟩ := E_nonempty A K
      rw [E_eq_component A K hx]
      exact infinite_connectedComponent A.curve.N x
    have hinf : (E A K \ bad A).Infinite := hinfE.diff (finite_bad A)
    exact hinf.exists_subset_card_eq (r K)
  let TK (K : ConnectedComponents A.curve.N) : Finset A.curve.N :=
    if hK : K ∈ S then Classical.choose (hTK_ex K hK) else ∅
  have TK_sub (K : ConnectedComponents A.curve.N) (hK : K ∈ S) :
      (TK K : Set A.curve.N) ⊆ E A K \ bad A := by
    simp only [TK, dif_pos hK]
    exact (Classical.choose_spec (hTK_ex K hK)).1
  have TK_card (K : ConnectedComponents A.curve.N) (hK : K ∈ S) :
      (TK K).card = r K := by
    simp only [TK, dif_pos hK]
    exact (Classical.choose_spec (hTK_ex K hK)).2
  have hTK_disj : ∀ K ∈ S, ∀ K' ∈ S, K ≠ K' → Disjoint (TK K) (TK K') := by
    intro K hK K' hK' hne
    refine Finset.disjoint_left.mpr ?_
    intro z hz hz'
    apply Set.disjoint_left.mp (E_disjoint A hne) (TK_sub K hK hz).1
    exact (TK_sub K' hK' hz').1
  set NewPoints : Finset A.curve.N := S.biUnion TK
  have hNewCard : NewPoints.card = ∑ K ∈ S, r K := by
    calc NewPoints.card = (S.biUnion TK).card := rfl
      _ = ∑ u ∈ S, (TK u).card := Finset.card_biUnion hTK_disj
      _ = ∑ K ∈ S, r K := Finset.sum_congr rfl (fun K hK => TK_card K hK)
  have hNewCard_le : NewPoints.card ≤ 3 * M := by
    calc NewPoints.card = ∑ K ∈ S, r K := hNewCard
      _ ≤ ∑ _K ∈ S, 3 := Finset.sum_le_sum (fun K _ => hr_le K)
      _ = S.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 3 * S.card := by ring
      _ ≤ 3 * M := Nat.mul_le_mul_left 3 hcard
  have hNew_le : NewPoints.card ≤ ℓ := hNewCard_le.trans hℓ
  -- images in the curve
  set ImgNew : Finset A.curve.C := NewPoints.image A.curve.ν
  have hν_inj : Set.InjOn A.curve.ν (NewPoints : Set A.curve.N) := by
    intro a ha b hb hab
    by_contra hne
    have hamem : a ∈ NewPoints := ha
    obtain ⟨K, hK, hzK⟩ := Finset.mem_biUnion.mp hamem
    exact (TK_sub K hK hzK).2 (Or.inl ⟨b, hne, hab⟩)
  have hImgCard : ImgNew.card = NewPoints.card :=
    Finset.card_image_of_injOn hν_inj
  have hImg_not_node : ∀ y ∈ ImgNew, y ∉ A.curve.nodes := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨K, hK, hzK⟩ := Finset.mem_biUnion.mp hx
    exact not_mem_nodes_of_not_mem_bad A (TK_sub K hK hzK).2
  have hImg_not_mark : ∀ y ∈ ImgNew, y ∉ Set.range A.mark := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨K, hK, hzK⟩ := Finset.mem_biUnion.mp hx
    have hbad : x ∉ bad A := (TK_sub K hK hzK).2
    rintro ⟨i, hi⟩
    exact hbad (Or.inr ⟨i, hi⟩)
  -- padding with arbitrary points of the curve
  set pad : ℕ := ℓ - NewPoints.card
  have hpad_card : NewPoints.card + pad = ℓ := Nat.add_sub_of_le hNew_le
  set Forb : Set A.curve.C := (A.curve.nodes ∪ Set.range A.mark) ∪ (ImgNew : Set A.curve.C)
  have hForb_fin : Forb.Finite := by
    refine (A.curve.nodes_finite.union ?_).union ?_
    · exact Set.finite_range A.mark
    · exact ImgNew.finite_toSet
  have hCinf : (Set.univ : Set A.curve.C).Infinite := by
    haveI : Infinite A.curve.C := infinite_curve A.curve
    exact Set.infinite_univ
  have hpad_inf : (Set.univ \ Forb).Infinite := hCinf.diff hForb_fin
  obtain ⟨Pad, hPadsub, hPadcard⟩ := hpad_inf.exists_subset_card_eq pad
  set Z : Finset A.curve.C := ImgNew ∪ Pad
  have hZdisj : Disjoint ImgNew Pad := by
    refine Finset.disjoint_left.mpr ?_
    intro z hzImg hzPad
    exact (hPadsub hzPad).2 (Or.inr hzImg)
  have hZcard : Z.card = ℓ := by
    rw [show Z = ImgNew ∪ Pad from rfl, Finset.card_union_of_disjoint hZdisj,
      hPadcard, hImgCard, hpad_card]
  -- enumerate the marks
  let y : Fin ℓ → A.curve.C := fun j =>
    (Z.equivFin.symm (Fin.cast hZcard.symm j) : A.curve.C)
  have hy_mem (j : Fin ℓ) : y j ∈ Z := by
    exact (Z.equivFin.symm (Fin.cast hZcard.symm j)).2
  have hy_inj : Function.Injective y := by
    intro i j hij
    have hsymm : Z.equivFin.symm (Fin.cast hZcard.symm i) =
        Z.equivFin.symm (Fin.cast hZcard.symm j) := Subtype.ext hij
    exact Fin.cast_injective hZcard.symm (Z.equivFin.symm.injective hsymm)
  have hy_nodes : ∀ j, y j ∉ A.curve.nodes := by
    intro j
    rcases Finset.mem_union.mp (hy_mem j) with hImg | hPad
    · exact hImg_not_node _ hImg
    · intro hnode
      exact (hPadsub hPad).2 (Or.inl (Or.inl hnode))
  have hy_marks : ∀ i j, A.mark i ≠ y j := by
    intro i j hij
    rcases Finset.mem_union.mp (hy_mem j) with hImg | hPad
    · exact hImg_not_mark _ hImg ⟨i, hij⟩
    · exact (hPadsub hPad).2 (Or.inl (Or.inr ⟨i, hij⟩))
  have hy : legalMarks A.curve.ν (Sum.elim A.mark y ∘ finSumFinEquiv.symm) := by
    refine ⟨(A.legal.1.sum_elim hy_inj hy_marks).comp finSumFinEquiv.symm.injective, fun i => ?_⟩
    rintro ⟨a, b, hne, ha, hb⟩
    simp only [Function.comp_apply] at ha hb
    rcases h : finSumFinEquiv.symm i with i' | j
    · rw [h] at ha hb
      exact A.legal.2 i' ⟨a, b, hne, ha, hb⟩
    · rw [h] at ha hb
      exact hy_nodes j ⟨a, b, hne, ha, hb⟩
  set B : MarkedCurve g (m + ℓ) := addMarks A ℓ y hy
  -- every unstable component acquires three special points
  have hTK_special (K : ConnectedComponents A.curve.N) (hK : K ∈ S) :
      (TK K : Set A.curve.N) ⊆ specialOn B K := by
    intro x hxTK
    have hx' : x ∈ E A K \ bad A := TK_sub K hK hxTK
    refine ⟨hx'.1, Or.inr ?_⟩
    have hxNew : x ∈ NewPoints := Finset.mem_biUnion.mpr ⟨K, hK, hxTK⟩
    have hximg : A.curve.ν x ∈ ImgNew := Finset.mem_image.mpr ⟨x, hxNew, rfl⟩
    have hxZ : A.curve.ν x ∈ Z := Finset.mem_union_left _ hximg
    let j : Fin ℓ := Fin.cast hZcard (Z.equivFin ⟨A.curve.ν x, hxZ⟩)
    have hyj : y j = A.curve.ν x := by
      dsimp [y, j]
      exact congrArg (fun z : Z => (z : A.curve.C))
        (Z.equivFin.symm_apply_apply ⟨A.curve.ν x, hxZ⟩)
    refine ⟨finSumFinEquiv (Sum.inr j), ?_⟩
    rw [addMarks_new]
    exact hyj
  have hspecial_disj (K : ConnectedComponents A.curve.N) (hK : K ∈ S) :
      Disjoint (specialOn A K) (TK K : Set A.curve.N) := by
    rw [Set.disjoint_left]
    intro x hxOld hxTK
    exact (TK_sub K hK hxTK).2 (specialOn_subset_bad A K hxOld)
  have hncard3 (K : ConnectedComponents A.curve.N) (hK : K ∈ S) :
      3 ≤ (specialOn B K).ncard := by
    have hunst : unstableRational A K := (mem_unstableFinset A).mp hK
    have holdfin : (specialOn A K).Finite := specialOn_finite A K
    have hnewfin : (TK K : Set A.curve.N).Finite := (TK K).finite_toSet
    have hsubUnion : specialOn A K ∪ (TK K : Set A.curve.N) ⊆ specialOn B K :=
      Set.union_subset (specialOn_mono_addMarks A y hy K) (hTK_special K hK)
    have hfinB : (specialOn B K).Finite := specialOn_finite B K
    have hcardUnion : (specialOn A K ∪ (TK K : Set A.curve.N)).ncard =
        (specialOn A K).ncard + (TK K).card := by
      rw [Set.ncard_union_eq (hspecial_disj K hK) holdfin hnewfin,
        Set.ncard_coe_Finset]
    have hsum : (specialOn A K).ncard + (TK K).card = 3 := by
      rw [TK_card K hK]
      have hle2 := hunst.2.2
      unfold r at *
      omega
    calc 3 = (specialOn A K).ncard + (TK K).card := hsum.symm
      _ = (specialOn A K ∪ (TK K : Set A.curve.N)).ncard := hcardUnion.symm
      _ ≤ (specialOn B K).ncard := Set.ncard_le_ncard hsubUnion hfinB
  have hno : ∀ K, ¬ unstableRational B K := by
    intro K
    by_cases hK : K ∈ S
    · intro hB
      have := hncard3 K hK
      have hle := hB.2.2
      omega
    · exact not_unstable_addMarks_of_not_unstable A y hy K
        (fun h => hK ((mem_unstableFinset A).mpr h))
  have hmpos : 0 < m + ℓ := by omega
  exact ⟨y, hy, stable_of_noUnstable B hmpos hno⟩

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks
