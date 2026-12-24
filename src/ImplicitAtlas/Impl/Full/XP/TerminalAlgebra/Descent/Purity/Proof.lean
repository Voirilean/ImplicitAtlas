import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.LowestSheaf.Proof
import ImplicitAtlas.Impl.Full.HA.HomotopyDescent.Basic

/-!
# Strong vanishing of pure homotopy K-sheaves and the open-closed purity test

Pardon, Lemma A.5.3 and Lemma A.5.5. Both the global lower bound and the
upward induction glue local vanishing by the same Mayer–Vietoris argument.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits Set
namespace ImplicitAtlas.Full.HA
set_option maxHeartbeats 1000000
variable {R X : Type} [CommRing R] [TopologicalSpace X]

private theorem purity_boundary_at (C : ComplexOf R) (n p : ℤ) (hp : p=n-1)
    (z : C.cycles n) (h : C.homologyπ n z = 0) :
    ∃ t : C.X p, C.d p n t = C.iCycles n z := by
  subst p
  exact (DR.HomProduct.kernel_iff C n z).mp h

private theorem purity_res_comp_apply (F : KComplex R X) (n : ℤ) (A B C : KSet X)
    (h : B.1 ⊆ A.1) (g : C.1 ⊆ B.1) (z : (F.obj A).X n) :
    (F.res B C g).f n ((F.res A B h).f n z) = (F.res A C (g.trans h)).f n z := by
  have he := congrArg (fun u : F.obj A ⟶ F.obj C => u.f n) (F.res_comp A B C h g)
  exact congrArg (fun u : (F.obj A).X n ⟶ (F.obj C).X n => u z) he

/-- A class vanishing on both halves of a compact cover is zero when the
previous cohomology of the intersection vanishes. -/
private theorem purity_mv_kernel (F : KComplex R X) (hm : mvDescent F)
    (A B U I : KSet X) (hu : U.1 = A.1 ∪ B.1) (hi : I.1 = A.1 ∩ B.1)
    (ha : A.1 ⊆ U.1) (hb : B.1 ⊆ U.1) (ia : I.1 ⊆ A.1) (ib : I.1 ⊆ B.1)
    (i : ℤ) (hprev : Subsingleton ↥((F.obj I).homology (i-1)))
    (z : (F.obj U).homology i)
    (hzA : resH F i U A ha z = 0) (hzB : resH F i U B hb z = 0) :
    z = 0 := by
  obtain ⟨γ,hγ⟩ := class_surj_int (F.obj U) i z
  rw [← hγ,resH,map_class_int] at hzA hzB
  obtain ⟨a,ha'⟩ := purity_boundary_at (F.obj A) i (i-1) rfl _ hzA
  obtain ⟨b,hb'⟩ := purity_boundary_at (F.obj B) i (i-1) rfl _ hzB
  rw [map_cycle_int] at ha' hb'
  let c := (F.res A I ia).f (i-1) a - (F.res B I ib).f (i-1) b
  have hc : (F.obj I).d (i-1) (i-1+1) c = 0 := by
    have hn : i-1+1=i := by omega
    change (F.obj I).d (i-1) (i-1+1)
      ((F.res A I ia).f (i-1) a - (F.res B I ib).f (i-1) b) = 0
    generalize i-1+1 = j at hn ⊢
    subst j
    rw [map_sub,differential_map_int,differential_map_int,ha',hb',
      purity_res_comp_apply,purity_res_comp_apply,sub_self]
  obtain ⟨δ,hδ⟩ := DR.HomProduct.lift_exists (F.obj I) (i-1) c hc
  obtain ⟨t,ht⟩ := purity_boundary_at (F.obj I) (i-1) (i-2) (by omega) δ (hprev.elim _ _)
  have hd : (F.res A I ia).f (i-1) a - (F.res B I ib).f (i-1) b +
      (F.obj I).d (i-2) (i-1) (-t) = 0 := by
    rw [map_neg,ht,hδ]
    exact add_neg_cancel c
  obtain ⟨y,u,v,w,hy,_,_,_⟩ := hm A B U I hu hi ha hb ia ib i
    ((F.obj U).iCycles i γ) a b (-t) (cycle_closed_int _ _ _) ha'.symm hb'.symm hd
  rw [← hγ]
  exact (DR.HomProduct.kernel_iff (F.obj U) i γ).mpr ⟨y,hy⟩

variable [T2Space X] [LocallyCompactSpace X]

/-- A class on `L` that vanishes near every point is zero, provided the previous
cohomology vanishes on the small compacta used for the gluing. -/
private theorem purity_class_zero (F : KComplex R X) (hF : homK F) (i : ℤ) (L : KSet X)
    (z : (F.obj L).homology i)
    (hloc : ∀ x ∈ L.1, ∃ M : Set X, IsCompact M ∧ x ∈ interior M ∧
      (∀ C : KSet X, C.1 ⊆ L.1 → C.1 ⊆ M → Subsingleton ↥((F.obj C).homology (i-1))) ∧
      (∀ (C : KSet X) (h : C.1 ⊆ L.1), C.1 ⊆ M → resH F i L C h z = 0)) :
    z = 0 := by
  classical
  choose! M hMc hMx hprev hMz using hloc
  obtain ⟨t, ht, hcov⟩ := L.2.elim_nhds_subcover (fun x => interior (M x))
    (fun x hx => isOpen_interior.mem_nhds (hMx x hx))
  have key : ∀ s : Finset X, (∀ x ∈ s, x ∈ L.1) →
      ∃ (C : KSet X) (h : C.1 ⊆ L.1), C.1 = (⋃ x ∈ s, L.1 ∩ M x) ∧ resH F i L C h z = 0 := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro _
      refine ⟨⟨∅, isCompact_empty⟩, empty_subset _, by simp, ?_⟩
      have hz : IsZero ((F.obj ⟨∅,isCompact_empty⟩).homology i) :=
        (acyclicAt_iff_zero _ _).mp (hF.1 i)
      have he : (𝟙 ((F.obj ⟨∅,isCompact_empty⟩).homology i)) = 0 := hz.eq_of_src _ _
      exact congrArg (fun f : (F.obj ⟨∅,isCompact_empty⟩).homology i ⟶
        (F.obj ⟨∅,isCompact_empty⟩).homology i => f (resH F i L _ (empty_subset _) z)) he
    · intro y s _ ih hs
      obtain ⟨B, hB, hBeq, hBz⟩ := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
      have hyL : y ∈ L.1 := hs y (Finset.mem_insert_self y s)
      let A : KSet X := ⟨L.1 ∩ M y, L.2.inter_right (hMc y hyL).isClosed⟩
      let U : KSet X := ⟨A.1 ∪ B.1, A.2.union B.2⟩
      let I : KSet X := ⟨A.1 ∩ B.1, A.2.inter_right B.2.isClosed⟩
      have hU : U.1 ⊆ L.1 := union_subset inter_subset_left hB
      refine ⟨U, hU, ?_, ?_⟩
      · rw [Finset.set_biUnion_insert, ← hBeq]
      · refine purity_mv_kernel F hF.2.1 A B U I rfl rfl subset_union_left subset_union_right
          inter_subset_left inter_subset_right i
          (hprev y hyL I (inter_subset_left.trans inter_subset_left)
            (inter_subset_left.trans inter_subset_right)) _ ?_ ?_
        · rw [resH_comp_apply]
          exact hMz y hyL A _ inter_subset_right
        · rw [resH_comp_apply]
          exact hBz
  obtain ⟨C, hC, hCeq, hCz⟩ := key t ht
  have hCL : C = L := by
    apply Subtype.ext
    rw [hCeq]
    refine Subset.antisymm (iUnion₂_subset fun x _ => inter_subset_left) ?_
    intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (hcov hy)
    exact mem_iUnion₂.mpr ⟨x, hx, hy, interior_subset hyx⟩
  subst hCL
  rw [resH_id] at hCz
  exact hCz

/-- Stalk vanishing kills a class on a neighbourhood of the point (A.2.13). -/
private theorem purity_local_zero (F : KComplex R X) (hc : compactContinuity F) (i : ℤ)
    (L : KSet X) (x : X) (hx : x ∈ L.1)
    (hstalk : Subsingleton ↥((pointValue F x).homology i)) (z : (F.obj L).homology i) :
    ∃ M : Set X, IsCompact M ∧ x ∈ interior M ∧
      ∀ (C : KSet X) (h : C.1 ⊆ L.1), C.1 ⊆ M → resH F i L C h z = 0 := by
  let S : Set (KSet X) := {C | ∃ M : Set X, IsCompact M ∧ x ∈ interior M ∧ C.1 = L.1 ∩ M}
  have hLS : L ∈ S := by
    obtain ⟨M, hMc, hLM, _⟩ := exists_compact_between L.2 isOpen_univ (subset_univ L.1)
    exact ⟨M, hMc, hLM hx, (inter_eq_left.mpr (hLM.trans interior_subset)).symm⟩
  have hd : ∀ A ∈ S, ∀ B ∈ S, ∃ C ∈ S, C.1 ⊆ A.1 ∩ B.1 := by
    rintro A ⟨M, hMc, hM, hA⟩ B ⟨N, hNc, hN, hB⟩
    let C : KSet X := ⟨L.1 ∩ (M ∩ N), L.2.inter_right (hMc.inter_right hNc.isClosed).isClosed⟩
    refine ⟨C, ⟨M ∩ N, hMc.inter_right hNc.isClosed, ?_, rfl⟩, ?_⟩
    · rw [interior_inter]
      exact ⟨hM, hN⟩
    · rw [hA, hB]
      exact subset_inter (inter_subset_inter_right _ inter_subset_left)
        (inter_subset_inter_right _ inter_subset_right)
  have he : ({x} : Set X) = ⋂ C ∈ S, C.1 := by
    apply Subset.antisymm
    · intro y hy
      rw [mem_singleton_iff] at hy
      subst y
      apply mem_iInter₂.mpr
      rintro C ⟨M, _, hM, hC⟩
      rw [hC]
      exact ⟨hx, interior_subset hM⟩
    · intro y hy
      rw [mem_singleton_iff]
      by_contra hne
      obtain ⟨M, hMc, hM, hMy⟩ := exists_compact_between (isCompact_singleton (x := x))
        (isOpen_compl_singleton (x := y))
        (singleton_subset_iff.mpr (mem_compl_singleton_iff.mpr (Ne.symm hne)))
      let C : KSet X := ⟨L.1 ∩ M, L.2.inter_right hMc.isClosed⟩
      have hCS : C ∈ S := ⟨M, hMc, hM rfl, rfl⟩
      have hyC : y ∈ C.1 := mem_iInter₂.mp hy C hCS
      exact hMy hyC.2 rfl
  have H := filtered_intersection_proof F hc S ⟨L, hLS⟩ hd ⟨{x}, isCompact_singleton⟩ he i
  have hsub : ({x} : Set X) ⊆ L.1 := singleton_subset_iff.mpr hx
  have h0 : resH F i L ⟨{x}, isCompact_singleton⟩ hsub z = 0 := hstalk.elim _ _
  obtain ⟨C, ⟨M, hMc, hM, hCe⟩, hCL, hCz⟩ := H.2 L hLS hsub z h0
  refine ⟨M, hMc, hM, fun D hDL hDM => ?_⟩
  have hDC : D.1 ⊆ C.1 := by
    rw [hCe]
    exact subset_inter hDL hDM
  rw [← resH_comp_apply F i L C D hCL hDC z, hCz, map_zero]

/-- Lemma A.5.3(i). -/
theorem strongLower_of_pureK (F : KComplex R X) (hF : pureK F) : strongLower F := by
  intro K i hi
  obtain ⟨hK, hstalk, hweak⟩ := hF
  have hbound : ∃ N : ℤ, ∀ j ≤ N, ∀ L : KSet X, L.1 ⊆ K.1 →
      Subsingleton ↥((F.obj L).homology j) := by
    choose U N hUo hUx hUv using hweak
    have hC : ∀ x : X, ∃ C : Set X, IsCompact C ∧ x ∈ interior C ∧ C ⊆ U x := by
      intro x
      obtain ⟨C, hCc, hxC, hCU⟩ := exists_compact_between (isCompact_singleton (x := x)) (hUo x)
        (singleton_subset_iff.mpr (hUx x))
      exact ⟨C, hCc, hxC rfl, hCU⟩
    choose C hCc hCx hCU using hC
    obtain ⟨t, _, hcov⟩ := K.2.elim_nhds_subcover (fun x => interior (C x))
      (fun x _ => isOpen_interior.mem_nhds (hCx x))
    obtain ⟨n, hn⟩ : ∃ n : ℤ, ∀ x ∈ t, n ≤ N x := by
      obtain ⟨n, hn⟩ := (t.image N).bddBelow
      exact ⟨n, fun x hx => hn (Finset.mem_coe.mpr (Finset.mem_image_of_mem N hx))⟩
    refine ⟨n, fun j hj L hL => ?_⟩
    have hz : ∀ z : (F.obj L).homology j, z = 0 := by
      intro z
      refine purity_class_zero F hK j L z fun y hy => ?_
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (hcov (hL hy))
      have hv : ∀ k ≤ N x, ∀ D : KSet X, D.1 ⊆ C x → Subsingleton ↥((F.obj D).homology k) :=
        fun k hk D hD => hUv x D (hD.trans (hCU x)) k hk
      have hnx := hn x hx
      refine ⟨C x, hCc x, hyx, fun D _ hD => hv (j-1) (by omega) D hD, ?_⟩
      intro D h hD
      have := hv j (hj.trans hnx) D hD
      exact Subsingleton.elim _ _
    exact ⟨fun a b => (hz a).trans (hz b).symm⟩
  obtain ⟨N, hN⟩ := hbound
  have hup : ∀ n : ℕ, N + (n : ℤ) < 0 → ∀ L : KSet X, L.1 ⊆ K.1 →
      Subsingleton ↥((F.obj L).homology (N + (n : ℤ))) := by
    intro n
    induction n with
    | zero => exact fun _ L hL => hN _ (by simp) L hL
    | succ n ih =>
      intro hn L hL
      have hz : ∀ z : (F.obj L).homology (N + ((n+1 : ℕ) : ℤ)), z = 0 := by
        intro z
        refine purity_class_zero F hK _ L z fun x hx => ?_
        have hne : N + ((n+1 : ℕ) : ℤ) ≠ 0 := by omega
        obtain ⟨M, hMc, hMx, hMz⟩ :=
          purity_local_zero F hK.2.2 _ L x hx (hstalk x _ hne) z
        refine ⟨M, hMc, hMx, fun D hD _ => ?_, hMz⟩
        have e : N + ((n+1 : ℕ) : ℤ) - 1 = N + (n : ℤ) := by push_cast; omega
        rw [e]
        exact ih (by omega) D (hD.trans hL)
      exact ⟨fun a b => (hz a).trans (hz b).symm⟩
  by_cases h : i ≤ N
  · exact hN i h K (Subset.refl _)
  · have e : N + (((i - N).toNat : ℕ) : ℤ) = i := by omega
    have := hup (i - N).toNat (by omega) K (Subset.refl _)
    rwa [e] at this

/-- Lemma A.5.3. -/
theorem strongVanishing_proof (F : KComplex R X) : DescentStatement.strongVanishing F := by
  intro h
  have hs := strongLower_of_pureK F h
  exact ⟨hs, sheafH_zero_of_lowest F (lowest_sheaf_proof F 0) h.1 hs⟩

/-- Lemma A.5.5. -/
theorem openClosed_proof (F : KComplex R X) : DescentStatement.openClosed F := by
  intro hF U Z hU hZ hUZ hpU hpZ
  haveI : LocallyCompactSpace U := hU.locallyCompactSpace
  haveI : LocallyCompactSpace Z := hZ.locallyCompactSpace
  have hsU := strongLower_of_pureK (restrictK F U) hpU
  have hsZ := strongLower_of_pureK (restrictK F Z) hpZ
  have hsub : ∀ (S : Set X), strongLower (restrictK F S) → ∀ D : KSet X, D.1 ⊆ S →
      ∀ i : ℤ, i < 0 → Subsingleton ↥((F.obj D).homology i) := by
    intro S hs D hD i hi
    have he : Subtype.val '' (Subtype.val ⁻¹' D.1 : Set S) = D.1 := by
      rw [Subtype.image_preimage_coe]
      simpa using hD
    let D' : KSet S := ⟨Subtype.val ⁻¹' D.1, by
      rw [Subtype.isCompact_iff, he]
      exact D.2⟩
    have hD' : ambientK S D' = D := Subtype.ext he
    have h := hs D' i hi
    change Subsingleton ↥((F.obj (ambientK S D')).homology i) at h
    rwa [hD'] at h
  have hstrong : strongLower F := by
    intro K i hi
    have hz : ∀ z : (F.obj K).homology i, z = 0 := by
      intro z
      let KZ : KSet X := ⟨K.1 ∩ Z, K.2.inter_right hZ⟩
      let S : Set (KSet X) :=
        {C | ∃ M : Set X, IsCompact M ∧ KZ.1 ⊆ interior M ∧ C.1 = K.1 ∩ M}
      have hKS : K ∈ S := by
        obtain ⟨M, hMc, hKM, _⟩ := exists_compact_between K.2 isOpen_univ (subset_univ K.1)
        exact ⟨M, hMc, inter_subset_left.trans hKM,
          (inter_eq_left.mpr (hKM.trans interior_subset)).symm⟩
      have hd : ∀ A ∈ S, ∀ B ∈ S, ∃ C ∈ S, C.1 ⊆ A.1 ∩ B.1 := by
        rintro A ⟨M, hMc, hM, hA⟩ B ⟨N, hNc, hN, hB⟩
        let C : KSet X :=
          ⟨K.1 ∩ (M ∩ N), K.2.inter_right (hMc.inter_right hNc.isClosed).isClosed⟩
        refine ⟨C, ⟨M ∩ N, hMc.inter_right hNc.isClosed, ?_, rfl⟩, ?_⟩
        · rw [interior_inter]
          exact subset_inter hM hN
        · rw [hA, hB]
          exact subset_inter (inter_subset_inter_right _ inter_subset_left)
            (inter_subset_inter_right _ inter_subset_right)
      have he : KZ.1 = ⋂ C ∈ S, C.1 := by
        apply Subset.antisymm
        · intro y hy
          apply mem_iInter₂.mpr
          rintro C ⟨M, _, hM, hC⟩
          rw [hC]
          exact ⟨hy.1, interior_subset (hM hy)⟩
        · intro y hy
          have hyK : y ∈ K.1 := mem_iInter₂.mp hy K hKS
          refine ⟨hyK, ?_⟩
          by_contra hyZ
          have hout : KZ.1 ⊆ ({y} : Set X)ᶜ := by
            intro w hw
            exact mem_compl_singleton_iff.mpr fun e => hyZ (e ▸ hw.2)
          obtain ⟨M, hMc, hM, hMy⟩ := exists_compact_between KZ.2
            (isOpen_compl_singleton (x := y)) hout
          let C : KSet X := ⟨K.1 ∩ M, K.2.inter_right hMc.isClosed⟩
          have hCS : C ∈ S := ⟨M, hMc, hM, rfl⟩
          have hyC : y ∈ C.1 := mem_iInter₂.mp hy C hCS
          exact hMy hyC.2 rfl
      have H := filtered_intersection_proof F hF.2.2 S ⟨K, hKS⟩ hd KZ he i
      have hKZ : KZ.1 ⊆ K.1 := inter_subset_left
      have h0 : resH F i K KZ hKZ z = 0 :=
        (hsub Z hsZ KZ inter_subset_right i hi).elim _ _
      obtain ⟨C, ⟨M, _, hM, hCe⟩, hCK, hCz⟩ := H.2 K hKS hKZ z h0
      let D : KSet X :=
        ⟨K.1 ∩ (interior M)ᶜ, K.2.inter_right isOpen_interior.isClosed_compl⟩
      have hDU : D.1 ⊆ U := by
        intro y hy
        have hy' : y ∈ U ∪ Z := by
          rw [hUZ]
          exact mem_univ y
        rcases hy' with h | h
        · exact h
        · exact absurd (hM ⟨hy.1, h⟩) hy.2
      have hKC : K.1 = C.1 ∪ D.1 := by
        rw [hCe]
        apply Subset.antisymm
        · intro y hy
          by_cases h : y ∈ interior M
          · exact Or.inl ⟨hy, interior_subset h⟩
          · exact Or.inr ⟨hy, h⟩
        · exact union_subset inter_subset_left inter_subset_left
      let I : KSet X := ⟨C.1 ∩ D.1, C.2.inter_right D.2.isClosed⟩
      have hDK : D.1 ⊆ K.1 := inter_subset_left
      refine purity_mv_kernel F hF.2.1 C D K I hKC rfl hCK hDK inter_subset_left
        inter_subset_right i
        (hsub U hsU I (inter_subset_right.trans hDU) (i-1) (by omega)) z hCz ?_
      exact (hsub U hsU D hDU i hi).elim _ _
    exact ⟨fun a b => (hz a).trans (hz b).symm⟩
  refine ⟨hF, ?_, strongLower_weakLower F hstrong⟩
  intro x i hi
  have hx : x ∈ U ∪ Z := by
    rw [hUZ]
    exact mem_univ x
  rcases hx with hx | hx
  · exact Eq.mp (congrArg (fun C : ComplexOf R => Subsingleton ↥(C.homology i))
      (restrictK_pointValue F U ⟨x, hx⟩)) (hpU.2.1 ⟨x, hx⟩ i hi)
  · exact Eq.mp (congrArg (fun C : ComplexOf R => Subsingleton ↥(C.homology i))
      (restrictK_pointValue F Z ⟨x, hx⟩)) (hpZ.2.1 ⟨x, hx⟩ i hi)

end ImplicitAtlas.Full.HA

namespace ImplicitAtlas.Full.XP
open HA

/-- Pardon A.5.3 and A.5.5. -/
theorem purity_proved :
    ∀ {R X : Type} [CommRing R] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X],
    (∀ F : KComplex R X, DescentStatement.strongVanishing F) ∧
    (∀ F : KComplex R X, DescentStatement.openClosed F) :=
  ⟨strongVanishing_proof, openClosed_proof⟩

end ImplicitAtlas.Full.XP
end
