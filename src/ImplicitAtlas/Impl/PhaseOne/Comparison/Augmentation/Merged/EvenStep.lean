import ImplicitAtlas.Specs.CechAugmentationLimit
import ImplicitAtlas.Impl.PhaseOne.Comparison.Augmentation.Merged.Defs
import ImplicitAtlas.Impl.PhaseOne.Comparison.Augmentation.Merged.FilStable
import ImplicitAtlas.Impl.PhaseOne.Comparison.Augmentation.Merged.EvenStep.Aux

/-!
# Even levels of the filtered cone: the identity pieces

Pardon, arXiv:1309.2370, Proposition A.4.14 (p. 122), inductive step.  At an even level `k = 2m`
the simplices of level exactly `k` are, on the coarse side, the simplices `S ⊆ {1,…,n}` of size `m`
and, on the fine side, their lifts `S.image Fin.succ ⊆ {2,…,n+1}`; the refinement map is the
identity on these components (the overlaps coincide as compact sets).  The primitive of a cone
cocycle `(z, x)` is therefore `(y, 0)` with `y` the transport of `x`.
-/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.PhaseOne

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- Level-`k` components of `d y - z` vanish (`k` even). -/
theorem evenStep_coarse (F : KPresheaf X) {n : ℕ} (D : CompactCover X (n + 2)) (k : ℕ)
    (hk : Even k) (a : ℤ) (z : (cechTotal (mergedCover D) F).X (a + 1)) (x : (cechTotal D F).X a)
    (hx : x ∈ fineFil F D k a)
    (hdx : (cechTotal D F).d a (a + 1) x =
      (cechRefine (mergedCover D) D (mergeFun n) (mergedCover_refines D) F).f (a + 1) z)
    (p : ℕ) (S : {S : Finset (Fin (n + 1)) // S.card = p + 1}) (hS : coarseLevel S.1 = k) :
    (((cechTotal (mergedCover D) F).d a (a + 1) (evenY F D a x) - z :
      (cechTotal (mergedCover D) F).X (a + 1)) : CechGraded (mergedCover D) F (a + 1)) p S = 0 := by
  have h0S := even_coarse_no_zero S.1 k hk hS
  have hy := evenY_mem F D k a x hx
  have hk2 : k = 2 * (p + 1) := by rw [← hS, even_coarseLevel_eq _ h0S, S.2]
  have hTc : (S.1.image Fin.succ).card = p + 1 := by rw [even_card_lift, S.2]
  have hTge := even_lift_ge S.1 h0S
  -- the vertical formula for `d y`
  have hdy : (((cechTotal (mergedCover D) F).d a (a + 1) (evenY F D a x) :
      (cechTotal (mergedCover D) F).X (a + 1)) : CechGraded (mergedCover D) F (a + 1)) p S =
      ((-1 : ℚ) ^ p) • (F.obj ((mergedCover D).overlap S.1)).d (a - (p : ℤ)) (a + 1 - (p : ℤ))
        ((evenY F D a x : CechGraded (mergedCover D) F a) p S) := by
    rw [filStable_cechTotal_d_apply]
    refine even_cechD_vertical (mergedCover D) F a _ coarseLevel k (mem_coarseFil.1 hy) p S ?_
    intro b hb
    rw [even_coarseLevel_eq (S.1.erase b) (fun h => h0S (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hb, S.2]
    omega
  -- the vertical formula for `d x` at the lifted simplex
  have hdxT : (((cechTotal D F).d a (a + 1) x : (cechTotal D F).X (a + 1)) :
      CechGraded D F (a + 1)) p ⟨S.1.image Fin.succ, hTc⟩ =
      ((-1 : ℚ) ^ p) • (F.obj (D.overlap (S.1.image Fin.succ))).d (a - (p : ℤ)) (a + 1 - (p : ℤ))
        ((x : CechGraded D F a) p ⟨S.1.image Fin.succ, hTc⟩) := by
    rw [filStable_cechTotal_d_apply]
    refine even_cechD_vertical D F a _ fineLevel k (mem_fineFil.1 hx) p ⟨S.1.image Fin.succ, hTc⟩ ?_
    intro b hb
    have hge : ∀ j ∈ (S.1.image Fin.succ).erase b, 2 ≤ j.val :=
      fun j hj => hTge j (Finset.mem_of_mem_erase hj)
    show fineLevel ((S.1.image Fin.succ).erase b) < k
    rw [even_fineLevel_eq _ hge, Finset.card_erase_of_mem hb, hTc]
    omega
  -- the refinement component at the lifted simplex
  have e : ((S.1.image Fin.succ).image (mergeFun n)).card = p + 1 := by
    rw [even_image_lift, S.2]
  have hR := cechRefine_apply (mergedCover D) D (mergeFun n) (mergedCover_refines D) F (a + 1)
    (z : CechGraded (mergedCover D) F (a + 1)) p ⟨S.1.image Fin.succ, hTc⟩
  rw [dif_pos e, even_refineSign_mergeFun, one_smul] at hR
  have hcomp := congrArg (fun u : (cechTotal D F).X (a + 1) =>
    (u : CechGraded D F (a + 1)) p ⟨S.1.image Fin.succ, hTc⟩) hdx
  simp only at hcomp
  rw [hdxT] at hcomp
  -- assemble
  show (((cechTotal (mergedCover D) F).d a (a + 1) (evenY F D a x) :
      (cechTotal (mergedCover D) F).X (a + 1)) : CechGraded (mergedCover D) F (a + 1)) p S -
    (z : CechGraded (mergedCover D) F (a + 1)) p S = 0
  rw [hdy, evenY_apply F D a x p S h0S, CechRefineAux.res_comm, ← map_smul]
  have hh : ((-1 : ℚ) ^ p) • (F.obj (D.overlap (S.1.image Fin.succ))).d (a - (p : ℤ)) (a + 1 - (p : ℤ))
        ((x : CechGraded D F a) p ⟨S.1.image Fin.succ, hTc⟩) =
      (F.res _ _ ((mergedCover D).refinement_subset D (mergeFun n) (mergedCover_refines D)
          (S.1.image Fin.succ))).f (a + 1 - (p : ℤ))
        ((z : CechGraded (mergedCover D) F (a + 1)) p
          ⟨(S.1.image Fin.succ).image (mergeFun n), e⟩) := hcomp.trans hR
  rw [hh]
  rw [even_core_B F D (a + 1 - (p : ℤ)) S ((S.1.image Fin.succ).image (mergeFun n)) e
    (even_image_lift S.1) (S.1.image Fin.succ) _ _ ((z : CechGraded (mergedCover D) F (a + 1)) p)]
  exact sub_self _


/-- At a fine simplex of level exactly `k` (`k` even) the refinement of `y` is `x`. -/
theorem evenStep_fine (F : KPresheaf X) {n : ℕ} (D : CompactCover X (n + 2)) (k : ℕ)
    (hk : Even k) (a : ℤ) (x : (cechTotal D F).X a)
    (p : ℕ) (T : {T : Finset (Fin (n + 2)) // T.card = p + 1}) (hT : fineLevel T.1 = k) :
    (((cechRefine (mergedCover D) D (mergeFun n) (mergedCover_refines D) F).f a (evenY F D a x) :
      (cechTotal D F).X a) : CechGraded D F a) p T = (x : CechGraded D F a) p T := by
  have hTge := even_fine_ge T.1 k hk hT
  have e : (T.1.image (mergeFun n)).card = p + 1 := by
    rw [← even_card_lift, even_lift_image T.1 hTge, T.2]
  have h0 : (0 : Fin (n + 1)) ∉ T.1.image (mergeFun n) := by
    intro h0
    have hmem : (0 : Fin (n + 1)).succ ∈ (T.1.image (mergeFun n)).image Fin.succ :=
      Finset.mem_image_of_mem _ h0
    rw [even_lift_image T.1 hTge] at hmem
    have := hTge _ hmem
    simp at this
  have hR := cechRefine_apply (mergedCover D) D (mergeFun n) (mergedCover_refines D) F a
    (evenY F D a x : CechGraded (mergedCover D) F a) p T
  rw [dif_pos e, even_refineSign_mergeFun, one_smul] at hR
  refine hR.trans ?_
  rw [evenY_apply F D a x p ⟨T.1.image (mergeFun n), e⟩ h0]
  exact even_core_A F D (a - (p : ℤ)) T ((T.1.image (mergeFun n)).image Fin.succ) _
    (even_lift_image T.1 hTge) (T.1.image (mergeFun n)) _ _ ((x : CechGraded D F a) p)

/-- The graded step of the filtered cone at an even level `k`: the identity pieces. -/
theorem gradedStep_even (F : KPresheaf X) {n : ℕ} (D : CompactCover X (n + 2)) (k : ℕ)
    (hk : Even k) : GradedStep F D k := by
  intro a z x hz hx _hdz hdx
  refine ⟨evenY F D a x, 0, ?_, ?_⟩
  · have hy := evenY_mem F D k a x hx
    have h0 : (cechTotal (mergedCover D) F).d a (a + 1) (evenY F D a x) - z ∈
        coarseFil F D k (a + 1) :=
      Submodule.sub_mem _ (cechD_mem_coarseFil F D k a _ hy) hz
    refine mem_coarseFil.2 (fun p S hS => ?_)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hS with hlt | heq
    · exact mem_coarseFil.1 h0 p S hlt
    · exact evenStep_coarse F D k hk a z x hx hdx p S heq
  · rw [map_zero, add_zero]
    have hy := evenY_mem F D k a x hx
    have h0 : (cechRefine (mergedCover D) D (mergeFun n) (mergedCover_refines D) F).f a
        (evenY F D a x) - x ∈ fineFil F D k a :=
      Submodule.sub_mem _ (refine_mem_fineFil F D k a _ hy) hx
    refine mem_fineFil.2 (fun p T hT => ?_)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hT with hlt | heq
    · exact mem_fineFil.1 h0 p T hlt
    · show (((cechRefine (mergedCover D) D (mergeFun n) (mergedCover_refines D) F).f a
        (evenY F D a x) : (cechTotal D F).X a) : CechGraded D F a) p T -
        (x : CechGraded D F a) p T = 0
      rw [evenStep_fine F D k hk a x p T heq]
      exact sub_self _

end ImplicitAtlas.PhaseOne
end
