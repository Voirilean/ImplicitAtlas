import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.PartitionTuplePatches

open TopologicalSpace
open ImplicitAtlas.Full.HA

noncomputable section

namespace ImplicitAtlas.Full.XP.SheafImages

variable {R X : Type} [CommRing R] [TopologicalSpace X]

/-- Any open sheaf has a unique section over the empty open set, by applying the sheaf axiom
to the empty covering. -/
private theorem openSheaf_subsingleton_bot (F : OpenModule R X) (hF : OpenSheafCondition F) :
    Subsingleton (F.obj ⊥) := by
  have hbot : (⨆ e : Empty, (Empty.elim e : Opens X)) = ⊥ :=
    le_antisymm (iSup_le fun e => e.elim) bot_le
  obtain ⟨_, _, huniq⟩ := hF Empty Empty.elim (fun e => e.elim) (fun e => e.elim)
  rw [← hbot]
  exact ⟨fun x y => (huniq x fun e => e.elim).trans (huniq y fun e => e.elim).symm⟩

/-- Unique gluing of compatible sections over a family of opens whose supremum equals `W`. -/
private theorem openSheaf_unique_glue_eq (F : OpenModule R X) (hF : OpenSheafCondition F)
    {A : Type} (U : A → Opens X) (W : Opens X) (hW : (⨆ a, U a) = W)
    (s : ∀ a, F.obj (U a))
    (hs : ∀ a b, F.res (U a) (U a ⊓ U b) inf_le_left (s a) =
      F.res (U b) (U a ⊓ U b) inf_le_right (s b)) :
    ∃! t : F.obj W, ∀ (a : A) (h : U a ≤ W), F.res W (U a) h t = s a := by
  subst hW
  obtain ⟨t, ht, huniq⟩ := hF A U s hs
  exact ⟨t, fun a _ => ht a, fun t' ht' => huniq t' (fun a => ht' a (le_iSup U a))⟩

/-- Given a finite disjoint refinement `r : W → V` and an arbitrary family of sections on the
tuple intersections of `W`, for each tuple `t` of `V` there is a unique section on `cechPatch V t`
whose restriction to every lifted tuple intersection `cechPatch W u` equals `d u`. -/
theorem finiteFiber_tuple_glue (F : OpenModule R X) (hF : OpenSheafCondition F)
    {V W : OpenCechCover X} (r : CoverRefinement V W)
    (hr : IsFiniteCechPartition r) {n : ℕ} (t : Fin n → V.ι)
    (d : ∀ u : Fin n → W.ι, F.obj (cechPatch W u)) :
    ∃! s : F.obj (cechPatch V t),
      ∀ (u : {u : Fin n → W.ι // r.toFun ∘ u = t})
        (h : cechPatch W u.val ≤ cechPatch V t),
        F.res (cechPatch V t) (cechPatch W u.val) h s = d u.val := by
  classical
  obtain ⟨hcov, hdisj⟩ := finiteFiber_tuple_patches r hr t
  have hbotSub : Subsingleton (F.obj ⊥) := openSheaf_subsingleton_bot F hF
  refine openSheaf_unique_glue_eq F hF
    (fun u : {u : Fin n → W.ι // r.toFun ∘ u = t} => cechPatch W u.val)
    (cechPatch V t) hcov (fun u => d u.val) ?_
  intro u v
  by_cases huv : u = v
  · subst huv
    rfl
  · have hbot : cechPatch W u.val ⊓ cechPatch W v.val = ⊥ := hdisj u v huv
    have hsub : Subsingleton (F.obj (cechPatch W u.val ⊓ cechPatch W v.val)) := by
      rw [hbot]
      exact hbotSub
    exact hsub.elim _ _

end ImplicitAtlas.Full.XP.SheafImages
