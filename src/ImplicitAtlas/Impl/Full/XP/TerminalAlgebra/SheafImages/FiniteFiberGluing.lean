import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.PartitionTupleSections

/-!
# Alternating Čech cochains on a finite disjoint partition (Pardon A.4.8)

For a refinement splitting each open into finitely many disjoint opens, pulling back alternating
Čech cochains of a sheaf is bijective.  Sections supported in a compact set again form a sheaf.
-/

open CategoryTheory TopologicalSpace Opposite
open ImplicitAtlas.Full.HA

noncomputable section

namespace ImplicitAtlas.Full.XP.SheafImages

variable {R X : Type} [CommRing R] [TopologicalSpace X]

private theorem subsingleton_bot (F : OpenModule R X) (hF : OpenSheafCondition F) :
    Subsingleton (F.obj ⊥) := by
  have hbot : (⨆ e : Empty, (Empty.elim e : Opens X)) = ⊥ :=
    le_antisymm (iSup_le fun e => e.elim) bot_le
  obtain ⟨_, _, huniq⟩ := hF Empty Empty.elim (fun e => e.elim) (fun e => e.elim)
  rw [← hbot]
  exact ⟨fun x y => (huniq x fun e => e.elim).trans (huniq y fun e => e.elim).symm⟩

private theorem eq_zero_of_eq_bot (F : OpenModule R X) (hF : OpenSheafCondition F) {U : Opens X}
    (h : U = ⊥) (x : F.obj U) : x = 0 := by
  subst h
  have := subsingleton_bot F hF
  exact Subsingleton.elim _ _

private theorem lifted_le {V W : OpenCechCover X} (r : CoverRefinement V W) {n : ℕ}
    {t : Fin n → V.ι} {u : Fin n → W.ι} (hu : r.toFun ∘ u = t) :
    cechPatch W u ≤ cechPatch V t := by
  subst hu
  exact cechPatch_refine r u

private theorem cechMap_apply (F : OpenModule R X) {V W : OpenCechCover X}
    (r : CoverRefinement V W) (p : ℕ) (c : CechCochains F V p) (u : Fin (p+1) → W.ι) :
    cechMap (𝟙 F.diagram) r p c u =
      F.res (cechPatch V (r.toFun ∘ u)) (cechPatch W u) (cechPatch_refine r u)
        (c (r.toFun ∘ u)) := rfl

private theorem res_cochain (F : OpenModule R X) {V W : OpenCechCover X}
    (r : CoverRefinement V W) (p : ℕ) (c : CechCochains F V p) (t : Fin (p+1) → V.ι)
    (u : Fin (p+1) → W.ι) (hu : r.toFun ∘ u = t) (h : cechPatch W u ≤ cechPatch V t) :
    F.res (cechPatch V t) (cechPatch W u) h (c t) = cechMap (𝟙 F.diagram) r p c u := by
  subst hu
  rfl

/-- Sections on an intersection of the coarse cover are determined on the lifted tuples. -/
private theorem tuple_ext (F : OpenModule R X) (hF : OpenSheafCondition F)
    {V W : OpenCechCover X} (r : CoverRefinement V W) (hr : IsFiniteCechPartition r) {n : ℕ}
    (t : Fin n → V.ι) (s s' : F.obj (cechPatch V t))
    (H : ∀ u : Fin n → W.ι, r.toFun ∘ u = t → ∀ h : cechPatch W u ≤ cechPatch V t,
      F.res _ _ h s = F.res _ _ h s') : s = s' := by
  classical
  obtain ⟨_, _, huniq⟩ := finiteFiber_tuple_glue F hF r hr t
    (fun u => if h : cechPatch W u ≤ cechPatch V t then F.res _ _ h s else 0)
  refine (huniq s fun u h => ?_).trans (huniq s' fun u h => ?_).symm
  · rw [dif_pos h]
  · rw [dif_pos h]
    exact (H u.val u.property h).symm

theorem finiteFiber_partition_alt : ∀ (F : OpenModule R X) (_ : OpenSheafCondition F)
    {V W : OpenCechCover X} (r : CoverRefinement V W) (_ : IsFiniteCechPartition r) (p : ℕ),
    (∀ c ∈ cechAlt F V p, cechMap (𝟙 F.diagram) r p c ∈ cechAlt F W p) ∧
    (∀ c d : CechCochains F V p, cechMap (𝟙 F.diagram) r p c =
      cechMap (𝟙 F.diagram) r p d → c = d) ∧
    ∀ d ∈ cechAlt F W p, ∃ c ∈ cechAlt F V p, cechMap (𝟙 F.diagram) r p c = d := by
  intro F hF V W r hr p
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    refine ⟨fun u hu => ?_, fun σ u => ?_⟩
    · have h0 : c (r.toFun ∘ u) = 0 := hc.1 _ fun h => hu h.of_comp
      rw [cechMap_apply, h0]
      exact map_zero (F.res _ _ _).hom
    · have h := congrArg (F.res (cechPatch V (r.toFun ∘ u)) (cechPatch W u)
        (cechPatch_refine r u)).hom (hc.2 σ (r.toFun ∘ u))
      rw [map_zsmul] at h
      change F.res _ _ _ (F.res _ _ _ (c ((r.toFun ∘ u) ∘ σ))) = _ at h
      rw [F.res_res_apply] at h
      rw [cechMap_apply, cechMap_apply]
      change F.res _ _ _ (F.res _ _ _ (c (r.toFun ∘ (u ∘ σ)))) = _
      rw [F.res_res_apply]
      exact h
  · intro c d hcd
    funext t
    refine tuple_ext F hF r hr t _ _ fun u hu h => ?_
    rw [res_cochain F r p c t u hu h, res_cochain F r p d t u hu h, hcd]
  · intro d hd
    choose c hc using fun t : Fin (p+1) → V.ι =>
      (finiteFiber_tuple_glue F hF r hr t d).exists
    have glued : ∀ (t : Fin (p+1) → V.ι) (u : Fin (p+1) → W.ι) (_ : r.toFun ∘ u = t)
        (h : cechPatch W u ≤ cechPatch V t), F.res _ _ h (c t) = d u :=
      fun t u hu h => hc t ⟨u, hu⟩ h
    refine ⟨c, ⟨fun t ht => ?_, fun σ t => ?_⟩, ?_⟩
    · refine tuple_ext F hF r hr t _ _ fun u hu h => ?_
      rw [glued t u hu h]
      refine Eq.trans ?_ (map_zero (F.res _ _ h).hom).symm
      by_cases huinj : Function.Injective u
      · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 ht
        have hfib : r.toFun (u i) = r.toFun (u j) :=
          (congrFun hu i).trans (hij.trans (congrFun hu j).symm)
        refine eq_zero_of_eq_bot F hF (le_antisymm (fun x hx => ?_) bot_le) _
        exact (Set.disjoint_left.mp (hr.disjoint (fun e => hne (huinj e)) hfib)
          (hx i) (hx j)).elim
      · exact hd.1 u huinj
    · refine tuple_ext F hF r hr t _ _ fun u hu h => ?_
      have hu' : r.toFun ∘ (u ∘ σ) = t ∘ σ := by rw [← hu]; rfl
      have h1 := glued (t ∘ σ) (u ∘ σ) hu' (lifted_le r hu')
      have h2 := hd.2 σ u
      rw [← h1, F.res_res_apply] at h2
      rw [map_zsmul, glued t u hu h]
      change F.res _ _ _ (F.res _ _ _ (c (t ∘ σ))) = _
      rw [F.res_res_apply]
      exact h2
    · funext u
      rw [cechMap_apply]
      exact glued _ u rfl _

theorem finiteFiber_supported_sheaf [T2Space X] : ∀ (F : OpenModule R X)
    (_ : OpenSheafCondition F) (K : KSet X), OpenSheafCondition (supportedModule F K) := by
  intro F hF K A U s hs
  obtain ⟨t, ht, huniq⟩ := hF A U (fun a => (s a).val)
    (fun a b => congrArg Subtype.val (hs a b))
  have hmem : t ∈ supportedSections F (⨆ a, U a) K := by
    have hcov : (⨆ a, removeCompact (U a) K) = removeCompact (⨆ a, U a) K := by
      refine le_antisymm (iSup_le fun a => removeCompact_mono (le_iSup U a) K) fun x hx => ?_
      obtain ⟨a, ha⟩ := Opens.mem_iSup.1 hx.1
      exact Opens.mem_iSup.2 ⟨a, ha, hx.2⟩
    obtain ⟨_, _, hu0⟩ := hF A (fun a => removeCompact (U a) K) (fun _ => 0)
      (fun a b => by rw [map_zero, map_zero])
    have key : ∀ y : F.obj (removeCompact (⨆ a, U a) K),
        (∀ a, F.res _ _ (removeCompact_mono (le_iSup U a) K) y = 0) → y = 0 := by
      intro y hy
      have gen : ∀ (Z : Opens X) (e : (⨆ a, removeCompact (U a) K) = Z) (z : F.obj Z)
          (le : ∀ a, removeCompact (U a) K ≤ Z),
          (∀ a, F.res Z _ (le a) z = 0) → z = 0 := by
        intro Z e z le hz
        subst e
        exact (hu0 z hz).trans (hu0 0 fun a => map_zero (F.res _ _ _).hom).symm
      exact gen _ hcov y _ hy
    change F.res (⨆ a, U a) (removeCompact (⨆ a, U a) K) (removeCompact_le _ K) t = 0
    refine key _ fun a => ?_
    rw [F.res_res_apply,
      ← F.res_res_apply (le_iSup U a) (removeCompact_le (U a) K) t, ht a]
    exact (s a).property
  refine ⟨⟨t, hmem⟩, fun a => Subtype.ext (ht a), fun t' ht' => Subtype.ext ?_⟩
  exact huniq t'.val fun a => congrArg Subtype.val (ht' a)

end ImplicitAtlas.Full.XP.SheafImages

end
