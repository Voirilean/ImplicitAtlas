import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.HA.ReliefConvention.OrientationBoundary.Sheaf

/-! Equality of degree zero classes of a pure complex at a point propagates to a neighbourhood,
together with the elementary restriction and scalar identities used in the gluing. -/

noncomputable section
set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.XP.SheafImages

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2200000

namespace ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs

variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- A section of a compact sheaf vanishing at a point vanishes at all nearby points. -/
theorem points_nhds (H : CompactModule R X) (hH : CompactSheafCondition H) (K : KSet X)
    (x : H.obj K) (y0 : X) (hy0 : y0 ∈ K.1)
    (h : (H.res K ⟨{y0}, isCompact_singleton⟩ (Set.singleton_subset_iff.2 hy0)).hom x = 0) :
    ∃ W : Opens X, y0 ∈ W ∧ ∀ (y : X) (hy : y ∈ K.1), y ∈ W →
      (H.res K ⟨{y}, isCompact_singleton⟩ (Set.singleton_subset_iff.2 hy)).hom x = 0 := by
  haveI := hH.2.2 K
  obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso ((alphaCounit H).app (op K))).2 x
  obtain ⟨W, hW, t, ht⟩ := germ_rep (alphaToOpen H) K z
  have hx : (insideπ H W K hW).hom t = x := by
    rw [← hz, ← ht]
    exact (congrArg (fun f => f.hom t) (aroundι_alphaCounit H W K hW)).symm
  have hyW : ({y0} : Set X) ⊆ W.1 := Set.singleton_subset_iff.2 (hW hy0)
  haveI := hH.2.2 ⟨{y0}, isCompact_singleton⟩
  have h0 : (aroundι (alphaToOpen H) W ⟨{y0}, isCompact_singleton⟩ hyW).hom t = 0 := by
    apply (ConcreteCategory.bijective_of_isIso
      ((alphaCounit H).app (op ⟨{y0}, isCompact_singleton⟩))).1
    refine Eq.trans ?_
      (map_zero ((alphaCounit H).app (op ⟨{y0}, isCompact_singleton⟩)).hom).symm
    have e := congrArg (fun f => f.hom t)
      (aroundι_alphaCounit H W ⟨{y0}, isCompact_singleton⟩ hyW)
    refine e.trans ?_
    have e2 := inside_proj_res H W K ⟨{y0}, isCompact_singleton⟩ hW
      (Set.singleton_subset_iff.2 hy0) t
    refine e2.symm.trans ?_
    rw [hx]
    exact h
  obtain ⟨N, hN, i, hi⟩ :=
    germ_eq_zero (alphaToOpen H) ⟨{y0}, isCompact_singleton⟩ W hyW t h0
  refine ⟨N, hN rfl, fun y hy hyN => ?_⟩
  have e2 := inside_proj_res H W K ⟨{y}, isCompact_singleton⟩ hW
    (Set.singleton_subset_iff.2 hy) t
  rw [hx] at e2
  refine e2.trans ?_
  rw [← inside_res_apply H i ⟨{y}, isCompact_singleton⟩ (Set.singleton_subset_iff.2 hyN) t]
  change (insideπ H N ⟨{y}, isCompact_singleton⟩ (Set.singleton_subset_iff.2 hyN)).hom
    (((alphaToOpen H).res W N i).hom t) = 0
  rw [hi, map_zero]

theorem res_res (F : KComplex R X) (K L M : KSet X) (h : L.1 ⊆ K.1) (g : M.1 ⊆ L.1)
    (z : (F.obj K).homology 0) :
    (resH F 0 L M g).hom ((resH F 0 K L h).hom z) = (resH F 0 K M (g.trans h)).hom z := by
  unfold resH
  have e := congrArg (fun f => HomologicalComplex.homologyMap f 0) (F.res_comp K L M h g)
  simp only [HomologicalComplex.homologyMap_comp] at e
  exact ConcreteCategory.congr_hom e z

theorem res_nhds (F : KComplex R X) (hF : pureK F) (K : KSet X) (s t : (F.obj K).homology 0)
    (x0 : X) (hx0 : x0 ∈ K.1)
    (h : (resH F 0 K ⟨{x0}, isCompact_singleton⟩ (Set.singleton_subset_iff.2 hx0)).hom s =
      (resH F 0 K ⟨{x0}, isCompact_singleton⟩ (Set.singleton_subset_iff.2 hx0)).hom t) :
    ∃ W : Opens X, x0 ∈ W ∧ ∀ (y : X) (hy : y ∈ K.1), y ∈ W →
      (resH F 0 K ⟨{y}, isCompact_singleton⟩ (Set.singleton_subset_iff.2 hy)).hom s =
        (resH F 0 K ⟨{y}, isCompact_singleton⟩ (Set.singleton_subset_iff.2 hy)).hom t := by
  have hH : CompactSheafCondition (homologyModuleK F 0) :=
    ImplicitAtlas.Impl.Full.HA.ReliefConvention.OB.compactSheaf_H0 R F hF
  have h0 : (resH F 0 K ⟨{x0}, isCompact_singleton⟩ (Set.singleton_subset_iff.2 hx0)).hom
      (s - t) = 0 := by
    rw [map_sub, h, sub_self]
  obtain ⟨W, hW, h'⟩ := points_nhds (homologyModuleK F 0) hH K (s - t) x0 hx0 h0
  refine ⟨W, hW, fun y hy hyW => sub_eq_zero.1 ?_⟩
  rw [← map_sub]
  exact h' y hy hyW

theorem res_arrow {F G : KComplex R X} (f : KArrow F G) (r : R) (K L : KSet X) (h : L.1 ⊆ K.1)
    (z : (F.obj K).homology 0) :
    (resH G 0 K L h).hom ((HomologicalComplex.homologyMap (r • f.app K) 0).hom z) =
      (HomologicalComplex.homologyMap (r • f.app L) 0).hom ((resH F 0 K L h).hom z) := by
  unfold resH
  have e : (r • f.app K) ≫ G.res K L h = F.res K L h ≫ (r • f.app L) := by
    rw [Linear.smul_comp, Linear.comp_smul]
    exact congrArg (r • ·) (f.naturality K L h).symm
  have := congrArg (fun φ => HomologicalComplex.homologyMap φ 0) e
  simp only [HomologicalComplex.homologyMap_comp] at this
  exact ConcreteCategory.congr_hom this z

theorem res_arrow1 {F G : KComplex R X} (f : KArrow F G) (K L : KSet X) (h : L.1 ⊆ K.1)
    (z : (F.obj K).homology 0) :
    (resH G 0 K L h).hom ((HomologicalComplex.homologyMap (f.app K) 0).hom z) =
      (HomologicalComplex.homologyMap (f.app L) 0).hom ((resH F 0 K L h).hom z) := by
  unfold resH
  have e : f.app K ≫ G.res K L h = F.res K L h ≫ f.app L := (f.naturality K L h).symm
  have := congrArg (fun φ => HomologicalComplex.homologyMap φ 0) e
  simp only [HomologicalComplex.homologyMap_comp] at this
  exact ConcreteCategory.congr_hom this z

theorem hsmul {K L : CochainComplex (ModuleCat.{0} R) ℤ} (a : R) (f : K ⟶ L) (n : ℤ)
    (z : K.homology n) :
    (HomologicalComplex.homologyMap (a • f) n).hom z =
      a • (HomologicalComplex.homologyMap f n).hom z := by
  have e : HomologicalComplex.homologyMap (a • f) n =
      a • HomologicalComplex.homologyMap f n := by
    show ShortComplex.homologyMap
        (a • (HomologicalComplex.shortComplexFunctor _ (ComplexShape.up ℤ) n).map f) = _
    exact ShortComplex.homologyMap_smul _ _
  rw [e]
  rfl

theorem bij_smul {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (f g : M → N) (r : R) (hr : IsUnit r)
    (hfg : ∀ m, f m = r • g m) (h : Function.Bijective g) : Function.Bijective f := by
  obtain ⟨u, rfl⟩ := hr
  constructor
  · intro a b e
    apply h.1
    rw [hfg, hfg] at e
    have := congrArg (fun z => (↑u⁻¹ : R) • z) e
    simpa only [smul_smul, Units.inv_mul, one_smul] using this
  · intro c
    obtain ⟨a, ha⟩ := h.2 ((↑u⁻¹ : R) • c)
    exact ⟨a, by rw [hfg, ha, smul_smul, Units.mul_inv, one_smul]⟩

end ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs
