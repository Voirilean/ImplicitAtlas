import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedStalkComparison.Bridge.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedStalkComparison.ConePres.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedStalkComparison.ConeInvariance.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedConeSequence.Proof
import ImplicitAtlas.Impl.Full.HA.CompactCechComparison.Functoriality

/-!
# Pardon Lemma A.4.20

For K-presheaves of modules `F → G → H`, exact on stalks, the map `cone(F → G) → H` is a
quasi-isomorphism on every stalk.  Stalkwise invariance of compact Čech cohomology makes it
bijective on `Ȟ^•`, and the long exact sequence of the cone becomes that of the short complex.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.CompactCech ImplicitAtlas.Full.DR

namespace ImplicitAtlas.Full.HA.CompactCech.NormLongExact

variable {R X : Type} [CommRing R] [TopologicalSpace X]

/-- A module in degree zero has no nonzero elements in other degrees. -/
theorem single_eq_zero (G : CompactModule R X) (K : KSet X) (i : ℤ) (hi : i ≠ 0)
    (z : ((moduleKComplex G).obj K).X i) : z = 0 := by
  have hz : IsZero (((moduleKComplex G).obj K).X i) :=
    HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (G.obj K) i hi
  have e : (𝟙 (((moduleKComplex G).obj K).X i)) = 0 := hz.eq_of_src _ _
  have := congrArg (fun φ => φ z) e
  simpa using this

theorem emptyDescent_module (G : CompactModule R X) (h : shKOne G) :
    emptyDescent (moduleKComplex G) := by
  intro q z _
  have hz : z = 0 := by
    by_cases hq : q = 0
    · subst hq
      have : Subsingleton (G.obj ⟨∅, isCompact_empty⟩) := h
      let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        (G.obj ⟨∅, isCompact_empty⟩)
      have h1 : e.hom z = e.hom 0 := Subsingleton.elim _ _
      have h2 := congrArg e.inv h1
      rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, e.hom_inv_id] at h2
      exact h2
    · exact single_eq_zero G _ q hq z
  exact ⟨0, by rw [map_zero, hz]⟩

theorem lowerVanishing_module (G : CompactModule R X) :
    CompactCech.lowerVanishing (moduleKComplex G) := by
  refine ⟨0, fun K i hi => ?_⟩
  have ha : AcyclicAt ((moduleKComplex G).obj K) i := by
    intro z _
    exact ⟨0, by rw [map_zero, single_eq_zero G K i (by omega) z]⟩
  have hz := (acyclicAt_iff_zero _ i).1 ha
  have h0 : 𝟙 (((moduleKComplex G).obj K).homology i) = 0 := hz.eq_of_src _ _
  exact ⟨fun a b => (congrArg (fun f => f a) h0).trans (congrArg (fun f => f b) h0).symm⟩

/-- `cone(u) → H` is a quasi-isomorphism on every stalk. -/
theorem stalkQuasiIso_coneMap (S : KShortComplex R X) (hS : S.stalkExact) :
    stalkQuasiIso S.coneMap := by
  intro x
  obtain ⟨hinj, hex, hsur⟩ := hS x
  let P : KSet X := ⟨{x}, isCompact_singleton⟩
  let eF := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (S.F.obj P)
  let eG := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (S.G.obj P)
  let eH := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (S.H.obj P)
  let f0 := ((moduleKArrow S.u).app P).f 0
  let v0 := ((moduleKArrow S.v).app P).f 0
  have hf : f0 = eF.hom ≫ S.u.app (Opposite.op P) ≫ eG.inv :=
    HomologicalComplex.single_map_f_self (ComplexShape.up ℤ) 0 _
  have hv : v0 = eG.hom ≫ S.v.app (Opposite.op P) ≫ eH.inv :=
    HomologicalComplex.single_map_f_self (ComplexShape.up ℤ) 0 _
  have hf' : ∀ a, eG.hom (f0 a) = S.u.app (Opposite.op P) (eF.hom a) := by
    intro a
    rw [hf]
    exact Iso.inv_hom_id_apply eG _
  have hv' : ∀ b, eH.hom (v0 b) = S.v.app (Opposite.op P) (eG.hom b) := by
    intro b
    rw [hv]
    exact Iso.inv_hom_id_apply eH _
  have inj_of_iso : ∀ {A B : ModuleCat.{0} R} (e : A ≅ B), Function.Injective e.hom := by
    intro A B e a b h
    have h2 := congrArg e.inv h
    rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, e.hom_inv_id] at h2
    exact h2
  have surj_of_iso : ∀ {A B : ModuleCat.{0} R} (e : A ≅ B), Function.Surjective e.hom := by
    intro A B e b
    refine ⟨e.inv b, ?_⟩
    rw [← ModuleCat.comp_apply, e.inv_hom_id]
    rfl
  have f0inj : ∀ a, f0 a = 0 → a = 0 := by
    intro a ha
    apply inj_of_iso eF
    apply hinj
    change S.u.app (Opposite.op P) (eF.hom a) = S.u.app (Opposite.op P) (eF.hom 0)
    rw [← hf', ← hf', map_zero, ha]
  have v0ex : ∀ b, v0 b = 0 → ∃ a, f0 a = b := by
    intro b hb
    have h1 : S.v.app (Opposite.op P) (eG.hom b) = 0 := by
      rw [← hv', hb, map_zero]
    obtain ⟨a, ha⟩ := (hex (eG.hom b)).1 h1
    obtain ⟨a', ha'⟩ := surj_of_iso eF a
    refine ⟨a', inj_of_iso eG ?_⟩
    rw [hf', ha']
    exact ha
  have v0surj : Function.Surjective v0 := by
    intro c
    obtain ⟨b, hb⟩ := hsur (eH.hom c)
    obtain ⟨b', hb'⟩ := surj_of_iso eG b
    refine ⟨b', inj_of_iso eH ?_⟩
    rw [hv', hb']
    exact hb
  have f0inj' : ∀ j : ℤ, j = 0 → ∀ a : ((moduleKComplex S.F).obj P).X j,
      ((moduleKArrow S.u).app P).f j a = 0 → a = 0 := by
    intro j hj
    subst hj
    exact f0inj
  have v0ex' : ∀ j : ℤ, j = 0 → ∀ b : ((moduleKComplex S.G).obj P).X j,
      ((moduleKArrow S.v).app P).f j b = 0 →
        ∃ a : ((moduleKComplex S.F).obj P).X j, ((moduleKArrow S.u).app P).f j a = b := by
    intro j hj
    subst hj
    exact v0ex
  have prim : ∀ (A : ComplexOf R) (i n : ℤ) (z : A.X n), i = n - 1 →
      (∃ y : A.X i, A.d i n y = z) → ∃ y : A.X (n - 1), A.d (n - 1) n y = z := by
    intro A i n z hi h
    subst hi
    exact h
  refine (quasi_iff_cycle_criteria (S.coneMap.app P)).2 ⟨?_, ?_⟩
  · intro n a ha hbd
    obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨α, β⟩ := a
    have e := (cone_d_pair ((moduleKArrow S.u).app P) (m + 1) α β).symm.trans ha
    have hfa : ((moduleKArrow S.u).app P).f (m + 1 + 1) α +
        ((moduleKComplex S.G).obj P).d (m + 1) (m + 1 + 1) β = 0 := congrArg Prod.snd e
    have hdG : ((moduleKComplex S.G).obj P).d (m + 1) (m + 1 + 1) β = 0 := by
      have hd : ((moduleKComplex S.G).obj P).d (m + 1) (m + 1 + 1) = 0 :=
        HomologicalComplex.single_obj_d _ _ _ _ _
      rw [hd]
      rfl
    rw [hdG, add_zero] at hfa
    have hva : ((moduleKArrow S.v).app P).f (m + 1) β = 0 := by
      obtain ⟨b, hb⟩ := hbd
      have hd : ((moduleKComplex S.H).obj P).d (m + 1 - 1) (m + 1) = 0 :=
        HomologicalComplex.single_obj_d _ _ _ _ _
      rw [hd] at hb
      exact hb.symm
    refine prim _ m (m + 1) _ (by omega) ?_
    by_cases h0 : m + 1 = 0
    · obtain ⟨μ, hμ⟩ := v0ex' (m + 1) h0 β hva
      have hα : α = 0 := single_eq_zero S.F P _ (by omega) α
      refine ⟨((μ, 0) : ((moduleKComplex S.F).obj P).X (m + 1) ×
        ((moduleKComplex S.G).obj P).X m), ?_⟩
      refine (cone_d_pair ((moduleKArrow S.u).app P) m μ 0).trans (Prod.ext ?_ ?_)
      · show -(((moduleKComplex S.F).obj P).d (m + 1) (m + 1 + 1) μ) = α
        have hd : ((moduleKComplex S.F).obj P).d (m + 1) (m + 1 + 1) = 0 :=
          HomologicalComplex.single_obj_d _ _ _ _ _
        rw [hd, hα]
        exact neg_zero
      · show ((moduleKArrow S.u).app P).f (m + 1) μ +
            ((moduleKComplex S.G).obj P).d m (m + 1) 0 = β
        rw [map_zero, add_zero]
        exact hμ
    · have hβ : β = 0 := single_eq_zero S.G P _ h0 β
      have hα : α = 0 := by
        by_cases h1 : m + 1 + 1 = 0
        · exact f0inj' _ h1 α hfa
        · exact single_eq_zero S.F P _ h1 α
      refine ⟨0, ?_⟩
      rw [map_zero, hα, hβ]
      rfl
  · intro n c _
    by_cases h0 : n = 0
    · subst h0
      obtain ⟨β, hβ⟩ := v0surj c
      refine ⟨((0, β) : ((moduleKComplex S.F).obj P).X (0 + 1) ×
        ((moduleKComplex S.G).obj P).X 0), ?_, 0, ?_⟩
      · refine (cone_d_pair ((moduleKArrow S.u).app P) 0 0 β).trans (Prod.ext ?_ ?_)
        · show -(((moduleKComplex S.F).obj P).d (0 + 1) (0 + 1 + 1) 0) = 0
          rw [map_zero, neg_zero]
        · show ((moduleKArrow S.u).app P).f (0 + 1) 0 +
              ((moduleKComplex S.G).obj P).d 0 (0 + 1) β = 0
          have hd : ((moduleKComplex S.G).obj P).d 0 (0 + 1) = 0 :=
            HomologicalComplex.single_obj_d _ _ _ _ _
          rw [map_zero]
          refine (zero_add _).trans ?_
          exact congrArg (fun φ => φ β) hd
      · rw [map_zero, add_zero]
        exact hβ
    · have hc : c = 0 := single_eq_zero S.H P n h0 c
      refine ⟨0, by rw [map_zero], 0, ?_⟩
      rw [map_zero, map_zero, add_zero, hc]

/-- The inclusion `G → cone(u)` followed by `cone(u) → H` is `v`. -/
theorem kConeIncl_coneMap (S : KShortComplex R X) :
    KArrow.comp (kConeIncl (moduleKArrow S.u)) S.coneMap = moduleKArrow S.v := by
  apply KArrow.ext
  intro K
  apply HomologicalComplex.hom_ext
  intro m
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro b
  rfl

end ImplicitAtlas.Full.HA.CompactCech.NormLongExact

namespace ImplicitAtlas.Full.XP

open ImplicitAtlas.Full.HA.CompactCech.NormLongExact

/-- Pardon Lemma A.4.20. -/
theorem cech_norm_long_exact :
    ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      CompactCech.LongExactSequenceStatement R X := by
  intro R _ X _ _ _ S h1F h1G h1H h3F h3G h3H hS q
  haveI : LocallyCompactSpace X := inferInstance
  have cont : ∀ G : CompactModule R X, shKThree G →
      compactContinuity (CompactCech.moduleKComplex G) :=
    fun G h => (cech_norm_bridge R X G).1 h
  have hκ : Function.Bijective (CompactCech.coefficient S.coneMap q) :=
    cech_norm_stalkwise R X _ _
      (ConePres.emptyDescent_kCone _ (emptyDescent_module S.F h1F) (emptyDescent_module S.G h1G))
      (emptyDescent_module S.H h1H)
      (ConePres.compactContinuity_kCone _ (cont S.F h3F) (cont S.G h3G))
      (cont S.H h3H)
      (ConePres.lowerVanishing_kCone _ (lowerVanishing_module S.F) (lowerVanishing_module S.G))
      (lowerVanishing_module S.H) S.coneMap (stalkQuasiIso_coneMap S hS) q
  have hcone := cech_norm_cone R X _ _ (CompactCech.moduleKArrow S.u) q
  have hcomp : ∀ y, CompactCech.coefficient (CompactCech.moduleKArrow S.v) q y =
      CompactCech.coefficient S.coneMap q
        (CompactCech.coefficient (kConeIncl (CompactCech.moduleKArrow S.u)) q y) := by
    intro y
    rw [← LinearMap.comp_apply, ← CompactCech.coefficient_comp, kConeIncl_coneMap]
  let κ := LinearEquiv.ofBijective _ hκ
  have hκκ : ∀ h, CompactCech.coefficient S.coneMap q (κ.symm h) = h :=
    fun h => κ.apply_symm_apply h
  have hκsymm : ∀ z, κ.symm (CompactCech.coefficient S.coneMap q z) = z :=
    fun z => κ.symm_apply_apply z
  refine ⟨hκ, ?_, ?_, ?_⟩
  · intro y
    rw [hcomp, map_eq_zero_iff _ hκ.1]
    exact hcone.1 y
  · intro h
    change CompactCech.coefficient (kConeProj (CompactCech.moduleKArrow S.u)) q (κ.symm h) = 0 ↔ _
    rw [hcone.2.1 (κ.symm h)]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, by rw [hcomp, hy, hκκ]⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, by rw [hcomp, hκsymm]⟩
  · intro z
    rw [hcone.2.2 z]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨CompactCech.coefficient S.coneMap q w, ?_⟩
      change CompactCech.coefficient (kConeProj (CompactCech.moduleKArrow S.u)) q
        (κ.symm (CompactCech.coefficient S.coneMap q w)) = _
      rw [hκsymm]
    · rintro ⟨h, rfl⟩
      exact ⟨κ.symm h, rfl⟩

end ImplicitAtlas.Full.XP

end
