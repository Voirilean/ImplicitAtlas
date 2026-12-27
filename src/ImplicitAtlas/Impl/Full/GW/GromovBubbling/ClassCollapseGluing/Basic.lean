import ImplicitAtlas.Specs.Full.AN.GWModuli
import ImplicitAtlas.Specs.Full.GW.MarkedNodes
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseGluing.Comparison
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseGluing.Neighborhood

/-!
# XT3_GROMOV_WITTEN_COMPACT_BUBBLE_CLASS_COLLAPSE_GLUING

For any nodal curve `Γ : GW.NodalCurve`:
1. `ν_* : H₂(Γ.N; ℤ) → H₂(Γ.C; ℤ)` is bijective;
2. for any `p ∉ Γ.branchPoints`, `ν_* : H₂(Γ.N, Γ.N \ {p}; ℤ) → H₂(Γ.C, Γ.C \ {Γ.ν p}; ℤ)`
   is injective (in fact bijective).
-/

open CategoryTheory CategoryTheory.Limits Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.VA.PartialPurity
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseGluing
open scoped Manifold ContDiff

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseGluing.Basic

private theorem bijective_of_comp_left {α β γ : Type*} {f : β → γ} {g : α → β}
    (hf : Function.Bijective f) (h : Function.Bijective (f ∘ g)) : Function.Bijective g :=
  ⟨fun _ _ hxy => h.1 (congrArg f hxy),
   fun b => let ⟨a, ha⟩ := h.2 (f b); ⟨a, hf.1 ha⟩⟩

private theorem bijective_of_comp_right {α β γ : Type*} {f : β → γ} {g : α → β}
    (hg : Function.Bijective g) (h : Function.Bijective (f ∘ g)) : Function.Bijective f :=
  ⟨fun b₁ b₂ hxy => by
     obtain ⟨a₁, rfl⟩ := hg.2 b₁
     obtain ⟨a₂, rfl⟩ := hg.2 b₂
     exact congrArg g (h.1 hxy),
   fun c => let ⟨a, ha⟩ := h.2 c; ⟨g a, ha⟩⟩

/-- A homeomorphism of pairs induces a bijection on `HA.singularPair` homology. -/
private theorem homeomorph_pair_bijective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (A : Set X) (B : Set Y)
    (he : Set.MapsTo (⟨e, e.continuous⟩ : C(X, Y)) A B)
    (he' : Set.MapsTo (⟨e.symm, e.symm.continuous⟩ : C(Y, X)) B A) (n : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap
      (pairMap ℤ A B ⟨e, e.continuous⟩ he) n) := by
  have h1 : pairMap ℤ A B ⟨e, e.continuous⟩ he ≫
      pairMap ℤ B A ⟨e.symm, e.symm.continuous⟩ he' = 𝟙 _ := by
    rw [pairMap_comp]
    have hcomp : (⟨e.symm, e.symm.continuous⟩ : C(Y, X)).comp ⟨e, e.continuous⟩ =
        ContinuousMap.id X := ContinuousMap.ext fun x => e.symm_apply_apply x
    have key : ∀ (f : C(X, X)) (hf : Set.MapsTo f A A), f = ContinuousMap.id X →
        pairMap ℤ A A f hf = 𝟙 _ := by
      rintro f hf rfl
      exact pairMap_id ℤ A hf
    exact key _ _ hcomp
  have h2 : pairMap ℤ B A ⟨e.symm, e.symm.continuous⟩ he' ≫
      pairMap ℤ A B ⟨e, e.continuous⟩ he = 𝟙 _ := by
    rw [pairMap_comp]
    have hcomp : (⟨e, e.continuous⟩ : C(X, Y)).comp ⟨e.symm, e.symm.continuous⟩ =
        ContinuousMap.id Y := ContinuousMap.ext fun y => e.apply_symm_apply y
    have key : ∀ (f : C(Y, Y)) (hf : Set.MapsTo f B B), f = ContinuousMap.id Y →
        pairMap ℤ B B f hf = 𝟙 _ := by
      rintro f hf rfl
      exact pairMap_id ℤ B hf
    exact key _ _ hcomp
  have : IsIso (HomologicalComplex.homologyMap (pairMap ℤ A B ⟨e, e.continuous⟩ he) n) := by
    refine ⟨HomologicalComplex.homologyMap (pairMap ℤ B A ⟨e.symm, e.symm.continuous⟩ he') n,
      ?_, ?_⟩
    · rw [← HomologicalComplex.homologyMap_comp, h1, HomologicalComplex.homologyMap_id]
    · rw [← HomologicalComplex.homologyMap_comp, h2, HomologicalComplex.homologyMap_id]
  exact (asIso (HomologicalComplex.homologyMap
    (pairMap ℤ A B ⟨e, e.continuous⟩ he) n)).toLinearEquiv.bijective

/-- Part 1: `ν_* : H₂(Γ.N; ℤ) → H₂(Γ.C; ℤ)` is bijective. -/
private theorem homologyMap_bijective (Γ : GW.NodalCurve) :
    Function.Bijective
      (AN.SingHom.homologyMap (⟨Γ.ν, Γ.isQuotientMap.continuous⟩ : C(Γ.N, Γ.C)) 2) := by
  haveI : T2Space Γ.C := Γ.t2Space_C
  haveI : DiscreteTopology ↥Γ.branchPoints := discrete_of_finite_t2 Γ.branchPoints_finite
  haveI : DiscreteTopology ↥Γ.nodes := discrete_of_finite_t2 Γ.nodes_finite
  let νC : C(Γ.N, Γ.C) := ⟨Γ.ν, Γ.isQuotientMap.continuous⟩
  -- Transfer to HA.singularPair ℤ ∅ via anRelToHa2
  suffices hHA : Function.Bijective (HomologicalComplex.homologyMap
      (pairMap ℤ (∅ : Set Γ.N) (∅ : Set Γ.C) νC (fun _ h => h.elim)) 2) by
    have hcomp : anRelToHa2 (∅ : Set Γ.C) ∘ AN.SingHom.homologyMap νC 2 =
        HomologicalComplex.homologyMap
          (pairMap ℤ (∅ : Set Γ.N) (∅ : Set Γ.C) νC (fun _ h => h.elim)) 2 ∘
          anRelToHa2 (∅ : Set Γ.N) :=
      funext fun x => anRelToHa2_natural νC (fun _ h => h.elim) x
    have hbij_comp : Function.Bijective
        (anRelToHa2 (∅ : Set Γ.C) ∘ AN.SingHom.homologyMap νC 2) := by
      rw [hcomp]
      exact hHA.comp (anRelToHa2_bijective (∅ : Set Γ.N))
    exact bijective_of_comp_left (anRelToHa2_bijective (∅ : Set Γ.C)) hbij_comp
  obtain ⟨U, V, hU_open, hV_open, hB_sub_U, hZ_sub_V, hpre,
    ⟨sN, rN, HN, hrNsN, hHN0, hHN1⟩,
    ⟨sC, rC, HC, hrCsC, hHC0, hHC1⟩⟩ := exists_retract_nhds Γ
  -- H₂(N, ∅) → H₂(N, U) and H₂(C, ∅) → H₂(C, V) are bijective
  have hNU : Function.Bijective (HomologicalComplex.homologyMap
      (pairMap ℤ (∅ : Set Γ.N) U (ContinuousMap.id Γ.N) (fun _ h => h.elim)) 2) :=
    pair_rel_bijective_of_vanish U
      (fun a ha => vanish_of_retract_discrete sN rN hrNsN HN hHN0 hHN1 0 a ha)
      (fun a ha => vanish_of_retract_discrete sN rN hrNsN HN hHN0 hHN1 1 a ha)
  have hCV : Function.Bijective (HomologicalComplex.homologyMap
      (pairMap ℤ (∅ : Set Γ.C) V (ContinuousMap.id Γ.C) (fun _ h => h.elim)) 2) :=
    pair_rel_bijective_of_vanish V
      (fun a ha => vanish_of_retract_discrete sC rC hrCsC HC hHC0 hHC1 0 a ha)
      (fun a ha => vanish_of_retract_discrete sC rC hrCsC HC hHC0 hHC1 1 a ha)
  -- H₂(N \ B, U \ B) → H₂(N, U) and H₂(C \ Z, V \ Z) → H₂(C, V) are bijective by closedExcision
  let U' : Set ↥(Γ.branchPointsᶜ) := Subtype.val ⁻¹' Uᶜᶜ
  let V' : Set ↥(Γ.nodesᶜ) := Subtype.val ⁻¹' Vᶜᶜ
  have hU_compl : Uᶜᶜ = U := compl_compl U
  have hV_compl : Vᶜᶜ = V := compl_compl V
  have hU_sub : Uᶜ ⊆ Γ.branchPointsᶜ := compl_subset_compl.2 hB_sub_U
  have hV_sub : Vᶜ ⊆ Γ.nodesᶜ := compl_subset_compl.2 hZ_sub_V
  have hfN : Set.MapsTo (incl Γ.branchPointsᶜ) U' Uᶜᶜ := fun _ hx => hx
  have hfC : Set.MapsTo (incl Γ.nodesᶜ) V' Vᶜᶜ := fun _ hx => hx
  have hexcN := closedExcision ℤ Γ.branchPointsᶜ Uᶜ (isClosed_branchPoints Γ).isOpen_compl
    hU_open.isClosed_compl hU_sub 2 hfN
  have hexcC := closedExcision ℤ Γ.nodesᶜ Vᶜ (isClosed_nodes Γ).isOpen_compl
    hV_open.isClosed_compl hV_sub 2 hfC
  -- Homeomorphism N \ B ≃ₜ C \ Z maps U' onto V'
  let e := smoothHomeomorph Γ
  have he_map : Set.MapsTo (⟨e, e.continuous⟩ : C(↥(Γ.branchPointsᶜ), ↥(Γ.nodesᶜ))) U' V' := by
    intro x hx
    change Γ.ν x.1 ∈ Vᶜᶜ
    rw [hV_compl]
    have hxU : x.1 ∈ U := hU_compl ▸ hx
    show x.1 ∈ Γ.ν ⁻¹' V
    rwa [hpre]
  have he_inv : Set.MapsTo (⟨e.symm, e.symm.continuous⟩ : C(↥(Γ.nodesᶜ), ↥(Γ.branchPointsᶜ)))
      V' U' := by
    intro y hy
    change (e.symm y).1 ∈ Uᶜᶜ
    rw [hU_compl, ← hpre]
    have hν : Γ.ν (e.symm y).1 = y.1 := congrArg Subtype.val (e.apply_symm_apply y)
    rw [mem_preimage, hν]
    exact hV_compl ▸ hy
  have hsmooth := homeomorph_pair_bijective e U' V' he_map he_inv 2
  -- Commutative square: (N \ B, U') → (N, Uᶜᶜ) → (C, Vᶜᶜ) equals (N \ B, U') → (C \ Z, V') → (C, Vᶜᶜ)
  have hνUV : Set.MapsTo νC Uᶜᶜ Vᶜᶜ := by
    intro x hx
    rw [hV_compl]
    have hxU : x ∈ U := hU_compl ▸ hx
    show x ∈ Γ.ν ⁻¹' V
    rwa [hpre]
  have hsq1 : pairMap ℤ U' Uᶜᶜ (incl Γ.branchPointsᶜ) hfN ≫
      pairMap ℤ Uᶜᶜ Vᶜᶜ νC hνUV =
      pairMap ℤ U' V' ⟨e, e.continuous⟩ he_map ≫
      pairMap ℤ V' Vᶜᶜ (incl Γ.nodesᶜ) hfC := by
    rw [pairMap_comp, pairMap_comp]
    rfl
  have hUV_bij : Function.Bijective (HomologicalComplex.homologyMap
      (pairMap ℤ Uᶜᶜ Vᶜᶜ νC hνUV) 2) := by
    have hEq := congrArg (fun φ => (HomologicalComplex.homologyMap φ 2 : _ → _)) hsq1
    simp only [HomologicalComplex.homologyMap_comp] at hEq
    have hRHS : Function.Bijective
        (HomologicalComplex.homologyMap (pairMap ℤ V' Vᶜᶜ (incl Γ.nodesᶜ) hfC) 2 ∘
          HomologicalComplex.homologyMap (pairMap ℤ U' V' ⟨e, e.continuous⟩ he_map) 2) :=
      hexcC.comp hsmooth
    have hfun :
        (HomologicalComplex.homologyMap (pairMap ℤ Uᶜᶜ Vᶜᶜ νC hνUV) 2 ∘
          HomologicalComplex.homologyMap (pairMap ℤ U' Uᶜᶜ (incl Γ.branchPointsᶜ) hfN) 2) =
        (HomologicalComplex.homologyMap (pairMap ℤ V' Vᶜᶜ (incl Γ.nodesᶜ) hfC) 2 ∘
          HomologicalComplex.homologyMap (pairMap ℤ U' V' ⟨e, e.continuous⟩ he_map) 2) :=
      hEq
    have hLHS : Function.Bijective
        (HomologicalComplex.homologyMap (pairMap ℤ Uᶜᶜ Vᶜᶜ νC hνUV) 2 ∘
          HomologicalComplex.homologyMap (pairMap ℤ U' Uᶜᶜ (incl Γ.branchPointsᶜ) hfN) 2) := by
      rw [hfun]
      exact hRHS
    exact bijective_of_comp_right hexcN hLHS
  -- Commutative square: (N, ∅) → (N, Uᶜᶜ) → (C, Vᶜᶜ) equals (N, ∅) → (C, ∅) → (C, Vᶜᶜ)
  have hNU' : Function.Bijective (HomologicalComplex.homologyMap
      (pairMap ℤ (∅ : Set Γ.N) Uᶜᶜ (ContinuousMap.id Γ.N) (fun _ h => h.elim)) 2) := by
    rw [hU_compl]
    exact hNU
  have hCV' : Function.Bijective (HomologicalComplex.homologyMap
      (pairMap ℤ (∅ : Set Γ.C) Vᶜᶜ (ContinuousMap.id Γ.C) (fun _ h => h.elim)) 2) := by
    rw [hV_compl]
    exact hCV
  have hsq2 : pairMap ℤ (∅ : Set Γ.N) (∅ : Set Γ.C) νC (fun _ h => h.elim) ≫
      pairMap ℤ (∅ : Set Γ.C) Vᶜᶜ (ContinuousMap.id Γ.C) (fun _ h => h.elim) =
      pairMap ℤ (∅ : Set Γ.N) Uᶜᶜ (ContinuousMap.id Γ.N) (fun _ h => h.elim) ≫
      pairMap ℤ Uᶜᶜ Vᶜᶜ νC hνUV := by
    rw [pairMap_comp, pairMap_comp]
    rfl
  have hEq2 := congrArg (fun φ => (HomologicalComplex.homologyMap φ 2 : _ → _)) hsq2
  simp only [HomologicalComplex.homologyMap_comp] at hEq2
  have hRHS2 : Function.Bijective
      (HomologicalComplex.homologyMap (pairMap ℤ Uᶜᶜ Vᶜᶜ νC hνUV) 2 ∘
        HomologicalComplex.homologyMap
          (pairMap ℤ (∅ : Set Γ.N) Uᶜᶜ (ContinuousMap.id Γ.N) (fun _ h => h.elim)) 2) :=
    hUV_bij.comp hNU'
  have hfun2 :
      (HomologicalComplex.homologyMap
          (pairMap ℤ (∅ : Set Γ.C) Vᶜᶜ (ContinuousMap.id Γ.C) (fun _ h => h.elim)) 2 ∘
        HomologicalComplex.homologyMap
          (pairMap ℤ (∅ : Set Γ.N) (∅ : Set Γ.C) νC (fun _ h => h.elim)) 2) =
      (HomologicalComplex.homologyMap (pairMap ℤ Uᶜᶜ Vᶜᶜ νC hνUV) 2 ∘
        HomologicalComplex.homologyMap
          (pairMap ℤ (∅ : Set Γ.N) Uᶜᶜ (ContinuousMap.id Γ.N) (fun _ h => h.elim)) 2) :=
    hEq2
  have hLHS2 : Function.Bijective
      (HomologicalComplex.homologyMap
          (pairMap ℤ (∅ : Set Γ.C) Vᶜᶜ (ContinuousMap.id Γ.C) (fun _ h => h.elim)) 2 ∘
        HomologicalComplex.homologyMap
          (pairMap ℤ (∅ : Set Γ.N) (∅ : Set Γ.C) νC (fun _ h => h.elim)) 2) := by
    rw [hfun2]
    exact hRHS2
  exact bijective_of_comp_left hCV' hLHS2

/-- Part 2: away from branch points, `ν_* : H₂(N, N \ {p}) → H₂(C, C \ {ν p})` is injective. -/
private theorem relMap_injective (Γ : GW.NodalCurve) (p : Γ.N) (hp : p ∉ Γ.branchPoints)
    (h : ∀ y ∈ ({p}ᶜ : Set Γ.N), Γ.ν y ∈ ({Γ.ν p}ᶜ : Set Γ.C)) :
    Function.Injective
      (AN.SingHom.relMap (⟨Γ.ν, Γ.isQuotientMap.continuous⟩ : C(Γ.N, Γ.C)) h 2) := by
  haveI : T2Space Γ.C := Γ.t2Space_C
  let νC : C(Γ.N, Γ.C) := ⟨Γ.ν, Γ.isQuotientMap.continuous⟩
  -- Transfer to HA.singularPair
  suffices hHA : Function.Bijective (HomologicalComplex.homologyMap
      (pairMap ℤ ({p}ᶜ : Set Γ.N) ({Γ.ν p}ᶜ : Set Γ.C) νC h) 2) by
    have hcomp : anRelToHa2 ({Γ.ν p}ᶜ : Set Γ.C) ∘ AN.SingHom.relMap νC h 2 =
        HomologicalComplex.homologyMap
          (pairMap ℤ ({p}ᶜ : Set Γ.N) ({Γ.ν p}ᶜ : Set Γ.C) νC h) 2 ∘
          anRelToHa2 ({p}ᶜ : Set Γ.N) :=
      funext fun x => anRelToHa2_natural νC h x
    have hbij_comp : Function.Bijective
        (anRelToHa2 ({Γ.ν p}ᶜ : Set Γ.C) ∘ AN.SingHom.relMap νC h 2) := by
      rw [hcomp]
      exact hHA.comp (anRelToHa2_bijective ({p}ᶜ : Set Γ.N))
    exact (bijective_of_comp_left (anRelToHa2_bijective ({Γ.ν p}ᶜ : Set Γ.C)) hbij_comp).1
  -- Closed excision of `{p}` in `N \ B` and `{ν p}` in `C \ Z`
  have hνp : Γ.ν p ∉ Γ.nodes := fun hc => hp ((mem_branchPoints_iff Γ p).2 hc)
  let A' : Set ↥(Γ.branchPointsᶜ) := Subtype.val ⁻¹' ({p}ᶜ : Set Γ.N)
  let B' : Set ↥(Γ.nodesᶜ) := Subtype.val ⁻¹' ({Γ.ν p}ᶜ : Set Γ.C)
  have hfN : Set.MapsTo (incl Γ.branchPointsᶜ) A' ({p}ᶜ : Set Γ.N) := fun _ hx => hx
  have hfC : Set.MapsTo (incl Γ.nodesᶜ) B' ({Γ.ν p}ᶜ : Set Γ.C) := fun _ hx => hx
  have hexcN := closedExcision ℤ Γ.branchPointsᶜ ({p} : Set Γ.N)
    (isClosed_branchPoints Γ).isOpen_compl isClosed_singleton (singleton_subset_iff.2 hp) 2 hfN
  have hexcC := closedExcision ℤ Γ.nodesᶜ ({Γ.ν p} : Set Γ.C)
    (isClosed_nodes Γ).isOpen_compl isClosed_singleton (singleton_subset_iff.2 hνp) 2 hfC
  let e := smoothHomeomorph Γ
  have he_map : Set.MapsTo (⟨e, e.continuous⟩ : C(↥(Γ.branchPointsᶜ), ↥(Γ.nodesᶜ))) A' B' :=
    fun x hx => h x.1 hx
  have he_inv : Set.MapsTo (⟨e.symm, e.symm.continuous⟩ : C(↥(Γ.nodesᶜ), ↥(Γ.branchPointsᶜ)))
      B' A' := by
    intro y hy
    change (e.symm y).1 ≠ p
    intro heq
    apply hy
    change y.1 = Γ.ν p
    have hν : Γ.ν (e.symm y).1 = y.1 := congrArg Subtype.val (e.apply_symm_apply y)
    rw [← hν, heq]
  have hsmooth := homeomorph_pair_bijective e A' B' he_map he_inv 2
  have hsq : pairMap ℤ A' ({p}ᶜ : Set Γ.N) (incl Γ.branchPointsᶜ) hfN ≫
      pairMap ℤ ({p}ᶜ : Set Γ.N) ({Γ.ν p}ᶜ : Set Γ.C) νC h =
      pairMap ℤ A' B' ⟨e, e.continuous⟩ he_map ≫
      pairMap ℤ B' ({Γ.ν p}ᶜ : Set Γ.C) (incl Γ.nodesᶜ) hfC := by
    rw [pairMap_comp, pairMap_comp]
    rfl
  have hEq := congrArg (fun φ => (HomologicalComplex.homologyMap φ 2 : _ → _)) hsq
  simp only [HomologicalComplex.homologyMap_comp] at hEq
  have hRHS : Function.Bijective
      (HomologicalComplex.homologyMap
          (pairMap ℤ B' ({Γ.ν p}ᶜ : Set Γ.C) (incl Γ.nodesᶜ) hfC) 2 ∘
        HomologicalComplex.homologyMap
          (pairMap ℤ A' B' ⟨e, e.continuous⟩ he_map) 2) :=
    hexcC.comp hsmooth
  have hfun :
      (HomologicalComplex.homologyMap
          (pairMap ℤ ({p}ᶜ : Set Γ.N) ({Γ.ν p}ᶜ : Set Γ.C) νC h) 2 ∘
        HomologicalComplex.homologyMap
          (pairMap ℤ A' ({p}ᶜ : Set Γ.N) (incl Γ.branchPointsᶜ) hfN) 2) =
      (HomologicalComplex.homologyMap
          (pairMap ℤ B' ({Γ.ν p}ᶜ : Set Γ.C) (incl Γ.nodesᶜ) hfC) 2 ∘
        HomologicalComplex.homologyMap
          (pairMap ℤ A' B' ⟨e, e.continuous⟩ he_map) 2) :=
    hEq
  have hLHS : Function.Bijective
      (HomologicalComplex.homologyMap
          (pairMap ℤ ({p}ᶜ : Set Γ.N) ({Γ.ν p}ᶜ : Set Γ.C) νC h) 2 ∘
        HomologicalComplex.homologyMap
          (pairMap ℤ A' ({p}ᶜ : Set Γ.N) (incl Γ.branchPointsᶜ) hfN) 2) := by
    rw [hfun]
    exact hRHS
  exact bijective_of_comp_right hexcN hLHS

/-- Main theorem for `XT3_GROMOV_WITTEN_COMPACT_BUBBLE_CLASS_COLLAPSE_GLUING`. -/
theorem proved :
    ∀ Γ : GW.NodalCurve,
    Function.Bijective (AN.SingHom.homologyMap (⟨Γ.ν, Γ.isQuotientMap.continuous⟩ : C(Γ.N, Γ.C)) 2) ∧
    ∀ p : Γ.N, p ∉ Γ.branchPoints →
      ∀ h : (∀ y ∈ ({p}ᶜ : Set Γ.N), Γ.ν y ∈ ({Γ.ν p}ᶜ : Set Γ.C)),
        Function.Injective
          (AN.SingHom.relMap (⟨Γ.ν, Γ.isQuotientMap.continuous⟩ : C(Γ.N, Γ.C)) h 2) :=
  fun Γ => ⟨homologyMap_bijective Γ, relMap_injective Γ⟩

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseGluing.Basic

end
