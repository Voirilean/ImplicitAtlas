import ImplicitAtlas.Specs.Full.AN.GWModuli
import ImplicitAtlas.Impl.Full.WT.StableInput.Homology
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Stalk

/-!
# Comparison between `AN.SingHom` and `HA.singularPair`, plus pair-vanishing helpers

1. `anRelEquivHa2`: a natural bijection `AN.SingHom.relHomology 2 Y A ≃ (HA.singularPair ℤ A).homology 2`.
2. `vanish_of_retract_discrete`: if `Y` deformation retracts onto a discrete space `D`, then every
   `(j + 1)`-cycle in `singularChain ℤ Y` is a boundary.
3. `pair_rel_bijective_of_vanish`: if `1`-cycles and `2`-cycles of `U` are boundaries, then
   `H₂(X, ∅) → H₂(X, U)` is bijective.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.VA.PartialPurity
open scoped NNReal

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseGluing

/-! ## Simplex homeomorphism between `AN.SingHom` and `HA` -/

/-- Inverse of `WT.simplexMap n`. -/
def simplexMapInv (n : ℕ) : C(Pt n, stdSimplex ℝ (Fin (n + 1))) where
  toFun x := ⟨fun i => (x.1 i : ℝ),
    ⟨fun i => (x.1 i).2, by
      have h : ∑ i : Fin (n + 1), x.1 i = 1 := x.2
      rw [← NNReal.coe_sum, h, NNReal.coe_one]⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_subtype_val)

theorem simplexMap_comp_inv (n : ℕ) :
    (WT.simplexMap n).comp (simplexMapInv n) = ContinuousMap.id (Pt n) := by
  refine ContinuousMap.ext fun x => Subtype.ext (funext fun i => ?_)
  rfl

theorem inv_comp_simplexMap (n : ℕ) :
    (simplexMapInv n).comp (WT.simplexMap n) = ContinuousMap.id (stdSimplex ℝ (Fin (n + 1))) := by
  refine ContinuousMap.ext fun x => Subtype.ext (funext fun i => ?_)
  rfl

theorem simplexMapInv_coface (n : ℕ) (i : Fin (n + 2)) (x : Pt n) :
    simplexMapInv (n + 1) (coface n i x) = AN.SingHom.faceMap n i (simplexMapInv n x) := by
  have h1 : WT.simplexMap (n + 1) (AN.SingHom.faceMap n i (simplexMapInv n x)) =
      coface n i (WT.simplexMap n (simplexMapInv n x)) :=
    (WT.toTopMap_simplexMap n i (simplexMapInv n x)).symm
  have h2 : WT.simplexMap n (simplexMapInv n x) = x :=
    DFunLike.congr_fun (simplexMap_comp_inv n) x
  rw [h2] at h1
  have h3 := congrArg (simplexMapInv (n + 1)) h1
  have h4 : simplexMapInv (n + 1) (WT.simplexMap (n + 1)
      (AN.SingHom.faceMap n i (simplexMapInv n x))) =
      AN.SingHom.faceMap n i (simplexMapInv n x) :=
    DFunLike.congr_fun (inv_comp_simplexMap (n + 1)) _
  exact h3.symm.trans h4

/-! ## Chain isomorphism between `AN.SingHom.Chain` and `HA.singularChain` -/

section ChainIso

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

def anToHaSimplex (n : ℕ) (σ : AN.SingHom.Simplex n Y) : C(Pt n, Y) :=
  σ.comp (simplexMapInv n)

def haToAnSimplex (n : ℕ) (σ : C(Pt n, Y)) : AN.SingHom.Simplex n Y :=
  σ.comp (WT.simplexMap n)

theorem haToAn_anToHa_simplex (n : ℕ) (σ : AN.SingHom.Simplex n Y) :
    haToAnSimplex n (anToHaSimplex n σ) = σ := by
  unfold haToAnSimplex anToHaSimplex
  rw [ContinuousMap.comp_assoc, inv_comp_simplexMap, ContinuousMap.comp_id]

theorem anToHa_haToAn_simplex (n : ℕ) (σ : C(Pt n, Y)) :
    anToHaSimplex n (haToAnSimplex n σ) = σ := by
  unfold haToAnSimplex anToHaSimplex
  rw [ContinuousMap.comp_assoc, simplexMap_comp_inv, ContinuousMap.comp_id]

def anToHaChain (n : ℕ) : AN.SingHom.Chain n Y →ₗ[ℤ] singularChain ℤ Y n :=
  Finsupp.lmapDomain ℤ ℤ (anToHaSimplex n)

def haToAnChain (n : ℕ) : singularChain ℤ Y n →ₗ[ℤ] AN.SingHom.Chain n Y :=
  Finsupp.lmapDomain ℤ ℤ (haToAnSimplex n)

theorem anToHaChain_single (n : ℕ) (σ : AN.SingHom.Simplex n Y) (m : ℤ) :
    anToHaChain n (Finsupp.single σ m) = single ℤ (anToHaSimplex n σ) m := by
  show Finsupp.mapDomain (anToHaSimplex n) (Finsupp.single σ m) = _
  exact Finsupp.mapDomain_single

theorem haToAnChain_single (n : ℕ) (σ : C(Pt n, Y)) (m : ℤ) :
    haToAnChain n (single ℤ σ m) = Finsupp.single (haToAnSimplex n σ) m := by
  show Finsupp.mapDomain (haToAnSimplex n) (Finsupp.single σ m) = _
  exact Finsupp.mapDomain_single

theorem haToAn_anToHa (n : ℕ) (c : AN.SingHom.Chain n Y) :
    haToAnChain n (anToHaChain n c) = c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsingle σ m =>
    rw [anToHaChain_single, haToAnChain_single, haToAn_anToHa_simplex]

theorem anToHa_haToAn (n : ℕ) (c : singularChain ℤ Y n) :
    anToHaChain n (haToAnChain n c) = c := by
  refine chain_induction ℤ n (P := fun c => anToHaChain n (haToAnChain n c) = c)
    (by simp only [map_zero])
    (fun a b ha hb => by simp only [map_add, ha, hb])
    (fun σ m => ?_) c
  dsimp only
  rw [haToAnChain_single, anToHaChain_single, anToHa_haToAn_simplex]

theorem anToHaChain_boundaryPos (n : ℕ) (c : AN.SingHom.Chain (n + 1) Y) :
    bd ℤ n (anToHaChain (n + 1) c) = anToHaChain n (AN.SingHom.boundaryPos n c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsingle σ m =>
    rw [anToHaChain_single, bd_single', AN.SingHom.boundaryPos_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [anToHaChain_single, ← single_eq_smul]
    congr 1
    refine ContinuousMap.ext fun x => ?_
    show σ (simplexMapInv (n + 1) (coface n i x)) = σ (AN.SingHom.faceMap n i (simplexMapInv n x))
    rw [simplexMapInv_coface]

theorem haToAnChain_bd (n : ℕ) (c : singularChain ℤ Y (n + 1)) :
    AN.SingHom.boundaryPos n (haToAnChain (n + 1) c) = haToAnChain n (bd ℤ n c) := by
  have h := congrArg (haToAnChain n) (anToHaChain_boundaryPos n (haToAnChain (n + 1) c))
  rw [anToHa_haToAn, haToAn_anToHa] at h
  exact h.symm

theorem anToHaChain_push (f : C(Y, Z)) (n : ℕ) (c : AN.SingHom.Chain n Y) :
    push ℤ n f (anToHaChain n c) = anToHaChain n (AN.SingHom.pushChain f n c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsingle σ m =>
    rw [anToHaChain_single, push_single, AN.SingHom.pushChain_single, anToHaChain_single]
    rfl

theorem anToHaChain_mem_supp (A : Set Y) (n : ℕ) {c : AN.SingHom.Chain n Y}
    (hc : c ∈ AN.SingHom.relChains A n) : anToHaChain n c ∈ supp ℤ A n := by
  have h : (AN.SingHom.relChains A n).map (anToHaChain n) ≤ supp ℤ A n := by
    unfold AN.SingHom.relChains anToHaChain supp
    rw [Finsupp.lmapDomain_supported]
    refine Finsupp.supported_mono ?_
    rintro _ ⟨σ, hσ, rfl⟩ _ ⟨p, rfl⟩
    exact hσ ⟨simplexMapInv n p, rfl⟩
  exact h ⟨c, hc, rfl⟩

theorem haToAnChain_mem_relChains (A : Set Y) (n : ℕ) {c : singularChain ℤ Y n}
    (hc : c ∈ supp ℤ A n) : haToAnChain n c ∈ AN.SingHom.relChains A n := by
  have h : (supp ℤ A n).map (haToAnChain n) ≤ AN.SingHom.relChains A n := by
    unfold AN.SingHom.relChains haToAnChain supp
    rw [Finsupp.lmapDomain_supported]
    refine Finsupp.supported_mono ?_
    rintro _ ⟨σ, hσ, rfl⟩ _ ⟨p, rfl⟩
    exact hσ ⟨WT.simplexMap n p, rfl⟩
  exact h ⟨c, hc, rfl⟩

/-! ## Natural bijection on degree-2 relative homology -/

theorem anCycle_to_haCycle (A : Set Y) {c : AN.SingHom.Chain 2 Y}
    (hc : c ∈ AN.SingHom.relCycles A 2) :
    (singularPair ℤ A).d 2 ((ComplexShape.down ℕ).next 2)
      ((singularPairProj ℤ A).f 2 (anToHaChain 2 c)) = 0 := by
  rw [ChainComplex.next_nat_succ 1, proj_d, anToHaChain_boundaryPos, proj_eq_zero]
  exact anToHaChain_mem_supp A 1 hc

/-- Map from `AN.SingHom.relHomology 2 Y A` to `(HA.singularPair ℤ A).homology 2`. -/
def anRelToHa2 (A : Set Y) : AN.SingHom.relHomology 2 Y A → (singularPair ℤ A).homology 2 :=
  fun x => Quotient.liftOn' x
    (fun c : ↥(AN.SingHom.relCycles A 2) =>
      (singularPair ℤ A).homologyπ 2
        (Classical.choose (lift_cycle (singularPair ℤ A) 2
          ((singularPairProj ℤ A).f 2 (anToHaChain 2 c.1))
          (anCycle_to_haCycle A c.2))))
    (fun c₁ c₂ hrel => by
      have hsub : c₁.1 - c₂.1 ∈ AN.SingHom.relBoundaries A 2 :=
        (Submodule.quotientRel_def ((AN.SingHom.relBoundaries A 2).comap
          (AN.SingHom.relCycles A 2).subtype)).1 hrel
      obtain ⟨b, ⟨d, rfl⟩, a, ha, heq⟩ := Submodule.mem_sup.1 hsub
      set z₁ := Classical.choose (lift_cycle (singularPair ℤ A) 2
        ((singularPairProj ℤ A).f 2 (anToHaChain 2 c₁.1)) (anCycle_to_haCycle A c₁.2))
      set z₂ := Classical.choose (lift_cycle (singularPair ℤ A) 2
        ((singularPairProj ℤ A).f 2 (anToHaChain 2 c₂.1)) (anCycle_to_haCycle A c₂.2))
      have hz₁ : (singularPair ℤ A).iCycles 2 z₁ =
          (singularPairProj ℤ A).f 2 (anToHaChain 2 c₁.1) :=
        Classical.choose_spec (lift_cycle (singularPair ℤ A) 2 _ (anCycle_to_haCycle A c₁.2))
      have hz₂ : (singularPair ℤ A).iCycles 2 z₂ =
          (singularPairProj ℤ A).f 2 (anToHaChain 2 c₂.1) :=
        Classical.choose_spec (lift_cycle (singularPair ℤ A) 2 _ (anCycle_to_haCycle A c₂.2))
      rw [← sub_eq_zero, ← map_sub, homologyπ_eq_zero]
      refine ⟨(singularPairProj ℤ A).f 3 (anToHaChain 3 d), ?_⟩
      rw [map_sub, hz₁, hz₂, ← map_sub, ← map_sub, ← heq, map_add, map_add,
        (proj_eq_zero ℤ A 2 _).2 (anToHaChain_mem_supp A 2 ha), add_zero, proj_d,
        anToHaChain_boundaryPos]
      rfl)

theorem anRelToHa2_apply (A : Set Y) {c : AN.SingHom.Chain 2 Y}
    (hc : c ∈ AN.SingHom.relCycles A 2) (z : (singularPair ℤ A).cycles 2)
    (hz : (singularPair ℤ A).iCycles 2 z = (singularPairProj ℤ A).f 2 (anToHaChain 2 c)) :
    anRelToHa2 A (AN.SingHom.relClass c hc) = (singularPair ℤ A).homologyπ 2 z := by
  unfold anRelToHa2 AN.SingHom.relClass
  change (singularPair ℤ A).homologyπ 2 _ = _
  congr 1
  apply (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono ((singularPair ℤ A).iCycles 2))
  exact (Classical.choose_spec (lift_cycle (singularPair ℤ A) 2 _ (anCycle_to_haCycle A hc))).trans
    hz.symm

theorem anRelToHa2_bijective (A : Set Y) : Function.Bijective (anRelToHa2 (Y := Y) A) := by
  constructor
  · intro x₁ x₂ hx
    obtain ⟨⟨c₁, hc₁⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x₁
    obtain ⟨⟨c₂, hc₂⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x₂
    obtain ⟨z₁, hz₁⟩ := lift_cycle (singularPair ℤ A) 2
      ((singularPairProj ℤ A).f 2 (anToHaChain 2 c₁)) (anCycle_to_haCycle A hc₁)
    obtain ⟨z₂, hz₂⟩ := lift_cycle (singularPair ℤ A) 2
      ((singularPairProj ℤ A).f 2 (anToHaChain 2 c₂)) (anCycle_to_haCycle A hc₂)
    change anRelToHa2 A (AN.SingHom.relClass c₁ hc₁) =
      anRelToHa2 A (AN.SingHom.relClass c₂ hc₂) at hx
    rw [anRelToHa2_apply A hc₁ z₁ hz₁, anRelToHa2_apply A hc₂ z₂ hz₂] at hx
    have h0 : (singularPair ℤ A).homologyπ 2 (z₁ - z₂) = 0 := by
      rw [map_sub, hx, sub_self]
    obtain ⟨w, hw⟩ := (homologyπ_eq_zero (singularPair ℤ A) 2 (z₁ - z₂)).1 h0
    obtain ⟨b, rfl⟩ := proj_surjective ℤ A 3 w
    rw [proj_d, map_sub, hz₁, hz₂, ← map_sub, ← sub_eq_zero, ← map_sub, proj_eq_zero] at hw
    have hmem : haToAnChain 2 (bd ℤ 2 b - (anToHaChain 2 c₁ - anToHaChain 2 c₂)) ∈
        AN.SingHom.relChains A 2 :=
      haToAnChain_mem_relChains A 2 hw
    rw [map_sub, map_sub, haToAn_anToHa, haToAn_anToHa, ← haToAnChain_bd] at hmem
    refine (Submodule.Quotient.eq _).2 ?_
    change c₁ - c₂ ∈ AN.SingHom.relBoundaries A 2
    have heq : c₁ - c₂ = AN.SingHom.boundary 3 (haToAnChain 3 b) +
        (-(AN.SingHom.boundaryPos 2 (haToAnChain 3 b) - (c₁ - c₂))) := by
      show c₁ - c₂ = AN.SingHom.boundaryPos 2 (haToAnChain 3 b) + _
      abel
    rw [heq]
    exact Submodule.add_mem_sup ⟨haToAnChain 3 b, rfl⟩ (Submodule.neg_mem _ hmem)
  · intro y
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
      (inferInstance : Epi ((singularPair ℤ A).homologyπ 2)) y
    obtain ⟨c_ha, hc_ha⟩ := proj_surjective ℤ A 2 ((singularPair ℤ A).iCycles 2 z)
    have hbd : (singularPair ℤ A).d 2 1 ((singularPairProj ℤ A).f 2 c_ha) = 0 := by
      rw [hc_ha]
      exact congrArg (fun g : (singularPair ℤ A).cycles 2 ⟶ (singularPair ℤ A).X 1 => g z)
        ((singularPair ℤ A).iCycles_d 2 1)
    rw [proj_d, proj_eq_zero] at hbd
    have hc : haToAnChain 2 c_ha ∈ AN.SingHom.relCycles A 2 := by
      show AN.SingHom.boundaryPos 1 (haToAnChain 2 c_ha) ∈ AN.SingHom.relChains A 1
      rw [haToAnChain_bd]
      exact haToAnChain_mem_relChains A 1 hbd
    refine ⟨AN.SingHom.relClass (haToAnChain 2 c_ha) hc, ?_⟩
    exact anRelToHa2_apply A hc z (by rw [anToHa_haToAn, hc_ha])

theorem anRelToHa2_natural (f : C(Y, Z)) {A : Set Y} {B : Set Z} (hf : Set.MapsTo f A B)
    (x : AN.SingHom.relHomology 2 Y A) :
    anRelToHa2 B (AN.SingHom.relMap f hf 2 x) =
      HomologicalComplex.homologyMap (pairMap ℤ A B f hf) 2 (anRelToHa2 A x) := by
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨z, hz⟩ := lift_cycle (singularPair ℤ A) 2
    ((singularPairProj ℤ A).f 2 (anToHaChain 2 c)) (anCycle_to_haCycle A hc)
  change anRelToHa2 B (AN.SingHom.relMap f hf 2 (AN.SingHom.relClass c hc)) =
    HomologicalComplex.homologyMap (pairMap ℤ A B f hf) 2 (anRelToHa2 A (AN.SingHom.relClass c hc))
  rw [anRelToHa2_apply A hc z hz]
  have nat := congrArg (fun g : (singularPair ℤ A).cycles 2 ⟶ (singularPair ℤ B).homology 2 => g z)
    (HomologicalComplex.homologyπ_naturality (pairMap ℤ A B f hf) 2)
  change HomologicalComplex.homologyMap (pairMap ℤ A B f hf) 2
      ((singularPair ℤ A).homologyπ 2 z) =
    (singularPair ℤ B).homologyπ 2
      (HomologicalComplex.cyclesMap (pairMap ℤ A B f hf) 2 z) at nat
  rw [nat]
  refine anRelToHa2_apply B (AN.SingHom.pushChain_relCycles f hf 2 hc)
    (HomologicalComplex.cyclesMap (pairMap ℤ A B f hf) 2 z) ?_
  have hi := congrArg (fun g : (singularPair ℤ A).cycles 2 ⟶ (singularPair ℤ B).X 2 => g z)
    (HomologicalComplex.cyclesMap_i (pairMap ℤ A B f hf) 2)
  change (singularPair ℤ B).iCycles 2
      (HomologicalComplex.cyclesMap (pairMap ℤ A B f hf) 2 z) =
    (pairMap ℤ A B f hf).f 2 ((singularPair ℤ A).iCycles 2 z) at hi
  rw [hi, hz, pairMap_proj_apply, anToHaChain_push]

end ChainIso

/-! ## Vanishing of positive homology for spaces retracting to discrete spaces -/

theorem supp_empty_eq_bot {X : Type} [TopologicalSpace X] (n : ℕ)
    (c : singularChain ℤ X n) (hc : c ∈ supp ℤ (∅ : Set X) n) : c = 0 := by
  have h' := (Finsupp.mem_supported ℤ (c : C(Pt n, X) →₀ ℤ)).mp hc
  refine Finsupp.ext (α := C(Pt n, X)) (M := ℤ) fun σ => ?_
  by_contra hne
  have hmem : σ ∈ (c : C(Pt n, X) →₀ ℤ).support := Finsupp.mem_support_iff.mpr hne
  have hsub : Set.range σ ⊆ (∅ : Set X) := h' hmem
  exact hsub ⟨vertexPt (0 : Fin (n + 1)), rfl⟩

/-- If `Y` deformation retracts onto a discrete space `D`, then every `(j + 1)`-cycle in
`singularChain ℤ Y` is a boundary. -/
theorem vanish_of_retract_discrete {Y D : Type} [TopologicalSpace Y] [TopologicalSpace D]
    [DiscreteTopology D] (s : C(D, Y)) (r : C(Y, D)) (hrs : ∀ d, r (s d) = d)
    (H : C(Y × unitInterval, Y)) (h0 : ∀ y, H (y, 0) = y) (h1 : ∀ y, H (y, 1) = s (r y))
    (j : ℕ) (c : singularChain ℤ Y (j + 1)) (hc : bd ℤ j c = 0) :
    ∃ b : singularChain ℤ Y (j + 2), bd ℤ (j + 1) b = c := by
  have hbij := homotopy_bij (R := ℤ) (∅ : Set Y) (∅ : Set D) s r
    (fun _ h => h.elim) (fun _ h => h.elim) hrs H h0 h1 (fun _ h _ => h.elim) (j + 1)
  have hD_zero : ∀ z : (singularPair ℤ (∅ : Set D)).homology (j + 1), z = 0 := by
    intro z
    obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
      (inferInstance : Epi ((singularPair ℤ (∅ : Set D)).homologyπ (j + 1))) z
    rw [homologyπ_eq_zero]
    have hw : (singularPair ℤ (∅ : Set D)).d (j + 1) j
        ((singularPair ℤ (∅ : Set D)).iCycles (j + 1) w) = 0 :=
      congrArg (fun g : (singularPair ℤ (∅ : Set D)).cycles (j + 1) ⟶
          (singularPair ℤ (∅ : Set D)).X j => g w)
        ((singularPair ℤ (∅ : Set D)).iCycles_d (j + 1) j)
    exact discrete_exact (R := ℤ) (∅ : Set D) j _ hw
  have hY_zero : ∀ z : (singularPair ℤ (∅ : Set Y)).homology (j + 1), z = 0 := by
    intro z
    obtain ⟨w, rfl⟩ := hbij.2 z
    rw [hD_zero w, map_zero]
  have hcyc : (singularPair ℤ (∅ : Set Y)).d (j + 1) ((ComplexShape.down ℕ).next (j + 1))
      ((singularPairProj ℤ (∅ : Set Y)).f (j + 1) c) = 0 := by
    rw [ChainComplex.next_nat_succ j, proj_d, hc, map_zero]
  obtain ⟨z, hz⟩ := lift_cycle (singularPair ℤ (∅ : Set Y)) (j + 1)
    ((singularPairProj ℤ (∅ : Set Y)).f (j + 1) c) hcyc
  have hz0 : (singularPair ℤ (∅ : Set Y)).homologyπ (j + 1) z = 0 := hY_zero _
  obtain ⟨w, hw⟩ := (homologyπ_eq_zero (singularPair ℤ (∅ : Set Y)) (j + 1) z).1 hz0
  obtain ⟨b, rfl⟩ := proj_surjective ℤ (∅ : Set Y) (j + 2) w
  rw [proj_d, hz, ← sub_eq_zero, ← map_sub, proj_eq_zero] at hw
  exact ⟨b, sub_eq_zero.1 (supp_empty_eq_bot (j + 1) _ hw)⟩

/-! ## Pair isomorphism `H₂(X, ∅) → H₂(X, U)` when `H₁(U) = H₂(U) = 0` -/

theorem pair_rel_bijective_of_vanish {X : Type} [TopologicalSpace X] (U : Set X)
    (h1 : ∀ a : singularChain ℤ U 1, bd ℤ 0 a = 0 →
      ∃ b : singularChain ℤ U 2, bd ℤ 1 b = a)
    (h2 : ∀ a : singularChain ℤ U 2, bd ℤ 1 a = 0 →
      ∃ e : singularChain ℤ U 3, bd ℤ 2 e = a) :
    Function.Bijective (HomologicalComplex.homologyMap
      (pairMap ℤ (∅ : Set X) U (ContinuousMap.id X) (fun _ h => h.elim)) 2) := by
  have push_inj : ∀ (m : ℕ) (a : singularChain ℤ U m),
      push ℤ m (incl U) a = 0 → a = 0 := by
    intro m a ha
    have hmem : push ℤ m (incl U) a ∈ supp ℤ (∅ : Set X) m := by rw [ha]; exact zero_mem _
    have hsub := supp_reflect ℤ U (∅ : Set X) m a hmem
    have hempty : (Subtype.val ⁻¹' (∅ : Set X) : Set U) = ∅ := rfl
    rw [hempty] at hsub
    exact supp_empty_eq_bot m a hsub
  apply homology_bijective
  · intro y hy
    obtain ⟨c, rfl⟩ := proj_surjective ℤ U 2 y
    rw [ChainComplex.next_nat_succ 1, proj_d, proj_eq_zero] at hy
    obtain ⟨a, ha⟩ := supp_le_range ℤ U 1 hy
    have hbd_a : bd ℤ 0 a = 0 := by
      apply push_inj 0
      rw [← push_bd, ha, bd_bd]
    obtain ⟨b, hb⟩ := h1 a hbd_a
    refine ⟨(singularPairProj ℤ (∅ : Set X)).f 2 (c - push ℤ 2 (incl U) b), ?_, 0, ?_⟩
    · rw [ChainComplex.next_nat_succ 1, proj_d, map_sub, push_bd, hb, ha, sub_self, map_zero]
    · rw [map_zero, pairMap_proj_apply, push_id, map_sub, sub_sub_cancel,
        (proj_eq_zero ℤ U 2 _).2 (push_mem_supp ℤ U 2 b)]
  · intro x hx hw
    obtain ⟨c, rfl⟩ := proj_surjective ℤ (∅ : Set X) 2 x
    rw [ChainComplex.next_nat_succ 1, proj_d, proj_eq_zero] at hx
    have hc0 : bd ℤ 1 c = 0 := supp_empty_eq_bot 1 _ hx
    obtain ⟨w, hw⟩ := hw
    obtain ⟨b, rfl⟩ := proj_surjective ℤ U 3 w
    rw [proj_d, pairMap_proj_apply, push_id, ← sub_eq_zero, ← map_sub, proj_eq_zero] at hw
    obtain ⟨a, ha⟩ := supp_le_range ℤ U 2 hw
    have hbd_a : bd ℤ 1 a = 0 := by
      apply push_inj 1
      rw [← push_bd, ha, map_sub, bd_bd, hc0, sub_zero]
    obtain ⟨e, he⟩ := h2 a hbd_a
    refine ⟨(singularPairProj ℤ (∅ : Set X)).f 3 (b - push ℤ 3 (incl U) e), ?_⟩
    rw [proj_d, map_sub, push_bd, he, ha]
    have hsub : bd ℤ 2 b - (bd ℤ 2 b - c) = c := by abel
    rw [hsub]

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseGluing

end
