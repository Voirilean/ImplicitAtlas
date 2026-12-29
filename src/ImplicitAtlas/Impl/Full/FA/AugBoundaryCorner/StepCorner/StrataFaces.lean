import ImplicitAtlas.Specs.Full.VA.CellStrata
import ImplicitAtlas.Specs.Full.VA.StratumTotal
import ImplicitAtlas.Specs.Full.VA.BoundaryPartial
import ImplicitAtlas.Impl.Full.HA.SmallChains.Mesh
import ImplicitAtlas.Impl.Full.VA.DeformationCharts.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.Basic
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.DiagQiso

/-!
# Stratified deformation subsets, face/off-support vanishing, and slice retraction

For a closed stratum `A1 := closedAtlas SA hv s1` and any downward-closed subset
`D ⊆ {r : S | r < s1}`:
1. Defines `strataDeform SA hv s1 D I J ⊆ VA.deform A1 I J`, its slice `strataSlice`,
   its equivariant twisted chain complexes `strataChains` and diagram `strataDiagram`,
   and the natural monomorphic inclusion `strataDiagram D ⟶ strataDiagram D'` for `D ⊆ D'`.
2. Proves `faces_exact_strata` and `off_exact_strata` in all degrees using
   `SA.stratified_lifts` + `DeformationCharts.exists_param` + finite Mayer-Vietoris on
   bounded compact subsets `Y_M`, without requiring `strataDeform` to be a manifold.
3. Deduces `iota_bij_strata` (slice inclusion is a homology isomorphism in all degrees).
4. Proves `virtualRel_pointK_acyclic`: at any `x ∈ A.boundary`, `virtualRel A R hU (pointK x)`
   is acyclic in all degrees `q : ℤ`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Set
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.PartialPurity ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.HA.PureGluingProof
open ImplicitAtlas.Impl.Full.VA.PartialPurity
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off
open scoped Classical

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.StrataFaces

/-! ## Section 1: Elementary exactness and finite Mayer-Vietoris for pairs -/

section ExPairMV

variable (R : Type) [CommRing R]

/-- Relative chains on `(Y, S)` have trivial homology in all degrees `m : ℕ`. -/
def ExPair {Y : Type} [TopologicalSpace Y] (S : Set Y) : Prop :=
  ∀ (m : ℕ) (z : singularChain R Y m), Cyc R S m z →
    ∃ w : singularChain R Y (m + 1), z - bd R m w ∈ supp R S m

theorem exPair_univ {Y : Type} [TopologicalSpace Y] : ExPair R (Set.univ : Set Y) := by
  intro m z _
  refine ⟨0, ?_⟩
  rw [map_zero, sub_zero]
  refine chain_induction R m (P := fun c => c ∈ supp R (Set.univ : Set Y) m)
    (zero_mem _) (fun _ _ hx hy => add_mem hx hy) (fun σ r => ?_) z
  exact single_mem_supp R (Set.subset_univ _) r

theorem exPair_of_subsingleton {Y : Type} [TopologicalSpace Y] {S : Set Y}
    (h : ∀ m : ℕ, Subsingleton ((singularPair R S).homology m)) : ExPair R S := by
  intro m z hz
  have h0 : cls (R := R) S m z hz = 0 := (h m).elim _ _
  exact (cls_zero_iff (R := R) S m z hz).mp h0

theorem subsingleton_of_exPair {Y : Type} [TopologicalSpace Y] {S : Set Y}
    (h : ExPair R S) (m : ℕ) : Subsingleton ((singularPair R S).homology m) := by
  refine ⟨fun a b => ?_⟩
  have h0 : ∀ x : (singularPair R S).homology m, x = 0 := by
    intro x
    obtain ⟨z, hz, rfl⟩ := cls_surj (R := R) S m x
    exact (cls_zero_iff (R := R) S m z hz).mpr (h m z hz)
  rw [h0 a, h0 b]

theorem mem_supp_inter {Y : Type} [TopologicalSpace Y] {A B : Set Y} {m : ℕ}
    {x : singularChain R Y m} (hxA : x ∈ supp R A m) (hxB : x ∈ supp R B m) :
    x ∈ supp R (A ∩ B) m := by
  -- Every simplex in `x.support` lies in both `A` and `B`.
  have hsupp : ∀ (S : Set Y) (c : singularChain R Y m),
      c ∈ supp R S m → ∀ σ ∈ c.support, Set.range (DFunLike.coe (F := C(Pt m, Y)) σ) ⊆ S := by
    intro S c hc
    have hle : supp R S m ≤ Finsupp.supported R R
        {σ : C(Pt m, Y) | Set.range (σ : Pt m → Y) ⊆ S} := by
      refine supp_le_of_single R _ (fun σ hσ => ?_)
      exact (Finsupp.mem_supported R _).mpr (by
        intro τ hτ
        rw [Finset.mem_coe, Finsupp.mem_support_iff] at hτ
        have hτ' : τ = σ := by
          by_contra hne
          exact hτ (Finsupp.single_eq_of_ne (Ne.symm hne))
        subst hτ'
        exact hσ)
    exact fun σ hσ => ((Finsupp.mem_supported R _).mp (hle hc)) hσ
  have hAB : ∀ σ ∈ x.support, Set.range (DFunLike.coe (F := C(Pt m, Y)) σ) ⊆ A ∩ B := fun σ hσ =>
    Set.subset_inter (hsupp A x hxA σ hσ) (hsupp B x hxB σ hσ)
  let x' : Finsupp (C(Pt m, Y)) R := x
  change x' ∈ supp R (A ∩ B) m
  rw [← Finsupp.sum_single x']
  refine Submodule.sum_mem _ fun σ hσ => ?_
  exact single_mem_supp R (hAB σ hσ) (x' σ)

theorem Hm_zero_of_mapsTo_all {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B)
    (hall : ∀ x : X, f x ∈ B) (n : ℕ) (u : (singularPair R A).homology n) :
    Hm R A B f hf n u = 0 := by
  obtain ⟨z, hz, rfl⟩ := cls_surj (R := R) A n u
  rw [Hm_cls, cls_zero_iff]
  refine ⟨0, ?_⟩
  rw [map_zero, sub_zero]
  refine chain_induction R n (P := fun c => push R n f c ∈ supp R B n)
    (by dsimp only; rw [map_zero]; exact zero_mem _)
    (fun _ _ hx hy => by dsimp only at hx hy ⊢; rw [map_add]; exact add_mem hx hy)
    (fun σ r => ?_) z
  dsimp only
  rw [push_single]
  exact single_mem_supp R (fun y ⟨t, ht⟩ => ht ▸ hall (σ t)) r

/-- If a closed set `L ⊆ U` (open) has a homotopy `H : U × [0,1] → Y` starting at `incl U`
that immediately leaves `L` for all `s > 0`, then `ExPair R Lᶜ`. -/
theorem exPair_of_pushOff {Y : Type} [TopologicalSpace Y] {L U : Set Y}
    (hL : IsClosed L) (hU : IsOpen U) (hLU : L ⊆ U)
    (H : C(U × unitInterval, Y))
    (hH0 : ∀ z : U, H (z, 0) = z.val)
    (hHpos : ∀ (z : U) (s : unitInterval), s ≠ 0 → H (z, s) ∉ L) :
    ExPair R Lᶜ := by
  refine exPair_of_subsingleton R fun m => ⟨fun a b => ?_⟩
  have hinc : Set.MapsTo (incl U) (Subtype.val ⁻¹' Lᶜ : Set U) Lᶜ := fun _ h => h
  have hbij := closedExcision R U L hU hL hLU m hinc
  let g1 : C(U, Y) := ⟨fun z => H (z, 1), H.continuous.comp (continuous_id.prod_mk continuous_const)⟩
  have hg1 : Set.MapsTo g1 (Subtype.val ⁻¹' Lᶜ : Set U) Lᶜ := fun z _ => hHpos z 1 one_ne_zero
  have hHmaps : ∀ (z : U), z ∈ (Subtype.val ⁻¹' Lᶜ : Set U) → ∀ s : unitInterval, H (z, s) ∈ Lᶜ := by
    intro z hz s
    by_cases hs : s = 0
    · rw [hs, hH0]; exact hz
    · exact hHpos z s hs
  have hzero : ∀ x : (singularPair R Lᶜ).homology m, x = 0 := by
    intro x
    obtain ⟨u, rfl⟩ := hbij.2 x
    change Hm R (Subtype.val ⁻¹' Lᶜ : Set U) Lᶜ (incl U) hinc m u = 0
    rw [Hm_homotopy (Subtype.val ⁻¹' Lᶜ : Set U) Lᶜ m H (incl U) g1 (fun z => (hH0 z).symm)
      (fun _ => rfl) hHmaps hinc hg1 u]
    exact Hm_zero_of_mapsTo_all R g1 hg1 (fun z => hHpos z 1 one_ne_zero) m u
  rw [hzero a, hzero b]

/-- Elementary Mayer-Vietoris for `ExPair`: if `A, B` are open and `ExPair` holds for
`A`, `B`, and `A ∪ B`, then `ExPair` holds for `A ∩ B`. -/
theorem exPair_inter_of_open {Y : Type} [TopologicalSpace Y] {A B : Set Y}
    (hA : IsOpen A) (hB : IsOpen B)
    (heA : ExPair R A) (heB : ExPair R B) (heAB : ExPair R (A ∪ B)) :
    ExPair R (A ∩ B) := by
  intro m z hz
  obtain ⟨wA, hwA⟩ := heA m z (cyc_mono Set.inter_subset_left hz)
  obtain ⟨wB, hwB⟩ := heB m z (cyc_mono Set.inter_subset_right hz)
  let u : singularChain R Y (m + 1) := wA - wB
  have hdu : bd R m u = (z - bd R m wB) - (z - bd R m wA) := by
    dsimp [u]; rw [map_sub]; abel
  have huc : Cyc R (A ∪ B) (m + 1) u := by
    rw [cyc_succ, hdu]
    exact sub_mem (supp_mono' Set.subset_union_right m hwB) (supp_mono' Set.subset_union_left m hwA)
  obtain ⟨v, hv⟩ := heAB (m + 1) u huc
  -- Pull `u - bd v` into `↥(A ∪ B)` and apply `smallSimplices_boundary`.
  obtain ⟨t, ht⟩ := supp_le_range R (A ∪ B) (m + 1) hv
  let U : Set Y := A ∪ B
  let 𝒰 : Bool → Set U := fun k => bif k then (Subtype.val ⁻¹' A) else (Subtype.val ⁻¹' B)
  have hopen : ∀ k, IsOpen (𝒰 k) := by
    intro k; cases k
    · exact hB.preimage continuous_subtype_val
    · exact hA.preimage continuous_subtype_val
  have hcov : ∀ x : U, ∃ k, x ∈ 𝒰 k := by
    intro x
    rcases x.property with hx | hx
    · exact ⟨true, hx⟩
    · exact ⟨false, hx⟩
  let Small (k : ℕ) : Submodule R (singularChain R U k) :=
    Submodule.span R {y : singularChain R U k | ∃ σ : C(stdSimplex k, U),
      (∃ b : Bool, Set.range σ ⊆ 𝒰 b) ∧ y = Finsupp.single σ (1 : R)}
  have hsmall (k : ℕ) (b : Bool) : supp R (𝒰 b) k ≤ Small k :=
    supp_le_of_single R _ fun σ hσ => Submodule.subset_span ⟨σ, ⟨b, hσ⟩, rfl⟩
  -- `bd t ∈ Small m` because `push (incl U) (bd t) = (z - bd wB) - (z - bd wA)`.
  obtain ⟨tA, htA⟩ := supp_le_range R A m hwA
  obtain ⟨tB, htB⟩ := supp_le_range R B m hwB
  let incA : C(A, U) := ⟨fun x => ⟨x.val, Or.inl x.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  let incB : C(B, U) := ⟨fun x => ⟨x.val, Or.inr x.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  have hbd_eq : bd R m t = push R m incB tB - push R m incA tA := by
    have hinj_c : Function.Injective (fun τ : C(Pt m, U) => (incl U).comp τ) := fun τ₁ τ₂ h =>
      ContinuousMap.ext fun s => Subtype.val_injective (ContinuousMap.congr_fun h s)
    refine Finsupp.mapDomain_injective hinj_c ?_
    change push R m (incl U) (bd R m t) = push R m (incl U) (push R m incB tB - push R m incA tA)
    rw [← push_bd, ht, map_sub, bd_bd, sub_zero, hdu, map_sub, ← push_comp, ← push_comp]
    have eA : (incl U).comp incA = incl A := rfl
    have eB : (incl U).comp incB = incl B := rfl
    rw [eA, eB, htA, htB]
  have hdt_small : bd R m t ∈ Small m := by
    rw [hbd_eq]
    have h1 : push R m incB tB ∈ supp R (𝒰 false) m :=
      push_supp incB (fun x _ => x.property) (by
        refine chain_induction R m (P := fun c => c ∈ supp R (Set.univ : Set B) m)
          (zero_mem _) (fun _ _ hx hy => add_mem hx hy)
          (fun σ r => single_mem_supp R (Set.subset_univ _) r) tB)
    have h2 : push R m incA tA ∈ supp R (𝒰 true) m :=
      push_supp incA (fun x _ => x.property) (by
        refine chain_induction R m (P := fun c => c ∈ supp R (Set.univ : Set A) m)
          (zero_mem _) (fun _ _ hx hy => add_mem hx hy)
          (fun σ r => single_mem_supp R (Set.subset_univ _) r) tA)
    exact sub_mem (hsmall m false h1) (hsmall m true h2)
  obtain ⟨s, hs, c, htc⟩ := smallSimplices_boundary R U Bool 𝒰 hopen hcov m t hdt_small
  change t = s + bd R (m + 1) c at htc
  have hle : Small (m + 1) ≤ supp R (𝒰 true) (m + 1) ⊔ supp R (𝒰 false) (m + 1) := by
    refine Submodule.span_le.mpr ?_
    rintro y ⟨σ, ⟨b, hb⟩, rfl⟩
    cases b
    · exact Submodule.mem_sup_right (single_mem_supp R hb 1)
    · exact Submodule.mem_sup_left (single_mem_supp R hb 1)
  obtain ⟨a', ha', b', hb', hsab⟩ := Submodule.mem_sup.mp (hle hs)
  let a : singularChain R Y (m + 1) := push R (m + 1) (incl U) a'
  let b : singularChain R Y (m + 1) := push R (m + 1) (incl U) b'
  let c' : singularChain R Y (m + 2) := push R (m + 2) (incl U) c
  have ha : a ∈ supp R A (m + 1) := push_supp (incl U) (fun x hx => hx) ha'
  have hb : b ∈ supp R B (m + 1) := push_supp (incl U) (fun x hx => hx) hb'
  have hu_eq : wA - wB - bd R (m + 1) v = a + b + bd R (m + 1) c' := by
    change u - bd R (m + 1) v = _
    rw [← ht, htc, ← hsab, map_add, map_add, ← push_bd]
  refine ⟨wA - a, mem_supp_inter R ?_ ?_⟩
  · have e1 : z - bd R m (wA - a) = (z - bd R m wA) + bd R m a := by rw [map_sub]; abel
    rw [e1]
    exact add_mem hwA (bd_mem_supp R ha)
  · have e2 : bd R m (wA - a) = bd R m wB + bd R m b := by
      have h1 : wA - a = wB + b + bd R (m + 1) v + bd R (m + 1) c' := by
        rw [← sub_eq_zero]
        calc (wA - a) - (wB + b + bd R (m + 1) v + bd R (m + 1) c')
            = (wA - wB - bd R (m + 1) v) - (a + b + bd R (m + 1) c') := by abel
          _ = 0 := sub_eq_zero.mpr hu_eq
      rw [h1, map_add, map_add, map_add, bd_bd, bd_bd, add_zero, add_zero]
    have e3 : z - bd R m (wA - a) = (z - bd R m wB) - bd R m b := by rw [e2]; abel
    rw [e3]
    exact sub_mem hwB (bd_mem_supp R hb)

/-- If a closed set `K ⊆ Y` is locally covered by closed sets `B p ⊆ U p` with push-off
homotopies off `K`, then `ExPair R Kᶜ` (without requiring `K` itself to be compact!). -/
theorem exPair_of_local_pushOff {Y : Type} [TopologicalSpace Y] {K : Set Y}
    (hKcl : IsClosed K)
    (hloc : ∀ p ∈ K, ∃ (U B : Set Y), IsOpen U ∧ IsClosed B ∧ p ∈ interior B ∧ B ⊆ U ∧
      ∃ H : C(U × unitInterval, Y),
        (∀ z : U, H (z, 0) = z.val) ∧ (∀ (z : U) (s : unitInterval), s ≠ 0 → H (z, s) ∉ K)) :
    ExPair R Kᶜ := by
  choose U B hUo hBcl hpInt hBU hH using fun p : ↥K => hloc p.val p.property
  intro m z hz
  -- Compact support `S_z` of `z`
  letI : CompactSpace (Pt m) := by
    change CompactSpace {u : Fin (m + 1) → NNReal // ∑ i, u i = 1}
    apply isCompact_iff_compactSpace.mp
    refine (isCompact_Icc (a := (0 : Fin (m + 1) → NNReal)) (b := 1)).of_isClosed_subset
      (isClosed_eq (by fun_prop) continuous_const) ?_
    intro u hu
    change ∑ i, u i = 1 at hu
    refine ⟨fun i => zero_le _, fun i => ?_⟩
    change u i ≤ 1
    exact (Finset.single_le_sum (f := u) (fun j _ => zero_le _) (Finset.mem_univ i)).trans_eq hu
  let S_z : Set Y := ⋃ σ ∈ z.support, Set.range (DFunLike.coe (F := C(Pt m, Y)) σ)
  have hSz_comp : IsCompact S_z :=
    z.support.isCompact_biUnion fun σ _ => isCompact_range (σ : C(Pt m, Y)).continuous
  have hC_comp : IsCompact (K ∩ S_z) := hSz_comp.inter_left hKcl
  have hcov : K ∩ S_z ⊆ ⋃ p : ↥K, interior (B p) := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx.1⟩, hpInt ⟨x, hx.1⟩⟩
  obtain ⟨t, ht⟩ := hC_comp.elim_finite_subcover (fun p : ↥K => interior (B p))
    (fun _ => isOpen_interior) hcov
  -- Open subset `O := (K \ ⋃_{p ∈ t} interior (B p))ᶜ` containing `S_z` and `Kᶜ`.
  let O : Set Y := (K \ ⋃ p ∈ t, interior (B p))ᶜ
  have hOo : IsOpen O :=
    (hKcl.inter (isOpen_biUnion fun p _ => isOpen_interior).isClosed_compl).isOpen_compl
  have hKO_sub : Kᶜ ⊆ O := fun x hx hmem => hx hmem.1
  have hSz_sub : S_z ⊆ O := fun x hx hmem => hmem.2 (ht ⟨hmem.1, hx⟩)
  -- Inside `O`, `K_O := Subtype.val ⁻¹' K = K_O ∩ ⋃_{p ∈ t} (Subtype.val ⁻¹' B p)`.
  let K_O : Set ↥O := Subtype.val ⁻¹' K
  have hKO_cl : IsClosed K_O := hKcl.preimage continuous_subtype_val
  have hKO_eq : K_O = K_O ∩ ⋃ p ∈ t, (Subtype.val ⁻¹' B p : Set ↥O) := by
    refine Set.Subset.antisymm (fun x hx => ⟨hx, ?_⟩) Set.inter_subset_left
    have hmem : x.val ∈ ⋃ p ∈ t, interior (B p) := by
      by_contra hnot
      exact x.property ⟨hx, hnot⟩
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hmem
    exact Set.mem_iUnion₂.mpr ⟨p, hp, show x.val ∈ B p from interior_subset hxp⟩
  -- Restrict each `H p` to `(Subtype.val ⁻¹' U p : Set ↥O) × unitInterval → ↥O`.
  have hHO : ∀ p : ↥K, ∃ HO : C((Subtype.val ⁻¹' U p : Set ↥O) × unitInterval, ↥O),
      (∀ z, HO (z, 0) = z.val) ∧ (∀ z (s : unitInterval), s ≠ 0 → HO (z, s) ∉ K_O) := by
    intro p
    obtain ⟨H, hH0, hHpos⟩ := hH p
    let f_in : C((Subtype.val ⁻¹' U p : Set ↥O) × unitInterval, U p × unitInterval) :=
      ⟨fun zs => (⟨zs.1.val.val, zs.1.property⟩, zs.2),
        ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prod_mk
          continuous_snd⟩
    have hmemO : ∀ zs : (Subtype.val ⁻¹' U p : Set ↥O) × unitInterval, H (f_in zs) ∈ O := by
      intro zs
      by_cases hs : zs.2 = 0
      · have : H (f_in zs) = zs.1.val.val := by
          change H (⟨zs.1.val.val, zs.1.property⟩, zs.2) = _
          rw [hs, hH0]
        rw [this]; exact zs.1.val.property
      · exact hKO_sub (hHpos ⟨zs.1.val.val, zs.1.property⟩ zs.2 hs)
    refine ⟨⟨fun zs => ⟨H (f_in zs), hmemO zs⟩, (H.continuous.comp f_in.continuous).subtype_mk _⟩,
      fun z => Subtype.ext (hH0 ⟨z.val.val, z.property⟩),
      fun z s hs => hHpos ⟨z.val.val, z.property⟩ s hs⟩
  -- Finite Mayer-Vietoris induction on `s : Finset ↥K` inside `O`.
  have hex_fin : ∀ s : Finset ↥K,
      ExPair R (K_O ∩ ⋃ q ∈ s, (Subtype.val ⁻¹' B q : Set ↥O))ᶜ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : (K_O ∩ ⋃ p ∈ (∅ : Finset ↥K), (Subtype.val ⁻¹' B p : Set ↥O))ᶜ = Set.univ := by simp
      rw [this]; exact exPair_univ R
    | @insert p s hp ih =>
      let L1 : Set ↥O := K_O ∩ ⋃ q ∈ s, (Subtype.val ⁻¹' B q : Set ↥O)
      let L2 : Set ↥O := K_O ∩ (Subtype.val ⁻¹' B p : Set ↥O)
      have hL1cl : IsClosed L1 :=
        hKO_cl.inter (isClosed_biUnion_finset fun q _ => (hBcl q).preimage continuous_subtype_val)
      have hL2cl : IsClosed L2 := hKO_cl.inter ((hBcl p).preimage continuous_subtype_val)
      have hUnion : (K_O ∩ ⋃ q ∈ insert p s, (Subtype.val ⁻¹' B q : Set ↥O))ᶜ = L1ᶜ ∩ L2ᶜ := by
        ext x
        simp only [L1, L2, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_iUnion,
          Finset.mem_insert, exists_prop]
        constructor
        · intro h
          refine ⟨fun ⟨hxK, q, hqs, hxq⟩ => h ⟨hxK, q, Or.inr hqs, hxq⟩,
            fun ⟨hxK, hxp⟩ => h ⟨hxK, p, Or.inl rfl, hxp⟩⟩
        · rintro ⟨h1, h2⟩ ⟨hxK, q, rfl | hqs, hxq⟩
          · exact h2 ⟨hxK, hxq⟩
          · exact h1 ⟨hxK, q, hqs, hxq⟩
      rw [hUnion]
      obtain ⟨HO, hHO0, hHOpos⟩ := hHO p
      have hUpo : IsOpen (Subtype.val ⁻¹' U p : Set ↥O) := (hUo p).preimage continuous_subtype_val
      have hL2 : ExPair R L2ᶜ :=
        exPair_of_pushOff R hL2cl hUpo
          (Set.inter_subset_right.trans (fun _ hx => hBU p hx)) HO hHO0
          (fun z s hs hmem => hHOpos z s hs hmem.1)
      have hL12 : ExPair R (L1ᶜ ∪ L2ᶜ) := by
        have heq : L1ᶜ ∪ L2ᶜ = (L1 ∩ L2)ᶜ := (Set.compl_inter L1 L2).symm
        rw [heq]
        exact exPair_of_pushOff R (hL1cl.inter hL2cl) hUpo
          (Set.inter_subset_right.trans (Set.inter_subset_right.trans (fun _ hx => hBU p hx)))
          HO hHO0 (fun z s hs hmem => hHOpos z s hs hmem.2.1)
      exact exPair_inter_of_open R hL1cl.isOpen_compl hL2cl.isOpen_compl ih hL2 hL12
  have hex_O : ExPair R K_Oᶜ := by
    rw [hKO_eq]
    exact hex_fin t
  -- Pull `z` into `O`, bound it inside `O`, and push `w_O` back to `Y`.
  have hz_suppO : z ∈ supp R O m := by
    let z' : Finsupp (C(Pt m, Y)) R := z
    change z' ∈ supp R O m
    rw [← Finsupp.sum_single z']
    refine Submodule.sum_mem _ fun σ hσ => single_mem_supp R ?_ (z' σ)
    exact (Set.subset_biUnion_of_mem hσ).trans hSz_sub
  obtain ⟨zO, hzO⟩ := supp_le_range R O m hz_suppO
  have hzOc : Cyc R K_Oᶜ m zO := cyc_incl (A := Kᶜ) (U := O) (by rw [hzO]; exact hz)
  obtain ⟨wO, hwO⟩ := hex_O m zO hzOc
  refine ⟨SmallChains.push R (m + 1) (incl O) wO, ?_⟩
  rw [SmallChains.push_bd, ← hzO, ← map_sub]
  exact push_supp (incl O) (fun _ h => h) hwO

end ExPairMV

/-! ## Section 2: Stratified deformation subsets and complexes -/

section StrataDefs

variable {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [PartialOrder S] [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ}
  (SA : StratifiedAtlas X S ι d) (hv : ClosedStratumValid SA) (s1 : S)

/-- The deformation locus over a downward-closed stratum subset `D ⊆ {r | r < s1}`. -/
def strataDeform (D : Set S) (I J : Finset ι) : Set ↥(VA.deform (closedAtlas SA hv s1) I J) :=
  {p | SA.chartLevel J p.val.2.2.val ∈ D}

theorem isClosed_strataDeform {D : Set S}
    (hD : ∀ ⦃a b : S⦄, a ≤ b → b ∈ D → a ∈ D) (I J : Finset ι) :
    IsClosed (strataDeform SA hv s1 D I J) := by
  have h1 : IsClosed ((SA.chartStratification J).level ⁻¹' D) :=
    isClosed_preimage_downward (SA.chartStratification J) hD
  exact h1.preimage (continuous_subtype_val.comp (continuous_snd.comp
    (continuous_snd.comp continuous_subtype_val)))

/-- For `D = {r | r < s1}`, `strataDeform` coincides with `VA.boundaryPart`. -/
theorem strataDeform_bd_eq (I J : Finset ι) :
    strataDeform SA hv s1 {r : S | r < s1} I J =
      VA.boundaryPart (closedAtlas SA hv s1) I J := rfl

/-- The slice `t_α = 1` inside `strataDeform`. -/
def strataSlice (D : Set S) (I J : Finset ι) : Set ↥(strataDeform SA hv s1 D I J) :=
  Subtype.val ⁻¹' sliceOne (closedAtlas SA hv s1) I J

theorem strataDeform_act_mem (D : Set S) (I J : Finset ι)
    (g : GA.Gamma (closedAtlas SA hv s1).lab Finset.univ)
    (p : ↥(VA.deform (closedAtlas SA hv s1) I J)) :
    VA.deformAct (closedAtlas SA hv s1) I J g p ∈ strataDeform SA hv s1 D I J ↔
      p ∈ strataDeform SA hv s1 D I J := by
  change SA.chartLevel J (SA.atlas.charts.act J (GA.gammaRes SA.atlas.lab (Finset.subset_univ J) g)
      p.val.2.2.val) ∈ D ↔ SA.chartLevel J p.val.2.2.val ∈ D
  rw [SA.chart_inv]

theorem strataDeform_map_mem (D : Set S) (I J : Finset ι) {I' J' : Finset ι}
    (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J)
    (p : ↥(VA.deform (closedAtlas SA hv s1) I J)) :
    VA.deformMap (closedAtlas SA hv s1) I J a b c p ∈ strataDeform SA hv s1 D I' J' ↔
      p ∈ strataDeform SA hv s1 D I J := by
  have hfoot : GA.Foot SA.atlas.transitions J' J p.val.2.2.val
      (VA.deformMap (closedAtlas SA hv s1) I J a b c p).val.2.2.val :=
    (foot_closed SA hv s1 J' J _ _).mp (VA.deform_foot_proj (closedAtlas SA hv s1) I J a b c p)
  have hlv : SA.chartLevel J p.val.2.2.val =
      SA.chartLevel J' (VA.deformMap (closedAtlas SA hv s1) I J a b c p).val.2.2.val :=
    SA.agree.2.2 J' J _ _ hfoot
  change SA.chartLevel J' _ ∈ D ↔ SA.chartLevel J _ ∈ D
  rw [hlv]

variable (R : Type) [CommRing R]

def strataSupport (D : Set S) (I J : Finset ι) (K : KSet ↥(closedStratum SA.baseStrata s1)) :
    Set ↥(strataDeform SA hv s1 D I J) :=
  Subtype.val ⁻¹' VA.supp (closedAtlas SA hv s1) I J K

def strataAct (D : Set S) (I J : Finset ι) (g : GA.Gamma (closedAtlas SA hv s1).lab Finset.univ) :
    C(↥(strataDeform SA hv s1 D I J), ↥(strataDeform SA hv s1 D I J)) where
  toFun p := ⟨VA.deformAct (closedAtlas SA hv s1) I J g p.val,
    (strataDeform_act_mem SA hv s1 D I J g p.val).mpr p.property⟩
  continuous_toFun :=
    ((VA.continuous_deformAct (closedAtlas SA hv s1) I J g).comp continuous_subtype_val).subtype_mk _

def strataChainAct (D : Set S) (I J : Finset ι) (K : KSet ↥(closedStratum SA.baseStrata s1))
    (g : GA.Gamma (closedAtlas SA hv s1).lab Finset.univ) :
    HA.singularPair R (strataSupport SA hv s1 D I J K)ᶜ ⟶
      HA.singularPair R (strataSupport SA hv s1 D I J K)ᶜ :=
  HA.pairMap R _ _ (strataAct SA hv s1 D I J g)
    (fun p hp h => hp ((VA.deformAct_mem_supp_iff (closedAtlas SA hv s1) I J g K p.val).mp h))

theorem strataChainAct_one (D : Set S) (I J : Finset ι) (K : KSet ↥(closedStratum SA.baseStrata s1)) :
    strataChainAct SA hv s1 R D I J K 1 = 𝟙 _ := by
  refine Eq.trans ?_ (HA.pairMap_id R (strataSupport SA hv s1 D I J K)ᶜ (fun _ h => h))
  exact RelativePartial.pairCongr fun p => Subtype.ext (VA.deformAct_one _ I J p.val)

theorem strataChainAct_mul (D : Set S) (I J : Finset ι) (K : KSet ↥(closedStratum SA.baseStrata s1))
    (g h : GA.Gamma (closedAtlas SA hv s1).lab Finset.univ) :
    strataChainAct SA hv s1 R D I J K (g * h) =
      strataChainAct SA hv s1 R D I J K h ≫ strataChainAct SA hv s1 R D I J K g := by
  unfold strataChainAct
  rw [HA.pairMap_comp]
  exact RelativePartial.pairCongr fun p => Subtype.ext (VA.deformAct_mul _ I J g h p.val)

def strataChains (D : Set S) (I J : Finset ι) (K : KSet ↥(closedStratum SA.baseStrata s1)) :
    ChainComplex (ModuleCat.{0} R) ℕ :=
  VA.fixedChains R (closedAtlas SA hv s1).lab Finset.univ
    (HA.singularPair R (strataSupport SA hv s1 D I J K)ᶜ)
    (strataChainAct SA hv s1 R D I J K)

def strataDeformMap (D : Set S) (I J : Finset ι) {I' J' : Finset ι}
    (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J) :
    C(↥(strataDeform SA hv s1 D I J), ↥(strataDeform SA hv s1 D I' J')) where
  toFun p := ⟨VA.deformMap (closedAtlas SA hv s1) I J a b c p.val,
    (strataDeform_map_mem SA hv s1 D I J a b c p.val).mpr p.property⟩
  continuous_toFun :=
    ((VA.deformMap (closedAtlas SA hv s1) I J a b c).continuous.comp continuous_subtype_val).subtype_mk _

def strataRawTransfer (D : Set S) (I J : Finset ι) {I' J' : Finset ι}
    (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J)
    (K : KSet ↥(closedStratum SA.baseStrata s1)) :
    HA.singularPair R (strataSupport SA hv s1 D I J K)ᶜ ⟶
      HA.singularPair R (strataSupport SA hv s1 D I' J' K)ᶜ :=
  HA.pairMap R _ _ (strataDeformMap SA hv s1 D I J a b c)
    (fun p hp hx => hp ((VA.deformMap_mem_supp_iff (closedAtlas SA hv s1) I J a b c K p.val).mp hx))

theorem strataChain_natural (D : Set S) (I J : Finset ι) {I' J' : Finset ι}
    (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J)
    (K : KSet ↥(closedStratum SA.baseStrata s1))
    (g : GA.Gamma (closedAtlas SA hv s1).lab Finset.univ) :
    strataChainAct SA hv s1 R D I J K g ≫ strataRawTransfer SA hv s1 R D I J a b c K =
      strataRawTransfer SA hv s1 R D I J a b c K ≫ strataChainAct SA hv s1 R D I' J' K g := by
  unfold strataRawTransfer strataChainAct
  rw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr fun p => Subtype.ext (VA.deformMap_equivariant _ I J a b c g p.val)

def strataChainTransfer (D : Set S) (I J : Finset ι) {I' J' : Finset ι}
    (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J)
    (K : KSet ↥(closedStratum SA.baseStrata s1)) :
    strataChains SA hv s1 R D I J K ⟶ strataChains SA hv s1 R D I' J' K :=
  VA.fixedMap R (closedAtlas SA hv s1).lab Finset.univ _ (strataChainAct SA hv s1 R D I J K)
    _ (strataChainAct SA hv s1 R D I' J' K)
    (strataRawTransfer SA hv s1 R D I J a b c K)
    (strataChain_natural SA hv s1 R D I J a b c K)

theorem strataChainTransfer_id (D : Set S) (I J : Finset ι) (h : I ⊆ J)
    (K : KSet ↥(closedStratum SA.baseStrata s1)) :
    strataChainTransfer SA hv s1 R D I J (Finset.Subset.refl I) h (Finset.Subset.refl J) K = 𝟙 _ := by
  refine Eq.trans ?_ (VA.fixedMap_id R _ _ _ _)
  apply RelativePartial.fixedCongr
  refine Eq.trans ?_ (HA.pairMap_id R (strataSupport SA hv s1 D I J K)ᶜ (fun _ h => h))
  exact RelativePartial.pairCongr fun p =>
    Subtype.ext (DFunLike.congr_fun (VA.deformMap_id _ I J h) p.val)

theorem strataChainTransfer_comp (D : Set S) (I J I' J' I'' J'' : Finset ι)
    (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J)
    (a' : I' ⊆ I'') (b' : I'' ⊆ J'') (c' : J'' ⊆ J')
    (K : KSet ↥(closedStratum SA.baseStrata s1)) :
    strataChainTransfer SA hv s1 R D I J a b c K ≫
        strataChainTransfer SA hv s1 R D I' J' a' b' c' K =
      strataChainTransfer SA hv s1 R D I J (a.trans a') b' (c'.trans c) K := by
  unfold strataChainTransfer
  rw [VA.fixedMap_comp]
  apply RelativePartial.fixedCongr
  unfold strataRawTransfer
  rw [HA.pairMap_comp]
  exact RelativePartial.pairCongr fun p =>
    Subtype.ext (VA.deformMap_comp _ I J a b c a' b' c' p.val)

/-- The regraded diagram `strataDiagram SA hv s1 R D hU K` (same shift as `bdDiagram`). -/
def strataDiagram (D : Set S) (hU : GA.UnitsAt (closedAtlas SA hv s1).lab R)
    (K : KSet ↥(closedStratum SA.baseStrata s1)) : HA.Diagram R (Finset ι) where
  obj I J _ :=
    (HA.regradeFunctor R (SA.baseStrata.dim s1 + (GA.dimE SA.atlas.lab Finset.univ : ℤ))).obj
      (strataChains SA hv s1 R D I J K)
  map {I J I' J'} _ h' a c :=
    VA.transitionWeight (closedAtlas SA hv s1).lab R hU J J' •
      (HA.regradeFunctor R (SA.baseStrata.dim s1 + (GA.dimE SA.atlas.lab Finset.univ : ℤ))).map
        (strataChainTransfer SA hv s1 R D I J a h' c K)
  map_id {I J} h := by
    simp only [VA.transitionWeight_self, one_smul, strataChainTransfer_id,
      CategoryTheory.Functor.map_id]
  map_comp {I J I' J' I'' J''} _ h' h'' a c a' c' := by
    rw [CategoryTheory.Linear.smul_comp, CategoryTheory.Linear.comp_smul, smul_smul,
      VA.transitionWeight_comp _ R hU _ _ _ c' c,
      ← CategoryTheory.Functor.map_comp, strataChainTransfer_comp]

/-- Inclusion `strataDeform D ↪ strataDeform D'` for `D ⊆ D'`. -/
def strataDeformIncl {D D' : Set S} (hDD' : D ⊆ D') (I J : Finset ι) :
    C(↥(strataDeform SA hv s1 D I J), ↥(strataDeform SA hv s1 D' I J)) where
  toFun p := ⟨p.val, hDD' p.property⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

def strataRawIncl {D D' : Set S} (hDD' : D ⊆ D') (I J : Finset ι)
    (K : KSet ↥(closedStratum SA.baseStrata s1)) :
    HA.singularPair R (strataSupport SA hv s1 D I J K)ᶜ ⟶
      HA.singularPair R (strataSupport SA hv s1 D' I J K)ᶜ :=
  HA.pairMap R _ _ (strataDeformIncl SA hv s1 hDD' I J) (fun _ h => h)

theorem strataRawIncl_injective {D D' : Set S} (hDD' : D ⊆ D') (I J : Finset ι)
    (K : KSet ↥(closedStratum SA.baseStrata s1)) (m : ℕ) :
    Function.Injective ((strataRawIncl SA hv s1 R hDD' I J K).f m).hom := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨c, rfl⟩ := proj_surjective R (strataSupport SA hv s1 D I J K)ᶜ m x
  rw [strataRawIncl, pairMap_proj_apply, proj_eq_zero] at hx
  rw [proj_eq_zero]
  have hinj : Function.Injective (strataDeformIncl SA hv s1 hDD' I J) := fun a b h =>
    Subtype.ext (congrArg (fun z : ↥(strataDeform SA hv s1 D' I J) => z.val) h)
  have hle : supp R (strataSupport SA hv s1 D' I J K)ᶜ m ≤
      Finsupp.supported R R {σ : C(Pt m, ↥(strataDeform SA hv s1 D' I J)) |
        Set.range (σ : Pt m → ↥(strataDeform SA hv s1 D' I J)) ⊆
          (strataSupport SA hv s1 D' I J K)ᶜ} :=
    supp_le_of_single R _ fun σ hσ => (Finsupp.mem_supported R _).mpr fun τ hτ => by
      rw [Finset.mem_coe, Finsupp.mem_support_iff] at hτ
      have hτ' : τ = σ := by
        by_contra hne
        exact hτ (Finsupp.single_eq_of_ne (Ne.symm hne))
      subst hτ'
      exact hσ
  have hc : ∀ σ ∈ c.support,
      Set.range (DFunLike.coe (F := C(Pt m, ↥(strataDeform SA hv s1 D I J))) σ) ⊆
        (strataSupport SA hv s1 D I J K)ᶜ := by
    intro σ hσ
    let σ' : C(Pt m, ↥(strataDeform SA hv s1 D I J)) := σ
    let c' : Finsupp (C(Pt m, ↥(strataDeform SA hv s1 D I J))) R := c
    have hmem : (strataDeformIncl SA hv s1 hDD' I J).comp σ' ∈
        (SmallChains.push R m (strataDeformIncl SA hv s1 hDD' I J) c).support := by
      have hcomp_inj : Function.Injective
          (fun τ : C(Pt m, ↥(strataDeform SA hv s1 D I J)) =>
            (strataDeformIncl SA hv s1 hDD' I J).comp τ) := fun τ₁ τ₂ h =>
        ContinuousMap.ext fun t => hinj (ContinuousMap.congr_fun h t)
      rw [Finsupp.mem_support_iff] at hσ ⊢
      let p : Finsupp (C(Pt m, ↥(strataDeform SA hv s1 D' I J))) R :=
        SmallChains.push R m (strataDeformIncl SA hv s1 hDD' I J) c
      have heval : p ((strataDeformIncl SA hv s1 hDD' I J).comp σ') = c' σ' := by
        change Finsupp.mapDomain _ c' _ = c' σ'
        exact Finsupp.mapDomain_apply hcomp_inj c' σ'
      change p ((strataDeformIncl SA hv s1 hDD' I J).comp σ') ≠ 0
      rwa [heval]
    have hrange := ((Finsupp.mem_supported R _).mp (hle hx)) hmem
    rintro _ ⟨t, rfl⟩
    exact hrange ⟨t, rfl⟩
  let c' : Finsupp (C(Pt m, ↥(strataDeform SA hv s1 D I J))) R := c
  change c' ∈ Impl.LocalExcision.supp R _ m
  rw [← Finsupp.sum_single c']
  exact Submodule.sum_mem _ fun σ hσ => single_mem_supp R (hc σ hσ) (c' σ)

def strataDiagramIncl {D D' : Set S} (hDD' : D ⊆ D')
    (hU : GA.UnitsAt (closedAtlas SA hv s1).lab R)
    (K : KSet ↥(closedStratum SA.baseStrata s1)) :
    HA.DiagramHom (strataDiagram SA hv s1 R D hU K) (strataDiagram SA hv s1 R D' hU K) where
  app I J _ :=
    (HA.regradeFunctor R (SA.baseStrata.dim s1 + (GA.dimE SA.atlas.lab Finset.univ : ℤ))).map
      (VA.fixedMap R (closedAtlas SA hv s1).lab Finset.univ _ (strataChainAct SA hv s1 R D I J K)
        _ (strataChainAct SA hv s1 R D' I J K)
        (strataRawIncl SA hv s1 R hDD' I J K)
        (fun g => by
          unfold strataChainAct strataRawIncl
          rw [HA.pairMap_comp, HA.pairMap_comp]; rfl))
  naturality {I J I' J'} _ h' a c := by
    dsimp [strataDiagram]
    rw [CategoryTheory.Linear.comp_smul, CategoryTheory.Linear.smul_comp]
    congr 1
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    congr 1
    unfold strataChainTransfer
    rw [VA.fixedMap_comp, VA.fixedMap_comp]
    apply RelativePartial.fixedCongr
    unfold strataRawTransfer strataRawIncl
    rw [HA.pairMap_comp, HA.pairMap_comp]; rfl

theorem strataDiagramIncl_injective {D D' : Set S} (hDD' : D ⊆ D')
    (hU : GA.UnitsAt (closedAtlas SA hv s1).lab R)
    (K : KSet ↥(closedStratum SA.baseStrata s1))
    (I J : Finset ι) (hIJ : I ⊆ J) (q : ℤ) :
    Function.Injective (((strataDiagramIncl SA hv s1 R hDD' hU K).app I J hIJ).f q).hom := by
  obtain ⟨e⟩ := obsLine_free (closedAtlas SA hv s1).lab Finset.univ R
  let θ : Module.Dual R (GA.ObsLine (closedAtlas SA hv s1).lab Finset.univ R) ≃ₗ[R] R :=
    e.symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R)
  have hu := unit_card (closedAtlas SA hv s1) R hU
  let f := VA.fixedMap R (closedAtlas SA hv s1).lab Finset.univ _
    (strataChainAct SA hv s1 R D I J K) _ (strataChainAct SA hv s1 R D' I J K)
    (strataRawIncl SA hv s1 R hDD' I J K)
    (fun g => by unfold strataChainAct strataRawIncl; rw [HA.pairMap_comp, HA.pairMap_comp]; rfl)
  let inD := fixedIncl R (closedAtlas SA hv s1).lab Finset.univ _
    (strataChainAct SA hv s1 R D I J K) θ
  let inD' := fixedIncl R (closedAtlas SA hv s1).lab Finset.univ _
    (strataChainAct SA hv s1 R D' I J K) θ
  let avD := fixedAvg R (closedAtlas SA hv s1).lab Finset.univ _
    (strataChainAct SA hv s1 R D I J K) θ (strataChainAct_mul SA hv s1 R D I J K) hu
  have hnat : f ≫ inD' = inD ≫ strataRawIncl SA hv s1 R hDD' I J K :=
    fixedIncl_naturality R _ _ _ _ _ _ (strataRawIncl SA hv s1 R hDD' I J K) θ _
  have hia : inD ≫ avD = 𝟙 _ := fixedIncl_avg R _ _ _ _ θ _ hu
  let m0 : ℤ := SA.baseStrata.dim s1 + (GA.dimE SA.atlas.lab Finset.univ : ℤ)
  have hnat_q := congrArg (fun φ => (φ.f q).hom)
    (show (HA.regradeFunctor R m0).map f ≫ (HA.regradeFunctor R m0).map inD' =
        (HA.regradeFunctor R m0).map inD ≫ (HA.regradeFunctor R m0).map
          (strataRawIncl SA hv s1 R hDD' I J K) by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hnat])
  have hia_q := congrArg (fun φ => (φ.f q).hom)
    (show (HA.regradeFunctor R m0).map inD ≫ (HA.regradeFunctor R m0).map avD = 𝟙 _ by
      rw [← CategoryTheory.Functor.map_comp, hia, CategoryTheory.Functor.map_id])
  intro x y hxy
  have hxy' : (((HA.regradeFunctor R m0).map f).f q).hom x =
      (((HA.regradeFunctor R m0).map f).f q).hom y := hxy
  have h1 : (((HA.regradeFunctor R m0).map (strataRawIncl SA hv s1 R hDD' I J K)).f q).hom
      ((((HA.regradeFunctor R m0).map inD).f q).hom x) =
      (((HA.regradeFunctor R m0).map (strataRawIncl SA hv s1 R hDD' I J K)).f q).hom
        ((((HA.regradeFunctor R m0).map inD).f q).hom y) := by
    have hx := LinearMap.congr_fun hnat_q x
    have hy := LinearMap.congr_fun hnat_q y
    dsimp [ModuleCat.hom_comp] at hx hy
    rw [← hx, ← hy, hxy']
  have h2 := regrade_injective m0 (strataRawIncl SA hv s1 R hDD' I J K)
    (strataRawIncl_injective SA hv s1 R hDD' I J K) q h1
  have hx := LinearMap.congr_fun hia_q x
  have hy := LinearMap.congr_fun hia_q y
  dsimp [ModuleCat.hom_comp] at hx hy
  rw [← hx, ← hy, h2]

private theorem totalMap_injective_of_app_injective {P : Type} [PartialOrder P] [Fintype P]
    {F G : HA.Diagram R P} (φ : HA.DiagramHom F G)
    (hinj : ∀ (a b : P) (hab : a ≤ b) (k : ℤ),
      Function.Injective ((φ.app a b hab).f k).hom) (q : ℤ) :
    Function.Injective ((HA.totalMap φ).f q).hom := by
  have hcomp : ∀ (p : ℕ) (σ : HA.BarFlag P p) (z : HA.flagSum F q),
      ((HA.flagSumMap φ q z) p) σ =
        ((φ.app (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).f (q + (p : ℤ))).hom
          ((z p) σ) := by
    intro p σ z
    let pG : HA.flagSum G q →ₗ[R] HA.flagColumn G p (q + (p : ℤ)) :=
      DirectSum.component R ℕ (fun p' => HA.flagColumn G p' (q + (p' : ℤ))) p
    let sG : HA.flagColumn G p (q + (p : ℤ)) →ₗ[R] ↥((HA.flagValue G σ).X (q + (p : ℤ))) :=
      DirectSum.component R (HA.BarFlag P p)
        (fun σ' => ↥((HA.flagValue G σ').X (q + (p : ℤ)))) σ
    let pF : HA.flagSum F q →ₗ[R] HA.flagColumn F p (q + (p : ℤ)) :=
      DirectSum.component R ℕ (fun p' => HA.flagColumn F p' (q + (p' : ℤ))) p
    let sF : HA.flagColumn F p (q + (p : ℤ)) →ₗ[R] ↥((HA.flagValue F σ).X (q + (p : ℤ))) :=
      DirectSum.component R (HA.BarFlag P p)
        (fun σ' => ↥((HA.flagValue F σ').X (q + (p : ℤ)))) σ
    have hlin : (sG.comp (pG.comp (HA.flagSumMap φ q))) =
        ((φ.app (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).f (q + (p : ℤ))).hom.comp
          (sF.comp pF) := by
      refine DirectSum.linearMap_ext R fun p' => DirectSum.linearMap_ext R fun σ' =>
        LinearMap.ext fun v => ?_
      change ((HA.flagSumMap φ q (HA.flagSumIn F p' q (HA.flagIn F p' (q + (p' : ℤ)) σ' v))) p) σ =
        ((φ.app (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).f (q + (p : ℤ))).hom
          (((HA.flagSumIn F p' q (HA.flagIn F p' (q + (p' : ℤ)) σ' v)) p) σ)
      rw [HA.flagSumMap_in, HA.flagColumnMap_in]
      by_cases hp : p' = p
      · subst hp
        simp only [HA.flagSumIn, DirectSum.lof_eq_of, DirectSum.of_eq_same]
        by_cases hσ : σ' = σ
        · subst hσ
          simp only [HA.flagIn, DirectSum.lof_eq_of, DirectSum.of_eq_same]
        · simp only [HA.flagIn, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hσ, map_zero]
      · simp only [HA.flagSumIn, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hp,
          DFinsupp.zero_apply, map_zero]
    exact LinearMap.congr_fun hlin z
  intro x y hxy
  change (x : HA.flagSum F q) = (y : HA.flagSum F q)
  refine DFinsupp.ext fun p => DFinsupp.ext fun σ => ?_
  have hxy' : HA.flagSumMap φ q x = HA.flagSumMap φ q y := hxy
  have h1 : ((HA.flagSumMap φ q x) p) σ = ((HA.flagSumMap φ q y) p) σ :=
    congrArg (fun z : HA.flagSum G q => (z p) σ) hxy'
  rw [hcomp p σ x, hcomp p σ y] at h1
  exact hinj _ _ _ _ h1

theorem totalMap_strataDiagramIncl_injective {D D' : Set S} (hDD' : D ⊆ D')
    (hU : GA.UnitsAt (closedAtlas SA hv s1).lab R)
    (K : KSet ↥(closedStratum SA.baseStrata s1)) (q : ℤ) :
    Function.Injective ((HA.totalMap (strataDiagramIncl SA hv s1 R hDD' hU K)).f q).hom :=
  totalMap_injective_of_app_injective (R := R) (strataDiagramIncl SA hv s1 R hDD' hU K)
    (fun a b hab k => strataDiagramIncl_injective SA hv s1 R hDD' hU K a b hab k) q

end StrataDefs

/-! ## Section 3: Local push-off via `DeformationCharts.exists_param` and `faces_exact_strata` -/

section FacesExact

variable {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [PartialOrder S] [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ}
  (SA : StratifiedAtlas X S ι d) (hv : ClosedStratumValid SA) (s1 : S)
  (R : Type) [CommRing R]

/-- Singleton compact set `{x}`. -/
abbrev ptK {Y : Type} [TopologicalSpace Y] (x : Y) : KSet Y :=
  ⟨{x}, isCompact_singleton⟩

private def restrictToFun {Y0 : Type} [TopologicalSpace Y0] (K J : Finset ι)
    (e : PartialHomeomorph (SA.atlas.charts.space J) (Y0 × GA.E SA.atlas.lab (J \ K)))
    (τ : Stratification Y0 S)
    (hlev : ∀ z ∈ e.source, SA.chartLevel J z = τ.level (e z).1)
    (z0 : (closedAtlas SA hv s1).charts.space J) (hz0 : z0.val ∈ e.source)
    (z : (closedAtlas SA hv s1).charts.space J) :
    {w : Y0 | τ.level w ≤ s1} × GA.E (closedAtlas SA hv s1).lab (J \ K) :=
  if hz : z.val ∈ e.source then
    (⟨(e z.val).1, show τ.level (e z.val).1 ≤ s1 by rw [← hlev z.val hz]; exact z.property⟩,
      (e z.val).2)
  else
    (⟨(e z0.val).1, show τ.level (e z0.val).1 ≤ s1 by rw [← hlev z0.val hz0]; exact z0.property⟩,
      (e z0.val).2)

private def restrictInvFun {Y0 : Type} [TopologicalSpace Y0] (K J : Finset ι)
    (e : PartialHomeomorph (SA.atlas.charts.space J) (Y0 × GA.E SA.atlas.lab (J \ K)))
    (τ : Stratification Y0 S)
    (hlev : ∀ z ∈ e.source, SA.chartLevel J z = τ.level (e z).1)
    (z0 : (closedAtlas SA hv s1).charts.space J)
    (w : {w : Y0 | τ.level w ≤ s1} × GA.E (closedAtlas SA hv s1).lab (J \ K)) :
    (closedAtlas SA hv s1).charts.space J :=
  if hw : (w.1.val, w.2) ∈ e.target then
    ⟨e.symm (w.1.val, w.2), by
      have hmem : e.symm (w.1.val, w.2) ∈ e.source := e.map_target hw
      change SA.chartLevel J (e.symm (w.1.val, w.2)) ≤ s1
      rw [hlev _ hmem, e.right_inv hw]
      exact w.1.property⟩
  else z0

/-- Restrict a `PartialHomeomorph` on `SA.atlas.charts.space J` whose `SA.chartLevel J` depends
only on the first factor to `(closedAtlas SA hv s1).charts.space J`. -/
def restrictChartToClosed {Y0 : Type} [TopologicalSpace Y0] (K J : Finset ι)
    (e : PartialHomeomorph (SA.atlas.charts.space J) (Y0 × GA.E SA.atlas.lab (J \ K)))
    (τ : Stratification Y0 S)
    (hlev : ∀ z ∈ e.source, SA.chartLevel J z = τ.level (e z).1)
    (z0 : (closedAtlas SA hv s1).charts.space J) (hz0 : z0.val ∈ e.source) :
    PartialHomeomorph ((closedAtlas SA hv s1).charts.space J)
      ({w : Y0 | τ.level w ≤ s1} × GA.E (closedAtlas SA hv s1).lab (J \ K)) where
  toFun := restrictToFun SA hv s1 K J e τ hlev z0 hz0
  invFun := restrictInvFun SA hv s1 K J e τ hlev z0
  source := Subtype.val ⁻¹' e.source
  target := {w | (w.1.val, w.2) ∈ e.target}
  map_source' z hz := by
    have hz' : z.val ∈ e.source := hz
    change ((restrictToFun SA hv s1 K J e τ hlev z0 hz0 z).1.val,
      (restrictToFun SA hv s1 K J e τ hlev z0 hz0 z).2) ∈ e.target
    simp only [restrictToFun, dif_pos hz']
    exact e.map_source hz'
  map_target' w hw := by
    have hw' : (w.1.val, w.2) ∈ e.target := hw
    change (restrictInvFun SA hv s1 K J e τ hlev z0 w).val ∈ e.source
    simp only [restrictInvFun, dif_pos hw']
    exact e.map_target hw'
  left_inv' z hz := by
    have hz' : z.val ∈ e.source := hz
    have htar : ((e z.val).1, (e z.val).2) ∈ e.target := e.map_source hz'
    change restrictInvFun SA hv s1 K J e τ hlev z0
      (restrictToFun SA hv s1 K J e τ hlev z0 hz0 z) = z
    simp only [restrictToFun, dif_pos hz', restrictInvFun, dif_pos htar]
    exact Subtype.ext (e.left_inv hz')
  right_inv' w hw := by
    have hw' : (w.1.val, w.2) ∈ e.target := hw
    have hsrc : e.symm (w.1.val, w.2) ∈ e.source := e.map_target hw'
    change restrictToFun SA hv s1 K J e τ hlev z0 hz0
      (restrictInvFun SA hv s1 K J e τ hlev z0 w) = w
    simp only [restrictInvFun, dif_pos hw', restrictToFun, dif_pos hsrc]
    have hinv := e.right_inv hw'
    cases w with | mk w1 w2 =>
    simp only [Prod.mk.injEq, Subtype.ext_iff]
    exact ⟨congrArg Prod.fst hinv, congrArg Prod.snd hinv⟩
  open_source := e.open_source.preimage continuous_subtype_val
  open_target :=
    e.open_target.preimage ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd)
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_restrict]
    have h1 : Continuous (fun z : ↥(Subtype.val ⁻¹' e.source :
        Set ((closedAtlas SA hv s1).charts.space J)) => e z.val.val) :=
      e.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
        (fun z => z.property)
    have hcongr : (Subtype.val ⁻¹' e.source :
        Set ((closedAtlas SA hv s1).charts.space J)).restrict
        (restrictToFun SA hv s1 K J e τ hlev z0 hz0) =
        fun z => (⟨(e z.val.val).1,
          show τ.level (e z.val.val).1 ≤ s1 by rw [← hlev z.val.val z.property]; exact z.val.property⟩,
          (e z.val.val).2) := by
      funext z
      have hz' : z.val.val ∈ e.source := z.property
      simp only [Set.restrict, restrictToFun, dif_pos hz']
    change Continuous ((Subtype.val ⁻¹' e.source :
      Set ((closedAtlas SA hv s1).charts.space J)).restrict
      (restrictToFun SA hv s1 K J e τ hlev z0 hz0))
    rw [hcongr]
    exact ((continuous_fst.comp h1).subtype_mk _).prod_mk (continuous_snd.comp h1)
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_restrict]
    let g : {w : Y0 | τ.level w ≤ s1} × GA.E (closedAtlas SA hv s1).lab (J \ K) →
        Y0 × GA.E SA.atlas.lab (J \ K) := fun w => (w.1.val, w.2)
    have h1 : Continuous (fun w : ↥({w | g w ∈ e.target}) => e.symm (g w.val)) :=
      e.continuousOn_symm.comp_continuous
        (((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd).comp
          continuous_subtype_val)
        (fun w => w.property)
    have hcongr : ({w | g w ∈ e.target}).restrict
        (restrictInvFun SA hv s1 K J e τ hlev z0) =
        fun w => ⟨e.symm (g w.val), by
          have hmem : e.symm (g w.val) ∈ e.source := e.map_target w.property
          change SA.chartLevel J (e.symm (g w.val)) ≤ s1
          rw [hlev _ hmem, e.right_inv w.property]
          exact w.val.1.property⟩ := by
      funext w
      have hw' : ((w.val.1).val, w.val.2) ∈ e.target := w.property
      simp only [Set.restrict, restrictInvFun, dif_pos hw']
      rfl
    change Continuous (({w | g w ∈ e.target}).restrict
      (restrictInvFun SA hv s1 K J e τ hlev z0))
    rw [hcongr]
    exact h1.subtype_mk _

theorem restrictChartToClosed_fst {Y0 : Type} [TopologicalSpace Y0] (K J : Finset ι)
    (e : PartialHomeomorph (SA.atlas.charts.space J) (Y0 × GA.E SA.atlas.lab (J \ K)))
    (τ : Stratification Y0 S)
    (hlev : ∀ z ∈ e.source, SA.chartLevel J z = τ.level (e z).1)
    (z0 : (closedAtlas SA hv s1).charts.space J) (hz0 : z0.val ∈ e.source)
    (z : (closedAtlas SA hv s1).charts.space J) (hz : z.val ∈ e.source) :
    ((restrictChartToClosed SA hv s1 K J e τ hlev z0 hz0 z).1).val = (e z.val).1 := by
  change (restrictToFun SA hv s1 K J e τ hlev z0 hz0 z).1.val = (e z.val).1
  simp only [restrictToFun, dif_pos hz]

theorem restrictChartToClosed_snd {Y0 : Type} [TopologicalSpace Y0] (K J : Finset ι)
    (e : PartialHomeomorph (SA.atlas.charts.space J) (Y0 × GA.E SA.atlas.lab (J \ K)))
    (τ : Stratification Y0 S)
    (hlev : ∀ z ∈ e.source, SA.chartLevel J z = τ.level (e z).1)
    (z0 : (closedAtlas SA hv s1).charts.space J) (hz0 : z0.val ∈ e.source)
    (z : (closedAtlas SA hv s1).charts.space J) (hz : z.val ∈ e.source) :
    (restrictChartToClosed SA hv s1 K J e τ hlev z0 hz0 z).2 = (e z.val).2 := by
  change (restrictToFun SA hv s1 K J e τ hlev z0 hz0 z).2 = (e z.val).2
  simp only [restrictToFun, dif_pos hz]

/-- Every point of `K := Z_D ∩ F_D` has a local push-off homotopy inside `Y := strataDeform D I J`. -/
private theorem local_pushOff_of_strata {D : Set S}
    (I J : Finset ι) (hIJ : I ⊆ J) (x1 : ↥(closedStratum SA.baseStrata s1)) :
    let A1 := closedAtlas SA hv s1
    let Y := ↥(strataDeform SA hv s1 D I J)
    let K : Set Y := Subtype.val ⁻¹' (VA.supp A1 I J (ptK x1) ∩ faces A1 I J)
    ∀ p ∈ K, ∃ (U B : Set Y), IsOpen U ∧ IsClosed B ∧ p ∈ interior B ∧ B ⊆ U ∧
      ∃ H : C(U × unitInterval, Y),
        (∀ z : U, H (z, 0) = z.val) ∧ (∀ (z : U) (s : unitInterval), s ≠ 0 → H (z, s) ∉ K) := by
  intro A1 Y K p hp
  let K₀ : Finset ι := VA.positiveIndex p.val.val.2.1
  have hK₀I : K₀ ⊆ I := VA.deform_positive_subset A1 I J p.val
  have hK₀J : K₀ ⊆ J := hK₀I.trans hIJ
  have hK₀pos : ∀ a ∈ K₀, 0 < p.val.val.2.1 a := fun a ha =>
    (VA.mem_positiveIndex (a := a)).mp ha
  obtain ⟨y_foot, hy_foot, hfoot⟩ := VA.deform_posFoot A1 I J p.val
  obtain ⟨U_reg, hUo, hxU, hUreg, hUfoot⟩ :=
    ImplicitAtlas.Impl.Full.VA.DeformationCharts.exists_regular_nbhd A1 J K₀
      p.val.val.2.2 y_foot hy_foot hfoot (VA.deform_reg A1 I J p.val)
  have hfoot_SA : GA.Foot SA.atlas.transitions K₀ J p.val.val.2.2.val y_foot.val :=
    (foot_closed SA hv s1 K₀ J _ _).mp hfoot
  have hstrat := SA.stratified_lifts K₀ J hK₀J p.val.val.2.2.val y_foot.val hfoot_SA hy_foot
  have hmain : ∀ {Y0 : Type} [MetricSpace Y0] [ProperSpace Y0]
      (e0 : PartialHomeomorph (SA.atlas.charts.space J) (Y0 × GA.E SA.atlas.lab (J \ K₀)))
      (he0_src : p.val.val.2.2.val ∈ e0.source)
      (he0_add : ∀ z ∈ e0.source, (e0 z).2 = GA.added SA.atlas.charts K₀ J z)
      (τ : Stratification Y0 S)
      (he0_lev : ∀ z ∈ e0.source, SA.chartLevel J z = τ.level (e0 z).1),
      ∃ (U B : Set Y), IsOpen U ∧ IsClosed B ∧ p ∈ interior B ∧ B ⊆ U ∧
        ∃ H : C(U × unitInterval, Y),
          (∀ z : U, H (z, 0) = z.val) ∧
          (∀ (z : U) (s : unitInterval), s ≠ 0 → H (z, s) ∉ K) := by
    intro Y0 _ _ e0 he0_src he0_add τ he0_lev
    let e := restrictChartToClosed SA hv s1 K₀ J e0 τ he0_lev p.val.val.2.2 he0_src
    have he_add : ∀ z ∈ e.source, (e z).2 = GA.added A1.charts K₀ J z := by
      intro z hz
      rw [restrictChartToClosed_snd SA hv s1 K₀ J e0 τ he0_lev p.val.val.2.2 he0_src z hz]
      exact he0_add z.val hz
    obtain ⟨ψ, hpψ, hψ⟩ :=
      ImplicitAtlas.Impl.Full.VA.DeformationCharts.exists_param A1 I J hIJ p.val K₀ hK₀I
        hK₀pos U_reg hUo hxU hUreg hUfoot e he0_src he_add
    let q := ψ p.val
    obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp ψ.open_target q (ψ.map_source hpψ)
    let δ' : ℝ := δ / 4
    have hδ'pos : 0 < δ' := by positivity
    let U_def : Set ↥(VA.deform A1 I J) := ψ.source ∩ ψ ⁻¹' Metric.ball q δ'
    let B_def : Set ↥(VA.deform A1 I J) := ψ.symm '' Metric.closedBall q (δ' / 2)
    have hU_def_open : IsOpen U_def :=
      ψ.continuousOn.isOpen_inter_preimage ψ.open_source Metric.isOpen_ball
    have hcb_sub : Metric.closedBall q (2 * δ') ⊆ ψ.target := fun w hw => by
      have hw' : dist w q ≤ 2 * δ' := Metric.mem_closedBall.mp hw
      exact hball (lt_of_le_of_lt hw' (by change 2 * (δ / 4) < δ; linarith))
    have hcb_compact : IsCompact (Metric.closedBall q (δ' / 2)) := by
      let P0 := Y0 × GA.E A1.lab (Finset.univ \ K₀) × (↥K₀ → ℝ) × (↥(I \ K₀) → ℝ)
      let emb : ({w : Y0 | τ.level w ≤ s1} × GA.E A1.lab (Finset.univ \ K₀) ×
          (↥K₀ → ℝ) × (↥(I \ K₀) → ImplicitAtlas.Impl.Full.VA.DeformationCharts.R0)) → P0 :=
        fun w => (w.1.val, w.2.1, w.2.2.1, fun a => (w.2.2.2 a).val)
      have hemb_iso : Isometry emb := by
        intro a b
        simp only [edist_dist, Prod.dist_eq, dist_pi_def]
        rfl
      have hcl_range : IsClosed (Set.range emb) := by
        have hr : Set.range emb = {v : P0 | τ.level v.1 ≤ s1 ∧ ∀ a : ↥(I \ K₀), 0 ≤ v.2.2.2 a} := by
          ext v
          constructor
          · rintro ⟨w, rfl⟩; exact ⟨w.1.property, fun a => (w.2.2.2 a).property⟩
          · rintro ⟨h1, h2⟩
            exact ⟨(⟨v.1, h1⟩, v.2.1, v.2.2.1, fun a => ⟨v.2.2.2 a, h2 a⟩), rfl⟩
        rw [hr]
        refine ((isClosed_closedStratum τ s1).preimage continuous_fst).inter ?_
        have hIci : {v : P0 | ∀ a : ↥(I \ K₀), 0 ≤ v.2.2.2 a} =
            ⋂ a : ↥(I \ K₀), (fun v : P0 => v.2.2.2 a) ⁻¹' Set.Ici (0 : ℝ) := by
          ext v; simp
        change IsClosed {v : P0 | ∀ a : ↥(I \ K₀), 0 ≤ v.2.2.2 a}
        rw [hIci]
        exact isClosed_iInter fun a =>
          isClosed_Ici.preimage ((continuous_apply a).comp
            (continuous_snd.comp (continuous_snd.comp continuous_snd)))
      have hcomp0 : IsCompact (Metric.closedBall (emb q) (δ' / 2) ∩ Set.range emb) :=
        (isCompact_closedBall (emb q) (δ' / 2)).inter_right hcl_range
      have hpre : emb ⁻¹' (Metric.closedBall (emb q) (δ' / 2) ∩ Set.range emb) =
          Metric.closedBall q (δ' / 2) := by
        ext w
        simp only [Set.mem_preimage, Set.mem_inter_iff, Metric.mem_closedBall, Set.mem_range,
          exists_apply_eq_apply, and_true]
        rw [hemb_iso.dist_eq]
      rw [← hpre]
      exact (Topology.IsClosedEmbedding.mk hemb_iso.isEmbedding hcl_range).isCompact_preimage hcomp0
    have hB_def_compact : IsCompact B_def :=
      hcb_compact.image_of_continuousOn
        (ψ.continuousOn_symm.mono (fun w hw => hcb_sub (by
          have hw' : dist w q ≤ δ' / 2 := Metric.mem_closedBall.mp hw
          exact Metric.mem_closedBall.mpr (by linarith))))
    haveI : T2Space ↥(VA.deform A1 I J) := by
      haveI := SA.atlas.charts.hausdorff J
      infer_instance
    have hB_def_closed : IsClosed B_def := hB_def_compact.isClosed
    let U : Set Y := Subtype.val ⁻¹' U_def
    let B : Set Y := Subtype.val ⁻¹' B_def
    have hUo' : IsOpen U := hU_def_open.preimage continuous_subtype_val
    have hBcl' : IsClosed B := hB_def_closed.preimage continuous_subtype_val
    have hBU : B ⊆ U := by
      rintro z ⟨w, hw, heq⟩
      have hw' : dist w q ≤ δ' / 2 := Metric.mem_closedBall.mp hw
      have hwt : w ∈ ψ.target := hcb_sub (Metric.mem_closedBall.mpr (by linarith))
      change z.val ∈ U_def
      rw [← heq]
      refine ⟨ψ.map_target hwt, ?_⟩
      change ψ (ψ.symm w) ∈ Metric.ball q δ'
      rw [ψ.right_inv hwt]
      exact Metric.mem_ball.mpr (by linarith)
    have hpInt : p ∈ interior B := by
      let W0 : Set ↥(VA.deform A1 I J) := ψ.source ∩ ψ ⁻¹' Metric.ball q (δ' / 2)
      have hW0o : IsOpen W0 :=
        ψ.continuousOn.isOpen_inter_preimage ψ.open_source Metric.isOpen_ball
      let W : Set Y := Subtype.val ⁻¹' W0
      have hWo : IsOpen W := hW0o.preimage continuous_subtype_val
      have hWB : W ⊆ B := by
        rintro z ⟨hzs, hzb⟩
        exact ⟨ψ z.val, Metric.mem_closedBall.mpr (le_of_lt (Metric.mem_ball.mp hzb)), ψ.left_inv hzs⟩
      exact mem_interior.mpr ⟨W, hWB, hWo, ⟨hpψ, Metric.mem_ball_self (by positivity)⟩⟩
    let shift : U × unitInterval →
        ({w : Y0 | τ.level w ≤ s1} × GA.E A1.lab (Finset.univ \ K₀) ×
          (↥K₀ → ℝ) × (↥(I \ K₀) → ImplicitAtlas.Impl.Full.VA.DeformationCharts.R0)) := fun zs =>
      let w := ψ zs.1.val.val
      (w.1, w.2.1, w.2.2.1, fun a =>
        ⟨(w.2.2.2 a).val + (zs.2 : ℝ) * (δ' / 2),
          add_nonneg (w.2.2.2 a).property (mul_nonneg zs.2.property.1 (by positivity))⟩)
    have hshift_cont : Continuous shift := by
      have hψu : Continuous (fun z : U => ψ z.val.val) :=
        ψ.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
          (fun z => z.property.1)
      have hw : Continuous (fun zs : U × unitInterval => ψ zs.1.val.val) :=
        hψu.comp continuous_fst
      refine Continuous.prod_mk (continuous_fst.comp hw)
        (Continuous.prod_mk (continuous_fst.comp (continuous_snd.comp hw))
          (Continuous.prod_mk (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hw)))
            (continuous_pi fun a => Continuous.subtype_mk
              ((continuous_subtype_val.comp ((continuous_apply a).comp
                (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hw))))).add
                ((continuous_subtype_val.comp continuous_snd).mul continuous_const)) _)))
    have hshift_tar : ∀ zs : U × unitInterval, shift zs ∈ ψ.target := by
      intro zs
      apply hcb_sub
      change dist (shift zs) q ≤ 2 * δ'
      have h1 : dist (ψ zs.1.val.val) q < δ' := zs.1.property.2
      have h2 : dist (shift zs) (ψ zs.1.val.val) ≤ δ' / 2 := by
        simp only [Prod.dist_eq, shift, dist_self, max_le_iff]
        refine ⟨by positivity, by positivity, by positivity, ?_⟩
        rw [dist_pi_le_iff (by positivity)]
        intro a
        change |((ψ zs.1.val.val).2.2.2 a).val + (zs.2 : ℝ) * (δ' / 2) -
            ((ψ zs.1.val.val).2.2.2 a).val| ≤ δ' / 2
        rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg zs.2.property.1 (by positivity))]
        exact mul_le_of_le_one_left (by positivity) zs.2.property.2
      linarith [dist_triangle (shift zs) (ψ zs.1.val.val) q]
    let H0 : C(U × unitInterval, ↥(VA.deform A1 I J)) :=
      ⟨fun zs => ψ.symm (shift zs), ψ.continuousOn_symm.comp_continuous hshift_cont hshift_tar⟩
    have hH0_memD : ∀ zs : U × unitInterval, H0 zs ∈ strataDeform SA hv s1 D I J := by
      intro zs
      have hsrc1 : H0 zs ∈ ψ.source := ψ.map_target (hshift_tar zs)
      have hsrc2 : zs.1.val.val ∈ ψ.source := zs.1.property.1
      have h1 := hψ (H0 zs) hsrc1
      have h2 := hψ zs.1.val.val hsrc2
      have heq1 : (ψ (H0 zs)).1 = (ψ zs.1.val.val).1 := by
        change (ψ (ψ.symm (shift zs))).1 = _
        rw [ψ.right_inv (hshift_tar zs)]
      have hlev1 : SA.chartLevel J (H0 zs).val.2.2.val = τ.level ((ψ (H0 zs)).1).val := by
        rw [he0_lev _ h1.1, h1.2.1,
          restrictChartToClosed_fst SA hv s1 K₀ J e0 τ he0_lev p.val.val.2.2 he0_src _ h1.1]
      have hlev2 : SA.chartLevel J zs.1.val.val.val.2.2.val =
          τ.level ((ψ zs.1.val.val).1).val := by
        rw [he0_lev _ h2.1, h2.2.1,
          restrictChartToClosed_fst SA hv s1 K₀ J e0 τ he0_lev p.val.val.2.2 he0_src _ h2.1]
      change SA.chartLevel J (H0 zs).val.2.2.val ∈ D
      rw [hlev1, heq1, ← hlev2]
      exact zs.1.val.property
    let H : C(U × unitInterval, Y) :=
      ⟨fun zs => ⟨H0 zs, hH0_memD zs⟩, H0.continuous.subtype_mk _⟩
    refine ⟨U, B, hUo', hBcl', hpInt, hBU, H, ?_, ?_⟩
    · intro z
      refine Subtype.ext ?_
      change ψ.symm (shift (z, 0)) = z.val.val
      have hs0 : shift (z, 0) = ψ z.val.val := by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
        funext a; refine Subtype.ext ?_; simp [shift]
      rw [hs0, ψ.left_inv z.property.1]
    · intro z s hs hmem
      have hface : H0 (z, s) ∈ faces A1 I J := hmem.2
      obtain ⟨a, haI, ha0⟩ := (mem_faces A1 I J).mp hface
      have hsrc := ψ.map_target (hshift_tar (z, s))
      have hψs := hψ (H0 (z, s)) hsrc
      by_cases haK : a ∈ K₀
      · exact ne_of_gt (hψs.2.2.2 a haK) ha0
      · have haIK : a ∈ I \ K₀ := Finset.mem_sdiff.mpr ⟨haI, haK⟩
        have hval := hψs.2.2.1 ⟨a, haIK⟩
        have hpos : 0 < ((ψ (H0 (z, s))).2.2.2 ⟨a, haIK⟩).val := by
          change 0 < ((ψ (ψ.symm (shift (z, s)))).2.2.2 ⟨a, haIK⟩).val
          rw [ψ.right_inv (hshift_tar (z, s))]
          have hspos : (0 : ℝ) < (s : ℝ) :=
            lt_of_le_of_ne s.property.1 (fun h => hs (Subtype.ext h.symm))
          exact add_pos_of_nonneg_of_pos ((ψ z.val.val).2.2.2 ⟨a, haIK⟩).property
            (mul_pos hspos (by positivity))
        rw [hval, ha0] at hpos
        exact lt_irrefl 0 hpos
  rcases hstrat with ⟨m, _, e0, he0_src, he0_add, τ, _, _, _, he0_lev⟩ |
      ⟨m, _, e0, he0_src, _, he0_add, τ, _, _, _, he0_lev⟩
  · exact hmain e0 he0_src (fun z hz => (he0_add z hz).1) τ he0_lev
  · haveI : ProperSpace (Set.Ici (0 : ℝ)) := by
      refine ⟨fun x r => ?_⟩
      have h1 : IsCompact (Metric.closedBall (x.val : ℝ) r ∩ Set.Ici (0 : ℝ)) :=
        (isCompact_closedBall x.val r).inter_right isClosed_Ici
      have hpre : (Subtype.val : Set.Ici (0 : ℝ) → ℝ) ⁻¹'
          (Metric.closedBall x.val r ∩ Set.Ici 0) = Metric.closedBall x r := by
        ext y; simp [Subtype.dist_eq]
      rw [← hpre]
      exact Topology.IsClosedEmbedding.isCompact_preimage
        (isClosed_Ici.isClosedEmbedding_subtypeVal) h1
    exact hmain e0 he0_src (fun z hz => (he0_add z hz).1) τ he0_lev

/-- `Z_D ∩ F_D` has trivial relative homology in all degrees `m : ℕ` for any `D`. -/
theorem faces_exact_strata (D : Set S)
    (I J : Finset ι) (hIJ : I ⊆ J) (x1 : ↥(closedStratum SA.baseStrata s1)) :
    ExPair R ((Subtype.val ⁻¹' (VA.supp (closedAtlas SA hv s1) I J (ptK x1) ∩
      faces (closedAtlas SA hv s1) I J) : Set ↥(strataDeform SA hv s1 D I J))ᶜ) := by
  let A1 := closedAtlas SA hv s1
  have hKcl : IsClosed (Subtype.val ⁻¹' (VA.supp A1 I J (ptK x1) ∩ faces A1 I J) :
      Set ↥(strataDeform SA hv s1 D I J)) :=
    ((isClosed_supp_point A1 I J x1).inter (isClosed_faces A1 I J)).preimage continuous_subtype_val
  exact exPair_of_local_pushOff R hKcl (local_pushOff_of_strata SA hv s1 I J hIJ x1)

/-- Off `regularImage I ∩ regularImage J`, `strataSupport` has trivial relative homology in all
degrees `m : ℕ`. -/
theorem off_exact_strata (D : Set S) (I J : Finset ι) (hIJ : I ⊆ J)
    (x1 : ↥(closedStratum SA.baseStrata s1))
    (hoff : x1 ∉ (closedAtlas SA hv s1).regularImage I ∩ (closedAtlas SA hv s1).regularImage J) :
    ExPair R (strataSupport SA hv s1 D I J (ptK x1))ᶜ := by
  let A1 := closedAtlas SA hv s1
  have hsub : strataSupport SA hv s1 D I J (ptK x1) ⊆
      Subtype.val ⁻¹' (VA.supp A1 I J (ptK x1) ∩ faces A1 I J) := by
    intro p hp
    refine ⟨hp, ?_⟩
    by_contra hpf
    apply hoff
    obtain ⟨_, x0, hx0, hfoot⟩ := hp
    obtain rfl : x0 = x1 := Set.mem_singleton_iff.mp hx0
    have hpos : VA.positiveIndex p.val.val.2.1 = I := by
      refine Finset.Subset.antisymm (VA.deform_positive_subset A1 I J p.val) fun a ha => ?_
      rw [VA.mem_positiveIndex]
      exact lt_of_le_of_ne (VA.deform_nonneg A1 I J p.val a)
        (fun e => hpf ((mem_faces A1 I J).mpr ⟨a, ha, e.symm⟩))
    have hPF : ∀ K, VA.positiveIndex p.val.val.2.1 = K → ∃ y ∈ A1.charts.reg K,
        GA.Foot A1.transitions K J p.val.val.2.2 y := by
      rintro K rfl; exact VA.deform_posFoot A1 I J p.val
    obtain ⟨y, hy, hf'⟩ := hPF I hpos
    obtain ⟨y', hf1, hf2⟩ :=
      (A1.compatible.2.1 ∅ I J (Finset.empty_subset I) hIJ _ _).mp hfoot
    have heq : y' = y := VA.foot_unique A1 hf1 hf'
    exact ⟨⟨y', heq ▸ hy, hf2⟩, ⟨p.val.val.2.2, VA.deform_reg A1 I J p.val, hfoot⟩⟩
  have heq : strataSupport SA hv s1 D I J (ptK x1) =
      Subtype.val ⁻¹' (VA.supp A1 I J (ptK x1) ∩ faces A1 I J) :=
    Set.Subset.antisymm hsub (fun _ h => h.1)
  rw [heq]
  exact faces_exact_strata SA hv s1 R D I J hIJ x1

/-- Off `regularImage I ∩ regularImage J`, the regraded complex `(strataDiagram).obj I J` is
acyclic in all degrees `q : ℤ`. -/
theorem strataDiagram_off_subsingleton (D : Set S)
    (hU : GA.UnitsAt (closedAtlas SA hv s1).lab R)
    (I J : Finset ι) (hIJ : I ⊆ J) (x1 : ↥(closedStratum SA.baseStrata s1))
    (hoff : x1 ∉ (closedAtlas SA hv s1).regularImage I ∩ (closedAtlas SA hv s1).regularImage J)
    (q : ℤ) :
    Subsingleton (((strataDiagram SA hv s1 R D hU (ptK x1)).obj I J hIJ).homology q) := by
  let A1 := closedAtlas SA hv s1
  let m0 : ℤ := SA.baseStrata.dim s1 + (GA.dimE SA.atlas.lab Finset.univ : ℤ)
  obtain ⟨e⟩ := obsLine_free A1.lab Finset.univ R
  let θ : Module.Dual R (GA.ObsLine A1.lab Finset.univ R) ≃ₗ[R] R :=
    e.symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R)
  have hu := unit_card A1 R hU
  let inD := (HA.regradeFunctor R m0).map (fixedIncl R A1.lab Finset.univ _
    (strataChainAct SA hv s1 R D I J (ptK x1)) θ)
  let avD := (HA.regradeFunctor R m0).map (fixedAvg R A1.lab Finset.univ _
    (strataChainAct SA hv s1 R D I J (ptK x1)) θ
    (strataChainAct_mul SA hv s1 R D I J (ptK x1)) hu)
  have hia : inD ≫ avD = 𝟙 _ := by
    dsimp [inD, avD]
    rw [← CategoryTheory.Functor.map_comp, fixedIncl_avg, CategoryTheory.Functor.map_id]
  have hsub_raw : Subsingleton (((HA.regradeFunctor R m0).obj
      (HA.singularPair R (strataSupport SA hv s1 D I J (ptK x1))ᶜ)).homology q) := by
    by_cases hq : ∃ n : ℕ, (chainIndex m0).f n = q
    · obtain ⟨n, hn⟩ := hq
      have hsub_n := subsingleton_of_exPair R (off_exact_strata SA hv s1 R D I J hIJ x1 hoff) n
      let iso := (HA.singularPair R (strataSupport SA hv s1 D I J (ptK x1))ᶜ).extendHomologyIso
        (chainIndex m0) hn
      exact ⟨fun a b => by
        have h1 : iso.hom.hom a = iso.hom.hom b := hsub_n.elim _ _
        exact ((ConcreteCategory.isIso_iff_bijective iso.hom).mp inferInstance).1 h1⟩
    · have hsubX : Subsingleton (((HA.regradeFunctor R m0).obj
          (HA.singularPair R (strataSupport SA hv s1 D I J (ptK x1))ᶜ)).X q) :=
        regrade_subsingleton m0 _ q hq
      refine ⟨fun a b => ?_⟩
      obtain ⟨ca, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
        (inferInstance : Epi (((HA.regradeFunctor R m0).obj _).homologyπ q)) a
      obtain ⟨cb, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
        (inferInstance : Epi (((HA.regradeFunctor R m0).obj _).homologyπ q)) b
      congr 1
      exact (ModuleCat.mono_iff_injective _).mp
        (inferInstance : Mono (((HA.regradeFunctor R m0).obj _).iCycles q))
        (hsubX.elim _ _)
  refine ⟨fun a b => ?_⟩
  have hret : ∀ u, (HomologicalComplex.homologyMap avD q).hom
      ((HomologicalComplex.homologyMap inD q).hom u) = u := by
    intro u
    have h1 : HomologicalComplex.homologyMap inD q ≫ HomologicalComplex.homologyMap avD q = 𝟙 _ := by
      rw [← HomologicalComplex.homologyMap_comp, hia, HomologicalComplex.homologyMap_id]
    exact congrArg (fun φ => φ.hom u) h1
  rw [← hret a, ← hret b, hsub_raw.elim ((HomologicalComplex.homologyMap inD q).hom a)
    ((HomologicalComplex.homologyMap inD q).hom b)]

/-- Slice inclusion inside `strataDeform D I J`. -/
def iotaStrata (D : Set S) (I J : Finset ι) :
    C(↥(strataSlice SA hv s1 D I J), ↥(strataDeform SA hv s1 D I J)) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The slice inclusion `iotaStrata` is a homology isomorphism in ALL degrees `n : ℕ`. -/
theorem iota_bij_strata (D : Set S) (I J : Finset ι) (hIJ : I ⊆ J)
    (x1 : ↥(closedStratum SA.baseStrata s1)) (n : ℕ)
    (hf : Set.MapsTo (iotaStrata SA hv s1 D I J)
      (iotaStrata SA hv s1 D I J ⁻¹' strataSupport SA hv s1 D I J (ptK x1))ᶜ
      (strataSupport SA hv s1 D I J (ptK x1))ᶜ) :
    Function.Bijective (Hm R
      (iotaStrata SA hv s1 D I J ⁻¹' strataSupport SA hv s1 D I J (ptK x1))ᶜ
      (strataSupport SA hv s1 D I J (ptK x1))ᶜ
      (iotaStrata SA hv s1 D I J) hf n) := by
  let A1 := closedAtlas SA hv s1
  let W := ↥(strataDeform SA hv s1 D I J)
  let F : Set W := Subtype.val ⁻¹' faces A1 I J
  let Z : Set W := strataSupport SA hv s1 D I J (ptK x1)
  have hFc : IsClosed F := (isClosed_faces A1 I J).preimage continuous_subtype_val
  have hZc : IsClosed Z := (isClosed_supp_point A1 I J x1).preimage continuous_subtype_val
  have hiF : ∀ w : ↥(strataSlice SA hv s1 D I J), iotaStrata SA hv s1 D I J w ∉ F :=
    fun w => slice_not_face A1 I J ⟨w.val.val, w.property⟩
  let r : C(↥Fᶜ, ↥(strataSlice SA hv s1 D I J)) :=
    ⟨fun p => ⟨⟨(toSlice A1 I J ⟨p.val.val, p.property⟩).val, p.val.property⟩,
        (toSlice A1 I J ⟨p.val.val, p.property⟩).property⟩,
      Continuous.subtype_mk (Continuous.subtype_mk
        (continuous_subtype_val.comp ((continuous_toSlice A1 I J).comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))) _) _⟩
  let H : C(↥Fᶜ × unitInterval, ↥Fᶜ) :=
    ⟨fun q => ⟨⟨(pushPoint A1 I J ⟨q.1.val.val, q.1.property⟩ q.2).val, q.1.val.property⟩,
        (pushPoint A1 I J ⟨q.1.val.val, q.1.property⟩ q.2).property⟩,
      Continuous.subtype_mk (Continuous.subtype_mk
        (continuous_subtype_val.comp ((continuous_pushPoint A1 I J).comp
          ((((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).subtype_mk _).prod_mk
            continuous_snd))) _) _⟩
  refine retract_bij (iotaStrata SA hv s1 D I J) F Z hFc hZc hiF r
    (fun w => Subtype.ext (Subtype.ext (congrArg (Subtype.val : Slice A1 I J → _)
      (toSlice_slice A1 I J ⟨w.val.val, w.property⟩))))
    H
    (fun p => Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↥(faces A1 I J)ᶜ → _)
      (pushPoint_zero A1 I J ⟨p.val.val, p.property⟩))))
    (fun _ => rfl)
    (fun p u => pushPoint_supp A1 I J (ptK x1) ⟨p.val.val, p.property⟩ u)
    (faces_exact_strata SA hv s1 R D I J hIJ x1) n hf

end FacesExact

/-! ## Section 4: Acyclicity of `virtualRel` at a boundary point -/

section VirtualRelAcyclic

variable {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [DecidableEq ι] [Fintype ι] {d : ℤ}

/-- At any boundary point `x ∈ A.boundary`, `(VA.virtualRel A R hU).obj (ptK x)` has trivial
homology in all degrees `q : ℤ`. -/
theorem virtualRel_pointK_acyclic (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (hU : GA.UnitsAt A.lab R) (x : X) (hx : x ∈ A.boundary) (q : ℤ) :
    Subsingleton (((VA.virtualRel A R hU).obj (ptK x)).homology q) := by
  let D : HA.Diagram R (Finset ι) := VA.relDiagram A R hU (ptK x)
  have hOff : ∀ (a b : Finset ι) (hab : a ≤ b), (a ∉ (∅ : Set (Finset ι)) ∨ b ∉ (∅ : Set (Finset ι))) →
      ∀ k : ℤ, Subsingleton ((D.obj a b hab).homology k) := by
    intro a b hab _ k
    obtain ⟨e⟩ := obsLine_free A.lab Finset.univ R
    let θ : Module.Dual R (GA.ObsLine A.lab Finset.univ R) ≃ₗ[R] R :=
      e.symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R)
    have hu := unit_card A R hU
    let m : ℤ := d + (GA.dimE A.lab Finset.univ : ℤ)
    have hmul : ∀ (K : KSet X) (g h : GA.Gamma A.lab Finset.univ),
        VA.deformChainAct A R a b K (g * h) =
          VA.deformChainAct A R a b K h ≫ VA.deformChainAct A R a b K g :=
      fun K g h => VA.deformChainAct_mul A R a b K g h
    let h2 : KRetract (VA.partialRel A R a b) (supportPairK R m (famM A a b)) :=
      { i :=
          { app := fun K => (regradeFunctor R m).map (fixedIncl R A.lab Finset.univ _
              (VA.deformChainAct A R a b K) θ)
            naturality := fun K L h => by
              show (regradeFunctor R m).map _ ≫ (regradeFunctor R m).map _ =
                (regradeFunctor R m).map _ ≫ (regradeFunctor R m).map _
              rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
              exact congrArg _ (fixedIncl_naturality R A.lab Finset.univ _
                (VA.deformChainAct A R a b K) _ (VA.deformChainAct A R a b L)
                (VA.rawRestrict A R a b K L h) θ (VA.rawRestrict_equivariant A R a b K L h)) }
        r :=
          { app := fun K => (regradeFunctor R m).map (fixedAvg R A.lab Finset.univ _
              (VA.deformChainAct A R a b K) θ (hmul K) hu)
            naturality := fun K L h => by
              show (regradeFunctor R m).map _ ≫ (regradeFunctor R m).map _ =
                (regradeFunctor R m).map _ ≫ (regradeFunctor R m).map _
              rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
              exact congrArg _ (fixedAvg_naturality R A.lab Finset.univ _
                (VA.deformChainAct A R a b K) _ (VA.deformChainAct A R a b L)
                (VA.rawRestrict A R a b K L h) θ (hmul K) hu
                (VA.rawRestrict_equivariant A R a b K L h) (hmul L)).symm }
        ri := fun K =>
          ((regradeFunctor R m).map_comp _ _).symm.trans ((congrArg (regradeFunctor R m).map
            (fixedIncl_avg R A.lab Finset.univ _ (VA.deformChainAct A R a b K) θ (hmul K) hu)).trans
              ((regradeFunctor R m).map_id _)) }
    exact h2.subsingleton (ptK x) k
      (subsingleton_of_ex k (supp_exact (R := R) A a b hab x (Or.inr hx) k))
  have hconv : ∀ a b c : Finset ι, a ∈ (∅ : Set (Finset ι)) → c ∈ (∅ : Set (Finset ι)) →
      a ≤ b → b ≤ c → b ∈ (∅ : Set (Finset ι)) := fun _ _ _ h => h.elim
  have hqi := DiagQiso.zeroDiagramIncl_total_quasiIso D ∅ hconv hOff q
  have hsub0 : Subsingleton ((HA.totalDiagram (DiagQiso.zeroDiagram D ∅ hconv)).homology q) := by
    have hX0 : Subsingleton ((HA.totalDiagram (DiagQiso.zeroDiagram D ∅ hconv)).X q) := by
      refine ⟨fun u v => ?_⟩
      let u' : HA.flagSum (DiagQiso.zeroDiagram D ∅ hconv) q := u
      let v' : HA.flagSum (DiagQiso.zeroDiagram D ∅ hconv) q := v
      change u' = v'
      refine DFinsupp.ext fun p => DFinsupp.ext fun σ => ?_
      have hsub_val : Subsingleton (((DiagQiso.zeroDiagram D ∅ hconv).obj (σ 0) (σ (Fin.last p))
          (σ.monotone (Fin.zero_le _))).X (q + (p : ℤ))) := by
        have hne : ¬ (σ 0 ∈ (∅ : Set (Finset ι)) ∧ σ (Fin.last p) ∈ (∅ : Set (Finset ι))) :=
          fun h => h.1
        dsimp only [DiagQiso.zeroDiagram]
        rw [if_neg hne]
        exact inferInstanceAs (Subsingleton PUnit)
      exact hsub_val.elim _ _
    refine ⟨fun a b => ?_⟩
    obtain ⟨ca, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
      (inferInstance : Epi ((HA.totalDiagram (DiagQiso.zeroDiagram D ∅ hconv)).homologyπ q)) a
    obtain ⟨cb, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
      (inferInstance : Epi ((HA.totalDiagram (DiagQiso.zeroDiagram D ∅ hconv)).homologyπ q)) b
    congr 1
    exact (ModuleCat.mono_iff_injective _).mp
      (inferInstance : Mono ((HA.totalDiagram (DiagQiso.zeroDiagram D ∅ hconv)).iCycles q))
      (hX0.elim _ _)
  refine ⟨fun a b => ?_⟩
  obtain ⟨a', rfl⟩ := hqi.2 a
  obtain ⟨b', rfl⟩ := hqi.2 b
  rw [hsub0.elim a' b']

end VirtualRelAcyclic

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.StrataFaces

end
