import ImplicitAtlas.Impl.Full.FA.CycleProduct.Finset
import ImplicitAtlas.Specs.Full.FA.CornerAtlas

/-!
The exterior product of the fundamental cycles of the obstruction spaces (Pardon 4.2.4, (4.2.7)):
for chosen representatives on the individual labels, the product over a finite set of indices,
with its naturality under identifications of labels and its compatibility with the splitting of
the index set.
-/

open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual
open ImplicitAtlas.Full.FA.AugmentedFlow

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

/-- The labels with a single index carrying the given label. -/
def unitLabels (l : IndexLabel) : GA.Labels.{0, 0} Unit where
  Γ _ := l.Γ
  group _ := l.group
  finiteGroup _ := l.finiteGroup
  E _ := l.E
  normed _ := l.normed
  normedSpace _ := l.normedSpace
  finiteDimensional _ := l.finiteDimensional
  ρ _ := l.ρ

variable (R : Type) [CommRing R]

/-- The identification of the one-index labels with the singleton `{i}`. -/
def singleIso {ι : Type} [DecidableEq ι] (L : GA.Labels.{0, 0} ι) (i : ι) :
    FinIso (unitLabels (labelAt L i)) (Finset.univ : Finset Unit) L {i} where
  idx :=
    { toFun := fun _ => ⟨i, Finset.mem_singleton_self i⟩
      invFun := fun _ => ⟨(), Finset.mem_univ _⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun b => Subtype.ext (Finset.mem_singleton.mp b.2).symm }
  gam _ := MulEquiv.refl (L.Γ i)
  obs _ := ContinuousLinearEquiv.refl ℝ (L.E i)
  obs_act _ _ _ := rfl

theorem erase_split {ι : Type} [DecidableEq ι] {I : Finset ι} {i : ι} (hi : i ∈ I) :
    I = {i} ∪ I.erase i := by
  rw [← Finset.insert_eq, Finset.insert_erase hi]

theorem erase_disjoint {ι : Type} [DecidableEq ι] (I : Finset ι) (i : ι) :
    Disjoint {i} (I.erase i) :=
  Finset.disjoint_singleton_left.mpr (Finset.not_mem_erase i I)

/-- The product over the indices of `I` of the chosen representatives. -/
def cycleProd {ι : Type} [DecidableEq ι] (L : GA.Labels.{0, 0} ι)
    (s : (i : ι) → (vectorMinus R (unitLabels (labelAt L i)) (Finset.univ : Finset Unit)).X 0)
    (I : Finset ι) : (vectorMinus R L I).X 0 :=
  if h : I = ∅ then unitV R L I h
  else
    let i := (Finset.nonempty_iff_ne_empty.mpr h).choose
    mulV R L {i} (I.erase i) I
      (erase_split (Finset.nonempty_iff_ne_empty.mpr h).choose_spec) (erase_disjoint I i)
      (vt R (singleIso L i) (s i)) (cycleProd L s (I.erase i))
termination_by I.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (Finset.nonempty_iff_ne_empty.mpr h).choose_spec

section Product
variable {ι : Type} [DecidableEq ι] (L : GA.Labels.{0, 0} ι)
  (s : (i : ι) → (vectorMinus R (unitLabels (labelAt L i)) (Finset.univ : Finset Unit)).X 0)

theorem cycleProd_empty (I : Finset ι) (h : I = ∅) : cycleProd R L s I = unitV R L I h := by
  rw [cycleProd, dif_pos h]

theorem cycleProd_nonempty (I : Finset ι) (h : I ≠ ∅) :
    ∃ i, ∃ hi : i ∈ I, cycleProd R L s I =
      mulV R L {i} (I.erase i) I (erase_split hi) (erase_disjoint I i)
        (vt R (singleIso L i) (s i)) (cycleProd R L s (I.erase i)) := by
  refine ⟨(Finset.nonempty_iff_ne_empty.mpr h).choose,
    (Finset.nonempty_iff_ne_empty.mpr h).choose_spec, ?_⟩
  conv_lhs => rw [cycleProd]
  rw [dif_neg h]

/-- Any index may be taken out first. -/
theorem cycleProd_insert (U : Finset ι) : ∀ i ∈ U, ∀ (M : Finset ι) (hU : U = {i} ∪ M)
    (hd : Disjoint {i} M), cycleProd R L s U =
      mulV R L {i} M U hU hd (vt R (singleIso L i) (s i)) (cycleProd R L s M) := by
  induction U using Finset.strongInduction with
  | H U ih =>
    intro i hi M hU hd
    have hne : U ≠ ∅ := Finset.ne_empty_of_mem hi
    have hiM : i ∉ M := Finset.disjoint_singleton_left.mp hd
    have memM : ∀ x, x ∈ M ↔ x ∈ U ∧ x ≠ i := fun x => by
      rw [hU, Finset.mem_union, Finset.mem_singleton]
      constructor
      · intro hx
        exact ⟨Or.inr hx, fun e => hiM (e ▸ hx)⟩
      · rintro ⟨hx | hx, hxi⟩
        exacts [absurd hx hxi, hx]
    obtain ⟨j, hj, e⟩ := cycleProd_nonempty R L s U hne
    by_cases hij : i = j
    · subst hij
      have hM : M = U.erase i := by
        ext x
        rw [memM, Finset.mem_erase, and_comm]
      subst hM
      exact e
    · rw [e]
      obtain ⟨N, hN⟩ : ∃ N, N = (U.erase j).erase i := ⟨_, rfl⟩
      have memN : ∀ x, x ∈ N ↔ x ∈ U ∧ x ≠ j ∧ x ≠ i := fun x => by
        rw [hN, Finset.mem_erase, Finset.mem_erase]
        tauto
      have hiE : i ∈ U.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
      have hE : U.erase j = {i} ∪ N := by
        rw [hN]
        exact erase_split hiE
      have dE : Disjoint {i} N := by
        rw [hN]
        exact erase_disjoint _ _
      have hjM : j ∈ M := (memM j).mpr ⟨hj, Ne.symm hij⟩
      have hMN : M = {j} ∪ N := by
        ext x
        rw [Finset.mem_union, Finset.mem_singleton, memM, memN]
        constructor
        · rintro ⟨hx, hxi⟩
          by_cases hxj : x = j
          · exact Or.inl hxj
          · exact Or.inr ⟨hx, hxj, hxi⟩
        · rintro (rfl | ⟨hx, _, hxi⟩)
          exacts [⟨hj, Ne.symm hij⟩, ⟨hx, hxi⟩]
      have dM : Disjoint {j} N :=
        Finset.disjoint_singleton_left.mpr (fun h => ((memN j).mp h).2.1 rfl)
      have ssM : M ⊂ U :=
        Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ((memM x).mp hx).1,
          fun h => hiM (h.symm ▸ hi)⟩
      have h1 := ih (U.erase j) (Finset.erase_ssubset hj) i hiE N hE dE
      have h2 := ih M ssM j hjM N hMN dM
      obtain ⟨T, hT⟩ : ∃ T : Finset ι, T = {j} ∪ {i} := ⟨_, rfl⟩
      have dji : Disjoint ({j} : Finset ι) {i} :=
        Finset.disjoint_singleton.mpr (Ne.symm hij)
      have hT' : T = {i} ∪ {j} := hT.trans (Finset.union_comm _ _)
      have hUT : U = T ∪ N := by
        rw [hT, Finset.union_assoc, ← hE]
        exact erase_split hj
      have dTN : Disjoint T N := by
        rw [hT, Finset.disjoint_union_left]
        exact ⟨dM, dE⟩
      rw [h1, h2]
      rw [← mulV_assoc R L {j} {i} N T (U.erase j) U hT dji hE dE hUT dTN
        (erase_split hj) (erase_disjoint U j)]
      rw [mulV_comm R L {j} {i} T hT dji hT' dji.symm]
      exact mulV_assoc R L {i} {j} N T M U hT' dji.symm hMN dM hUT dTN hU hd _ _ _

/-- The product over a disjoint union is the product of the two products. -/
theorem cycleProd_union (J : Finset ι) : ∀ (K U : Finset ι) (hU : U = J ∪ K) (hd : Disjoint J K),
    cycleProd R L s U = mulV R L J K U hU hd (cycleProd R L s J) (cycleProd R L s K) := by
  induction J using Finset.strongInduction with
  | H J ih =>
    intro K U hU hd
    by_cases hJ : J = ∅
    · subst hJ
      have h : U = K := hU.trans (Finset.empty_union K)
      subst h
      rw [cycleProd_empty R L s ∅ rfl]
      exact (mulV_unit R L U hU hd _).symm
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hJ
      have haK : a ∉ K := fun h => Finset.disjoint_left.mp hd ha h
      have haU : a ∈ U := by
        rw [hU]
        exact Finset.mem_union_left _ ha
      have hE : U.erase a = J.erase a ∪ K := by
        rw [hU, Finset.erase_union_distrib, Finset.erase_eq_of_not_mem haK]
      have dE : Disjoint (J.erase a) K := Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hd
      have dU : Disjoint {a} (J.erase a ∪ K) := by
        rw [← hE]
        exact erase_disjoint _ _
      rw [cycleProd_insert R L s U a haU (U.erase a) (erase_split haU) (erase_disjoint U a),
        ih (J.erase a) (Finset.erase_ssubset ha) K (U.erase a) hE dE,
        cycleProd_insert R L s J a ha (J.erase a) (erase_split ha) (erase_disjoint J a)]
      exact (mulV_assoc R L {a} (J.erase a) K J (U.erase a) U (erase_split ha) (erase_disjoint J a)
        hE dE hU hd (erase_split haU) (erase_disjoint U a) _ _ _).symm

theorem cycleProd_single (i : ι) :
    cycleProd R L s {i} = vt R (singleIso L i) (s i) := by
  have h₁ : ({i} : Finset ι) = {i} ∪ ∅ := (Finset.union_empty _).symm
  have d₁ : Disjoint ({i} : Finset ι) ∅ := Finset.disjoint_empty_right _
  rw [cycleProd_insert R L s {i} i (Finset.mem_singleton_self i) ∅ h₁ d₁,
    mulV_comm R L {i} ∅ {i} h₁ d₁ (Finset.empty_union _).symm d₁.symm,
    cycleProd_empty R L s ∅ rfl]
  exact mulV_unit R L {i} _ _ _

theorem isTop_cycleProd (I : Finset ι)
    (h : ∀ i ∈ I, IsTop R (topVal R (unitLabels (labelAt L i)) Finset.univ (s i))) :
    IsTop R (topVal R L I (cycleProd R L s I)) := by
  induction I using Finset.strongInduction with
  | H I ih =>
    by_cases hI : I = ∅
    · rw [cycleProd_empty R L s I hI]
      exact isTop_unitV R L I hI
    · obtain ⟨i, hi, e⟩ := cycleProd_nonempty R L s I hI
      rw [e]
      exact isTop_mulV R L _ _ _ _ _ (isTop_vt R _ (h i hi))
        (ih _ (Finset.erase_ssubset hi) fun a ha => h a (Finset.mem_of_mem_erase ha))

end Product

theorem heq_apply {α : Type} {E : α → Type} (f : ∀ a, E a) {a b : α} (h : a = b) :
    HEq (f a) (f b) := by
  subst h
  exact HEq.rfl

/-- The product over a singleton is the transport along any identification which is the identity
on the obstruction spaces. -/
theorem cycleProd_single_iso {ι : Type} [DecidableEq ι] (L : GA.Labels.{0, 0} ι)
    (s : (i : ι) → (vectorMinus R (unitLabels (labelAt L i)) (Finset.univ : Finset Unit)).X 0)
    (i : ι) (ψ : FinIso (unitLabels (labelAt L i)) (Finset.univ : Finset Unit) L {i})
    (hobs : ∀ (a : (Finset.univ : Finset Unit)) (v : (unitLabels (labelAt L i)).E a.val),
      HEq (ψ.obs a v) v) :
    cycleProd R L s {i} = vt R ψ (s i) := by
  rw [cycleProd_single]
  refine vt_congr R _ _ (fun v => ?_) _
  funext b
  obtain ⟨a, rfl⟩ := ψ.idx.surjective b
  have e : ψ.idx a = (singleIso L i).idx a :=
    Subtype.ext ((Finset.mem_singleton.mp (ψ.idx a).2).trans
      (Finset.mem_singleton.mp ((singleIso L i).idx a).2).symm)
  apply eq_of_heq
  refine (heq_apply (obsEq (singleIso L i) v) e).trans ?_
  rw [obsEq_apply, obsEq_apply]
  exact (hobs a (v a)).symm

theorem cycleProd_transport_single {κ : Type} [DecidableEq κ] (M : GA.Labels.{0, 0} κ)
    (s' : (j : κ) → (vectorMinus R (unitLabels (labelAt M j)) (Finset.univ : Finset Unit)).X 0)
    (j : κ) (K : Finset κ) (hK : K = {j}) (l : IndexLabel) (hl : l = labelAt M j)
    (x : (vectorMinus R (unitLabels l) (Finset.univ : Finset Unit)).X 0) (hx : HEq x (s' j))
    (χ : FinIso (unitLabels l) (Finset.univ : Finset Unit) M K)
    (hχ : ∀ (a : (Finset.univ : Finset Unit)) (v : (unitLabels l).E a.val), HEq (χ.obs a v) v) :
    vt R χ x = cycleProd R M s' K := by
  subst hl hK
  rw [eq_of_heq hx]
  exact (cycleProd_single_iso R M s' j χ hχ).symm

theorem cycleProd_vt {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (L : GA.Labels.{0, 0} ι)
    (s : (i : ι) → (vectorMinus R (unitLabels (labelAt L i)) (Finset.univ : Finset Unit)).X 0)
    (M : GA.Labels.{0, 0} κ)
    (s' : (j : κ) → (vectorMinus R (unitLabels (labelAt M j)) (Finset.univ : Finset Unit)).X 0)
    (I : Finset ι) : ∀ (K : Finset κ) (ψ : FinIso L I M K),
    (∀ a : I, labelAt M (ψ.idx a).val = labelAt L a.val) →
    (∀ (a : I) (v : L.E a.val), HEq (ψ.obs a v) v) →
    (∀ a : I, HEq (s' (ψ.idx a).val) (s a.val)) →
    vt R ψ (cycleProd R L s I) = cycleProd R M s' K := by
  induction I using Finset.strongInduction with
  | H I ih =>
    intro K ψ hlab hobs hs
    by_cases hI : I = ∅
    · have hK : K = ∅ := Finset.card_eq_zero.mp (by
        rw [← Fintype.card_coe, ← Fintype.card_congr ψ.idx, Fintype.card_coe, hI]
        rfl)
      rw [cycleProd_empty R L s I hI, cycleProd_empty R M s' K hK]
      exact vt_unitV R ψ hI hK
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hI
      have hS : ({i} : Finset ι) ⊆ I := Finset.singleton_subset_iff.mpr hi
      have hT : I.erase i ⊆ I := Finset.erase_subset _ _
      have hU' : K = imgSet ψ {i} ∪ imgSet ψ (I.erase i) := by
        apply Finset.Subset.antisymm
        · intro b hb
          obtain ⟨a, ha⟩ := ψ.idx.surjective ⟨b, hb⟩
          have hb' : b = (ψ.idx a).val := by rw [ha]
          rw [Finset.mem_union, hb', idx_mem_imgSet, idx_mem_imgSet, Finset.mem_singleton,
            Finset.mem_erase]
          by_cases h : a.val = i
          exacts [Or.inl h, Or.inr ⟨h, a.2⟩]
        · exact Finset.union_subset (imgSet_subset _ _) (imgSet_subset _ _)
      have hd' : Disjoint (imgSet ψ {i}) (imgSet ψ (I.erase i)) := by
        refine Finset.disjoint_left.mpr fun b h₁ h₂ => ?_
        obtain ⟨_, m₁⟩ := (mem_imgSet ψ _ b).mp h₁
        obtain ⟨_, m₂⟩ := (mem_imgSet ψ _ b).mp h₂
        exact (Finset.mem_erase.mp m₂).1 (Finset.mem_singleton.mp m₁)
      rw [cycleProd_insert R L s I i hi (I.erase i) (erase_split hi) (erase_disjoint I i),
        vt_mulV R ψ {i} (I.erase i) (erase_split hi) (erase_disjoint I i) hS hT hU' hd',
        cycleProd_union R M s' (imgSet ψ {i}) (imgSet ψ (I.erase i)) K hU' hd']
      congr 1
      · rw [vt_comp]
        have himg : imgSet ψ {i} = {(ψ.idx ⟨i, hi⟩).val} := by
          ext b
          rw [mem_imgSet, Finset.mem_singleton]
          constructor
          · rintro ⟨hb, m⟩
            have e : ψ.idx.symm ⟨b, hb⟩ = ⟨i, hi⟩ := Subtype.ext (Finset.mem_singleton.mp m)
            rw [← e, ψ.idx.apply_symm_apply]
          · rintro rfl
            refine ⟨(ψ.idx ⟨i, hi⟩).2, ?_⟩
            rw [Subtype.coe_eta, ψ.idx.symm_apply_apply]
            exact Finset.mem_singleton_self i
        exact cycleProd_transport_single R M s' _ _ himg (labelAt L i) (hlab ⟨i, hi⟩).symm (s i)
          (hs ⟨i, hi⟩).symm _ (fun _ v => hobs ⟨i, hi⟩ v)
      · exact ih _ (Finset.erase_ssubset hi) _ (finRes ψ (I.erase i) hT)
          (fun a => hlab ⟨a.val, hT a.2⟩) (fun a v => hobs ⟨a.val, hT a.2⟩ v)
          (fun a => hs ⟨a.val, hT a.2⟩)

/-! ### Old and new obstruction coordinates -/

section Adjoin
variable {ι : Type} [DecidableEq ι] [Fintype ι] (L : GA.Labels.{0, 0} ι) (S : Set ι)
  [Fintype ↥S]

theorem tensorIn_castX (A B C : HA.ComplexOf R) (F : HA.tensorCx A B ⟶ C) {i j i' j' n n' : ℤ}
    (hi : i = i') (hj : j = j') (hn : n = n') (h : i + j = n) (h' : i' + j' = n')
    (x : A.X i) (y : B.X j) :
    HA.castX C hn ((F.f n).hom (HA.tensorIn A B n i j h (x ⊗ₜ[R] y))) =
      (F.f n').hom (HA.tensorIn A B n' i' j' h' (HA.castX A hi x ⊗ₜ[R] HA.castX B hj y)) := by
  subst hi hj hn
  rfl

theorem regradeIso_castX (C : ChainComplex (ModuleCat.{0} R) ℕ) (d : ℤ) {a b : ℕ} (h : a = b)
    (e : d - (a : ℤ) = d - (b : ℤ)) (z : ((HA.regradeFunctor R d).obj C).X (d - (a : ℤ))) :
    (HA.regradeIso R d C b).hom (HA.castX ((HA.regradeFunctor R d).obj C) e z) =
      HA.relCast R (congrArg C.X h) ((HA.regradeIso R d C a).hom z) := by
  subst h
  rfl

theorem castX_trans (C : HA.ComplexOf R) {a b c : ℤ} (h : a = b) (h' : b = c) (x : C.X a) :
    HA.castX C h' (HA.castX C h x) = HA.castX C (h.trans h') x := by
  subst h h'
  rfl

theorem topVal_vectorProduct (x : (vectorMinus R (L.restrict S) Finset.univ).X 0)
    (y : (vectorMinus R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X 0) :
    topVal R L Finset.univ
        (((vectorProduct R L S).f 0).hom (HA.tensorIn _ _ 0 0 0 (add_zero 0) (x ⊗ₜ[R] y))) =
      mul R (adjoinEquiv L S) (GA.dimE (L.restrict S) Finset.univ)
        (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) (GA.dimE L Finset.univ)
        (adjoin_dimE L S) (finrank_obstruction _ _) (finrank_obstruction _ _)
        (topVal R (L.restrict S) Finset.univ x)
        (topVal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) y) := by
  obtain ⟨m, hm⟩ : ∃ m, m = GA.dimE (L.restrict S) Finset.univ := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) :=
    ⟨_, rfl⟩
  have hmn : GA.dimE (L.restrict S) Finset.univ +
      GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) = GA.dimE L Finset.univ :=
    adjoin_dimE L S
  set a := topEquiv R (vectorChains R (L.restrict S) Finset.univ)
    (GA.dimE (L.restrict S) Finset.univ) x with ha
  set b := topEquiv R (vectorChains R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
    (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) y with hb
  have hx : HA.castX (vectorMinus R (L.restrict S) Finset.univ)
      (show (0 : ℤ) = (GA.dimE (L.restrict S) Finset.univ : ℤ) -
        (GA.dimE (L.restrict S) Finset.univ : ℤ) from (sub_self _).symm) x =
      (HA.regradeIso R (GA.dimE (L.restrict S) Finset.univ : ℤ)
        (vectorChains R (L.restrict S) Finset.univ)
        (GA.dimE (L.restrict S) Finset.univ)).inv a :=
    (Iso.hom_inv_id_apply (HA.regradeIso R (GA.dimE (L.restrict S) Finset.univ : ℤ)
      (vectorChains R (L.restrict S) Finset.univ) (GA.dimE (L.restrict S) Finset.univ)) _).symm
  have hy : HA.castX (vectorMinus R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
      (show (0 : ℤ) = (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) -
        (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) from (sub_self _).symm)
      y =
      (HA.regradeIso R (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
        (vectorChains R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
        (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))).inv b :=
    (Iso.hom_inv_id_apply (HA.regradeIso R
      (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
      (vectorChains R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
      (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) _).symm
  have e₀ : (0 : ℤ) = (GA.dimE L Finset.univ : ℤ) -
      ((GA.dimE (L.restrict S) Finset.univ +
        GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℕ) : ℤ) := by
    rw [hmn, sub_self]
  have hc := tensorIn_castX R _ _ _ (vectorProduct R L S) (n := 0) (i := 0) (j := 0)
    (show (0 : ℤ) = (GA.dimE (L.restrict S) Finset.univ : ℤ) -
      (GA.dimE (L.restrict S) Finset.univ : ℤ) from (sub_self _).symm)
    (show (0 : ℤ) = (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) -
      (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) from (sub_self _).symm)
    e₀ (add_zero 0) (by omega) x y
  rw [hx, hy] at hc
  have ht : topEquiv R (vectorChains R L Finset.univ) (GA.dimE L Finset.univ)
      (((vectorProduct R L S).f 0).hom (HA.tensorIn _ _ 0 0 0 (add_zero 0) (x ⊗ₜ[R] y))) =
      HA.relCast R (congrArg (vectorChains R L Finset.univ).X hmn)
        ((HA.regradeIso R (GA.dimE L Finset.univ : ℤ) (vectorChains R L Finset.univ)
          (GA.dimE (L.restrict S) Finset.univ +
            GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))).hom
          (HA.castX (vectorMinus R L Finset.univ) e₀
            (((vectorProduct R L S).f 0).hom
              (HA.tensorIn _ _ 0 0 0 (add_zero 0) (x ⊗ₜ[R] y))))) := by
    refine Eq.trans ?_ (regradeIso_castX R (vectorChains R L Finset.univ)
      (GA.dimE L Finset.univ : ℤ) hmn (by rw [hmn]) _)
    refine congrArg (HA.regradeIso R (GA.dimE L Finset.univ : ℤ) (vectorChains R L Finset.univ)
      (GA.dimE L Finset.univ)).hom ?_
    exact (castX_trans R _ e₀ _ _).symm
  rw [hc] at ht
  have hp := DeformationProduct.productMap_component R L S
    ({0}ᶜ : Set (GA.E (L.restrict S) Finset.univ))
    (fun γ => GA.rhoMap (L.restrict S) Finset.univ γ)
    (fun γ => GA.rhoMap_mapsTo (L.restrict S) Finset.univ γ)
    ({0}ᶜ : Set (GA.E L Finset.univ))
    (fun γ => GA.rhoMap L Finset.univ γ) (fun γ => GA.rhoMap_mapsTo L Finset.univ γ)
    ⟨adjoinEquiv L S, (adjoinEquiv L S).continuous⟩
    (ExteriorDual.prod_mapsTo (adjoinEquiv L S))
    (fun γ y v => Adjoin.vec_action S L y v γ) (GA.dimE (L.restrict S) Finset.univ : ℤ)
    (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
    (GA.dimE L Finset.univ : ℤ) (by exact_mod_cast (adjoin_dimE L S).symm)
    (GA.dimE (L.restrict S) Finset.univ)
    (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) a b
  have hsign : HA.shiftSign R ((GA.dimE (L.restrict S) Finset.univ : ℤ) *
      ((GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) -
        (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ))) = 1 := by
    rw [sub_self, mul_zero]
    rfl
  rw [hsign, one_smul] at hp
  change fixedVal R L Finset.univ (vectorPair R L Finset.univ) (vectorAction R L Finset.univ)
    (GA.dimE L Finset.univ) (topEquiv R (vectorChains R L Finset.univ) (GA.dimE L Finset.univ)
      (((vectorProduct R L S).f 0).hom (HA.tensorIn _ _ 0 0 0 (add_zero 0) (x ⊗ₜ[R] y)))) = _
  rw [ht]
  refine (DeformationProduct.fixedVal_relCast R L Finset.univ (vectorPair R L Finset.univ)
    (vectorAction R L Finset.univ) hmn _).trans ?_
  refine (congrArg _ hp).trans ?_
  change TensorProduct.map (HA.relCast R (congrArg (vectorPair R L Finset.univ).X hmn))
      LinearMap.id
      (DeformationProduct.rawPair R L S _ _ _ _ _ _
        (topVal R (L.restrict S) Finset.univ x)
        (topVal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) y)) = _
  generalize topVal R (L.restrict S) Finset.univ x = u
  generalize topVal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) y = v
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | tmul c φ =>
    induction v using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul d ψ => rfl

/-- The identification of the old indices inside all indices. -/
def oldIso : FinIso (L.restrict S) Finset.univ L (GA.upSet S Finset.univ) where
  idx :=
    { toFun := fun a => ⟨a.val.val, GA.mem_upSet.mpr ⟨a.val.2, a.2⟩⟩
      invFun := fun b => ⟨⟨b.val, (GA.mem_upSet.mp b.2).1⟩, Finset.mem_univ _⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  gam a := MulEquiv.refl (L.Γ a.val.val)
  obs a := ContinuousLinearEquiv.refl ℝ (L.E a.val.val)
  obs_act _ _ _ := rfl

theorem vectorProduct_eq_mulV (x : (vectorMinus R (L.restrict S) Finset.univ).X 0)
    (y : (vectorMinus R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X 0)
    (hU : Finset.univ = GA.upSet S Finset.univ ∪ (Finset.univ \ GA.upSet S Finset.univ))
    (hd : Disjoint (GA.upSet S Finset.univ) (Finset.univ \ GA.upSet S Finset.univ)) :
    ((vectorProduct R L S).f 0).hom (HA.tensorIn _ _ 0 0 0 (add_zero 0) (x ⊗ₜ[R] y)) =
      mulV R L (GA.upSet S Finset.univ) (Finset.univ \ GA.upSet S Finset.univ) Finset.univ hU hd
        (vt R (oldIso L S) x) y := by
  apply topVal_injective R L Finset.univ
  rw [topVal_vectorProduct, topVal_mulV, topVal_vt]
  have hγ : ∀ e f, ContinuousLinearEquiv.refl ℝ (GA.E L Finset.univ) (adjoinEquiv L S (e, f)) =
      joinEq L (GA.upSet S Finset.univ) (Finset.univ \ GA.upSet S Finset.univ) Finset.univ hU hd
        (obsEq (oldIso L S) e, ContinuousLinearEquiv.refl ℝ _ f) := by
    intro e f
    funext a
    change Adjoin.vec S L e f a = _
    by_cases h : a.val ∈ S
    · have h' : a.val ∈ GA.upSet S Finset.univ := GA.mem_upSet.mpr ⟨h, Finset.mem_univ _⟩
      rw [Adjoin.vec_in S L _ _ a h, joinEq_left L _ a h']
      exact (obsEq_apply (oldIso L S) e ⟨⟨a.val, h⟩, Finset.mem_univ _⟩).symm
    · have h' : a.val ∉ GA.upSet S Finset.univ := fun c => h (GA.mem_upSet.mp c).1
      rw [Adjoin.vec_out S L _ _ a h,
        joinEq_right L _ a h' (Finset.mem_sdiff.mpr ⟨a.2, h'⟩)]
      rfl
  have hp : Module.finrank ℝ (GA.E L (GA.upSet S Finset.univ)) =
      GA.dimE (L.restrict S) Finset.univ :=
    (finrank_obstruction L _).trans (dimE_eq (oldIso L S)).symm
  have key := mul_tr R (adjoinEquiv L S)
    (joinEq L (GA.upSet S Finset.univ) (Finset.univ \ GA.upSet S Finset.univ) Finset.univ hU hd)
    (obsEq (oldIso L S)) (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _) hγ
    (GA.dimE (L.restrict S) Finset.univ)
    (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) (GA.dimE L Finset.univ)
    (adjoin_dimE L S) (finrank_obstruction _ _) (finrank_obstruction _ _) hp
    (finrank_obstruction _ _) (topVal R (L.restrict S) Finset.univ x)
    (topVal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) y)
  rw [tr_refl R (ContinuousLinearEquiv.refl ℝ (GA.E L (Finset.univ \ GA.upSet S Finset.univ :
      Finset ι))) (fun _ => rfl),
    tr_refl R (ContinuousLinearEquiv.refl ℝ (GA.E L Finset.univ)) (fun _ => rfl)] at key
  rw [← key]
  unfold mulTop
  exact (mul_castTop R (joinEq L (GA.upSet S Finset.univ) (Finset.univ \ GA.upSet S Finset.univ)
    Finset.univ hU hd) (dimE_eq (oldIso L S)) rfl rfl (adjoin_dimE L S) (dim_join L hU hd) hp
    (finrank_obstruction _ _) (finrank_obstruction _ _) (finrank_obstruction _ _) _ _).symm

end Adjoin

theorem proved :
    (∀ l : IndexLabel, unitLabels l =
      ({ Γ := fun _ => l.Γ, group := fun _ => l.group, finiteGroup := fun _ => l.finiteGroup,
         E := fun _ => l.E, normed := fun _ => l.normed, normedSpace := fun _ => l.normedSpace,
         finiteDimensional := fun _ => l.finiteDimensional, ρ := fun _ => l.ρ } :
        GA.Labels.{0, 0} Unit)) ∧
    ∀ (R : Type) [CommRing R],
      (∀ (ι : Type) [DecidableEq ι] (L : GA.Labels.{0, 0} ι) (I : Finset ι)
          (x : (vectorMinus R L I).X 0),
        IsFund R L I x ↔
          ((vectorMinus R L I).d 0 1).hom x = 0 ∧
          ∃ c : (vectorChains R L I).cycles (GA.dimE L I),
            ((vectorChains R L I).iCycles (GA.dimE L I)).hom c =
              (vectorMinusIso R L I (GA.dimE L I)).hom.hom
                (HA.castX (vectorMinus R L I)
                  (show (0 : ℤ) = (GA.dimE L I : ℤ) - (GA.dimE L I : ℤ) by omega) x) ∧
            IsVectorFundamental R L I (((vectorChains R L I).homologyπ (GA.dimE L I)).hom c)) ∧
      ∀ (ι : Type) [DecidableEq ι] [Fintype ι] (L : GA.Labels.{0, 0} ι)
        (s : (i : ι) → (vectorMinus R (unitLabels (labelAt L i))
            (Finset.univ : Finset Unit)).X 0),
        (GA.UnitsAt L R → ∀ I : Finset ι,
          (∀ i ∈ I, IsFund R (unitLabels (labelAt L i)) Finset.univ (s i)) →
            IsFund R L I (cycleProd R L s I)) ∧
        (∀ (i : ι) (ψ : AugmentedFlow.FinIso (unitLabels (labelAt L i))
              (Finset.univ : Finset Unit) L {i}),
          (∀ (a : (Finset.univ : Finset Unit))
              (g : (unitLabels (labelAt L i)).Γ a.val), HEq (ψ.gam a g) g) →
          (∀ (a : (Finset.univ : Finset Unit))
              (v : (unitLabels (labelAt L i)).E a.val), HEq (ψ.obs a v) v) →
          cycleProd R L s {i} =
            ((AugmentedFlow.vectorTransport ψ R).f 0).hom (s i)) ∧
        (∀ (κ : Type) [DecidableEq κ] [Fintype κ] (M : GA.Labels.{0, 0} κ) (I : Finset ι)
            (K : Finset κ) (ψ : AugmentedFlow.FinIso L I M K),
          (∀ a : I, labelAt M (ψ.idx a).val = labelAt L a.val) →
          (∀ (a : I) (g : L.Γ a.val), HEq (ψ.gam a g) g) →
          (∀ (a : I) (v : L.E a.val), HEq (ψ.obs a v) v) →
          ∀ s' : (j : κ) → (vectorMinus R (unitLabels (labelAt M j))
              (Finset.univ : Finset Unit)).X 0,
            (∀ a : I, HEq (s' (ψ.idx a).val) (s a.val)) →
            ((AugmentedFlow.vectorTransport ψ R).f 0).hom (cycleProd R L s I) =
              cycleProd R M s' K) ∧
        (∀ (S : Set ι) [Fintype ↥S],
          ((vectorProduct R L S).f 0).hom
              (HA.tensorIn _ _ 0 0 0 (add_zero 0)
                (cycleProd R (L.restrict S) (fun a => s a.val) Finset.univ ⊗ₜ[R]
                  cycleProd R L s (Finset.univ \ GA.upSet S Finset.univ))) =
            cycleProd R L s Finset.univ) := by
  refine ⟨fun l => rfl, ?_⟩
  intro R _
  refine ⟨fun ι _ L I x => Iff.rfl, ?_⟩
  intro ι _ _ L s
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ I h
    rw [isFund_iff]
    exact isTop_cycleProd R L s I fun i hi => (isFund_iff R _ _ _).mp (h i hi)
  · intro i ψ _ hobs
    exact cycleProd_single_iso R L s i ψ hobs
  · intro κ _ _ M I K ψ hlab _ hobs s' hs
    exact cycleProd_vt R L s M s' I K ψ hlab hobs hs
  · intro S _
    have hU : (Finset.univ : Finset ι) =
        GA.upSet S Finset.univ ∪ (Finset.univ \ GA.upSet S Finset.univ) :=
      (Finset.union_sdiff_of_subset (Finset.subset_univ _)).symm
    have hd : Disjoint (GA.upSet S Finset.univ) (Finset.univ \ GA.upSet S Finset.univ) :=
      Finset.disjoint_sdiff
    have e : vt R (oldIso L S) (cycleProd R (L.restrict S) (fun a => s a.val) Finset.univ) =
        cycleProd R L s (GA.upSet S Finset.univ) :=
      cycleProd_vt R (L.restrict S) (fun a => s a.val) L s Finset.univ _ (oldIso L S)
        (fun _ => rfl) (fun _ _ => HEq.rfl) (fun _ => HEq.rfl)
    rw [vectorProduct_eq_mulV R L S _ _ hU hd, e]
    exact (cycleProd_union R L s _ _ _ hU hd).symm

end ImplicitAtlas.Full.FA.CycleProduct
end
