import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.Features
import ImplicitAtlas.Impl.Full.FA.AugBoundaryAlgebra.Defs

/-!
# The Boolean structure of the proper strata

The strata above a proper stratum `a`, the top one excluded, form the Boolean lattice on the
features of `a` with its top removed; this gives the incidence data used by the cellular model.
-/

noncomputable section

open CategoryTheory
open scoped Classical

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Full.FA.AugBoundaryStratum

open ImplicitAtlas.Full ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass

universe v u

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] (W : FModule C P)
  (h : W.Supp t)

/-- A stratum below the top one. -/
abbrev Proper : Type _ := {a : W.Strata t // a ≠ FModule.Strata.top W t h}

variable {W h}

theorem codim_pos_of_proper (a : Proper W h) : 0 < a.1.codim :=
  Nat.pos_of_ne_zero fun e => a.2 ((FModule.Strata.codim_eq_zero_iff W t h a.1).1 e)

theorem proper_of_feats_nonempty {a : W.Strata t} (ha : (feats a.1).Nonempty) :
    a ≠ FModule.Strata.top W t h := by
  intro e
  have : a.codim = 0 := (FModule.Strata.codim_eq_zero_iff W t h a).2 e
  rw [← strata_card_feats W a, Finset.card_eq_zero] at this
  exact ha.ne_empty this

theorem feats_nonempty_of_proper (a : Proper W h) : (feats a.1.1).Nonempty := by
  rw [← Finset.card_pos, strata_card_feats W a.1]
  exact codim_pos_of_proper a

theorem proper_le_iff (a b : Proper W h) : a ≤ b ↔ feats b.1.1 ⊆ feats a.1.1 :=
  strata_le_iff W a.1 b.1

theorem proper_lt_iff (a b : Proper W h) : a < b ↔ feats b.1.1 ⊂ feats a.1.1 := by
  rw [lt_iff_le_not_le, proper_le_iff, proper_le_iff, Finset.ssubset_def]

/-- The proper stratum above `a` obtained by keeping the nonempty set `F` of its features. -/
theorem exists_proper (a : Proper W h) (F : Finset (Feature t)) (hF : F ⊆ feats a.1.1)
    (hne : F.Nonempty) : ∃ b : Proper W h, a ≤ b ∧ feats b.1.1 = F := by
  obtain ⟨b, hab, hb⟩ := strata_exists_feats W a.1 F hF
  exact ⟨⟨b, proper_of_feats_nonempty (hb ▸ hne)⟩, hab, hb⟩

theorem proper_ext {a b : Proper W h} (e : feats a.1.1 = feats b.1.1) : a = b :=
  Subtype.ext (strata_feats_injective W e)

/-! ## The Boolean lattice above a proper stratum -/

def rank (a : Proper W h) : ℕ := a.1.codim - 1

theorem card_feats_proper (a : Proper W h) : (feats a.1.1).card = rank a + 1 := by
  rw [strata_card_feats W a.1, rank]
  have := codim_pos_of_proper a
  omega

/-- A numbering of the features of `a`. -/
def numbering (a : Proper W h) : ↥(feats a.1.1) ≃ Fin (rank a + 1) :=
  (feats a.1.1).equivFinOfCardEq (card_feats_proper a)

/-- The features of `a` removed in `b`. -/
def removed (a b : Proper W h) : Finset (Fin (rank a + 1)) :=
  Finset.univ.filter fun i => ((numbering a).symm i).1 ∉ feats b.1.1

theorem mem_removed (a b : Proper W h) (i : Fin (rank a + 1)) :
    i ∈ removed a b ↔ ((numbering a).symm i).1 ∉ feats b.1.1 := by
  simp [removed]

theorem removed_ne_univ {a b : Proper W h} (hab : a ≤ b) : removed a b ≠ Finset.univ := by
  intro e
  obtain ⟨x, hx⟩ := feats_nonempty_of_proper b
  have hxa : x ∈ feats a.1.1 := (proper_le_iff a b).1 hab hx
  have : numbering a ⟨x, hxa⟩ ∈ removed a b := e ▸ Finset.mem_univ _
  rw [mem_removed, Equiv.symm_apply_apply] at this
  exact this hx

theorem card_removed {a b : Proper W h} (hab : a ≤ b) :
    rank b + (removed a b).card = rank a := by
  have hsub := (proper_le_iff a b).1 hab
  have e : (removed a b).card = (feats a.1.1 \ feats b.1.1).card := by
    refine Finset.card_bij (fun i _ => ((numbering a).symm i).1) (fun i hi => ?_)
      (fun i _ j _ e => (numbering a).symm.injective (Subtype.ext e)) (fun x hx => ?_)
    · exact Finset.mem_sdiff.2 ⟨((numbering a).symm i).2, (mem_removed a b i).1 hi⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hx
      refine ⟨numbering a ⟨x, h1⟩, (mem_removed a b _).2 ?_, ?_⟩
      · rwa [Equiv.symm_apply_apply]
      · exact congrArg Subtype.val ((numbering a).symm_apply_apply ⟨x, h1⟩)
  rw [e, Finset.card_sdiff hsub, card_feats_proper a, card_feats_proper b]
  have := Finset.card_le_card hsub
  rw [card_feats_proper a, card_feats_proper b] at this
  omega

theorem removed_subset_iff {a b c : Proper W h} (hab : a ≤ b) (hac : a ≤ c) :
    removed a b ⊆ removed a c ↔ b ≤ c := by
  rw [proper_le_iff]
  constructor
  · intro hs x hx
    have hxa : x ∈ feats a.1.1 := (proper_le_iff a c).1 hac hx
    by_contra hxb
    have : numbering a ⟨x, hxa⟩ ∈ removed a b :=
      (mem_removed a b _).2 (by rwa [Equiv.symm_apply_apply])
    have := hs this
    rw [mem_removed, Equiv.symm_apply_apply] at this
    exact this hx
  · intro hs i hi
    rw [mem_removed] at hi ⊢
    exact fun hc => hi (hs hc)

theorem exists_removed (a : Proper W h) (T : Finset (Fin (rank a + 1))) (hT : T ≠ Finset.univ) :
    ∃ b : Proper W h, a ≤ b ∧ removed a b = T := by
  set F : Finset (Feature t) := Tᶜ.image fun i => ((numbering a).symm i).1 with hF
  have hsub : F ⊆ feats a.1.1 := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact ((numbering a).symm i).2
  have hne : F.Nonempty := by
    have : Tᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      exact fun e => hT (by simpa using congrArg (·ᶜ) e)
    exact this.image _
  obtain ⟨b, hab, hb⟩ := exists_proper a F hsub hne
  refine ⟨b, hab, ?_⟩
  ext i
  rw [mem_removed, hb, hF, Finset.mem_image]
  constructor
  · intro hi
    by_contra hiT
    exact hi ⟨i, Finset.mem_compl.2 hiT, rfl⟩
  · rintro hi ⟨j, hj, e⟩
    rw [(numbering a).symm.injective (Subtype.ext e)] at hj
    exact Finset.mem_compl.1 hj hi

/-- The strata above `a` form the Boolean lattice without its top. -/
theorem boolean (a : Proper W h) :
    ∃ e : Set.Ici a ≃o {T : Finset (Fin (rank a + 1)) // T ≠ Finset.univ},
      ∀ c : Set.Ici a, rank c.1 + (e c).1.card = rank a := by
  let f : Set.Ici a → {T : Finset (Fin (rank a + 1)) // T ≠ Finset.univ} :=
    fun c => ⟨removed a c.1, removed_ne_univ c.2⟩
  have hle : ∀ b c : Set.Ici a, f b ≤ f c ↔ b ≤ c := fun b c => removed_subset_iff b.2 c.2
  have hinj : Function.Injective f := fun b c e =>
    le_antisymm ((hle b c).1 e.le) ((hle c b).1 e.ge)
  have hsurj : Function.Surjective f := fun T => by
    obtain ⟨b, hab, hb⟩ := exists_removed a T.1 T.2
    exact ⟨⟨b, hab⟩, Subtype.ext hb⟩
  exact ⟨⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun {b c} => hle b c⟩, fun c => card_removed c.2⟩

/-! ## The incidence signs -/

instance featureWellOrder : IsWellOrder (Feature t) WellOrderingRel := inferInstance

/-- A fixed total order on features. -/
def featureOrder : LinearOrder (Feature t) := IsWellOrder.linearOrder WellOrderingRel

attribute [local instance] featureOrder

/-- The number of features in `F` before all those removed from `F` to get `G`. -/
def below (F G : Finset (Feature t)) : ℕ := (F.filter fun x => ∀ y ∈ F \ G, x < y).card

def eps (a b : Proper W h) : ℤˣ := (-1) ^ below (feats a.1.1) (feats b.1.1)

theorem below_erase {F G : Finset (Feature t)} {f : Feature t} (hf : F \ G = {f}) :
    below F G = (F.filter fun x => x < f).card := by
  rw [below, hf]
  simp

/-- Two features of `a`, removed in the two possible orders, give opposite signs. -/
theorem eps_cancel {F : Finset (Feature t)} {f g : Feature t} (hf : f ∈ F) (hg : g ∈ F)
    (hfg : f < g) {G : Finset (Feature t)} (hG : G = (F.erase f).erase g) :
    ((-1 : ℤˣ) ^ below F (F.erase f) * (-1) ^ below (F.erase f) G : ℤ) +
      ((-1 : ℤˣ) ^ below F (F.erase g) * (-1) ^ below (F.erase g) G : ℤ) = 0 := by
  have h1 : F \ F.erase f = {f} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton, not_and]
    exact ⟨fun ⟨hx, h⟩ => by_contra fun hn => h hn hx, fun e => ⟨e ▸ hf, fun hn => absurd e hn⟩⟩
  have h2 : F \ F.erase g = {g} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton, not_and]
    exact ⟨fun ⟨hx, h⟩ => by_contra fun hn => h hn hx, fun e => ⟨e ▸ hg, fun hn => absurd e hn⟩⟩
  have h3 : F.erase f \ G = {g} := by
    ext x
    simp only [hG, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hxf, hx⟩, h⟩
      by_contra hn
      exact h ⟨hn, hxf, hx⟩
    · rintro rfl
      exact ⟨⟨hfg.ne', hg⟩, fun h => h.1 rfl⟩
  have h4 : F.erase g \ G = {f} := by
    ext x
    simp only [hG, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hxg, hx⟩, h⟩
      by_contra hn
      exact h ⟨hxg, hn, hx⟩
    · rintro rfl
      exact ⟨⟨hfg.ne, hf⟩, fun h => h.2.1 rfl⟩
  rw [below_erase h1, below_erase h2, below_erase h3, below_erase h4]
  have e1 : ((F.erase f).filter fun x => x < g).card + 1 = (F.filter fun x => x < g).card := by
    rw [Finset.filter_erase]
    exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hf, hfg⟩)
  have e2 : (F.erase g).filter (fun x => x < f) = F.filter fun x => x < f := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun e => lt_asymm hfg (e ▸ h.2), h.1⟩, h.2⟩⟩
  rw [e2, ← e1, pow_succ]
  push_cast
  ring

end ImplicitAtlas.Full.FA.AugBoundaryStratum

end
