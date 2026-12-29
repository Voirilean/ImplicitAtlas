import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Merge
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Cycle
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R]
variable {ι κ μ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
  {L : GA.Labels.{0,0} ι} {M : GA.Labels.{0,0} κ} {N : GA.Labels.{0,0} μ}

variable {α β γ : Type} [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]
  [DecidableEq γ] [Fintype γ] [Fintype ι] [Fintype κ] [Fintype μ]

abbrev extra (r : α → β) [Fintype ↥(Set.range r)] : Finset β :=
  Finset.univ \ GA.upSet (Set.range r) Finset.univ

omit [DecidableEq α] [Fintype α] in
theorem extra_mem (r : α → β) [Fintype ↥(Set.range r)] (b : β) :
    b ∈ extra r ↔ b ∉ Set.range r := mem_compl_up _ _

omit [DecidableEq ι] [Fintype ι] in
theorem id_preserves (s : Seeds R L) : Preserves R L L s s id :=
  ⟨Function.injective_id, fun _ => rfl, fun _ => HEq.rfl⟩

omit [DecidableEq α] [Fintype α] in
theorem parts {r : α → β} {s : β → γ} {t : α → γ}
    [Fintype ↥(Set.range r)] [Fintype ↥(Set.range s)] [Fintype ↥(Set.range t)]
    (hs : Function.Injective s) (e : ∀ a, s (r a) = t a) :
    extra t = (extra r).image s ∪ (extra s).image id ∧
      Disjoint ((extra r).image s) ((extra s).image id) := by
  rw [Finset.image_id]
  constructor
  · ext a
    rw [extra_mem, Finset.mem_union, Finset.mem_image, extra_mem]
    constructor
    · intro h
      by_cases hx : a ∈ Set.range s
      · obtain ⟨b,rfl⟩ := hx
        refine Or.inl ⟨b,(extra_mem r _).2 ?_,rfl⟩
        rintro ⟨u,rfl⟩
        exact h ⟨u,(e u).symm⟩
      · exact Or.inr hx
    · rintro (⟨b,hb,rfl⟩|h) ⟨x,hx⟩
      · exact (extra_mem r _).1 hb ⟨x,hs ((e x).trans hx)⟩
      · exact h ⟨r x,(e x).trans hx⟩
  · refine Finset.disjoint_left.2 ?_
    intro a ha h
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.1 ha
    exact (extra_mem s _).1 h ⟨b,rfl⟩

omit [DecidableEq α] [DecidableEq β] in
theorem sum_parts {r : α → ι} {s : β → κ} {i : ι ⊕ κ → μ} {t : α ⊕ β → μ}
    [Fintype ↥(Set.range r)] [Fintype ↥(Set.range s)] [Fintype ↥(Set.range i)]
    [Fintype ↥(Set.range t)] (hi : Function.Injective i)
    (e : ∀ x, i (Sum.map r s x) = t x) :
    let X := (extra r).image (i ∘ Sum.inl)
    let Y := (extra s).image (i ∘ Sum.inr)
    Disjoint X Y ∧ extra t = (X ∪ Y).image id ∪ (extra i).image id ∧
      Disjoint ((X ∪ Y).image id) ((extra i).image id) := by
  have e' : (extra (Sum.map r s)).image i =
      (extra r).image (i ∘ Sum.inl) ∪ (extra s).image (i ∘ Sum.inr) := by
    ext a
    rw [Finset.mem_image,Finset.mem_union,Finset.mem_image,Finset.mem_image]
    constructor
    · rintro ⟨b,hb,rfl⟩
      cases b with
      | inl b =>
        refine Or.inl ⟨b,(extra_mem r _).2 ?_,rfl⟩
        rintro ⟨x,rfl⟩
        exact (extra_mem _ _).1 hb ⟨.inl x,rfl⟩
      | inr b =>
        refine Or.inr ⟨b,(extra_mem s _).2 ?_,rfl⟩
        rintro ⟨x,rfl⟩
        exact (extra_mem _ _).1 hb ⟨.inr x,rfl⟩
    · rintro (⟨b,hb,rfl⟩|⟨b,hb,rfl⟩)
      · refine ⟨.inl b,(extra_mem _ _).2 ?_,rfl⟩
        rintro ⟨x|x,hx⟩
        · exact (extra_mem r _).1 hb ⟨x,Sum.inl.inj hx⟩
        · cases hx
      · refine ⟨.inr b,(extra_mem _ _).2 ?_,rfl⟩
        rintro ⟨x|x,hx⟩
        · cases hx
        · exact (extra_mem s _).1 hb ⟨x,Sum.inr.inj hx⟩
  dsimp only
  have hp := parts hi e
  rw [e'] at hp
  rw [Finset.image_id]
  refine ⟨Finset.disjoint_left.2 ?_,hp⟩
  intro a ha hb
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨c,_,h⟩ := Finset.mem_image.1 hb
  cases hi h
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
