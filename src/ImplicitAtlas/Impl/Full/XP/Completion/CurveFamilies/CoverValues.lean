import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.JointGenus

noncomputable section
open scoped Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

open ImplicitAtlas.Full.AN
namespace Covers
open Attach

theorem values {M : Type} {g n : ℕ} (F : M → RiemannSphere) (S : Finset M)
    (hs : S.card ≤ 3*g+1) (m : Fin n → M) :
    ∃ (r : ℕ) (q : Fin r → RiemannSphere), 3 ≤ r ∧ r ≤ 3*g+n+4 ∧ Function.Injective q ∧
      (∀ x ∈ S, F x ∈ Set.range q) ∧ ∀ j, F (m j) ∈ Set.range q := by
  classical
  let L : Finset RiemannSphere := {s0,s1,s2}
  have hL : L.card = 3 := by simp [L,s01,s02,s12]
  let R := Finset.univ.image (fun i => F (m i))
  let T := L ∪ (S.image F ∪ R)
  have h₁ := Finset.card_le_card (show L ⊆ T from Finset.subset_union_left)
  have h₂ : T.card ≤ 3*g+n+4 := by
    have hr : R.card ≤ n := by simpa using
      (Finset.card_image_le (s := Finset.univ) (f := fun i => F (m i)))
    have hx := Finset.card_union_le L (S.image F ∪ R)
    have hy := Finset.card_union_le (S.image F) R
    have hz : (S.image F).card ≤ S.card := Finset.card_image_le
    unfold T
    omega
  let e : Fin T.card ≃ ↥T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let q : Fin T.card → RiemannSphere := Subtype.val ∘ e
  have hq : ∀ z ∈ T, z ∈ Set.range q :=
    fun z hz => ⟨e.symm ⟨z,hz⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  refine ⟨T.card,q,by omega,h₂,Subtype.val_injective.comp e.injective,?_,?_⟩
  · exact fun x hx => hq _ (Finset.mem_union.mpr (.inr (Finset.mem_union.mpr
      (.inl (Finset.mem_image_of_mem _ hx)))))
  exact fun j => hq _ (Finset.mem_union.mpr (.inr (Finset.mem_union.mpr
    (.inr (Finset.mem_image_of_mem _ (Finset.mem_univ j))))))

end Covers

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
