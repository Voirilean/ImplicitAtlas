import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverVacant
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverPairGenus

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

namespace Pairing

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ,ℂ) ω N]

omit [IsManifold 𝓘(ℂ,ℂ) ω N] in
theorem extend_marks [Nonempty N] {n : ℕ} {U : Set N}
    (ho : IsOpen U) (hm : ∀ x, ∃ y ∈ U, y ∈ connectedComponent x)
    (a : Fin n → N) (ha : Function.Injective a) (hd : ∀ j, a j ∉ U) (t : ℕ) :
    ∃ (m : ℕ) (q : Fin (n+m) → N), t + 3 ≤ m ∧ Function.Injective q ∧
      (∀ j, q (finSumFinEquiv (.inl j : Fin n ⊕ Fin m)) = a j) ∧
      (∀ j, q (finSumFinEquiv (.inr j : Fin n ⊕ Fin m)) ∈ U) ∧
      ∀ c : ConnectedComponents N,
        ∃ u : Fin 3 → Fin (n+m), Function.Injective u ∧
          ∀ j, ConnectedComponents.mk (q (u j)) = c := by
  classical
  haveI : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace ℂ _
  haveI : Finite (ConnectedComponents N) :=
    ImplicitAtlas.Full.DM.Impl.ElementaryContraction.finite_connectedComponents N
  let B := ConnectedComponents N × Fin (t+3)
  let m := Nat.card B
  let e : B ≃ Fin m := Finite.equivFin _
  obtain ⟨b,hb,hc⟩ := many_on_components ho hm (t+3)
  let q₀ : Fin n ⊕ Fin m → N := Sum.elim a (b ∘ e.symm)
  have hq : Function.Injective q₀ := by
    rintro (j|j) (k|k) h
    · exact congrArg Sum.inl (ha h)
    · exact False.elim (hd j (show a j ∈ U by rw [show a j = b (e.symm k) from h]; exact (hc _).1))
    · exact False.elim (hd k (show a k ∈ U by rw [show a k = b (e.symm j) from h.symm]; exact (hc _).1))
    exact congrArg Sum.inr (e.symm.injective (hb h))
  let q := q₀ ∘ finSumFinEquiv.symm
  have hq' (j : Fin n ⊕ Fin m) : q (finSumFinEquiv j) = q₀ j := by
    simp [q]
  refine ⟨m,q,?_,hq.comp finSumFinEquiv.symm.injective,
    fun j => hq' (.inl j),fun j => by rw [hq']; exact (hc (e.symm j)).1,?_⟩
  · let c := ConnectedComponents.mk (Classical.arbitrary N)
    let f := fun j : Fin (t+3) => e (c,j)
    have hi : Function.Injective f := fun _ _ h => congrArg Prod.snd (e.injective h)
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hi
  intro c
  let k := fun j : Fin 3 => (c, Fin.castLE (by omega : 3 ≤ t+3) j)
  refine ⟨fun j => finSumFinEquiv (Sum.inr (e (k j)) : Fin n ⊕ Fin m),?_,?_⟩
  · intro j l h
    have hkl : k j = k l := e.injective (Sum.inr.inj (finSumFinEquiv.injective h))
    exact Fin.ext (congrArg (fun z : B => z.2.val) hkl)
  intro j
  rw [hq']
  change ConnectedComponents.mk (b (e.symm (e (k j)))) = c
  rw [e.symm_apply_apply]
  exact (hc (k j)).2

end Pairing

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
