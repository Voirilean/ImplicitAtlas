import ImplicitAtlas.Specs.Full.FA.FlowDescent

/-!
# Horn lifting from boundary lifting

For any map of semisimplicial sets `π : SemiMap T Z`, the boundary lifting property
`boundaryLifting π` (with respect to `∂Δⁿ ↪ Δⁿ` for all `n ≥ 0`) implies the horn lifting
property `hornLifting π` (with respect to `Λⁿ_k ↪ Δⁿ` for all `n ≥ 1` and `k : Fin (n + 1)`).
-/

noncomputable section

namespace ImplicitAtlas.Full.FA.ResolutionKan

open scoped Classical

/-- A strictly monotone map `Fin (d + 1) → Fin (d + 2)` omitting `k` must be `Fin.succAbove k`. -/
lemma strictMono_eq_succAbove {d : ℕ} (k : Fin (d + 2))
    (f : Fin (d + 1) → Fin (d + 2)) (hf : StrictMono f) (hk : ∀ i, f i ≠ k) :
    f = Fin.succAbove k := by
  have hrange : Finset.univ.image f = Finset.univ.erase k := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_erase.mpr ⟨hk i, Finset.mem_univ _⟩
    · rw [Finset.card_image_of_injective _ hf.injective, Finset.card_erase_of_mem (Finset.mem_univ k)]
      simp
  have hrange' : Finset.univ.image (Fin.succAbove k) = Finset.univ.erase k := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne k i, Finset.mem_univ _⟩
    · rw [Finset.card_image_of_injective _ (Fin.strictMono_succAbove k).injective,
        Finset.card_erase_of_mem (Finset.mem_univ k)]
      simp
  have hset : Set.range f = Set.range (Fin.succAbove k) := by
    have h1 : (Finset.univ.image f : Set (Fin (d + 2))) = Set.range f := by
      ext x
      simp
    have h2 : (Finset.univ.image (Fin.succAbove k) : Set (Fin (d + 2))) =
        Set.range (Fin.succAbove k) := by
      ext x
      simp
    rw [← h1, ← h2, hrange, hrange']
  have hbij : ∀ i : Fin (d + 1), ∃ j : Fin (d + 1), f i = Fin.succAbove k j := by
    intro i
    have hi : f i ∈ Set.range (Fin.succAbove k) := by
      rw [← hset]
      exact ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hi
    exact ⟨j, hj.symm⟩
  let g : Fin (d + 1) → Fin (d + 1) := fun i => Classical.choose (hbij i)
  have hg_mono : StrictMono g := by
    intro i₁ i₂ hlt
    have h1 := Classical.choose_spec (hbij i₁)
    have h2 := Classical.choose_spec (hbij i₂)
    exact (Fin.strictMono_succAbove k).lt_iff_lt.mp (by rw [← h1, ← h2]; exact hf hlt)
  have hg_le : ∀ i : Fin (d + 1), i.val ≤ (g i).val := by
    intro i
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hlt : (g i.castSucc).val < (g i.succ).val := hg_mono (Fin.castSucc_lt_succ i)
      have hcast : i.castSucc.val = i.val := rfl
      show i.val + 1 ≤ (g i.succ).val
      omega
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_mono.injective, rfl⟩
  have hg_sum : ∑ i : Fin (d + 1), (g i).val = ∑ i : Fin (d + 1), i.val :=
    Equiv.sum_comp (Equiv.ofBijective g hg_bij) (fun i : Fin (d + 1) => i.val)
  have hg_eq : ∀ i : Fin (d + 1), g i = i := by
    have h := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (f := fun i : Fin (d + 1) => i.val) (g := fun i : Fin (d + 1) => (g i).val)
      (fun i _ => hg_le i)).mp hg_sum.symm
    intro i
    exact Fin.ext (h i (Finset.mem_univ i)).symm
  funext i
  have hspec := Classical.choose_spec (hbij i)
  change f i = Fin.succAbove k (g i) at hspec
  rw [hg_eq i] at hspec
  exact hspec

/-- Boundary lifting for all `n ≥ 0` implies horn lifting for all `n ≥ 1`. -/
theorem hornLifting_of_boundaryLifting {T Z : SemiBase} {π : SemiMap T Z}
    (hbl : boundaryLifting π) : hornLifting π := by
  intro n hn k σ b
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let fk : Fin (d + 1) → Fin (d + 2) := Fin.succAbove k
  have hfk : StrictMono fk := Fin.strictMono_succAbove k
  let σk : Z.cell d := Z.face σ fk hfk
  let bk : LiftBoundary π σk :=
    { part := fun m h g hg =>
        b.part m (by omega) (fk ∘ g) (hfk.comp hg) (fun hc => by omega)
      part_app := fun m h g hg =>
        (b.part_app m (by omega) (fk ∘ g) (hfk.comp hg) (fun hc => by omega)).trans
          (Z.face_comp σ fk hfk g hg).symm
      part_face := fun h hk hmk f hf g hg =>
        b.part_face (by omega) (by omega) hmk (fk ∘ f) (hfk.comp hf) (fun hc => by omega)
          g hg (fun hc => by omega) }
  obtain ⟨τk, hτk_app, hτk_face⟩ := hbl d σk bk
  let bfull : LiftBoundary π σ :=
    { part := fun m hm f hf =>
        if hh : m + 1 = d + 1 ∧ ∀ i, f i ≠ k then
          cast (congrArg T.cell (by omega : d = m)) τk
        else
          b.part m hm f hf hh
      part_app := fun m hm f hf => by
        dsimp only
        by_cases hh : m + 1 = d + 1 ∧ ∀ i, f i ≠ k
        · rw [dif_pos hh]
          have hmd : m = d := by omega
          subst hmd
          have hf_eq : f = fk := strictMono_eq_succAbove k f hf hh.2
          subst hf_eq
          exact hτk_app
        · rw [dif_neg hh]
          exact b.part_app m hm f hf hh
      part_face := fun {m j} hm hj hmj f hf g hg => by
        dsimp only
        have hnotm : ¬ (m + 1 = d + 1 ∧ ∀ i, (f ∘ g) i ≠ k) := fun hc => by omega
        rw [dif_neg hnotm]
        by_cases hhj : j + 1 = d + 1 ∧ ∀ i, f i ≠ k
        · rw [dif_pos hhj]
          have hjd : j = d := by omega
          subst hjd
          have hf_eq : f = fk := strictMono_eq_succAbove k f hf hhj.2
          subst hf_eq
          exact hτk_face m (by omega) g hg
        · rw [dif_neg hhj]
          exact b.part_face hm hj hmj f hf hhj g hg hnotm }
  obtain ⟨τ, hτ_app, hτ_face⟩ := hbl (d + 1) σ bfull
  refine ⟨τ, hτ_app, fun m hm f hf hh => ?_⟩
  have h := hτ_face m hm f hf
  dsimp only [bfull] at h
  rw [dif_neg hh] at h
  exact h

end ImplicitAtlas.Full.FA.ResolutionKan
end
