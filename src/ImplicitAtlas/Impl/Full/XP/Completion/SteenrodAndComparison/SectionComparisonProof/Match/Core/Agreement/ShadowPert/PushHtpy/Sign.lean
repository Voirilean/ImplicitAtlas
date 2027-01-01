import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchHomotopyPushParts
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushHtpy.Inversions

/-!
# Alternating scalar cochain from a nerve cocycle

Given a nerve `d`-cocycle `c` on a partition `P` of a compact Hausdorff space `X`, we build an
alternating scalar function `scalarVal P d c : (Fin (d + 1) → Fin P.parts.card) → ℚ` that agrees
with `cechValue P d c` on strictly increasing tuples, pulls back cleanly along `Pieces.comap`,
and satisfies the Čech cocycle identity on every `(d + 2)`-tuple whose pieces have a common
closure point.
-/

open scoped BigOperators
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.HomotopyPushParts

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushHtpy

section ScalarCocycle

variable {X : Type} [TopologicalSpace X]

private theorem cechValue_eq_of_eq (P : Pieces X) (d : ℕ) (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ)
    {S T : Finset (Fin P.parts.card)} (hST : S = T) (hS : S.card = d + 1) (hT : T.card = d + 1) :
    cechValue P d c S hS = cechValue P d c T hT := by
  subst hST
  rfl

omit [TopologicalSpace X] in
private theorem nerveEnum_lt_iff (P : Pieces X) (i j : Fin P.parts.card) :
    @LT.lt ↥P.parts (nerveOrder P).toLT (nerveEnum P i) (nerveEnum P j) ↔ i < j := by
  letI : LinearOrder ↥P.parts := nerveOrder P
  exact (@OrderIso.lt_iff_lt (Fin P.parts.card) ↥P.parts _ (nerveOrder P).toPreorder
    (@monoEquivOfFin ↥P.parts _ (nerveOrder P) P.parts.card (Fintype.card_coe _)) i j)

/-- Alternating scalar cochain on `Fin P.parts.card` associated to a nerve `d`-cochain `c`. -/
def scalarVal (P : Pieces X) (d : ℕ) (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ)
    (t : Fin (d + 1) → Fin P.parts.card) : ℚ :=
  if ht : Function.Injective t then
    ((Equiv.Perm.sign (sortPerm t ht) : ℤˣ) : ℤ) •
      cechValue P d c (Finset.univ.image t)
        ((Finset.card_image_of_injective _ ht).trans (Fintype.card_fin (d + 1)))
  else 0

theorem scalarVal_noninj (P : Pieces X) (d : ℕ) (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ)
    (t : Fin (d + 1) → Fin P.parts.card) (ht : ¬ Function.Injective t) :
    scalarVal P d c t = 0 := by
  simp [scalarVal, ht]

theorem scalarVal_perm (P : Pieces X) (d : ℕ) (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ)
    (σ : Equiv.Perm (Fin (d + 1))) (t : Fin (d + 1) → Fin P.parts.card) :
    scalarVal P d c (t ∘ σ) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • scalarVal P d c t := by
  by_cases ht : Function.Injective t
  · have htσ : Function.Injective (t ∘ σ) := ht.comp σ.injective
    simp only [scalarVal, dif_pos ht, dif_pos htσ]
    have hsp : sortPerm (t ∘ σ) htσ = sortPerm t ht * σ := sortPerm_comp_perm t ht σ
    have himg : Finset.univ.image (t ∘ σ) = Finset.univ.image t := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨a, ha⟩ => ⟨σ a, ha⟩, fun ⟨a, ha⟩ => ⟨σ.symm a, by simpa using ha⟩⟩
    have hcv := cechValue_eq_of_eq P d c himg
      ((Finset.card_image_of_injective _ htσ).trans (Fintype.card_fin (d + 1)))
      ((Finset.card_image_of_injective _ ht).trans (Fintype.card_fin (d + 1)))
    rw [hsp, map_mul, Units.val_mul, hcv, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  · have htσ : ¬ Function.Injective (t ∘ σ) := fun h =>
      ht (by simpa [Function.comp_assoc] using h.comp σ.symm.injective)
    simp [scalarVal, ht, htσ]

theorem scalarVal_orderEmb (P : Pieces X) (d : ℕ) (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ)
    (T : Finset (Fin P.parts.card)) (hT : T.card = d + 1) :
    scalarVal P d c (T.orderEmbOfFin hT) = cechValue P d c T hT := by
  have ht : Function.Injective (T.orderEmbOfFin hT) := (T.orderEmbOfFin hT).injective
  simp only [scalarVal, dif_pos ht, sortPerm_orderEmb, map_one, Units.val_one, one_zsmul]
  have himg : Finset.univ.image (T.orderEmbOfFin hT) = T := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, ha⟩ => ha ▸ Finset.orderEmbOfFin_mem T hT a, fun hx =>
      ⟨(T.orderIsoOfFin hT).symm ⟨x, hx⟩, by simp [Finset.orderEmbOfFin]⟩⟩
  exact cechValue_eq_of_eq P d c himg _ hT

/-- On a `(d+2)`-tuple whose pieces have a common closure point whenever it is injective, the
alternating sum of `scalarVal` vanishes. -/
theorem scalarVal_cocycle (P : Pieces X) (d : ℕ) (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ)
    (hc : c ∘ₗ nerveBoundary ℚ P d = 0) (t : Fin (d + 2) → Fin P.parts.card)
    (hmeet : Function.Injective t → ∃ x : X, ∀ a : Fin (d + 2), x ∈ closure (nerveEnum P (t a)).val) :
    ∑ i : Fin (d + 2), ((-1 : ℤ) ^ (i : ℕ)) • scalarVal P d c (t ∘ i.succAbove) = 0 := by
  by_cases ht : Function.Injective t
  · let S := Finset.univ.image t
    have hS : S.card = d + 2 := (Finset.card_image_of_injective _ ht).trans (Fintype.card_fin (d + 2))
    let u := S.orderEmbOfFin hS
    let σ := sortPerm t ht
    have ht_eq : t = u ∘ σ := funext fun k => (orderEmb_sortPerm t ht k).symm
    have hperm_sum : ∑ i : Fin (d + 2), ((-1 : ℤ) ^ (i : ℕ)) • scalarVal P d c (t ∘ i.succAbove) =
        ((Equiv.Perm.sign σ : ℤˣ) : ℤ) •
          ∑ j : Fin (d + 2), ((-1 : ℤ) ^ (j : ℕ)) • scalarVal P d c (u ∘ j.succAbove) := by
      rw [Finset.smul_sum]
      refine Fintype.sum_equiv σ _ _ fun i => ?_
      obtain ⟨τ, hτ, hsign⟩ := succAbove_perm_sign σ i
      have hcomp : t ∘ i.succAbove = (u ∘ (σ i).succAbove) ∘ τ := by
        rw [ht_eq, Function.comp_assoc, hτ]; rfl
      rw [hcomp, scalarVal_perm P d c τ (u ∘ (σ i).succAbove), smul_smul, smul_smul, ← hsign]
    rw [hperm_sum]
    suffices h0 : ∑ j : Fin (d + 2), ((-1 : ℤ) ^ (j : ℕ)) • scalarVal P d c (u ∘ j.succAbove) = 0 by
      rw [h0, smul_zero]
    have hmeet_u : ∃ x : X, ∀ a : Fin (d + 2), x ∈ closure (nerveEnum P (u a)).val := by
      obtain ⟨x, hx⟩ := hmeet ht
      refine ⟨x, fun a => ?_⟩
      have hua : u a = t (σ.symm a) := by
        rw [ht_eq, Function.comp_apply, σ.apply_symm_apply]
      rw [hua]
      exact hx (σ.symm a)
    let F_nerve : nerveFaces P (d + 1) :=
      cechFace P (d + 1) S hS (by
        obtain ⟨x, hx⟩ := hmeet_u
        refine ⟨x, fun j hj => ?_⟩
        obtain ⟨a, ha⟩ : ∃ a : Fin (d + 2), u a = j :=
          ⟨(S.orderIsoOfFin hS).symm ⟨j, hj⟩,
            congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨j, hj⟩)⟩
        rw [← ha]; exact hx a)
    have hbd : c (nerveBoundary ℚ P d (Finsupp.single F_nerve 1)) = 0 := by
      simpa using LinearMap.congr_fun hc (Finsupp.single F_nerve 1)
    rw [← hbd]
    simp only [nerveBoundary, Finsupp.linearCombination_single, one_smul, map_sum]
    let e_fin : Fin (d + 2) ≃ ↥F_nerve.val :=
      { toFun := fun j => ⟨nerveEnum P (u j), Finset.mem_map.mpr
          ⟨u j, Finset.orderEmbOfFin_mem S hS j, rfl⟩⟩
        invFun := fun a => (S.orderIsoOfFin hS).symm
          ⟨(nerveEnum P).symm a.val, by
            obtain ⟨idx, hidx, ha⟩ := Finset.mem_map.mp a.2
            have : (nerveEnum P).symm a.val = idx := by
              rw [← ha]; exact (nerveEnum P).symm_apply_apply idx
            rwa [this]⟩
        left_inv := fun j => by
          apply (S.orderIsoOfFin hS).injective
          apply Subtype.ext
          change (S.orderIsoOfFin hS ((S.orderIsoOfFin hS).symm
            ⟨(nerveEnum P).symm (nerveEnum P (u j)), _⟩)).val = u j
          rw [(S.orderIsoOfFin hS).apply_symm_apply]
          exact (nerveEnum P).symm_apply_apply (u j)
        right_inv := fun a => by
          apply Subtype.ext
          have h1 := congrArg Subtype.val
            ((S.orderIsoOfFin hS).apply_symm_apply ⟨(nerveEnum P).symm a.val, by
              obtain ⟨idx, hidx, ha⟩ := Finset.mem_map.mp a.2
              have : (nerveEnum P).symm a.val = idx := by
                rw [← ha]; exact (nerveEnum P).symm_apply_apply idx
              rwa [this]⟩)
          change nerveEnum P (u ((S.orderIsoOfFin hS).symm _)) = a.val
          change nerveEnum P ((S.orderIsoOfFin hS ((S.orderIsoOfFin hS).symm _)).val) = a.val
          rw [h1]
          exact (nerveEnum P).apply_symm_apply a.val }
    refine Fintype.sum_equiv e_fin _ _ fun j => ?_
    have hcard_er : (S.erase (u j)).card = d + 1 := by
      rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem S hS j), hS]; rfl
    have hu_emb : u ∘ j.succAbove = (S.erase (u j)).orderEmbOfFin hcard_er := by
      have hmono : StrictMono (u ∘ j.succAbove) := u.strictMono.comp (Fin.strictMono_succAbove j)
      have hmem_er : ∀ a : Fin (d + 1), (u ∘ j.succAbove) a ∈ S.erase (u j) := fun a =>
        Finset.mem_erase.mpr ⟨fun h => j.succAbove_ne a (u.injective h),
          Finset.orderEmbOfFin_mem S hS _⟩
      exact Finset.orderEmbOfFin_unique hcard_er hmem_er hmono
    rw [hu_emb, scalarVal_orderEmb]
    have hmeet_del : ∃ x : X, ∀ idx ∈ S.erase (u j), x ∈ closure (nerveEnum P idx).val := by
      obtain ⟨x, hx⟩ := hmeet_u
      refine ⟨x, fun idx hidx => ?_⟩
      have hidxS : idx ∈ S := Finset.mem_of_mem_erase hidx
      let a := (S.orderIsoOfFin hS).symm ⟨idx, hidxS⟩
      have ha : u a = idx := congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨idx, hidxS⟩)
      rw [← ha]; exact hx a
    simp only [cechValue, dif_pos hmeet_del]
    have hface_eq : cechFace P d (S.erase (u j)) hcard_er hmeet_del =
        nerveDelete F_nerve (e_fin j) := by
      apply Subtype.ext
      simp only [cechFace, nerveDelete, F_nerve, e_fin, Equiv.coe_fn_mk]
      ext E
      simp only [Finset.mem_map, Finset.mem_erase, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨idx, ⟨hne, hS'⟩, rfl⟩
        exact ⟨fun h => hne ((nerveEnum P).injective h), ⟨idx, hS', rfl⟩⟩
      · rintro ⟨hne, ⟨idx, hS', rfl⟩⟩
        exact ⟨idx, ⟨fun h => hne (congrArg (nerveEnum P) h), hS'⟩, rfl⟩
    rw [hface_eq]
    have hfs : @faceSign ℚ _ ↥P.parts (nerveOrder P) F_nerve.val (e_fin j).val =
        ((-1 : ℚ) ^ (j : ℕ)) := by
      unfold faceSign
      congr 1
      have h1 : (Finset.univ.filter (fun k : Fin (d + 2) => k < j)).card = (j : ℕ) := by
        have h : Finset.univ.filter (fun k : Fin (d + 2) => k < j) = Finset.Iio j := by ext; simp
        rw [h, Fin.card_Iio]
      rw [← h1]
      refine Finset.card_bij (fun b hb => e_fin.symm ⟨b, (Finset.mem_filter.mp hb).1⟩) ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        have hb_eq : b = nerveEnum P (u (e_fin.symm ⟨b, hb.1⟩)) :=
          (congrArg Subtype.val (e_fin.apply_symm_apply ⟨b, hb.1⟩)).symm
        have hlt : @LT.lt ↥P.parts (nerveOrder P).toLT
            (nerveEnum P (u (e_fin.symm ⟨b, hb.1⟩))) (nerveEnum P (u j)) := hb_eq ▸ hb.2
        exact u.lt_iff_lt.mp ((nerveEnum_lt_iff P _ _).mp hlt)
      · intro b₁ hb₁ b₂ hb₂ heq
        exact congrArg Subtype.val (e_fin.symm.injective heq)
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        refine ⟨(e_fin k).val, Finset.mem_filter.mpr ⟨(e_fin k).2,
          (nerveEnum_lt_iff P _ _).mpr (u.strictMono hk)⟩, e_fin.symm_apply_apply k⟩
    rw [hfs]
    have hsing : Finsupp.single (nerveDelete F_nerve (e_fin j)) ((-1 : ℚ) ^ (j : ℕ)) =
        ((-1 : ℚ) ^ (j : ℕ)) • Finsupp.single (nerveDelete F_nerve (e_fin j)) (1 : ℚ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsing, map_smul, zsmul_eq_mul, smul_eq_mul]
    push_cast
    rfl
  · have hex : ∃ a b : Fin (d + 2), a < b ∧ t a = t b := by
      rw [Function.Injective] at ht
      push_neg at ht
      obtain ⟨a, b, hab, hne⟩ := ht
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨a, b, h, hab⟩
      · exact ⟨b, a, h, hab.symm⟩
    obtain ⟨a, b, hab, htab⟩ := hex
    have hother : ∀ i : Fin (d + 2), i ≠ a → i ≠ b → ¬ Function.Injective (t ∘ i.succAbove) := by
      intro i hia hib hinj
      obtain ⟨ka, hka⟩ := Fin.exists_succAbove_eq hia.symm
      obtain ⟨kb, hkb⟩ := Fin.exists_succAbove_eq hib.symm
      have hkab : ka ≠ kb := fun h => hab.ne (by rw [← hka, ← hkb, h])
      exact hkab (hinj (by simp [Function.comp_apply, hka, hkb, htab]))
    have hsum_ab : ∑ i : Fin (d + 2), ((-1 : ℤ) ^ (i : ℕ)) • scalarVal P d c (t ∘ i.succAbove) =
        ((-1 : ℤ) ^ (a : ℕ)) • scalarVal P d c (t ∘ a.succAbove) +
        ((-1 : ℤ) ^ (b : ℕ)) • scalarVal P d c (t ∘ b.succAbove) := by
      have ha_mem : a ∈ Finset.univ := Finset.mem_univ a
      have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.ne', Finset.mem_univ b⟩
      rw [← Finset.add_sum_erase _ _ ha_mem, ← Finset.add_sum_erase _ _ hb_mem]
      have hzero : ∑ i ∈ (Finset.univ.erase a).erase b,
          ((-1 : ℤ) ^ (i : ℕ)) • scalarVal P d c (t ∘ i.succAbove) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hib : i ≠ b := (Finset.mem_erase.mp hi).1
        have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
        rw [scalarVal_noninj P d c _ (hother i hia hib), smul_zero]
      rw [hzero, add_zero]
    rw [hsum_ab]
    by_cases hia : Function.Injective (t ∘ a.succAbove)
    · have hmem : ∀ k : Fin (d + 1), ∃ l : Fin (d + 1), t (a.succAbove l) = t (b.succAbove k) := by
        intro k
        by_cases hk : b.succAbove k = a
        · obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hab.ne'
          exact ⟨l, by rw [hl, hk, htab]⟩
        · obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hk
          exact ⟨l, by rw [hl]⟩
      choose f hf using hmem
      have hib : Function.Injective (t ∘ b.succAbove) := by
        intro k₁ k₂ heq
        by_contra hne
        have hne' : b.succAbove k₁ ≠ b.succAbove k₂ := fun h => hne (b.succAbove_right_injective h)
        by_cases h1a : b.succAbove k₁ = a
        · have h2a : b.succAbove k₂ ≠ a := fun h => hne' (h1a.trans h.symm)
          obtain ⟨l₂, hl₂⟩ := Fin.exists_succAbove_eq h2a
          obtain ⟨lb, hlb⟩ := Fin.exists_succAbove_eq hab.ne'
          have hlb2 : lb = l₂ := hia (by
            change t (a.succAbove lb) = t (a.succAbove l₂)
            rw [hlb, hl₂, ← htab, ← h1a]; exact heq)
          exact b.succAbove_ne k₂ (by rw [← hl₂, ← hlb2, hlb])
        · by_cases h2a : b.succAbove k₂ = a
          · obtain ⟨l₁, hl₁⟩ := Fin.exists_succAbove_eq h1a
            obtain ⟨lb, hlb⟩ := Fin.exists_succAbove_eq hab.ne'
            have hlb1 : l₁ = lb := hia (by
              change t (a.succAbove l₁) = t (a.succAbove lb)
              rw [hl₁, hlb, ← htab, ← h2a]; exact heq)
            exact b.succAbove_ne k₁ (by rw [← hl₁, hlb1, hlb])
          · obtain ⟨l₁, hl₁⟩ := Fin.exists_succAbove_eq h1a
            obtain ⟨l₂, hl₂⟩ := Fin.exists_succAbove_eq h2a
            have : l₁ = l₂ := hia (by
              change t (a.succAbove l₁) = t (a.succAbove l₂)
              rw [hl₁, hl₂]; exact heq)
            exact hne' (by rw [← hl₁, ← hl₂, this])
      have hfinj : Function.Injective f := fun k₁ k₂ heq =>
        hib (by change t (b.succAbove k₁) = t (b.succAbove k₂); rw [← hf k₁, ← hf k₂, heq])
      let π : Equiv.Perm (Fin (d + 1)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
      have hcomp : t ∘ b.succAbove = (t ∘ a.succAbove) ∘ π := funext fun k => (hf k).symm
      rw [hcomp, scalarVal_perm P d c π (t ∘ a.succAbove), smul_smul, ← add_smul]
      suffices hsign : (-1 : ℤ) ^ (a : ℕ) + (-1 : ℤ) ^ (b : ℕ) * ((Equiv.Perm.sign π : ℤˣ) : ℤ) = 0 by
        rw [hsign, zero_smul]
      have hswap_comp : (Equiv.swap a b) ∘ b.succAbove = a.succAbove ∘ π := by
        funext k
        by_cases hk : b.succAbove k = a
        · obtain ⟨lb, hlb⟩ := Fin.exists_succAbove_eq hab.ne'
          have hfk : a.succAbove (π k) = b := by
            have : π k = lb := hia (by
              change t (a.succAbove (f k)) = t (a.succAbove lb)
              rw [hf k, hk, hlb, htab])
            rw [this, hlb]
          simp [Function.comp_apply, hk, hfk]
        · obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hk
          have hfk : a.succAbove (π k) = b.succAbove k := by
            have : π k = l := hia (by
              change t (a.succAbove (f k)) = t (a.succAbove l)
              rw [hf k, hl])
            rw [this, hl]
          simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hk (b.succAbove_ne k), hfk]
      obtain ⟨τ, hτ, hτsign⟩ := succAbove_perm_sign (Equiv.swap a b) b
      simp only [Equiv.swap_apply_right, Equiv.Perm.sign_swap hab.ne, Units.val_neg, Units.val_one] at hτ hτsign
      have hπτ : π = τ := Equiv.ext fun k =>
        a.succAbove_right_injective ((congrFun hswap_comp k).symm.trans (congrFun hτ k))
      rw [hπτ]
      linarith
    · have hib : ¬ Function.Injective (t ∘ b.succAbove) := by
        intro hinj
        apply hia
        intro k₁ k₂ heq
        by_contra hne
        have hne' : a.succAbove k₁ ≠ a.succAbove k₂ := fun h => hne (a.succAbove_right_injective h)
        by_cases h1b : a.succAbove k₁ = b
        · have h2b : a.succAbove k₂ ≠ b := fun h => hne' (h1b.trans h.symm)
          obtain ⟨l₂, hl₂⟩ := Fin.exists_succAbove_eq h2b
          obtain ⟨la, hla⟩ := Fin.exists_succAbove_eq hab.ne
          have : l₂ = la := hinj (by
            change t (b.succAbove l₂) = t (b.succAbove la)
            rw [hl₂, hla, htab, ← h1b]; exact heq.symm)
          exact a.succAbove_ne k₂ (by rw [← hl₂, this, hla])
        · by_cases h2b : a.succAbove k₂ = b
          · obtain ⟨l₁, hl₁⟩ := Fin.exists_succAbove_eq h1b
            obtain ⟨la, hla⟩ := Fin.exists_succAbove_eq hab.ne
            have : l₁ = la := hinj (by
              change t (b.succAbove l₁) = t (b.succAbove la)
              rw [hl₁, hla, htab, ← h2b]; exact heq)
            exact a.succAbove_ne k₁ (by rw [← hl₁, this, hla])
          · obtain ⟨l₁, hl₁⟩ := Fin.exists_succAbove_eq h1b
            obtain ⟨l₂, hl₂⟩ := Fin.exists_succAbove_eq h2b
            have : l₁ = l₂ := hinj (by
              change t (b.succAbove l₁) = t (b.succAbove l₂)
              rw [hl₁, hl₂]; exact heq)
            exact hne' (by rw [← hl₁, ← hl₂, this])
      rw [scalarVal_noninj P d c _ hia, scalarVal_noninj P d c _ hib, smul_zero, smul_zero, add_zero]

/-- Pullback compatibility of `scalarVal` with `nerveMap` along a continuous map `f : Y → X`. -/
theorem scalarVal_pull {Y : Type} [TopologicalSpace Y]
    (f : C(Y, X)) (P : Pieces X) (d : ℕ) (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ)
    (T : Finset (Fin (Pieces.comap f P).parts.card)) (hT : T.card = d + 1)
    (hmeet : ∃ y : Y, ∀ i ∈ T, y ∈ closure (nerveEnum (Pieces.comap f P) i).val) :
    let Q := Pieces.comap f P
    let g : Fin Q.parts.card → Fin P.parts.card :=
      fun j => (nerveEnum P).symm ((NerveArrow.pull f P).vertex (nerveEnum Q j))
    scalarVal P d c (g ∘ T.orderEmbOfFin hT) =
      cechValue Q d (c ∘ₗ nerveMap ℚ (NerveArrow.pull f P) d) T hT := by
  intro Q g
  let a := NerveArrow.pull f P
  let S : nerveFaces Q d := cechFace Q d T hT hmeet
  have hcech : cechValue Q d (c ∘ₗ nerveMap ℚ a d) T hT =
      c (nerveMap ℚ a d (Finsupp.single S 1)) := by
    unfold cechValue
    rw [dif_pos hmeet]
    rfl
  rw [hcech]
  simp only [nerveMap, Finsupp.linearCombination_single, one_smul]
  have hinj_iff : Function.Injective (g ∘ T.orderEmbOfFin hT) ↔ Set.InjOn a.vertex S.val := by
    constructor
    · intro h E₁ hE₁ E₂ hE₂ heq
      obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_map.mp hE₁
      obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_map.mp hE₂
      let k₁ := (T.orderIsoOfFin hT).symm ⟨i₁, hi₁⟩
      let k₂ := (T.orderIsoOfFin hT).symm ⟨i₂, hi₂⟩
      have hk₁ : T.orderEmbOfFin hT k₁ = i₁ :=
        congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply ⟨i₁, hi₁⟩)
      have hk₂ : T.orderEmbOfFin hT k₂ = i₂ :=
        congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply ⟨i₂, hi₂⟩)
      have hgk : g (T.orderEmbOfFin hT k₁) = g (T.orderEmbOfFin hT k₂) := by
        simp only [g, a, hk₁, hk₂] at heq ⊢
        exact congrArg (nerveEnum P).symm heq
      have : k₁ = k₂ := h hgk
      rw [← hk₁, ← hk₂, this]
    · intro h k₁ k₂ heq
      have h1 : a.vertex (nerveEnum Q (T.orderEmbOfFin hT k₁)) =
          a.vertex (nerveEnum Q (T.orderEmbOfFin hT k₂)) := (nerveEnum P).symm.injective heq
      have h2 := h (Finset.mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem T hT k₁, rfl⟩)
        (Finset.mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem T hT k₂, rfl⟩) h1
      exact (T.orderEmbOfFin hT).injective ((nerveEnum Q).injective h2)
  by_cases h : Set.InjOn a.vertex S.val
  · have ht : Function.Injective (g ∘ T.orderEmbOfFin hT) := hinj_iff.mpr h
    simp only [dif_pos h, scalarVal, dif_pos ht]
    have hmeet_img : ∃ x : X, ∀ idx ∈ Finset.univ.image (g ∘ T.orderEmbOfFin hT),
        x ∈ closure (nerveEnum P idx).val := by
      obtain ⟨x, hx⟩ := a.face S
      refine ⟨x, fun idx hidx => ?_⟩
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hidx
      simp only [Function.comp_apply, g, Equiv.apply_symm_apply]
      exact hx _ (Finset.mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem T hT k, rfl⟩)
    simp only [cechValue, dif_pos hmeet_img]
    have hface_eq : cechFace P d (Finset.univ.image (g ∘ T.orderEmbOfFin hT))
          ((Finset.card_image_of_injective _ ht).trans (Fintype.card_fin (d + 1))) hmeet_img =
        a.imageFace S h := by
      apply Subtype.ext
      letI := nerveOrder P
      simp only [cechFace, NerveArrow.imageFace, NerveArrow.imageSet, S]
      ext E
      simp only [Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and,
        Function.comp_apply, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
        exact ⟨nerveEnum Q (T.orderEmbOfFin hT k),
          ⟨_, Finset.orderEmbOfFin_mem T hT k, rfl⟩, by simp [g, a]⟩
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        let k := (T.orderIsoOfFin hT).symm ⟨i, hi⟩
        have hk : T.orderEmbOfFin hT k = i :=
          congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply ⟨i, hi⟩)
        refine ⟨g i, ⟨k, by rw [hk]⟩, ?_⟩
        exact (nerveEnum P).apply_symm_apply _
    rw [hface_eq]
    have hinv_eq : finInversions (sortPerm (g ∘ T.orderEmbOfFin hT) ht) =
        @inversions ↥Q.parts ↥P.parts (nerveOrder Q) (nerveOrder P) a.vertex S.val := by
      rw [← finInversions_eq_sortPerm (g ∘ T.orderEmbOfFin hT) ht]
      letI : LinearOrder ↥Q.parts := nerveOrder Q
      letI : LinearOrder ↥P.parts := nerveOrder P
      refine Finset.card_bij
        (fun kl _ => (nerveEnum Q (T.orderEmbOfFin hT kl.1), nerveEnum Q (T.orderEmbOfFin hT kl.2)))
        ?_ ?_ ?_
      · intro kl hkl
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Function.comp_apply] at hkl
        simp only [Finset.mem_filter, Finset.mem_product, S, cechFace, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        refine ⟨⟨⟨_, Finset.orderEmbOfFin_mem T hT kl.1, rfl⟩,
            ⟨_, Finset.orderEmbOfFin_mem T hT kl.2, rfl⟩⟩,
          (nerveEnum_lt_iff Q _ _).mpr ((T.orderEmbOfFin hT).strictMono hkl.1), ?_⟩
        have hlt := (nerveEnum_lt_iff P _ _).mpr hkl.2
        simpa [g, a] using hlt
      · intro kl₁ _ kl₂ _ heq
        exact Prod.ext
          ((T.orderEmbOfFin hT).injective ((nerveEnum Q).injective (congrArg Prod.fst heq)))
          ((T.orderEmbOfFin hT).injective ((nerveEnum Q).injective (congrArg Prod.snd heq)))
      · intro ab hab
        simp only [Finset.mem_filter, Finset.mem_product, S, cechFace, Finset.mem_map,
          Function.Embedding.coeFn_mk] at hab
        obtain ⟨⟨i₁, hi₁, h1⟩, ⟨i₂, hi₂, h2⟩⟩ := hab.1
        let k₁ := (T.orderIsoOfFin hT).symm ⟨i₁, hi₁⟩
        let k₂ := (T.orderIsoOfFin hT).symm ⟨i₂, hi₂⟩
        have hk₁ : T.orderEmbOfFin hT k₁ = i₁ :=
          congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply ⟨i₁, hi₁⟩)
        have hk₂ : T.orderEmbOfFin hT k₂ = i₂ :=
          congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply ⟨i₂, hi₂⟩)
        refine ⟨(k₁, k₂), ?_, Prod.ext (by dsimp; rw [hk₁]; exact h1) (by dsimp; rw [hk₂]; exact h2)⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Function.comp_apply]
        have h1' : nerveEnum Q (T.orderEmbOfFin hT k₁) = ab.1 := by rw [hk₁]; exact h1
        have h2' : nerveEnum Q (T.orderEmbOfFin hT k₂) = ab.2 := by rw [hk₂]; exact h2
        refine ⟨(T.orderEmbOfFin hT).lt_iff_lt.mp ((nerveEnum_lt_iff Q _ _).mp (by rw [h1', h2']; exact hab.2.1)),
          (nerveEnum_lt_iff P _ _).mp (by
            simp only [g, a, Equiv.apply_symm_apply, h1', h2']
            exact hab.2.2)⟩
    rw [sign_eq_neg_one_pow_inversions, hinv_eq, zsmul_eq_mul]
    simp only [pullSign]
    push_cast
    rw [← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  · have ht : ¬ Function.Injective (g ∘ T.orderEmbOfFin hT) := fun h' => h (hinj_iff.mp h')
    simp [scalarVal, h, ht]

end ScalarCocycle

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushHtpy
end
