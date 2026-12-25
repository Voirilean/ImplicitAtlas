import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DiagramGluing.EZQuasiIso.Restrict

/-!
# Acyclicity of families of chains which are stable under toggling a vertex

For a constant diagram, a convex family of chains which is stable under adding and removing a fixed
vertex `w` splits into pairs `{s, s ∪ {w}}`, and each pair has an explicit contracting homotopy.
-/

open CategoryTheory

noncomputable section

namespace ImplicitAtlas.Full.XP.EZQ

open ImplicitAtlas.Full.HA ImplicitAtlas.Impl.Full.XP.HocolimFiltration ImplicitAtlas.Full.XP.EZ
open scoped Classical DirectSum TensorProduct

variable {R : Type} [CommRing R]

theorem ac_of_contr (C : ComplexOf R) (h : Contr C) : Ac C := by
  obtain ⟨h, hh⟩ := h
  intro n z hz
  refine ⟨h (n + 1) n z, ?_⟩
  have e := hh (n + 1) n (n + 1 + 1) rfl rfl z
  rwa [hz, map_zero, add_zero] at e

theorem ac_of_subsingleton (C : ComplexOf R) (h : ∀ n, Subsingleton (C.X n)) : Ac C :=
  fun n _ _ => ⟨0, Subsingleton.elim (h := h (n + 1)) _ _⟩

section Const

variable {S : Type} [PartialOrder S] [Fintype S] (V : ComplexOf R)

theorem D_const (p : ℕ) (q : ℤ) (σ : BarFlag S (p + 1))
    (a : V.X (q + ((p + 1 : ℕ) : ℤ))) :
    flagD (Diagram.const (S := S) V) q (gen (Diagram.const V) (p + 1) q σ a) =
      (∑ i : Fin (p + 2), ((-1 : R) ^ i.val) •
        gen (Diagram.const V) p (q + 1) (flagFace σ i) (castX V (flag_succ_eq q p) a)) +
      (-1 : R) ^ (p + 1) • gen (Diagram.const V) (p + 1) (q + 1) σ
        (V.d (q + ((p + 1 : ℕ) : ℤ)) (q + 1 + ((p + 1 : ℕ) : ℤ)) a) :=
  D_gen (Diagram.const (S := S) V) q (p + 1) σ a

theorem D_const_zero (q : ℤ) (σ : BarFlag S 0) (a : V.X (q + ((0 : ℕ) : ℤ))) :
    flagD (Diagram.const (S := S) V) q (gen (Diagram.const V) 0 q σ a) =
      gen (Diagram.const V) 0 (q + 1) σ
        (V.d (q + ((0 : ℕ) : ℤ)) (q + 1 + ((0 : ℕ) : ℤ)) a) := by
  refine (D_gen (Diagram.const (S := S) V) q 0 σ a).trans ?_
  simp only [dHor, zero_add, pow_zero, one_smul]
  rfl

/-- The projection onto one summand of the total space. -/
def compo (K : Diagram R S) (p : ℕ) (q : ℤ) (σ : BarFlag S p) :
    flagSum K q →ₗ[R] (flagValue K σ).X (q + (p : ℤ)) :=
  (DirectSum.component R (BarFlag S p) (fun τ => ↥((flagValue K τ).X (q + (p : ℤ)))) σ).comp
    (DirectSum.component R ℕ (fun r => flagColumn K r (q + (r : ℤ))) p)

theorem compo_self (K : Diagram R S) (p : ℕ) (q : ℤ) (σ : BarFlag S p)
    (v : (flagValue K σ).X (q + (p : ℤ))) : compo K p q σ (gen K p q σ v) = v := by
  change DirectSum.component R (BarFlag S p) (fun τ => ↥((flagValue K τ).X (q + (p : ℤ)))) σ
    (DirectSum.component R ℕ (fun r => flagColumn K r (q + (r : ℤ))) p
      (DirectSum.lof R ℕ (fun r => flagColumn K r (q + (r : ℤ))) p
        (DirectSum.lof R (BarFlag S p) (fun τ => ↥((flagValue K τ).X (q + (p : ℤ)))) σ v))) = v
  rw [DirectSum.component.lof_self, DirectSum.component.lof_self]

theorem compo_len (K : Diagram R S) {p p' : ℕ} (h : p' ≠ p) (q : ℤ) (σ : BarFlag S p)
    (τ : BarFlag S p') (v : (flagValue K τ).X (q + (p' : ℤ))) :
    compo K p q σ (gen K p' q τ v) = 0 := by
  change DirectSum.component R (BarFlag S p) (fun τ => ↥((flagValue K τ).X (q + (p : ℤ)))) σ
    (DirectSum.component R ℕ (fun r => flagColumn K r (q + (r : ℤ))) p
      (DirectSum.lof R ℕ (fun r => flagColumn K r (q + (r : ℤ))) p'
        (DirectSum.lof R (BarFlag S p') (fun τ => ↥((flagValue K τ).X (q + (p' : ℤ)))) τ v))) = 0
  rw [DirectSum.component.of, dif_neg h, map_zero]

set_option maxHeartbeats 2000000 in
/-- A pair of chains differing by one vertex has a contractible restricted complex. -/
theorem contr_pair (k : ℕ) (σ : BarFlag S (k + 1)) (j0 : Fin (k + 2))
    (hY : Cvx (fun s => s = verts σ ∨ s = verts (flagFace σ j0))) :
    Contr (resCx (Diagram.const (S := S) V)
      (fun s => s = verts σ ∨ s = verts (flagFace σ j0)) hY) := by
  set Y : Finset S → Prop := fun s => s = verts σ ∨ s = verts (flagFace σ j0) with hYdef
  have Yσ : Y (verts σ) := Or.inl rfl
  have Yσs : Y (verts (flagFace σ j0)) := Or.inr rfl
  have cardσ : (verts σ).card = k + 2 := card_verts σ
  have Yface : ∀ i : Fin (k + 2), Y (verts (flagFace σ i)) ↔ i = j0 := by
    intro i
    constructor
    · rintro (h | h)
      · have := congrArg Finset.card h
        rw [card_verts, cardσ] at this
        omega
      · rw [verts_face, verts_face] at h
        apply σ.injective
        by_contra hne
        have : σ i ∈ (verts σ).erase (σ j0) :=
          Finset.mem_erase.2 ⟨hne, (mem_verts σ _).2 ⟨i, rfl⟩⟩
        rw [← h] at this
        exact (Finset.mem_erase.1 this).1 rfl
    · rintro rfl
      exact Yσs
  have sign : ((-1 : R) ^ j0.val) * ((-1 : R) ^ j0.val) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have deg : ∀ i j : ℤ, j + 1 = i → i + (k : ℤ) = j + ((k + 1 : ℕ) : ℤ) := by
    intro i j h
    push_cast
    omega
  let H : ∀ i j : ℤ, j + 1 = i → flagSum (Diagram.const (S := S) V) i →ₗ[R] flagSum (Diagram.const (S := S) V) j := fun i j h =>
    ((-1 : R) ^ j0.val) • ((gen (Diagram.const (S := S) V) (k + 1) j σ).comp
      ((castX V (deg i j h)).comp (compo (Diagram.const (S := S) V) k i (flagFace σ j0))))
  have H_top : ∀ (i j : ℤ) (h : j + 1 = i) (v : V.X (i + ((k + 1 : ℕ) : ℤ))),
      H i j h (gen (Diagram.const (S := S) V) (k + 1) i σ v) = 0 := by
    intro i j h v
    change ((-1 : R) ^ j0.val) • gen (Diagram.const (S := S) V) (k + 1) j σ (castX V (deg i j h)
      (compo (Diagram.const (S := S) V) k i (flagFace σ j0) (gen (Diagram.const (S := S) V) (k + 1) i σ v))) = 0
    rw [compo_len (Diagram.const (S := S) V) (by omega : k + 1 ≠ k)]
    erw [map_zero, map_zero, smul_zero]
  have H_low : ∀ (i j : ℤ) (h : j + 1 = i) (v : V.X (i + (k : ℤ))),
      H i j h (gen (Diagram.const (S := S) V) k i (flagFace σ j0) v) =
        ((-1 : R) ^ j0.val) • gen (Diagram.const (S := S) V) (k + 1) j σ (castX V (deg i j h) v) := by
    intro i j h v
    change ((-1 : R) ^ j0.val) • gen (Diagram.const (S := S) V) (k + 1) j σ (castX V (deg i j h)
      (compo (Diagram.const (S := S) V) k i (flagFace σ j0) (gen (Diagram.const (S := S) V) k i (flagFace σ j0) v))) = _
    rw [compo_self]
  -- projections of the differentials of the two generators
  have D_top : ∀ (q : ℤ) (v : V.X (q + ((k + 1 : ℕ) : ℤ))),
      proj (Diagram.const (S := S) V) Y (q + 1) (flagD (Diagram.const (S := S) V) q (gen (Diagram.const (S := S) V) (k + 1) q σ v)) =
        ((-1 : R) ^ j0.val) • gen (Diagram.const (S := S) V) k (q + 1) (flagFace σ j0) (castX V (flag_succ_eq q k) v) +
          (-1 : R) ^ (k + 1) • gen (Diagram.const (S := S) V) (k + 1) (q + 1) σ
            (V.d (q + ((k + 1 : ℕ) : ℤ)) (q + 1 + ((k + 1 : ℕ) : ℤ)) v) := by
    intro q v
    rw [D_const, map_add, map_sum, map_smul]
    erw [proj_gen]
    rw [if_pos Yσ]
    refine congrArg₂ (· + ·) ?_ rfl
    rw [Finset.sum_eq_single j0]
    · erw [map_smul, proj_gen]
      rw [if_pos Yσs]
    · intro i _ hi
      erw [map_smul, proj_gen]
      rw [if_neg (fun h => hi ((Yface i).1 h)), smul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  have D_low : ∀ (q : ℤ) (v : V.X (q + (k : ℤ))),
      proj (Diagram.const (S := S) V) Y (q + 1) (flagD (Diagram.const (S := S) V) q (gen (Diagram.const (S := S) V) k q (flagFace σ j0) v)) =
        (-1 : R) ^ k • gen (Diagram.const (S := S) V) k (q + 1) (flagFace σ j0)
          (V.d (q + (k : ℤ)) (q + 1 + (k : ℤ)) v) := by
    intro q v
    have key : ∀ (m : ℕ) (hm : m = k) (τ : BarFlag S m) (w : V.X (q + (m : ℤ))),
        Y (verts τ) →
        proj (Diagram.const (S := S) V) Y (q + 1) (flagD (Diagram.const (S := S) V) q (gen (Diagram.const (S := S) V) m q τ w)) =
          (-1 : R) ^ m • gen (Diagram.const (S := S) V) m (q + 1) τ (V.d (q + (m : ℤ)) (q + 1 + (m : ℤ)) w) := by
      intro m hm τ w hτ
      cases m with
      | zero =>
        rw [D_const_zero, pow_zero, one_smul]
        erw [proj_gen]
        rw [if_pos hτ]
      | succ m =>
        rw [D_const, map_add, map_sum, map_smul]
        erw [proj_gen]
        rw [if_pos hτ, Finset.sum_eq_zero, zero_add]
        intro i _
        erw [map_smul, proj_gen]
        rw [if_neg, smul_zero]
        rintro (h | h)
        · have := congrArg Finset.card h
          rw [card_verts, cardσ] at this
          omega
        · have := congrArg Finset.card h
          rw [card_verts, card_verts] at this
          omega
    exact key k rfl (flagFace σ j0) v Yσs
  refine ⟨fun i j => if h : j + 1 = i then
    (res (Diagram.const (S := S) V) Y hY j).comp ((H i j h).comp (val (Diagram.const (S := S) V) Y hY i)) else 0, ?_⟩
  intro i j l hj hl x
  subst hj hl
  dsimp only
  rw [dif_pos rfl, dif_pos rfl]
  apply val_inj (Diagram.const (S := S) V) hY
  have flagId : ∀ g : flagSum (Diagram.const (S := S) V) (j + 1),
      proj (Diagram.const (S := S) V) Y (j + 1) (flagD (Diagram.const (S := S) V) j (proj (Diagram.const (S := S) V) Y j (H (j + 1) j rfl (proj (Diagram.const (S := S) V) Y (j + 1) g)))) +
        proj (Diagram.const (S := S) V) Y (j + 1) (H (j + 1 + 1) (j + 1) rfl
          (proj (Diagram.const (S := S) V) Y (j + 1 + 1) (flagD (Diagram.const (S := S) V) (j + 1) (proj (Diagram.const (S := S) V) Y (j + 1) g)))) =
      proj (Diagram.const (S := S) V) Y (j + 1) g := by
    intro g
    have e : (proj (Diagram.const (S := S) V) Y (j + 1)).comp ((flagD (Diagram.const (S := S) V) j).comp ((proj (Diagram.const (S := S) V) Y j).comp
          ((H (j + 1) j rfl).comp (proj (Diagram.const (S := S) V) Y (j + 1))))) +
        (proj (Diagram.const (S := S) V) Y (j + 1)).comp ((H (j + 1 + 1) (j + 1) rfl).comp
          ((proj (Diagram.const (S := S) V) Y (j + 1 + 1)).comp ((flagD (Diagram.const (S := S) V) (j + 1)).comp (proj (Diagram.const (S := S) V) Y (j + 1))))) =
        proj (Diagram.const (S := S) V) Y (j + 1) := by
      refine sum_ext (Diagram.const (S := S) V) fun p τ v => ?_
      simp only [LinearMap.add_apply, LinearMap.comp_apply]
      rw [proj_gen]
      split_ifs with hτ
      swap
      · simp only [map_zero, add_zero]
      rcases hτ with hτ | hτ
      · have hp : p = k + 1 := by
          have := congrArg Finset.card hτ
          rw [card_verts, cardσ] at this
          omega
        subst hp
        have := flag_eq_of_verts τ σ hτ
        subst this
        rw [H_top (j + 1) j rfl, map_zero, map_zero, map_zero, zero_add, D_top]
        rw [map_add, map_smul, map_smul, H_low (j + 1 + 1) (j + 1) rfl,
          H_top (j + 1 + 1) (j + 1) rfl, smul_zero, add_zero, smul_smul, sign,
          one_smul, castX_castX V _ _ rfl, castX_self]
        erw [proj_gen]
        rw [if_pos Yσ]
      · have hp : p = k := by
          have := congrArg Finset.card hτ
          rw [card_verts, card_verts] at this
          omega
        subst hp
        have := flag_eq_of_verts τ (flagFace σ j0) hτ
        subst this
        rw [H_low (j + 1) j rfl, map_smul]
        erw [proj_gen]
        rw [if_pos Yσ, map_smul, map_smul, D_top, D_low, map_smul, H_low (j + 1 + 1) (j + 1) rfl]
        erw [map_smul, map_smul]
        erw [proj_gen]
        rw [if_pos Yσ, smul_add, smul_smul, sign, one_smul, castX_castX V _ _ rfl, castX_self, add_assoc]
        rw [castX_d V (show (j + 1) + (p : ℤ) = j + ((p + 1 : ℕ) : ℤ) by push_cast; omega)
          (show (j + 1 + 1) + (p : ℤ) = j + 1 + ((p + 1 : ℕ) : ℤ) by push_cast; omega) v]
        rw [smul_smul, smul_smul]
        have c : ((-1 : R) ^ j0.val) * (-1 : R) ^ (p + 1) + (-1 : R) ^ p * (-1 : R) ^ j0.val
            = 0 := by
          rw [pow_succ]
          ring
        rw [← add_smul, c, zero_smul, add_zero]
    exact LinearMap.congr_fun e g
  have := flagId (val (Diagram.const (S := S) V) Y hY (j + 1) x)
  rw [proj_val] at this
  change val (Diagram.const (S := S) V) Y hY (j + 1)
      ((resCx (Diagram.const (S := S) V) Y hY).d j (j + 1)
          (res (Diagram.const (S := S) V) Y hY j (H (j + 1) j rfl
            (val (Diagram.const (S := S) V) Y hY (j + 1) x))) +
        res (Diagram.const (S := S) V) Y hY (j + 1) (H (j + 1 + 1) (j + 1) rfl
          (val (Diagram.const (S := S) V) Y hY (j + 1 + 1)
            ((resCx (Diagram.const (S := S) V) Y hY).d (j + 1) (j + 1 + 1) x)))) =
    val (Diagram.const (S := S) V) Y hY (j + 1) x
  rw [map_add, val_d, val_res, val_res, val_d]
  exact this

/-- Induction over a convex family of chains which is stable under toggling the vertex `w`. -/
theorem toggle_induction {w : S} (P : (Finset S → Prop) → Prop)
    (P0 : ∀ Y : Finset S → Prop, (∀ s, ¬ Y s) → P Y)
    (Pd : ∀ Y₁ Y₂ Y : Finset S → Prop, Dec Y₁ Y₂ Y → Cvx Y₁ → Cvx Y₂ → Cvx Y →
      P Y₁ → P Y₂ → P Y)
    (Pp : ∀ (k : ℕ) (σ : BarFlag S (k + 1)) (j : Fin (k + 2)), σ j = w →
      P (fun s => s = verts σ ∨ s = verts (flagFace σ j)))
    (Y : Finset S → Prop) (hY : Cvx Y) (hc : ∀ s, Y s → Chn s)
    (he : ∀ s, Y s → (s.erase w).Nonempty ∧ Y (s.erase w)) (hi : ∀ s, Y s → Y (insert w s)) :
    P Y := by
  suffices key : ∀ (n : ℕ) (Y : Finset S → Prop), (Finset.univ.filter Y).card = n → Cvx Y →
      (∀ s, Y s → Chn s) → (∀ s, Y s → (s.erase w).Nonempty ∧ Y (s.erase w)) →
      (∀ s, Y s → Y (insert w s)) → P Y from key _ Y rfl hY hc he hi
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Y hn hY hc he hi
    by_cases hemp : ∀ s, ¬ Y s
    · exact P0 Y hemp
    push_neg at hemp
    have hne : (Finset.univ.filter Y).Nonempty := by
      obtain ⟨s, hs⟩ := hemp
      exact ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩⟩
    obtain ⟨s0, hs0, hmax⟩ := Finset.exists_max_image _ Finset.card hne
    have hs0' : Y s0 := (Finset.mem_filter.1 hs0).2
    have max : ∀ s, Y s → s0 ⊆ s → s = s0 := fun s hs hsub =>
      (Finset.eq_of_subset_of_card_le hsub
        (hmax s (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩))).symm
    have hw : w ∈ s0 := by
      have := max (insert w s0) (hi s0 hs0') (Finset.subset_insert _ _)
      rw [← this]
      exact Finset.mem_insert_self _ _
    have hs1' : Y (s0.erase w) := (he s0 hs0').2
    have hs1ne : (s0.erase w).Nonempty := (he s0 hs0').1
    have hins : insert w (s0.erase w) = s0 := Finset.insert_erase hw
    have hw1 : w ∉ s0.erase w := Finset.not_mem_erase _ _
    have between : ∀ s, s0.erase w ⊆ s → s ⊆ s0 → s = s0 ∨ s = s0.erase w := by
      intro s h1 h2
      by_cases hws : w ∈ s
      · left
        refine Finset.Subset.antisymm h2 ?_
        rw [← hins]
        exact Finset.insert_subset hws h1
      · right
        refine Finset.Subset.antisymm (fun x hx => Finset.mem_erase.2 ⟨?_, h2 hx⟩) h1
        rintro rfl
        exact hws hx
    have d : Dec (fun s => Y s ∧ s ≠ s0 ∧ s ≠ s0.erase w)
        (fun s => s = s0 ∨ s = s0.erase w) Y := by
      refine ⟨fun s => ?_, fun s h h' => ?_, fun s t hts h ht => ?_⟩
      · constructor
        · intro hs
          by_cases h1 : s = s0
          · exact Or.inr (Or.inl h1)
          by_cases h2 : s = s0.erase w
          · exact Or.inr (Or.inr h2)
          exact Or.inl ⟨hs, h1, h2⟩
        · rintro (h | rfl | rfl)
          exacts [h.1, hs0', hs1']
      · rcases h' with h' | h'
        exacts [h.2.1 h', h.2.2 h']
      · refine ⟨ht, fun e => ?_, fun e => ?_⟩
        · exact h.2.1 (max s h.1 (e ▸ hts))
        · have h1 : insert w s = s0 := by
            refine max _ (hi s h.1) ?_
            rw [← hins]
            exact Finset.insert_subset_insert _ (e ▸ hts)
          rcases between s (e ▸ hts) (h1 ▸ Finset.subset_insert _ _) with h2 | h2
          exacts [h.2.1 h2, h.2.2 h2]
    have c1 : Cvx (fun s => Y s ∧ s ≠ s0 ∧ s ≠ s0.erase w) := fun s t u hst htu hs hu =>
      d.down u t htu hu (hY s t u hst htu hs.1 hu.1)
    have c2 : Cvx (fun s => s = s0 ∨ s = s0.erase w) := by
      intro s t u hst htu hs hu
      rcases hu with rfl | rfl
      · rcases hs with rfl | rfl
        · exact Or.inl (Finset.Subset.antisymm htu hst)
        · exact between t hst htu
      · rcases hs with rfl | rfl
        · exact absurd (hst.trans htu hw) hw1
        · exact Or.inr (Finset.Subset.antisymm htu hst)
    refine Pd _ _ _ d c1 c2 hY ?_ ?_
    · refine ih _ ?_ _ rfl c1 (fun s h => hc s h.1) ?_ ?_
      · rw [← hn]
        refine Finset.card_lt_card ⟨fun s hs => ?_, fun h => ?_⟩
        · simp only [Finset.mem_filter] at hs ⊢
          exact ⟨hs.1, hs.2.1⟩
        · have h1 := h hs0
          simp only [Finset.mem_filter] at h1
          exact h1.2.2.1 rfl
      · intro s hs
        refine ⟨(he s hs.1).1, (he s hs.1).2, fun e => ?_, fun e => ?_⟩
        · exact Finset.not_mem_erase w s (e.symm ▸ hw)
        · by_cases hws : w ∈ s
          · exact hs.2.1 (by rw [← Finset.insert_erase hws, e, hins])
          · exact hs.2.2 (by rw [← e, Finset.erase_eq_of_not_mem hws])
      · intro s hs
        refine ⟨hi s hs.1, fun e => ?_, fun e => ?_⟩
        · by_cases hws : w ∈ s
          · exact hs.2.1 (by rw [← e, Finset.insert_eq_of_mem hws])
          · exact hs.2.2 (by rw [← e, Finset.erase_insert hws])
        · exact hw1 (e ▸ Finset.mem_insert_self _ _)
    · obtain ⟨p, σ, hσ⟩ := exists_flag (hc s0 hs0')
      have hcard : 2 ≤ s0.card := by
        have h1 := Finset.card_pos.2 hs1ne
        rw [Finset.card_erase_of_mem hw] at h1
        omega
      obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := by
        rw [← hσ, card_verts] at hcard
        exact ⟨p - 1, by omega⟩
      obtain ⟨j, hj⟩ := (mem_verts σ w).1 (hσ.symm ▸ hw)
      have e : (fun s => s = s0 ∨ s = s0.erase w) =
          (fun s => s = verts σ ∨ s = verts (flagFace σ j)) := by
        funext s
        rw [verts_face, hj, hσ]
      rw [e]
      exact Pp k σ j hj

theorem ac_tensor_toggle (D : ComplexOf R) {w : S} (Y : Finset S → Prop) (hY : Cvx Y)
    (hc : ∀ s, Y s → Chn s) (he : ∀ s, Y s → (s.erase w).Nonempty ∧ Y (s.erase w))
    (hi : ∀ s, Y s → Y (insert w s)) :
    Ac (tensorCx (resCx (Diagram.const (S := S) V) Y hY) D) := by
  have key := toggle_induction (w := w)
    (fun Y => ∀ hY : Cvx Y, Ac (tensorCx (resCx (Diagram.const (S := S) V) Y hY) D))
    (fun Y h0 hY => ac_tensor_of_subsingleton _ _
      (resCx_subsingleton _ hY (fun _ _ => h0 _)))
    (fun Y₁ Y₂ Y d h1 h2 _ a b hY =>
      ac_middle ((splitRes (Diagram.const (S := S) V) hY h1 h2 d).tensor D) (a h1) (b h2))
    (fun k σ j _ hY => ac_tensor_of_contr _ _ (contr_pair V k σ j hY))
    Y hY hc he hi
  exact key hY

theorem ac_toggle {w : S} (Y : Finset S → Prop) (hY : Cvx Y)
    (hc : ∀ s, Y s → Chn s) (he : ∀ s, Y s → (s.erase w).Nonempty ∧ Y (s.erase w))
    (hi : ∀ s, Y s → Y (insert w s)) : Ac (resCx (Diagram.const (S := S) V) Y hY) := by
  have key := toggle_induction (w := w)
    (fun Y => ∀ hY : Cvx Y, Ac (resCx (Diagram.const (S := S) V) Y hY))
    (fun Y h0 hY => ac_of_subsingleton _ (resCx_subsingleton _ hY (fun _ _ => h0 _)))
    (fun Y₁ Y₂ Y d h1 h2 _ a b hY =>
      ac_middle (splitRes (Diagram.const (S := S) V) hY h1 h2 d) (a h1) (b h2))
    (fun k σ j _ hY => ac_of_contr _ (contr_pair V k σ j hY))
    Y hY hc he hi
  exact key hY

end Const

/-! ## Chains of a product which leave the top slice -/

section Below

variable {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T]

/-- Chains inside `W` which are not contained in the slice over `m`. -/
def Below (m : S) (W : Finset (S × T)) (s : Finset (S × T)) : Prop :=
  Chn s ∧ s ⊆ W ∧ ∃ x ∈ s, x.1 ≠ m

theorem cvx_below (m : S) (W : Finset (S × T)) : Cvx (Below m W) :=
  fun _ _ _ hst htu hs hu =>
    ⟨hu.1.mono (hs.1.1.mono hst) htu, htu.trans hu.2.1,
      hs.2.2.choose, hst hs.2.2.choose_spec.1, hs.2.2.choose_spec.2⟩

theorem ac_below (V : ComplexOf R) (m : S) (W : Finset (S × T))
    (hW : ∀ x ∈ W, x.1 ≤ m ∧ (m, x.2) ∈ W) (hY : Cvx (Below m W)) :
    Ac (resCx (Diagram.const (S := S × T) V) (Below m W) hY) := by
  suffices key : ∀ (n : ℕ) (W : Finset (S × T)), (W.filter (fun x => x.1 ≠ m)).card = n →
      (∀ x ∈ W, x.1 ≤ m ∧ (m, x.2) ∈ W) → ∀ hY : Cvx (Below m W),
      Ac (resCx (Diagram.const (S := S × T) V) (Below m W) hY) from key _ W rfl hW hY
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W hn hW hY
    by_cases hemp : (W.filter (fun x => x.1 ≠ m)) = ∅
    · refine ac_of_subsingleton _ (resCx_subsingleton _ hY (fun p σ h => ?_))
      obtain ⟨x, hx, hx1⟩ := h.2.2
      have : x ∈ W.filter (fun x => x.1 ≠ m) := Finset.mem_filter.2 ⟨h.2.1 hx, hx1⟩
      rw [hemp] at this
      exact Finset.not_mem_empty _ this
    obtain ⟨v, hv, hmax⟩ := Finset.exists_maximal _ (Finset.nonempty_iff_ne_empty.2 hemp)
    have hvW : v ∈ W := (Finset.mem_filter.1 hv).1
    have hv1 : v.1 ≠ m := (Finset.mem_filter.1 hv).2
    have hW' : ∀ x ∈ W.erase v, x.1 ≤ m ∧ (m, x.2) ∈ W.erase v := by
      intro x hx
      have h := hW x (Finset.mem_erase.1 hx).2
      exact ⟨h.1, Finset.mem_erase.2 ⟨fun e => hv1 (congrArg Prod.fst e).symm, h.2⟩⟩
    have d : Dec (Below m (W.erase v)) (fun s => Below m W s ∧ v ∈ s) (Below m W) := by
      refine ⟨fun s => ?_, fun s h h' => ?_, fun s t hts h ht => ?_⟩
      · constructor
        · intro hs
          by_cases hvs : v ∈ s
          · exact Or.inr ⟨hs, hvs⟩
          · refine Or.inl ⟨hs.1, fun x hx => Finset.mem_erase.2 ⟨?_, hs.2.1 hx⟩, hs.2.2⟩
            rintro rfl
            exact hvs hx
        · rintro (h | h)
          · exact ⟨h.1, h.2.1.trans (Finset.erase_subset _ _), h.2.2⟩
          · exact h.1
      · exact (Finset.mem_erase.1 (h.2.1 h'.2)).1 rfl
      · exact ⟨ht.1, hts.trans h.2.1, ht.2.2⟩
    have c2 : Cvx (fun s => Below m W s ∧ v ∈ s) := fun s t u hst htu hs hu =>
      ⟨cvx_below m W s t u hst htu hs.1 hu.1, hst hs.2⟩
    have A1 : Ac (resCx (Diagram.const (S := S × T) V) (Below m (W.erase v))
        (cvx_below m _)) := by
      refine ih _ ?_ _ rfl hW' _
      rw [← hn]
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun x hx => ?_) |>.2 ?_)
      · have h := Finset.mem_filter.1 hx
        exact Finset.mem_filter.2 ⟨(Finset.mem_erase.1 h.1).2, h.2⟩
      · exact ⟨v, hv, fun h => (Finset.mem_erase.1 (Finset.mem_filter.1 h).1).1 rfl⟩
    have hwv : ((m, v.2) : S × T) ≠ v := fun e => hv1 (congrArg Prod.fst e).symm
    have A2 : Ac (resCx (Diagram.const (S := S × T) V) (fun s => Below m W s ∧ v ∈ s) c2) := by
      refine ac_toggle V (w := (m, v.2)) _ c2 (fun s h => h.1.1) ?_ ?_
      · intro s hs
        have hvs : v ∈ s.erase (m, v.2) := Finset.mem_erase.2 ⟨hwv.symm, hs.2⟩
        have res : (s.erase (m, v.2)).Nonempty ∧
            (Below m W (s.erase (m, v.2)) ∧ v ∈ s.erase (m, v.2)) :=
          ⟨⟨v, hvs⟩, ⟨hs.1.1.mono ⟨v, hvs⟩ (Finset.erase_subset _ _),
            (Finset.erase_subset _ _).trans hs.1.2.1, v, hvs, hv1⟩, hvs⟩
        convert res
      · intro s hs
        have hvs : v ∈ insert (m, v.2) s := Finset.mem_insert_of_mem hs.2
        have res : Below m W (insert (m, v.2) s) ∧ v ∈ insert (m, v.2) s := by
          refine ⟨⟨⟨⟨v, hvs⟩, ?_⟩, Finset.insert_subset (hW v hvW).2 hs.1.2.1, v, hvs, hv1⟩, hvs⟩
          rw [Finset.coe_insert]
          refine hs.1.1.2.insert fun x hx _ => ?_
          have hxW : x ∈ W := hs.1.2.1 hx
          have below : x ≤ v → x ≤ (m, v.2) := fun h =>
            ⟨(h.1.trans (hW v hvW).1), h.2⟩
          by_cases hxv : x = v
          · exact Or.inr (below hxv.le)
          rcases hs.1.1.2 hx hs.2 hxv with h | h
          · exact Or.inr (below h)
          by_cases hx1 : x.1 = m
          · exact Or.inl ⟨hx1.symm.le, h.2⟩
          · have hxf : x ∈ W.filter (fun x => x.1 ≠ m) := Finset.mem_filter.2 ⟨hxW, hx1⟩
            have : x ≤ v := by
              by_contra hc
              exact hmax x hxf (lt_of_le_not_le h hc)
            exact Or.inr (below this)
        convert res
    exact ac_middle (splitRes (Diagram.const (S := S × T) V) hY (cvx_below m _) c2 d) A1 A2

end Below

end ImplicitAtlas.Full.XP.EZQ
