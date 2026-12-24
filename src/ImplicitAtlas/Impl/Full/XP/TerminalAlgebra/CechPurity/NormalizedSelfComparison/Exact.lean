import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedSelfComparison.Cube

/-!
# Exactness of the cube complex of a covering family

Pardon, Proposition A.4.14, induction on the number of compacta in the cover.  The faces of the
simplex on `n + 1` vertices are split according to whether they contain the vertex `0`.  Exactness
over the union of the last `n` compacta, and over its intersection with the first one, is the
induction hypothesis; the two solutions are glued by Mayer–Vietoris descent.
-/

noncomputable section
open CategoryTheory
open ImplicitAtlas.Full.HA

namespace ImplicitAtlas.Full.HA.CompactCech.SelfProof

variable {R X : Type} [CommRing R] [TopologicalSpace X] (F : KComplex R X)

/-! ## Splitting the simplex at the vertex `0` -/

section Split
variable {n : ℕ}

theorem zero_not_mem_map (S : Finset (Fin n)) : (0 : Fin (n+1)) ∉ S.map (Fin.succEmb n) := by
  intro h
  obtain ⟨a, _, ha⟩ := Finset.mem_map.mp h
  exact Fin.succ_ne_zero a ha

/-- The face opposite to the vertex `0`. -/
def pre (T : Finset (Fin (n+1))) : Finset (Fin n) := Finset.univ.filter (fun b => b.succ ∈ T)

theorem mem_pre (T : Finset (Fin (n+1))) (b : Fin n) : b ∈ pre T ↔ b.succ ∈ T := by
  simp [pre]

theorem mem_map_succ (S : Finset (Fin n)) (a : Fin (n+1)) :
    a ∈ S.map (Fin.succEmb n) ↔ ∃ b ∈ S, b.succ = a := by
  simp [Finset.mem_map]

theorem pre_map (S : Finset (Fin n)) : pre (S.map (Fin.succEmb n)) = S := by
  ext b
  simp [mem_pre, mem_map_succ, Fin.succ_inj]

theorem pre_insert (S : Finset (Fin n)) : pre (insert 0 (S.map (Fin.succEmb n))) = S := by
  ext b
  simp [mem_pre, mem_map_succ, Fin.succ_inj, Fin.succ_ne_zero]

theorem map_pre_subset (T : Finset (Fin (n+1))) : (pre T).map (Fin.succEmb n) ⊆ T := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := (mem_map_succ _ _).mp ha
  exact (mem_pre T b).mp hb

theorem map_pre {T : Finset (Fin (n+1))} (h : (0 : Fin (n+1)) ∉ T) :
    (pre T).map (Fin.succEmb n) = T := by
  refine Finset.Subset.antisymm (map_pre_subset T) fun a ha => ?_
  induction a using Fin.cases with
  | zero => exact absurd ha h
  | succ b => exact (mem_map_succ _ _).mpr ⟨b, (mem_pre T b).mpr ha, rfl⟩

theorem insert_map_pre {T : Finset (Fin (n+1))} (h : (0 : Fin (n+1)) ∈ T) :
    insert 0 ((pre T).map (Fin.succEmb n)) = T := by
  refine Finset.Subset.antisymm (Finset.insert_subset h (map_pre_subset T)) fun a ha => ?_
  induction a using Fin.cases with
  | zero => exact Finset.mem_insert_self _ _
  | succ b =>
    exact Finset.mem_insert_of_mem ((mem_map_succ _ _).mpr ⟨b, (mem_pre T b).mpr ha, rfl⟩)

theorem sgn_map (S : Finset (Fin n)) (b : Fin n) :
    sgn R (S.map (Fin.succEmb n)) b.succ = sgn R S b := by
  unfold sgn
  rw [Finset.filter_map, Finset.card_map]
  congr 2
  refine Finset.filter_congr fun c _ => ?_
  exact Fin.succ_lt_succ_iff

theorem sgn_insert_zero (S : Finset (Fin n)) :
    sgn R (insert 0 (S.map (Fin.succEmb n))) 0 = 1 := by
  unfold sgn
  rw [Finset.filter_false_of_mem (fun c _ => Fin.not_lt_zero c), Finset.card_empty, pow_zero]

theorem sgn_insert_succ (S : Finset (Fin n)) (b : Fin n) :
    sgn R (insert 0 (S.map (Fin.succEmb n))) b.succ = -sgn R S b := by
  have h0 : (0 : Fin (n+1)) ∉ (S.map (Fin.succEmb n)).filter (fun c => c < b.succ) :=
    fun h => zero_not_mem_map S (Finset.mem_filter.mp h).1
  rw [← sgn_map (R := R) S b]
  unfold sgn
  rw [Finset.filter_insert, if_pos (Fin.succ_pos b), Finset.card_insert_of_not_mem h0, pow_succ]
  ring

variable (V : Finset (Fin (n+1)) → KSet X)
  (hV : ∀ S T : Finset (Fin (n+1)), S ⊆ T → (V T).1 ⊆ (V S).1)

include hV in
theorem anti_map (S T : Finset (Fin n)) (h : S ⊆ T) :
    (V (T.map (Fin.succEmb n))).1 ⊆ (V (S.map (Fin.succEmb n))).1 :=
  hV _ _ (Finset.map_subset_map.mpr h)

include hV in
theorem anti_insert (S T : Finset (Fin n)) (h : S ⊆ T) :
    (V (insert 0 (T.map (Fin.succEmb n)))).1 ⊆ (V (insert 0 (S.map (Fin.succEmb n)))).1 :=
  hV _ _ (Finset.insert_subset_insert _ (Finset.map_subset_map.mpr h))

theorem D_map (x : E F V) (S : Finset (Fin n)) (i : ℤ) :
    D F V hV x (S.map (Fin.succEmb n)) i =
      D F (fun S => V (S.map (Fin.succEmb n))) (anti_map V hV)
        (fun S => x (S.map (Fin.succEmb n))) S i := by
  simp only [D_apply, Dval, Finset.card_map]
  congr 1
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun b _ => ?_
  have er : (S.map (Fin.succEmb n)).erase b.succ = (S.erase b).map (Fin.succEmb n) :=
    (Finset.map_erase (Fin.succEmb n) S b).symm
  change sgn R (S.map (Fin.succEmb n)) b.succ • _ = _
  rw [sgn_map]
  exact congrArg _ (rr_congr F V x er (V (S.map (Fin.succEmb n))) _
    (hV _ _ (Finset.map_subset_map.mpr (Finset.erase_subset _ _))) i)

theorem D_insert (x : E F V) (S : Finset (Fin n)) (i : ℤ) :
    D F V hV x (insert 0 (S.map (Fin.succEmb n))) i =
      rr F (V (S.map (Fin.succEmb n))) (V (insert 0 (S.map (Fin.succEmb n))))
          (hV _ _ (Finset.subset_insert _ _)) i (x (S.map (Fin.succEmb n)) i)
        - D F (fun S => V (insert 0 (S.map (Fin.succEmb n)))) (anti_insert V hV)
          (fun S => x (insert 0 (S.map (Fin.succEmb n)))) S i := by
  have h0 := zero_not_mem_map S
  have e0 : (insert 0 (S.map (Fin.succEmb n))).erase 0 = S.map (Fin.succEmb n) :=
    Finset.erase_insert h0
  have eb : ∀ b : Fin n, (insert 0 (S.map (Fin.succEmb n))).erase b.succ =
      insert 0 ((S.erase b).map (Fin.succEmb n)) := by
    intro b
    rw [Finset.erase_insert_of_ne (Fin.succ_ne_zero b).symm,
      Finset.map_erase (Fin.succEmb n) S b]
    rfl
  have hsum : (∑ a ∈ insert 0 (S.map (Fin.succEmb n)),
        sgn R (insert 0 (S.map (Fin.succEmb n))) a •
          rr F (V ((insert 0 (S.map (Fin.succEmb n))).erase a))
            (V (insert 0 (S.map (Fin.succEmb n)))) (hV _ _ (Finset.erase_subset _ _)) i
            (x ((insert 0 (S.map (Fin.succEmb n))).erase a) i)) =
      rr F (V (S.map (Fin.succEmb n))) (V (insert 0 (S.map (Fin.succEmb n))))
          (hV _ _ (Finset.subset_insert _ _)) i (x (S.map (Fin.succEmb n)) i)
        - ∑ b ∈ S, sgn R S b •
          rr F (V (insert 0 ((S.erase b).map (Fin.succEmb n))))
            (V (insert 0 (S.map (Fin.succEmb n))))
            (anti_insert V hV _ _ (Finset.erase_subset _ _)) i
            (x (insert 0 ((S.erase b).map (Fin.succEmb n))) i) := by
    rw [Finset.sum_insert h0, sgn_insert_zero, one_smul, sub_eq_add_neg,
      ← Finset.sum_neg_distrib, Finset.sum_map]
    congr 1
    · exact rr_congr F V x e0 (V (insert 0 (S.map (Fin.succEmb n)))) _ _ i
    · refine Finset.sum_congr rfl fun b _ => ?_
      change sgn R (insert 0 (S.map (Fin.succEmb n))) b.succ • _ = _
      rw [sgn_insert_succ, neg_smul]
      exact congrArg (fun z => -(sgn R S b • z))
        (rr_congr F V x (eb b) (V (insert 0 (S.map (Fin.succEmb n)))) _
          (anti_insert V hV _ _ (Finset.erase_subset _ _)) i)
  simp only [D_apply, Dval]
  rw [hsum, Finset.card_insert_of_not_mem h0, Finset.card_map, pow_succ, mul_neg_one, neg_smul]
  abel

end Split

/-! ## The induction -/

/-- Transport of a cochain along an equality of degrees. -/
def tr (C : ComplexOf R) {i j : ℤ} (h : i = j) (z : C.X i) : C.X j := h ▸ z

theorem cube_exact [T2Space X] (hE : emptyDescent F) (hM : mvDescent F) :
    ∀ (n : ℕ) (P : Fin n → KSet X) (U : KSet X) (V : Finset (Fin n) → KSet X)
      (hV : ∀ S T : Finset (Fin n), S ⊆ T → (V T).1 ⊆ (V S).1)
      (_ : ∀ T x, x ∈ (V T).1 ↔ x ∈ U.1 ∧ ∀ j ∈ T, x ∈ (P j).1)
      (_ : ∀ x ∈ U.1, ∃ j, x ∈ (P j).1), Exact F V hV := by
  intro n
  induction n with
  | zero =>
    intro P U V hV hc hcov
    refine cube_exact_zero F hE V hV (Set.eq_empty_of_forall_not_mem fun x hx => ?_)
    obtain ⟨j, _⟩ := hcov x ((hc ∅ x).mp hx).1
    exact j.elim0
  | succ n ih =>
    intro P U V hV hc hcov x hx
    let V₁ : Finset (Fin n) → KSet X := fun S => V (S.map (Fin.succEmb n))
    let V₂ : Finset (Fin n) → KSet X := fun S => V (insert 0 (S.map (Fin.succEmb n)))
    have h₁ : ∀ S T : Finset (Fin n), S ⊆ T → (V₁ T).1 ⊆ (V₁ S).1 := anti_map V hV
    have h₂ : ∀ S T : Finset (Fin n), S ⊆ T → (V₂ T).1 ⊆ (V₂ S).1 := anti_insert V hV
    let Y : KSet X := ⟨U.1 ∩ ⋃ k : Fin n, (P k.succ).1,
      U.2.inter_right (isClosed_iUnion_of_finite fun k => (P k.succ).2.isClosed)⟩
    let Z : KSet X := ⟨U.1 ∩ (P 0).1, U.2.inter_right (P 0).2.isClosed⟩
    let I : KSet X := ⟨Z.1 ∩ Y.1, Z.2.inter_right Y.2.isClosed⟩
    have hc₁ : ∀ T x, x ∈ (V₁ T).1 ↔ x ∈ U.1 ∧ ∀ j ∈ T, x ∈ (P j.succ).1 := by
      intro T z
      refine (hc _ z).trans (and_congr_right fun _ => ?_)
      constructor
      · intro h j hj
        exact h j.succ ((mem_map_succ _ _).mpr ⟨j, hj, rfl⟩)
      · intro h a ha
        obtain ⟨j, hj, rfl⟩ := (mem_map_succ _ _).mp ha
        exact h j hj
    have hc₂ : ∀ T x, x ∈ (V₂ T).1 ↔ x ∈ Z.1 ∧ ∀ j ∈ T, x ∈ (P j.succ).1 := by
      intro T z
      refine (hc _ z).trans ?_
      constructor
      · rintro ⟨hu, h⟩
        refine ⟨⟨hu, h 0 (Finset.mem_insert_self _ _)⟩, fun j hj => ?_⟩
        exact h j.succ (Finset.mem_insert_of_mem ((mem_map_succ _ _).mpr ⟨j, hj, rfl⟩))
      · rintro ⟨⟨hu, h0⟩, h⟩
        refine ⟨hu, fun a ha => ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact h0
        · obtain ⟨j, hj, rfl⟩ := (mem_map_succ _ _).mp ha
          exact h j hj
    let W : Finset (Fin n) → KSet X := fun S =>
      ⟨(V₁ S).1 ∩ Y.1, (V₁ S).2.inter_right Y.2.isClosed⟩
    let Q : Finset (Fin n) → KSet X := fun S =>
      ⟨(V₂ S).1 ∩ Y.1, (V₂ S).2.inter_right Y.2.isClosed⟩
    have hW : ∀ S T : Finset (Fin n), S ⊆ T → (W T).1 ⊆ (W S).1 :=
      fun S T h => Set.inter_subset_inter_left _ (h₁ S T h)
    have hQ : ∀ S T : Finset (Fin n), S ⊆ T → (Q T).1 ⊆ (Q S).1 :=
      fun S T h => Set.inter_subset_inter_left _ (h₂ S T h)
    have h1W : ∀ S, (W S).1 ⊆ (V₁ S).1 := fun S => Set.inter_subset_left
    have h12 : ∀ S, (V₂ S).1 ⊆ (V₁ S).1 := fun S => hV _ _ (Finset.subset_insert _ _)
    have hWQ : ∀ S, (Q S).1 ⊆ (W S).1 := fun S => Set.inter_subset_inter_left _ (h12 S)
    have h2Q : ∀ S, (Q S).1 ⊆ (V₂ S).1 := fun S => Set.inter_subset_left
    have hsub₁ : ∀ S : Finset (Fin n), S ≠ ∅ → (V₁ S).1 ⊆ (W S).1 := by
      intro S hS z hz
      obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have := (hc₁ S z).mp hz
      exact ⟨hz, this.1, Set.mem_iUnion.mpr ⟨j, this.2 j hj⟩⟩
    have hsub₂ : ∀ S : Finset (Fin n), S ≠ ∅ → (V₂ S).1 ⊆ (Q S).1 := by
      intro S hS z hz
      obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have := (hc₂ S z).mp hz
      exact ⟨hz, this.1.1, Set.mem_iUnion.mpr ⟨j, this.2 j hj⟩⟩
    have exW : Exact F W hW := by
      refine ih (fun k => P k.succ) Y W hW (fun T z => ?_) (fun z hz => Set.mem_iUnion.mp hz.2)
      constructor
      · rintro ⟨h, hy⟩
        exact ⟨hy, ((hc₁ T z).mp h).2⟩
      · rintro ⟨hy, h⟩
        exact ⟨(hc₁ T z).mpr ⟨hy.1, h⟩, hy⟩
    have exQ : Exact F Q hQ := by
      refine ih (fun k => P k.succ) I Q hQ (fun T z => ?_) (fun z hz => Set.mem_iUnion.mp hz.2.2)
      constructor
      · rintro ⟨h, hy⟩
        exact ⟨⟨((hc₂ T z).mp h).1, hy⟩, ((hc₂ T z).mp h).2⟩
      · rintro ⟨hi, h⟩
        exact ⟨(hc₂ T z).mpr ⟨hi.1, h⟩, hi.2⟩
    -- the two halves of the cocycle
    let α : E F V₁ := fun S => x (S.map (Fin.succEmb n))
    let β : E F V₂ := fun S => x (insert 0 (S.map (Fin.succEmb n)))
    have hα : D F V₁ h₁ α = 0 := by
      funext S i
      have := congrFun (congrFun hx (S.map (Fin.succEmb n))) i
      rw [D_map] at this
      exact this
    have hβ : resE F h12 α = D F V₂ h₂ β := by
      funext S i
      have := congrFun (congrFun hx (insert 0 (S.map (Fin.succEmb n)))) i
      rw [D_insert] at this
      exact sub_eq_zero.mp this
    obtain ⟨g, hg⟩ := exW (resE F h1W α) (by rw [D_resE F h₁ hW, hα, map_zero])
    let w : E F Q := resE F hWQ g - resE F h2Q β
    have hw0 : D F Q hQ w = 0 := by
      show D F Q hQ (resE F hWQ g - resE F h2Q β) = 0
      rw [map_sub, D_resE F hW hQ, D_resE F h₂ hQ, hg, ← hβ, resE_resE, resE_resE, sub_self]
    obtain ⟨m, hm⟩ := exQ w hw0
    have hUZY : (V₁ ∅).1 = (V₂ ∅).1 ∪ (W ∅).1 := by
      refine Set.Subset.antisymm (fun z hz => ?_) (Set.union_subset (h12 ∅) (h1W ∅))
      have hu := ((hc₁ ∅ z).mp hz).1
      obtain ⟨j, hj⟩ := hcov z hu
      induction j using Fin.cases with
      | zero => exact Or.inl ((hc₂ ∅ z).mpr ⟨⟨hu, hj⟩, by simp⟩)
      | succ k => exact Or.inr ⟨hz, hu, Set.mem_iUnion.mpr ⟨k, hj⟩⟩
    have hIZY : (Q ∅).1 = (V₂ ∅).1 ∩ (W ∅).1 := by
      refine Set.Subset.antisymm (fun z hz => ?_) (fun z hz => ⟨hz.1, hz.2.2⟩)
      exact ⟨hz.1, h12 ∅ hz.1, hz.2⟩
    have hz : ∀ k : ℤ, dF F (V₁ ∅) k (k+1) (α ∅ k) = 0 := by
      intro k
      have := congrFun (congrFun hα ∅) (k+1)
      rw [D_empty, add_sub_cancel_right] at this
      exact this
    have hzα : ∀ k : ℤ, rr F (V₁ ∅) (V₂ ∅) (h12 ∅) k (α ∅ k) =
        dF F (V₂ ∅) (k-1) k (β ∅ (k-1)) := by
      intro k
      have := congrFun (congrFun hβ ∅) k
      rw [D_empty] at this
      exact this
    have hzβ : ∀ k : ℤ, rr F (V₁ ∅) (W ∅) (h1W ∅) k (α ∅ k) =
        dF F (W ∅) (k-1) k (g ∅ (k-1)) := by
      intro k
      have := congrFun (congrFun hg ∅) k
      rw [D_empty] at this
      exact this.symm
    have htt : ∀ k : ℤ, rr F (V₂ ∅) (Q ∅) (h2Q ∅) (k-1) (β ∅ (k-1))
        - rr F (W ∅) (Q ∅) (hWQ ∅) (k-1) (g ∅ (k-1))
        + dF F (Q ∅) (k-2) (k-1) (m ∅ (k-2)) = 0 := by
      intro k
      have := congrFun (congrFun hm ∅) (k-1)
      rw [D_empty] at this
      have e : k - 1 - 1 = k - 2 := by omega
      rw [e] at this
      rw [this]
      show _ - _ + (rr F (W ∅) (Q ∅) (hWQ ∅) (k-1) (g ∅ (k-1))
        - rr F (V₂ ∅) (Q ∅) (h2Q ∅) (k-1) (β ∅ (k-1))) = 0
      abel
    choose y u v t hy hu hv ht using fun k : ℤ =>
      mv_at F hM (V₂ ∅) (W ∅) (V₁ ∅) (Q ∅) hUZY hIZY (h12 ∅) (h1W ∅) (h2Q ∅) (hWQ ∅)
        k (k-1) (k-2) (k-3) (k+1) rfl rfl rfl rfl (α ∅ k) (β ∅ (k-1)) (g ∅ (k-1)) (m ∅ (k-2))
        (hz k) (hzα k) (hzβ k) (htt k)
    let γ₀ : (j : ℤ) → (F.obj (V₁ ∅)).X j := fun j =>
      tr (F.obj (V₁ ∅)) (show j + 1 - 1 = j by omega) (y (j+1))
    let u₀ : (j : ℤ) → (F.obj (V₂ ∅)).X j := fun j =>
      tr (F.obj (V₂ ∅)) (show j + 2 - 2 = j by omega) (u (j+2))
    let v₀ : (j : ℤ) → (F.obj (W ∅)).X j := fun j =>
      tr (F.obj (W ∅)) (show j + 2 - 2 = j by omega) (v (j+2))
    let w₀ : (j : ℤ) → (F.obj (Q ∅)).X j := fun j =>
      tr (F.obj (Q ∅)) (show j + 3 - 3 = j by omega) (t (j+3))
    have ea : ∀ i : ℤ, dF F (V₁ ∅) (i-1) i (γ₀ (i-1)) = α ∅ i := by
      intro i
      have key : ∀ k j (h : k - 1 = j) l (_ : k = l),
          dF F (V₁ ∅) j l (tr (F.obj (V₁ ∅)) h (y k)) = α ∅ l := by
        intro k j h l hl
        subst hl h
        exact hy k
      exact key _ _ _ _ (by omega)
    have eb : ∀ i : ℤ, rr F (V₁ ∅) (V₂ ∅) (h12 ∅) i (γ₀ i)
        - dF F (V₂ ∅) (i-1) i (u₀ (i-1)) = β ∅ i := by
      intro i
      have key : ∀ k l (_ : k = l) j a (h1 : k - 1 = j) (h2 : l - 2 = a),
          rr F (V₁ ∅) (V₂ ∅) (h12 ∅) j (tr (F.obj (V₁ ∅)) h1 (y k))
            - dF F (V₂ ∅) a j (tr (F.obj (V₂ ∅)) h2 (u l)) = β ∅ j := by
        intro k l hl j a h1 h2
        subst hl h1 h2
        exact hu k
      exact key _ _ (by omega) _ _ _ _
    have ec : ∀ i : ℤ, rr F (V₁ ∅) (W ∅) (h1W ∅) i (γ₀ i)
        - dF F (W ∅) (i-1) i (v₀ (i-1)) = g ∅ i := by
      intro i
      have key : ∀ k l (_ : k = l) j a (h1 : k - 1 = j) (h2 : l - 2 = a),
          rr F (V₁ ∅) (W ∅) (h1W ∅) j (tr (F.obj (V₁ ∅)) h1 (y k))
            - dF F (W ∅) a j (tr (F.obj (W ∅)) h2 (v l)) = g ∅ j := by
        intro k l hl j a h1 h2
        subst hl h1 h2
        exact hv k
      exact key _ _ (by omega) _ _ _ _
    have ed : ∀ i : ℤ, rr F (V₂ ∅) (Q ∅) (h2Q ∅) i (u₀ i) - rr F (W ∅) (Q ∅) (hWQ ∅) i (v₀ i)
        + dF F (Q ∅) (i-1) i (w₀ (i-1)) = m ∅ i := by
      intro i
      have key : ∀ k l (_ : k = l) j a (h1 : k - 2 = j) (h2 : l - 3 = a),
          rr F (V₂ ∅) (Q ∅) (h2Q ∅) j (tr (F.obj (V₂ ∅)) h1 (u k))
            - rr F (W ∅) (Q ∅) (hWQ ∅) j (tr (F.obj (W ∅)) h1 (v k))
            + dF F (Q ∅) a j (tr (F.obj (Q ∅)) h2 (t l)) = m ∅ j := by
        intro k l hl j a h1 h2
        subst hl h1 h2
        exact ht k
      exact key _ _ (by omega) _ _ _ _
    let γ : E F V₁ := glue F (g + D F W hW (conc F W v₀)) hsub₁ γ₀
    let δ : E F V₂ :=
      glue F (resE F hWQ (conc F W v₀) + m - D F Q hQ (conc F Q w₀)) hsub₂ u₀
    have hγW : resE F h1W γ = g + D F W hW (conc F W v₀) := by
      refine resE_glue F _ _ _ h1W fun i => ?_
      rw [Pi.add_apply, Pi.add_apply, D_empty, conc_empty, ← ec i]
      abel
    have hδQ : resE F h2Q δ = resE F hWQ (conc F W v₀) + m - D F Q hQ (conc F Q w₀) := by
      refine resE_glue F _ _ _ h2Q fun i => ?_
      rw [Pi.sub_apply, Pi.sub_apply, Pi.add_apply, Pi.add_apply, resE_apply, D_empty,
        conc_empty, conc_empty, ← ed i]
      abel
    have hγ : D F V₁ h₁ γ = α := by
      refine ext_resE F _ _ h1W hsub₁ (fun i => ?_) ?_
      · rw [D_empty]
        have : γ ∅ (i-1) = γ₀ (i-1) := glue_empty F _ _ _ _
        rw [this]
        exact ea i
      · rw [← D_resE F h₁ hW, hγW, map_add, hg, D_sq, add_zero]
    have hδ : resE F h12 γ - D F V₂ h₂ δ = β := by
      refine ext_resE F _ _ h2Q hsub₂ (fun i => ?_) ?_
      · rw [Pi.sub_apply, Pi.sub_apply, resE_apply, D_empty]
        have e1 : γ ∅ i = γ₀ i := glue_empty F _ _ _ _
        have e2 : δ ∅ (i-1) = u₀ (i-1) := glue_empty F _ _ _ _
        rw [e1, e2]
        exact eb i
      · have e3 : resE F h2Q (resE F h12 γ) = resE F hWQ (resE F h1W γ) := by
          rw [resE_resE, resE_resE]
        rw [map_sub, ← D_resE F h₂ hQ, hδQ, e3, hγW, map_sub, map_add, map_add, D_sq, hm,
          D_resE F hW hQ hWQ]
        show _ - (_ + (resE F hWQ g - resE F h2Q β) - 0) = _
        abel
    -- reassemble
    let z : E F V := fun T i =>
      if h : (0 : Fin (n+1)) ∈ T then
        rr F (V₂ (pre T)) (V T) (hV _ _ (le_of_eq (insert_map_pre h))) i (δ (pre T) i)
      else rr F (V₁ (pre T)) (V T) (hV _ _ (map_pre_subset T)) i (γ (pre T) i)
    have z₁ : (fun S : Finset (Fin n) => z (S.map (Fin.succEmb n))) = γ := by
      funext S i
      have key : ∀ A (_ : A = S) (g : (V₁ S).1 ⊆ (V₁ A).1),
          rr F (V₁ A) (V₁ S) g i (γ A i) = γ S i := by
        intro A hA g
        subst hA
        exact rr_self F _ _ _ _
      exact (dif_neg (zero_not_mem_map S)).trans (key _ (pre_map S) _)
    have z₂ : (fun S : Finset (Fin n) => z (insert 0 (S.map (Fin.succEmb n)))) = δ := by
      funext S i
      have key : ∀ A (_ : A = S) (g : (V₂ S).1 ⊆ (V₂ A).1),
          rr F (V₂ A) (V₂ S) g i (δ A i) = δ S i := by
        intro A hA g
        subst hA
        exact rr_self F _ _ _ _
      exact (dif_pos (Finset.mem_insert_self _ _)).trans (key _ (pre_insert S) _)
    refine ⟨z, ?_⟩
    funext T i
    by_cases h : (0 : Fin (n+1)) ∈ T
    · obtain ⟨S, rfl⟩ : ∃ S : Finset (Fin n), T = insert 0 (S.map (Fin.succEmb n)) :=
        ⟨pre T, (insert_map_pre h).symm⟩
      have z₁' : z (S.map (Fin.succEmb n)) i = γ S i := congrFun (congrFun z₁ S) i
      rw [D_insert, z₁', z₂]
      exact congrFun (congrFun hδ S) i
    · obtain ⟨S, rfl⟩ : ∃ S : Finset (Fin n), T = S.map (Fin.succEmb n) :=
        ⟨pre T, (map_pre h).symm⟩
      rw [D_map, z₁]
      exact congrFun (congrFun hγ S) i

end ImplicitAtlas.Full.HA.CompactCech.SelfProof
