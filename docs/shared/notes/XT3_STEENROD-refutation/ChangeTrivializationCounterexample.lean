import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement

/-!
Counterexample to `ChangeTrivializationExistenceStatement` over `ℚ`.

`X` is the face poset of a path with two edges: closed points `0, 2, 4` and open points `1, 3`.
The base of `B` is `{1,2}, {0,4}, {3}`. The second piece has two-point closure `{0,4}`, so its
chart may carry different signs at `0` and at `4`. The transition signs are `+1, +1, -1`, hence
the only transport map from the constant system on the common refinement `B.base` is zero.
`A.Comparable B` still holds (use the partition into points).
-/

noncomputable section
open CategoryTheory TopologicalSpace

namespace ImplicitAtlas.Full.SA.ChangeTrivializationCounterexample

def Pt : Type := Fin 5

noncomputable local instance : DecidableEq (Set Pt) := Classical.decEq _

instance : DecidableEq Pt := inferInstanceAs (DecidableEq (Fin 5))
instance : Fintype Pt := inferInstanceAs (Fintype (Fin 5))

def p0 : Pt := (0 : Fin 5)
def p1 : Pt := (1 : Fin 5)
def p2 : Pt := (2 : Fin 5)
def p3 : Pt := (3 : Fin 5)
def p4 : Pt := (4 : Fin 5)

theorem cases5 (x : Pt) : x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3 ∨ x = p4 := by
  revert x
  show ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4
  decide

theorem ne01 : p0 ≠ p1 := by show (0 : Fin 5) ≠ 1; decide
theorem ne02 : p0 ≠ p2 := by show (0 : Fin 5) ≠ 2; decide
theorem ne03 : p0 ≠ p3 := by show (0 : Fin 5) ≠ 3; decide
theorem ne04 : p0 ≠ p4 := by show (0 : Fin 5) ≠ 4; decide
theorem ne12 : p1 ≠ p2 := by show (1 : Fin 5) ≠ 2; decide
theorem ne13 : p1 ≠ p3 := by show (1 : Fin 5) ≠ 3; decide
theorem ne14 : p1 ≠ p4 := by show (1 : Fin 5) ≠ 4; decide
theorem ne23 : p2 ≠ p3 := by show (2 : Fin 5) ≠ 3; decide
theorem ne24 : p2 ≠ p4 := by show (2 : Fin 5) ≠ 4; decide
theorem ne34 : p3 ≠ p4 := by show (3 : Fin 5) ≠ 4; decide

instance : TopologicalSpace Pt where
  IsOpen s := (p0 ∈ s → p1 ∈ s) ∧ (p2 ∈ s → p1 ∈ s ∧ p3 ∈ s) ∧ (p4 ∈ s → p3 ∈ s)
  isOpen_univ := ⟨fun _ => trivial, fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
  isOpen_inter s t hs ht :=
    ⟨fun h => ⟨hs.1 h.1, ht.1 h.2⟩,
      fun h => ⟨⟨(hs.2.1 h.1).1, (ht.2.1 h.2).1⟩, ⟨(hs.2.1 h.1).2, (ht.2.1 h.2).2⟩⟩,
      fun h => ⟨hs.2.2 h.1, ht.2.2 h.2⟩⟩
  isOpen_sUnion S h := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨t, ht, hx⟩
      exact ⟨t, ht, (h t ht).1 hx⟩
    · rintro ⟨t, ht, hx⟩
      exact ⟨⟨t, ht, ((h t ht).2.1 hx).1⟩, ⟨t, ht, ((h t ht).2.1 hx).2⟩⟩
    · rintro ⟨t, ht, hx⟩
      exact ⟨t, ht, (h t ht).2.2 hx⟩

theorem isClosed_iff_pt (s : Set Pt) :
    IsClosed s ↔ (p1 ∈ s → p0 ∈ s ∧ p2 ∈ s) ∧ (p3 ∈ s → p2 ∈ s ∧ p4 ∈ s) := by
  rw [← isOpen_compl_iff]
  change ((p0 ∈ sᶜ → p1 ∈ sᶜ) ∧ (p2 ∈ sᶜ → p1 ∈ sᶜ ∧ p3 ∈ sᶜ) ∧ (p4 ∈ sᶜ → p3 ∈ sᶜ)) ↔ _
  simp only [Set.mem_compl_iff]
  tauto

def pa : Set Pt := {x | x = p1 ∨ x = p2}
def pb : Set Pt := {x | x = p0 ∨ x = p4}
def pc : Set Pt := {x | x = p3}

theorem closure_pa : closure pa ⊆ {x | x = p0 ∨ x = p1 ∨ x = p2} := by
  apply closure_minimal
  · intro x hx
    rcases hx with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rw [isClosed_iff_pt]
    refine ⟨fun _ => ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩, fun h => ?_⟩
    rcases h with h | h | h
    · exact absurd h.symm ne03
    · exact absurd h.symm ne13
    · exact absurd h.symm ne23

theorem closure_pb : closure pb ⊆ pb := by
  apply closure_minimal subset_rfl
  rw [isClosed_iff_pt]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with h | h
    · exact absurd h.symm ne01
    · exact absurd h ne14
  · rcases h with h | h
    · exact absurd h.symm ne03
    · exact absurd h ne34

theorem closure_pc : closure pc ⊆ {x | x = p2 ∨ x = p3 ∨ x = p4} := by
  apply closure_minimal
  · intro x hx
    exact Or.inr (Or.inl hx)
  · rw [isClosed_iff_pt]
    refine ⟨fun h => ?_, fun _ => ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩⟩
    rcases h with h | h | h
    · exact absurd h ne12
    · exact absurd h ne13
    · exact absurd h ne14

theorem p0_mem_closure_pa : p0 ∈ closure pa := by
  rw [mem_closure_iff]
  intro o ho h0
  exact ⟨p1, ho.1 h0, Or.inl rfl⟩

theorem p2_mem_closure_pc : p2 ∈ closure pc := by
  rw [mem_closure_iff]
  intro o ho h2
  exact ⟨p3, (ho.2.1 h2).2, rfl⟩

theorem p4_mem_closure_pc : p4 ∈ closure pc := by
  rw [mem_closure_iff]
  intro o ho h4
  exact ⟨p3, ho.2.2 h4, rfl⟩

def pieces : Pieces Pt where
  parts := {pa, pb, pc}
  pairwiseDisjoint := by
    intro E hE F hF hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hE hF
    rw [Set.disjoint_left]
    intro x hx hy
    have hab : ¬ (x ∈ pa ∧ x ∈ pb) := by
      rintro ⟨h | h, k | k⟩
      · exact ne01 (k.symm.trans h)
      · exact ne14 (h.symm.trans k)
      · exact ne02 (k.symm.trans h)
      · exact ne24 (h.symm.trans k)
    have hac : ¬ (x ∈ pa ∧ x ∈ pc) := by
      rintro ⟨h | h, k⟩
      · exact ne13 (h.symm.trans k)
      · exact ne23 (h.symm.trans k)
    have hbc : ¬ (x ∈ pb ∧ x ∈ pc) := by
      rintro ⟨h | h, k⟩
      · exact ne03 (h.symm.trans k)
      · exact ne34 (k.symm.trans h)
    rcases hE with rfl | rfl | rfl <;> rcases hF with rfl | rfl | rfl <;>
      first
        | exact hne rfl
        | exact hab ⟨hx, hy⟩
        | exact hab ⟨hy, hx⟩
        | exact hac ⟨hx, hy⟩
        | exact hac ⟨hy, hx⟩
        | exact hbc ⟨hx, hy⟩
        | exact hbc ⟨hy, hx⟩
  covers x := by
    rcases cases5 x with h | h | h | h | h
    · exact ⟨pb, by simp, Or.inl h⟩
    · exact ⟨pa, by simp, Or.inl h⟩
    · exact ⟨pa, by simp, Or.inr h⟩
    · exact ⟨pc, by simp, h⟩
    · exact ⟨pb, by simp, Or.inr h⟩

def va : ↥pieces.parts := ⟨pa, by simp [pieces]⟩
def vb : ↥pieces.parts := ⟨pb, by simp [pieces]⟩
def vc : ↥pieces.parts := ⟨pc, by simp [pieces]⟩

theorem pa_ne_pc : pa ≠ pc := by
  intro h
  have : p1 ∈ pc := h ▸ (Or.inl rfl : p1 ∈ pa)
  exact ne13 this

theorem pb_ne_pc : pb ≠ pc := by
  intro h
  have : p0 ∈ pc := h ▸ (Or.inl rfl : p0 ∈ pb)
  exact ne03 this

theorem pa_ne_pb : pa ≠ pb := by
  intro h
  have : p1 ∈ pb := h ▸ (Or.inl rfl : p1 ∈ pa)
  rcases this with h | h
  · exact ne01 h.symm
  · exact ne14 h

/-- The sign carried by the chart of the piece `E` at the point `x`. -/
def sg (E : Set Pt) (x : Pt) : ℚ :=
  if E = pc then -1 else if E = pb ∧ x = p4 then -1 else 1

theorem sg_sq (E : Set Pt) (x : Pt) : sg E x * sg E x = 1 := by
  unfold sg
  split_ifs <;> norm_num

theorem sg_pa (x : Pt) : sg pa x = 1 := by
  unfold sg
  rw [if_neg pa_ne_pc, if_neg (fun h => pa_ne_pb h.1)]

theorem sg_pc (x : Pt) : sg pc x = -1 := by
  unfold sg
  rw [if_pos rfl]

theorem sg_pb0 : sg pb p0 = 1 := by
  unfold sg
  rw [if_neg pb_ne_pc, if_neg (fun h => ne04 h.2)]

theorem sg_pb4 : sg pb p4 = -1 := by
  unfold sg
  rw [if_neg pb_ne_pc, if_pos ⟨rfl, rfl⟩]

theorem sg_locally (E : Set Pt) (hE : E ∈ pieces.parts) (x : Pt) (hx : x ∈ closure E) :
    ∃ V : Opens Pt, x ∈ V ∧ ∀ y ∈ closure E, y ∈ V → sg E y = sg E x := by
  simp only [pieces, Finset.mem_insert, Finset.mem_singleton] at hE
  rcases hE with rfl | rfl | rfl
  · exact ⟨⊤, trivial, fun y _ _ => by rw [sg_pa, sg_pa]⟩
  · rcases closure_pb hx with h | h
    · refine ⟨⟨{y | y = p0 ∨ y = p1}, ?_⟩, Or.inl h, fun y hy hv => ?_⟩
      · refine ⟨fun _ => Or.inr rfl, fun h2 => ?_, fun h4 => ?_⟩
        · rcases h2 with h2 | h2
          · exact absurd h2.symm ne02
          · exact absurd h2.symm ne12
        · rcases h4 with h4 | h4
          · exact absurd h4.symm ne04
          · exact absurd h4.symm ne14
      · rcases hv with hv | hv
        · rw [hv, h]
        · rcases closure_pb hy with k | k
          · rw [k, h]
          · exact absurd (hv.symm.trans k) ne14
    · refine ⟨⟨{y | y = p3 ∨ y = p4}, ?_⟩, Or.inr h, fun y hy hv => ?_⟩
      · refine ⟨fun h0 => ?_, fun h2 => ?_, fun _ => Or.inl rfl⟩
        · rcases h0 with h0 | h0
          · exact absurd h0 ne03
          · exact absurd h0 ne04
        · rcases h2 with h2 | h2
          · exact absurd h2 ne23
          · exact absurd h2 ne24
      · rcases hv with hv | hv
        · rcases closure_pb hy with k | k
          · exact absurd (k.symm.trans hv) ne03
          · exact absurd (hv.symm.trans k) ne34
        · rw [hv, h]
  · exact ⟨⊤, trivial, fun y _ _ => by rw [sg_pc, sg_pc]⟩

abbrev M : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

def mulIso (r : ℚ) (h : r * r = 1) : M ≅ M where
  hom := ModuleCat.ofHom (LinearMap.mulLeft ℚ r)
  inv := ModuleCat.ofHom (LinearMap.mulLeft ℚ r)
  hom_inv_id := by
    refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    show r * (r * z) = z
    rw [← mul_assoc, h, one_mul]
  inv_hom_id := by
    refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    show r * (r * z) = z
    rw [← mul_assoc, h, one_mul]

def twistChart (E : Set Pt) (hE : E ∈ pieces.parts) :
    StalkChart (ConstantSections.system M Pt) (closure E) M where
  coord x _ := ConstantSections.stalkIso M x ≪≫ mulIso (sg E x) (sg_sq E x)
  locally := by
    intro U s x h hx
    change ConstantSections.sections M U at s
    obtain ⟨W, hw, f⟩ := s.property ⟨x, hx⟩
    obtain ⟨V, hv, g⟩ := sg_locally E hE x h
    refine ⟨W ⊓ V, ⟨hw, hv⟩, fun y k hy hm => ?_⟩
    show sg E y * (ConstantSections.value M y
          (nerveGerm (ConstantSections.system M Pt) U y hy s)) =
        sg E x * (ConstantSections.value M x
          (nerveGerm (ConstantSections.system M Pt) U x hx s))
    rw [ConstantSections.value_germ, ConstantSections.value_germ, g y k hm.2, f ⟨y, hy⟩ hm.1]
  realized := by
    intro m x h
    obtain ⟨V, hv, g⟩ := sg_locally E hE x h
    refine ⟨V, hv, ConstantSections.const M V (sg E x * (show ℚ from m)), fun y k hy => ?_⟩
    show sg E y * (ConstantSections.value M y
          (nerveGerm (ConstantSections.system M Pt) V y hy
            (ConstantSections.const M V (sg E x * (show ℚ from m))))) = m
    rw [ConstantSections.value_germ]
    show sg E y * (sg E x * (show ℚ from m)) = m
    rw [g y k hy, ← mul_assoc, sg_sq, one_mul]

theorem overlap_single (a b : ↥pieces.parts) (hab : a ≠ b) (x y : Pt)
    (ha : x ∈ closure a.val) (hb : x ∈ closure b.val)
    (ka : y ∈ closure a.val) (kb : y ∈ closure b.val) : x = y := by
  have hv : ∀ v : ↥pieces.parts, v = va ∨ v = vb ∨ v = vc := by
    intro v
    have h := v.2
    simp only [pieces, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h))
  have hAB : ∀ z, z ∈ closure pa → z ∈ closure pb → z = p0 := by
    intro z h k
    rcases closure_pb k with k | k
    · exact k
    · rcases closure_pa h with h | h | h
      · exact h
      · exact absurd (h.symm.trans k) ne14
      · exact absurd (h.symm.trans k) ne24
  have hAC : ∀ z, z ∈ closure pa → z ∈ closure pc → z = p2 := by
    intro z h k
    rcases closure_pc k with k | k | k
    · exact k
    · rcases closure_pa h with h | h | h
      · exact absurd (h.symm.trans k) ne03
      · exact absurd (h.symm.trans k) ne13
      · exact absurd (h.symm.trans k) ne23
    · rcases closure_pa h with h | h | h
      · exact absurd (h.symm.trans k) ne04
      · exact absurd (h.symm.trans k) ne14
      · exact absurd (h.symm.trans k) ne24
  have hBC : ∀ z, z ∈ closure pb → z ∈ closure pc → z = p4 := by
    intro z h k
    rcases closure_pb h with h | h
    · rcases closure_pc k with k | k | k
      · exact absurd (h.symm.trans k) ne02
      · exact absurd (h.symm.trans k) ne03
      · exact absurd (h.symm.trans k) ne04
    · exact h
  rcases hv a with rfl | rfl | rfl <;> rcases hv b with rfl | rfl | rfl <;>
    first
      | exact absurd rfl hab
      | exact (hAB x ha hb).trans (hAB y ka kb).symm
      | exact (hAB x hb ha).trans (hAB y kb ka).symm
      | exact (hAC x ha hb).trans (hAC y ka kb).symm
      | exact (hAC x hb ha).trans (hAC y kb ka).symm
      | exact (hBC x ha hb).trans (hBC y ka kb).symm
      | exact (hBC x hb ha).trans (hBC y kb ka).symm

def B : AdaptedPartition ℚ Pt where
  coeff := ConstantSections.constantSheaf M Pt
  base := pieces
  model _ := M
  chart a := twistChart a.val a.2
  descent := by
    intro a b x y ha hb ka kb
    by_cases h : a = b
    · subst h
      exact (Iso.symm_self_id _).trans (Iso.symm_self_id _).symm
    · obtain rfl := overlap_single a b h x y ha hb ka kb
      rfl

def A : AdaptedPartition ℚ Pt := constantAdaptation ℚ Pt M

def points : Pieces Pt where
  parts := Finset.univ.image fun x : Pt => ({x} : Set Pt)
  pairwiseDisjoint := by
    intro E hE F hF hne
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hF
    rw [Set.disjoint_singleton]
    exact fun h => hne (by rw [h])
  covers x := ⟨{x}, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, rfl⟩

theorem A_le (T : Pieces Pt) : A.base ≤ T := fun F _ =>
  ⟨Set.univ, Finset.mem_singleton_self _, Set.subset_univ F⟩

theorem B_le_points : B.base ≤ points := by
  intro F hF
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hF
  obtain ⟨E, hE, hx⟩ := pieces.covers x
  exact ⟨E, hE, Set.singleton_subset_iff.mpr hx⟩

theorem key_eq {P : Pieces Pt} (h : B.base ≤ P) (v : ↥P.parts) (a : ↥pieces.parts)
    (x : Pt) (hx : x ∈ v.val) (hxa : x ∈ a.val) : B.key ⟨P, h⟩ v = a := by
  apply Subtype.ext
  by_contra ne
  exact Set.disjoint_left.mp (pieces.pairwiseDisjoint (B.key ⟨P, h⟩ v).2 a.2 ne)
    (Pieces.subset_coarseOf h v hx) hxa

/-- On the closure of a single point the sign of the containing piece is constant. -/
theorem sg_on_point (p : Pt) (E : Set Pt) (hE : E ∈ pieces.parts) (hp : p ∈ E)
    (x : Pt) (hx : x ∈ closure ({p} : Set Pt)) : sg E x = sg E p := by
  simp only [pieces, Finset.mem_insert, Finset.mem_singleton] at hE
  rcases hE with rfl | rfl | rfl
  · rw [sg_pa, sg_pa]
  · have hc : IsClosed ({p} : Set Pt) := by
      rw [isClosed_iff_pt]
      rcases hp with h | h
      · refine ⟨fun k => ?_, fun k => ?_⟩
        · exact absurd (h.symm.trans (Set.mem_singleton_iff.mp k).symm) ne01
        · exact absurd (h.symm.trans (Set.mem_singleton_iff.mp k).symm) ne03
      · refine ⟨fun k => ?_, fun k => ?_⟩
        · exact absurd ((Set.mem_singleton_iff.mp k).trans h) ne14
        · exact absurd ((Set.mem_singleton_iff.mp k).trans h) ne34
    rw [hc.closure_eq] at hx
    rw [Set.mem_singleton_iff.mp hx]
  · rw [sg_pc, sg_pc]

theorem comparable : A.Comparable B rfl := by
  refine ⟨points, A_le _, B_le_points, fun v hv => ?_⟩
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp v.2
  have hpv : p ∈ v.val := hp ▸ rfl
  let a : ↥pieces.parts := B.key ⟨points, B_le_points⟩ v
  have hpa : p ∈ a.val := Pieces.subset_coarseOf B_le_points v hpv
  refine ⟨mulIso (sg a.val p) (sg_sq _ _), fun x hx => ?_⟩
  have hx' : x ∈ closure ({p} : Set Pt) := by rw [hp]; exact hx
  have e := sg_on_point p a.val a.2 hpa x hx'
  refine Iso.ext (ModuleCat.hom_ext (LinearMap.ext fun z => ?_))
  show sg a.val p * ConstantSections.value M x z = sg a.val x * ConstantSections.value M x z
  rw [e]

theorem change_apply (a b : ↥pieces.parts) (h : (closure a.val ∩ closure b.val).Nonempty)
    (x : Pt) (ha : x ∈ closure a.val) (hb : x ∈ closure b.val) (z : ℚ) :
    (show ℚ from (B.change a b h).hom.hom z) = sg b.val x * (sg a.val x * z) := by
  rw [show B.change a b h = (((B.chart a).coord x ha).symm ≪≫ (B.chart b).coord x hb) from
    B.change_at a b x ha hb]
  show sg b.val x * ConstantSections.value M x
      ((ConstantSections.stalkIso M x).inv.hom (sg a.val x * z)) = _
  have k : ConstantSections.value M x ((ConstantSections.stalkIso M x).inv.hom (sg a.val x * z))
      = (show M from sg a.val x * z) :=
    ConcreteCategory.congr_hom (ConstantSections.stalkIso M x).inv_hom_id
      (show M from sg a.val x * z)
  rw [k]

theorem pullSign_single {I J : Type} [LinearOrder I] [LinearOrder J] (g : I → J) (v : I) :
    pullSign g {v} = 1 := by
  have h : inversions g {v} = 0 := by
    unfold inversions
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ hxy ⟨h, _⟩
    rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_singleton] at hxy
    rw [hxy.1, hxy.2] at h
    exact lt_irrefl _ h
  rw [pullSign, h, pow_zero]

theorem transportMin_single {P : Pieces Pt} {n : ℕ} (S : nerveFaces P n) (v : ↥P.parts)
    (h : S.val = {v}) : transportMin S = v := by
  have m := transportMin_mem S
  rw [h, Finset.mem_singleton] at m
  exact m

theorem change_congr (a a' b b' : ↥pieces.parts)
    (h : (closure a.val ∩ closure b.val).Nonempty) (z : ℚ) (ea : a = a') (eb : b = b')
    (x : Pt) (ha : x ∈ closure a'.val) (hb : x ∈ closure b'.val) :
    (show ℚ from (B.change a b h).hom.hom z) = sg b'.val x * (sg a'.val x * z) := by
  subst ea eb
  exact change_apply a b h x ha hb z

/-- Sum the coefficients of the vertex chains through `φ`. -/
def aug {P : Pieces Pt} {F : NerveTransport ℚ P} (φ : ∀ w, F.fiber w →ₗ[ℚ] ℚ) :
    transportGroup ℚ F 0 →ₗ[ℚ] ℚ :=
  DirectSum.toModule ℚ (nerveFaces P 0) ℚ (fun S => φ (transportMin S))

theorem aug_edge {P : Pieces Pt} {F : NerveTransport ℚ P} (φ : ∀ w, F.fiber w →ₗ[ℚ] ℚ)
    (w w' : ↥P.parts) (e : w' = w) (h : (closure w.val ∩ closure w'.val).Nonempty)
    (z : F.fiber w) : φ w' (transportEdge ℚ F w w' h z) = φ w z := by
  subst e
  rw [transportEdge_refl]

theorem vertex_injOn {P Q : Pieces Pt} (a : NerveArrow P Q) (S : nerveFaces P 0) :
    Set.InjOn a.vertex S.val := by
  intro x hx y hy _
  exact Finset.card_le_one.mp (le_of_eq S.2.1) x hx y hy

theorem min_imageFace {P Q : Pieces Pt} (a : NerveArrow P Q) (S : nerveFaces P 0)
    (h : Set.InjOn a.vertex S.val) :
    transportMin (a.imageFace S h) = a.vertex (transportMin S) := by
  letI := nerveOrder Q
  have m := transportMin_mem (a.imageFace S h)
  change _ ∈ a.imageSet S at m
  unfold NerveArrow.imageSet at m
  simp only [Finset.mem_image] at m
  obtain ⟨u, hu, e⟩ := m
  rw [← e, Finset.card_le_one.mp (le_of_eq S.2.1) u hu _ (transportMin_mem S)]

theorem push_vertex {P Q : Pieces Pt} {a : NerveArrow P Q} {F : NerveTransport ℚ P}
    {G : NerveTransport ℚ Q} (u : TransportMap a F G) (S : nerveFaces P 0)
    (x : F.fiber (transportMin S)) :
    (transportChainMap ℚ u).f 0
        (DirectSum.lof ℚ (nerveFaces P 0)
          (fun T : nerveFaces P 0 => ↥(F.fiber (transportMin T))) S x) =
      DirectSum.lof ℚ (nerveFaces Q 0)
        (fun T : nerveFaces Q 0 => ↥(G.fiber (transportMin T)))
        (a.imageFace S (vertex_injOn a S))
        (transportPushCoefficient ℚ u S (vertex_injOn a S) x) := by
  letI := nerveOrder P
  letI := nerveOrder Q
  have hs : pullSign a.vertex S.val = 1 := by
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp S.2.1
    rw [hv]
    exact pullSign_single a.vertex v
  rw [transportChainMap_f_zero]
  show transportPush ℚ u 0 (DirectSum.lof ℚ (nerveFaces P 0)
      (fun T : nerveFaces P 0 => ↥(F.fiber (transportMin T))) S x) = _
  unfold transportPush
  rw [DirectSum.toModule_lof, dif_pos (vertex_injOn a S), hs, Int.cast_one, one_smul,
    LinearMap.comp_apply]

theorem aug_push {P Q : Pieces Pt} {a : NerveArrow P Q} {F : NerveTransport ℚ P}
    {G : NerveTransport ℚ Q} (u : TransportMap a F G) (φ : ∀ w, G.fiber w →ₗ[ℚ] ℚ)
    (S : nerveFaces P 0) (x : F.fiber (transportMin S)) :
    aug φ (DirectSum.lof ℚ (nerveFaces Q 0)
        (fun T : nerveFaces Q 0 => ↥(G.fiber (transportMin T)))
        (a.imageFace S (vertex_injOn a S))
        (transportPushCoefficient ℚ u S (vertex_injOn a S) x)) =
      φ (a.vertex (transportMin S)) ((u.app (transportMin S)).hom x) := by
  unfold aug
  rw [DirectSum.toModule_lof]
  exact aug_edge φ _ _ (min_imageFace a S _) _ _

theorem identify_const (a b : ↥A.base.parts) (z : ℚ) :
    (show ℚ from (A.identify a b).hom z) = z := by
  have e : a = b := by
    have ha := Finset.mem_singleton.mp a.2
    have hb := Finset.mem_singleton.mp b.2
    exact Subtype.ext (ha.trans hb.symm)
  subst e
  rw [A.identify_eq (rfl : a = a)]
  rfl

theorem identify_B (a b : ↥B.base.parts) (e : a = b) (z : ℚ) :
    (show ℚ from (B.identify a b).hom z) = z := by
  subst e
  rw [B.identify_eq (rfl : a = a)]
  rfl

theorem eq_va (w : ↥pieces.parts) (h1 : p1 ∈ w.val) : w = va := by
  have h := w.2
  simp only [pieces, Finset.mem_insert, Finset.mem_singleton] at h
  refine Subtype.ext ?_
  rcases h with k | k | k
  · exact k
  · rw [k] at h1
    rcases h1 with j | j
    · exact absurd j.symm ne01
    · exact absurd j ne14
  · rw [k] at h1
    exact absurd h1 ne13

set_option maxHeartbeats 1600000 in
theorem no_change (c : ChangeTrivialization ℚ A B)
    (T : AdaptedPartition.CommonRefinements ℚ A B)
    (hT : ∀ v : ↥T.val.parts, v.val.Nonempty → IsIso ((c.map T).app v)) : False := by
  let T0 : AdaptedPartition.CommonRefinements ℚ A B := ⟨B.base, A_le _, le_rfl⟩
  let f : ↥pieces.parts → ℚ := fun w => ((c.map T0).app w).hom (1 : ℚ)
  have hkey : ∀ (w : ↥pieces.parts) (x : Pt), x ∈ w.val → B.key ⟨pieces, le_rfl⟩ w = w :=
    fun w x hx => key_eq le_rfl w w x hx hx
  have nat : ∀ (v w : ↥pieces.parts) (x : Pt), x ∈ closure v.val → x ∈ closure w.val →
      (∃ y, y ∈ v.val) → (∃ y, y ∈ w.val) → f w = sg w.val x * (sg v.val x * f v) := by
    intro v w x hv hw ⟨y, hy⟩ ⟨y', hy'⟩
    have n := (c.map T0).naturality v w ⟨x, hv, hw⟩ ⟨x, hv, hw⟩
    have n1 := ConcreteCategory.congr_hom n (1 : ℚ)
    have eA : ((A.transport (AdaptedPartition.toLeft ℚ A B T0)).edge v w ⟨x, hv, hw⟩)
        = Iso.refl M :=
      constantAdaptation_edge M (AdaptedPartition.toLeft ℚ A B T0) v w _
    rw [eA] at n1
    have e := change_congr (B.key ⟨pieces, le_rfl⟩ v) v (B.key ⟨pieces, le_rfl⟩ w) w
      (by
        have h : (closure v.val ∩ closure w.val).Nonempty := ⟨x, hv, hw⟩
        rw [hkey v y hy, hkey w y' hy']
        exact h)
      (f v) (hkey v y hy) (hkey w y' hy') x hv hw
    exact n1.trans e
  have ab := nat va vb p0 p0_mem_closure_pa (subset_closure (Or.inl rfl))
    ⟨p1, Or.inl rfl⟩ ⟨p0, Or.inl rfl⟩
  have bc := nat vb vc p4 (subset_closure (Or.inr rfl)) p4_mem_closure_pc
    ⟨p0, Or.inl rfl⟩ ⟨p3, rfl⟩
  have ac := nat va vc p2 (subset_closure (Or.inr rfl)) p2_mem_closure_pc
    ⟨p1, Or.inl rfl⟩ ⟨p3, rfl⟩
  change f vb = sg pb p0 * (sg pa p0 * f va) at ab
  change f vc = sg pc p4 * (sg pb p4 * f vb) at bc
  change f vc = sg pc p2 * (sg pa p2 * f va) at ac
  rw [sg_pb0, sg_pa] at ab
  rw [sg_pc, sg_pb4] at bc
  rw [sg_pc, sg_pa] at ac
  have fa : f va = 0 := by linarith
  obtain ⟨E, hE, h1⟩ := T.val.covers p1
  let v : ↥T.val.parts := ⟨E, hE⟩
  have h : T0 ≤ T := T.property.2
  have hle : T0.val ≤ T.val := h
  let S : nerveFaces T.val 0 := ⟨{v}, Finset.card_singleton _, p1, fun F hF => by
    rw [Finset.mem_singleton.mp hF]; exact subset_closure h1⟩
  have hS : transportMin S = v := transportMin_single S v rfl
  have co := c.coherent h
  have co1 := congrArg (fun φ => φ.f 0) co
  simp only [HomologicalComplex.comp_f] at co1
  have co2 := ConcreteCategory.congr_hom co1
    ((1 : ℚ) • DirectSum.lof ℚ (nerveFaces T.val 0)
      (fun U : nerveFaces T.val 0 =>
        ↥((A.transport (AdaptedPartition.toLeft ℚ A B T)).fiber (transportMin U))) S (1 : ℚ))
  let φ : ∀ w : ↥B.base.parts,
      (B.transport (AdaptedPartition.toRight ℚ A B T0)).fiber w →ₗ[ℚ] ℚ :=
    fun _ => (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
  -- left path: down to the coarsest level, then across
  have L : aug φ ((transportChainMap ℚ (c.map T0)).f 0
      ((transportChainMap ℚ (A.step ((AdaptedPartition.toLeft ℚ A B).mono h))).f 0
        ((1 : ℚ) • DirectSum.lof ℚ (nerveFaces T.val 0)
          (fun U : nerveFaces T.val 0 =>
            ↥((A.transport (AdaptedPartition.toLeft ℚ A B T)).fiber (transportMin U)))
          S (1 : ℚ)))) = f va := by
    rw [one_smul]
    refine (congrArg (fun y => aug φ ((transportChainMap ℚ (c.map T0)).f 0 y))
      (push_vertex (A.step ((AdaptedPartition.toLeft ℚ A B).mono h)) S (1 : ℚ))).trans ?_
    have q := push_vertex (c.map T0)
      ((NerveArrow.refine hle).imageFace S (vertex_injOn _ S))
      (transportPushCoefficient ℚ (A.step ((AdaptedPartition.toLeft ℚ A B).mono h)) S
        (vertex_injOn _ S) (1 : ℚ))
    refine (congrArg (aug φ) q).trans ?_
    refine (aug_push (c.map T0) φ _ _).trans ?_
    have m : transportMin ((NerveArrow.refine hle).imageFace S (vertex_injOn _ S)) = va := by
      rw [min_imageFace, hS]
      exact eq_va _ (Pieces.subset_coarseOf hle v h1)
    have y1 : ∀ z : ℚ, (show ℚ from transportPushCoefficient ℚ
        (A.step ((AdaptedPartition.toLeft ℚ A B).mono h)) S (vertex_injOn _ S) z) = z := by
      intro z
      unfold transportPushCoefficient
      rw [LinearMap.comp_apply]
      have e : ∀ (v w : ↥T0.val.parts) (k : (closure v.val ∩ closure w.val).Nonempty) (t : ℚ),
          (show ℚ from transportEdge ℚ (A.transport (AdaptedPartition.toLeft ℚ A B T0)) v w k t)
            = t := by
        intro v w k t
        unfold transportEdge
        rw [show (A.transport (AdaptedPartition.toLeft ℚ A B T0)).edge v w k = Iso.refl M from
          constantAdaptation_edge M (AdaptedPartition.toLeft ℚ A B T0) v w _]
        rfl
      exact (e _ _ _ _).trans (identify_const _ _ z)
    have g : ∀ (w : ↥pieces.parts) (z : ℚ), w = va → z = 1 →
        (show ℚ from ((c.map T0).app w).hom z) = f va := by
      rintro w z rfl rfl
      rfl
    exact g _ _ m (y1 1)
  -- right path: across at the fine level, then down
  have Rr : aug φ ((transportChainMap ℚ (B.step ((AdaptedPartition.toRight ℚ A B).mono h))).f
        0
      ((transportChainMap ℚ (c.map T)).f 0
        ((1 : ℚ) • DirectSum.lof ℚ (nerveFaces T.val 0)
          (fun U : nerveFaces T.val 0 =>
            ↥((A.transport (AdaptedPartition.toLeft ℚ A B T)).fiber (transportMin U)))
          S (1 : ℚ)))) = (show ℚ from ((c.map T).app v).hom (1 : ℚ)) := by
    rw [one_smul]
    refine (congrArg (fun y => aug φ
        ((transportChainMap ℚ (B.step ((AdaptedPartition.toRight ℚ A B).mono h))).f 0 y))
      (push_vertex (c.map T) S (1 : ℚ))).trans ?_
    have q := push_vertex (B.step ((AdaptedPartition.toRight ℚ A B).mono h))
      ((NerveArrow.identity T.val).imageFace S (vertex_injOn _ S))
      (transportPushCoefficient ℚ (c.map T) S (vertex_injOn _ S) (1 : ℚ))
    refine (congrArg (aug φ) q).trans ?_
    refine (aug_push (B.step ((AdaptedPartition.toRight ℚ A B).mono h)) φ _ _).trans ?_
    have m : transportMin ((NerveArrow.identity T.val).imageFace S (vertex_injOn _ S)) = v := by
      rw [min_imageFace, hS]
      rfl
    have y1 : (show ℚ from transportPushCoefficient ℚ (c.map T) S (vertex_injOn _ S) (1 : ℚ))
        = (show ℚ from ((c.map T).app v).hom (1 : ℚ)) := by
      unfold transportPushCoefficient
      rw [LinearMap.comp_apply]
      have e : ∀ (a b : ↥T.val.parts) (k : (closure a.val ∩ closure b.val).Nonempty) (t : ℚ),
          a = b → (show ℚ from transportEdge ℚ
            (B.transport (AdaptedPartition.toRight ℚ A B T)) a b k t) = t := by
        rintro a b k t rfl
        exact transportEdge_refl ℚ (B.transport (AdaptedPartition.toRight ℚ A B T)) a k t
      have g : ∀ w : ↥T.val.parts, w = v →
          (show ℚ from ((c.map T).app w).hom (1 : ℚ))
            = (show ℚ from ((c.map T).app v).hom (1 : ℚ)) := by
        rintro w rfl
        rfl
      refine (e _ _ _ _ ?_).trans (g _ hS)
      exact (min_imageFace (NerveArrow.identity T.val) S _).symm
    have g : ∀ (w : ↥T.val.parts) (z : ℚ), w = v →
        (show ℚ from ((B.step ((AdaptedPartition.toRight ℚ A B).mono h)).app w).hom z) = z := by
      rintro w z rfl
      exact identify_B _ _ (B.key_refine ((AdaptedPartition.toRight ℚ A B).mono h) v ⟨p1, h1⟩) z
    exact (g _ _ m).trans y1
  have z : f va = (show ℚ from ((c.map T).app v).hom (1 : ℚ)) :=
    L.symm.trans ((congrArg (aug φ) co2).trans Rr)
  have nz : (show ℚ from ((c.map T).app v).hom (1 : ℚ)) ≠ 0 := by
    intro h0
    have iso := hT v ⟨p1, h1⟩
    have k := ConcreteCategory.congr_hom (IsIso.hom_inv_id ((c.map T).app v)) (1 : ℚ)
    have h0' : ((c.map T).app v).hom (1 : ℚ) = 0 := h0
    change (inv ((c.map T).app v)).hom (((c.map T).app v).hom (1 : ℚ)) = (1 : ℚ) at k
    rw [h0', map_zero] at k
    exact zero_ne_one (α := ℚ) k
  exact nz (z.symm.trans fa)

theorem not_changeTrivialization : ¬ ChangeTrivializationExistenceStatement ℚ Pt := by
  intro H
  obtain ⟨c, T, hT⟩ := H A B rfl comparable
  exact no_change c T hT

theorem not_steenrodAndComparison : ¬ SteenrodAndComparison := fun h =>
  not_changeTrivialization (h.1.2.1.2.2.2.2.2.1 Pt)

#print axioms not_steenrodAndComparison

end ImplicitAtlas.Full.SA.ChangeTrivializationCounterexample
