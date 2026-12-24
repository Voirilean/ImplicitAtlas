import ImplicitAtlas.Specs.Full.HA.CompactCechComparison
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedHyperSpectral.Filtered
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedHyperSpectral.Lists

/-!
# Refinements of compact Čech total complexes, and their homotopies

The total complex of a cover is filtered by the internal degree.  A refinement is a filtered
chain map, refinements compose, and any two refinement maps between the same covers are
homotopic by a homotopy preserving the filtration.
-/

open CategoryTheory ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.CompactCech
open scoped Classical

noncomputable section
namespace ImplicitAtlas.Full.HA.CompactCech.HyperSS

variable {R X : Type} [CommRing R] [TopologicalSpace X]

/-! ## Restrictions -/

/-- Restriction of a section of internal degree `i`. -/
abbrev rs (F : KComplex R X) (U V : KSet X) (h : V.1 ⊆ U.1) (i : ℤ) :
    (F.obj U).X i →ₗ[R] (F.obj V).X i :=
  ((F.res U V h).f i).hom

theorem rs_rs (F : KComplex R X) (U V W : KSet X) (h : V.1 ⊆ U.1) (h' : W.1 ⊆ V.1) (i : ℤ)
    (z : (F.obj U).X i) : rs F V W h' i (rs F U V h i z) = rs F U W (h'.trans h) i z := by
  have := congrArg (fun φ => (φ.f i).hom z) (F.res_comp U V W h h')
  exact this

theorem rs_id (F : KComplex R X) (U : KSet X) (h : U.1 ⊆ U.1) (i : ℤ) (z : (F.obj U).X i) :
    rs F U U h i z = z := by
  have := congrArg (fun φ => (φ.f i).hom z) (F.res_id U)
  exact this

theorem rs_d (F : KComplex R X) (U V : KSet X) (h : V.1 ⊆ U.1) (i j : ℤ) (z : (F.obj U).X i) :
    ((F.obj V).d i j).hom (rs F U V h i z) = rs F U V h j (((F.obj U).d i j).hom z) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((F.res U V h).comm i j)) z

variable [CompactSpace X] [T2Space X] {n m k : ℕ}

theorem under_overlap (C : CompactCover X n) (U : KSet X) (S : Finset (Fin n)) :
    U.1 ⊆ (C.overlap S).1 ↔ ∀ a ∈ S, U.1 ⊆ (C.piece a).1 :=
  ⟨fun h a ha _ hx => h hx a ha, fun h _ hx a ha => h a ha hx⟩

/-! ## Changing the internal degree -/

/-- Transport of a column along an equality of internal degrees. -/
def castL (C : CompactCover X n) (F : KComplex R X) (p : ℕ) {i j : ℤ} (e : i = j) :
    CechColumn C F p i →ₗ[R] CechColumn C F p j := by
  subst e
  exact LinearMap.id

theorem castL_self (C : CompactCover X n) (F : KComplex R X) (p : ℕ) {i : ℤ} (e : i = i)
    (x : CechColumn C F p i) : castL C F p e x = x := rfl

theorem castL_apply (C : CompactCover X n) (F : KComplex R X) (p : ℕ) {i j : ℤ} (e : i = j)
    (x : CechColumn C F p i) : castL C F p e x = cast (congrArg (CechColumn C F p) e) x := by
  subst e
  rfl

theorem castL_castL (C : CompactCover X n) (F : KComplex R X) (p : ℕ) {i j l : ℤ} (e : i = j)
    (e' : j = l) (x : CechColumn C F p i) :
    castL C F p e' (castL C F p e x) = castL C F p (e.trans e') x := by
  subst e e'
  rfl

/-- The internal differential on a column, without sign. -/
def dcol (C : CompactCover X n) (F : KComplex R X) (p : ℕ) (i j : ℤ) :
    CechColumn C F p i →ₗ[R] CechColumn C F p j :=
  LinearMap.pi fun S => ((F.obj (C.overlap S.1)).d i j).hom.comp (LinearMap.proj S)

theorem castL_dcol (C : CompactCover X n) (F : KComplex R X) (p : ℕ) {i j l : ℤ} (e : j = l)
    (x : CechColumn C F p i) : castL C F p e (dcol C F p i j x) = dcol C F p i l x := by
  subst e
  rfl

theorem dcol_castL (C : CompactCover X n) (F : KComplex R X) (p : ℕ) {i j l : ℤ} (e : i = j)
    (x : CechColumn C F p i) : dcol C F p j l (castL C F p e x) = dcol C F p i l x := by
  subst e
  rfl

theorem horiz_castL (C : CompactCover X n) (F : KComplex R X) (p : ℕ) {i j : ℤ} (e : i = j)
    (x : CechColumn C F p i) :
    cechHorizontal C F p j (castL C F p e x) = castL C F (p + 1) e (cechHorizontal C F p i x) := by
  subst e
  rfl

theorem cechD_succ' (C : CompactCover X n) (F : KComplex R X) (q : ℤ) (x : CechGraded C F q)
    (p : ℕ) :
    cechD C F q x (p + 1) =
      castL C F (p + 1) (show q - (p : ℤ) = q + 1 - ((p + 1 : ℕ) : ℤ) by omega)
        (cechHorizontal C F p (q - (p : ℤ)) (x p)) +
      ((-1 : R) ^ (p + 1)) • dcol C F (p + 1) (q - ((p + 1 : ℕ) : ℤ))
        (q + 1 - ((p + 1 : ℕ) : ℤ)) (x (p + 1)) := by
  rw [cechD_succ, castL_apply]
  rfl

theorem cechD_zero' (C : CompactCover X n) (F : KComplex R X) (q : ℤ) (x : CechGraded C F q) :
    cechD C F q x 0 = dcol C F 0 (q - ((0 : ℕ) : ℤ)) (q + 1 - ((0 : ℕ) : ℤ)) (x 0) := by
  funext T
  exact cechD_zero C F q x T

/-! ## Natural families of column maps -/

/-- Apply a family of linear maps on every simplex. -/
def natmap (C : CompactCover X n) (F G : KComplex R X) (p : ℕ) (i j : ℤ)
    (φ : ∀ U : KSet X, (F.obj U).X i →ₗ[R] (G.obj U).X j) :
    CechColumn C F p i →ₗ[R] CechColumn C G p j :=
  LinearMap.pi fun S => (φ (C.overlap S.1)).comp (LinearMap.proj S)

theorem horiz_natmap (C : CompactCover X n) (F G : KComplex R X) (p : ℕ) (i j : ℤ)
    (φ : ∀ U : KSet X, (F.obj U).X i →ₗ[R] (G.obj U).X j)
    (hφ : ∀ (U V : KSet X) (h : V.1 ⊆ U.1) (z : (F.obj U).X i),
      φ V (rs F U V h i z) = rs G U V h j (φ U z))
    (y : CechColumn C F p i) :
    cechHorizontal C G p j (natmap C F G p i j φ y) =
      natmap C F G (p + 1) i j φ (cechHorizontal C F p i y) := by
  funext T
  show _ = φ (C.overlap T.1) (cechHorizontal C F p i y T)
  rw [cechHorizontal_apply', cechHorizontal_apply', map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul]
  congr 1
  exact (hφ _ _ _ _).symm

theorem refine_natmap (C : CompactCover X n) (D : CompactCover X m) (f : Fin m → Fin n)
    (hf : C.Refines D f) (F G : KComplex R X) (p : ℕ) (i j : ℤ)
    (φ : ∀ U : KSet X, (F.obj U).X i →ₗ[R] (G.obj U).X j)
    (hφ : ∀ (U V : KSet X) (h : V.1 ⊆ U.1) (z : (F.obj U).X i),
      φ V (rs F U V h i z) = rs G U V h j (φ U z))
    (y : CechColumn C F p i) :
    refineCol C D f hf G p j (natmap C F G p i j φ y) =
      natmap D F G p i j φ (refineCol C D f hf F p i y) := by
  funext T
  show _ = φ (D.overlap T.1) (refineCol C D f hf F p i y T)
  rw [refineCol_apply, refineCol_apply]
  by_cases e : (T.1.image f).card = p + 1
  · rw [dif_pos e, dif_pos e, map_smul]
    congr 1
    exact (hφ _ _ _ _).symm
  · rw [dif_neg e, dif_neg e, map_zero]

/-! ## Values of a cochain on tuples of indices -/

/-- The value of a column on a list of indices, restricted to `U`, with the sign of the list. -/
def aval (C : CompactCover X n) (F : KComplex R X) (p : ℕ) (i : ℤ) (x : CechColumn C F p i)
    (U : KSet X) (l : List (Fin n)) : (F.obj U).X i :=
  if h : l.toFinset.card = p + 1 ∧ l.length = p + 1 ∧ U.1 ⊆ (C.overlap l.toFinset).1 then
    (lsign l : R) • rs F (C.overlap l.toFinset) U h.2.2 i (x ⟨l.toFinset, h.1⟩)
  else 0

theorem aval_of (C : CompactCover X n) (F : KComplex R X) {p : ℕ} {i : ℤ}
    (x : CechColumn C F p i) (U : KSet X) (l : List (Fin n))
    (S : {S : Finset (Fin n) // S.card = p + 1}) (hS : l.toFinset = S.1) (hl : l.length = p + 1)
    (hU : U.1 ⊆ (C.overlap S.1).1) :
    aval C F p i x U l = (lsign l : R) • rs F (C.overlap S.1) U hU i (x S) := by
  obtain ⟨S, hc⟩ := S
  subst hS
  rw [aval, dif_pos ⟨hc, hl, hU⟩]

theorem aval_zero (C : CompactCover X n) (F : KComplex R X) {p : ℕ} {i : ℤ}
    (x : CechColumn C F p i) (U : KSet X) (l : List (Fin n))
    (h : ¬ (l.toFinset.card = p + 1 ∧ l.length = p + 1)) : aval C F p i x U l = 0 := by
  rw [aval, dif_neg]
  exact fun h' => h ⟨h'.1, h'.2.1⟩

theorem aval_add (C : CompactCover X n) (F : KComplex R X) {p : ℕ} {i : ℤ}
    (x y : CechColumn C F p i) (U : KSet X) (l : List (Fin n)) :
    aval C F p i (x + y) U l = aval C F p i x U l + aval C F p i y U l := by
  unfold aval
  split_ifs with h
  · rw [Pi.add_apply, map_add, smul_add]
  · rw [add_zero]

theorem aval_smul (C : CompactCover X n) (F : KComplex R X) {p : ℕ} {i : ℤ} (c : R)
    (x : CechColumn C F p i) (U : KSet X) (l : List (Fin n)) :
    aval C F p i (c • x) U l = c • aval C F p i x U l := by
  unfold aval
  split_ifs with h
  · rw [Pi.smul_apply, map_smul, smul_comm]
  · rw [smul_zero]

theorem aval_rs (C : CompactCover X n) (F : KComplex R X) {p : ℕ} {i : ℤ}
    (x : CechColumn C F p i) (U V : KSet X) (h : V.1 ⊆ U.1) (l : List (Fin n))
    (hU : ∀ a ∈ l, U.1 ⊆ (C.piece a).1) :
    rs F U V h i (aval C F p i x U l) = aval C F p i x V l := by
  have hU' : U.1 ⊆ (C.overlap l.toFinset).1 :=
    (under_overlap C U _).2 fun a ha => hU a (List.mem_toFinset.1 ha)
  by_cases hc : l.toFinset.card = p + 1 ∧ l.length = p + 1
  · rw [aval_of C F x U l ⟨_, hc.1⟩ rfl hc.2 hU',
      aval_of C F x V l ⟨_, hc.1⟩ rfl hc.2 (h.trans hU'), map_smul, rs_rs]
  · rw [aval_zero C F x U l hc, aval_zero C F x V l hc, map_zero]

theorem aval_d (C : CompactCover X n) (F : KComplex R X) {p : ℕ} {i j : ℤ}
    (x : CechColumn C F p i) (U : KSet X) (l : List (Fin n)) :
    ((F.obj U).d i j).hom (aval C F p i x U l) = aval C F p j (dcol C F p i j x) U l := by
  unfold aval
  split_ifs with h
  · rw [map_smul, rs_d]
    rfl
  · rw [map_zero]

theorem under_image (C : CompactCover X n) (D : CompactCover X m) (f : Fin m → Fin n)
    (hf : C.Refines D f) (l : List (Fin m)) (T : Finset (Fin m)) (hl : ∀ j ∈ l, j ∈ T) :
    ∀ a ∈ l.map f, (D.overlap T).1 ⊆ (C.piece a).1 := by
  intro a ha
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
  exact fun x hx => hf j (hx j (hl j hj))

theorem refineSign_sorted (f : Fin m → Fin n) (l : List (Fin m)) (h : l.Pairwise (· < ·)) :
    refineSign R f l.toFinset = lsign (l.map f) := by
  rw [RefineSignAux.refineSign_eq]
  induction l with
  | nil => simp [RefineSignAux.invSum, lsign]
  | cons a t ih =>
    rw [List.pairwise_cons] at h
    have ha : a ∉ t.toFinset := fun hh => lt_irrefl a (h.1 a (List.mem_toFinset.1 hh))
    have ht : t.Nodup := h.2.imp ne_of_lt
    rw [List.toFinset_cons, RefineSignAux.invSum_insert f ha, pow_add, pow_add, ih h.2]
    have h1 : ∑ x ∈ t.toFinset, RefineSignAux.inv1 f x a = 0 :=
      Finset.sum_eq_zero fun x hx => by
        have := h.1 x (List.mem_toFinset.1 hx)
        simp [RefineSignAux.inv1, not_lt_of_gt this]
    have h2 : (-1 : R) ^ (∑ y ∈ t.toFinset, RefineSignAux.inv1 f a y) =
        ((t.map f).map (fun c => (eps (f a) c : R))).prod := by
      rw [← Finset.prod_pow_eq_pow_sum, List.prod_toFinset _ ht, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun y hy => ?_)
      have := h.1 y hy
      by_cases hf : f y < f a <;> simp [RefineSignAux.inv1, eps, this, hf]
    rw [h1, h2, pow_zero, mul_one, List.map_cons, lsign]
    ring

theorem refineCol_eq_aval (C : CompactCover X n) (D : CompactCover X m) (f : Fin m → Fin n)
    (hf : C.Refines D f) (F : KComplex R X) (p : ℕ) (i : ℤ) (x : CechColumn C F p i)
    (T : {T : Finset (Fin m) // T.card = p + 1}) :
    refineCol C D f hf F p i x T = aval C F p i x (D.overlap T.1) ((T.1.sort (· ≤ ·)).map f) := by
  have hS : ((T.1.sort (· ≤ ·)).map f).toFinset = T.1.image f := by
    ext b
    simp
  have hl : ((T.1.sort (· ≤ ·)).map f).length = p + 1 := by simp [T.2]
  have hsign : refineSign R f T.1 = lsign ((T.1.sort (· ≤ ·)).map f) := by
    rw [← refineSign_sorted f _ (Finset.sort_sorted_lt T.1), Finset.sort_toFinset]
  rw [refineCol_apply]
  split_ifs with e
  · rw [aval_of C F x _ _ ⟨T.1.image f, e⟩ hS hl (C.refinement_subset D f hf T.1), hsign]
  · rw [aval_zero]
    rw [hS]
    exact fun h => e h.1

/-- The Čech differential of a column as an alternating sum over the faces of a simplex. -/
theorem horiz_eq_bd (D : CompactCover X m) (F : KComplex R X) (p : ℕ) (i : ℤ)
    (y : CechColumn D F p i) (T : {T : Finset (Fin m) // T.card = p + 1 + 1})
    (w : List (Fin m) → (F.obj (D.overlap T.1)).X i)
    (hw : ∀ t : List (Fin m), t.Sublist (T.1.sort (· ≤ ·)) → ∀ (h : t.toFinset.card = p + 1)
      (hsub : t.toFinset ⊆ T.1),
      rs F (D.overlap t.toFinset) (D.overlap T.1) (D.overlap_antitone hsub) i
        (y ⟨t.toFinset, h⟩) = w t)
    (hw0 : ∀ t : List (Fin m), t.Sublist (T.1.sort (· ≤ ·)) → t.length ≠ p + 1 → w t = 0) :
    cechHorizontal D F p i y T = bd (T.1.sort (· ≤ ·)) w := by
  let φ : Finset (Fin m) → (F.obj (D.overlap T.1)).X i := fun S =>
    if h : S.card = p + 1 ∧ S ⊆ T.1 then
      rs F (D.overlap S) (D.overlap T.1) (D.overlap_antitone h.2) i (y ⟨S, h.1⟩)
    else 0
  have hs : (T.1.sort (· ≤ ·)).Pairwise (· < ·) := Finset.sort_sorted_lt T.1
  have hsT : (T.1.sort (· ≤ ·)).toFinset = T.1 := Finset.sort_toFinset _ _
  have h1 : cechHorizontal D F p i y T =
      ∑ a ∈ T.1, ((-1 : R) ^ (T.1.filter (fun b => b < a)).card) • φ (T.1.erase a) := by
    rw [cechHorizontal_apply', ← Finset.sum_coe_sort T.1
      (fun a => ((-1 : R) ^ (T.1.filter (fun b => b < a)).card) • φ (T.1.erase a))]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : (T.1.erase a.1).card = p + 1 ∧ T.1.erase a.1 ⊆ T.1 :=
      ⟨by rw [Finset.card_erase_of_mem a.2, T.2]; rfl, Finset.erase_subset _ _⟩
    simp only [φ, dif_pos this]
    rfl
  have h2 := sum_sorted (R := R) (T.1.sort (· ≤ ·)) hs φ
  rw [hsT] at h2
  rw [h1, h2]
  refine bd_congr fun t ht => ?_
  have ht' : t.Pairwise (· < ·) := hs.sublist ht
  have hsub : t.toFinset ⊆ T.1 := fun a ha => by
    rw [← hsT]
    exact List.mem_toFinset.2 (ht.subset (List.mem_toFinset.1 ha))
  have hc : t.toFinset.card = t.length := List.toFinset_card_of_nodup (ht'.imp ne_of_lt)
  by_cases h : t.length = p + 1
  · have hcard : t.toFinset.card = p + 1 := hc.trans h
    simp only [φ, dif_pos (And.intro hcard hsub)]
    exact hw t ht hcard hsub
  · have : ¬ (t.toFinset.card = p + 1 ∧ t.toFinset ⊆ T.1) := fun h' => h (hc.symm.trans h'.1)
    simp only [φ, dif_neg this]
    exact (hw0 t ht h).symm

theorem aval_horiz (C : CompactCover X n) (F : KComplex R X) (p : ℕ) (i : ℤ)
    (x : CechColumn C F p i) (U : KSet X) (l : List (Fin n)) (hl : l.length = p + 2)
    (hU : ∀ a ∈ l, U.1 ⊆ (C.piece a).1) :
    aval C F (p + 1) i (cechHorizontal C F p i x) U l = bd l (aval C F p i x U) := by
  let D : CompactCover X (l.length + n) :=
    { piece := Fin.append (fun k => C.piece (l.get k)) C.piece
      cover := fun y => by
        obtain ⟨j, hj⟩ := C.cover y
        exact ⟨Fin.natAdd _ j, by rw [Fin.append_right]; exact hj⟩ }
  let f : Fin (l.length + n) → Fin n := Fin.append l.get id
  have hf : C.Refines D f := by
    intro j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [D, f, Fin.append_left]
      exact Set.Subset.refl _
    · simp only [D, f, Fin.append_right, id]
      exact Set.Subset.refl _
  let s : List (Fin (l.length + n)) := (List.finRange l.length).map (Fin.castAdd n)
  have hs : s.Pairwise (· < ·) :=
    List.Pairwise.map _ (fun a b h => h) (List.pairwise_lt_finRange _)
  have hsm : s.map f = l := by
    rw [List.map_map]
    conv_rhs => rw [← List.finRange_map_get l]
    refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp, f, Fin.append_left]
  have hT0 : s.toFinset.card = p + 1 + 1 := by
    rw [List.toFinset_card_of_nodup (hs.imp ne_of_lt)]
    simp [s, hl]
  have hsort : s.toFinset.sort (· ≤ ·) = s := sort_toFinset_of_sorted hs
  have hUU : U.1 ⊆ (D.overlap s.toFinset).1 := by
    intro y hy j hj
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hj)
    simp only [D, Fin.append_left]
    exact hU _ (by simp) hy
  have hpieces0 : ∀ a ∈ l, (D.overlap s.toFinset).1 ⊆ (C.piece a).1 := by
    intro a ha
    rw [← hsm] at ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    exact fun y hy => hf j (hy j (List.mem_toFinset.2 hj))
  have key : aval C F (p + 1) i (cechHorizontal C F p i x) (D.overlap s.toFinset) l =
      bd l (aval C F p i x (D.overlap s.toFinset)) := by
    have h1 := refineCol_eq_aval C D f hf F (p + 1) i (cechHorizontal C F p i x) ⟨s.toFinset, hT0⟩
    rw [← cechHorizontal_refineCol] at h1
    simp only [hsort, hsm] at h1
    rw [← h1]
    have h2 := horiz_eq_bd D F p i (refineCol C D f hf F p i x) ⟨s.toFinset, hT0⟩
      (fun t => aval C F p i x (D.overlap s.toFinset) (t.map f)) (by
        intro t ht h hsub
        simp only [hsort] at ht
        rw [refineCol_eq_aval]
        simp only [sort_toFinset_of_sorted (hs.sublist ht)]
        refine aval_rs C F x _ _ _ _ (under_image C D f hf t t.toFinset (fun j hj => ?_))
        exact List.mem_toFinset.2 hj) (by
        intro t _ ht
        refine aval_zero C F x _ _ (fun h => ht ?_)
        simpa using h.2)
    rw [h2]
    simp only [hsort]
    have h3 := bd_map f s (aval C F p i x (D.overlap s.toFinset))
    exact h3.symm.trans (congrArg (fun l' => bd l' (aval C F p i x (D.overlap s.toFinset))) hsm)
  have := congrArg (rs F (D.overlap s.toFinset) U hUU i) key
  rw [aval_rs C F _ _ U hUU l hpieces0] at this
  have hb : rs F (D.overlap s.toFinset) U hUU i (bd l (aval C F p i x (D.overlap s.toFinset))) =
      bd l (fun t => rs F (D.overlap s.toFinset) U hUU i
        (aval C F p i x (D.overlap s.toFinset) t)) :=
    bd_hom (rs F (D.overlap s.toFinset) U hUU i).toAddMonoidHom l _
  rw [this, hb]
  refine bd_congr fun t ht => ?_
  exact aval_rs C F x _ U hUU t (fun a ha => hpieces0 a (ht.subset ha))

theorem aval_refineCol (C : CompactCover X n) (D : CompactCover X m) (f : Fin m → Fin n)
    (hf : C.Refines D f) (F : KComplex R X) (p : ℕ) (i : ℤ) (x : CechColumn C F p i)
    (U : KSet X) (w : List (Fin m)) (hU : ∀ j ∈ w, U.1 ⊆ (D.piece j).1) :
    aval D F p i (refineCol C D f hf F p i x) U w = aval C F p i x U (w.map f) := by
  have hUm : U.1 ⊆ (C.overlap (w.map f).toFinset).1 := by
    refine (under_overlap C U _).2 fun a ha => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
    exact (hU j hj).trans (hf j)
  by_cases hc : w.toFinset.card = p + 1 ∧ w.length = p + 1
  swap
  · rw [aval_zero D F _ U w hc, aval_zero]
    rintro ⟨h1, h2⟩
    have hwl : w.length = p + 1 := by simpa using h2
    have hn : (w.map f).Nodup := nodup_of_card (h1.trans h2.symm)
    exact hc ⟨(List.toFinset_card_of_nodup hn.of_map).trans hwl, hwl⟩
  have hn : w.Nodup := nodup_of_card (hc.1.trans hc.2.symm)
  have hU' : U.1 ⊆ (D.overlap w.toFinset).1 :=
    (under_overlap D U _).2 fun a ha => hU a (List.mem_toFinset.1 ha)
  rw [aval_of D F _ U w ⟨w.toFinset, hc.1⟩ rfl hc.2 hU', refineCol_eq_aval,
    aval_rs C F x _ U hU' _ (under_image C D f hf _ _ (fun j hj => (Finset.mem_sort _).1 hj))]
  have hperm : (w.toFinset.sort (· ≤ ·)).Perm w :=
    (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hn).2 (by simp)
  by_cases hi : (w.map f).Nodup
  · have hinj : ∀ a ∈ w.toFinset.sort (· ≤ ·), ∀ b ∈ w.toFinset.sort (· ≤ ·),
        f a = f b → a = b := fun a ha b hb e =>
      List.inj_on_of_nodup_map hi (hperm.mem_iff.1 ha) (hperm.mem_iff.1 hb) e
    have hS : ((w.toFinset.sort (· ≤ ·)).map f).toFinset = (w.map f).toFinset :=
      List.toFinset_eq_of_perm _ _ (hperm.map f)
    have hcard : (w.map f).toFinset.card = p + 1 := by
      rw [List.toFinset_card_of_nodup hi]
      simpa using hc.2
    have hlen : ((w.toFinset.sort (· ≤ ·)).map f).length = p + 1 := by
      rw [List.length_map, hperm.length_eq]
      exact hc.2
    rw [aval_of C F x U _ ⟨(w.map f).toFinset, hcard⟩ hS hlen hUm,
      aval_of C F x U (w.map f) ⟨(w.map f).toFinset, hcard⟩ rfl (by simpa using hc.2) hUm,
      smul_smul]
    congr 1
    rw [lsign_map f w, lsign_map f (w.toFinset.sort (· ≤ ·)),
      lsign_sorted (Finset.sort_sorted_lt _), one_mul, kprod_perm f hperm hinj]
  · have hi' : ¬ ((w.toFinset.sort (· ≤ ·)).map f).Nodup :=
      fun h => hi ((hperm.map f).nodup_iff.1 h)
    rw [aval_zero C F x U _ (fun h => hi' (nodup_of_card (h.1.trans h.2.symm))),
      aval_zero C F x U _ (fun h => hi (nodup_of_card (h.1.trans h.2.symm))), smul_zero]

theorem refineCol_comp (C : CompactCover X n) (D : CompactCover X m) (E : CompactCover X k)
    (f : Fin m → Fin n) (g : Fin k → Fin m) (hf : C.Refines D f) (hg : D.Refines E g)
    (hfg : C.Refines E (f ∘ g)) (F : KComplex R X) (p : ℕ) (i : ℤ) (x : CechColumn C F p i) :
    refineCol D E g hg F p i (refineCol C D f hf F p i x) = refineCol C E (f ∘ g) hfg F p i x := by
  funext T
  rw [refineCol_eq_aval, refineCol_eq_aval, aval_refineCol, List.map_map]
  exact under_image D E g hg _ _ (fun j hj => (Finset.mem_sort _).1 hj)

theorem refineCol_id (C : CompactCover X n) (h : C.Refines C id) (F : KComplex R X) (p : ℕ)
    (i : ℤ) (x : CechColumn C F p i) : refineCol C C id h F p i x = x := by
  funext T
  rw [refineCol_eq_aval, List.map_id,
    aval_of C F x _ _ T (Finset.sort_toFinset _ _) (by simp [T.2]) (Set.Subset.refl _),
    lsign_sorted (Finset.sort_sorted_lt _), one_smul]
  exact rs_id F _ _ _ _

/-! ## The homotopy between two refinements -/

section Homotopy
variable (C : CompactCover X n) (D : CompactCover X m) (f g : Fin m → Fin n)
  (hf : C.Refines D f) (hg : C.Refines D g) (F : KComplex R X)

theorem prism_pieces (hf : C.Refines D f) (hg : C.Refines D g) (T : Finset (Fin m))
    (b : Fin n) (hb : ∃ a ∈ T.sort (· ≤ ·), b = f a ∨ b = g a) :
    (D.overlap T).1 ⊆ (C.piece b).1 := by
  obtain ⟨a, ha, rfl | rfl⟩ := hb
  · exact fun x hx => hf a (hx a ((Finset.mem_sort _).1 ha))
  · exact fun x hx => hg a (hx a ((Finset.mem_sort _).1 ha))

/-- The prism homotopy on one column. -/
def hcol (p : ℕ) (i : ℤ) : CechColumn C F (p + 1) i →ₗ[R] CechColumn D F p i where
  toFun x T := prism f g (T.1.sort (· ≤ ·)) (aval C F (p + 1) i x (D.overlap T.1))
  map_add' x y := by
    funext T
    rw [Pi.add_apply, ← prism_add]
    exact congrArg _ (funext fun l => aval_add C F x y _ l)
  map_smul' c x := by
    funext T
    rw [RingHom.id_apply, Pi.smul_apply]
    have h := prism_hom (DistribMulAction.toAddMonoidHom ((F.obj (D.overlap T.1)).X i) c) f g
      (T.1.sort (· ≤ ·)) (aval C F (p + 1) i x (D.overlap T.1))
    exact (congrArg _ (funext fun l => aval_smul C F c x _ l)).trans h.symm

theorem hcol_apply (p : ℕ) (i : ℤ) (x : CechColumn C F (p + 1) i)
    (T : {T : Finset (Fin m) // T.card = p + 1}) :
    hcol C D f g F p i x T =
      prism f g (T.1.sort (· ≤ ·)) (aval C F (p + 1) i x (D.overlap T.1)) := rfl

theorem hcol_castL (p : ℕ) {i j : ℤ} (e : i = j) (x : CechColumn C F (p + 1) i) :
    hcol C D f g F p j (castL C F (p + 1) e x) = castL D F p e (hcol C D f g F p i x) := by
  subst e
  rfl

theorem hcol_d (p : ℕ) (i j : ℤ) (x : CechColumn C F (p + 1) i) :
    dcol D F p i j (hcol C D f g F p i x) = hcol C D f g F p j (dcol C F (p + 1) i j x) := by
  funext T
  show ((F.obj (D.overlap T.1)).d i j).hom (prism f g _ (aval C F (p + 1) i x _)) =
    prism f g _ (aval C F (p + 1) j (dcol C F (p + 1) i j x) _)
  have h := prism_hom ((F.obj (D.overlap T.1)).d i j).hom.toAddMonoidHom f g
    (T.1.sort (· ≤ ·)) (aval C F (p + 1) i x (D.overlap T.1))
  exact h.trans (congrArg _ (funext fun l => aval_d C F x _ l))

include hf hg in
theorem hcol_horiz (q : ℕ) (i : ℤ) (y : CechColumn C F q i)
    (T : {T : Finset (Fin m) // T.card = q + 1}) :
    hcol C D f g F q i (cechHorizontal C F q i y) T =
      (refineCol C D g hg F q i y T - refineCol C D f hf F q i y T) -
        bd (T.1.sort (· ≤ ·)) (fun t => prism f g t (aval C F q i y (D.overlap T.1))) := by
  have h1 : hcol C D f g F q i (cechHorizontal C F q i y) T =
      prism f g (T.1.sort (· ≤ ·)) (fun l => bd l (aval C F q i y (D.overlap T.1))) := by
    rw [hcol_apply]
    refine prism_congr f g (fun s hs hm => ?_)
    refine aval_horiz C F q i y _ s (by simp [hs, T.2]) (fun a ha => ?_)
    exact prism_pieces C D f g hf hg T.1 a (hm a ha)
  rw [h1, refineCol_eq_aval, refineCol_eq_aval,
    ← prism_bd f g (T.1.sort (· ≤ ·)) (aval C F q i y (D.overlap T.1)), add_sub_cancel_right]

theorem horiz_hcol (hf : C.Refines D f) (hg : C.Refines D g) (p : ℕ) (i : ℤ)
    (y : CechColumn C F (p + 1) i) (T : {T : Finset (Fin m) // T.card = p + 1 + 1}) :
    cechHorizontal D F p i (hcol C D f g F p i y) T =
      bd (T.1.sort (· ≤ ·)) (fun t => prism f g t (aval C F (p + 1) i y (D.overlap T.1))) := by
  have hs : (T.1.sort (· ≤ ·)).Pairwise (· < ·) := Finset.sort_sorted_lt T.1
  refine horiz_eq_bd D F p i _ T _ (fun t ht h hsub => ?_) (fun t _ ht => ?_)
  · have ht' : t.toFinset.sort (· ≤ ·) = t := sort_toFinset_of_sorted (hs.sublist ht)
    rw [hcol_apply]
    simp only [ht']
    have h1 := prism_hom (rs F (D.overlap t.toFinset) (D.overlap T.1)
      (D.overlap_antitone hsub) i).toAddMonoidHom f g t
      (aval C F (p + 1) i y (D.overlap t.toFinset))
    refine h1.trans (prism_congr f g (fun s _ hm => ?_))
    refine aval_rs C F y _ _ _ s (fun a ha => ?_)
    refine prism_pieces C D f g hf hg t.toFinset a ?_
    simp only [ht']
    exact hm a ha
  · have h0 : ∀ l : List (Fin n), l.length = t.length + 1 →
        aval C F (p + 1) i y (D.overlap T.1) l = 0 := fun l hl =>
      aval_zero C F y _ _ (fun h => ht (by omega))
    rw [prism_congr f g (ψ := fun _ => (0 : (F.obj (D.overlap T.1)).X i))
      (fun s hs _ => h0 s hs)]
    have := prism_sub f g t (fun _ => (0 : (F.obj (D.overlap T.1)).X i)) (fun _ => 0)
    simpa using this

include hf hg in
theorem hcol_identity (p : ℕ) (i : ℤ) (y : CechColumn C F (p + 1) i) :
    cechHorizontal D F p i (hcol C D f g F p i y) +
        hcol C D f g F (p + 1) i (cechHorizontal C F (p + 1) i y) =
      refineCol C D g hg F (p + 1) i y - refineCol C D f hf F (p + 1) i y := by
  funext T
  rw [Pi.add_apply, Pi.sub_apply, horiz_hcol C D f g F hf hg,
    hcol_horiz C D f g hf hg F, add_sub_cancel]

include hf hg in
theorem hcol_identity0 (i : ℤ) (y : CechColumn C F 0 i) :
    hcol C D f g F 0 i (cechHorizontal C F 0 i y) =
      refineCol C D g hg F 0 i y - refineCol C D f hf F 0 i y := by
  funext T
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 T.2
  rw [Pi.sub_apply, hcol_horiz C D f g hf hg F]
  have : T.1.sort (· ≤ ·) = [a] := by rw [ha, Finset.sort_singleton]
  simp only [this, bd, prism, sub_self, sub_zero]

/-- The homotopy on the total complex. -/
def htot (a b : ℤ) : CechGraded C F a →ₗ[R] CechGraded D F b :=
  LinearMap.pi fun p =>
    if e : a - ((p + 1 : ℕ) : ℤ) = b - (p : ℤ) then
      (hcol C D f g F p (b - (p : ℤ))).comp ((castL C F (p + 1) e).comp
        (LinearMap.proj (R := R) (φ := fun q : ℕ => CechColumn C F q (a - (q : ℤ))) (p + 1)))
    else 0

theorem htot_apply (a b : ℤ) (h : b + 1 = a) (x : CechGraded C F a) (p : ℕ) :
    htot C D f g F a b x p = hcol C D f g F p (b - (p : ℤ))
      (castL C F (p + 1) (show a - ((p + 1 : ℕ) : ℤ) = b - (p : ℤ) by omega) (x (p + 1))) := by
  have e : a - ((p + 1 : ℕ) : ℤ) = b - (p : ℤ) := by omega
  show (if e : a - ((p + 1 : ℕ) : ℤ) = b - (p : ℤ) then
      (hcol C D f g F p (b - (p : ℤ))).comp ((castL C F (p + 1) e).comp
        (LinearMap.proj (R := R) (φ := fun q : ℕ => CechColumn C F q (a - (q : ℤ))) (p + 1)))
    else 0) x = _
  rw [dif_pos e]
  rfl

theorem htot_zero (a b : ℤ) (x : CechGraded C F a) (p : ℕ) (h : x (p + 1) = 0) :
    htot C D f g F a b x p = 0 := by
  show (if e : a - ((p + 1 : ℕ) : ℤ) = b - (p : ℤ) then
      (hcol C D f g F p (b - (p : ℤ))).comp ((castL C F (p + 1) e).comp
        (LinearMap.proj (R := R) (φ := fun q : ℕ => CechColumn C F q (a - (q : ℤ))) (p + 1)))
    else 0) x = _
  split_ifs
  · simp [h]
  · rfl

include hf hg in
theorem htot_identity (a : ℤ) (x : CechGraded C F (a + 1)) (p : ℕ) :
    refineCol C D g hg F p (a + 1 - (p : ℤ)) (x p) -
        refineCol C D f hf F p (a + 1 - (p : ℤ)) (x p) =
      cechD D F a (htot C D f g F (a + 1) a x) p +
        htot C D f g F (a + 1 + 1) (a + 1) (cechD C F (a + 1) x) p := by
  rw [htot_apply C D f g F (a + 1 + 1) (a + 1) rfl]
  cases p with
  | zero =>
    rw [cechD_zero', htot_apply C D f g F (a + 1) a rfl, cechD_succ',
      show ((-1 : R) ^ (0 + 1)) = -1 by norm_num, neg_one_smul]
    simp only [hcol_castL, dcol_castL, map_add, map_neg, castL_castL, castL_self, castL_dcol]
    rw [hcol_d, ← hcol_identity0 C D f g hf hg F]
    abel
  | succ q =>
    rw [cechD_succ', cechD_succ', htot_apply C D f g F (a + 1) a rfl,
      htot_apply C D f g F (a + 1) a rfl]
    simp only [hcol_castL, horiz_castL, dcol_castL, map_add, map_smul, castL_castL, castL_self,
      castL_dcol]
    rw [hcol_d, ← hcol_identity C D f g hf hg F q, pow_succ (-1 : R) (q + 1), mul_neg_one,
      neg_smul]
    abel

end Homotopy

/-! ## The filtered total complex of a cover -/

/-- Cochains whose components of internal degree `< s` vanish. -/
def cfil (C : CompactCover X n) (F : KComplex R X) (s m : ℤ) : Submodule R (CechGraded C F m) where
  carrier := {x | ∀ p : ℕ, m - (p : ℤ) < s → x p = 0}
  add_mem' hx hy p hp := by rw [Pi.add_apply, hx p hp, hy p hp, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c x hx p hp := by rw [Pi.smul_apply, hx p hp, smul_zero]

theorem cfil_d (C : CompactCover X n) (F : KComplex R X) (s a : ℤ) (x : CechGraded C F a)
    (hx : x ∈ cfil C F s a) : cechD C F a x ∈ cfil C F s (a + 1) := by
  intro p hp
  cases p with
  | zero =>
    rw [cechD_zero', hx 0 (by omega), map_zero]
  | succ p =>
    rw [cechD_succ', hx p (by omega), hx (p + 1) (by omega)]
    simp

/-- The total complex of a cover with the filtration by internal degree. -/
def coverFC (C : CompactCover X n) (F : KComplex R X) : FC R where
  K := compactTotal C F
  Fil s m := cfil C F s m
  anti m _ _ h _ hx p hp := hx p (by omega)
  d_mem s a b x hx := by
    by_cases e : a + 1 = b
    · subst e
      rw [cechTotal_d]
      exact cfil_d C F s a x hx
    · have : (compactTotal C F).d a b = 0 := (compactTotal C F).shape a b (by simpa using e)
      rw [this]
      exact zero_mem _

theorem coverFC_dd (C : CompactCover X n) (F : KComplex R X) (a : ℤ) (x : CechGraded C F a) :
    (coverFC C F).dd a (a + 1) x = cechD C F a x := by
  show ((compactTotal C F).d a (a + 1)).hom x = _
  rw [cechTotal_d]
  rfl

/-- A refinement as a filtered chain map. -/
def refMor (C : CompactCover X n) (D : CompactCover X m) (f : Fin m → Fin n)
    (hf : C.Refines D f) (F : KComplex R X) : FC.Mor (coverFC C F) (coverFC D F) where
  f := cechRefine C D f hf F
  fil s q x hx p hp := by
    have h0 : (x : CechGraded C F q) p = 0 := hx p hp
    show refineCol C D f hf F p (q - (p : ℤ)) ((x : CechGraded C F q) p) = 0
    rw [h0, map_zero]

theorem refMor_app (C : CompactCover X n) (D : CompactCover X m) (f : Fin m → Fin n)
    (hf : C.Refines D f) (F : KComplex R X) (q : ℤ) (x : CechGraded C F q) (p : ℕ) :
    ((refMor C D f hf F).app q x : CechGraded D F q) p =
      refineCol C D f hf F p (q - (p : ℤ)) (x p) := rfl

theorem refMor_comp (C : CompactCover X n) (D : CompactCover X m) (E : CompactCover X k)
    (f : Fin m → Fin n) (g : Fin k → Fin m) (hf : C.Refines D f) (hg : D.Refines E g)
    (hfg : C.Refines E (f ∘ g)) (F : KComplex R X) :
    (refMor C E (f ∘ g) hfg F).f = (refMor C D f hf F).f ≫ (refMor D E g hg F).f := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext p
  exact (refineCol_comp C D E f g hf hg hfg F p _ _).symm

theorem refMor_id (C : CompactCover X n) (h : C.Refines C id) (F : KComplex R X) :
    (refMor C C id h F).f = 𝟙 (compactTotal C F) := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext p
  exact refineCol_id C h F p _ _

/-- Two refinements between the same covers are filtered homotopic. -/
def refHtp (C : CompactCover X n) (D : CompactCover X m) (f g : Fin m → Fin n)
    (hf : C.Refines D f) (hg : C.Refines D g) (F : KComplex R X) :
    FC.Htp (refMor C D f hf F) (refMor C D g hg F) where
  h a b := htot C D f g F a b
  fil s a b x hx p hp := by
    by_cases e : a - ((p + 1 : ℕ) : ℤ) = b - (p : ℤ)
    · exact htot_zero C D f g F a b x p (hx (p + 1) (by omega))
    · show (if e : a - ((p + 1 : ℕ) : ℤ) = b - (p : ℤ) then
          (hcol C D f g F p (b - (p : ℤ))).comp ((castL C F (p + 1) e).comp
            (LinearMap.proj (R := R) (φ := fun q : ℕ => CechColumn C F q (a - (q : ℤ))) (p + 1)))
        else 0) x = 0
      rw [dif_neg e]
      rfl
  eq a b c hab hbc x := by
    subst hab
    subst hbc
    rw [coverFC_dd, coverFC_dd]
    funext p
    exact htot_identity C D f g hf hg F a x p

end ImplicitAtlas.Full.HA.CompactCech.HyperSS
end
