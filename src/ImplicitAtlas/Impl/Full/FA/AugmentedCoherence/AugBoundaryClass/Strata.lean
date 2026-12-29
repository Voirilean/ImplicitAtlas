/-
Preliminaries of the assembly of XT3_FLOER_AUG_SIGNED_BDRY_CLASS: transport along the
identifications with the shifted complexes, mapping cones on elements, and the codimension one
decompositions of a flow triple.
-/
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugBoundaryClass.Algebra
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.Main
import ImplicitAtlas.Impl.Full.FA.CofibrantExists.Props.Combinatorics
import ImplicitAtlas.Impl.Full.FA.FlowFactors.Basic
import ImplicitAtlas.Impl.Full.FA.FlowFactorsConcat.Witness
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Boundary.Basic

open CategoryTheory
open scoped DirectSum Classical TensorProduct

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

/-! ## Transport along the identifications with the shifted complexes -/

section Transport

variable {R : Type} [CommRing R]

theorem hom_cst {C D : HA.ComplexOf R} (α : C ⟶ D) {i j : ℤ} (h : i = j) (x : C.X i) :
    (α.f j).hom (SystemLift.cst C h x) = SystemLift.cst D h ((α.f i).hom x) := by
  subst h
  simp only [SystemLift.cst_rfl]

noncomputable def hat {K C : HA.ComplexOf R} {k : ℤ} (φ : K ≅ shiftCx k C) (n m : ℤ) (h : n - k = m) :
    K.X n →ₗ[R] C.X m :=
  (SystemLift.cst C h).comp (φ.hom.f n).hom

noncomputable def unhat {K C : HA.ComplexOf R} {k : ℤ} (φ : K ≅ shiftCx k C) (n m : ℤ) (h : n - k = m) :
    C.X m →ₗ[R] K.X n :=
  (φ.inv.f n).hom.comp (SystemLift.cst C h.symm)

variable {K C : HA.ComplexOf R} {k : ℤ} (φ : K ≅ shiftCx k C)

theorem hat_unhat (n m : ℤ) (h : n - k = m) (y : C.X m) : hat φ n m h (unhat φ n m h y) = y := by
  subst h
  simp only [hat, unhat, LinearMap.comp_apply, SystemLift.cst_rfl]
  exact congrArg (fun f => (f.f n).hom y) φ.inv_hom_id

theorem unhat_hat (n m : ℤ) (h : n - k = m) (x : K.X n) : unhat φ n m h (hat φ n m h x) = x := by
  subst h
  simp only [hat, unhat, LinearMap.comp_apply, SystemLift.cst_rfl]
  exact congrArg (fun f => (f.f n).hom x) φ.hom_inv_id

theorem hat_d (n m : ℤ) (h : n - k = m) (n' m' : ℤ) (h' : n' - k = m') (x : K.X n) :
    hat φ n' m' h' ((K.d n n').hom x) = (C.d m m').hom (hat φ n m h x) := by
  subst h h'
  simp only [hat, LinearMap.comp_apply, SystemLift.cst_rfl]
  exact (congrArg (fun f => f.hom x) (φ.hom.comm n n')).symm

theorem unhat_d (n m : ℤ) (h : n - k = m) (n' m' : ℤ) (h' : n' - k = m') (y : C.X m) :
    unhat φ n' m' h' ((C.d m m').hom y) = (K.d n n').hom (unhat φ n m h y) := by
  conv_lhs => rw [← hat_unhat φ n m h y]
  rw [← hat_d φ n m h n' m' h', unhat_hat]

variable {KB KR D E : HA.ComplexOf R}

theorem hat_arrow (bI : KB ≅ shiftCx k D) (rI : KR ≅ shiftCx k E) (a : KB ⟶ KR) (α : D ⟶ E)
    (hsq : bI.inv ≫ a ≫ rI.hom = AugmentedFlow.shiftMap α k) (n m : ℤ) (h : n - k = m) (x : KB.X n) :
    hat rI n m h ((a.f n).hom x) = (α.f m).hom (hat bI n m h x) := by
  have e : a ≫ rI.hom = bI.hom ≫ AugmentedFlow.shiftMap α k := by
    rw [← hsq, Iso.hom_inv_id_assoc]
  subst h
  simp only [hat, LinearMap.comp_apply, SystemLift.cst_rfl]
  exact congrArg (fun f => (f.f n).hom x) e

theorem unhat_arrow (bI : KB ≅ shiftCx k D) (rI : KR ≅ shiftCx k E) (a : KB ⟶ KR) (α : D ⟶ E)
    (hsq : bI.inv ≫ a ≫ rI.hom = AugmentedFlow.shiftMap α k) (n m : ℤ) (h : n - k = m) (y : D.X m) :
    (a.f n).hom (unhat bI n m h y) = unhat rI n m h ((α.f m).hom y) := by
  conv_rhs => rw [← hat_unhat bI n m h y]
  rw [← hat_arrow bI rI a α hsq, unhat_hat]

end Transport

/-! ## Mapping cones on elements -/

section Cone

variable {R : Type} [CommRing R] {A B : HA.ComplexOf R} (a : A ⟶ B)

open CochainComplex

theorem cone_d_inl_inr (k j : ℤ) (h : j + 1 = k) (b : A.X k) (r : B.X j) :
    ((mappingCone a).d j k).hom
        (((mappingCone.inl a).v k j (by omega)).hom b + ((mappingCone.inr a).f j).hom r) =
      ((mappingCone.inl a).v (k + 1) k (by omega)).hom (-((A.d k (k + 1)).hom b)) +
        ((mappingCone.inr a).f k).hom ((a.f k).hom b + (B.d j k).hom r) := by
  have e1 := congrArg (fun f => f.hom b) (mappingCone.inl_v_d a k j (k + 1) (by omega) (by omega))
  have e2 := congrArg (fun f => f.hom r) (mappingCone.inr_f_d a j k)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sub,
    LinearMap.sub_apply] at e1 e2
  rw [map_add, e1, e2, map_neg, map_add]
  abel

theorem cone_zero (m : ℤ) (u : A.X (m + 1)) (v : B.X m)
    (h : ((mappingCone.inl a).v (m + 1) m (by omega)).hom u + ((mappingCone.inr a).f m).hom v = 0) :
    u = 0 ∧ v = 0 := by
  constructor
  · have e := congrArg ((mappingCone.fst a).1.v m (m + 1) rfl).hom h
    have e1 := congrArg (fun f => f.hom u) (mappingCone.inl_v_fst_v a (m + 1) m rfl)
    have e2 := congrArg (fun f => f.hom v) (mappingCone.inr_f_fst_v a m (m + 1) rfl)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
      ModuleCat.hom_zero, LinearMap.zero_apply] at e1 e2
    rw [map_add, map_zero, e1, e2, add_zero] at e
    exact e
  · have e := congrArg ((mappingCone.snd a).v m m (add_zero m)).hom h
    have e1 := congrArg (fun f => f.hom u) (mappingCone.inl_v_snd_v a (m + 1) m (by omega))
    have e2 := congrArg (fun f => f.hom v) (mappingCone.inr_f_snd_v a m)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
      ModuleCat.hom_zero, LinearMap.zero_apply] at e1 e2
    rw [map_add, map_zero, e1, e2, zero_add] at e
    exact e

theorem cone_cycle (k : ℤ) (p : A.X (k + 1)) (x : B.X k)
    (hd : ((mappingCone a).d k (k + 1)).hom
      (((mappingCone.inl a).v (k + 1) k (by omega)).hom (-p) +
        ((mappingCone.inr a).f k).hom x) = 0) :
    (A.d (k + 1) (k + 1 + 1)).hom p = 0 ∧ (B.d k (k + 1)).hom x = (a.f (k + 1)).hom p := by
  rw [cone_d_inl_inr a (k + 1) k rfl (-p) x] at hd
  obtain ⟨h1, h2⟩ := cone_zero a (k + 1) _ _ hd
  constructor
  · simpa only [map_neg, neg_neg] using h1
  · rw [map_neg, neg_add_eq_sub, sub_eq_zero] at h2
    exact h2

end Cone

/-! ## The codimension one decompositions -/

section Factors

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {t : FlowTriple P}

theorem face_codim (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n) :
    (CofibrantExists.faceStratum k h0 hn).codim = 1 := by
  rw [FlowFactors.codim_impl]
  change (1 - 1) + (t.n - (t.n - 1)) = 1
  omega

theorem prod_codim (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q) :
    (CofibrantExists.prodStratum k q hl hr).codim = 1 := by
  rw [FlowFactors.codim_impl]
  change (2 - 1) + (t.n - (k.val + (t.n - k.val))) = 1
  have := k.isLt
  omega

theorem face_missing (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)
    (s : Fin ((CofibrantExists.faceStratum k h0 hn).ell + 1)) :
    ((CofibrantExists.faceStratum k h0 hn).j s).val ≠ k.val := by
  have e := FlowFactors.ProdFaceAux.insertVertex_j_val t k h0 hn
    (FlowFactors.top (t.omit k h0 hn)) s
  change ((CofibrantExists.faceStratum k h0 hn).j s).val =
    (if s.val < k.val then s.val else s.val + 1) at e
  rw [e]
  split_ifs <;> omega

theorem face_hit (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n) (v : ℕ) (hv : v ≤ t.n)
    (hne : v ≠ k.val) :
    ∃ s, ((CofibrantExists.faceStratum k h0 hn).j s).val = v := by
  have hell : (CofibrantExists.faceStratum k h0 hn).ell = t.n - 1 := rfl
  refine ⟨⟨if v < k.val then v else v - 1, by rw [hell]; split_ifs <;> omega⟩, ?_⟩
  have e := FlowFactors.ProdFaceAux.insertVertex_j_val t k h0 hn
    (FlowFactors.top (t.omit k h0 hn))
    ⟨if v < k.val then v else v - 1, by
      change (if v < k.val then v else v - 1) < t.n - 1 + 1
      split_ifs <;> omega⟩
  refine e.trans ?_
  change (if (if v < k.val then v else v - 1) < k.val then (if v < k.val then v else v - 1)
    else (if v < k.val then v else v - 1) + 1) = v
  split_ifs <;> omega

theorem face_inj (k k' : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n) (h0' : 0 < k'.val)
    (hn' : k'.val < t.n)
    (e : CofibrantExists.faceStratum k h0 hn = CofibrantExists.faceStratum k' h0' hn') :
    k = k' := by
  by_contra hne
  have hv : k'.val ≠ k.val := fun h => hne (Fin.ext h.symm)
  have transfer : ∀ u u' : FlowFactors t, u = u' → ∀ v : ℕ, (∃ s, (u.j s).val = v) →
      ∃ s, (u'.j s).val = v := by
    rintro u _ rfl v h
    exact h
  obtain ⟨s, hs⟩ := transfer _ _ e _ (face_hit k h0 hn k'.val (by omega) hv)
  exact face_missing k' h0' hn' s hs

open ImplicitAtlas.Full.FA.FlowFactors ImplicitAtlas.Full.FA.FlowFactors.ProdFaceAux
  ImplicitAtlas.Full.FA.CofibrantExists in
theorem prod_bp (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (h : 1 < (CofibrantExists.prodStratum k q hl hr).m + 1) :
    CofibrantExists.bp (CofibrantExists.prodStratum k q hl hr) ⟨1, h⟩ = (k, ⟨_, q⟩) := by
  have h1 := concatC_a_right t k q hl hr rfl rfl (FlowFactors.top (t.left k q hl))
    (FlowFactors.top (t.right k q hr)) ⟨1, show 1 < 3 by omega⟩ 0 rfl
  have h2 := concatC_label_right t k q hl hr rfl rfl (FlowFactors.top (t.left k q hl))
    (FlowFactors.top (t.right k q hr)) ⟨1, show 1 < 3 by omega⟩ 0 rfl
  have h3 : ((CofibrantExists.prodStratum k q hl hr).a ⟨1, show 1 < 3 by omega⟩).val = k.val := by
    refine h1.trans ?_
    rw [(FlowFactors.top (t.right k q hr)).a_first]
    rfl
  refine Prod.ext ?_ ?_
  · exact Fin.ext ((CofibrantExists.prodStratum_j k q hl hr _).trans h3)
  · exact h2.trans (((FlowFactors.top (t.right k q hr)).label_first).trans
      (t.right_p_total k q hr))

theorem prod_inj (k k' : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (q' : P.gen (Z.vertexAt t.σ k'))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (hl' : 0 < k'.val ∨ P.action _ t.p < P.action _ q')
    (hr' : k'.val < t.n ∨ P.action _ q' < P.action _ t.q)
    (e : CofibrantExists.prodStratum k q hl hr = CofibrantExists.prodStratum k' q' hl' hr') :
    ((k, ⟨_, q⟩) : Fin (t.n + 1) × P.total) = (k', ⟨_, q'⟩) := by
  have transfer : ∀ u u' : FlowFactors t, u = u' → ∀ (h : 1 < u.m + 1) (h' : 1 < u'.m + 1),
      CofibrantExists.bp u ⟨1, h⟩ = CofibrantExists.bp u' ⟨1, h'⟩ := by
    rintro u _ rfl h h'
    rfl
  have h1 : 1 < (CofibrantExists.prodStratum k q hl hr).m + 1 := by
    change 1 < 3
    omega
  have h2 : 1 < (CofibrantExists.prodStratum k' q' hl' hr').m + 1 := by
    change 1 < 3
    omega
  exact (prod_bp k q hl hr h1).symm.trans ((transfer _ _ e h1 h2).trans (prod_bp k' q' hl' hr' h2))

open ImplicitAtlas.Full.FA.FlowFactors ImplicitAtlas.Full.FA.FlowFactors.ProdFaceAux
  ImplicitAtlas.Full.FA.CofibrantExists in
theorem codim_one_cases (x : FlowFactors t) (hx : x.codim = 1) :
    (∃ (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n),
      x = CofibrantExists.faceStratum k h0 hn) ∨
    (∃ (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
      (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
      (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q),
      x = CofibrantExists.prodStratum k q hl hr) := by
  have eq_of : ∀ c : FlowFactors t, x ≤ c → c.codim = 1 → x = c := by
    intro c hle hc
    rcases lt_or_eq_of_le hle with h | h
    · have := FlowFactors.codim_strictAnti h
      omega
    · exact h
  have hell := FlowFactors.ell_le x
  rcases lt_or_eq_of_le hell with h | h
  · obtain ⟨k, hk⟩ : ∃ k : Fin (t.n + 1), ∀ s, x.j s ≠ k := by
      by_contra hall
      push_neg at hall
      have hsurj : Function.Surjective x.j := hall
      have := Fintype.card_le_of_surjective x.j hsurj
      simp at this
      omega
    have h0 : 0 < k.val := by
      rcases Nat.eq_zero_or_pos k.val with e | e
      · exact absurd (x.j_first.trans (Fin.ext e.symm)) (hk 0)
      · exact e
    have hn : k.val < t.n := by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ k.isLt) with e | e
      · exact e
      · exact absurd (x.j_last.trans (Fin.ext (by simp [e]))) (hk (Fin.last _))
    refine Or.inl ⟨k, h0, hn, eq_of _ ?_ (face_codim k h0 hn)⟩
    apply le_of_sets
    · intro s
      have hne := hk s
      obtain ⟨v, hv⟩ := Fin.exists_succAbove_eq hne
      have hv' : v.val < t.n := by
        have := v.isLt
        omega
      refine ⟨⟨v.val, by show v.val < t.n - 1 + 1; omega⟩, ?_⟩
      rw [← hv]
      rfl
    · intro i'
      have hm : (CofibrantExists.faceStratum k h0 hn).m = 1 := rfl
      have hi' := i'.isLt
      rcases Nat.eq_zero_or_pos i'.val with e | e
      · obtain rfl : i' = 0 := Fin.ext e
        exact ⟨0, (bp_zero x).trans (bp_zero _).symm⟩
      · obtain rfl : i' = Fin.last _ := Fin.ext (by simp; omega)
        exact ⟨Fin.last _, (bp_last x).trans (bp_last _).symm⟩
  · have hm : 1 < x.m := by
      have h1 := m_pos x
      have h2 := FlowFactors.codim_impl x
      omega
    let i1 : Fin (x.m + 1) := ⟨1, by omega⟩
    let k : Fin (t.n + 1) := x.j (x.a i1)
    let q : P.gen (Z.vertexAt t.σ k) := x.label i1
    have hl : 0 < k.val ∨ P.action _ t.p < P.action _ q := by
      rcases Nat.eq_zero_or_pos k.val with e | e
      · right
        have ha : x.a 0 = x.a i1 := by
          apply x.j_mono.injective
          rw [x.a_first, x.j_first]
          exact (Fin.ext e : k = 0).symm
        have := lact_lt x (i := 0) (i' := i1) (Fin.lt_def.mpr (by simp [i1])) ha
        have h0 : lact x 0 = P.action _ t.p :=
          congrArg (fun z : P.total => P.action z.1 z.2) x.label_first
        rw [h0] at this
        exact this
      · exact Or.inl e
    have hr : k.val < t.n ∨ P.action _ q < P.action _ t.q := by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ k.isLt) with e | e
      · exact Or.inl e
      · right
        have ha : x.a i1 = x.a (Fin.last x.m) := by
          apply x.j_mono.injective
          rw [x.a_last, x.j_last]
          exact Fin.ext (by simpa using e)
        have := lact_lt x (i := i1) (i' := Fin.last x.m)
          (Fin.lt_def.mpr (by simp [i1]; omega)) ha
        have h0 : lact x (Fin.last x.m) = P.action _ t.q :=
          congrArg (fun z : P.total => P.action z.1 z.2) x.label_last
        rw [h0] at this
        exact this
    refine Or.inr ⟨k, q, hl, hr, eq_of _ ?_ (prod_codim k q hl hr)⟩
    apply le_of_sets
    · intro s
      have hs : (x.j s).val < (CofibrantExists.prodStratum k q hl hr).ell + 1 := by
        show (x.j s).val < k.val + (t.n - k.val) + 1
        have := (x.j s).isLt
        have := k.isLt
        omega
      exact ⟨⟨(x.j s).val, hs⟩, Fin.ext (CofibrantExists.prodStratum_j k q hl hr _)⟩
    · intro i'
      have hm2 : (CofibrantExists.prodStratum k q hl hr).m = 2 := rfl
      have hi' := i'.isLt
      rcases Nat.eq_zero_or_pos i'.val with e | e
      · obtain rfl : i' = 0 := Fin.ext e
        exact ⟨0, (bp_zero x).trans (bp_zero _).symm⟩
      rcases lt_or_eq_of_le (show i'.val ≤ 2 by omega) with e' | e'
      · have e1 : i' = ⟨1, by omega⟩ := Fin.ext (by show i'.val = 1; omega)
        refine ⟨i1, ?_⟩
        rw [e1]
        exact (prod_bp k q hl hr _).symm
      · obtain rfl : i' = Fin.last _ := Fin.ext (by simp; omega)
        exact ⟨Fin.last _, (bp_last x).trans (bp_last _).symm⟩

theorem face_val (W : FModule TopCat.{0} P) {X : FlowTriple P} (d : FaceDatum t X) (hX : W.Supp X) :
    (faceStratum W d (FModule.Strata.top W X hX)).1 =
      CofibrantExists.faceStratum d.k d.h0 d.hn := by
  obtain ⟨k, h0, hn, rfl⟩ := d
  rfl

theorem prod_val (W : FModule TopCat.{0} P) {A B : FlowTriple P} (d : ProdDatum t A B)
    (hA : W.Supp A) (hB : W.Supp B) :
    (prodStratum W d (FModule.Strata.top W A hA) (FModule.Strata.top W B hB)).1 =
      CofibrantExists.prodStratum d.k d.q d.hl d.hr := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  rfl

end Factors

/-! ## The index set of the codimension one strata -/

section Index

variable (c : GeomContext) (t : FlowTriple c.P)

/-- The face and product terms of `t` whose factors are supported. -/
noncomputable def Good : ℕ ⊕ (ℕ × c.P.total) → Prop
  | .inl j => (0 < j ∧ j < t.n) ∧ c.F.X.Supp (SystemLift.omt t j)
  | .inr p => SystemLift.Valid t p.1 p.2 ∧ c.F.X.Supp (SystemLift.lft t p.1 p.2) ∧
      c.F.X.Supp (SystemLift.rgt t p.1 p.2)

/-- The codimension one stratum of a term. -/
noncomputable def strat : {i : ℕ ⊕ (ℕ × c.P.total) // Good c t i} → c.F.X.Strata t
  | ⟨.inl j, h⟩ =>
      faceStratum c.F.X (SystemLift.faceData h.1) (c.top (SystemLift.omt t j) h.2)
  | ⟨.inr p, h⟩ =>
      prodStratum c.F.X (SystemLift.prodData h.1) (c.top (SystemLift.lft t p.1 p.2) h.2.1)
        (c.top (SystemLift.rgt t p.1 p.2) h.2.2)

theorem strat_inl (j : ℕ) (h : Good c t (.inl j)) :
    (strat c t ⟨.inl j, h⟩).1 = CofibrantExists.faceStratum (SystemLift.faceData h.1).k
      (SystemLift.faceData h.1).h0 (SystemLift.faceData h.1).hn :=
  face_val c.F.X (SystemLift.faceData h.1) h.2

theorem strat_inr (p : ℕ × c.P.total) (h : Good c t (.inr p)) :
    (strat c t ⟨.inr p, h⟩).1 = CofibrantExists.prodStratum (SystemLift.prodData h.1).k
      (SystemLift.prodData h.1).q (SystemLift.prodData h.1).hl (SystemLift.prodData h.1).hr :=
  prod_val c.F.X (SystemLift.prodData h.1) h.2.1 h.2.2

theorem codim_strat (i : {i // Good c t i}) : (strat c t i).codim = 1 := by
  rcases i with ⟨(j | p), h⟩
  · change (strat c t ⟨.inl j, h⟩).1.codim = 1
    rw [strat_inl]
    exact face_codim _ _ _
  · change (strat c t ⟨.inr p, h⟩).1.codim = 1
    rw [strat_inr]
    exact prod_codim _ _ _ _

theorem strat_injective : Function.Injective (strat c t) := by
  have mixed : ∀ (j : ℕ) (h : Good c t (.inl j)) (p : ℕ × c.P.total) (h' : Good c t (.inr p)),
      strat c t ⟨.inl j, h⟩ ≠ strat c t ⟨.inr p, h'⟩ := by
    intro j h p h' e
    have e' := congrArg (fun s : c.F.X.Strata t => s.1) e
    simp only [strat_inl, strat_inr] at e'
    have e'' := congrArg (fun u : FlowFactors t => u.m) e'
    change (1 : ℕ) = 2 at e''
    omega
  rintro ⟨(j | p), h⟩ ⟨(j' | p'), h'⟩ e
  · have e' := congrArg (fun s : c.F.X.Strata t => s.1) e
    simp only [strat_inl] at e'
    have hj : j = j' := congrArg Fin.val (face_inj _ _ _ _ _ _ e')
    subst hj
    rfl
  · exact absurd e (mixed j h p' h')
  · exact absurd e.symm (mixed j' h' p h)
  · have e' := congrArg (fun s : c.F.X.Strata t => s.1) e
    simp only [strat_inr] at e'
    have e2 := prod_inj _ _ _ _ _ _ _ _ e'
    have hk : p.1 = p'.1 := congrArg (fun z => z.1.val) e2
    have hx : p.2 = p'.2 :=
      (SystemLift.genV_total h.1).symm.trans
        ((congrArg (fun z => z.2) e2).trans (SystemLift.genV_total h'.1))
    obtain rfl : p = p' := Prod.ext hk hx
    rfl

theorem strat_surj (s : c.F.X.Strata t) (hs : s.codim = 1) : ∃ i, strat c t i = s := by
  rcases codim_one_cases s.1 hs with ⟨k, h0, hn, e⟩ | ⟨k, q, hl, hr, e⟩
  · have key : ∀ u : FlowFactors t, u = CofibrantExists.faceStratum k h0 hn →
        (∀ i : Fin u.m, c.F.X.Supp (u.factor i)) → c.F.X.Supp (t.omit k h0 hn) := by
      rintro u rfl H
      have := H ⟨0, Nat.one_pos⟩
      rwa [CofibrantExists.faceStratum_factor] at this
    have hs' : c.F.X.Supp (SystemLift.omt t k.val) := by
      rw [SystemLift.omt_eq ⟨h0, hn⟩]
      exact key _ e s.2
    refine ⟨⟨.inl k.val, ⟨h0, hn⟩, hs'⟩, Subtype.ext ?_⟩
    change (strat c t ⟨.inl k.val, ⟨h0, hn⟩, hs'⟩).1 = s.1
    rw [strat_inl]
    exact e.symm
  · have key : ∀ u : FlowFactors t, u = CofibrantExists.prodStratum k q hl hr →
        (∀ i : Fin u.m, c.F.X.Supp (u.factor i)) →
        c.F.X.Supp (t.left k q hl) ∧ c.F.X.Supp (t.right k q hr) := by
      rintro u rfl H
      have H' := (FlowFactors.concat_forall_factor_iff t k q hl hr
        (FlowFactors.top (t.left k q hl)) (FlowFactors.top (t.right k q hr)) c.F.X.Supp).1 H
      have h1 := H'.1 ⟨0, Nat.one_pos⟩
      have h2 := H'.2 ⟨0, Nat.one_pos⟩
      rw [FlowFactors.top_factor] at h1 h2
      exact ⟨h1, h2⟩
    obtain ⟨hA, hB⟩ := key _ e s.2
    have hv : SystemLift.Valid t k.val ⟨_, q⟩ :=
      ⟨Nat.le_of_lt_succ k.isLt, (SystemLift.vx_of_lt t k.isLt).symm, hl, hr⟩
    have hq : SystemLift.genV hv = q :=
      eq_of_heq (Sigma.mk.inj_iff.1 (SystemLift.genV_total hv)).2
    have hA' : c.F.X.Supp (SystemLift.lft t k.val ⟨_, q⟩) := by
      rw [SystemLift.lft_eq hv]
      have aux : ∀ (g : c.P.gen (c.Z.vertexAt t.σ k))
          (h' : 0 < k.val ∨ c.P.action _ t.p < c.P.action _ g), g = q →
          c.F.X.Supp (t.left k g h') := by
        rintro g h' rfl
        exact hA
      exact aux _ _ hq
    have hB' : c.F.X.Supp (SystemLift.rgt t k.val ⟨_, q⟩) := by
      rw [SystemLift.rgt_eq hv]
      have aux : ∀ (g : c.P.gen (c.Z.vertexAt t.σ k))
          (h' : k.val < t.n ∨ c.P.action _ g < c.P.action _ t.q), g = q →
          c.F.X.Supp (t.right k g h') := by
        rintro g h' rfl
        exact hB
      exact aux _ _ hq
    refine ⟨⟨.inr (k.val, ⟨_, q⟩), hv, hA', hB'⟩, Subtype.ext ?_⟩
    change (strat c t ⟨.inr (k.val, ⟨_, q⟩), hv, hA', hB'⟩).1 = s.1
    rw [strat_inr]
    have aux : ∀ (g : c.P.gen (c.Z.vertexAt t.σ k))
        (h1 : 0 < k.val ∨ c.P.action _ t.p < c.P.action _ g)
        (h2 : k.val < t.n ∨ c.P.action _ g < c.P.action _ t.q), g = q →
        CofibrantExists.prodStratum k g h1 h2 = CofibrantExists.prodStratum k q hl hr := by
      rintro g h1 h2 rfl
      rfl
    exact (aux _ _ _ hq).trans e.symm

instance finite_good : Finite {i // Good c t i} :=
  Finite.of_injective (strat c t) (strat_injective c t)

end Index

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
end
