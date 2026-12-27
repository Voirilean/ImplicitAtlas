import ImplicitAtlas.Impl.Full.FA.SystemLift.Basic
import ImplicitAtlas.Impl.Full.FA.SystemLift.Tensor
import ImplicitAtlas.Impl.Full.FA.FlowFactorsConcat.Witness
import ImplicitAtlas.Impl.Full.FA.PosetOfStrata.Codimension

/-!
# The right hand side of (7.5.1) as an expression in an arbitrary family of chains

For an F-module `M` and a family `F t ∈ M(t)^{deg t}` this file defines the product and face terms
of `μ(F)`, proves the identities between them coming from the F-module axioms, shows that the sum
over the middle generators is finite, and that everything is natural in `M`.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA.SystemLift

open CategoryTheory MonoidalCategory FreeResolution
open scoped Classical

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {R : Type} [CommRing R]

/-! ### Elements of complexes -/

/-- The differential `K^n → K^{n+1}` as a linear map. -/
def dd1 (K : SuperComplex R) (n : ℤ) : K.X n →ₗ[R] K.X (n + 1) := (K.d n (n + 1)).hom

/-- Transport of elements along an equality of degrees. -/
def cst (K : SuperComplex R) {i j : ℤ} (h : i = j) : K.X i →ₗ[R] K.X j := ((K.XIsoOfEq h).hom).hom

@[simp] theorem cst_rfl (K : SuperComplex R) (i : ℤ) (v : K.X i) : cst K rfl v = v := by
  simp [cst, HomologicalComplex.XIsoOfEq]

theorem dd1_cst (K : SuperComplex R) {i j : ℤ} (h : i = j) (v : K.X i) :
    dd1 K j (cst K h v) = cst K (show i + 1 = j + 1 by rw [h]) (dd1 K i v) := by
  subst h
  rw [cst_rfl, cst_rfl]

theorem dd1_dd1 (K : SuperComplex R) (n : ℤ) (v : K.X n) : dd1 K (n + 1) (dd1 K n v) = 0 := by
  have h := K.d_comp_d n (n + 1) (n + 1 + 1)
  have := congrArg (fun f => f.hom v) h
  exact this

/-! ### Product and face maps on elements -/

variable (M : FModule (SuperComplex R) P)

theorem tensorElem_add_left (K L : SuperComplex R) (i j n : ℤ) (h : i + j = n) (x x' : K.X i)
    (y : L.X j) : tensorElem K L i j n h (x + x') y =
      tensorElem K L i j n h x y + tensorElem K L i j n h x' y := by
  unfold tensorElem; rw [TensorProduct.add_tmul, map_add]

theorem tensorElem_add_right (K L : SuperComplex R) (i j n : ℤ) (h : i + j = n) (x : K.X i)
    (y y' : L.X j) : tensorElem K L i j n h x (y + y') =
      tensorElem K L i j n h x y + tensorElem K L i j n h x y' := by
  unfold tensorElem; rw [TensorProduct.tmul_add, map_add]

theorem tensorElem_smul_left (K L : SuperComplex R) (i j n : ℤ) (h : i + j = n) (r : R)
    (x : K.X i) (y : L.X j) : tensorElem K L i j n h (r • x) y =
      r • tensorElem K L i j n h x y := by
  unfold tensorElem; rw [← TensorProduct.smul_tmul', map_smul]

theorem tensorElem_smul_right (K L : SuperComplex R) (i j n : ℤ) (h : i + j = n) (r : R)
    (x : K.X i) (y : L.X j) : tensorElem K L i j n h x (r • y) =
      r • tensorElem K L i j n h x y := by
  unfold tensorElem; rw [TensorProduct.tmul_smul, map_smul]

/-- `(a, b) ↦ d.prod(a ⊗ b)` in degree `n = i + j`. -/
def P2 {T A B : FlowTriple P} (d : ProdDatum T A B) (i j n : ℤ) (h : i + j = n) :
    (M.obj A).X i →ₗ[R] (M.obj B).X j →ₗ[R] (M.obj T).X n :=
  LinearMap.mk₂ R
    (fun a b => ((M.toFModuleData.prodMap d).f n).hom (tensorElem _ _ i j n h a b))
    (fun a a' b => by simp only [tensorElem_add_left, map_add])
    (fun r a b => by simp only [tensorElem_smul_left, map_smul])
    (fun a b b' => by simp only [tensorElem_add_right, map_add])
    (fun r a b => by simp only [tensorElem_smul_right, map_smul])

theorem P2_apply {T A B : FlowTriple P} (d : ProdDatum T A B) (i j n : ℤ) (h : i + j = n)
    (a : (M.obj A).X i) (b : (M.obj B).X j) :
    P2 M d i j n h a b =
      ((M.toFModuleData.prodMap d).f n).hom (tensorElem _ _ i j n h a b) := rfl

/-- The face map on elements. -/
def F1 {T X : FlowTriple P} (e : FaceDatum T X) (n : ℤ) : (M.obj X).X n →ₗ[R] (M.obj T).X n :=
  ((M.toFModuleData.faceMap e).f n).hom

theorem hom_d_apply {K L : SuperComplex R} (f : K ⟶ L) (n : ℤ) (v : K.X n) :
    dd1 L n ((f.f n).hom v) = (f.f (n + 1)).hom (dd1 K n v) := by
  have h := f.comm n (n + 1)
  exact congrArg (fun g => g.hom v) h

theorem dd1_P2 {T A B : FlowTriple P} (d : ProdDatum T A B) (i j n : ℤ) (h : i + j = n)
    (a : (M.obj A).X i) (b : (M.obj B).X j) (h1 : (i + 1) + j = n + 1)
    (h2 : i + (j + 1) = n + 1) :
    dd1 (M.obj T) n (P2 M d i j n h a b) =
      P2 M d (i + 1) j (n + 1) h1 (dd1 (M.obj A) i a) b +
        ((Int.negOnePow i : ℤˣ) : ℤ) • P2 M d i (j + 1) (n + 1) h2 a (dd1 (M.obj B) j b) := by
  rw [P2_apply, hom_d_apply]
  have e := d_tensorElem (M.obj A) (M.obj B) i j n h a b h1 h2
  change _ = _
  rw [show dd1 (M.obj A ⊗ M.obj B) n (tensorElem (M.obj A) (M.obj B) i j n h a b) =
    ((M.obj A ⊗ M.obj B).d n (n + 1)).hom (tensorElem (M.obj A) (M.obj B) i j n h a b) from rfl,
    e, map_add, map_zsmul]
  rfl

theorem dd1_F1 {T X : FlowTriple P} (e : FaceDatum T X) (n : ℤ) (v : (M.obj X).X n) :
    dd1 (M.obj T) n (F1 M e n v) = F1 M e (n + 1) (dd1 (M.obj X) n v) :=
  hom_d_apply _ _ _

theorem F1_cst {T X : FlowTriple P} (e : FaceDatum T X) {m n : ℤ} (h : m = n)
    (v : (M.obj X).X m) : F1 M e n (cst _ h v) = cst _ h (F1 M e m v) := by
  subst h
  rw [cst_rfl, cst_rfl]

theorem assoc_P2 {T T1 T2 A B D : FlowTriple P} (d1 : ProdDatum T1 A B) (d2 : ProdDatum T T1 D)
    (d3 : ProdDatum T2 B D) (d4 : ProdDatum T A T2) (i j l ij jl n : ℤ) (hij : i + j = ij)
    (hjl : j + l = jl) (h : ij + l = n) (h' : i + jl = n) (a : (M.obj A).X i)
    (b : (M.obj B).X j) (c : (M.obj D).X l) :
    P2 M d2 ij l n h (P2 M d1 i j ij hij a b) c =
      P2 M d4 i jl n h' a (P2 M d3 j l jl hjl b c) := by
  have key := congrArg (fun φ => (φ.f n).hom
    (tensorElem (M.obj A ⊗ M.obj B) (M.obj D) ij l n h
      (tensorElem (M.obj A) (M.obj B) i j ij hij a b) c))
    (M.assoc d1 d2 d3 d4)
  have e1 : ((M.toFModuleData.prodMap d1 ▷ M.obj D).f n).hom
      (tensorElem (M.obj A ⊗ M.obj B) (M.obj D) ij l n h
        (tensorElem (M.obj A) (M.obj B) i j ij hij a b) c) =
      tensorElem (M.obj T1) (M.obj D) ij l n h (P2 M d1 i j ij hij a b) c := by
    rw [← tensorHom_id, TwistedRelations.tensorElem_map]
    rfl
  have e2 : (((M.obj A) ◁ M.toFModuleData.prodMap d3).f n).hom
      (tensorElem (M.obj A) (M.obj B ⊗ M.obj D) i jl n h' a
        (tensorElem (M.obj B) (M.obj D) j l jl hjl b c)) =
      tensorElem (M.obj A) (M.obj T2) i jl n h' a (P2 M d3 j l jl hjl b c) := by
    rw [← id_tensorHom, TwistedRelations.tensorElem_map]
    rfl
  have lhs : ((M.toFModuleData.prodMap d1 ▷ M.obj D ≫ M.toFModuleData.prodMap d2).f n).hom
      (tensorElem (M.obj A ⊗ M.obj B) (M.obj D) ij l n h
        (tensorElem (M.obj A) (M.obj B) i j ij hij a b) c) =
      P2 M d2 ij l n h (P2 M d1 i j ij hij a b) c := by
    rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, e1]
    rfl
  have rhs : (((α_ (M.obj A) (M.obj B) (M.obj D)).hom ≫ M.obj A ◁ M.toFModuleData.prodMap d3 ≫
      M.toFModuleData.prodMap d4).f n).hom
      (tensorElem (M.obj A ⊗ M.obj B) (M.obj D) ij l n h
        (tensorElem (M.obj A) (M.obj B) i j ij hij a b) c) =
      P2 M d4 i jl n h' a (P2 M d3 j l jl hjl b c) := by
    rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, HomologicalComplex.comp_f,
      ModuleCat.comp_apply,
      assoc_tensorElem (M.obj A) (M.obj B) (M.obj D) i j l ij jl n hij hjl h h' a b c, e2]
    rfl
  exact lhs.symm.trans (key.trans rhs)

theorem face_left_P2 {T A B A' T' : FlowTriple P} (d : ProdDatum T A B) (e : FaceDatum A A')
    (d' : ProdDatum T' A' B) (e' : FaceDatum T T') (he : e'.k.val = e.k.val)
    (hd : d'.k.val + 1 = d.k.val) (i j n : ℤ) (h : i + j = n) (a : (M.obj A').X i)
    (b : (M.obj B).X j) :
    P2 M d i j n h (F1 M e i a) b = F1 M e' n (P2 M d' i j n h a b) := by
  have key := congrArg (fun φ => (φ.f n).hom (tensorElem (M.obj A') (M.obj B) i j n h a b))
    (M.prod_face_left d e d' e' he hd)
  have e1 : ((M.toFModuleData.faceMap e ▷ M.obj B).f n).hom
      (tensorElem (M.obj A') (M.obj B) i j n h a b) =
      tensorElem (M.obj A) (M.obj B) i j n h (F1 M e i a) b := by
    rw [← tensorHom_id, TwistedRelations.tensorElem_map]
    rfl
  have lhs : ((M.toFModuleData.faceMap e ▷ M.obj B ≫ M.toFModuleData.prodMap d).f n).hom
      (tensorElem (M.obj A') (M.obj B) i j n h a b) = P2 M d i j n h (F1 M e i a) b := by
    rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, e1]
    rfl
  have rhs : ((M.toFModuleData.prodMap d' ≫ M.toFModuleData.faceMap e').f n).hom
      (tensorElem (M.obj A') (M.obj B) i j n h a b) = F1 M e' n (P2 M d' i j n h a b) := by
    rw [HomologicalComplex.comp_f, ModuleCat.comp_apply]
    rfl
  exact lhs.symm.trans (key.trans rhs)

theorem face_right_P2 {T A B B' T' : FlowTriple P} (d : ProdDatum T A B) (e : FaceDatum B B')
    (d' : ProdDatum T' A B') (e' : FaceDatum T T') (h1 : d'.k.val = d.k.val)
    (h2 : e'.k.val = d.k.val + e.k.val) (i j n : ℤ) (h : i + j = n) (a : (M.obj A).X i)
    (b : (M.obj B').X j) :
    P2 M d i j n h a (F1 M e j b) = F1 M e' n (P2 M d' i j n h a b) := by
  have key := congrArg (fun φ => (φ.f n).hom (tensorElem (M.obj A) (M.obj B') i j n h a b))
    (M.prod_face_right d e d' e' h1 h2)
  have e1 : ((M.obj A ◁ M.toFModuleData.faceMap e).f n).hom
      (tensorElem (M.obj A) (M.obj B') i j n h a b) =
      tensorElem (M.obj A) (M.obj B) i j n h a (F1 M e j b) := by
    rw [← id_tensorHom, TwistedRelations.tensorElem_map]
    rfl
  have lhs : ((M.obj A ◁ M.toFModuleData.faceMap e ≫ M.toFModuleData.prodMap d).f n).hom
      (tensorElem (M.obj A) (M.obj B') i j n h a b) = P2 M d i j n h a (F1 M e j b) := by
    rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, e1]
    rfl
  have rhs : ((M.toFModuleData.prodMap d' ≫ M.toFModuleData.faceMap e').f n).hom
      (tensorElem (M.obj A) (M.obj B') i j n h a b) = F1 M e' n (P2 M d' i j n h a b) := by
    rw [HomologicalComplex.comp_f, ModuleCat.comp_apply]
    rfl
  exact lhs.symm.trans (key.trans rhs)

theorem face_face_F1 {T X Y V : FlowTriple P} (a : FaceDatum T X) (b : FaceDatum T Y)
    (c : FaceDatum X V) (d : FaceDatum Y V) (hab : a.k.val < b.k.val)
    (hc : c.k.val = b.k.val - 1) (hd : d.k.val = a.k.val) (n : ℤ) (v : (M.obj V).X n) :
    F1 M a n (F1 M c n v) = F1 M b n (F1 M d n v) := by
  have key := congrArg (fun φ => (φ.f n).hom v) (M.face_face a b c d hab hc hd)
  exact key

/-! ### The terms of `μ` -/

/-- The product datum of the break `(k, x)`. -/
def prodData {t : FlowTriple P} {k : ℕ} {x : P.total} (h : Valid t k x) :
    ProdDatum t (lft t k x) (rgt t k x) :=
  ⟨⟨k, Nat.lt_succ_of_le h.le⟩, genV h, h.hl, h.hr, (lft_eq h).symm, (rgt_eq h).symm⟩

/-- The face datum of the inner vertex `j`. -/
def faceData {t : FlowTriple P} {j : ℕ} (h : 0 < j ∧ j < t.n) : FaceDatum t (omt t j) :=
  ⟨⟨j, Nat.lt_succ_of_lt h.2⟩, h.1, h.2, (omt_eq h).symm⟩

theorem degProd {T A B : FlowTriple P} (d : ProdDatum T A B) : deg A + deg B = deg T + 1 := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  exact hdeg.prod T k q hl hr

theorem degFace {T X : FlowTriple P} (e : FaceDatum T X) : deg X = deg T + 1 := by
  obtain ⟨k, h0, hn, rfl⟩ := e
  exact hdeg.face T k h0 hn

variable (F : ∀ s : FlowTriple P, (M.obj s).X (deg s))

/-- The product term of `μ(F)` at the break `(k, x)`. -/
def pTerm (t : FlowTriple P) (k : ℕ) (x : P.total) : (M.obj t).X (deg t + 1) :=
  if h : Valid t k x then
    P2 M (prodData h) (deg (lft t k x)) (deg (rgt t k x)) (deg t + 1) (degProd (prodData h))
      (F (lft t k x)) (F (rgt t k x))
  else 0

/-- The face term of `μ(F)` at the vertex `j`. -/
def fTerm (t : FlowTriple P) (j : ℕ) : (M.obj t).X (deg t + 1) :=
  if h : 0 < j ∧ j < t.n then
    F1 M (faceData h) (deg t + 1) (cst _ (degFace (faceData h)) (F (omt t j)))
  else 0

/-- The sign `(-1)^{k + gr p}`. -/
def eps (t : FlowTriple P) (k : ℕ) : ℤ := flowSign k (grd (pT t))

/-- The right hand side `μ(F)` of (7.5.1). -/
def bdry (t : FlowTriple P) : (M.obj t).X (deg t + 1) :=
  (∑ k ∈ Finset.range (t.n + 1), eps t k • ∑ᶠ x : P.total, pTerm M F t k x) -
    ∑ j ∈ Finset.range (t.n + 1), eps t j • fTerm M F t j

/-! ### Supports and finiteness -/

theorem eq_zero_of_not_supp {s : FlowTriple P} (hs : ¬ M.Supp s) {n : ℤ} (v : (M.obj s).X n) :
    v = 0 := by
  have h : IsInitialObj (M.obj s) := by
    by_contra h
    exact hs (FModule.Supp.nonzero s h)
  have := (SuperComplex.isInitialObj_iff R _).1 h n
  exact Subsingleton.elim _ _

theorem supp_of_ne {s : FlowTriple P} {n : ℤ} {v : (M.obj s).X n} (hv : v ≠ 0) : M.Supp s := by
  by_contra h
  exact hv (eq_zero_of_not_supp M h v)

theorem pTerm_ne {t : FlowTriple P} {k : ℕ} {x : P.total} (h : pTerm M F t k x ≠ 0) :
    Valid t k x ∧ F (lft t k x) ≠ 0 ∧ F (rgt t k x) ≠ 0 := by
  by_cases hv : Valid t k x
  · refine ⟨hv, ?_, ?_⟩
    · intro h0
      apply h
      rw [pTerm, dif_pos hv, h0, map_zero, LinearMap.zero_apply]
    · intro h0
      apply h
      rw [pTerm, dif_pos hv, h0, map_zero]
  · exact absurd (dif_neg hv) h

theorem fTerm_ne {t : FlowTriple P} {j : ℕ} (h : fTerm M F t j ≠ 0) :
    (0 < j ∧ j < t.n) ∧ F (omt t j) ≠ 0 := by
  by_cases hv : 0 < j ∧ j < t.n
  · refine ⟨hv, fun h0 => h ?_⟩
    rw [fTerm, dif_pos hv, h0, map_zero, map_zero]
  · exact absurd (dif_neg hv) h

/-- The breaks of `t` whose two factors are in the support. -/
def Br (t : FlowTriple P) : Set P.total :=
  {x | ∃ k, Valid t k x ∧ M.Supp (lft t k x) ∧ M.Supp (rgt t k x)}

theorem Br_finite (hfin : ∀ s, Finite (FModule.Strata M s)) (t : FlowTriple P) :
    (Br M t).Finite := by
  have key : ∀ k, {x : P.total | Valid t k x ∧ M.Supp (lft t k x) ∧
      M.Supp (rgt t k x)}.Finite := by
    intro k
    set A := {x : P.total | Valid t k x ∧ M.Supp (lft t k x) ∧ M.Supp (rgt t k x)} with hA
    have := hfin t
    have hl : ∀ x : A, M.Supp (t.left ⟨k, Nat.lt_succ_of_le x.2.1.le⟩ (genV x.2.1) x.2.1.hl) :=
      fun x => by rw [← lft_eq x.2.1]; exact x.2.2.1
    have hr : ∀ x : A, M.Supp (t.right ⟨k, Nat.lt_succ_of_le x.2.1.le⟩ (genV x.2.1) x.2.1.hr) :=
      fun x => by rw [← rgt_eq x.2.1]; exact x.2.2.2
    let f : A → FModule.Strata M t := fun x =>
      FModule.Strata.product M t ⟨k, Nat.lt_succ_of_le x.2.1.le⟩ (genV x.2.1) x.2.1.hl x.2.1.hr
        (FModule.Strata.top M _ (hl x)) (FModule.Strata.top M _ (hr x))
    have hfac : ∀ x : A, ∀ h0 : 0 < (f x).1.m,
        (f x).1.factor ⟨0, h0⟩ = lft t k x.1 := by
      intro x h0
      rw [lft_eq x.2.1]
      refine (FlowFactors.concat_factor_left _ _ _ _ _ _ _ _ ⟨0, Nat.one_pos⟩ rfl).trans ?_
      exact FlowFactors.top_factor _ _
    have hinj : Function.Injective f := by
      intro x y hxy
      have gen : ∀ (u v : FlowFactors t), u = v → ∀ (hu : 0 < u.m) (hv : 0 < v.m),
          u.factor ⟨0, hu⟩ = v.factor ⟨0, hv⟩ := by
        intro u v huv hu hv
        subst huv
        rfl
      have hx : 0 < (f x).1.m := Nat.succ_pos 1
      have hy : 0 < (f y).1.m := Nat.succ_pos 1
      have := gen _ _ (congrArg Subtype.val hxy) hx hy
      rw [hfac x hx, hfac y hy] at this
      apply Subtype.ext
      have := congrArg qT this
      rwa [qT_lft x.2.1, qT_lft y.2.1] at this
    have : Finite A := Finite.of_injective f hinj
    exact Set.toFinite A
  have : Br M t ⊆ ⋃ k ∈ Finset.range (t.n + 1),
      {x : P.total | Valid t k x ∧ M.Supp (lft t k x) ∧ M.Supp (rgt t k x)} := by
    rintro x ⟨k, h⟩
    simp only [Set.mem_iUnion, Finset.mem_range]
    exact ⟨k, Nat.lt_succ_of_le h.1.le, h⟩
  exact Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet _) (fun k _ => key k)) this

theorem pTerm_ne_mem_Br {t : FlowTriple P} {k : ℕ} {x : P.total} (h : pTerm M F t k x ≠ 0) :
    x ∈ Br M t := by
  obtain ⟨hv, h1, h2⟩ := pTerm_ne M F h
  exact ⟨k, hv, supp_of_ne M h1, supp_of_ne M h2⟩

theorem pTerm_support (hfin : ∀ s, Finite (FModule.Strata M s)) (t : FlowTriple P) (k : ℕ) :
    (Function.support (fun x => pTerm M F t k x)).Finite :=
  (Br_finite M hfin t).subset fun _ hx => pTerm_ne_mem_Br M F hx

/-! ### Naturality -/

variable {M} {N : FModule (SuperComplex R) P} (φ : FModule.Hom M N)

/-- The action of a morphism of F-modules on elements. -/
def app1 (s : FlowTriple P) (n : ℤ) : (M.obj s).X n →ₗ[R] (N.obj s).X n := ((φ.app s).f n).hom

theorem app1_P2 {T A B : FlowTriple P} (d : ProdDatum T A B) (i j n : ℤ) (h : i + j = n)
    (a : (M.obj A).X i) (b : (M.obj B).X j) :
    app1 φ T n (P2 M d i j n h a b) = P2 N d i j n h (app1 φ A i a) (app1 φ B j b) := by
  have nat : (φ.app A ⊗ φ.app B) ≫ N.toFModuleData.prodMap d =
      M.toFModuleData.prodMap d ≫ φ.app T := by
    obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
    simp only [FModuleData.prodMap, eqToHom_refl, tensor_id, Category.id_comp]
    exact φ.comm_prod T k q hl hr
  have key := congrArg (fun ψ => (ψ.f n).hom (tensorElem (M.obj A) (M.obj B) i j n h a b)) nat
  have lhs : (((φ.app A ⊗ φ.app B) ≫ N.toFModuleData.prodMap d).f n).hom
      (tensorElem (M.obj A) (M.obj B) i j n h a b) =
      P2 N d i j n h (app1 φ A i a) (app1 φ B j b) := by
    rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, TwistedRelations.tensorElem_map]
    rfl
  have rhs : ((M.toFModuleData.prodMap d ≫ φ.app T).f n).hom
      (tensorElem (M.obj A) (M.obj B) i j n h a b) = app1 φ T n (P2 M d i j n h a b) := by
    rw [HomologicalComplex.comp_f, ModuleCat.comp_apply]
    rfl
  exact (rhs.symm.trans (key.symm.trans lhs))

theorem app1_F1 {T X : FlowTriple P} (e : FaceDatum T X) (n : ℤ) (v : (M.obj X).X n) :
    app1 φ T n (F1 M e n v) = F1 N e n (app1 φ X n v) := by
  have nat : φ.app X ≫ N.toFModuleData.faceMap e = M.toFModuleData.faceMap e ≫ φ.app T := by
    obtain ⟨k, h0, hn, rfl⟩ := e
    simp only [FModuleData.faceMap, eqToHom_refl, Category.id_comp]
    exact φ.comm_face T k h0 hn
  have key := congrArg (fun ψ => (ψ.f n).hom v) nat
  exact key.symm

theorem app1_cst {s : FlowTriple P} {m n : ℤ} (h : m = n) (v : (M.obj s).X m) :
    app1 φ s n (cst _ h v) = cst _ h (app1 φ s m v) := by
  subst h
  rw [cst_rfl, cst_rfl]

theorem app1_pTerm (F : ∀ s : FlowTriple P, (M.obj s).X (deg s)) (t : FlowTriple P) (k : ℕ)
    (x : P.total) :
    app1 φ t _ (pTerm M F t k x) = pTerm N (fun s => app1 φ s _ (F s)) t k x := by
  by_cases h : Valid t k x
  · rw [pTerm, pTerm, dif_pos h, dif_pos h, app1_P2]
  · rw [pTerm, pTerm, dif_neg h, dif_neg h, map_zero]

theorem app1_fTerm (F : ∀ s : FlowTriple P, (M.obj s).X (deg s)) (t : FlowTriple P) (j : ℕ) :
    app1 φ t _ (fTerm M F t j) = fTerm N (fun s => app1 φ s _ (F s)) t j := by
  by_cases h : 0 < j ∧ j < t.n
  · rw [fTerm, fTerm, dif_pos h, dif_pos h, app1_F1, app1_cst]
  · rw [fTerm, fTerm, dif_neg h, dif_neg h, map_zero]

theorem app1_bdry (hfin : ∀ s, Finite (FModule.Strata M s))
    (F : ∀ s : FlowTriple P, (M.obj s).X (deg s)) (t : FlowTriple P) :
    app1 φ t _ (bdry M F t) = bdry N (fun s => app1 φ s _ (F s)) t := by
  unfold bdry
  rw [map_sub, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, show app1 φ t (deg t + 1) (∑ᶠ x : P.total, pTerm M F t k x) =
        ∑ᶠ x : P.total, app1 φ t (deg t + 1) (pTerm M F t k x) from
      (app1 φ t (deg t + 1)).toAddMonoidHom.map_finsum (pTerm_support M F hfin t k)]
    simp only [app1_pTerm]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, app1_fTerm]

end ImplicitAtlas.Full.FA.SystemLift
