import ImplicitAtlas.Specs.CechTotal
import ImplicitAtlas.Specs.RefinementSign

/-!
# Refinement maps of the Čech total complexes

Pardon, arXiv:1309.2370, Remark A.4.1 (p. 119) and Definition A.4.10 with (A.4.6) (p. 121).
Let `C` be a finite compact cover with `n` pieces, `D` a finite compact cover with `m` pieces, and
`f : Fin m → Fin n` a refinement (`D.piece j ⊆ C.piece (f j)`).  The Čech total complex of a
complex of K-presheaves `F` for the cover `C` is `cechTotal C F`.  The refinement map
`cechRefine C D f h F : cechTotal C F ⟶ cechTotal D F` sends a cochain `x`, with components `x_S`
for the simplices `S` of `C`, to the cochain whose component at a simplex `T` of `D` is
`refineSign f T • res(x_{f(T)})` when `f` is injective on `T` and `0` otherwise, where `res` is the
restriction `F(C-overlap of f(T)) → F(D-overlap of T)` along `D.overlap T ⊆ C.overlap (f(T))`.

The signs `refineSign` are those of D28.  That the map commutes with the total differential
consists of two parts: the internal differentials commute with the restrictions (res is a map of
complexes), and the Čech differentials commute with the refinement because of
`refineSign_face` and the composition law of the presheaf.  The cover may be empty, may have
repeated pieces, and `f` need not be injective or monotone.  Different refinements are not
claimed to give equal chain maps; independence on cohomology is not asserted here.
-/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {n m : ℕ} (C : CompactCover X n) (D : CompactCover X m)
  (f : Fin m → Fin n) (h : C.Refines D f) (F : KPresheaf X)

namespace CechRefineAux

omit [CompactSpace X] [T2Space X] in
/-- Restrictions commute with the internal differentials. -/
theorem res_comm (K L : KSet X) (hKL : L.1 ⊆ K.1) (i j : ℤ) (z : (F.obj K).X i) :
    (F.obj L).d i j ((F.res K L hKL).f i z) = (F.res K L hKL).f j ((F.obj K).d i j z) := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.Hom.comm, ModuleCat.comp_apply]

omit [CompactSpace X] [T2Space X] in
/-- Composition of restrictions. -/
theorem res_res {K L M : KSet X} (hKL : L.1 ⊆ K.1) (hLM : M.1 ⊆ L.1) (i : ℤ)
    (z : (F.obj K).X i) :
    (F.res L M hLM).f i ((F.res K L hKL).f i z) = (F.res K M (hLM.trans hKL)).f i z := by
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, F.res_comp]

end CechRefineAux

/-- The refinement map on a single column, at a fixed internal degree. -/
def refineCol (p : ℕ) (i : ℤ) : CechColumn C F p i →ₗ[ℚ] CechColumn D F p i where
  toFun x T :=
    if e : (T.val.image f).card = p + 1 then
      refineSign f T.val •
        (F.res _ _ (C.refinement_subset D f h T.val)).f i (x ⟨T.val.image f, e⟩)
    else 0
  map_add' x y := by
    funext T
    by_cases e : (T.val.image f).card = p + 1
    · simp only [Pi.add_apply, dif_pos e, Pi.add_apply, map_add, smul_add]
    · simp only [Pi.add_apply, dif_neg e, add_zero]
  map_smul' c x := by
    funext T
    by_cases e : (T.val.image f).card = p + 1
    · simp only [RingHom.id_apply, Pi.smul_apply, dif_pos e, map_smul]
      exact smul_comm _ _ _
    · simp only [RingHom.id_apply, Pi.smul_apply, dif_neg e, smul_zero]

theorem refineCol_apply (p : ℕ) (i : ℤ) (x : CechColumn C F p i)
    (T : {T : Finset (Fin m) // T.card = p + 1}) :
    refineCol C D f h F p i x T =
      if e : (T.val.image f).card = p + 1 then
        refineSign f T.val •
          (F.res _ _ (C.refinement_subset D f h T.val)).f i (x ⟨T.val.image f, e⟩)
      else 0 := rfl

/-- The internal differentials commute with the column refinement. -/
theorem refineCol_vertical (p : ℕ) (i j : ℤ) (y : CechColumn C F p i) :
    refineCol C D f h F p j (fun S => (F.obj (C.overlap S.val)).d i j (y S)) =
      fun T => (F.obj (D.overlap T.val)).d i j (refineCol C D f h F p i y T) := by
  funext T
  rw [refineCol_apply, refineCol_apply]
  by_cases e : (T.val.image f).card = p + 1
  · rw [dif_pos e, dif_pos e, map_smul, CechRefineAux.res_comm]
  · rw [dif_neg e, dif_neg e, map_zero]

/-- Column refinement commutes with identifications of the internal degree. -/
theorem refineCol_cast (p : ℕ) {i j : ℤ} (e : i = j) (y : CechColumn C F p i) :
    refineCol C D f h F p j (cast (congrArg (CechColumn C F p) e) y) =
      cast (congrArg (CechColumn D F p) e) (refineCol C D f h F p i y) := by
  subst e
  rfl


namespace CechRefineAux

/-- Grouping a family of scalar multiples by the value of a map. -/
theorem sum_fiber {α β M : Type*} [DecidableEq β] [AddCommMonoid M] [Module ℚ M]
    (B : Finset α) (S : Finset β) (φ : α → β) (hφ : ∀ b ∈ B, φ b ∈ S) (s : α → ℚ)
    (atom : β → M) :
    ∑ b ∈ B, s b • atom (φ b) = ∑ R ∈ S, (∑ b ∈ B, if φ b = R then s b else 0) • atom R := by
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  simp_rw [ite_smul, zero_smul]
  rw [Finset.sum_ite_eq, if_pos (hφ b hb)]

end CechRefineAux

/-- The restriction to `D.overlap T` of the component `x_R` of a `C`-cochain, for faces `R` of
`f(T)` of the right size, and zero otherwise. -/
def refineAtom (p : ℕ) (i : ℤ) (x : CechColumn C F p i) (T : Finset (Fin m))
    (R : Finset (Fin n)) : (F.obj (D.overlap T)).X i :=
  if hR : R.card = p + 1 ∧ R ⊆ T.image f then
    (F.res _ _ ((C.refinement_subset D f h T).trans (C.overlap_antitone hR.2))).f i
      (x ⟨R, hR.1⟩)
  else 0

theorem refineAtom_eq {p : ℕ} {i : ℤ} (x : CechColumn C F p i) (T : Finset (Fin m))
    {R : Finset (Fin n)} (hR : R.card = p + 1) (hRT : R ⊆ T.image f)
    (pf : (D.overlap T).1 ⊆ (C.overlap R).1) :
    refineAtom C D f h F p i x T R = (F.res _ _ pf).f i (x ⟨R, hR⟩) := by
  unfold refineAtom
  rw [dif_pos ⟨hR, hRT⟩]

/-- The faces of `T` weighted by a scalar, grouped by the coarse face. -/
theorem face_left {p : ℕ} {i : ℤ} (x : CechColumn C F p i) (T U : Finset (Fin m))
    (hUT : U ⊆ T) (hU : U.card = p + 1) (c : ℚ) :
    c • (D.faceRes F U T hUT).f i (refineCol C D f h F p i x ⟨U, hU⟩) =
      ∑ R ∈ (T.image f).powersetCard (p + 1),
        (if U.image f = R then c * refineSign f U else 0) •
          refineAtom C D f h F p i x T R := by
  rw [refineCol_apply]
  by_cases e : (U.image f).card = p + 1
  · rw [dif_pos e]
    have hsub : U.image f ⊆ T.image f := Finset.image_subset_image hUT
    have hmem : U.image f ∈ (T.image f).powersetCard (p + 1) :=
      Finset.mem_powersetCard.mpr ⟨hsub, e⟩
    simp_rw [ite_smul, zero_smul]
    rw [Finset.sum_ite_eq, if_pos hmem, map_smul, smul_smul,
      refineAtom_eq C D f h F x T e hsub
        ((C.refinement_subset D f h T).trans (C.overlap_antitone hsub))]
    congr 1
    exact CechRefineAux.res_res F (C.refinement_subset D f h U) (D.overlap_antitone hUT) i _
  · rw [dif_neg e, map_zero, smul_zero]
    symm
    refine Finset.sum_eq_zero fun R hR => ?_
    have : U.image f ≠ R := fun h' => e (by rw [h']; exact (Finset.mem_powersetCard.mp hR).2)
    rw [if_neg this, zero_smul]

theorem cechHorizontal_apply' {p : ℕ} {i : ℤ} (x : CechColumn C F p i)
    (T : {T : Finset (Fin n) // T.card = p + 1 + 1}) :
    cechHorizontal C F p i x T =
      ∑ a : ↥T.val, ((-1 : ℚ) ^ (T.val.filter (fun b => b < a.val)).card) •
        (C.faceRes F (T.val.erase a.val) T.val (Finset.erase_subset _ _)).f i
          (x ⟨T.val.erase a.val, by
            rw [Finset.card_erase_of_mem a.property, T.property]; rfl⟩) := rfl

/-- A face of `f(T)` of the Čech differential, restricted to `D.overlap T`. -/
theorem res_face_atom {p : ℕ} {i : ℤ} (x : CechColumn C F p i) (T : Finset (Fin m))
    (b : Fin n) (hR : ((T.image f).erase b).card = p + 1) :
    (F.res _ _ (C.refinement_subset D f h T)).f i
      ((C.faceRes F ((T.image f).erase b) (T.image f) (Finset.erase_subset _ _)).f i
        (x ⟨(T.image f).erase b, hR⟩)) =
      refineAtom C D f h F p i x T ((T.image f).erase b) := by
  rw [refineAtom_eq C D f h F x T hR (Finset.erase_subset _ _)
    ((C.refinement_subset D f h T).trans (C.overlap_antitone (Finset.erase_subset b (T.image f))))]
  exact CechRefineAux.res_res F _ _ i _

/-- The Čech differential of `x` at the simplex `f(T)`, restricted to `D.overlap T`. -/
theorem face_right {p : ℕ} {i : ℤ} (x : CechColumn C F p i) (T : Finset (Fin m))
    (e' : (T.image f).card = p + 1 + 1) :
    (F.res _ _ (C.refinement_subset D f h T)).f i (cechHorizontal C F p i x ⟨T.image f, e'⟩) =
      ∑ R ∈ (T.image f).powersetCard (p + 1),
        (∑ b ∈ T.image f, if (T.image f).erase b = R then
          (-1 : ℚ) ^ ((T.image f).filter (fun c => c < b)).card else 0) •
          refineAtom C D f h F p i x T R := by
  rw [cechHorizontal_apply', map_sum]
  have hterm : ∀ b : ↥(T.image f),
      (F.res _ _ (C.refinement_subset D f h T)).f i
        (((-1 : ℚ) ^ ((T.image f).filter (fun c => c < b.val)).card) •
          (C.faceRes F ((T.image f).erase b.val) (T.image f) (Finset.erase_subset _ _)).f i
            (x ⟨(T.image f).erase b.val, by
              rw [Finset.card_erase_of_mem b.property, e']; rfl⟩)) =
        ((-1 : ℚ) ^ ((T.image f).filter (fun c => c < b.val)).card) •
          refineAtom C D f h F p i x T ((T.image f).erase b.val) := by
    intro b
    rw [map_smul]
    congr 1
    exact res_face_atom C D f h F x T b.val _
  rw [Finset.sum_congr rfl fun b _ => hterm b]
  rw [Finset.sum_coe_sort (T.image f) (fun b => ((-1 : ℚ) ^
    ((T.image f).filter (fun c => c < b)).card) • refineAtom C D f h F p i x T ((T.image f).erase b))]
  exact CechRefineAux.sum_fiber (T.image f) ((T.image f).powersetCard (p + 1))
    (fun b => (T.image f).erase b)
    (fun b hb => Finset.mem_powersetCard.mpr ⟨Finset.erase_subset _ _, by
      rw [Finset.card_erase_of_mem hb, e']; rfl⟩)
    (fun b => (-1 : ℚ) ^ ((T.image f).filter (fun c => c < b)).card)
    (refineAtom C D f h F p i x T)

/-- The Čech differential commutes with the refinement of columns. -/
theorem cechHorizontal_refineCol (p : ℕ) (i : ℤ) (x : CechColumn C F p i) :
    cechHorizontal D F p i (refineCol C D f h F p i x) =
      refineCol C D f h F (p + 1) i (cechHorizontal C F p i x) := by
  funext T
  have hr : ∀ R ∈ (T.val.image f).powersetCard (p + 1), R.card + 1 = T.val.card := by
    intro R hR
    rw [(Finset.mem_powersetCard.mp hR).2, T.property]
  have hL : cechHorizontal D F p i (refineCol C D f h F p i x) T =
      ∑ R ∈ (T.val.image f).powersetCard (p + 1),
        (∑ a ∈ T.val, if (T.val.erase a).image f = R then
          (-1 : ℚ) ^ (T.val.filter (fun b => b < a)).card * refineSign f (T.val.erase a)
          else 0) • refineAtom C D f h F p i x T.val R := by
    rw [cechHorizontal_apply']
    calc _ = ∑ a : ↥T.val, ∑ R ∈ (T.val.image f).powersetCard (p + 1),
          (if (T.val.erase a.val).image f = R then
            (-1 : ℚ) ^ (T.val.filter (fun b => b < a.val)).card *
              refineSign f (T.val.erase a.val) else 0) •
            refineAtom C D f h F p i x T.val R :=
          Finset.sum_congr rfl fun a _ =>
            face_left C D f h F x T.val (T.val.erase a.val) (Finset.erase_subset _ _) _ _
      _ = ∑ R ∈ (T.val.image f).powersetCard (p + 1), ∑ a : ↥T.val,
          (if (T.val.erase a.val).image f = R then
            (-1 : ℚ) ^ (T.val.filter (fun b => b < a.val)).card *
              refineSign f (T.val.erase a.val) else 0) •
            refineAtom C D f h F p i x T.val R := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun R _ => ?_
          rw [← Finset.sum_smul]
          congr 1
          exact Finset.sum_coe_sort T.val (fun a => if (T.val.erase a).image f = R then
            (-1 : ℚ) ^ (T.val.filter (fun b => b < a)).card * refineSign f (T.val.erase a)
            else 0)
  rw [hL, refineCol_apply]
  by_cases e' : (T.val.image f).card = p + 1 + 1
  · rw [dif_pos e', face_right C D f h F x T.val e', Finset.smul_sum]
    refine Finset.sum_congr rfl fun R hR => ?_
    rw [smul_smul]
    congr 1
    rw [refineSign_face f T.val R (hr R hR), if_pos (by rw [e', T.property]), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  · rw [dif_neg e']
    refine Finset.sum_eq_zero fun R hR => ?_
    rw [refineSign_face f T.val R (hr R hR), if_neg (by rw [T.property]; exact e'), zero_smul]

/-- Degree-`q` component of the refinement on the graded pieces: column by column. -/
def refineGraded (q : ℤ) : CechGraded C F q →ₗ[ℚ] CechGraded D F q :=
  LinearMap.pi fun p => (refineCol C D f h F p (q - (p : ℤ))).comp (LinearMap.proj p)

theorem refineGraded_apply (q : ℤ) (x : CechGraded C F q) (p : ℕ) :
    refineGraded C D f h F q x p = refineCol C D f h F p (q - (p : ℤ)) (x p) := rfl

/-- The refinement commutes with the total differential: the vertical part by the commutation
of the restrictions with the internal differentials, the horizontal part by `refineSign_face`
and the composition law of the presheaf. -/
theorem cechD_refine (q : ℤ) (x : CechGraded C F q) :
    cechD D F q (refineGraded C D f h F q x) = refineGraded C D f h F (q + 1) (cechD C F q x) := by
  funext p
  cases p with
  | zero =>
    have h0 : cechD C F q x 0 = fun S => (F.obj (C.overlap S.val)).d (q - ((0 : ℕ) : ℤ))
        (q + 1 - ((0 : ℕ) : ℤ)) (x 0 S) := funext fun S => cechD_zero C F q x S
    have hV := refineCol_vertical C D f h F 0 (q - ((0 : ℕ) : ℤ)) (q + 1 - ((0 : ℕ) : ℤ)) (x 0)
    funext T
    rw [cechD_zero, refineGraded_apply, refineGraded_apply, h0, hV]
  | succ p =>
    have e : q - (p : ℤ) = q + 1 - ((p + 1 : ℕ) : ℤ) := by omega
    have hH := cechHorizontal_refineCol C D f h F p (q - (p : ℤ)) (x p)
    have hV := refineCol_vertical C D f h F (p + 1) (q - ((p + 1 : ℕ) : ℤ))
      (q + 1 - ((p + 1 : ℕ) : ℤ)) (x (p + 1))
    have hC := refineCol_cast C D f h F (p + 1) e (cechHorizontal C F p (q - (p : ℤ)) (x p))
    have hS : refineCol C D f h F (p + 1) (q + 1 - ((p + 1 : ℕ) : ℤ))
        (fun T => ((-1 : ℚ) ^ (p + 1)) • (F.obj (C.overlap T.val)).d (q - ((p + 1 : ℕ) : ℤ))
          (q + 1 - ((p + 1 : ℕ) : ℤ)) (x (p + 1) T)) =
        fun T => ((-1 : ℚ) ^ (p + 1)) • (F.obj (D.overlap T.val)).d (q - ((p + 1 : ℕ) : ℤ))
          (q + 1 - ((p + 1 : ℕ) : ℤ)) (refineCol C D f h F (p + 1) (q - ((p + 1 : ℕ) : ℤ))
            (x (p + 1)) T) := by
      have hm : ∀ y : CechColumn C F (p + 1) (q + 1 - ((p + 1 : ℕ) : ℤ)),
          refineCol C D f h F (p + 1) (q + 1 - ((p + 1 : ℕ) : ℤ)) (((-1 : ℚ) ^ (p + 1)) • y) =
            ((-1 : ℚ) ^ (p + 1)) •
              refineCol C D f h F (p + 1) (q + 1 - ((p + 1 : ℕ) : ℤ)) y :=
        fun y => map_smul _ _ _
      rw [show (fun T => ((-1 : ℚ) ^ (p + 1)) • (F.obj (C.overlap T.val)).d
          (q - ((p + 1 : ℕ) : ℤ)) (q + 1 - ((p + 1 : ℕ) : ℤ)) (x (p + 1) T)) =
          ((-1 : ℚ) ^ (p + 1)) • (fun T => (F.obj (C.overlap T.val)).d
          (q - ((p + 1 : ℕ) : ℤ)) (q + 1 - ((p + 1 : ℕ) : ℤ)) (x (p + 1) T)) from rfl,
        hm, hV]
      rfl
    rw [cechD_succ D F q (refineGraded C D f h F q x) p,
      refineGraded_apply C D f h F (q + 1) (cechD C F q x) (p + 1),
      cechD_succ C F q x p, map_add, hC, hS]
    simp only [refineGraded_apply]
    rw [hH]

theorem cechD_comp_zero {k : ℕ} (G : CompactCover X k) (q : ℤ) :
    ModuleCat.ofHom (cechD G F q) ≫ ModuleCat.ofHom (cechD G F (q + 1)) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact cechD_sq G F q x

/-- The refinement map of Čech total complexes (Pardon, Remark A.4.1 with (A.4.6)). -/
def cechRefine : cechTotal C F ⟶ cechTotal D F :=
  CochainComplex.ofHom (fun q => ModuleCat.of ℚ (CechGraded C F q))
    (fun q => ModuleCat.ofHom (cechD C F q)) (cechD_comp_zero F C)
    (fun q => ModuleCat.of ℚ (CechGraded D F q))
    (fun q => ModuleCat.ofHom (cechD D F q)) (cechD_comp_zero F D)
    (fun q => ModuleCat.ofHom (refineGraded C D f h F q))
    (fun q => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact cechD_refine C D f h F q x)

/-- The components of the refinement map: the sign of the standard refinement times the
restriction of the coarse component at the image simplex, when `f` is injective on the simplex,
and `0` otherwise. -/
theorem cechRefine_apply (q : ℤ) (x : CechGraded C F q) (p : ℕ)
    (T : {T : Finset (Fin m) // T.card = p + 1}) :
    (cechRefine C D f h F).f q x p T =
      if e : (T.val.image f).card = p + 1 then
        refineSign f T.val • (F.res _ _ (C.refinement_subset D f h T.val)).f (q - (p : ℤ))
          (x p ⟨T.val.image f, e⟩)
      else 0 := rfl

end ImplicitAtlas
end
