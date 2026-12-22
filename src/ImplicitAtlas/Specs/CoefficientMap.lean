import ImplicitAtlas.Specs.CechTotal

/-!
# Morphisms of complexes of K-presheaves and their induced maps on Čech total complexes

Pardon, arXiv:1309.2370, Definition A.4.10 with (A.4.6) (p. 121) and Proposition A.5.4 with (A.5.3)
(p. 125).  A morphism `u : KMap F G` of complexes of K-presheaves is a family of cochain maps
`u_K : F(K) → G(K)`, one for every compact set `K` (including the empty one), that commutes with
the restriction maps (`naturality`).  No descent, purity or any other property of `F`, `G` is
required.

For a finite compact cover `C` (any number of pieces, possibly zero, repeated pieces allowed),
`cechCoeffMap C u : cechTotal C F ⟶ cechTotal C G` acts on the component of the `p`-th Čech column
indexed by a simplex `T` (that is, on `F(C.overlap T)` in internal degree `q - p`) by
`u_{C.overlap T}`.  That it commutes with the total differential has two parts: the internal
differentials commute with each `u_K` since `u_K` is a cochain map, and the Čech differentials
commute with it since the `u_K` are natural with respect to the restrictions (the alternating sum
only involves the restrictions `F(C.overlap S) → F(C.overlap T)`, `S ⊆ T`).  The same data in the
column `p` and internal degree `q - p` are used as in `cechTotal`; no further signs appear.

Only the interface is constructed here: no functoriality, no compatibility with refinements, no
comparison isomorphism and no statement about cohomology is asserted.
-/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas

variable {X : Type} [TopologicalSpace X]

/-- A morphism of complexes of K-presheaves: a cochain map on every compact set, natural with
respect to the restrictions (Pardon, A.5.3). -/
structure KMap (F G : KPresheaf X) where
  app (K : KSet X) : F.obj K ⟶ G.obj K
  naturality (K L : KSet X) (h : L.1 ⊆ K.1) :
    F.res K L h ≫ app L = app K ≫ G.res K L h

namespace CoeffMapAux

variable {F G : KPresheaf X} (u : KMap F G)

/-- Each component of `u` commutes with the internal differentials. -/
theorem app_d (K : KSet X) (i j : ℤ) (z : (F.obj K).X i) :
    (G.obj K).d i j ((u.app K).f i z) = (u.app K).f j ((F.obj K).d i j z) := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.Hom.comm, ModuleCat.comp_apply]

/-- Naturality with respect to the restrictions, componentwise. -/
theorem app_res (K L : KSet X) (h : L.1 ⊆ K.1) (i : ℤ) (z : (F.obj K).X i) :
    (G.res K L h).f i ((u.app K).f i z) = (u.app L).f i ((F.res K L h).f i z) := by
  have h' := congrArg (fun φ => φ.f i z) (u.naturality K L h)
  simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at h'
  exact h'.symm

end CoeffMapAux

section Cech

variable [CompactSpace X] [T2Space X] {F G : KPresheaf X} {n : ℕ} (C : CompactCover X n)
  (u : KMap F G)

/-- The map `u` on a single column, at a fixed internal degree. -/
def coeffCol (p : ℕ) (i : ℤ) : CechColumn C F p i →ₗ[ℚ] CechColumn C G p i where
  toFun x T := (u.app (C.overlap T.val)).f i (x T)
  map_add' x y := by
    funext T
    simp only [Pi.add_apply, map_add]
  map_smul' c x := by
    funext T
    simp only [RingHom.id_apply, Pi.smul_apply, map_smul]

theorem coeffCol_apply (p : ℕ) (i : ℤ) (x : CechColumn C F p i)
    (T : {T : Finset (Fin n) // T.card = p + 1}) :
    coeffCol C u p i x T = (u.app (C.overlap T.val)).f i (x T) := rfl

theorem coeffCol_cast (p : ℕ) {i j : ℤ} (e : i = j) (y : CechColumn C F p i) :
    coeffCol C u p j (cast (congrArg (CechColumn C F p) e) y) =
      cast (congrArg (CechColumn C G p) e) (coeffCol C u p i y) := by
  subst e
  rfl

/-- The internal differentials commute with the column map. -/
theorem coeffCol_vertical (p : ℕ) (i j : ℤ) (y : CechColumn C F p i) :
    coeffCol C u p j (fun S => (F.obj (C.overlap S.val)).d i j (y S)) =
      fun T => (G.obj (C.overlap T.val)).d i j (coeffCol C u p i y T) := by
  funext T
  exact (CoeffMapAux.app_d u _ i j (y T)).symm

/-- The Čech horizontal differential commutes with the column map, by naturality. -/
theorem cechHorizontal_coeffCol (p : ℕ) (i : ℤ) (x : CechColumn C F p i) :
    cechHorizontal C G p i (coeffCol C u p i x) =
      coeffCol C u (p + 1) i (cechHorizontal C F p i x) := by
  funext T
  simp only [cechHorizontal, LinearMap.coe_mk, AddHom.coe_mk, coeffCol, map_sum, map_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  exact CoeffMapAux.app_res u _ _ _ _ _

/-- Degree-`q` component on the graded pieces: column by column, internal degree `q - p`. -/
def coeffGraded (q : ℤ) : CechGraded C F q →ₗ[ℚ] CechGraded C G q :=
  LinearMap.pi fun p => (coeffCol C u p (q - (p : ℤ))).comp (LinearMap.proj p)

theorem coeffGraded_apply (q : ℤ) (x : CechGraded C F q) (p : ℕ) :
    coeffGraded C u q x p = coeffCol C u p (q - (p : ℤ)) (x p) := rfl

/-- The map commutes with the total differential. -/
theorem cechD_coeff (q : ℤ) (x : CechGraded C F q) :
    cechD C G q (coeffGraded C u q x) = coeffGraded C u (q + 1) (cechD C F q x) := by
  funext p
  cases p with
  | zero =>
    have h0 : cechD C F q x 0 = fun S => (F.obj (C.overlap S.val)).d (q - ((0 : ℕ) : ℤ))
        (q + 1 - ((0 : ℕ) : ℤ)) (x 0 S) := funext fun S => cechD_zero C F q x S
    have hV := coeffCol_vertical C u 0 (q - ((0 : ℕ) : ℤ)) (q + 1 - ((0 : ℕ) : ℤ)) (x 0)
    funext T
    rw [cechD_zero, coeffGraded_apply, coeffGraded_apply, h0, hV]
  | succ p =>
    have e : q - (p : ℤ) = q + 1 - ((p + 1 : ℕ) : ℤ) := by omega
    have hH := cechHorizontal_coeffCol C u p (q - (p : ℤ)) (x p)
    have hV := coeffCol_vertical C u (p + 1) (q - ((p + 1 : ℕ) : ℤ))
      (q + 1 - ((p + 1 : ℕ) : ℤ)) (x (p + 1))
    have hC := coeffCol_cast C u (p + 1) e (cechHorizontal C F p (q - (p : ℤ)) (x p))
    have hS : coeffCol C u (p + 1) (q + 1 - ((p + 1 : ℕ) : ℤ))
        (fun T => ((-1 : ℚ) ^ (p + 1)) • (F.obj (C.overlap T.val)).d (q - ((p + 1 : ℕ) : ℤ))
          (q + 1 - ((p + 1 : ℕ) : ℤ)) (x (p + 1) T)) =
        fun T => ((-1 : ℚ) ^ (p + 1)) • (G.obj (C.overlap T.val)).d (q - ((p + 1 : ℕ) : ℤ))
          (q + 1 - ((p + 1 : ℕ) : ℤ)) (coeffCol C u (p + 1) (q - ((p + 1 : ℕ) : ℤ))
            (x (p + 1)) T) := by
      funext T
      simp only [coeffCol, LinearMap.coe_mk, AddHom.coe_mk, map_smul]
      rw [CoeffMapAux.app_d]
    rw [cechD_succ C G q (coeffGraded C u q x) p,
      coeffGraded_apply C u (q + 1) (cechD C F q x) (p + 1),
      cechD_succ C F q x p, map_add, hC, hS]
    simp only [coeffGraded_apply]
    rw [hH]

theorem cechD_comp_zero' (q : ℤ) (H : KPresheaf X) :
    ModuleCat.ofHom (cechD C H q) ≫ ModuleCat.ofHom (cechD C H (q + 1)) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact cechD_sq C H q x

/-- The chain map of Čech total complexes induced by a morphism of complexes of K-presheaves
(Pardon, (A.4.6) and (A.5.3)). -/
def cechCoeffMap : cechTotal C F ⟶ cechTotal C G :=
  CochainComplex.ofHom (fun q => ModuleCat.of ℚ (CechGraded C F q))
    (fun q => ModuleCat.ofHom (cechD C F q)) (fun q => cechD_comp_zero' C q F)
    (fun q => ModuleCat.of ℚ (CechGraded C G q))
    (fun q => ModuleCat.ofHom (cechD C G q)) (fun q => cechD_comp_zero' C q G)
    (fun q => ModuleCat.ofHom (coeffGraded C u q))
    (fun q => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact cechD_coeff C u q x)

/-- The components of the induced map: `u` applied to the component at each simplex, in internal
degree `q - p`. -/
theorem cechCoeffMap_apply (q : ℤ) (x : CechGraded C F q) (p : ℕ)
    (T : {S : Finset (Fin n) // S.card = p + 1}) :
    (cechCoeffMap C u).f q x p T =
      (u.app (C.overlap T.val)).f (q - p) (x p T) := rfl

end Cech

end ImplicitAtlas
end
