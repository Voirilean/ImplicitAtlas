import ImplicitAtlas.Specs.Full.DR.DerivedHom
import ImplicitAtlas.Specs.Full.DR.LocalDual

/-! Pardon A.9.12. The homotopy fibre, with positive restriction in its second coordinate. -/
noncomputable section
open CategoryTheory
namespace ImplicitAtlas.Full.DR
open HomProduct
variable {R : Type} [CommRing R] {C D E G : Cochains R}

def fiberStep (u : C ⟶ D) (d : ℤ) (x : C.X d) (y : D.X (d-1)) :=
  (C.d d (d+1) x, u.f d x - D.d (d-1) d y)

def closedPair (u : C ⟶ D) (d : ℤ) (M : ModuleCat.{0} R)
    (a : C.X d →ₗ[R] M) (b : D.X (d-1) →ₗ[R] M) : Prop :=
  ∀ (x : C.X (d-1)) (y : D.X (d-2)),
    a (C.d (d-1) d x) + b (u.f (d-1) x - D.d (d-2) (d-1) y) = 0

abbrev fiberTerm (_u : C ⟶ D) (d : ℤ) := ModuleCat.of R (↥(C.X d) × ↥(D.X (d-1)))

def fiberD (u : C ⟶ D) (d : ℤ) : fiberTerm u d ⟶ fiberTerm u (d+1) :=
  ModuleCat.ofHom {
    toFun := fun z => (C.d d (d+1) z.1, move D (by omega : d = d+1-1)
      (u.f d z.1 - D.d (d-1) d z.2))
    map_add' := by
      rintro ⟨x,y⟩ ⟨z,w⟩
      simp [Prod.ext_iff, sub_add_sub_comm]
    map_smul' := by
      rintro r ⟨x,y⟩
      simp [Prod.ext_iff, smul_sub] }

theorem fiberD_sq (u : C ⟶ D) (d : ℤ) : fiberD u d ≫ fiberD u (d+1) = 0 := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨x,y⟩
  change (C.d (d+1) (d+1+1) (C.d d (d+1) x),
    move D (by omega : d+1 = d+1+1-1)
      (u.f (d+1) (C.d d (d+1) x) - D.d (d+1-1) (d+1)
        (move D (by omega : d = d+1-1) (u.f d x - D.d (d-1) d y)))) = (0,0)
  rw [d2, d_move, map_sub (D.d d (d+1)).hom, d2, d_map, sub_zero, sub_self, map_zero]

def relativeFiber (u : C ⟶ D) : Cochains R :=
  CochainComplex.of (fiberTerm u) (fiberD u) (fiberD_sq u)

theorem relativeFiber_d (u : C ⟶ D) (d : ℤ) :
    (relativeFiber u).d d (d+1) = fiberD u d := CochainComplex.of_d _ _ _ d

def fiberProj (u : C ⟶ D) : relativeFiber u ⟶ C where
  f i := ModuleCat.ofHom (LinearMap.fst R ↥(C.X i) ↥(D.X (i-1)))
  comm' := by
    intro i j h; rw [ComplexShape.up_Rel] at h; subst j; rw [relativeFiber_d]; rfl

def fiberConnecting (u : C ⟶ D) : HA.shiftComplex D (-1) ⟶ relativeFiber u where
  f i := ModuleCat.ofHom (LinearMap.inr R ↥(C.X i) ↥(D.X (i-1)))
  comm' := by
    intro i j h; rw [ComplexShape.up_Rel] at h; subst j
    rw [HA.shiftComplex_d, relativeFiber_d]
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
    change (C.d i (i+1) 0, move D (by omega : i = i+1-1)
      (u.f i 0 - D.d (i-1) i y)) =
      (0, HA.shiftSign R (-1) • D.d (i-1) (i+1-1) y)
    rw [map_zero, map_zero, zero_sub, map_neg, move_d, HA.shiftSign_neg_one, neg_one_smul]

/-- Functoriality for strictly commutative restriction squares. -/
def fiberMap (u : C ⟶ D) (v : E ⟶ G) (f : C ⟶ E) (g : D ⟶ G)
    (h : u ≫ g = f ≫ v) : relativeFiber u ⟶ relativeFiber v where
  f i := ModuleCat.ofHom ((f.f i).hom.prodMap (g.f (i-1)).hom)
  comm' := by
    intro i j e; rw [ComplexShape.up_Rel] at e; subst j
    rw [relativeFiber_d, relativeFiber_d]
    apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨x,y⟩
    have hx : g.f i (u.f i x) = v.f i (f.f i x) :=
      congrArg (fun k : C ⟶ G => k.f i x) h
    change (E.d i (i+1) (f.f i x), move G (by omega : i = i+1-1)
      (v.f i (f.f i x) - G.d (i-1) i (g.f (i-1) y))) =
      (f.f (i+1) (C.d i (i+1) x), g.f (i+1-1)
        (move D (by omega : i = i+1-1) (u.f i x - D.d (i-1) i y)))
    rw [d_map, d_map, ← move_map, map_sub (g.f i).hom, hx]

def pairForm (u : C ⟶ D) (d : ℤ) (M : ModuleCat.{0} R)
    (a : C.X d →ₗ[R] M) (b : D.X (d-1) →ₗ[R] M) :
    (relativeFiber u).X d →ₗ[R] M := LinearMap.coprod a b

theorem pairForm_closed (u : C ⟶ D) (d : ℤ) (M : ModuleCat.{0} R)
    (a : C.X d →ₗ[R] M) (b : D.X (d-1) →ₗ[R] M) :
    closedPair u d M a b ↔ dualCycle (relativeFiber u) M d (pairForm u d M a b) := by
  have aux (i j : ℤ) (h : i+1=j) (x : C.X i) (y : D.X (i-1)) :
      (relativeFiber u).d i j (x,y) =
      (C.d i j x, move D (by omega : i = j-1) (u.f i x - D.d (i-1) i y)) := by
    subst j; rw [relativeFiber_d]; rfl
  unfold closedPair
  rw [show d-2=d-1-1 by omega]
  constructor
  · intro hp; rintro ⟨x,y⟩
    rw [aux _ _ (by omega)]
    exact hp x y
  · intro hp x y
    have k := hp (x,y)
    rw [aux _ _ (by omega)] at k
    exact k

def fiberConeTerms (u : C ⟶ D) (i : ℤ) :
    (HA.shiftComplex (relativeFiber u) 1).X i ≃ₗ[R] (HA.cone u).X i where
  toFun z := (z.1, -move D (by omega : i+1-1 = i) z.2)
  invFun z := (z.1, -move D (by omega : i = i+1-1) z.2)
  left_inv := by
    rintro ⟨x,y⟩
    have aux (a b : ℤ) (h : a=b) (z : D.X a) :
        -move D h.symm (-move D h z) = z := by subst b; simp
    exact Prod.ext rfl (aux _ _ (by omega : i+1-1=i) y)
  right_inv := by
    rintro ⟨x,y⟩
    have aux (a b : ℤ) (h : a=b) (z : D.X a) :
        -move D h.symm (-move D h z) = z := by subst b; simp
    exact Prod.ext rfl (aux _ _ (by omega : i=i+1-1) y)
  map_add' := by
    rintro ⟨x,y⟩ ⟨w,z⟩
    apply Prod.ext
    · rfl
    · change -move D (by omega : i+1-1 = i) (y+z) =
        -move D (by omega : i+1-1=i) y + -move D (by omega : i+1-1=i) z
      rw [map_add]; abel
  map_smul' := by
    rintro s ⟨x,y⟩
    apply Prod.ext
    · rfl
    · change -move D (by omega : i+1-1=i) (s • y) = s • (-move D (by omega : i+1-1=i) y)
      rw [map_smul, smul_neg]

/-- The sign on the second factor takes F[1] to HA01's unshifted cone. -/
def fiberConeIso (u : C ⟶ D) : HA.shiftComplex (relativeFiber u) 1 ≅ HA.cone u :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => (fiberConeTerms u i).toModuleIso) (by
      intro i j h; rw [ComplexShape.up_Rel] at h; subst j
      rw [HA.shiftComplex_d, HA.cone_d, relativeFiber_d]
      apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨x,y⟩
      have aux (a b : ℤ) (e : a=b) (z : D.X a) :
          move D e.symm (move D e z) = z := by subst b; rfl
      change HA.coneD u i (x,-move D (by omega : i+1-1=i) y) =
        fiberConeTerms u (i+1) (HA.shiftSign R 1 • (fiberD u (i+1) (x,y)))
      rw [HA.coneD_apply, HA.shiftSign_one, neg_one_smul, neg_one_smul, map_neg, d_move, map_neg]
      change (_,_) = (-(C.d (i+1) (i+1+1) x), -(-move D (by omega : i+1+1-1=i+1)
        (move D (by omega : i+1=i+1+1-1) (u.f (i+1) x - D.d (i+1-1) (i+1) y))))
      simp [aux, sub_eq_add_neg])

end ImplicitAtlas.Full.DR
end
