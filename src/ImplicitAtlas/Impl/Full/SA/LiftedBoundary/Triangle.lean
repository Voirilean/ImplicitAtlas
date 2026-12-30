import ImplicitAtlas.Specs.Full.SA.DerivedVirtualClass
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.KProjective.Result
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.Shifts.Result
import ImplicitAtlas.Impl.Full.DR.DualTriangle.Proof

/-! Operations on homotopies for the comparison of exact triangles. -/
open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.SA.LiftedBoundary
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 1000000

open DR DR.HomProduct
variable {R : Type} [CommRing R] {P U V W : DR.Cochains R}

theorem post {f g : P ⟶ U} (h : Homotopic f g) (k : U ⟶ V) :
    Homotopic (f ≫ k) (g ≫ k) := by
  unfold Homotopic
  rw [← Preadditive.sub_comp]
  exact nullChain_comp_right h k

theorem precomp (k : P ⟶ U) {f g : U ⟶ V} (h : Homotopic f g) :
    Homotopic (k ≫ f) (k ≫ g) := by
  unfold Homotopic
  rw [← Preadditive.comp_sub]
  exact nullChain_comp_left k h

theorem htrans {f g k : P ⟶ U} (h : Homotopic f g) (h' : Homotopic g k) : Homotopic f k :=
  (homotopySetoid P U).iseqv.trans h h'

theorem hsymm {f g : P ⟶ U} (h : Homotopic f g) : Homotopic g f :=
  (homotopySetoid P U).iseqv.symm h

theorem cancel_quasi (hP : isKProjective P) {f g : P ⟶ U} (k : U ⟶ V)
    (hk : HA.isQuasiIso k) (h : Homotopic (f ≫ k) (g ≫ k)) : Homotopic f g :=
  KHom.mk_eq_mk.mp ((DR.KProjective.kProjectiveQuasiIsoStatement R P hP k hk).1
    (a₁ := KHom.mk f) (a₂ := KHom.mk g) (KHom.mk_eq_mk.mpr h))

theorem move_shift (V : DR.Cochains R) {i j : ℤ} (h : i = j)
    (x : (HA.shiftComplex V 1).X i) :
    move (HA.shiftComplex V 1) h x = move V (congrArg (· + 1) h) x := by
  subst h
  rfl

/-- The canonical retraction of the fibre of the cone projection, (x,y,z) ↦ y − u z. -/
def projectCone (u : U ⟶ V) : relativeFiber (HA.coneProj u) ⟶ V where
  f i := ModuleCat.ofHom (LinearMap.coprod
    (LinearMap.snd R ↥(U.X (i+1)) ↥(V.X i))
    (-((u.f i).hom.comp (move U (sub_add_cancel i 1)))))
  comm' i j h := by
    rw [ComplexShape.up_Rel] at h
    subst j
    rw [relativeFiber_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨⟨x,y⟩,z⟩
    change V.d i (i+1) (y + -u.f i (move U (sub_add_cancel i 1) z)) =
      (((HA.cone u).d i (i+1) (x,y)).2 +
        -u.f (i+1) (move U (sub_add_cancel (i+1) 1)
          (move (HA.shiftComplex U 1) (by omega : i = i+1-1)
            (x - (show U.X (i+1) from (HA.shiftComplex U 1).d (i-1) i z)))))
    rw [HA.cone_d, move_shift, move_move, move_same]
    change V.d i (i+1) (y + -u.f i (move U (sub_add_cancel i 1) z)) =
      u.f (i+1) x + V.d i (i+1) y + -u.f (i+1)
        (x - (show U.X (i+1) from (HA.shiftComplex U 1).d (i-1) i z))
    rw [map_add, map_neg, d_map, d_move]
    have hd : (HA.shiftComplex U 1).d (i-1) i z = -U.d (i-1+1) (i+1) z := by
      have e : ∀ j : ℤ, i-1+1 = j → ∀ z : U.X (i-1+1),
          (HA.shiftComplex U 1).d (i-1) j z = -U.d (i-1+1) (j+1) z := by
        intro j h z
        subst h
        rw [HA.shiftComplex_d]
        change HA.shiftSign R 1 • U.d (i-1+1) (i-1+1+1) z = _
        rw [HA.shiftSign_one, neg_one_smul]
      exact e i (sub_add_cancel i 1) z
    dsimp only
    rw [hd, sub_neg_eq_add, map_add]
    abel

theorem connect_map {A B C D : DR.Cochains R} (u : A ⟶ B) (v : C ⟶ D)
    (f : A ⟶ C) (g : B ⟶ D) (h : u ≫ g = f ≫ v) :
    fiberConnecting u ≫ fiberMap u v f g h =
      HA.shiftMap g (-1) ≫ fiberConnecting v := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Prod.ext (map_zero (f.f i).hom) rfl

/-- Pull a connecting square across a span of strict squares. Only the two target-side
vertical arrows have to be quasi-isomorphisms. -/
theorem transport {A C D E F M N : DR.Cochains R}
    (u : A ⟶ P) (r : C ⟶ D) (v : E ⟶ F) (p : M ⟶ N)
    (a : E ⟶ M) (y : F ⟶ N) (hv : v ≫ y = a ≫ p)
    (ha : HA.isQuasiIso a) (hy : HA.isQuasiIso y)
    (l : C ⟶ M) (k : D ⟶ N) (hr : r ≫ k = l ≫ p)
    (m : relativeFiber u ⟶ relativeFiber v) (φ : relativeFiber u ⟶ relativeFiber r)
    (hs : Homotopic (m ≫ fiberMap v p a y hv) (φ ≫ fiberMap r p l k hr))
    (lam : P ⟶ D)
    (hφ : Homotopic (fiberConnecting u ≫ φ) (HA.shiftMap lam (-1) ≫ fiberConnecting r))
    (z : P ⟶ F) (hz : Homotopic (z ≫ y) (lam ≫ k))
    (hP : isKProjective P) :
    Homotopic (fiberConnecting u ≫ m) (HA.shiftMap z (-1) ≫ fiberConnecting v) := by
  apply cancel_quasi (DR.Shifts.shiftKProjective P (-1) hP) (fiberMap v p a y hv)
    (DR.DualTriangle.fiberMap_quasi v p a y hv ha hy)
  rw [Category.assoc, Category.assoc, connect_map]
  apply htrans (precomp (fiberConnecting u) hs)
  rw [← Category.assoc]
  apply htrans (post hφ _)
  rw [Category.assoc, connect_map, ← Category.assoc, ← Category.assoc]
  exact post (hsymm (((DR.Shifts.shiftKHom P N (-1)).1 _ _).mp hz)) _

end ImplicitAtlas.Full.SA.LiftedBoundary
