import Mathlib
import ImplicitAtlas.Specs.Full.HA.HomotopyTensor
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DiagramGluing.Filtration.Proof

/-!
# Elementwise homological algebra for the Eilenberg–Zilber quasi-isomorphism

Exactness of mapping cones along degreewise split short exact sequences, graded linear maps of
tensor products, and contracting homotopies.
-/

open CategoryTheory

noncomputable section

namespace ImplicitAtlas.Full.XP.EZQ

open ImplicitAtlas.Full.HA ImplicitAtlas.Impl.Full.XP.HocolimFiltration
open scoped Classical DirectSum TensorProduct

variable {R : Type} [CommRing R]

/-! ## Chain maps on elements -/

theorem dapp {C D : ComplexOf R} (f : C ⟶ D) (n m : ℤ) (x : C.X n) :
    D.d n m (f.f n x) = f.f m (C.d n m x) :=
  congrArg (fun g : C.X n ⟶ D.X m => g.hom x) (f.comm n m)

theorem ddz (C : ComplexOf R) (n m k : ℤ) (x : C.X n) : C.d m k (C.d n m x) = 0 :=
  congrArg (fun g : C.X n ⟶ C.X k => g.hom x) (C.d_comp_d n m k)

/-! ## Exactness of complexes and of mapping cones -/

/-- Exactness of a complex, degree by degree. -/
def Ac (C : ComplexOf R) : Prop :=
  ∀ (n : ℤ) (z : C.X (n + 1)), C.d (n + 1) (n + 1 + 1) z = 0 → ∃ y : C.X n, C.d n (n + 1) y = z

/-- Exactness of the mapping cone of a chain map. -/
def CX {C D : ComplexOf R} (f : C ⟶ D) : Prop :=
  ∀ (n : ℤ) (a : C.X (n + 1 + 1)) (b : D.X (n + 1)),
    C.d (n + 1 + 1) (n + 1 + 1 + 1) a = 0 → f.f (n + 1 + 1) a = D.d (n + 1) (n + 1 + 1) b →
      ∃ (a' : C.X (n + 1)) (b' : D.X n),
        C.d (n + 1) (n + 1 + 1) a' = a ∧ b = f.f (n + 1) a' + D.d n (n + 1) b'

theorem quasiIso_of_cx {C D : ComplexOf R} {f : C ⟶ D} (h : CX f) : isQuasiIso f := by
  apply quasiIso_of_coneExact
  intro p q r s hp hq hr a b ha hab
  subst hp hq hr
  exact h p a b ha hab

/-- A degreewise split short exact sequence. -/
structure Split {A B C : ComplexOf R} (i : A ⟶ B) (p : B ⟶ C) where
  r : ∀ n, B.X n →ₗ[R] A.X n
  s : ∀ n, C.X n →ₗ[R] B.X n
  ri : ∀ n x, r n (i.f n x) = x
  ps : ∀ n x, p.f n (s n x) = x
  pi : ∀ n x, p.f n (i.f n x) = 0
  sum : ∀ n x, i.f n (r n x) + s n (p.f n x) = x

theorem Split.inj {A B C : ComplexOf R} {i : A ⟶ B} {p : B ⟶ C} (h : Split i p) (n : ℤ) :
    Function.Injective (i.f n) :=
  Function.LeftInverse.injective (g := h.r n) (h.ri n)

theorem Split.lift {A B C : ComplexOf R} {i : A ⟶ B} {p : B ⟶ C} (h : Split i p) (n : ℤ)
    (x : B.X n) (hx : p.f n x = 0) : i.f n (h.r n x) = x := by
  have := h.sum n x
  rwa [hx, map_zero, add_zero] at this

theorem ac_middle {A B C : ComplexOf R} {i : A ⟶ B} {p : B ⟶ C} (h : Split i p) (hA : Ac A)
    (hC : Ac C) : Ac B := by
  intro n z hz
  have h1 : C.d (n + 1) (n + 1 + 1) (p.f (n + 1) z) = 0 := by rw [dapp, hz, map_zero]
  obtain ⟨y, hy⟩ := hC n _ h1
  have hpw : p.f (n + 1) (z - B.d n (n + 1) (h.s n y)) = 0 := by
    rw [map_sub, ← dapp, h.ps, hy, sub_self]
  have hwi := h.lift (n + 1) _ hpw
  have h2 : A.d (n + 1) (n + 1 + 1) (h.r (n + 1) (z - B.d n (n + 1) (h.s n y))) = 0 := by
    apply h.inj (n + 1 + 1)
    rw [map_zero, ← dapp, hwi, map_sub, hz, ddz, sub_zero]
  obtain ⟨a, ha⟩ := hA n _ h2
  refine ⟨h.s n y + i.f n a, ?_⟩
  rw [map_add, dapp, ha, hwi]
  abel

theorem cx_of_ac {C D : ComplexOf R} (f : C ⟶ D) (hC : Ac C) (hD : Ac D) : CX f := by
  intro n a b ha hab
  obtain ⟨a', ha'⟩ := hC (n + 1) a ha
  have h1 : D.d (n + 1) (n + 1 + 1) (b - f.f (n + 1) a') = 0 := by
    rw [map_sub, dapp, ha', hab, sub_self]
  obtain ⟨b', hb'⟩ := hD n _ h1
  exact ⟨a', b', ha', by rw [hb']; abel⟩

theorem cx_of_bij {C D : ComplexOf R} (f : C ⟶ D) (hf : ∀ n, Function.Bijective (f.f n)) :
    CX f := by
  intro n a b _ hab
  obtain ⟨a', ha'⟩ := (hf (n + 1)).2 b
  refine ⟨a', 0, ?_, by rw [ha', map_zero, add_zero]⟩
  apply (hf (n + 1 + 1)).1
  rw [← dapp, ha', hab]

section Chase

variable {A1 A A2 B1 B B2 : ComplexOf R} {i1 : A1 ⟶ A} {p1 : A ⟶ A2} {i2 : B1 ⟶ B}
  {p2 : B ⟶ B2} {f1 : A1 ⟶ B1} {f : A ⟶ B} {f2 : A2 ⟶ B2}

theorem cx_middle (s1 : Split i1 p1) (s2 : Split i2 p2)
    (hi : ∀ n x, f.f n (i1.f n x) = i2.f n (f1.f n x))
    (hp : ∀ n x, f2.f n (p1.f n x) = p2.f n (f.f n x)) (h1 : CX f1) (h2 : CX f2) : CX f := by
  intro n a b ha hab
  obtain ⟨α2, β2, e1, e2⟩ := h2 n (p1.f _ a) (p2.f _ b) (by rw [dapp, ha, map_zero])
    (by rw [hp, hab, ← dapp])
  set α := s1.s (n + 1) α2 with hα
  set β := s2.s n β2 with hβ
  have hpx : p1.f _ (a - A.d (n + 1) (n + 1 + 1) α) = 0 := by
    rw [map_sub, ← dapp, hα, s1.ps, e1, sub_self]
  have hpy : p2.f _ (b - f.f (n + 1) α - B.d n (n + 1) β) = 0 := by
    rw [map_sub, map_sub, ← hp, hα, s1.ps, ← dapp, hβ, s2.ps, e2]
    abel
  have hix := s1.lift _ _ hpx
  have hiy := s2.lift _ _ hpy
  set x := s1.r _ (a - A.d (n + 1) (n + 1 + 1) α) with hx
  set y := s2.r _ (b - f.f (n + 1) α - B.d n (n + 1) β) with hy
  have dx : A1.d (n + 1 + 1) (n + 1 + 1 + 1) x = 0 := by
    apply s1.inj
    rw [map_zero, ← dapp, hix, map_sub, ha, ddz, sub_zero]
  have fx : f1.f (n + 1 + 1) x = B1.d (n + 1) (n + 1 + 1) y := by
    apply s2.inj
    rw [← hi, hix, ← dapp i2, hiy]
    simp only [map_sub]
    rw [ddz, hab, dapp f, sub_zero]
  obtain ⟨α1, β1, g1, g2⟩ := h1 n x y dx fx
  refine ⟨α + i1.f _ α1, β + i2.f _ β1, ?_, ?_⟩
  · rw [map_add, dapp, g1, hix]
    abel
  · have e : b - f.f (n + 1) α - B.d n (n + 1) β =
        i2.f (n + 1) (f1.f (n + 1) α1) + i2.f (n + 1) (B1.d n (n + 1) β1) := by
      rw [← hiy, g2, map_add]
    rw [map_add, map_add, hi, dapp i2]
    calc b = f.f (n + 1) α + B.d n (n + 1) β + (b - f.f (n + 1) α - B.d n (n + 1) β) := by abel
      _ = _ := by
        rw [e]
        abel

theorem cx_right (s1 : Split i1 p1) (s2 : Split i2 p2)
    (hi : ∀ n x, f.f n (i1.f n x) = i2.f n (f1.f n x))
    (hp : ∀ n x, f2.f n (p1.f n x) = p2.f n (f.f n x)) (h1 : CX f1) (h : CX f) : CX f2 := by
  intro n a2 b2 ha hab
  set α := s1.s (n + 1 + 1) a2 with hα
  set β := s2.s (n + 1) b2 with hβ
  have hpx : p1.f _ (A.d (n + 1 + 1) (n + 1 + 1 + 1) α) = 0 := by
    rw [← dapp, hα, s1.ps, ha]
  have hpy : p2.f _ (f.f (n + 1 + 1) α - B.d (n + 1) (n + 1 + 1) β) = 0 := by
    rw [map_sub, ← hp, hα, s1.ps, ← dapp, hβ, s2.ps, hab, sub_self]
  have hix := s1.lift _ _ hpx
  have hiy := s2.lift _ _ hpy
  set x := s1.r _ (A.d (n + 1 + 1) (n + 1 + 1 + 1) α) with hx
  set y := s2.r _ (f.f (n + 1 + 1) α - B.d (n + 1) (n + 1 + 1) β) with hy
  have dx : A1.d (n + 1 + 1 + 1) (n + 1 + 1 + 1 + 1) x = 0 := by
    apply s1.inj
    rw [map_zero, ← dapp, hix, ddz]
  have fx : f1.f (n + 1 + 1 + 1) x = B1.d (n + 1 + 1) (n + 1 + 1 + 1) y := by
    apply s2.inj
    rw [← hi, hix, ← dapp i2, hiy, map_sub, ddz, sub_zero, dapp f]
  obtain ⟨α1, β1, g1, g2⟩ := h1 (n + 1) x y dx fx
  have dα' : A.d (n + 1 + 1) (n + 1 + 1 + 1) (α - i1.f _ α1) = 0 := by
    rw [map_sub, dapp, g1, hix, sub_self]
  have fα' : f.f (n + 1 + 1) (α - i1.f _ α1) =
      B.d (n + 1) (n + 1 + 1) (β + i2.f _ β1) := by
    have e : f.f (n + 1 + 1) α - B.d (n + 1) (n + 1 + 1) β =
        i2.f (n + 1 + 1) (f1.f (n + 1 + 1) α1) +
          i2.f (n + 1 + 1) (B1.d (n + 1) (n + 1 + 1) β1) := by
      rw [← hiy, g2, map_add]
    rw [map_sub, map_add, hi, dapp i2, sub_eq_iff_eq_add.mp e]
    abel
  obtain ⟨a', b', g3, g4⟩ := h n _ _ dα' fα'
  refine ⟨p1.f _ a', p2.f _ b', ?_, ?_⟩
  · rw [dapp, g3, map_sub, hα, s1.ps, s1.pi, sub_zero]
  · have e := congrArg (p2.f (n + 1)) g4
    rw [map_add, hβ, s2.ps, s2.pi, add_zero, map_add, ← hp, ← dapp] at e
    exact e

end Chase

/-! ## Graded linear maps of tensor products -/

section Tensor

variable {A B A' B' A'' B'' : ComplexOf R}

def tlin (α : ∀ i, A.X i →ₗ[R] A'.X i) (β : ∀ j, B.X j →ₗ[R] B'.X j) (n : ℤ) :
    tensorTerm A B n →ₗ[R] tensorTerm A' B' n :=
  DirectSum.toModule R (TensorIdx n) (tensorTerm A' B' n) fun ij =>
    (tensorIn A' B' n ij.1.1 ij.1.2 ij.2).comp (TensorProduct.map (α ij.1.1) (β ij.1.2))

theorem tlin_in (α : ∀ i, A.X i →ₗ[R] A'.X i) (β : ∀ j, B.X j →ₗ[R] B'.X j) (n i j : ℤ)
    (h : i + j = n) (a : A.X i) (b : B.X j) :
    tlin α β n (tensorIn A B n i j h (a ⊗ₜ[R] b)) = tensorIn A' B' n i j h (α i a ⊗ₜ[R] β j b) := by
  simp only [tlin, tensorIn, DirectSum.toModule_lof, LinearMap.comp_apply, TensorProduct.map_tmul]

theorem tensor_ext {n : ℤ} {W : Type} [AddCommGroup W] [Module R W]
    {f g : tensorTerm A B n →ₗ[R] W}
    (h : ∀ (i j : ℤ) (hij : i + j = n) (a : A.X i) (b : B.X j),
      f (tensorIn A B n i j hij (a ⊗ₜ[R] b)) = g (tensorIn A B n i j hij (a ⊗ₜ[R] b))) : f = g := by
  refine DirectSum.linearMap_ext R fun ij => ?_
  refine TensorProduct.ext' fun a b => ?_
  exact h ij.1.1 ij.1.2 ij.2 a b

theorem tlin_tlin (α : ∀ i, A.X i →ₗ[R] A'.X i) (β : ∀ j, B.X j →ₗ[R] B'.X j)
    (α' : ∀ i, A'.X i →ₗ[R] A''.X i) (β' : ∀ j, B'.X j →ₗ[R] B''.X j) (n : ℤ)
    (x : tensorTerm A B n) :
    tlin α' β' n (tlin α β n x) =
      tlin (fun i => (α' i).comp (α i)) (fun j => (β' j).comp (β j)) n x := by
  have key : (tlin α' β' n).comp (tlin α β n) =
      tlin (fun i => (α' i).comp (α i)) (fun j => (β' j).comp (β j)) n :=
    tensor_ext fun i j hij a b => by
      rw [LinearMap.comp_apply, tlin_in, tlin_in, tlin_in]
      rfl
  exact LinearMap.congr_fun key x

theorem tlin_congr {α α' : ∀ i, A.X i →ₗ[R] A'.X i} {β β' : ∀ j, B.X j →ₗ[R] B'.X j}
    (hα : ∀ i a, α i a = α' i a) (hβ : ∀ j b, β j b = β' j b) (n : ℤ) (x : tensorTerm A B n) :
    tlin α β n x = tlin α' β' n x := by
  have e1 : α = α' := funext fun i => LinearMap.ext (hα i)
  have e2 : β = β' := funext fun j => LinearMap.ext (hβ j)
  rw [e1, e2]

theorem tlin_id (α : ∀ i, A.X i →ₗ[R] A.X i) (β : ∀ j, B.X j →ₗ[R] B.X j)
    (hα : ∀ i a, α i a = a) (hβ : ∀ j b, β j b = b) (n : ℤ) (x : tensorTerm A B n) :
    tlin α β n x = x := by
  have key : tlin α β n = LinearMap.id :=
    tensor_ext fun i j hij a b => by rw [tlin_in, hα, hβ]; rfl
  exact LinearMap.congr_fun key x

theorem tlin_add (α α' : ∀ i, A.X i →ₗ[R] A'.X i) (β : ∀ j, B.X j →ₗ[R] B'.X j) (n : ℤ)
    (x : tensorTerm A B n) :
    tlin (fun i => α i + α' i) β n x = tlin α β n x + tlin α' β n x := by
  have key : tlin (fun i => α i + α' i) β n = tlin α β n + tlin α' β n :=
    tensor_ext fun i j hij a b => by
      rw [LinearMap.add_apply, tlin_in, tlin_in, tlin_in, LinearMap.add_apply,
        TensorProduct.add_tmul, map_add]
  exact LinearMap.congr_fun key x

theorem tlin_zero (α : ∀ i, A.X i →ₗ[R] A'.X i) (β : ∀ j, B.X j →ₗ[R] B'.X j)
    (hα : ∀ i a, α i a = 0) (n : ℤ) (x : tensorTerm A B n) : tlin α β n x = 0 := by
  have key : tlin α β n = 0 :=
    tensor_ext fun i j hij a b => by
      rw [tlin_in, hα, TensorProduct.zero_tmul, map_zero, LinearMap.zero_apply]
  exact LinearMap.congr_fun key x

theorem tmap_eq (f : A ⟶ A') (g : B ⟶ B') (n : ℤ) (x : tensorTerm A B n) :
    (tensorMap f g).f n x = tlin (fun i => (f.f i).hom) (fun j => (g.f j).hom) n x := by
  have key : tensorMapAux f g n = tlin (fun i => (f.f i).hom) (fun j => (g.f j).hom) n :=
    tensor_ext fun i j hij a b => by
      rw [tensorMapAux_in, tlin_in]
  exact LinearMap.congr_fun key x

/-- A split sequence stays split after tensoring with a fixed complex. -/
def Split.tensor {A B C : ComplexOf R} {i : A ⟶ B} {p : B ⟶ C} (h : Split i p)
    (D : ComplexOf R) : Split (tensorMap i (𝟙 D)) (tensorMap p (𝟙 D)) where
  r n := tlin h.r (fun _ => LinearMap.id) n
  s n := tlin h.s (fun _ => LinearMap.id) n
  ri n x := by
    change tlin h.r (fun _ => LinearMap.id) n ((tensorMap i (𝟙 D)).f n x) = x
    rw [tmap_eq, tlin_tlin]
    exact tlin_id _ _ (fun j a => h.ri j a) (fun _ _ => rfl) n x
  ps n x := by
    change (tensorMap p (𝟙 D)).f n (tlin h.s (fun _ => LinearMap.id) n x) = x
    rw [tmap_eq, tlin_tlin]
    exact tlin_id _ _ (fun j a => h.ps j a) (fun _ _ => rfl) n x
  pi n x := by
    change (tensorMap p (𝟙 D)).f n ((tensorMap i (𝟙 D)).f n x) = 0
    rw [tmap_eq, tmap_eq, tlin_tlin]
    exact tlin_zero _ _ (fun j a => h.pi j a) n x
  sum n x := by
    have e1 : (tensorMap i (𝟙 D)).f n (tlin h.r (fun _ => LinearMap.id) n x) =
        tlin (fun k => ((i.f k).hom).comp (h.r k))
          (fun k => (((𝟙 D : D ⟶ D).f k).hom).comp LinearMap.id) n x := by
      rw [tmap_eq, tlin_tlin]
    have e2 : tlin h.s (fun _ => LinearMap.id) n ((tensorMap p (𝟙 D)).f n x) =
        tlin (fun k => (h.s k).comp (p.f k).hom)
          (fun k => LinearMap.id.comp ((𝟙 D : D ⟶ D).f k).hom) n x := by
      rw [tmap_eq, tlin_tlin]
    refine (congrArg₂ (fun (a b : tensorTerm B D n) => a + b) e1 e2).trans ?_
    refine (tlin_add _ _ _ n x).symm.trans ?_
    exact tlin_id _ _ (fun j a => h.sum j a) (fun _ _ => rfl) n x

/-- Swapping the roles of the two factors in `Split.tensor`. -/
def Split.tensorRight {A B C : ComplexOf R} {i : A ⟶ B} {p : B ⟶ C} (h : Split i p)
    (D : ComplexOf R) : Split (tensorMap (𝟙 D) i) (tensorMap (𝟙 D) p) where
  r n := tlin (fun _ => LinearMap.id) h.r n
  s n := tlin (fun _ => LinearMap.id) h.s n
  ri n x := by
    change tlin (fun _ => LinearMap.id) h.r n ((tensorMap (𝟙 D) i).f n x) = x
    rw [tmap_eq, tlin_tlin]
    exact tlin_id _ _ (fun _ _ => rfl) (fun j a => h.ri j a) n x
  ps n x := by
    change (tensorMap (𝟙 D) p).f n (tlin (fun _ => LinearMap.id) h.s n x) = x
    rw [tmap_eq, tlin_tlin]
    exact tlin_id _ _ (fun _ _ => rfl) (fun j a => h.ps j a) n x
  pi n x := by
    change (tensorMap (𝟙 D) p).f n ((tensorMap (𝟙 D) i).f n x) = 0
    rw [tmap_eq, tmap_eq, tlin_tlin]
    have key : tlin (A := D) (B := A) (A' := D) (B' := C) (fun k => (((𝟙 D : D ⟶ D).f k).hom).comp
        (((𝟙 D : D ⟶ D).f k).hom)) (fun j => ((p.f j).hom).comp (i.f j).hom) n = 0 :=
      tensor_ext fun a b hab u v => by
        rw [tlin_in, LinearMap.zero_apply]
        have : (((p.f b).hom).comp (i.f b).hom) v = 0 := h.pi b v
        rw [this, TensorProduct.tmul_zero, map_zero]
    exact LinearMap.congr_fun key x
  sum n x := by
    have e1 : (tensorMap (𝟙 D) i).f n (tlin (fun _ => LinearMap.id) h.r n x) =
        tlin (fun k => (((𝟙 D : D ⟶ D).f k).hom).comp LinearMap.id)
          (fun j => ((i.f j).hom).comp (h.r j)) n x := by
      rw [tmap_eq, tlin_tlin]
    have e2 : tlin (fun _ => LinearMap.id) h.s n ((tensorMap (𝟙 D) p).f n x) =
        tlin (fun k => LinearMap.id.comp ((𝟙 D : D ⟶ D).f k).hom)
          (fun j => (h.s j).comp (p.f j).hom) n x := by
      rw [tmap_eq, tlin_tlin]
    refine (congrArg₂ (fun (a b : tensorTerm D B n) => a + b) e1 e2).trans ?_
    have key : tlin (A := D) (B := B) (A' := D) (B' := B)
          (fun k => (((𝟙 D : D ⟶ D).f k).hom).comp LinearMap.id)
          (fun j => ((i.f j).hom).comp (h.r j)) n +
        tlin (fun k => LinearMap.id.comp ((𝟙 D : D ⟶ D).f k).hom)
          (fun j => (h.s j).comp (p.f j).hom) n = LinearMap.id :=
      tensor_ext fun a b hab u v => by
        rw [LinearMap.add_apply, tlin_in, tlin_in, LinearMap.id_apply]
        change tensorIn D B n a b hab (u ⊗ₜ[R] (i.f b) (h.r b v)) +
          tensorIn D B n a b hab (u ⊗ₜ[R] h.s b (p.f b v)) = _
        rw [← map_add, ← TensorProduct.tmul_add, h.sum]
    exact LinearMap.congr_fun key x

theorem ac_tensor_of_subsingleton (C D : ComplexOf R) (h : ∀ n, Subsingleton (C.X n)) :
    Ac (tensorCx C D) := by
  intro n z _
  refine ⟨0, ?_⟩
  rw [map_zero]
  have key : (LinearMap.id : tensorTerm C D (n + 1) →ₗ[R] tensorTerm C D (n + 1)) = 0 :=
    tensor_ext fun i j hij a b => by
      have : a = 0 := Subsingleton.elim (h := h i) a 0
      rw [this, TensorProduct.zero_tmul, map_zero, map_zero, map_zero]
  exact (LinearMap.congr_fun key z).symm

/-- A contracting homotopy. -/
def Contr (C : ComplexOf R) : Prop :=
  ∃ h : ∀ i j : ℤ, C.X i →ₗ[R] C.X j, ∀ (i j k : ℤ), j + 1 = i → i + 1 = k → ∀ x : C.X i,
    C.d j i (h i j x) + h k i (C.d i k x) = x

theorem ac_tensor_of_contr (C D : ComplexOf R) (hC : Contr C) : Ac (tensorCx C D) := by
  obtain ⟨h, hh⟩ := hC
  let H : ∀ n : ℤ, tensorTerm C D (n + 1) →ₗ[R] tensorTerm C D n := fun n =>
    DirectSum.toModule R (TensorIdx (n + 1)) (tensorTerm C D n) fun ij =>
      (tensorIn C D n (ij.1.1 - 1) ij.1.2 (by have := ij.2; omega)).comp
        (TensorProduct.map (h ij.1.1 (ij.1.1 - 1)) LinearMap.id)
  have H_in : ∀ (n i j i' : ℤ) (hij : i + j = n + 1) (hi : i' + 1 = i) (a : C.X i) (b : D.X j),
      H n (tensorIn C D (n + 1) i j hij (a ⊗ₜ[R] b)) =
        tensorIn C D n i' j (by omega) (h i i' a ⊗ₜ[R] b) := by
    intro n i j i' hij hi a b
    obtain rfl : i' = i - 1 := by omega
    change H n (DirectSum.lof R (TensorIdx (n + 1))
      (fun ij => C.X ij.1.1 ⊗[R] D.X ij.1.2) ⟨(i, j), hij⟩ (a ⊗ₜ[R] b)) = _
    simp only [H, DirectSum.toModule_lof, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearMap.id_apply]
  have key : ∀ n : ℤ, (tensorD C D n).comp (H n) + (H (n + 1)).comp (tensorD C D (n + 1)) =
      LinearMap.id := by
    intro n
    refine tensor_ext fun i j hij a b => ?_
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
      H_in n (i' + 1) j i' hij rfl, tensorD_in, tensorD_in, map_add, map_smul,
      H_in (n + 1) (i' + 1 + 1) j (i' + 1) (by omega) rfl,
      H_in (n + 1) (i' + 1) (j + 1) i' (by omega) rfl, shiftSign_succ, neg_smul]
    have e := hh (i' + 1) i' (i' + 1 + 1) rfl rfl a
    calc _ = tensorIn C D (n + 1) (i' + 1) j (by omega)
          ((C.d i' (i' + 1) (h (i' + 1) i' a) +
            h (i' + 1 + 1) (i' + 1) (C.d (i' + 1) (i' + 1 + 1) a)) ⊗ₜ[R] b) := by
          rw [TensorProduct.add_tmul, map_add]
          abel
      _ = _ := by rw [e]
  intro n z hz
  refine ⟨H n z, ?_⟩
  have e := LinearMap.congr_fun (key n) z
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply] at e
  have hz' : tensorD C D (n + 1) z = 0 := by
    rw [tensorCx_d] at hz
    exact hz
  rw [hz', map_zero, add_zero] at e
  rw [tensorCx_d]
  exact e

end Tensor

end ImplicitAtlas.Full.XP.EZQ
