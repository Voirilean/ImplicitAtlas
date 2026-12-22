import ImplicitAtlas.Specs.Full.HA.HomotopyTensor

/-! Right tensoring the boundary cone in Pardon (4.2.5), (4.2.6), (4.2.13). -/
open CategoryTheory
open scoped TensorProduct Classical DirectSum
noncomputable section
namespace ImplicitAtlas.Full.VA
open HA
namespace TensorBoundaryCone
set_option maxHeartbeats 2000000
variable {R : Type} [CommRing R] {B C B' C' V : ComplexOf R}
  (u : B ⟶ C) (v : B' ⟶ C')
  (a : tensorCx B V ⟶ B') (b : tensorCx C V ⟶ C')

/-- Apply the two maps separately on each homogeneous summand. -/
def component (n : ℤ) :
    tensorTerm (cone u) V n →ₗ[R] (↥(B'.X (n+1)) × ↥(C'.X n)) :=
  DirectSum.toModule R (TensorIdx n) _ fun ij =>
    LinearMap.prod
      ((a.f (n+1)).hom.comp
        ((tensorIn B V (n+1) (ij.1.1+1) ij.1.2 (by have := ij.2; omega)).comp
          (TensorProduct.map (LinearMap.fst R ↥(B.X (ij.1.1+1)) ↥(C.X ij.1.1)) LinearMap.id)))
      ((b.f n).hom.comp
        ((tensorIn C V n ij.1.1 ij.1.2 ij.2).comp
          (TensorProduct.map (LinearMap.snd R ↥(B.X (ij.1.1+1)) ↥(C.X ij.1.1)) LinearMap.id)))

theorem component_in (n i j : ℤ) (e : i+j=n) (x : B.X (i+1)) (y : C.X i) (z : V.X j) :
    component u a b n (tensorIn (cone u) V n i j e ((x,y) ⊗ₜ[R] z)) =
    (a.f (n+1) (tensorIn B V (n+1) (i+1) j (by omega) (x ⊗ₜ[R] z)),
     b.f n (tensorIn C V n i j e (y ⊗ₜ[R] z))) := by
  simp only [component, tensorIn, DirectSum.toModule_lof, LinearMap.prod_apply,
    LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
  rfl

private theorem map_d {A D : ComplexOf R} (f : tensorCx A V ⟶ D) (n : ℤ)
    (x : tensorTerm A V n) :
    D.d n (n+1) (f.f n x) = f.f (n+1) (tensorD A V n x) := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.Hom.comm f, tensorCx_d]
  rfl

private theorem square (h : a ≫ v = tensorMap u (𝟙 V) ≫ b)
    (n i j : ℤ) (e : i+j=n) (x : B.X i) (z : V.X j) :
    v.f n (a.f n (tensorIn B V n i j e (x ⊗ₜ[R] z))) =
    b.f n (tensorIn C V n i j e (u.f i x ⊗ₜ[R] z)) := by
  have hh := congrArg (fun g : tensorCx B V ⟶ C' => g.f n (tensorIn B V n i j e (x ⊗ₜ[R] z))) h
  change _ = b.f n (tensorMapAux u (𝟙 V) n (tensorIn B V n i j e (x ⊗ₜ[R] z))) at hh
  rw [tensorMapAux_in] at hh
  exact hh

theorem component_comm (h : a ≫ v = tensorMap u (𝟙 V) ≫ b)
    (n : ℤ) (x : tensorTerm (cone u) V n) :
    coneD v n (component u a b n x) =
      component u a b (n+1) (tensorD (cone u) V n x) := by
  have key : (coneD v n).hom.comp (component u a b n) =
      (component u a b (n+1)).comp (tensorD (cone u) V n) := by
    refine DirectSum.linearMap_ext R fun ij => ?_
    refine TensorProduct.ext' fun p z => ?_
    obtain ⟨⟨i,j⟩,e⟩ := ij
    obtain ⟨x,y⟩ := p
    change coneD v n (component u a b n (tensorIn (cone u) V n i j e ((x,y) ⊗ₜ[R] z))) =
      component u a b (n+1) (tensorD (cone u) V n (tensorIn (cone u) V n i j e ((x,y) ⊗ₜ[R] z)))
    erw [component_in, coneD_apply, tensorD_in, cone_d, coneD_apply u i x y,
        map_add, map_smul, component_in, component_in, map_d a, map_d b, square u v a b h,
        tensorD_in, tensorD_in, shiftSign_succ, shiftSign_one]
    simp only [Prod.mk_add_mk, Prod.smul_mk, TensorProduct.add_tmul, neg_one_smul,
      TensorProduct.neg_tmul, map_add, map_neg, map_smul, neg_smul, neg_add,
      one_smul, neg_neg, add_assoc]
  exact LinearMap.congr_fun key x

def adjoin (h : a ≫ v = tensorMap u (𝟙 V) ≫ b) :
    tensorCx (cone u) V ⟶ cone v where
  f n := ModuleCat.ofHom (component u a b n)
  comm' := by
    intro i j e
    rw [ComplexShape.up_Rel] at e
    subst j
    rw [tensorCx_d, cone_d]
    apply ModuleCat.hom_ext
    exact LinearMap.ext (component_comm u v a b h i)


theorem adjoin_in (h : a ≫ v = tensorMap u (𝟙 V) ≫ b)
    (n i j : ℤ) (e : i+j=n) (x : B.X (i+1)) (y : C.X i) (z : V.X j) :
    (adjoin u v a b h).f n (tensorIn (cone u) V n i j e ((x,y) ⊗ₜ[R] z)) =
      ((a.f (n+1) (tensorIn B V (n+1) (i+1) j (by omega) (x ⊗ₜ[R] z)),
        b.f n (tensorIn C V n i j e (y ⊗ₜ[R] z))) :
          ↥(B'.X (n+1)) × ↥(C'.X n)) :=
  component_in u a b n i j e x y z

theorem incl_adjoin (h : a ≫ v = tensorMap u (𝟙 V) ≫ b) :
    tensorMap (coneIncl u) (𝟙 V) ≫ adjoin u v a b h = b ≫ coneIncl v := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  refine DirectSum.linearMap_ext R fun ij => ?_
  refine TensorProduct.ext' fun y z => ?_
  obtain ⟨⟨i,j⟩,e⟩ := ij
  change component u a b n (tensorMapAux (coneIncl u) (𝟙 V) n
    (tensorIn C V n i j e (y ⊗ₜ[R] z))) =
    (0, b.f n (tensorIn C V n i j e (y ⊗ₜ[R] z)))
  rw [tensorMapAux_in, coneIncl_apply, component_in, TensorProduct.zero_tmul,
    map_zero, map_zero]
  rfl

/-- The map of cones associated to a commuting square. -/
def diagonal (f : B ⟶ B') (g : C ⟶ C') (s : f ≫ v = u ≫ g) : cone u ⟶ cone v where
  f n := ModuleCat.ofHom (LinearMap.prodMap (f.f (n+1)).hom (g.f n).hom)
  comm' := by
    intro i j e
    rw [ComplexShape.up_Rel] at e
    subst j
    rw [cone_d, cone_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x,y⟩
    change coneD v i (f.f (i+1) x, g.f i y) =
      (f.f (i+1+1) (coneD u i (x,y)).1, g.f (i+1) (coneD u i (x,y)).2)
    have sq := congrArg (fun k : B ⟶ C' => k.f (i+1) x) s
    simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at sq
    have hf := congrArg (fun k : B.X (i+1) ⟶ B'.X (i+1+1) => k x) (f.comm (i+1) (i+1+1))
    have hg := congrArg (fun k : C.X i ⟶ C'.X (i+1) => k y) (g.comm i (i+1))
    simp only [ModuleCat.comp_apply] at hf hg
    rw [coneD_apply, coneD_apply, map_smul, map_add, hf, hg, sq]

theorem diagonal_apply (f : B ⟶ B') (g : C ⟶ C') (s : f ≫ v = u ≫ g)
    (i : ℤ) (x : B.X (i+1)) (y : C.X i) :
    (diagonal u v f g s).f i (x,y) =
      ((f.f (i+1) x, g.f i y) : ↥(B'.X (i+1)) × ↥(C'.X i)) := rfl

private theorem square_apply {A D E F : ComplexOf R}
    (f : A ⟶ D) (f' : E ⟶ F) (c : tensorCx A V ⟶ E) (c' : tensorCx D V ⟶ F)
    (sq : tensorMap f (𝟙 V) ≫ c' = c ≫ f')
    (n i j : ℤ) (e : i+j=n) (x : A.X i) (z : V.X j) :
    c'.f n (tensorIn D V n i j e (f.f i x ⊗ₜ[R] z)) =
      f'.f n (c.f n (tensorIn A V n i j e (x ⊗ₜ[R] z))) :=
  (square f f' c c' sq.symm n i j e x z).symm

/-- Naturality for a simultaneous change of the two arrows. This applies
both to restriction of supports and to transfer between intervals. -/
theorem adjoin_natural (h : a ≫ v = tensorMap u (𝟙 V) ≫ b)
    {D E D' E' : ComplexOf R} (w : D ⟶ E) (w' : D' ⟶ E')
    (a' : tensorCx D V ⟶ D') (b' : tensorCx E V ⟶ E')
    (h' : a' ≫ w' = tensorMap w (𝟙 V) ≫ b')
    (f : B ⟶ D) (g : C ⟶ E) (f' : B' ⟶ D') (g' : C' ⟶ E')
    (s : f ≫ w = u ≫ g) (s' : f' ≫ w' = v ≫ g')
    (ha : tensorMap f (𝟙 V) ≫ a' = a ≫ f')
    (hb : tensorMap g (𝟙 V) ≫ b' = b ≫ g') :
    tensorMap (diagonal u w f g s) (𝟙 V) ≫ adjoin w w' a' b' h' =
      adjoin u v a b h ≫ diagonal v w' f' g' s' := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  refine DirectSum.linearMap_ext R fun ij => ?_
  refine TensorProduct.ext' fun p z => ?_
  obtain ⟨⟨i,j⟩,e⟩ := ij
  obtain ⟨x,y⟩ := p
  change component w a' b' n (tensorMapAux (diagonal u w f g s) (𝟙 V) n
    (tensorIn (cone u) V n i j e ((x,y) ⊗ₜ[R] z))) =
    (diagonal v w' f' g' s').f n
      (component u a b n (tensorIn (cone u) V n i j e ((x,y) ⊗ₜ[R] z)))
  erw [tensorMapAux_in, diagonal_apply, component_in, component_in, diagonal_apply]
  exact Prod.ext (square_apply f f' a a' ha _ _ _ _ x z)
    (square_apply g g' b b' hb _ _ _ _ y z)

end TensorBoundaryCone

open TensorBoundaryCone
theorem adjoin_tensor_cone (R : Type) [CommRing R] (B C B' C' V : CochainComplex (ModuleCat.{0} R) ℤ) (u : B ⟶ C) (v : B' ⟶ C')
    (a : HA.tensorCx B V ⟶ B') (b : HA.tensorCx C V ⟶ C')
    (h : a ≫ v = HA.tensorMap u (𝟙 V) ≫ b) :
    ∃ F : HA.tensorCx (HA.cone u) V ⟶ HA.cone v,
      HA.tensorMap (HA.coneIncl u) (𝟙 V) ≫ F = b ≫ HA.coneIncl v ∧
      ∀ (i j : ℤ) (x : B.X (i+1)) (y : C.X i) (z : V.X j),
        F.f (i+j) (HA.tensorIn (HA.cone u) V (i+j) i j rfl ((x,y) ⊗ₜ[R] z)) =
          ((a.f (i+j+1) (HA.tensorIn B V (i+j+1) (i+1) j (by omega) (x ⊗ₜ[R] z)),
            b.f (i+j) (HA.tensorIn C V (i+j) i j rfl (y ⊗ₜ[R] z))) :
              ↥(B'.X (i+j+1)) × ↥(C'.X (i+j))) := by
  exact ⟨adjoin u v a b h, incl_adjoin u v a b h, fun i j x y z =>
    adjoin_in u v a b h (i+j) i j rfl x y z⟩

end ImplicitAtlas.Full.VA
end
