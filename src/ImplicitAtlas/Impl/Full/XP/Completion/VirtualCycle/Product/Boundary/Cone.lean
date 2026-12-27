import ImplicitAtlas.Specs.Full.HA.HomotopyTensor
import ImplicitAtlas.Specs.Full.HA.GradedCoefficients

/-!
# Products of mapping cones of injective boundary maps

Pure homological algebra for the boundary and absolute versions of Pardon (6.3.3).  Given chain
maps `αA : A' → A`, `αB : B' → B`, `αP : P' → P` with `αP` degreewise injective, and a pairing
`p : A ⊗ B → P` whose restrictions to `A' ⊗ B` and to `A ⊗ B'` take values in the image of `αP`,
the two lifts `m₁`, `m₂` give the product `cone αA ⊗ cone αB → cone αP`,
`(x₁, y₁) ⊗ (x₂, y₂) ↦ (m₁ (x₁ ⊗ y₂) + (-1)^{|y₁|} m₂ (y₁ ⊗ x₂), p (y₁ ⊗ y₂))`.
-/

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Boundary

open ImplicitAtlas.Full

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R]

/-! ### Elementwise formulas -/

theorem chain_app {M N : HA.ComplexOf R} (f : M ⟶ N) (i j : ℤ) (x : M.X i) :
    N.d i j (f.f i x) = f.f j (M.d i j x) :=
  congrArg (fun k : M.X i ⟶ N.X j => k x) (f.comm i j)

theorem tmap_in {A A' B B' : HA.ComplexOf R} (f : A ⟶ A') (g : B ⟶ B') (n i j : ℤ)
    (h : i + j = n) (a : A.X i) (b : B.X j) :
    (HA.tensorMap f g).f n (HA.tensorIn A B n i j h (a ⊗ₜ[R] b)) =
      HA.tensorIn A' B' n i j h (f.f i a ⊗ₜ[R] g.f j b) :=
  HA.tensorMapAux_in f g n i j h a b

theorem tensor_d_in (A B : HA.ComplexOf R) (n i j : ℤ) (h : i + j = n) (a : A.X i) (b : B.X j) :
    (HA.tensorCx A B).d n (n + 1) (HA.tensorIn A B n i j h (a ⊗ₜ[R] b)) =
      HA.tensorIn A B (n + 1) (i + 1) j (by omega) (A.d i (i + 1) a ⊗ₜ[R] b) +
        HA.shiftSign R i •
          HA.tensorIn A B (n + 1) i (j + 1) (by omega) (a ⊗ₜ[R] B.d j (j + 1) b) := by
  rw [HA.tensorCx_d]
  exact HA.tensorD_in A B n i j h a b

/-! ### Lifting through a degreewise injective chain map -/

section Lift

variable {M L N : HA.ComplexOf R} (f : M ⟶ N) (g : L ⟶ N)
  (hg : ∀ n, Function.Injective (g.f n))
  (h : ∀ n (x : M.X n), ∃ w : L.X n, g.f n w = f.f n x)

def liftLin (n : ℤ) : ↥(M.X n) →ₗ[R] ↥(L.X n) :=
  (LinearEquiv.ofInjective (g.f n).hom (hg n)).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict (LinearMap.range (g.f n).hom) (f.f n).hom (fun x => h n x)

theorem liftLin_spec (n : ℤ) (x : M.X n) : g.f n (liftLin f g hg h n x) = f.f n x :=
  congrArg Subtype.val ((LinearEquiv.ofInjective (g.f n).hom (hg n)).apply_symm_apply
    ⟨f.f n x, h n x⟩)

def liftCx : M ⟶ L where
  f n := ModuleCat.ofHom (liftLin f g hg h n)
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply hg j
    show g.f j (L.d i j (liftLin f g hg h i x)) = g.f j (liftLin f g hg h j (M.d i j x))
    rw [← chain_app g, liftLin_spec, liftLin_spec, chain_app f]

theorem liftCx_fac : liftCx f g hg h ≫ g = f := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact liftLin_spec f g hg h n x

end Lift

theorem cancel_inj {M L N : HA.ComplexOf R} (g : L ⟶ N) (hg : ∀ n, Function.Injective (g.f n))
    {a b : M ⟶ L} (h : a ≫ g = b ≫ g) : a = b := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply hg n
  exact congrArg (fun k : M ⟶ N => k.f n x) h

theorem tensor_range {A B L T : HA.ComplexOf R} (f : HA.tensorCx A B ⟶ T) (g : L ⟶ T)
    (h : ∀ (i j n : ℤ) (hij : i + j = n) (x : A.X i) (y : B.X j),
      ∃ w : L.X n, g.f n w = f.f n (HA.tensorIn A B n i j hij (x ⊗ₜ[R] y)))
    (n : ℤ) (z : (HA.tensorCx A B).X n) : ∃ w : L.X n, g.f n w = f.f n z := by
  let F : HA.tensorTerm A B n →ₗ[R] ↥(T.X n) := (f.f n).hom
  have key : ∀ z : HA.tensorTerm A B n, F z ∈ LinearMap.range (g.f n).hom := by
    intro z
    refine DirectSum.induction_on z ?_ ?_ ?_
    · rw [map_zero]
      exact Submodule.zero_mem _
    · rintro ⟨⟨i, j⟩, hij⟩ t
      change F (HA.tensorIn A B n i j hij t) ∈ LinearMap.range (g.f n).hom
      refine TensorProduct.induction_on t ?_ ?_ ?_
      · rw [map_zero, map_zero]
        exact Submodule.zero_mem _
      · intro x y
        obtain ⟨w, hw⟩ := h i j n hij x y
        exact ⟨w, hw⟩
      · intro a b ha hb
        rw [map_add, map_add]
        exact Submodule.add_mem _ ha hb
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
  obtain ⟨w, hw⟩ := key z
  exact ⟨w, hw⟩

/-! ### The product of the cones -/

section Cone

def cfst {A' A : HA.ComplexOf R} (α : A' ⟶ A) (i : ℤ) :
    ↥((HA.cone α).X i) →ₗ[R] ↥(A'.X (i + 1)) :=
  LinearMap.fst R ↥(A'.X (i + 1)) ↥(A.X i)

def csnd {A' A : HA.ComplexOf R} (α : A' ⟶ A) (i : ℤ) : ↥((HA.cone α).X i) →ₗ[R] ↥(A.X i) :=
  LinearMap.snd R ↥(A'.X (i + 1)) ↥(A.X i)

theorem cfst_d {A' A : HA.ComplexOf R} (α : A' ⟶ A) (i : ℤ) (u : (HA.cone α).X i) :
    cfst α (i + 1) ((HA.cone α).d i (i + 1) u) =
      -(A'.d (i + 1) (i + 1 + 1) (cfst α i u)) := by
  rw [HA.cone_d]
  show HA.shiftSign R 1 • A'.d (i + 1) (i + 1 + 1) (cfst α i u) = _
  rw [HA.shiftSign_one, neg_one_smul]

theorem csnd_d {A' A : HA.ComplexOf R} (α : A' ⟶ A) (i : ℤ) (u : (HA.cone α).X i) :
    csnd α (i + 1) ((HA.cone α).d i (i + 1) u) =
      α.f (i + 1) (cfst α i u) + A.d i (i + 1) (csnd α i u) := by
  rw [HA.cone_d]
  rfl

variable {A' A B' B P' P : HA.ComplexOf R} (αA : A' ⟶ A) (αB : B' ⟶ B) (αP : P' ⟶ P)
  (p : HA.tensorCx A B ⟶ P) (hP : ∀ n, Function.Injective (αP.f n))
  (h₁ : ∀ (i j n : ℤ) (hij : i + j = n) (x : A'.X i) (y : B.X j), ∃ w : P'.X n,
    αP.f n w = p.f n (HA.tensorIn A B n i j hij (αA.f i x ⊗ₜ[R] y)))
  (h₂ : ∀ (i j n : ℤ) (hij : i + j = n) (x : A.X i) (y : B'.X j), ∃ w : P'.X n,
    αP.f n w = p.f n (HA.tensorIn A B n i j hij (x ⊗ₜ[R] αB.f j y)))

/-- The lift of `p ∘ (αA ⊗ 1)` through `αP`. -/
def m₁ : HA.tensorCx A' B ⟶ P' :=
  liftCx (HA.tensorMap αA (𝟙 B) ≫ p) αP hP
    (tensor_range _ _ (fun i j n hij x y => by
      obtain ⟨w, hw⟩ := h₁ i j n hij x y
      exact ⟨w, hw.trans (congrArg (p.f n) (tmap_in αA (𝟙 B) n i j hij x y)).symm⟩))

/-- The lift of `p ∘ (1 ⊗ αB)` through `αP`. -/
def m₂ : HA.tensorCx A B' ⟶ P' :=
  liftCx (HA.tensorMap (𝟙 A) αB ≫ p) αP hP
    (tensor_range _ _ (fun i j n hij x y => by
      obtain ⟨w, hw⟩ := h₂ i j n hij x y
      exact ⟨w, hw.trans (congrArg (p.f n) (tmap_in (𝟙 A) αB n i j hij x y)).symm⟩))

theorem m₁_fac : m₁ αA αP p hP h₁ ≫ αP = HA.tensorMap αA (𝟙 B) ≫ p := liftCx_fac _ _ _ _

theorem m₂_fac : m₂ αB αP p hP h₂ ≫ αP = HA.tensorMap (𝟙 A) αB ≫ p := liftCx_fac _ _ _ _

theorem m₁_in (i j n : ℤ) (hij : i + j = n) (x : A'.X i) (y : B.X j) :
    αP.f n ((m₁ αA αP p hP h₁).f n (HA.tensorIn A' B n i j hij (x ⊗ₜ[R] y))) =
      p.f n (HA.tensorIn A B n i j hij (αA.f i x ⊗ₜ[R] y)) :=
  (liftLin_spec _ _ _ _ n _).trans (congrArg (p.f n) (tmap_in αA (𝟙 B) n i j hij x y))

theorem m₂_in (i j n : ℤ) (hij : i + j = n) (x : A.X i) (y : B'.X j) :
    αP.f n ((m₂ αB αP p hP h₂).f n (HA.tensorIn A B' n i j hij (x ⊗ₜ[R] y))) =
      p.f n (HA.tensorIn A B n i j hij (x ⊗ₜ[R] αB.f j y)) :=
  (liftLin_spec _ _ _ _ n _).trans (congrArg (p.f n) (tmap_in (𝟙 A) αB n i j hij x y))

theorem cross (i j n : ℤ) (hij : i + j = n) (x : A'.X i) (y : B'.X j) :
    (m₁ αA αP p hP h₁).f n (HA.tensorIn A' B n i j hij (x ⊗ₜ[R] αB.f j y)) =
      (m₂ αB αP p hP h₂).f n (HA.tensorIn A B' n i j hij (αA.f i x ⊗ₜ[R] y)) := by
  apply hP n
  rw [m₁_in, m₂_in]

def coneProdLin (n : ℤ) :
    HA.tensorTerm (HA.cone αA) (HA.cone αB) n →ₗ[R] (↥(P'.X (n + 1)) × ↥(P.X n)) :=
  DirectSum.toModule R (HA.TensorIdx n) (↥(P'.X (n + 1)) × ↥(P.X n)) fun ij =>
    LinearMap.prod
      (((m₁ αA αP p hP h₁).f (n + 1)).hom ∘ₗ
          HA.tensorIn A' B (n + 1) (ij.1.1 + 1) ij.1.2 (by have := ij.2; omega) ∘ₗ
            TensorProduct.map (cfst αA ij.1.1) (csnd αB ij.1.2) +
        HA.shiftSign R ij.1.1 •
          (((m₂ αB αP p hP h₂).f (n + 1)).hom ∘ₗ
            HA.tensorIn A B' (n + 1) ij.1.1 (ij.1.2 + 1) (by have := ij.2; omega) ∘ₗ
              TensorProduct.map (csnd αA ij.1.1) (cfst αB ij.1.2)))
      ((p.f n).hom ∘ₗ HA.tensorIn A B n ij.1.1 ij.1.2 ij.2 ∘ₗ
        TensorProduct.map (csnd αA ij.1.1) (csnd αB ij.1.2))

theorem coneProdLin_in (n i j : ℤ) (hij : i + j = n) (u : (HA.cone αA).X i)
    (v : (HA.cone αB).X j) :
    coneProdLin αA αB αP p hP h₁ h₂ n
        (HA.tensorIn (HA.cone αA) (HA.cone αB) n i j hij (u ⊗ₜ[R] v)) =
      ((m₁ αA αP p hP h₁).f (n + 1)
            (HA.tensorIn A' B (n + 1) (i + 1) j (by omega) (cfst αA i u ⊗ₜ[R] csnd αB j v)) +
          HA.shiftSign R i • (m₂ αB αP p hP h₂).f (n + 1)
            (HA.tensorIn A B' (n + 1) i (j + 1) (by omega) (csnd αA i u ⊗ₜ[R] cfst αB j v)),
        p.f n (HA.tensorIn A B n i j hij (csnd αA i u ⊗ₜ[R] csnd αB j v))) := by
  unfold coneProdLin
  unfold HA.tensorIn
  rw [DirectSum.toModule_lof]
  rfl

theorem coneProd_comm (n : ℤ) (z : HA.tensorTerm (HA.cone αA) (HA.cone αB) n) :
    (HA.cone αP).d n (n + 1) (coneProdLin αA αB αP p hP h₁ h₂ n z) =
      coneProdLin αA αB αP p hP h₁ h₂ (n + 1)
        (HA.tensorD (HA.cone αA) (HA.cone αB) n z) := by
  have key : ((HA.cone αP).d n (n + 1)).hom ∘ₗ coneProdLin αA αB αP p hP h₁ h₂ n =
      coneProdLin αA αB αP p hP h₁ h₂ (n + 1) ∘ₗ HA.tensorD (HA.cone αA) (HA.cone αB) n := by
    refine DirectSum.linearMap_ext R fun ⟨⟨a, b⟩, hab⟩ => ?_
    refine TensorProduct.ext' fun u v => ?_
    change (HA.cone αP).d n (n + 1) (coneProdLin αA αB αP p hP h₁ h₂ n
        (HA.tensorIn (HA.cone αA) (HA.cone αB) n a b hab (u ⊗ₜ[R] v))) =
      coneProdLin αA αB αP p hP h₁ h₂ (n + 1) (HA.tensorD (HA.cone αA) (HA.cone αB) n
        (HA.tensorIn (HA.cone αA) (HA.cone αB) n a b hab (u ⊗ₜ[R] v)))
    have hs : HA.shiftSign R a * HA.shiftSign R a = 1 := by
      unfold HA.shiftSign
      split <;> simp
    rw [coneProdLin_in, HA.tensorD_in, map_add, map_smul, coneProdLin_in, coneProdLin_in,
      cfst_d, csnd_d, cfst_d, csnd_d, HA.cone_d]
    refine Prod.ext ?_ ?_
    · change HA.shiftSign R 1 • P'.d (n + 1) (n + 1 + 1)
          ((m₁ αA αP p hP h₁).f (n + 1) (HA.tensorIn A' B (n + 1) (a + 1) b (by omega)
              (cfst αA a u ⊗ₜ[R] csnd αB b v)) +
            HA.shiftSign R a • (m₂ αB αP p hP h₂).f (n + 1)
              (HA.tensorIn A B' (n + 1) a (b + 1) (by omega)
                (csnd αA a u ⊗ₜ[R] cfst αB b v))) = _
      rw [map_add, map_smul, chain_app, chain_app, tensor_d_in, tensor_d_in]
      have hc := cross αA αB αP p hP h₁ h₂ (a + 1) (b + 1) (n + 1 + 1) (by omega)
        (cfst αA a u) (cfst αB b v)
      simp only [Prod.fst_add, Prod.smul_fst, HA.shiftSign_one, HA.shiftSign_succ,
        TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.neg_tmul,
        TensorProduct.tmul_neg, map_add, map_neg, map_smul, hc, smul_add, smul_neg,
        neg_smul, one_smul, neg_add_rev, neg_neg, smul_smul, hs]
      simp only [neg_smul, one_smul, neg_mul, one_mul, neg_neg, smul_neg]
      abel
    · change αP.f (n + 1)
          ((m₁ αA αP p hP h₁).f (n + 1) (HA.tensorIn A' B (n + 1) (a + 1) b (by omega)
              (cfst αA a u ⊗ₜ[R] csnd αB b v)) +
            HA.shiftSign R a • (m₂ αB αP p hP h₂).f (n + 1)
              (HA.tensorIn A B' (n + 1) a (b + 1) (by omega)
                (csnd αA a u ⊗ₜ[R] cfst αB b v))) +
          P.d n (n + 1) (p.f n (HA.tensorIn A B n a b hab (csnd αA a u ⊗ₜ[R] csnd αB b v))) = _
      rw [map_add, map_smul, m₁_in, m₂_in, chain_app, tensor_d_in]
      simp only [Prod.snd_add, Prod.smul_snd, TensorProduct.add_tmul, TensorProduct.tmul_add,
        map_add, map_smul, smul_add]
      abel
  exact LinearMap.congr_fun key z

/-- The product `cone αA ⊗ cone αB → cone αP`. -/
def coneProd : HA.tensorCx (HA.cone αA) (HA.cone αB) ⟶ HA.cone αP where
  f n := ModuleCat.ofHom (coneProdLin αA αB αP p hP h₁ h₂ n)
  comm' i j hij := by
    rw [ComplexShape.up_Rel] at hij
    subst hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    rw [HA.tensorCx_d]
    exact coneProd_comm αA αB αP p hP h₁ h₂ i z

theorem coneProd_in (n i j : ℤ) (hij : i + j = n) (u : (HA.cone αA).X i)
    (v : (HA.cone αB).X j) :
    (coneProd αA αB αP p hP h₁ h₂).f n
        (HA.tensorIn (HA.cone αA) (HA.cone αB) n i j hij (u ⊗ₜ[R] v)) =
      coneProdLin αA αB αP p hP h₁ h₂ n
        (HA.tensorIn (HA.cone αA) (HA.cone αB) n i j hij (u ⊗ₜ[R] v)) := rfl

/-- On the relative parts the product of the cones is `p`. -/
theorem coneProd_incl :
    HA.tensorMap (HA.coneIncl αA) (HA.coneIncl αB) ≫ coneProd αA αB αP p hP h₁ h₂ =
      p ≫ HA.coneIncl αP := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  change coneProdLin αA αB αP p hP h₁ h₂ n ∘ₗ
      HA.tensorMapAux (HA.coneIncl αA) (HA.coneIncl αB) n =
    ((HA.coneIncl αP).f n).hom ∘ₗ (p.f n).hom
  refine DirectSum.linearMap_ext R fun ⟨⟨a, b⟩, hab⟩ => ?_
  refine TensorProduct.ext' fun x y => ?_
  change coneProdLin αA αB αP p hP h₁ h₂ n (HA.tensorMapAux (HA.coneIncl αA) (HA.coneIncl αB) n
      (HA.tensorIn A B n a b hab (x ⊗ₜ[R] y))) =
    (HA.coneIncl αP).f n (p.f n (HA.tensorIn A B n a b hab (x ⊗ₜ[R] y)))
  rw [HA.tensorMapAux_in, coneProdLin_in]
  refine Prod.ext ?_ rfl
  change (m₁ αA αP p hP h₁).f (n + 1)
        (HA.tensorIn A' B (n + 1) (a + 1) b (by omega) ((0 : A'.X (a + 1)) ⊗ₜ[R] y)) +
      HA.shiftSign R a • (m₂ αB αP p hP h₂).f (n + 1)
        (HA.tensorIn A B' (n + 1) a (b + 1) (by omega) (x ⊗ₜ[R] (0 : B'.X (b + 1)))) = 0
  rw [TensorProduct.zero_tmul, TensorProduct.tmul_zero]
  simp only [map_zero, smul_zero, add_zero]

end Cone

/-! ### Naturality -/

section Natural

variable {A' A B' B P' P : HA.ComplexOf R} {αA : A' ⟶ A} {αB : B' ⟶ B} {αP : P' ⟶ P}
  {p : HA.tensorCx A B ⟶ P} {hP : ∀ n, Function.Injective (αP.f n)}
  {h₁ : ∀ (i j n : ℤ) (hij : i + j = n) (x : A'.X i) (y : B.X j), ∃ w : P'.X n,
    αP.f n w = p.f n (HA.tensorIn A B n i j hij (αA.f i x ⊗ₜ[R] y))}
  {h₂ : ∀ (i j n : ℤ) (hij : i + j = n) (x : A.X i) (y : B'.X j), ∃ w : P'.X n,
    αP.f n w = p.f n (HA.tensorIn A B n i j hij (x ⊗ₜ[R] αB.f j y))}
  {C' C D' D Q' Q : HA.ComplexOf R} {αC : C' ⟶ C} {αD : D' ⟶ D} {αQ : Q' ⟶ Q}
  {q : HA.tensorCx C D ⟶ Q} {hQ : ∀ n, Function.Injective (αQ.f n)}
  {k₁ : ∀ (i j n : ℤ) (hij : i + j = n) (x : C'.X i) (y : D.X j), ∃ w : Q'.X n,
    αQ.f n w = q.f n (HA.tensorIn C D n i j hij (αC.f i x ⊗ₜ[R] y))}
  {k₂ : ∀ (i j n : ℤ) (hij : i + j = n) (x : C.X i) (y : D'.X j), ∃ w : Q'.X n,
    αQ.f n w = q.f n (HA.tensorIn C D n i j hij (x ⊗ₜ[R] αD.f j y))}
  {a' : A' ⟶ C'} {a : A ⟶ C} {b' : B' ⟶ D'} {b : B ⟶ D} {c' : P' ⟶ Q'} {c : P ⟶ Q}

theorem m₁_natural (sa : a' ≫ αC = αA ≫ a) (sc : c' ≫ αQ = αP ≫ c)
    (hp : HA.tensorMap a b ≫ q = p ≫ c) :
    HA.tensorMap a' b ≫ m₁ αC αQ q hQ k₁ = m₁ αA αP p hP h₁ ≫ c' := by
  apply cancel_inj αQ hQ
  rw [Category.assoc, Category.assoc, m₁_fac, sc, ← Category.assoc (m₁ αA αP p hP h₁), m₁_fac,
    Category.assoc, ← hp, ← Category.assoc, ← Category.assoc, ← HA.tensorMap_comp,
    ← HA.tensorMap_comp, sa, Category.comp_id, Category.id_comp]

theorem m₂_natural (sb : b' ≫ αD = αB ≫ b) (sc : c' ≫ αQ = αP ≫ c)
    (hp : HA.tensorMap a b ≫ q = p ≫ c) :
    HA.tensorMap a b' ≫ m₂ αD αQ q hQ k₂ = m₂ αB αP p hP h₂ ≫ c' := by
  apply cancel_inj αQ hQ
  rw [Category.assoc, Category.assoc, m₂_fac, sc, ← Category.assoc (m₂ αB αP p hP h₂), m₂_fac,
    Category.assoc, ← hp, ← Category.assoc, ← Category.assoc, ← HA.tensorMap_comp,
    ← HA.tensorMap_comp, sb, Category.comp_id, Category.id_comp]

theorem coneProd_natural {F : HA.cone αA ⟶ HA.cone αC} {G : HA.cone αB ⟶ HA.cone αD}
    {H : HA.cone αP ⟶ HA.cone αQ}
    (hF₁ : ∀ i u, cfst αC i (F.f i u) = a'.f (i + 1) (cfst αA i u))
    (hF₂ : ∀ i u, csnd αC i (F.f i u) = a.f i (csnd αA i u))
    (hG₁ : ∀ i u, cfst αD i (G.f i u) = b'.f (i + 1) (cfst αB i u))
    (hG₂ : ∀ i u, csnd αD i (G.f i u) = b.f i (csnd αB i u))
    (hH₁ : ∀ i u, cfst αQ i (H.f i u) = c'.f (i + 1) (cfst αP i u))
    (hH₂ : ∀ i u, csnd αQ i (H.f i u) = c.f i (csnd αP i u))
    (sa : a' ≫ αC = αA ≫ a) (sb : b' ≫ αD = αB ≫ b) (sc : c' ≫ αQ = αP ≫ c)
    (hp : HA.tensorMap a b ≫ q = p ≫ c) :
    HA.tensorMap F G ≫ coneProd αC αD αQ q hQ k₁ k₂ =
      coneProd αA αB αP p hP h₁ h₂ ≫ H := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  change coneProdLin αC αD αQ q hQ k₁ k₂ n ∘ₗ HA.tensorMapAux F G n =
    (H.f n).hom ∘ₗ coneProdLin αA αB αP p hP h₁ h₂ n
  refine DirectSum.linearMap_ext R fun ⟨⟨i, j⟩, hij⟩ => ?_
  refine TensorProduct.ext' fun u v => ?_
  change coneProdLin αC αD αQ q hQ k₁ k₂ n (HA.tensorMapAux F G n
      (HA.tensorIn (HA.cone αA) (HA.cone αB) n i j hij (u ⊗ₜ[R] v))) =
    H.f n (coneProdLin αA αB αP p hP h₁ h₂ n
      (HA.tensorIn (HA.cone αA) (HA.cone αB) n i j hij (u ⊗ₜ[R] v)))
  have e₁ : ∀ (t : (HA.tensorCx A' B).X (n + 1)),
      (m₁ αC αQ q hQ k₁).f (n + 1) ((HA.tensorMap a' b).f (n + 1) t) =
        c'.f (n + 1) ((m₁ αA αP p hP h₁).f (n + 1) t) := fun t =>
    congrArg (fun k : HA.tensorCx A' B ⟶ Q' => k.f (n + 1) t)
      (m₁_natural (hP := hP) (h₁ := h₁) (hQ := hQ) (k₁ := k₁) sa sc hp)
  have e₂ : ∀ (t : (HA.tensorCx A B').X (n + 1)),
      (m₂ αD αQ q hQ k₂).f (n + 1) ((HA.tensorMap a b').f (n + 1) t) =
        c'.f (n + 1) ((m₂ αB αP p hP h₂).f (n + 1) t) := fun t =>
    congrArg (fun k : HA.tensorCx A B' ⟶ Q' => k.f (n + 1) t)
      (m₂_natural (hP := hP) (h₂ := h₂) (hQ := hQ) (k₂ := k₂) sb sc hp)
  have e₃ : ∀ (t : (HA.tensorCx A B).X n),
      q.f n ((HA.tensorMap a b).f n t) = c.f n (p.f n t) := fun t =>
    congrArg (fun k : HA.tensorCx A B ⟶ Q => k.f n t) hp
  have x₁ : ∀ t, cfst αQ n (H.f n t) = c'.f (n + 1) (cfst αP n t) := hH₁ n
  have x₂ : ∀ t, csnd αQ n (H.f n t) = c.f n (csnd αP n t) := hH₂ n
  rw [HA.tensorMapAux_in, coneProdLin_in, coneProdLin_in]
  refine Prod.ext ?_ ?_
  · refine Eq.trans ?_ (x₁ _).symm
    change (m₁ αC αQ q hQ k₁).f (n + 1) (HA.tensorIn C' D (n + 1) (i + 1) j (by omega)
          (cfst αC i (F.f i u) ⊗ₜ[R] csnd αD j (G.f j v))) +
        HA.shiftSign R i • (m₂ αD αQ q hQ k₂).f (n + 1)
          (HA.tensorIn C D' (n + 1) i (j + 1) (by omega)
            (csnd αC i (F.f i u) ⊗ₜ[R] cfst αD j (G.f j v))) =
      c'.f (n + 1) ((m₁ αA αP p hP h₁).f (n + 1) (HA.tensorIn A' B (n + 1) (i + 1) j (by omega)
            (cfst αA i u ⊗ₜ[R] csnd αB j v)) +
          HA.shiftSign R i • (m₂ αB αP p hP h₂).f (n + 1)
            (HA.tensorIn A B' (n + 1) i (j + 1) (by omega) (csnd αA i u ⊗ₜ[R] cfst αB j v)))
    rw [hF₁, hF₂, hG₁, hG₂, ← tmap_in a' b, ← tmap_in a b', e₁, e₂, map_add, map_smul]
  · refine Eq.trans ?_ (x₂ _).symm
    change q.f n (HA.tensorIn C D n i j hij
          (csnd αC i (F.f i u) ⊗ₜ[R] csnd αD j (G.f j v))) =
      c.f n (p.f n (HA.tensorIn A B n i j hij (csnd αA i u ⊗ₜ[R] csnd αB j v)))
    rw [hF₂, hG₂, ← tmap_in a b, e₃]

end Natural

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Boundary
end
