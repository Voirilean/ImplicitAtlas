import ImplicitAtlas.Specs.Full.DR.ExtensionOfScalars
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.Bounded.Result
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SignsAndCones.Basic

/-!
# Change of coefficients for K-projective models (Pardon, Definitions 4.2.7 and 5.4.2)

A K-projective complex lifts maps along quasi-isomorphisms, so a model of a bounded above free
complex is a homotopy equivalence.  Homotopy equivalences survive any extension of scalars, hence
no flatness is needed.
-/

open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.DR.Scalars
open ImplicitAtlas.Full.DR.HomProduct

variable {R : Type} [CommRing R]

/-! ### The mapping cone -/

section Cone
variable {Q C : Cochains R} (s : Q ⟶ C)

def coneD (i : ℤ) : (Q.X (i+1) × C.X i) →ₗ[R] (Q.X (i+1+1) × C.X (i+1)) :=
  LinearMap.prod (-((Q.d (i+1) (i+1+1)).hom.comp (LinearMap.fst R _ _)))
    ((s.f (i+1)).hom.comp (LinearMap.fst R _ _) + (C.d i (i+1)).hom.comp (LinearMap.snd R _ _))

def cone : Cochains R :=
  CochainComplex.of (fun i => ModuleCat.of R (Q.X (i+1) × C.X i))
    (fun i => ModuleCat.ofHom (coneD s i)) (fun i => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      rintro ⟨q, c⟩
      change coneD s (i+1) (coneD s i (q, c)) = 0
      refine Prod.ext ?_ ?_
      · change -(Q.d (i+1+1) (i+1+1+1) (-(Q.d (i+1) (i+1+1) q))) = 0
        rw [map_neg, neg_neg, d2]
      · change s.f (i+1+1) (-(Q.d (i+1) (i+1+1) q)) +
          C.d (i+1) (i+1+1) (s.f (i+1) q + C.d i (i+1) c) = 0
        rw [map_neg, map_add, d2, add_zero, d_map, neg_add_cancel])

def coneFst (j : ℤ) : (cone s).X j →ₗ[R] Q.X (j+1) := LinearMap.fst R (Q.X (j+1)) (C.X j)
def coneSnd (j : ℤ) : (cone s).X j →ₗ[R] C.X j := LinearMap.snd R (Q.X (j+1)) (C.X j)
def conePair (j : ℤ) (q : Q.X (j+1)) (c : C.X j) : (cone s).X j := (q, c)

theorem cone_ext {j : ℤ} {x y : (cone s).X j} (h₁ : coneFst s j x = coneFst s j y)
    (h₂ : coneSnd s j x = coneSnd s j y) : x = y := Prod.ext h₁ h₂

theorem cone_d (j : ℤ) : (cone s).d j (j+1) = ModuleCat.ofHom (coneD s j) :=
  CochainComplex.of_d _ _ _ j

theorem fst_d (j : ℤ) (x : (cone s).X j) :
    coneFst s (j+1) ((cone s).d j (j+1) x) = -(Q.d (j+1) (j+1+1) (coneFst s j x)) := by
  rw [cone_d]; rfl

theorem snd_d (j : ℤ) (x : (cone s).X j) :
    coneSnd s (j+1) ((cone s).d j (j+1) x) =
      s.f (j+1) (coneFst s j x) + C.d j (j+1) (coneSnd s j x) := by
  rw [cone_d]; rfl

theorem cone_acyclic (hs : HA.isQuasiIso s) :
    ∀ n : ℤ, Subsingleton ((cone s).homology n) := by
  obtain ⟨hinj, hsurj⟩ := (HA.quasi_iff_cycle_criteria s).1 hs
  have key : ∀ (i : ℤ) (x : (cone s).X (i+1)), (cone s).d (i+1) (i+1+1) x = 0 →
      ∃ y : (cone s).X i, (cone s).d i (i+1) y = x := by
    intro i x hx
    set q := coneFst s (i+1) x with hq
    set c := coneSnd s (i+1) x with hc
    have h1 : Q.d (i+1+1) (i+1+1+1) q = 0 := by
      have h := fst_d s (i+1) x
      rw [hx, map_zero] at h
      exact neg_eq_zero.1 h.symm
    have h2 : s.f (i+1+1) q + C.d (i+1) (i+1+1) c = 0 := by
      have h := snd_d s (i+1) x
      rw [hx, map_zero] at h
      exact h.symm
    obtain ⟨q0, hq0⟩ := hinj (i+1+1) q h1
      ⟨move C (show i+1 = i+1+1-1 by omega) (-c), by
        rw [d_move, map_neg]
        exact neg_eq_of_add_eq_zero_left h2⟩
    let q1 : Q.X (i+1) := move Q (show i+1+1-1 = i+1 by omega) q0
    have hq1 : Q.d (i+1) (i+1+1) q1 = q := by rw [d_move]; exact hq0
    have h3 : C.d (i+1) (i+1+1) (s.f (i+1) q1 + c) = 0 := by
      rw [map_add, d_map, hq1]
      exact h2
    obtain ⟨a, ha, b, hb⟩ := hsurj (i+1) _ h3
    let b1 : C.X i := move C (show i+1-1 = i by omega) b
    have hb1 : C.d i (i+1) b1 = C.d (i+1-1) (i+1) b := d_move _ _ _ _
    refine ⟨conePair s i (a - q1) b1, cone_ext s ?_ ?_⟩
    · rw [fst_d]
      change -(Q.d (i+1) (i+1+1) (a - q1)) = q
      rw [map_sub, ha, hq1, zero_sub, neg_neg]
    · rw [snd_d]
      change s.f (i+1) (a - q1) + C.d i (i+1) b1 = c
      rw [map_sub, hb1, sub_add_eq_add_sub, hb, add_sub_cancel_left]
  intro n
  obtain ⟨i, rfl⟩ : ∃ i : ℤ, n = i+1 := ⟨n-1, by omega⟩
  have h0 : ∀ a : (cone s).homology (i+1), a = 0 := by
    intro a
    obtain ⟨z, rfl⟩ := HA.class_surj_int (cone s) (i+1) a
    rw [kernel_iff]
    obtain ⟨y, hy⟩ := key i _ (HA.cycle_closed_int (cone s) (i+1) z)
    refine ⟨move (cone s) (show i = i+1-1 by omega) y, ?_⟩
    rw [d_move]
    exact hy
  exact ⟨fun a b => by rw [h0 a, h0 b]⟩

end Cone

/-! ### Lifting along quasi-isomorphisms -/

theorem lift_of_quasi {P Q C : Cochains R} (hP : isKProjective P) (s : Q ⟶ C)
    (hs : HA.isQuasiIso s) (f : P ⟶ C) : ∃ g : P ⟶ Q, Homotopic (g ≫ s) f := by
  let incl : P ⟶ cone s :=
    { f := fun i => ModuleCat.ofHom
        (LinearMap.prod (0 : P.X i →ₗ[R] Q.X (i+1)) (f.f i).hom)
      comm' := by
        intro i j h
        rw [ComplexShape.up_Rel] at h
        subst h
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change (cone s).d i (i+1) (conePair s i 0 (f.f i x)) =
          conePair s (i+1) 0 (f.f (i+1) (P.d i (i+1) x))
        refine cone_ext s ?_ ?_
        · rw [fst_d]
          change -(Q.d (i+1) (i+1+1) 0) = 0
          rw [map_zero, neg_zero]
        · rw [snd_d]
          change s.f (i+1) 0 + C.d i (i+1) (f.f i x) = f.f (i+1) (P.d i (i+1) x)
          rw [map_zero, zero_add, d_map] }
  obtain ⟨h, e⟩ := hP (cone s) (cone_acyclic s hs) incl
  have E : ∀ (k : ℤ) (x : P.X (k+1)), incl.f (k+1) x =
      (cone s).d k (k+1) (h (k+1) k x) + h (k+1+1) (k+1) (P.d (k+1) (k+1+1) x) := by
    intro k x
    have aux : ∀ j : ℤ, j = k →
        (cone s).d j (k+1) (h (k+1) j x) = (cone s).d k (k+1) (h (k+1) k x) := by
      intro j hj; subst hj; rfl
    rw [e (k+1) x, aux (k+1-1) (by omega)]
  have E1 : ∀ (k : ℤ) (x : P.X (k+1)),
      coneFst s (k+1) (h (k+1+1) (k+1) (P.d (k+1) (k+1+1) x)) =
        Q.d (k+1) (k+1+1) (coneFst s k (h (k+1) k x)) := by
    intro k x
    have t := congrArg (coneFst s (k+1)) (E k x)
    rw [map_add, fst_d] at t
    change (0 : Q.X (k+1+1)) = _ at t
    exact (neg_add_eq_zero.1 t.symm).symm
  have E2 : ∀ (k : ℤ) (x : P.X (k+1)), f.f (k+1) x =
      s.f (k+1) (coneFst s k (h (k+1) k x)) + C.d k (k+1) (coneSnd s k (h (k+1) k x)) +
        coneSnd s (k+1) (h (k+1+1) (k+1) (P.d (k+1) (k+1+1) x)) := by
    intro k x
    have t := congrArg (coneSnd s (k+1)) (E k x)
    rw [map_add, snd_d] at t
    exact t
  let a : ∀ i : ℤ, P.X i →ₗ[R] Q.X i := fun i =>
    (move Q (show i-1+1 = i by omega)).comp ((coneFst s (i-1)).comp (h i (i-1)))
  have ha : ∀ (k : ℤ) (x : P.X (k+1)), a (k+1) x = coneFst s k (h (k+1) k x) := by
    intro k x
    have aux : ∀ (j : ℤ), j = k → ∀ e : j+1 = k+1,
        move Q e (coneFst s j (h (k+1) j x)) = coneFst s k (h (k+1) k x) := by
      intro j hj e; subst hj; rfl
    exact aux (k+1-1) (by omega) _
  let g : P ⟶ Q :=
    { f := fun i => ModuleCat.ofHom (a i)
      comm' := by
        intro i j hij
        rw [ComplexShape.up_Rel] at hij
        subst hij
        obtain ⟨k, rfl⟩ : ∃ k : ℤ, i = k+1 := ⟨i-1, by omega⟩
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change Q.d (k+1) (k+1+1) (a (k+1) x) = a (k+1+1) (P.d (k+1) (k+1+1) x)
        rw [ha, ha, E1] }
  refine ⟨g, fun i j => -((coneSnd s j).comp (h i j)), fun i x => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, i = k+1 := ⟨i-1, by omega⟩
  have aux : ∀ j : ℤ, j = k →
      C.d j (k+1) (coneSnd s j (h (k+1) j x)) =
        C.d k (k+1) (coneSnd s k (h (k+1) k x)) := by
    intro j hj; subst hj; rfl
  change s.f (k+1) (a (k+1) x) - f.f (k+1) x =
    C.d (k+1-1) (k+1) (-(coneSnd s (k+1-1) (h (k+1) (k+1-1) x))) +
      -(coneSnd s (k+1) (h (k+1+1) (k+1) (P.d (k+1) (k+1+1) x)))
  rw [map_neg, aux (k+1-1) (by omega), ha, E2 k x]
  abel

/-! ### Homotopy invariance -/

theorem homologyMap_homotopic {A B : Cochains R} {f g : A ⟶ B} (h : Homotopic f g) (n : ℤ) :
    HomologicalComplex.homologyMap f n = HomologicalComplex.homologyMap g n := by
  obtain ⟨H, e⟩ := h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  obtain ⟨z, rfl⟩ := HA.class_surj_int A n a
  change HomologicalComplex.homologyMap f n (A.homologyπ n z) =
    HomologicalComplex.homologyMap g n (A.homologyπ n z)
  rw [HA.map_class_int, HA.map_class_int, ← sub_eq_zero, ← map_sub, kernel_iff]
  refine ⟨H n (n-1) (A.iCycles n z), ?_⟩
  rw [map_sub, HA.map_cycle_int, HA.map_cycle_int]
  have t := e n (A.iCycles n z)
  rw [HA.cycle_closed_int, map_zero, add_zero] at t
  exact t.symm

theorem bijective_of_comp {A B : Cochains R} (u : A ⟶ B) (v : B ⟶ A)
    (h : Homotopic (u ≫ v) (𝟙 A)) (n : ℤ) :
    Function.LeftInverse (HomologicalComplex.homologyMap v n)
      (HomologicalComplex.homologyMap u n) := by
  intro x
  have e := homologyMap_homotopic h n
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at e
  exact congrArg (fun f : A.homology n ⟶ A.homology n => f x) e

/-- A quasi-isomorphism between K-projective complexes is a homotopy equivalence. -/
theorem homotopy_inverse {Q C : Cochains R} (hQ : isKProjective Q) (hC : isKProjective C)
    (s : Q ⟶ C) (hs : HA.isQuasiIso s) :
    ∃ g : C ⟶ Q, Homotopic (s ≫ g) (𝟙 Q) ∧ Homotopic (g ≫ s) (𝟙 C) := by
  obtain ⟨g, h1⟩ := lift_of_quasi hC s hs (𝟙 C)
  have hg : HA.isQuasiIso g := by
    intro n
    have l := bijective_of_comp g s h1 n
    refine ⟨l.injective, fun y => ⟨HomologicalComplex.homologyMap s n y, ?_⟩⟩
    exact (hs n).1 (l _)
  obtain ⟨s', h2⟩ := lift_of_quasi hQ g hg (𝟙 Q)
  refine ⟨g, ?_, h1⟩
  have e1 : KHom.mk (g ≫ s) = KHom.mk (𝟙 C) := KHom.mk_eq_mk.2 h1
  have e2 : KHom.mk (s' ≫ g) = KHom.mk (𝟙 Q) := KHom.mk_eq_mk.2 h2
  have e3 : KHom.mk s' = KHom.mk s := by
    calc KHom.mk s' = KHom.comp (KHom.mk s') (KHom.mk (𝟙 C)) := by
          rw [KHom.comp_mk, Category.comp_id]
      _ = KHom.comp (KHom.mk s') (KHom.mk (g ≫ s)) := by rw [e1]
      _ = KHom.comp (KHom.mk (s' ≫ g)) (KHom.mk s) := by
          rw [KHom.comp_mk, KHom.comp_mk, Category.assoc]
      _ = KHom.mk s := by rw [e2, KHom.comp_mk, Category.id_comp]
  apply KHom.mk_eq_mk.1
  rw [← KHom.comp_mk, ← e3, KHom.comp_mk]
  exact e2

theorem kProjective_of_retract {A B : Cochains R} (u : A ⟶ B) (v : B ⟶ A)
    (h : Homotopic (u ≫ v) (𝟙 A)) (hB : isKProjective B) : isKProjective A := by
  intro D hD f
  have h1 : nullChain (u ≫ (v ≫ f)) := nullChain_comp_left u (hB D hD (v ≫ f))
  have h2 : nullChain ((u ≫ v - 𝟙 A) ≫ f) := nullChain_comp_right h f
  have h3 := nullChain_add h1 (nullChain_neg h2)
  have e : u ≫ (v ≫ f) + -((u ≫ v - 𝟙 A) ≫ f) = f := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc]
    abel
  rwa [e] at h3

/-! ### Extension of scalars -/

variable (S : Type) [CommRing S] [Algebra R S]

theorem extend_homotopic {C D : Cochains R} (f g : C ⟶ D) (h : Homotopic f g) :
    Homotopic (extendMap S f) (extendMap S g) := by
  obtain ⟨H, e⟩ := h
  refine ⟨fun i j => (H i j).baseChange S, fun i x => ?_⟩
  have key : ((f.f i).hom - (g.f i).hom).baseChange S =
      ((D.d (i-1) i).hom.baseChange S).comp ((H i (i-1)).baseChange S) +
        ((H (i+1) i).baseChange S).comp ((C.d i (i+1)).hom.baseChange S) := by
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_add]
    congr 1
    exact LinearMap.ext (e i)
  rw [LinearMap.baseChange_sub] at key
  exact LinearMap.congr_fun key x

theorem extend_boundedAboveFree (C : Cochains R) (hC : BoundedAboveFree C) :
    BoundedAboveFree (extendComplex S C) := by
  obtain ⟨⟨N, hN⟩, hfree⟩ := hC
  refine ⟨⟨N, fun i hi => ?_⟩, fun i => ?_⟩
  · have := hN i hi
    have h0 : ∀ t : S ⊗[R] C.X i, t = 0 := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => rfl
      | tmul s x => rw [Subsingleton.elim x 0, TensorProduct.tmul_zero]
      | add x y hx hy => rw [hx, hy, add_zero]
    change Subsingleton (S ⊗[R] C.X i)
    exact ⟨fun a b => by rw [h0 a, h0 b]⟩
  · have := hfree i
    change Module.Free S (S ⊗[R] C.X i)
    infer_instance

theorem kProjective_of_free (C : Cochains R) (hC : BoundedAboveFree C) : isKProjective C := by
  refine Bounded.bounded_main R C hC.1 fun i => ?_
  have := hC.2 i
  exact Module.Projective.of_free

/-- Extension of scalars of models of bounded above free complexes. -/
theorem scalars_main (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    DerivedTensorComparisonStatement R S := by
  refine ⟨fun C hC => ?_, fun f g h => extend_homotopic S f g h⟩
  have hK := kProjective_of_free C hC
  have hE := extend_boundedAboveFree S C hC
  refine ⟨hK, hE, fun P => ?_⟩
  obtain ⟨g, h1, h2⟩ := homotopy_inverse P.kProjective hK P.toComplex P.quasi
  have k1 : Homotopic (extendMap S P.toComplex ≫ extendMap S g)
      (𝟙 (extendComplex S P.source)) := by
    have := extend_homotopic S _ _ h1
    rwa [show extendMap S (P.toComplex ≫ g) = extendMap S P.toComplex ≫ extendMap S g from
      (extendCochains S).map_comp _ _, show extendMap S (𝟙 P.source) =
      𝟙 (extendComplex S P.source) from (extendCochains S).map_id _] at this
  have k2 : Homotopic (extendMap S g ≫ extendMap S P.toComplex)
      (𝟙 (extendComplex S C)) := by
    have := extend_homotopic S _ _ h2
    rwa [show extendMap S (g ≫ P.toComplex) = extendMap S g ≫ extendMap S P.toComplex from
      (extendCochains S).map_comp _ _, show extendMap S (𝟙 C) =
      𝟙 (extendComplex S C) from (extendCochains S).map_id _] at this
  refine ⟨kProjective_of_retract _ _ k1 (kProjective_of_free _ hE), fun n => ?_⟩
  change Function.Bijective (HomologicalComplex.homologyMap (extendMap S P.toComplex) n)
  have l := bijective_of_comp _ _ k1 n
  have r := bijective_of_comp _ _ k2 n
  exact ⟨l.injective, r.surjective⟩

end ImplicitAtlas.Full.DR.Scalars
end
