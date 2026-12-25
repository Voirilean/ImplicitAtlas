import ImplicitAtlas.Impl.Full.XP.Completion.PCGluing.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.Proof

/-!
# Closure properties of homotopy `K`-sheaves

Transport of the sheaf condition along objectwise isomorphisms, closure under binary
biproducts (through the two-step filtration and `DescentStatement.extension`), and the
elementwise acyclicity of isomorphic complexes and biproducts.
-/

open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas ImplicitAtlas.Full
open scoped ZeroObject
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.PairSheaf

section Acyclic

variable {C D : CochainComplex (ModuleCat.{0} ℚ) ℤ}

theorem acy_iso (e : C ≅ D) (q : ℤ) (h : HA.AcyclicAt C q) : HA.AcyclicAt D q := by
  intro z hz
  have hid : ∀ (n : ℤ) (w : D.X n), e.hom.f n (e.inv.f n w) = w := fun n w => by
    have := congrArg (fun φ : D ⟶ D => φ.f n w) e.inv_hom_id
    exact this
  have hcomm : ∀ (φ : C ⟶ D) (i j : ℤ) (x : C.X i), φ.f j (C.d i j x) = D.d i j (φ.f i x) :=
    fun φ i j x => (ConcreteCategory.congr_hom (φ.comm i j) x).symm
  have hcomm' : ∀ (φ : D ⟶ C) (i j : ℤ) (x : D.X i), φ.f j (D.d i j x) = C.d i j (φ.f i x) :=
    fun φ i j x => (ConcreteCategory.congr_hom (φ.comm i j) x).symm
  obtain ⟨y, hy⟩ := h (e.inv.f q z) (by rw [← hcomm', hz, map_zero])
  exact ⟨e.hom.f (q - 1) y, by rw [← hcomm, hy, hid]⟩

theorem acy_biprod (q : ℤ) (hC : HA.AcyclicAt C q) (hD : HA.AcyclicAt D q) :
    HA.AcyclicAt (C ⊞ D) q := by
  intro z hz
  have hcomm : ∀ {E F : CochainComplex (ModuleCat.{0} ℚ) ℤ} (φ : E ⟶ F) (i j : ℤ) (x : E.X i),
      φ.f j (E.d i j x) = F.d i j (φ.f i x) :=
    fun φ i j x => (ConcreteCategory.congr_hom (φ.comm i j) x).symm
  obtain ⟨a, ha⟩ := hC ((biprod.fst : C ⊞ D ⟶ C).f q z) (by rw [← hcomm, hz, map_zero])
  obtain ⟨b, hb⟩ := hD ((biprod.snd : C ⊞ D ⟶ D).f q z) (by rw [← hcomm, hz, map_zero])
  refine ⟨(biprod.inl : C ⟶ C ⊞ D).f (q - 1) a + (biprod.inr : D ⟶ C ⊞ D).f (q - 1) b, ?_⟩
  rw [map_add, ← hcomm, ← hcomm, ha, hb]
  have ht := congrArg (fun φ : C ⊞ D ⟶ C ⊞ D => φ.f q z) (biprod.total (X := C) (Y := D))
  exact ht

end Acyclic

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- The sheaf condition is invariant under objectwise isomorphisms. -/
theorem ksheaf_of_iso (F G : KPresheaf X) (e : ∀ K, F.obj K ≅ G.obj K)
    (he : ∀ (K L : KSet X) (h : L.1 ⊆ K.1), F.res K L h ≫ (e L).hom = (e K).hom ≫ G.res K L h)
    (hF : F.isHomotopyKSheaf) : G.isHomotopyKSheaf := by
  let u : HA.KArrow (PCGluing.toHA F) (PCGluing.toHA G) :=
    ⟨fun K => (e K).hom, fun K L h => he K L h⟩
  have hu : HA.objectwiseIso u := fun K q => by
    have : IsIso (HomologicalComplex.homologyMap (e K).hom q) :=
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) q).mapIso
        (e K)).isIso_hom
    exact (ConcreteCategory.isIso_iff_bijective _).1 this
  have h := PCGluing.homK_of F hF
  have q := (ImplicitAtlas.Full.XP.descent_proved (R := ℚ) (X := X)).1 u hu
  exact PCGluing.isHomotopyKSheaf_of G ⟨q.1.1 h.1, q.2.1.1 h.2.1, q.2.2.1 h.2.2⟩

/-- The objectwise biproduct. -/
def prodK (F G : KPresheaf X) : KPresheaf X where
  obj K := F.obj K ⊞ G.obj K
  res K L h := biprod.map (F.res K L h) (G.res K L h)
  res_id K := by
    apply biprod.hom_ext <;> simp [F.res_id, G.res_id]
  res_comp K L M h g := by
    apply biprod.hom_ext <;> simp [← F.res_comp K L M h g, ← G.res_comp K L M h g]

def zeroK : HA.KComplex ℚ X where
  obj _ := 0
  res _ _ _ := 0
  res_id _ := (isZero_zero _).eq_of_src _ _
  res_comp _ _ _ _ _ := (isZero_zero _).eq_of_src _ _

section Prod

variable (F G : KPresheaf X)

def stageK : Fin 3 → HA.KComplex ℚ X
  | 0 => zeroK
  | 1 => PCGluing.toHA F
  | 2 => PCGluing.toHA (prodK F G)

def gradedK : Fin 2 → HA.KComplex ℚ X
  | 0 => PCGluing.toHA F
  | 1 => PCGluing.toHA G

def inc0 : HA.KArrow (zeroK : HA.KComplex ℚ X) (PCGluing.toHA F) :=
  ⟨fun _ => 0, fun _ _ _ => by
    change (0 : (0 : CochainComplex (ModuleCat.{0} ℚ) ℤ) ⟶ 0) ≫ 0 = 0 ≫ _
    rw [comp_zero, zero_comp]⟩

def inc1 : HA.KArrow (PCGluing.toHA F) (PCGluing.toHA (prodK F G)) :=
  ⟨fun K => (biprod.inl : F.obj K ⟶ F.obj K ⊞ G.obj K), fun K L h => by
    change F.res K L h ≫ biprod.inl = biprod.inl ≫ biprod.map (F.res K L h) (G.res K L h)
    rw [biprod.inl_map]⟩

def proj1 : HA.KArrow (PCGluing.toHA (prodK F G)) (PCGluing.toHA G) :=
  ⟨fun K => (biprod.snd : F.obj K ⊞ G.obj K ⟶ G.obj K), fun K L h => by
    change biprod.map (F.res K L h) (G.res K L h) ≫ biprod.snd = biprod.snd ≫ G.res K L h
    rw [biprod.map_snd]⟩

def incK : ∀ j : Fin 2, HA.KArrow (stageK F G j.castSucc) (stageK F G j.succ)
  | 0 => inc0 F
  | 1 => inc1 F G

def projK : ∀ j : Fin 2, HA.KArrow (stageK F G j.succ) (gradedK F G j)
  | 0 => HA.KArrow.id (PCGluing.toHA F)
  | 1 => proj1 F G

theorem zero_sub (n : ℤ) : Subsingleton ↥((0 : CochainComplex (ModuleCat.{0} ℚ) ℤ).X n) := by
  have h : IsZero ((0 : CochainComplex (ModuleCat.{0} ℚ) ℤ).X n) :=
    (HomologicalComplex.eval (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) n).map_isZero (isZero_zero _)
  refine ⟨fun a b => ?_⟩
  have e : ∀ x : ((0 : CochainComplex (ModuleCat.{0} ℚ) ℤ).X n), x = 0 := fun x =>
    congrArg (fun φ => φ x) (h.eq_of_src (𝟙 _) 0)
  rw [e a, e b]

theorem step_exact (j : Fin 2) : HA.kShortExact (incK F G j) (projK F G j) := by
  intro K n
  match j with
  | 0 =>
    have hz := zero_sub n
    refine ⟨fun a b _ => hz.elim a b, fun y => ?_, fun y => ⟨y, rfl⟩⟩
    constructor
    · intro hy
      exact ⟨(0 : ↥((0 : CochainComplex (ModuleCat.{0} ℚ) ℤ).X n)), (map_zero _).trans hy.symm⟩
    · rintro ⟨x, rfl⟩
      exact map_zero _
  | 1 =>
    have h1 : ∀ x : (F.obj K).X n, (biprod.fst : F.obj K ⊞ G.obj K ⟶ _).f n
        ((biprod.inl : F.obj K ⟶ F.obj K ⊞ G.obj K).f n x) = x := fun x =>
      congrArg (fun φ : F.obj K ⟶ F.obj K => φ.f n x) (biprod.inl_fst)
    have h2 : ∀ x : (G.obj K).X n, (biprod.snd : F.obj K ⊞ G.obj K ⟶ _).f n
        ((biprod.inr : G.obj K ⟶ F.obj K ⊞ G.obj K).f n x) = x := fun x =>
      congrArg (fun φ : G.obj K ⟶ G.obj K => φ.f n x) (biprod.inr_snd)
    refine ⟨Function.LeftInverse.injective h1, fun y => ?_, fun y => ⟨_, h2 y⟩⟩
    constructor
    · intro hy
      refine ⟨(biprod.fst : F.obj K ⊞ G.obj K ⟶ _).f n y, ?_⟩
      have ht := congrArg (fun φ : F.obj K ⊞ G.obj K ⟶ F.obj K ⊞ G.obj K => φ.f n y)
        (biprod.total (X := F.obj K) (Y := G.obj K))
      change (biprod.inl : F.obj K ⟶ F.obj K ⊞ G.obj K).f n
          ((biprod.fst : F.obj K ⊞ G.obj K ⟶ _).f n y) +
        (biprod.inr : G.obj K ⟶ F.obj K ⊞ G.obj K).f n
          ((biprod.snd : F.obj K ⊞ G.obj K ⟶ _).f n y) = y at ht
      change (biprod.snd : F.obj K ⊞ G.obj K ⟶ _).f n y = 0 at hy
      rw [hy, map_zero, add_zero] at ht
      exact ht
    · rintro ⟨x, rfl⟩
      exact congrArg (fun φ : F.obj K ⟶ G.obj K => φ.f n x) (biprod.inl_snd)

theorem ksheaf_prod (hF : F.isHomotopyKSheaf) (hG : G.isHomotopyKSheaf) :
    (prodK F G).isHomotopyKSheaf := by
  apply PCGluing.isHomotopyKSheaf_of
  let P : HA.KFiltration (PCGluing.toHA (prodK F G)) 2 :=
    { stage := stageK F G
      start := fun _ i => zero_sub i
      finish := rfl
      graded := gradedK F G
      inc := incK F G
      proj := projK F G
      exactStep := step_exact F G }
  refine (ImplicitAtlas.Full.XP.descent_proved (R := ℚ) (X := X)).2.2.1 P fun j => ?_
  match j with
  | 0 => exact PCGluing.homK_of F hF
  | 1 => exact PCGluing.homK_of G hG

end Prod

end ImplicitAtlas.Impl.Full.XP.Completion.PairSheaf
end
