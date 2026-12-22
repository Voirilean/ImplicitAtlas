import ImplicitAtlas.Specs.Full.FA.MappingCylinderTerm

/-! # Pardon §7.4, pp.61–63
In a SuperComplex, differential raises degree. The chain index j in 7.4.6,
7.4.7, 7.4.10 and 7.4.11 is therefore cochain degree -j. Lemmas 7.4.8–9
are already printed in cochain indices.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

abbrev H (R : Type) [CommRing R] (A : SuperComplex R) (i : ℤ) := (Hf R i).obj A

/-- Negative *chain* homology vanishes. -/
def NoNegativeChains (A : SuperComplex ℤ) : Prop := ∀ i > 0, Subsingleton ↥(H ℤ A i)

/-- Lemma 7.4.6, including all finite tensor words. -/
def lemma_7_4_6_stmt (n : ℕ) (C : Fin n → SuperComplex ℤ) : Prop :=
  (∀ k, Cofibrant ℤ (C k)) → (∀ k, NoNegativeChains (C k)) →
    NoNegativeChains (tensorFam n C)

section Colimit
variable {Z : SemiBase} {P : Generators Z} (W : FModule (SuperComplex ℤ) P)
  (t : FlowTriple P)

def lemma_7_4_6_strata_stmt (s : FModule.Strata W t) : Prop :=
  W.IsCofibrant → (∀ u, NoNegativeChains (W.obj u)) → NoNegativeChains s.obj

/-- (7.4.8) via the canonical sum of the maps from the summands.
The index i is the cochain index, so the inequality here is nonnegative. -/
def lemma_7_4_7_surjective_stmt (S : Finset (FModule.Strata W t))
    [HasColimit (W.setDiagram t ↑S)] : Prop :=
  W.IsCofibrant → (∀ u, NoNegativeChains (W.obj u)) → W.IsDownwardClosed t ↑S →
    ∀ i ≥ 0, ∀ x : ↥(H ℤ (colimit (W.setDiagram t ↑S)) i),
      ∃ y : ∀ s ∈ S, ↥(H ℤ s.obj i),
        ∑ s ∈ S.attach,
          (Hf ℤ i).map (colimit.ι (W.setDiagram t ↑S) ⟨s.1, Finset.mem_coe.2 s.2⟩)
            (y s.1 s.2) = x

def lemma_7_4_7_vanishing_stmt (S : Finset (FModule.Strata W t))
    [HasColimit (W.setDiagram t ↑S)] : Prop :=
  W.IsCofibrant → (∀ u, NoNegativeChains (W.obj u)) → W.IsDownwardClosed t ↑S →
    NoNegativeChains (colimit (W.setDiagram t ↑S)) ∧ ∀ s ∈ S, NoNegativeChains s.obj
end Colimit

section Lifts
variable {R : Type} [CommRing R] {A B : SuperComplex R}

/-- Lemma 7.4.8. The fixed class upstairs is represented by a₁.
Equality of classes means the displayed difference is a boundary. -/
theorem lemma_7_4_8 (f : B ⟶ A) (surj : ∀ i, Function.Surjective (lmap (f.f i)))
    (a : A.X 0) (_ha : lmap (dd A 0) a = 0) (a₁ : B.X 0) (ha₁ : lmap (dd B 0) a₁ = 0)
    (h : ∃ b : A.X (-1), lmap (ddm1 A) b + a = lmap (f.f 0) a₁) :
    ∃ a₀ : B.X 0, lmap (dd B 0) a₀ = 0 ∧ lmap (f.f 0) a₀ = a ∧
      ∃ c : B.X (-1), lmap (ddm1 B) c + a₀ = a₁ := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨c, rfl⟩ := surj (-1) b
  refine ⟨a₁ - lmap (ddm1 B) c, ?_, ?_, c, add_sub_cancel _ _⟩
  · rw [map_sub, ha₁, show lmap (dd B 0) (lmap (ddm1 B) c) = 0 from lmap_d_d B (-1) c, sub_zero]
  · rw [map_sub, ← hb, show lmap (f.f 0) (lmap (ddm1 B) c) =
        lmap (ddm1 A) (lmap (f.f (-1)) c) from (lmap_comm f (-1) c).symm, add_sub_cancel_left]

/-- Lemma 7.4.9. Write a representative of the given class as (a', b')
with db' = f(a'). The correction (dx, f x) is a cone boundary in this convention. -/
theorem lemma_7_4_9 (f : A ⟶ B) (a : A.X 0) (_ha : lmap (dd A 0) a = 0)
    (a' : A.X 0) (b' : B.X (-1)) (_ha' : lmap (dd A 0) a' = 0)
    (hb' : lmap (ddm1 B) b' = lmap (f.f 0) a')
    (h : ∃ x : A.X (-1), lmap (ddm1 A) x + a' = a) :
    ∃ b : B.X (-1), lmap (ddm1 B) b = lmap (f.f 0) a ∧
      ∃ x : A.X (-1), lmap (ddm1 A) x + a' = a ∧ lmap (f.f (-1)) x + b' = b := by
  obtain ⟨x, hx⟩ := h
  refine ⟨lmap (f.f (-1)) x + b', ?_, x, hx, rfl⟩
  rw [map_add, hb', ← hx, map_add, show lmap (ddm1 B) (lmap (f.f (-1)) x) =
    lmap (f.f 0) (lmap (ddm1 A) x) from lmap_comm f (-1) x]

end Lifts

/-- (7.4.11). Work with the prescribed map on homology.
In particular no isomorphism condition on H⁰(i) is imposed. -/
abbrev Zzero : SuperComplex ℤ :=
  (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj (ModuleCat.of ℤ ℤ)

def lemma_7_4_11_stmt {A A' : SuperComplex ℤ} (i : A ⟶ A') (f : A ⟶ Zzero)
    (g : H ℤ A' 0 ⟶ H ℤ Zzero 0) : Prop :=
  Cofibrant ℤ A → Cofibrant ℤ A' → IsCofibration ℤ i → Subsingleton ↥(H ℤ A 1) →
    (Hf ℤ 0).map i ≫ g = (Hf ℤ 0).map f →
    ∃ f' : A' ⟶ Zzero, i ≫ f' = f ∧ (Hf ℤ 0).map f' = g

abbrev extOne (M : ModuleCat.{0} ℤ) :=
  ((Ext ℤ (ModuleCat.{0} ℤ) 1).obj (Opposite.op M)).obj (ModuleCat.of ℤ ℤ)

section Dual
variable {R : Type} [CommRing R]

def dualComplex (A : SuperComplex R) : SuperComplex R :=
  CochainComplex.of (fun i : ℤ => ModuleCat.of R (↥(A.X (-i)) →ₗ[R] R))
    (fun i => ModuleCat.ofHom (lmap (A.d (-(i+1)) (-i))).dualMap)
    (by
      intro i
      refine ModuleCat.hom_ext (LinearMap.ext fun f => LinearMap.ext fun x => ?_)
      change f ((A.d (-(i+1)) (-i)).hom ((A.d (-(i+1+1)) (-(i+1))).hom x)) = 0
      change f ((A.d (-(i+1+1)) (-(i+1)) ≫ A.d (-(i+1)) (-i)).hom x) = 0
      simp)

theorem dualComplex_X (A : SuperComplex R) (i : ℤ) :
    ↥((dualComplex A).X i) = (↥(A.X (-i)) →ₗ[R] R) := rfl

def dualMap {A B : SuperComplex R} (f : A ⟶ B) : dualComplex B ⟶ dualComplex A where
  f i := ModuleCat.ofHom (lmap (f.f (-i))).dualMap
  comm' := by
    rintro i _ rfl
    simp only [dualComplex, CochainComplex.of_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun g => LinearMap.ext fun x => ?_)
    change ↥(B.X (-i)) →ₗ[R] R at g
    change g ((A.d (-(i+1)) (-i) ≫ f.f (-i)).hom x) =
      g ((f.f (-(i+1)) ≫ B.d (-(i+1)) (-i)).hom x)
    rw [← f.comm]

/-- The map in the right half of (7.4.10) must be evaluation on cycles. -/
abbrev dualH (A : SuperComplex R) (i : ℤ) :=
  ModuleCat.of R (↥(H R A (-i)) →ₗ[R] R)

def IsEvaluation (A : SuperComplex R) (i : ℤ)
    (p : H R (dualComplex A) i ⟶ dualH A i) : Prop :=
  ∀ (z : (dualComplex A).cycles i) (c : A.cycles (-i)),
    p ((dualComplex A).homologyπ i z) (A.homologyπ (-i) c) =
      (show ↥(A.X (-i)) →ₗ[R] R from (dualComplex A).iCycles i z) (A.iCycles (-i) c)

def dualHmap {A B : SuperComplex R} (f : A ⟶ B) (i : ℤ) : dualH B i ⟶ dualH A i :=
  ModuleCat.ofHom (lmap ((Hf R (-i)).map f)).dualMap
end Dual

/-- (7.4.10) with the projective-derived Ext functor and the evaluation projection. -/
def UCTExact (A : SuperComplex ℤ) (i : ℤ)
    (e : extOne (H ℤ A (1-i)) ⟶ H ℤ (dualComplex A) i)
    (p : H ℤ (dualComplex A) i ⟶ dualH A i) : Prop :=
  IsEvaluation A i p ∧ Function.Injective e ∧ Function.Surjective p ∧
    ∀ x, p x = 0 ↔ ∃ y, e y = x

def lemma_7_4_10_stmt (A : SuperComplex ℤ) (i : ℤ) : Prop :=
  Cofibrant ℤ A → ∃ e p, UCTExact A i e p

/-- The same short exact sequence, with both naturality squares. -/
def lemma_7_4_10_natural_stmt (i : ℤ) : Prop :=
  ∃ (e : ∀ A : SuperComplex ℤ, Cofibrant ℤ A →
        (extOne (H ℤ A (1-i)) ⟶ H ℤ (dualComplex A) i))
    (p : ∀ A : SuperComplex ℤ, Cofibrant ℤ A → (H ℤ (dualComplex A) i ⟶ dualH A i)),
    (∀ A hA, UCTExact A i (e A hA) (p A hA)) ∧
    ∀ (A B : SuperComplex ℤ) (hA : Cofibrant ℤ A) (hB : Cofibrant ℤ B) (f : A ⟶ B),
      ((Ext ℤ (ModuleCat.{0} ℤ) 1).map ((Hf ℤ (1-i)).map f).op).app (ModuleCat.of ℤ ℤ) ≫
          e A hA = e B hB ≫ (Hf ℤ i).map (dualMap f) ∧
      (Hf ℤ i).map (dualMap f) ≫ p A hA = p B hB ≫ dualHmap f i

def lemma_7_4_12_stmt (A : SuperComplex ℤ) : Prop :=
  Cofibrant ℤ A → Subsingleton ↥(H ℤ A 1) →
    ∃ p : H ℤ (dualComplex A) 0 ⟶ dualH A 0, IsEvaluation A 0 p ∧ IsIso p

def lemma_7_4_13_stmt (A : SuperComplex ℤ) : Prop :=
  Cofibrant ℤ A →
    ∃ p : H ℤ (dualComplex A) 0 ⟶ dualH A 0, IsEvaluation A 0 p ∧ Function.Surjective p

end ImplicitAtlas.Full.FA
end
