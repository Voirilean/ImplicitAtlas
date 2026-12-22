import ImplicitAtlas.Specs.Full.SA.NerveComplex
import ImplicitAtlas.Impl.Full.SA.NerveBoundaryMap
import ImplicitAtlas.Impl.Full.SA.NerveMapComposition

/-!
Pardon, Appendix A.9.3, Definitions A.9.9 and A.9.11, (A.9.9).
Constant coefficients on the nerves of the closed covers associated to partitions.
-/
noncomputable section
open CategoryTheory
namespace ImplicitAtlas.Full.SA
variable (R : Type) [CommRing R]
  {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {P : Pieces X} {Q : Pieces Y} {U : Pieces Z}

namespace NerveChains

def mapF (a : NerveArrow P Q) : ∀ n : ℤ, obj R P n ⟶ obj R Q n
  | .ofNat 0 => ModuleCat.ofHom (nerveMap R a 0)
  | .ofNat (_+1) => 0
  | .negSucc p => ModuleCat.ofHom (nerveMap R a (p+1))

theorem mapF_step (a : NerveArrow P Q) (n : ℤ) :
    mapF R a n ≫ step R Q n = step R P n ≫ mapF R a (n+1) := by
  cases n with
  | ofNat p => rw [step, step, Limits.comp_zero, Limits.zero_comp]
  | negSucc p =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    cases p with
    | zero => exact nerveMap_boundary R a 0 x
    | succ p => exact nerveMap_boundary R a (p+1) x

end NerveChains

/-- The oriented, normalized pushforward on each partition nerve. -/
def nerveChainMap (a : NerveArrow P Q) : nerveComplex R P ⟶ nerveComplex R Q where
  f := NerveChains.mapF R a
  comm' i j h := by
    change i + 1 = j at h
    subst j
    unfold nerveComplex
    rw [CochainComplex.of_d, CochainComplex.of_d]
    exact NerveChains.mapF_step R a i

theorem nerveChainMap_apply (a : NerveArrow P Q) (p : ℕ)
    (x : (nerveComplex R P).X (-(p : ℤ))) :
    nerveCoordinates R Q p ((nerveChainMap R a).f (-(p : ℤ)) x) =
      nerveMap R a p (nerveCoordinates R P p x) := by
  cases p <;> rfl

theorem nerveChainMap_ext {u v : nerveComplex R P ⟶ nerveComplex R Q}
    (h : ∀ (p : ℕ) (x : (nerveComplex R P).X (-(p : ℤ))),
      nerveCoordinates R Q p (u.f (-(p : ℤ)) x) =
      nerveCoordinates R Q p (v.f (-(p : ℤ)) x)) : u = v := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  match i with
  | .ofNat 0 => exact (nerveCoordinates R Q 0).injective (h 0 x)
  | .ofNat (k+1) =>
    letI := nerveComplex_positive R Q (.ofNat (k+1)) (show (0 : ℤ) < ((k+1 : ℕ) : ℤ) by omega)
    exact Subsingleton.elim _ _
  | .negSucc k => exact (nerveCoordinates R Q (k+1)).injective (h (k+1) x)

theorem nerveChainMap_congr (a b : NerveArrow P Q) (h : a.Agree b) :
    nerveChainMap R a = nerveChainMap R b := by
  apply nerveChainMap_ext
  intro p x
  rw [nerveChainMap_apply, nerveChainMap_apply, nerveMap_congr R a b h]

theorem nerveChainMap_id (P : Pieces X) :
    nerveChainMap R (NerveArrow.identity P) = 𝟙 _ := by
  apply nerveChainMap_ext
  intro p x
  rw [nerveChainMap_apply, nerveMap_id]
  rfl

theorem nerveChainMap_comp (a : NerveArrow P Q) (b : NerveArrow Q U) :
    nerveChainMap R (a.comp b) = nerveChainMap R a ≫ nerveChainMap R b := by
  apply nerveChainMap_ext
  intro p x
  change _ = nerveCoordinates R U p ((nerveChainMap R b).f _ ((nerveChainMap R a).f _ x))
  rw [nerveChainMap_apply, nerveChainMap_apply, nerveChainMap_apply, nerveMap_comp]
  rfl

/-- The inverse system in (A.9.9), with the finer partition at the source. -/
def nerveSystem (X : Type) [TopologicalSpace X] : InverseComplex R (Pieces X) where
  obj P := nerveComplex R P
  step h := nerveChainMap R (NerveArrow.refine h)
  step_id P := by
    rw [← nerveChainMap_id R P]
    exact nerveChainMap_congr R _ _ (NerveArrow.agree_over _ _ id
      (fun v _ hx => Pieces.subset_coarseOf (le_refl P) v hx) (fun _ _ hx => hx))
  step_comp h k := by
    rw [← nerveChainMap_comp]
    apply nerveChainMap_congr
    apply NerveArrow.agree_over _ _ id
    · exact fun v _ hx => Pieces.subset_coarseOf h _ (Pieces.subset_coarseOf k v hx)
    · exact fun v _ hx => Pieces.subset_coarseOf (h.trans k) v hx

def nerveBasis (X : Type) [TopologicalSpace X] (P : Pieces X) (p : ℕ) :
    ((nerveSystem R X).obj P).X (-(p : ℤ)) ≃ₗ[R] (nerveFaces P p →₀ R) :=
  nerveCoordinates R P p

theorem nerveBasis_step {P P' : Pieces X} (h : P ≤ P') (p : ℕ)
    (x : ((nerveSystem R X).obj P').X (-(p : ℤ))) :
    nerveBasis R X P p (((nerveSystem R X).step h).f (-(p : ℤ)) x) =
      nerveMap R (NerveArrow.refine h) p (nerveBasis R X P' p x) :=
  nerveChainMap_apply R _ p x

namespace Pieces

def preimageOrder (f : C(X,Y)) : Pieces Y →o Pieces X where
  toFun Q := comap f Q
  monotone' := by
    intro A B h E hE
    obtain ⟨D,hD,rfl⟩ := (mem_comapParts f B).mp hE
    obtain ⟨C,hC,hsub⟩ := h D hD
    exact ⟨_, (mem_comapParts f A).mpr ⟨C,hC,rfl⟩, Set.preimage_mono hsub⟩

omit [TopologicalSpace X] in
private theorem eq_of_parts (A B : Pieces X) (e : A.parts = B.parts) : A = B := by
  cases A
  cases B
  cases e
  rfl

theorem preimageOrder_id (X : Type) [TopologicalSpace X] :
    preimageOrder (ContinuousMap.id X) = (⟨id, monotone_id⟩ : Pieces X →o Pieces X) := by
  apply DFunLike.ext
  intro A
  apply eq_of_parts
  ext E
  change E ∈ comapParts _ A ↔ E ∈ A.parts
  rw [mem_comapParts]
  constructor
  · rintro ⟨D,hD,rfl⟩
    exact hD
  · exact fun h => ⟨E,h,rfl⟩

theorem preimageOrder_comp (f : C(X,Y)) (g : C(Y,Z)) :
    preimageOrder (g.comp f) = (preimageOrder f).comp (preimageOrder g) := by
  apply DFunLike.ext
  intro A
  apply eq_of_parts
  ext E
  change E ∈ comapParts (g.comp f) A ↔ E ∈ comapParts f (comap g A)
  rw [mem_comapParts, mem_comapParts]
  constructor
  · rintro ⟨D,hD,rfl⟩
    exact ⟨_, (mem_comapParts g A).mpr ⟨D,hD,rfl⟩, rfl⟩
  · rintro ⟨D,hD,rfl⟩
    obtain ⟨C,hC,rfl⟩ := (mem_comapParts g A).mp hD
    exact ⟨C,hC,rfl⟩

end Pieces

namespace NerveChains

/-- Allow any choice of vertex maps over f, including the composite choice. -/
structure Lift (f : C(X,Y)) (u : Pieces Y →o Pieces X) where
  arrow : ∀ Q, NerveArrow (u Q) Q
  over : ∀ Q v, Set.MapsTo f v.val ((arrow Q).vertex v).val

variable {f : C(X,Y)} {g : C(Y,Z)}
  {u : Pieces Y →o Pieces X} {v : Pieces Z →o Pieces Y}

def Lift.pull (f : C(X,Y)) : Lift f (Pieces.preimageOrder f) where
  arrow := NerveArrow.pull f
  over Q v := by
    change v.val ⊆ f ⁻¹' (Pieces.comapVertex f Q v).val
    rw [Pieces.preimage_comapVertex]

def Lift.identity (X : Type) [TopologicalSpace X] :
    Lift (ContinuousMap.id X) (⟨id, monotone_id⟩ : Pieces X →o Pieces X) where
  arrow := NerveArrow.identity
  over _ _ _ hx := hx

def Lift.comp (a : Lift f u) (b : Lift g v) : Lift (g.comp f) (u.comp v) where
  arrow U := (a.arrow (v U)).comp (b.arrow U)
  over U w _ hx := b.over U _ (a.over (v U) w hx)

def Lift.comparison (a : Lift f u) :
    InverseComplex.Hom ((nerveSystem R X).reindex u) (nerveSystem R Y) where
  app Q := nerveChainMap R (a.arrow Q)
  comm {A B} h := by
    change nerveChainMap R (NerveArrow.refine (u.mono h)) ≫ nerveChainMap R (a.arrow A) =
      nerveChainMap R (a.arrow B) ≫ nerveChainMap R (NerveArrow.refine h)
    rw [← nerveChainMap_comp, ← nerveChainMap_comp]
    apply nerveChainMap_congr
    apply NerveArrow.agree_over _ _ f
    · exact fun w _ hx => a.over A _ (Pieces.subset_coarseOf (u.mono h) w hx)
    · exact fun w _ hx => Pieces.subset_coarseOf h _ (a.over B w hx)

def Lift.push (a : Lift f u) : derivedLimit (nerveSystem R X) ⟶ derivedLimit (nerveSystem R Y) :=
  (nerveSystem R X).alongMap u (a.comparison R)

theorem Lift.push_eq {u' : Pieces Y →o Pieces X} (a : Lift f u) (b : Lift f u') (e : u = u') :
    a.push R = b.push R := by
  subst u'
  have h : a.comparison R = b.comparison R := by
    apply InverseComplex.Hom.ext
    funext Q
    exact nerveChainMap_congr R _ _
      (NerveArrow.agree_over _ _ f (a.over Q) (b.over Q))
  unfold push
  rw [h]

theorem Lift.push_id (X : Type) [TopologicalSpace X] :
    (Lift.identity X).push R = 𝟙 _ := by
  have h : (Lift.identity X).comparison R = InverseComplex.Hom.id (nerveSystem R X) := by
    apply InverseComplex.Hom.ext
    funext Q
    exact nerveChainMap_id R Q
  unfold push
  rw [h]
  exact derivedLimitMap_id _

theorem Lift.push_comp (a : Lift f u) (b : Lift g v) :
    (a.comp b).push R = a.push R ≫ b.push R := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext q σ
  exact congrArg (fun m : nerveComplex R (u (v (σ 0))) ⟶ nerveComplex R (σ 0) =>
    m.f (n-q) (x q ((u.comp v).comp σ)))
    (nerveChainMap_comp R (a.arrow (v (σ 0))) (b.arrow (σ 0)))

end NerveChains

/-- Constant-coefficient covariant map of Pardon (A.9.9). -/
def steenrodPush (f : C(X,Y)) :
    derivedLimit (nerveSystem R X) ⟶ derivedLimit (nerveSystem R Y) :=
  (NerveChains.Lift.pull f).push R

/-- In each product coordinate use the initial partition of the chain. -/
theorem steenrodPush_apply (f : C(X,Y)) (n : ℤ)
    (x : (derivedLimit (nerveSystem R X)).X n) (q : ℕ)
    (σ : Fin (q+1) →o Pieces Y) :
    (steenrodPush R f).f n x q σ =
      (nerveChainMap R (NerveArrow.pull f (σ 0))).f (n-q)
        (x q ((Pieces.preimageOrder f).comp σ)) := rfl

theorem steenrodPush_id (X : Type) [TopologicalSpace X] :
    steenrodPush R (ContinuousMap.id X) = 𝟙 _ :=
  (NerveChains.Lift.push_eq R (NerveChains.Lift.pull (ContinuousMap.id X)) (NerveChains.Lift.identity X)
    (Pieces.preimageOrder_id X)).trans (NerveChains.Lift.push_id R X)

theorem steenrodPush_comp (f : C(X,Y)) (g : C(Y,Z)) :
    steenrodPush R (g.comp f) = steenrodPush R f ≫ steenrodPush R g :=
  (NerveChains.Lift.push_eq R (NerveChains.Lift.pull (g.comp f)) ((NerveChains.Lift.pull f).comp (NerveChains.Lift.pull g))
    (Pieces.preimageOrder_comp f g)).trans (NerveChains.Lift.push_comp R (NerveChains.Lift.pull f) (NerveChains.Lift.pull g))

end ImplicitAtlas.Full.SA
end
