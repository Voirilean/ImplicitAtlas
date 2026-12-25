import ImplicitAtlas.Impl.Full.DR.RelativePairing.Triangle
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.Pairing.Result

/-!
# Naturality of the dual triangle and of the relative pairing

Pardon, Lemma A.9.12.  Naturality of the relative pairing is the naturality of the dual
projection applied to the fibre models.  Naturality of the triangle comparison is checked on
the two summands of the mapping cone.
-/

open CategoryTheory CochainComplex HomologicalComplex CochainComplex.HomComplex

noncomputable section

namespace ImplicitAtlas.Full.DR.DualNaturality

open HomProduct

variable (R : Type) [CommRing R]

theorem pairing : pairNaturality R := by
  intro C D E G u v A B f g h l hl M N m d x z
  exact Pairing.dualProjection_natural R A.fiberModel B.fiberModel (fiberMap v u f g h) l hl m d x z

variable {R}

theorem inl_map {K L K' L' : Cochains R} (φ : K ⟶ L) (ψ : K' ⟶ L') (a : K ⟶ K') (b : L ⟶ L')
    (h : φ ≫ b = a ≫ ψ) (p q : ℤ) (hpq : p + (-1) = q) :
    (mappingCone.inl φ).v p q hpq ≫ (mappingCone.map φ ψ a b h).f q =
      a.f p ≫ (mappingCone.inl ψ).v p q hpq := by
  simp [mappingCone.map, mappingCone.inl_v_desc_f, Cochain.zero_cochain_comp_v]

theorem coefficient_move {M N : ModuleCat.{0} R} (m : M ⟶ N) {j k : ℤ} (hjk : j = k)
    (z : (coefficientZero M).X j) :
    move (coefficientZero N) hjk ((coefficientArrow m).f j z) =
      (coefficientArrow m).f k (move (coefficientZero M) hjk z) := by
  subst hjk
  rfl

variable (R)

theorem triangle : triangleNaturality R := by
  intro C D E G u v f g h M N m t s e a ht hs he ha
  have hfib : fiberMap v u f g h ≫ fiberProj u = fiberProj v ≫ f :=
    HomologicalComplex.hom_ext _ _ fun _ => rfl
  have hr : mappingCone.inr (dualArrow u M) ≫
        (SA.relativeConeMap R (dualArrow u M) (dualArrow v N) (derivedHomMap g (coefficientArrow m))
          (derivedHomMap f (coefficientArrow m)) (dualSquare f g h m) ≫ s.hom ≫ a.hom) =
      mappingCone.inr (dualArrow u M) ≫
        (t.hom ≫ e.hom ≫ derivedHomMap (fiberMap v u f g h) (coefficientArrow m)) := by
    have h1 : mappingCone.inr (dualArrow u M) ≫
          SA.relativeConeMap R (dualArrow u M) (dualArrow v N) (derivedHomMap g (coefficientArrow m))
            (derivedHomMap f (coefficientArrow m)) (dualSquare f g h m) =
        derivedHomMap f (coefficientArrow m) ≫ mappingCone.inr (dualArrow v N) :=
      (mappingCone.triangleMap _ _ _ _ (dualSquare f g h m)).comm₂
    rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (mappingCone.inr (dualArrow v N)),
      hs.1, ha.2, ← Category.assoc (mappingCone.inr (dualArrow u M)), ht.1, ← Category.assoc,
      he.2]
    unfold dualArrow
    rw [derivedHomMap_comp, derivedHomMap_comp, Category.comp_id, Category.id_comp, hfib]
  apply HomologicalComplex.hom_ext
  intro q
  refine mappingCone.ext_from _ (q+1) q rfl ?_ (by
    simpa only [HomologicalComplex.comp_f] using congrArg (fun z => z.f q) hr)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro b
  have hm := congrArg (fun z => z.hom b) (inl_map (dualArrow u M) (dualArrow v N)
    (derivedHomMap g (coefficientArrow m)) (derivedHomMap f (coefficientArrow m))
    (dualSquare f g h m) (q+1) q (by omega))
  change (a.hom.f q) ((s.hom.f q) (((SA.relativeConeMap R (dualArrow u M) (dualArrow v N)
      (derivedHomMap g (coefficientArrow m)) (derivedHomMap f (coefficientArrow m))
      (dualSquare f g h m)).f q) (((mappingCone.inl (dualArrow u M)).v (q+1) q (by omega)) b))) =
    ((derivedHomMap (fiberMap v u f g h) (coefficientArrow m)).f q)
      ((e.hom.f q) ((t.hom.f q) (((mappingCone.inl (dualArrow u M)).v (q+1) q (by omega)) b)))
  have hm' : ((SA.relativeConeMap R (dualArrow u M) (dualArrow v N)
        (derivedHomMap g (coefficientArrow m)) (derivedHomMap f (coefficientArrow m))
        (dualSquare f g h m)).f q) (((mappingCone.inl (dualArrow u M)).v (q+1) q (by omega)) b) =
      ((mappingCone.inl (dualArrow v N)).v (q+1) q (by omega))
        (((derivedHomMap g (coefficientArrow m)).f (q+1)) b) := hm
  rw [hm', hs.2 q, ht.2 q, ha.1 q, he.1 q]
  funext i
  apply LinearMap.ext
  rintro ⟨x, y⟩
  change (0 : (coefficientZero N).X (i+q)) + (-HA.shiftSign R q) •
      move (coefficientZero N) (by omega : i-1+(q+1) = i+q)
        ((coefficientArrow m).f (i-1+(q+1)) (b (i-1) (g.f (i-1) y))) =
    (coefficientArrow m).f (i+q) (0 + (-HA.shiftSign R q) •
      move (coefficientZero M) (by omega : i-1+(q+1) = i+q) (b (i-1) (g.f (i-1) y)))
  rw [zero_add, zero_add, coefficient_move]
  exact (map_smul ((coefficientArrow m).f (i+q)).hom _ _).symm

theorem proved (R : Type) [CommRing R] : triangleNaturality R ∧ pairNaturality R :=
  ⟨triangle R, pairing R⟩

end ImplicitAtlas.Full.DR.DualNaturality

end
