import ImplicitAtlas.Specs.Full.HA.RelativeShuffle

/-! Relative Eilenberg–Zilber comparison. Pardon, Remark 4.2.2 and p.37. -/
open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.VA

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R]

section Change
variable {S : Type} [CommRing S] (f : R →+* S) {X : Type} [TopologicalSpace X]

/-- Apply the homomorphism to each coefficient, leaving simplices unchanged. -/
private def ezChange (T : Type) : (T →₀ R) →ₛₗ[f] (T →₀ S) where
  toFun z := Finsupp.mapRange f (map_zero f) z
  map_add' := Finsupp.mapRange_add (map_add f)
  map_smul' a z := by
    apply Finsupp.ext
    intro σ
    exact map_mul f a (z σ)

def ezRaw (X : Type) [TopologicalSpace X] (p : ℕ) :
    HA.singularChain R X p →ₛₗ[f] HA.singularChain S X p :=
  ezChange R f C(HA.stdSimplex p, X)

theorem ezRaw_single (p : ℕ) (σ : C(HA.stdSimplex p, X)) (a : R) :
    ezRaw R f X p (Finsupp.single σ a) = Finsupp.single σ (f a) :=
  Finsupp.mapRange_single (hf := map_zero f)

theorem ezRaw_subspace (A : Set X) (p : ℕ) (z : HA.singularChain R ↥A p) :
    ezRaw R f X p (((HA.subspaceChain R A).f p).hom' z) =
      ((HA.subspaceChain S A).f p).hom' (ezRaw R f ↥A p z) := by
  induction z using Finsupp.induction_linear with
  | h0 => simp
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsingle σ a => rw [HA.subspaceChain_apply_single, ezRaw_single, ezRaw_single,
      HA.subspaceChain_apply_single]

private def ezRep (A : Set X) (p : ℕ) (z : (HA.singularPair R A).X p) :=
  ((HA.singularPairProj S A).f p).hom'
    (ezRaw R f X p ((HA.singularPairProj_surjective R A p z).choose))

private theorem ezRep_proj (A : Set X) (p : ℕ) (z : HA.singularChain R X p) :
    ezRep R f A p (((HA.singularPairProj R A).f p).hom' z) =
      ((HA.singularPairProj S A).f p).hom' (ezRaw R f X p z) := by
  let h := HA.singularPairProj_surjective R A p (((HA.singularPairProj R A).f p).hom' z)
  unfold ezRep
  apply sub_eq_zero.mp
  rw [← map_sub, ← map_sub]
  obtain ⟨b, hb⟩ := HA.singularPairProj_ker_le_range R A p _ (by
    rw [map_sub, h.choose_spec, sub_self] :
      ((HA.singularPairProj R A).f p).hom' (h.choose - z) = 0)
  rw [← hb, ezRaw_subspace, HA.singularPairProj_apply_subspaceChain]

/-- Semilinear change of coefficients on the relative singular chains. -/
def ezCoeff (A : Set X) (p : ℕ) :
    (HA.singularPair R A).X p →ₛₗ[f] (HA.singularPair S A).X p where
  toFun := ezRep R f A p
  map_add' x y := by
    obtain ⟨u, rfl⟩ := HA.singularPairProj_surjective R A p x
    obtain ⟨v, rfl⟩ := HA.singularPairProj_surjective R A p y
    rw [← map_add, ezRep_proj, ezRep_proj, ezRep_proj, map_add, map_add]
  map_smul' a x := by
    change ezRep R f A p (a • x) = f a • ezRep R f A p x
    obtain ⟨u, rfl⟩ := HA.singularPairProj_surjective R A p x
    rw [← map_smul, ezRep_proj, ezRep_proj, LinearMap.map_smulₛₗ, map_smul]

theorem ezCoeff_proj (A : Set X) (p : ℕ) (z : HA.singularChain R X p) :
    ezCoeff R f A p (((HA.singularPairProj R A).f p).hom z) =
      ((HA.singularPairProj S A).f p).hom (Finsupp.mapRange f (map_zero f) z) :=
  ezRep_proj R f A p z

theorem ezCoeff_single (A : Set X) (p : ℕ) (σ : C(HA.stdSimplex p, X)) (a : R) :
    ezCoeff R f A p (((HA.singularPairProj R A).f p).hom' (Finsupp.single σ a)) =
      ((HA.singularPairProj S A).f p).hom' (Finsupp.single σ (f a)) := by
  change ezRep R f A p _ = _
  rw [ezRep_proj, ezRaw_single]

open AlgebraicTopology

private theorem ezBoundary_single (p : ℕ) (σ : C(HA.stdSimplex (p+1), X)) (a : R) :
    (((HA.singularFunctor R).obj (TopCat.of X)).d (p+1) p).hom (Finsupp.single σ a) =
      ∑ i : Fin (p+2), ((-1 : ℤ) ^ (i : ℕ)) •
        Finsupp.single (σ.comp (SimplexCategory.toTop.map (SimplexCategory.δ i))) a := by
  unfold HA.singularFunctor
  simp only [Functor.comp_obj]
  rw [show ((alternatingFaceMapComplex (ModuleCat R)).obj _).d (p+1) p = _ from
    AlternatingFaceMapComplex.obj_d_eq _ p]
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_smul, LinearMap.smul_apply,
    SimplicialObject.δ]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 1
  change (Finsupp.lmapDomain R R _) (Finsupp.single σ a) = _
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rfl

theorem ezRaw_boundary (p : ℕ) (z : HA.singularChain R X (p+1)) :
    ezRaw R f X p ((((HA.singularFunctor R).obj (TopCat.of X)).d (p+1) p).hom z) =
      (((HA.singularFunctor S).obj (TopCat.of X)).d (p+1) p).hom (ezRaw R f X (p+1) z) := by
  induction z using Finsupp.induction_linear with
  | h0 => simp
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsingle σ a =>
    rw [ezRaw_single, ezBoundary_single, ezBoundary_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, ezRaw_single]

private theorem ezProj_boundary (A : Set X) (p : ℕ) (z : HA.singularChain R X (p+1)) :
    ((HA.singularPair R A).d (p+1) p).hom'
      (((HA.singularPairProj R A).f (p+1)).hom' z) =
    ((HA.singularPairProj R A).f p).hom'
      ((((HA.singularFunctor R).obj (TopCat.of X)).d (p+1) p).hom z) :=
  congrArg (fun u => u z) ((HA.singularPairProj R A).comm (p+1) p)

/-- Compatibility with the alternating boundary on relative chains. -/
theorem ezCoeff_boundary (A : Set X) (p : ℕ) (z : (HA.singularPair R A).X (p+1)) :
    ezCoeff R f A p (((HA.singularPair R A).d (p+1) p).hom' z) =
      ((HA.singularPair S A).d (p+1) p).hom' (ezCoeff R f A (p+1) z) := by
  obtain ⟨x, rfl⟩ := HA.singularPairProj_surjective R A (p+1) z
  change ezRep R f A p _ = ((HA.singularPair S A).d (p+1) p).hom' (ezRep R f A (p+1) _)
  rw [ezProj_boundary, ezRep_proj, ezRep_proj, ezRaw_boundary, ezProj_boundary]

end Change

end ImplicitAtlas.Full.VA
end
