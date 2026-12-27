import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Extend.Fibre
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.SStar.Extend

/-!
Twisted chain coordinates of partial virtual cochains, and their values under identifications of
atlases (4.2.4) and under the product with the new obstruction chains (4.2.13).
-/

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.Enlarge
open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual
open ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R]

/-! ### Coordinates of partial cochains -/

section Coords

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (I J : Finset ι)

/-- The twisted chain of a partial cochain of degree `m`, in chain degree `p`. -/
def pcv (m : ℤ) (p : ℕ) (h : d + (GA.dimE A.lab Finset.univ : ℤ) - p = m) :
    ((partialRel A R I J).obj (fullSupport X)).X m →ₗ[R]
      Gw R (supp A I J (fullSupport X))ᶜ (GA.E A.lab Finset.univ) p
        (GA.dimE A.lab Finset.univ) :=
  fixedVal R A.lab Finset.univ (HA.singularPair R (supp A I J (fullSupport X))ᶜ)
      (deformChainAct A R I J (fullSupport X)) p ∘ₗ
    (HA.regradeIso R (d + (GA.dimE A.lab Finset.univ : ℤ))
      (twistedChains A R I J (fullSupport X)) p).hom.hom ∘ₗ
    HA.castX ((partialRel A R I J).obj (fullSupport X)) h.symm

theorem pcv_injective (m : ℤ) (p : ℕ) (h : d + (GA.dimE A.lab Finset.univ : ℤ) - p = m) :
    Function.Injective (pcv R A I J m p h) := by
  subst h
  intro x y hxy
  have := fixedVal_injective R A.lab Finset.univ
    (HA.singularPair R (supp A I J (fullSupport X))ᶜ)
    (deformChainAct A R I J (fullSupport X)) p hxy
  exact (HA.regradeIso R (d + (GA.dimE A.lab Finset.univ : ℤ))
    (twistedChains A R I J (fullSupport X)) p).toLinearEquiv.injective this

theorem pcv_zero (m : ℤ) (h : d + (GA.dimE A.lab Finset.univ : ℤ) < m)
    (y : ((partialRel A R I J).obj (fullSupport X)).X m) : y = 0 := by
  have z := partialRel_zero A R I J (fullSupport X) m h
  exact ConcreteCategory.congr_hom (z.eq_of_src (𝟙 _) 0) y

theorem heq_of_pcv {K L : Finset ι} (hK : K = I) (hL : L = J) (m : ℤ) (p : ℕ)
    (h : d + (GA.dimE A.lab Finset.univ : ℤ) - p = m)
    (a : ((partialRel A R K L).obj (fullSupport X)).X m)
    (b : ((partialRel A R I J).obj (fullSupport X)).X m)
    (hab : HEq (pcv R A K L m p h a) (pcv R A I J m p h b)) : HEq a b := by
  subst hK hL
  exact heq_of_eq (pcv_injective R A K L m p h (eq_of_heq hab))

theorem heq_zero {K L : Finset ι} (hK : K = I) (hL : L = J) (m : ℤ) :
    HEq (0 : ((partialRel A R K L).obj (fullSupport X)).X m)
      (0 : ((partialRel A R I J).obj (fullSupport X)).X m) := by
  subst hK hL
  rfl

theorem gten_heq {K L : Finset ι} (hK : K = I) (hL : L = J) {Y F E E₁ : Type}
    [TopologicalSpace Y] {Z : Set Y} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    (g : C(Y × F, ↥(deform A K L))) (g' : C(Y × F, ↥(deform A I J)))
    (hg : Set.MapsTo g (relativeShuffleSet Z ({0}ᶜ : Set F)) (supp A K L (fullSupport X))ᶜ)
    (hg' : Set.MapsTo g' (relativeShuffleSet Z ({0}ᶜ : Set F)) (supp A I J (fullSupport X))ᶜ)
    (hgg : ∀ w, HEq (g w).val (g' w).val) (Φ : (E × F) ≃L[ℝ] E₁) {p q n e f m : ℕ}
    (h : p + q = n) (k : e + f = m) (he : Module.finrank ℝ E = e)
    (hf : Module.finrank ℝ F = f) (x : Gw R Z E p e) (w : Tw R F q f) :
    HEq (gten R g hg Φ h k he hf x w) (gten R g' hg' Φ h k he hf x w) := by
  subst hK hL
  obtain rfl : g = g' := ContinuousMap.ext fun w => Subtype.ext (eq_of_heq (hgg w))
  rfl

theorem map_heq {K L : Finset ι} (hK : K = I) (hL : L = J)
    (i : C(↥(deform A I J), ↥(deform A K L)))
    (hi : Set.MapsTo i (supp A I J (fullSupport X))ᶜ (supp A K L (fullSupport X))ᶜ)
    (hv : ∀ y, HEq (i y).val y.val) (p : ℕ) {M : Type} [AddCommGroup M] [Module R M]
    (x : (HA.singularPair R (supp A I J (fullSupport X))ᶜ).X p ⊗[R] M) :
    HEq (TensorProduct.map ((HA.pairMap R _ _ i hi).f p).hom' LinearMap.id x) x := by
  subst hK hL
  obtain rfl : i = ContinuousMap.id _ :=
    ContinuousMap.ext fun y => Subtype.ext (eq_of_heq (hv y))
  have e : ((HA.pairMap R _ _ (ContinuousMap.id _) hi).f p).hom' = LinearMap.id := by
    rw [HA.pairMap_id]
    rfl
  rw [e, TensorProduct.map_id]
  rfl

end Coords

theorem flag_congr {T : Type} [PartialOrder T] [Fintype T] (F : HA.Diagram R T) (p : ℕ) (q : ℤ)
    {σ σ' : HA.BarFlag T p} (h : σ = σ') (a : (HA.flagValue F σ).X (q + (p : ℤ)))
    (b : (HA.flagValue F σ').X (q + (p : ℤ))) (hab : HEq a b) :
    HA.flagSumIn F p q (HA.flagIn F p (q + (p : ℤ)) σ a) =
      HA.flagSumIn F p q (HA.flagIn F p (q + (p : ℤ)) σ' b) := by
  subst h
  rw [eq_of_heq hab]

/-! ### Identification of atlases -/

section Transport

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] {d e : ℤ}
  {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e} (φ : AtlasMap P Q)

theorem pcv_partialTransport (I J : Finset ι) (K L : Finset κ)
    (hI : ∀ a, a ∈ I ↔ φ.idx a ∈ K) (hJ : ∀ a, a ∈ J ↔ φ.idx a ∈ L) (m : ℤ) (p : ℕ)
    (h : d + (GA.dimE P.lab Finset.univ : ℤ) - p = m)
    (h' : e + (GA.dimE Q.lab Finset.univ : ℤ) - p = m)
    (y : ((partialRel P R I J).obj (fullSupport X)).X m) :
    pcv R Q K L m p h' (((partialTransport φ I J K L hI hJ R).f m).hom y) =
      TensorProduct.map ((HA.pairMap R (supp P I J (fullSupport X))ᶜ
            (supp Q K L (fullSupport Y))ᶜ (deformTo φ I J K L hI hJ)
            (fun p hp hq => hp ((deformTo_mem_supp_iff φ I J K L hI hJ p).1 hq))).f p).hom'
        (dualCast R (obsEq (φ.fin _ _ φ.mem_univ)) (dimE_eq (φ.fin _ _ φ.mem_univ)))
        (pcv R P I J m p h y) := by
  have key : ∀ (C : ChainComplex (ModuleCat.{0} R) ℕ) (n n' : ℤ) (ee : n = n')
      (a : n - p = m) (b : n' - p = m) (z : ((HA.regradeFunctor R n).obj C).X m),
      (HA.regradeIso R n' C p).hom (HA.castX _ b.symm
        (((eqToHom (congrArg (fun k : ℤ => (HA.regradeFunctor R k).obj C) ee)).f m).hom z)) =
      (HA.regradeIso R n C p).hom (HA.castX _ a.symm z) := by
    intro C n n' ee a b z
    subst ee
    rfl
  have nat : ∀ (C D : ChainComplex (ModuleCat.{0} R) ℕ) (T : C ⟶ D) (n : ℤ)
      (a : n - p = m) (z : ((HA.regradeFunctor R n).obj C).X m),
      (HA.regradeIso R n D p).hom (HA.castX _ a.symm
        ((((HA.regradeFunctor R n).map T).f m).hom z)) =
      (T.f p).hom ((HA.regradeIso R n C p).hom (HA.castX _ a.symm z)) := by
    intro C D T n a z
    subst a
    have hm : ((HA.regradeFunctor R n).map T).f (n - p) ≫ (HA.regradeIso R n D p).hom =
        (HA.regradeIso R n C p).hom ≫ T.f p := by
      change (HomologicalComplex.extendMap T (ImplicitAtlas.chainIndex n)).f _ ≫ _ = _
      rw [HomologicalComplex.extendMap_f T (ImplicitAtlas.chainIndex n)
        (i := p) (i' := n - p) rfl, Category.assoc, Category.assoc]
      change _ ≫ T.f p ≫ (D.extendXIso _ _).inv ≫ (D.extendXIso _ _).hom = _
      rw [Iso.inv_hom_id, Category.comp_id]
      rfl
    exact ConcreteCategory.congr_hom hm z
  have e₁ : pcv R Q K L m p h' (((partialTransport φ I J K L hI hJ R).f m).hom y) =
      fixedVal R Q.lab Finset.univ (HA.singularPair R (supp Q K L (fullSupport Y))ᶜ)
        (deformChainAct Q R K L (fullSupport Y)) p
        (((twistedTransport φ I J K L hI hJ R).f p).hom
          ((HA.regradeIso R (d + (GA.dimE P.lab Finset.univ : ℤ))
            (twistedChains P R I J (fullSupport X)) p).hom
            (HA.castX ((partialRel P R I J).obj (fullSupport X)) h.symm y))) := by
    refine congrArg (fixedVal R Q.lab Finset.univ
      (HA.singularPair R (supp Q K L (fullSupport Y))ᶜ)
      (deformChainAct Q R K L (fullSupport Y)) p) ?_
    refine (key (twistedChains Q R K L (fullSupport Y)) _ _ φ.total_eq h h' _).trans ?_
    exact nat _ _ (twistedTransport φ I J K L hI hJ R) _ h y
  rw [e₁]
  refine (fixedTransport_val (φ.fin _ _ φ.mem_univ) R _ (deformChainAct P R I J (fullSupport X))
    _ (deformChainAct Q R K L (fullSupport Y)) _ _ p _).trans ?_
  have hd : dualObsMap (φ.fin _ _ φ.mem_univ) R =
      dualCast R (obsEq (φ.fin _ _ φ.mem_univ)) (dimE_eq (φ.fin _ _ φ.mem_univ)) := by
    refine LinearMap.ext fun u => LinearMap.ext fun t => ?_
    unfold dualObsMap dualCast obsLineIso originPairIso
    simp
    rfl
  unfold twistMap
  rw [hd]
  rfl

end Transport

/-! ### The product (4.2.13) -/

section Adjoin

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (S : Set ι) [Fintype ↥S]
  (g : GA.RestrictionValid A S) (I J : Finset ↥S) (e : I ⊆ J)

theorem pcv_adjoinRel (m : ℤ) (p p' : ℕ)
    (h : d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ) - p = m)
    (h' : d + (GA.dimE A.lab Finset.univ : ℤ) - p' = m)
    (hp : p + GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) = p')
    (hd : GA.dimE (A.restrict S g).lab Finset.univ +
      GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) =
      GA.dimE A.lab Finset.univ)
    (x : ((partialRel (A.restrict S g) R I J).obj (fullSupport X)).X m)
    (zc : (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X 0) :
    pcv R A (GA.upSet S I) (GA.upSet S J) m p' h'
        (((adjoinRel A R S g I J e (fullSupport X)).f m).hom
          (HA.tensorIn ((partialRel (A.restrict S g) R I J).obj (fullSupport X))
            (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
            m m 0 (add_zero m) (x ⊗ₜ[R] zc))) =
      gten R (extendDeformation A S g I J e) (extendDeformation_mapsTo A S g I J e (fullSupport X))
        (adjoinEquiv A.lab S) hp hd (finrank_obstruction (A.restrict S g).lab Finset.univ)
        (finrank_obstruction A.lab _) (pcv R (A.restrict S g) I J m p h x)
        (topVal R A.lab _ zc) := by
  subst hp
  set a := (HA.regradeIso R (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))
    (twistedChains (A.restrict S g) R I J (fullSupport X)) p).hom
      (HA.castX ((partialRel (A.restrict S g) R I J).obj (fullSupport X)) h.symm x) with ha
  set b := topEquiv R (vectorChains R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
    (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) zc with hb
  have hx : HA.castX ((partialRel (A.restrict S g) R I J).obj (fullSupport X)) h.symm x =
      (HA.regradeIso R (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))
        (twistedChains (A.restrict S g) R I J (fullSupport X)) p).inv a :=
    (Iso.hom_inv_id_apply (HA.regradeIso R (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))
      (twistedChains (A.restrict S g) R I J (fullSupport X)) p) _).symm
  have hy : HA.castX (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
      (show (0 : ℤ) = (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) -
        (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) from
          (sub_self _).symm) zc =
      (HA.regradeIso R (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
        (vectorChains R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
        (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))).inv b :=
    (Iso.hom_inv_id_apply (HA.regradeIso R
      (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
      (vectorChains R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
      (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) _).symm
  have hc := tensorIn_castX R _ _ _ (adjoinRel A R S g I J e (fullSupport X)) (n := m) (i := m)
    (j := 0) h.symm
    (show (0 : ℤ) = (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) -
      (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) from
        (sub_self _).symm)
    h'.symm (add_zero m) (by omega) x zc
  rw [hx, hy] at hc
  have hP := DeformationProduct.productMap_component R A.lab S
    (supp (A.restrict S g) I J (fullSupport X))ᶜ
    (adjoinOldAct A S g I J) (adjoinOldAct_mapsTo A S g I J (fullSupport X))
    (supp A (GA.upSet S I) (GA.upSet S J) (fullSupport X))ᶜ
    (adjoinNewAct A S I J) (adjoinNewAct_mapsTo A S I J (fullSupport X))
    (extendDeformation A S g I J e) (extendDeformation_mapsTo A S g I J e (fullSupport X))
    (fun γ p v => extendDeformation_equivariant A S g I J e p v γ)
    (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))
    (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
    (d + (GA.dimE A.lab Finset.univ : ℤ)) (adjoin_degree A S g)
    p (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) a b
  have hsign : HA.shiftSign R ((d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ)) *
      ((GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) -
        (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ))) = 1 := by
    rw [sub_self, mul_zero]
    rfl
  rw [hsign, one_smul] at hP
  change fixedVal R A.lab Finset.univ
    (HA.singularPair R (supp A (GA.upSet S I) (GA.upSet S J) (fullSupport X))ᶜ)
    (deformChainAct A R (GA.upSet S I) (GA.upSet S J) (fullSupport X))
    (p + GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
    ((HA.regradeIso R (d + (GA.dimE A.lab Finset.univ : ℤ))
      (twistedChains A R (GA.upSet S I) (GA.upSet S J) (fullSupport X))
      (p + GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))).hom
      (HA.castX ((partialRel A R (GA.upSet S I) (GA.upSet S J)).obj (fullSupport X)) h'.symm
        (((adjoinRel A R S g I J e (fullSupport X)).f m).hom
          (HA.tensorIn _ _ m m 0 (add_zero m) (x ⊗ₜ[R] zc))))) = _
  rw [hc]
  refine hP.trans ?_
  change DeformationProduct.rawPair R A.lab S _ _ _ _ p
      (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
      (pcv R (A.restrict S g) I J m p h x)
      (topVal R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) zc) =
    gten R (extendDeformation A S g I J e) _ (adjoinEquiv A.lab S) _ _ _ _
      (pcv R (A.restrict S g) I J m p h x)
      (topVal R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) zc)
  generalize pcv R (A.restrict S g) I J m p h x = u
  generalize topVal R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) zc = v
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | tmul c φ =>
    induction v using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul d ψ => rfl

end Adjoin

end ImplicitAtlas.Full.FA.AugmentedCoherence.Enlarge
