import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.Alg
import ImplicitAtlas.Impl.Full.VA.WeightedIntervals.Order

/-!
# Compatibility of the two diagonal orientation identifications through the `(I, I')` slice

The two transfers of a class of the `(I, I')` vertex to the diagonal vertices have the same
value in the orientation stalk.  At boundary points both values vanish; at interior points the
local descriptions are compared through the normal chart and the compatibility of the
orientation data with normal comparisons.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set Opposite
open scoped TensorProduct
noncomputable section

namespace ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh

open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.PartialPurity
open ImplicitAtlas.Full.GA.NormalProduct

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

/-! ## Small transport lemmas -/

section Small
variable (R : Type) [CommRing R]

theorem eqToHom_symm_hom {M N : ModuleCat.{0} R} (h : M = N) (x : M) :
    (eqToHom h.symm).hom ((eqToHom h).hom x) = x := by
  subst h
  rfl

theorem inverseCross_symm_tmul' (l : HA.RelativeShuffleLeibniz R) {U V : Type}
    [TopologicalSpace U] [TopologicalSpace V] (w : U × V) (x : U) (v : V) (hw : w = (x, v))
    (r m n : ℕ) (hr : r = m + n)
    (hb : Function.Bijective (HA.pointCross R l x v m n)) (a : pointH R x m)
    (b : pointH R v n) :
    (inverseCross R l w x v hw r m n hr hb).symm (a ⊗ₜ[R] b) =
      castPt R hw.symm r (degCast R (x, v) hr.symm
        (HA.pointCross R l x v m n (a ⊗ₜ[R] b))) := by
  subst hw
  rw [castPt_rfl, inverseCross_symm_tmul]

theorem hmap_smul {K L : CochainComplex (ModuleCat.{0} R) ℤ} (r : R) (f : K ⟶ L) (n : ℤ)
    (a : K.homology n) :
    (HomologicalComplex.homologyMap (r • f) n).hom a =
      r • (HomologicalComplex.homologyMap f n).hom a := by
  have e : HomologicalComplex.homologyMap (r • f) n =
      r • HomologicalComplex.homologyMap f n := by
    change ShortComplex.homologyMap
        (r • (HomologicalComplex.shortComplexFunctor _ _ n).map f) = _
    rw [ShortComplex.homologyMap_smul]
    rfl
  rw [e]
  rfl

theorem extend_hmap {K L : ChainComplex (ModuleCat.{0} R) ℕ} (φ : K ⟶ L) (m : ℤ) (n : ℕ)
    (j : ℤ) (hj : (chainIndex m).f n = j) (z : (K.extend (chainIndex m)).homology j) :
    (HomologicalComplex.homologyMap (HomologicalComplex.extendMap φ (chainIndex m)) j).hom z =
      (L.extendHomologyIso (chainIndex m) hj).inv.hom
        ((HomologicalComplex.homologyMap φ n).hom
          ((K.extendHomologyIso (chainIndex m) hj).hom.hom z)) := by
  have nat := HomologicalComplex.extendHomologyIso_hom_naturality φ (chainIndex m) hj
  have h2 := congrArg (fun f => (L.extendHomologyIso (chainIndex m) hj).inv.hom (f.hom z)) nat
  refine Eq.trans ?_ h2
  change _ = ((L.extendHomologyIso (chainIndex m) hj).hom ≫
    (L.extendHomologyIso (chainIndex m) hj).inv).hom
      ((HomologicalComplex.homologyMap (HomologicalComplex.extendMap φ (chainIndex m)) j).hom z)
  rw [Iso.hom_inv_id]
  rfl

theorem homology_surj {K L : ChainComplex (ModuleCat.{0} R) ℕ} (f : K ⟶ L) (hf : QuasiIso f)
    (n : ℕ) : Function.Surjective (HomologicalComplex.homologyMap f n).hom := by
  have : QuasiIsoAt f n := hf.quasiIsoAt n
  have : IsIso (HomologicalComplex.homologyMap f n) :=
    (quasiIsoAt_iff_isIso_homologyMap f n).1 this
  exact (ModuleCat.epi_iff_surjective _).1 inferInstance

theorem hmap_comp_apply {K L M : ChainComplex (ModuleCat.{0} R) ℕ} (f : K ⟶ L) (g : L ⟶ M)
    (n : ℕ) (a : K.homology n) :
    (HomologicalComplex.homologyMap g n).hom ((HomologicalComplex.homologyMap f n).hom a) =
      (HomologicalComplex.homologyMap (f ≫ g) n).hom a := by
  rw [HomologicalComplex.homologyMap_comp]
  rfl

theorem degCast_degCast {Y : Type} [TopologicalSpace Y] (y : Y) {r s t : ℕ} (h1 : r = s)
    (h2 : s = t) (a : pointH R y r) :
    degCast R y h2 (degCast R y h1 a) = degCast R y (h1.trans h2) a := by
  subst h1 h2
  rfl

theorem pointMap_id' {Y : Type} [TopologicalSpace Y] (y : Y) (n : ℕ)
    (h : MapsTo (ContinuousMap.id Y) {y}ᶜ {y}ᶜ) (a : pointH R y n) :
    pointMap R y y n (ContinuousMap.id Y) h a = a :=
  homology_pairMap_id R _ (fun _ => rfl) _ n a

end Small

/-! ## The normal factor -/

section Normal
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (u : GA.NormalProductLaws A R) {I I' : Finset ι} (hII' : I ⊆ I')

/-- `E_{I' ∖ I} × E_{A ∖ I'} ≅ E_{A ∖ I}`. -/
def psiE : GA.E A.lab (I' \ I) × GA.E A.lab (Finset.univ \ I') ≃ₜ
    GA.E A.lab (Finset.univ \ I) where
  toFun w a :=
    if h : a.val ∈ I' then w.1 ⟨a.val, Finset.mem_sdiff.2 ⟨h, (Finset.mem_sdiff.1 a.2).2⟩⟩
    else w.2 ⟨a.val, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h⟩⟩
  invFun k := (r1 A I I' k, r2 A hII' k)
  left_inv w := by
    refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
    · exact dif_pos (Finset.mem_sdiff.1 a.2).1
    · exact dif_neg (Finset.mem_sdiff.1 a.2).2
  right_inv k := by
    funext a
    show dite _ _ _ = k a
    split_ifs <;> rfl
  continuous_toFun := by
    refine continuous_pi fun a => ?_
    by_cases h : a.val ∈ I'
    · simp only [dif_pos h]
      exact (continuous_apply _).comp continuous_fst
    · simp only [dif_neg h]
      exact (continuous_apply _).comp continuous_snd
  continuous_invFun := (r1 A I I').continuous.prod_mk (r2 A hII').continuous

theorem psiE_zero : psiE A hII' (0, 0) = 0 := by
  have h : (psiE A hII').symm 0 = (0, 0) := rfl
  rw [← h, Homeomorph.apply_symm_apply]

include hII' in
theorem dim_split : GA.dimE A.lab (Finset.univ \ I) =
    GA.dimE A.lab (I' \ I) + GA.dimE A.lab (Finset.univ \ I') := by
  have h : I' \ I ⊆ Finset.univ \ I :=
    Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _)
  have e : (Finset.univ \ I) \ (I' \ I) = Finset.univ \ I' := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    have := @hII' a
    tauto
  rw [← e]
  exact sum_dim A.lab h

theorem psiE_mapsTo : MapsTo (psiE A hII') ({((0 : GA.E A.lab (I' \ I)),
    (0 : GA.E A.lab (Finset.univ \ I')))}ᶜ) ({0}ᶜ) := fun w hw e => hw (by
  have e' : psiE A hII' w = psiE A hII' (0, 0) := by
    rw [psiE_zero]
    exact e
  exact (psiE A hII').injective e')

/-- The normal element `v = n × v'` of `o_{E_{A ∖ I}}`. -/
def vOf (n : GA.ObsLine A.lab (I' \ I) R) (v' : GA.ObsLine A.lab (Finset.univ \ I') R) :
    GA.ObsLine A.lab (Finset.univ \ I) R :=
  pointMap R ((0 : GA.E A.lab (I' \ I)), (0 : GA.E A.lab (Finset.univ \ I')))
    (0 : GA.E A.lab (Finset.univ \ I)) (GA.dimE A.lab (Finset.univ \ I))
    ⟨psiE A hII', (psiE A hII').continuous⟩ (psiE_mapsTo A hII')
    (degCast R ((0 : GA.E A.lab (I' \ I)), (0 : GA.E A.lab (Finset.univ \ I')))
      (dim_split A hII').symm
      (HA.pointCross R u.leibniz (0 : GA.E A.lab (I' \ I)) (0 : GA.E A.lab (Finset.univ \ I'))
        (GA.dimE A.lab (I' \ I)) (GA.dimE A.lab (Finset.univ \ I')) (n ⊗ₜ[R] v')))

/-- Associativity of the decompositions of the obstruction line. -/
theorem obsCross_assoc (w1 : GA.ObsLine A.lab I R) (n : GA.ObsLine A.lab (I' \ I) R)
    (v' : GA.ObsLine A.lab (Finset.univ \ I') R) :
    VA.obsCross A R u I w1 (vOf A R u hII' n v') =
      VA.obsCross A R u I' ((GA.obsDecomposition A R u I I' hII').symm (w1 ⊗ₜ[R] n)) v' := by
  -- abbreviations for the points
  let E1 := GA.E A.lab I
  let E2 := GA.E A.lab (I' \ I)
  let E3 := GA.E A.lab (Finset.univ \ I')
  let m1 := GA.dimE A.lab I
  let m2 := GA.dimE A.lab (I' \ I)
  let m3 := GA.dimE A.lab (Finset.univ \ I')
  let P := HA.pointCross R u.leibniz (0 : E1) (0 : E2) m1 m2 (w1 ⊗ₜ[R] n)
  let Q := HA.pointCross R u.leibniz ((0 : E1), (0 : E2)) (0 : E3) (m1 + m2) m3 (P ⊗ₜ[R] v')
  have hN : (m1 + m2) + m3 = GA.dimE A.lab (Finset.univ : Finset ι) := by
    have h1 := sum_dim A.lab (Finset.subset_univ I)
    have h2 := dim_split A hII' (I := I) (I' := I')
    omega
  -- right hand side
  have hR : VA.obsCross A R u I' ((GA.obsDecomposition A R u I I' hII').symm (w1 ⊗ₜ[R] n)) v' =
      coordsSymm R A I' Finset.univ (Finset.subset_univ I') (GA.dimE A.lab Finset.univ)
        (degCast R _ (sum_dim A.lab (Finset.subset_univ I')).symm
          (HA.pointCross R u.leibniz (0 : GA.E A.lab I') (0 : E3) (GA.dimE A.lab I') m3
            (coordsSymm R A I I' hII' (GA.dimE A.lab I')
              (degCast R ((0 : E1), (0 : E2)) (sum_dim A.lab hII').symm P) ⊗ₜ[R] v'))) := by
    unfold VA.obsCross
    rw [obsDecomposition_symm_tmul, obsDecomposition_symm_tmul]
  have hL : VA.obsCross A R u I w1 (vOf A R u hII' n v') =
      coordsSymm R A I Finset.univ (Finset.subset_univ I) (GA.dimE A.lab Finset.univ)
        (degCast R _ (sum_dim A.lab (Finset.subset_univ I)).symm
          (HA.pointCross R u.leibniz (0 : E1) (0 : GA.E A.lab (Finset.univ \ I)) m1
            (GA.dimE A.lab (Finset.univ \ I)) (w1 ⊗ₜ[R] vOf A R u hII' n v'))) := by
    unfold VA.obsCross
    rw [obsDecomposition_symm_tmul]
  -- the coordinate maps
  let c1 : C(E1 × E2, GA.E A.lab I') :=
    ⟨(coordinates A.lab hII').symm, (coordinates A.lab hII').symm.continuous⟩
  have hc1 : MapsTo c1 ({((0 : E1), (0 : E2))}ᶜ) ({0}ᶜ) := fun w hw e => hw (by
    have e' : (coordinates A.lab hII').symm w = 0 := e
    rw [← coords_symm_zero A I I' hII'] at e'
    exact (coordinates A.lab hII').symm.injective e')
  let ps : C(E2 × E3, GA.E A.lab (Finset.univ \ I)) := ⟨psiE A hII', (psiE A hII').continuous⟩
  let α : C((E1 × E2) × E3, E1 × (E2 × E3)) :=
    ⟨fun w => (w.1.1, (w.1.2, w.2)), (continuous_fst.comp continuous_fst).prod_mk
      ((continuous_snd.comp continuous_fst).prod_mk continuous_snd)⟩
  have hα : MapsTo α ({(((0 : E1), (0 : E2)), (0 : E3))}ᶜ) ({((0 : E1), ((0 : E2), (0 : E3)))}ᶜ) :=
    fun w hw e => hw (by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg (fun z => z.2.1) e
      have e3 := congrArg (fun z => z.2.2) e
      exact Prod.ext (Prod.ext e1 e2) e3)
  have hidm : MapsTo (ContinuousMap.id E3) ({0}ᶜ) ({0}ᶜ) := fun _ h => h
  have hid1 : MapsTo (ContinuousMap.id E1) ({0}ᶜ) ({0}ᶜ) := fun _ h => h
  have hf1 : MapsTo (ContinuousMap.prodMap c1 (ContinuousMap.id E3))
      ({(((0 : E1), (0 : E2)), (0 : E3))}ᶜ) ({((0 : GA.E A.lab I'), (0 : E3))}ᶜ) :=
    fun w hw e => hw (by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      refine Prod.ext ?_ e2
      have : (coordinates A.lab hII').symm w.1 = 0 := e1
      rw [← coords_symm_zero A I I' hII'] at this
      exact (coordinates A.lab hII').symm.injective this)
  have hf2 : MapsTo (ContinuousMap.prodMap (ContinuousMap.id E1) ps)
      ({((0 : E1), ((0 : E2), (0 : E3)))}ᶜ) ({((0 : E1), (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ) :=
    fun w hw e => hw (by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      refine Prod.ext e1 ?_
      have : psiE A hII' w.2 = psiE A hII' (0, 0) := by
        rw [psiE_zero]
        exact e2
      exact (psiE A hII').injective this)
  -- right hand side as the image of `Q`
  have hR2 : HA.pointCross R u.leibniz (0 : GA.E A.lab I') (0 : E3) (GA.dimE A.lab I') m3
        (coordsSymm R A I I' hII' (GA.dimE A.lab I')
          (degCast R ((0 : E1), (0 : E2)) (sum_dim A.lab hII').symm P) ⊗ₜ[R] v') =
      degCast R ((0 : GA.E A.lab I'), (0 : E3))
        (show (m1 + m2) + m3 = GA.dimE A.lab I' + m3 by rw [sum_dim A.lab hII'])
        (pointMap R (((0 : E1), (0 : E2)), (0 : E3)) ((0 : GA.E A.lab I'), (0 : E3))
          ((m1 + m2) + m3) (ContinuousMap.prodMap c1 (ContinuousMap.id E3)) hf1 Q) := by
    have key : ∀ (k : ℕ) (hk : m1 + m2 = k),
        HA.pointCross R u.leibniz (0 : GA.E A.lab I') (0 : E3) k m3
          (pointMap R ((0 : E1), (0 : E2)) (0 : GA.E A.lab I') k c1 hc1
            (degCast R ((0 : E1), (0 : E2)) hk P) ⊗ₜ[R] v') =
        degCast R ((0 : GA.E A.lab I'), (0 : E3)) (show (m1 + m2) + m3 = k + m3 by rw [hk])
          (pointMap R (((0 : E1), (0 : E2)), (0 : E3)) ((0 : GA.E A.lab I'), (0 : E3))
            ((m1 + m2) + m3) (ContinuousMap.prodMap c1 (ContinuousMap.id E3)) hf1 Q) := by
      intro k hk
      subst hk
      rw [degCast_rfl, degCast_rfl]
      refine Eq.trans ?_ (ImplicitAtlas.Full.HA.Impl.LocalCross.pointCross_natural R u.leibniz
        ((0 : E1), (0 : E2)) (0 : E3) (0 : GA.E A.lab I') (0 : E3) c1 (ContinuousMap.id E3)
        hc1 hidm hf1 (m1 + m2) m3 P v').symm
      congr 2
      congr 1
      exact (homology_pairMap_id R (ContinuousMap.id E3) (fun _ => rfl) hidm m3 v').symm
    exact key (GA.dimE A.lab I') (sum_dim A.lab hII').symm
  -- left hand side as the image of `Q`
  have hL2 : HA.pointCross R u.leibniz (0 : E1) (0 : GA.E A.lab (Finset.univ \ I)) m1
        (GA.dimE A.lab (Finset.univ \ I)) (w1 ⊗ₜ[R] vOf A R u hII' n v') =
      degCast R ((0 : E1), (0 : GA.E A.lab (Finset.univ \ I)))
        (show (m1 + m2) + m3 = m1 + GA.dimE A.lab (Finset.univ \ I) by
          rw [dim_split A hII', Nat.add_assoc])
        (pointMap R ((0 : E1), ((0 : E2), (0 : E3))) ((0 : E1), (0 : GA.E A.lab (Finset.univ \ I)))
          ((m1 + m2) + m3) (ContinuousMap.prodMap (ContinuousMap.id E1) ps) hf2
          (pointMap R (((0 : E1), (0 : E2)), (0 : E3)) ((0 : E1), ((0 : E2), (0 : E3)))
            ((m1 + m2) + m3) α hα Q)) := by
    have hQ : pointMap R (((0 : E1), (0 : E2)), (0 : E3)) ((0 : E1), ((0 : E2), (0 : E3)))
          ((m1 + m2) + m3) α hα Q =
        degCast R ((0 : E1), ((0 : E2), (0 : E3))) (Nat.add_assoc m1 m2 m3).symm
          (HA.pointCross R u.leibniz (0 : E1) ((0 : E2), (0 : E3)) m1 (m2 + m3)
            (w1 ⊗ₜ[R] HA.pointCross R u.leibniz (0 : E2) (0 : E3) m2 m3 (n ⊗ₜ[R] v'))) := by
      refine Eq.trans (ImplicitAtlas.Full.HA.Impl.PointCrossAssoc.pointCross_assoc R u.leibniz
        (0 : E1) (0 : E2) (0 : E3) m1 m2 m3 w1 n v' α (fun _ => rfl) hα) ?_
      have key : ∀ (r : ℕ) (hr : m1 + (m2 + m3) = r)
          (h : pointH R ((0 : E1), ((0 : E2), (0 : E3))) (m1 + (m2 + m3)) =
            pointH R ((0 : E1), ((0 : E2), (0 : E3))) r)
          (a : pointH R ((0 : E1), ((0 : E2), (0 : E3))) (m1 + (m2 + m3))),
          ImplicitAtlas.Full.HA.relCast R h a = degCast R _ hr a := by
        intro r hr h a
        subst hr
        rfl
      exact key _ _ _ _
    rw [hQ]
    have key : ∀ (k : ℕ) (hk : m2 + m3 = k),
        HA.pointCross R u.leibniz (0 : E1) (0 : GA.E A.lab (Finset.univ \ I)) m1 k
          (w1 ⊗ₜ[R] pointMap R ((0 : E2), (0 : E3)) (0 : GA.E A.lab (Finset.univ \ I)) k ps
            (psiE_mapsTo A hII') (degCast R ((0 : E2), (0 : E3)) hk
              (HA.pointCross R u.leibniz (0 : E2) (0 : E3) m2 m3 (n ⊗ₜ[R] v')))) =
        degCast R ((0 : E1), (0 : GA.E A.lab (Finset.univ \ I)))
          (show (m1 + m2) + m3 = m1 + k by rw [← hk, Nat.add_assoc])
          (pointMap R ((0 : E1), ((0 : E2), (0 : E3))) ((0 : E1), (0 : GA.E A.lab (Finset.univ \ I)))
            ((m1 + m2) + m3) (ContinuousMap.prodMap (ContinuousMap.id E1) ps) hf2
            (degCast R ((0 : E1), ((0 : E2), (0 : E3))) (Nat.add_assoc m1 m2 m3).symm
              (HA.pointCross R u.leibniz (0 : E1) ((0 : E2), (0 : E3)) m1 (m2 + m3)
                (w1 ⊗ₜ[R] HA.pointCross R u.leibniz (0 : E2) (0 : E3) m2 m3
                  (n ⊗ₜ[R] v'))))) := by
      intro k hk
      subst hk
      rw [degCast_rfl, pointMap_degCast]
      have dd : ∀ {r s t : ℕ} (h1 : r = s) (h2 : s = t)
          (a : pointH R ((0 : E1), (0 : GA.E A.lab (Finset.univ \ I))) r),
          degCast R _ h2 (degCast R _ h1 a) = degCast R _ (h1.trans h2) a := by
        intro r s t h1 h2 a
        subst h1 h2
        rfl
      rw [dd]
      have d1 : ∀ {r : ℕ} (h : r = r)
          (a : pointH R ((0 : E1), (0 : GA.E A.lab (Finset.univ \ I))) r),
          degCast R _ h a = a := fun _ _ => rfl
      rw [d1]
      refine Eq.trans ?_ (ImplicitAtlas.Full.HA.Impl.LocalCross.pointCross_natural R u.leibniz
        (0 : E1) ((0 : E2), (0 : E3)) (0 : E1) (0 : GA.E A.lab (Finset.univ \ I))
        (ContinuousMap.id E1) ps hid1 (psiE_mapsTo A hII') hf2 m1 (m2 + m3) w1
        (HA.pointCross R u.leibniz (0 : E2) (0 : E3) m2 m3 (n ⊗ₜ[R] v'))).symm
      congr 2
      congr 1
      exact (homology_pairMap_id R (ContinuousMap.id E1) (fun _ => rfl) hid1 m1 w1).symm
    exact key (GA.dimE A.lab (Finset.univ \ I)) (dim_split A hII').symm
  rw [hL, hR, hL2, hR2]
  -- both sides are images of `Q`
  have dd : ∀ {Y : Type} [TopologicalSpace Y] (y : Y) {r s t : ℕ} (h1 : r = s) (h2 : s = t)
      (a : pointH R y r), degCast R y h2 (degCast R y h1 a) = degCast R y (h1.trans h2) a := by
    intro Y _ y r s t h1 h2 a
    subst h1 h2
    rfl
  unfold coordsSymm
  rw [dd, dd, pointMap_degCast, pointMap_degCast]
  congr 1
  rw [pointMap_comp, pointMap_comp, pointMap_comp]
  refine pointMap_congr R _ _ (fun w => ?_) _ _ _ _
  funext a
  show (coordinates A.lab (Finset.subset_univ I)).symm (w.1.1, psiE A hII' (w.1.2, w.2)) a =
    (coordinates A.lab (Finset.subset_univ I')).symm
      ((coordinates A.lab hII').symm w.1, w.2) a
  change dite (a.val ∈ I) _ _ = dite (a.val ∈ I') _ _
  by_cases h : a.val ∈ I
  · rw [dif_pos h, dif_pos (hII' h)]
    change _ = dite (a.val ∈ I) _ _
    rw [dif_pos h]
  · rw [dif_neg h]
    change dite (a.val ∈ I') _ _ = _
    by_cases h' : a.val ∈ I'
    · rw [dif_pos h', dif_pos h']
      change _ = dite (a.val ∈ I) _ _
      rw [dif_neg h]
    · rw [dif_neg h', dif_neg h']

/-- The comparison of the two local descriptions through the normal chart. -/
theorem normal_cross (y : A.Regular I) (z : A.Regular I') (hz : z.val ∉ A.charts.bd I')
    (c : GA.NormalModel A I I' y z) (η : pointH R y (GA.regDim A I))
    (n : GA.ObsLine A.lab (I' \ I) R) (e2 : R ≃ₗ[R] GA.ObsLine A.lab (Finset.univ \ I') R)
    (ζ : pointH R z (GA.regDim A I')) (hm : GA.regDim A I + GA.dimE A.lab (I' \ I) =
      GA.regDim A I') (k : ℕ)
    (h1 : GA.regDim A I + GA.dimE A.lab (Finset.univ \ I) = k)
    (h2 : GA.regDim A I' + GA.dimE A.lab (Finset.univ \ I') = k)
    (h0 : (y, (0 : GA.E A.lab (Finset.univ \ I))) ∈ NPhi c)
    (β : pointH R (⟨(y, 0), h0⟩ : NPhi c) k)
    (hβ1 : pointInclusion R (NPhi c) (y, (0 : GA.E A.lab (Finset.univ \ I))) h0 k β =
      degCast R (y, (0 : GA.E A.lab (Finset.univ \ I))) h1
        (HA.pointCross R u.leibniz y (0 : GA.E A.lab (Finset.univ \ I)) (GA.regDim A I)
          (GA.dimE A.lab (Finset.univ \ I)) (η ⊗ₜ[R] vOf A R u hII' n (e2 1))))
    (hΦ : MapsTo (Phi c hII') ({⟨(y, 0), h0⟩}ᶜ : Set (NPhi c))
      ({(z, (0 : GA.E A.lab (Finset.univ \ I')))}ᶜ))
    (hβ2 : pointMap R (⟨(y, 0), h0⟩ : NPhi c) (z, (0 : GA.E A.lab (Finset.univ \ I'))) k
        (Phi c hII') hΦ β =
      degCast R (z, (0 : GA.E A.lab (Finset.univ \ I'))) h2
        (HA.pointCross R u.leibniz z (0 : GA.E A.lab (Finset.univ \ I')) (GA.regDim A I')
          (GA.dimE A.lab (Finset.univ \ I')) (ζ ⊗ₜ[R] e2 1))) :
    HA.pointTransport R u.excision c.chart z c.atSource (GA.regDim A I') ζ =
      castPt R c.atPoint.symm (GA.regDim A I')
        (degCast R (y, (0 : GA.E A.lab (I' \ I))) hm
          (HA.pointCross R u.leibniz y (0 : GA.E A.lab (I' \ I)) (GA.regDim A I)
            (GA.dimE A.lab (I' \ I)) (η ⊗ₜ[R] n))) := by
  let E2 := GA.E A.lab (I' \ I)
  let E3 := GA.E A.lab (Finset.univ \ I')
  let E := GA.E A.lab (Finset.univ \ I)
  let m := GA.regDim A I
  let m2 := GA.dimE A.lab (I' \ I)
  let m3 := GA.dimE A.lab (Finset.univ \ I')
  haveI : T2Space (A.Regular I) := inferInstanceAs (T2Space {p // p ∈ A.charts.reg I})
  haveI : T2Space (A.Regular I') := inferInstanceAs (T2Space {p // p ∈ A.charts.reg I'})
  have hq0 : (y, (0 : E2)) ∈ c.chart.target := by
    rw [← c.atPoint]
    exact c.chart.map_source c.atSource
  let T : Set (A.Regular I × E2) := c.chart.target
  have hTo : IsOpen T := c.chart.open_target
  let q0 : T := ⟨(y, 0), hq0⟩
  let P := degCast R (y, (0 : E2)) hm
    (HA.pointCross R u.leibniz y (0 : E2) m m2 (η ⊗ₜ[R] n))
  obtain ⟨ζT, hζT⟩ := (u.excision (A.Regular I × E2) T hTo (y, 0) hq0 (GA.regDim A I')).2 P
  let χ : C(T, A.Regular I') := ⟨fun t => c.chart.symm t.val,
    c.chart.continuousOn_symm.comp_continuous continuous_subtype_val (fun t => t.2)⟩
  have hχz : χ q0 = z := by
    show c.chart.symm (y, 0) = z
    rw [← c.atPoint]
    exact c.chart.left_inv c.atSource
  have hχ : MapsTo χ ({q0}ᶜ) ({z}ᶜ) := fun t ht e => ht (by
    have e' : c.chart.symm t.val = z := e
    have : t.val = (y, 0) :=
      ((c.chart.right_inv t.2).symm.trans (congrArg c.chart e')).trans c.atPoint
    exact Subtype.ext this)
  -- the lift of `β`
  let j : C(T × E3, NPhi c) := ⟨fun w => ⟨(w.1.val.1, psiE A hII' (w.1.val.2, w.2)), by
      show (w.1.val.1, r1 A I I' (psiE A hII' (w.1.val.2, w.2))) ∈ c.chart.target
      have e : r1 A I I' (psiE A hII' (w.1.val.2, w.2)) = w.1.val.2 :=
        congrArg Prod.fst ((psiE A hII').symm_apply_apply (w.1.val.2, w.2))
      rw [e]
      exact w.1.2⟩, by
    refine Continuous.subtype_mk (Continuous.prod_mk ?_ ?_) _
    · exact continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
    · exact (psiE A hII').continuous.comp
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prod_mk
          continuous_snd)⟩
  have hj : MapsTo j ({(q0, (0 : E3))}ᶜ) ({⟨(y, 0), h0⟩}ᶜ) := fun w hw e => hw (by
    have e' : (w.1.val.1, psiE A hII' (w.1.val.2, w.2)) = (y, (0 : E)) :=
      congrArg Subtype.val e
    have e1 := congrArg Prod.fst e'
    have e2' : psiE A hII' (w.1.val.2, w.2) = psiE A hII' (0, 0) := by
      rw [psiE_zero]
      exact congrArg Prod.snd e'
    have e3 := (psiE A hII').injective e2'
    have e4 : w.1.val.2 = 0 := congrArg Prod.fst e3
    have e5 : w.2 = 0 := congrArg Prod.snd e3
    exact Prod.ext (Subtype.ext (Prod.ext e1 e4)) e5)
  have hm3 : GA.regDim A I' + m3 = k := h2
  let S := HA.pointCross R u.leibniz q0 (0 : E3) (GA.regDim A I') m3 (ζT ⊗ₜ[R] e2 1)
  let γ := pointMap R (q0, (0 : E3)) (⟨(y, 0), h0⟩ : NPhi c) (GA.regDim A I' + m3) j hj S
  have hγ : γ = degCast R (⟨(y, 0), h0⟩ : NPhi c) hm3.symm β := by
    apply (u.excision (VA.SliceSpace A I) (NPhi c) (isOpen_NPhi c) (y, 0) h0 _).1
    have hr : pointInclusion R (NPhi c) (y, (0 : E)) h0 (GA.regDim A I' + m3)
          (degCast R (⟨(y, 0), h0⟩ : NPhi c) hm3.symm β) =
        degCast R (y, (0 : E)) hm3.symm
          (pointInclusion R (NPhi c) (y, (0 : E)) h0 k β) := by
      unfold pointInclusion
      rw [pointMap_degCast]
    rw [hr, hβ1]
    -- compute the inclusion of the lift
    have key : ∀ (r : ℕ) (hr : m + m2 = r),
        pointMap R (q0, (0 : E3)) (y, (0 : E)) (r + m3)
          ((⟨Subtype.val, continuous_subtype_val⟩ : C(NPhi c, VA.SliceSpace A I)).comp j)
          (fun w hw e => hj hw (Subtype.ext e))
          (HA.pointCross R u.leibniz q0 (0 : E3) r m3
            ((LinearEquiv.ofBijective _ (u.excision (A.Regular I × E2) T hTo (y, 0) hq0 r)).symm
              (degCast R (y, (0 : E2)) hr
                (HA.pointCross R u.leibniz y (0 : E2) m m2 (η ⊗ₜ[R] n))) ⊗ₜ[R] e2 1)) =
        degCast R (y, (0 : E)) (show m + GA.dimE A.lab (Finset.univ \ I) = r + m3 by
            rw [dim_split A hII', ← hr, Nat.add_assoc])
          (HA.pointCross R u.leibniz y (0 : E) m (GA.dimE A.lab (Finset.univ \ I))
            (η ⊗ₜ[R] vOf A R u hII' n (e2 1))) := by
      intro r hr
      subst hr
      rw [degCast_rfl]
      obtain ⟨ζ0, hζ0⟩ : ∃ ζ0, ζ0 = (LinearEquiv.ofBijective _
          (u.excision (A.Regular I × E2) T hTo (y, 0) hq0 (m + m2))).symm
          (HA.pointCross R u.leibniz y (0 : E2) m m2 (η ⊗ₜ[R] n)) := ⟨_, rfl⟩
      rw [← hζ0]
      have hζ1 : pointInclusion R T (y, (0 : E2)) hq0 (m + m2) ζ0 =
          HA.pointCross R u.leibniz y (0 : E2) m m2 (η ⊗ₜ[R] n) := by
        rw [hζ0]
        exact (LinearEquiv.ofBijective _
          (u.excision (A.Regular I × E2) T hTo (y, 0) hq0 (m + m2))).apply_symm_apply _
      -- the three factors of the lift
      let val2 : C(T, A.Regular I × E2) := ⟨Subtype.val, continuous_subtype_val⟩
      have hval : MapsTo val2 ({q0}ᶜ) ({(y, (0 : E2))}ᶜ) := fun _ h e => h (Subtype.ext e)
      have hidm : MapsTo (ContinuousMap.id E3) ({0}ᶜ) ({0}ᶜ) := fun _ h => h
      have hf0 : MapsTo (ContinuousMap.prodMap val2 (ContinuousMap.id E3))
          ({(q0, (0 : E3))}ᶜ) ({((y, (0 : E2)), (0 : E3))}ᶜ) := fun w hw e => hw
        (by
          have e' : (w.1.val, w.2) = ((y, (0 : E2)), (0 : E3)) := e
          have e1 : w.1.val = (y, 0) := congrArg Prod.fst e'
          have e2' : w.2 = 0 := congrArg Prod.snd e'
          exact Prod.ext (Subtype.ext e1) e2')
      let α : C((A.Regular I × E2) × E3, A.Regular I × (E2 × E3)) :=
        ⟨fun w => (w.1.1, (w.1.2, w.2)), (continuous_fst.comp continuous_fst).prod_mk
          ((continuous_snd.comp continuous_fst).prod_mk continuous_snd)⟩
      have hα : MapsTo α ({((y, (0 : E2)), (0 : E3))}ᶜ) ({(y, ((0 : E2), (0 : E3)))}ᶜ) :=
        fun w hw e => hw (by
          have e1 := congrArg Prod.fst e
          have e2' := congrArg (fun z => z.2.1) e
          have e3 := congrArg (fun z => z.2.2) e
          exact Prod.ext (Prod.ext e1 e2') e3)
      let ps : C(E2 × E3, E) := ⟨psiE A hII', (psiE A hII').continuous⟩
      have hid1 : MapsTo (ContinuousMap.id (A.Regular I)) ({y}ᶜ) ({y}ᶜ) := fun _ h => h
      have hf2 : MapsTo (ContinuousMap.prodMap (ContinuousMap.id (A.Regular I)) ps)
          ({(y, ((0 : E2), (0 : E3)))}ᶜ) ({(y, (0 : E))}ᶜ) := fun w hw e => hw (by
        have e1 := congrArg Prod.fst e
        have e2' : psiE A hII' w.2 = psiE A hII' (0, 0) := by
          rw [psiE_zero]
          exact congrArg Prod.snd e
        exact Prod.ext e1 ((psiE A hII').injective e2'))
      have hcomp : pointMap R (q0, (0 : E3)) (y, (0 : E)) ((m + m2) + m3)
            ((⟨Subtype.val, continuous_subtype_val⟩ : C(NPhi c, VA.SliceSpace A I)).comp j)
            (fun w hw e => hj hw (Subtype.ext e))
            (HA.pointCross R u.leibniz q0 (0 : E3) (m + m2) m3 (ζ0 ⊗ₜ[R] e2 1)) =
          pointMap R (y, ((0 : E2), (0 : E3))) (y, (0 : E)) ((m + m2) + m3)
            (ContinuousMap.prodMap (ContinuousMap.id (A.Regular I)) ps) hf2
            (pointMap R ((y, (0 : E2)), (0 : E3)) (y, ((0 : E2), (0 : E3))) ((m + m2) + m3) α hα
              (pointMap R (q0, (0 : E3)) ((y, (0 : E2)), (0 : E3)) ((m + m2) + m3)
                (ContinuousMap.prodMap val2 (ContinuousMap.id E3)) hf0
                (HA.pointCross R u.leibniz q0 (0 : E3) (m + m2) m3 (ζ0 ⊗ₜ[R] e2 1)))) := by
        rw [pointMap_comp, pointMap_comp]
        exact pointMap_congr R _ _ (fun _ => rfl) _ _ _ _
      rw [hcomp]
      have hs1 : pointMap R (q0, (0 : E3)) ((y, (0 : E2)), (0 : E3)) ((m + m2) + m3)
            (ContinuousMap.prodMap val2 (ContinuousMap.id E3)) hf0
            (HA.pointCross R u.leibniz q0 (0 : E3) (m + m2) m3 (ζ0 ⊗ₜ[R] e2 1)) =
          HA.pointCross R u.leibniz (y, (0 : E2)) (0 : E3) (m + m2) m3
            (HA.pointCross R u.leibniz y (0 : E2) m m2 (η ⊗ₜ[R] n) ⊗ₜ[R] e2 1) := by
        refine Eq.trans (ImplicitAtlas.Full.HA.Impl.LocalCross.pointCross_natural R u.leibniz
          q0 (0 : E3) (y, (0 : E2)) (0 : E3) val2 (ContinuousMap.id E3) hval hidm hf0
          (m + m2) m3 ζ0 (e2 1)) ?_
        rw [pointMap_id']
        have ev : pointMap R q0 (y, (0 : E2)) (m + m2) val2 hval ζ0 =
            HA.pointCross R u.leibniz y (0 : E2) m m2 (η ⊗ₜ[R] n) := hζ1
        rw [ev]
      rw [hs1]
      have hQ : pointMap R ((y, (0 : E2)), (0 : E3)) (y, ((0 : E2), (0 : E3)))
            ((m + m2) + m3) α hα
            (HA.pointCross R u.leibniz (y, (0 : E2)) (0 : E3) (m + m2) m3
              (HA.pointCross R u.leibniz y (0 : E2) m m2 (η ⊗ₜ[R] n) ⊗ₜ[R] e2 1)) =
          degCast R (y, ((0 : E2), (0 : E3))) (Nat.add_assoc m m2 m3).symm
            (HA.pointCross R u.leibniz y ((0 : E2), (0 : E3)) m (m2 + m3)
              (η ⊗ₜ[R] HA.pointCross R u.leibniz (0 : E2) (0 : E3) m2 m3 (n ⊗ₜ[R] e2 1))) := by
        refine Eq.trans (ImplicitAtlas.Full.HA.Impl.PointCrossAssoc.pointCross_assoc R u.leibniz
          y (0 : E2) (0 : E3) m m2 m3 η n (e2 1) α (fun _ => rfl) hα) ?_
        have key : ∀ (r : ℕ) (hr : m + (m2 + m3) = r)
            (h : pointH R (y, ((0 : E2), (0 : E3))) (m + (m2 + m3)) =
              pointH R (y, ((0 : E2), (0 : E3))) r)
            (a : pointH R (y, ((0 : E2), (0 : E3))) (m + (m2 + m3))),
            ImplicitAtlas.Full.HA.relCast R h a = degCast R _ hr a := by
          intro r hr h a
          subst hr
          rfl
        exact key _ _ _ _
      rw [hQ, pointMap_degCast]
      have key : ∀ (t : ℕ) (ht : m2 + m3 = t),
          HA.pointCross R u.leibniz y (0 : E) m t
            (η ⊗ₜ[R] pointMap R ((0 : E2), (0 : E3)) (0 : E) t ps (psiE_mapsTo A hII')
              (degCast R ((0 : E2), (0 : E3)) ht
                (HA.pointCross R u.leibniz (0 : E2) (0 : E3) m2 m3 (n ⊗ₜ[R] e2 1)))) =
          degCast R (y, (0 : E)) (show (m + m2) + m3 = m + t by rw [← ht, Nat.add_assoc])
            (degCast R (y, (0 : E)) (Nat.add_assoc m m2 m3).symm
              (pointMap R (y, ((0 : E2), (0 : E3))) (y, (0 : E)) (m + (m2 + m3))
                (ContinuousMap.prodMap (ContinuousMap.id (A.Regular I)) ps) hf2
                (HA.pointCross R u.leibniz y ((0 : E2), (0 : E3)) m (m2 + m3)
                  (η ⊗ₜ[R] HA.pointCross R u.leibniz (0 : E2) (0 : E3) m2 m3
                    (n ⊗ₜ[R] e2 1))))) := by
        intro t ht
        subst ht
        rw [degCast_rfl]
        have dd : ∀ {r s t : ℕ} (h1 : r = s) (h2 : s = t) (h3 : r = t)
            (a : pointH R (y, (0 : E)) r),
            degCast R _ h2 (degCast R _ h1 a) = degCast R _ h3 a := by
          intro r s t h1 h2 h3 a
          subst h1 h2
          rfl
        rw [dd (Nat.add_assoc m m2 m3).symm _ rfl, degCast_rfl]
        refine Eq.trans ?_ (ImplicitAtlas.Full.HA.Impl.LocalCross.pointCross_natural R u.leibniz
          y ((0 : E2), (0 : E3)) y (0 : E) (ContinuousMap.id (A.Regular I)) ps hid1
          (psiE_mapsTo A hII') hf2 m (m2 + m3) η
          (HA.pointCross R u.leibniz (0 : E2) (0 : E3) m2 m3 (n ⊗ₜ[R] e2 1))).symm
        congr 2
        congr 1
        exact (homology_pairMap_id R (ContinuousMap.id (A.Regular I)) (fun _ => rfl) hid1 m η).symm
      have fin : ∀ (t : ℕ) (ht : m2 + m3 = t) (ht' : GA.dimE A.lab (Finset.univ \ I) = t)
          (hs : m + GA.dimE A.lab (Finset.univ \ I) = (m + m2) + m3),
          degCast R (y, (0 : E)) (Nat.add_assoc m m2 m3).symm
            (pointMap R (y, ((0 : E2), (0 : E3))) (y, (0 : E)) (m + (m2 + m3))
              (ContinuousMap.prodMap (ContinuousMap.id (A.Regular I)) ps) hf2
              (HA.pointCross R u.leibniz y ((0 : E2), (0 : E3)) m (m2 + m3)
                (η ⊗ₜ[R] HA.pointCross R u.leibniz (0 : E2) (0 : E3) m2 m3 (n ⊗ₜ[R] e2 1)))) =
          degCast R (y, (0 : E)) hs
            (HA.pointCross R u.leibniz y (0 : E) m (GA.dimE A.lab (Finset.univ \ I))
              (η ⊗ₜ[R] vOf A R u hII' n (e2 1))) := by
        intro t ht ht' hs
        have vv : ∀ (s : ℕ) (hs1 : m2 + m3 = s) (hs2 : m + s = (m + m2) + m3),
            degCast R (y, (0 : E)) (Nat.add_assoc m m2 m3).symm
              (pointMap R (y, ((0 : E2), (0 : E3))) (y, (0 : E)) (m + (m2 + m3))
                (ContinuousMap.prodMap (ContinuousMap.id (A.Regular I)) ps) hf2
                (HA.pointCross R u.leibniz y ((0 : E2), (0 : E3)) m (m2 + m3)
                  (η ⊗ₜ[R] HA.pointCross R u.leibniz (0 : E2) (0 : E3) m2 m3 (n ⊗ₜ[R] e2 1)))) =
            degCast R (y, (0 : E)) hs2
              (HA.pointCross R u.leibniz y (0 : E) m s
                (η ⊗ₜ[R] pointMap R ((0 : E2), (0 : E3)) (0 : E) s ps (psiE_mapsTo A hII')
                  (degCast R ((0 : E2), (0 : E3)) hs1
                    (HA.pointCross R u.leibniz (0 : E2) (0 : E3) m2 m3 (n ⊗ₜ[R] e2 1))))) := by
          intro s hs1 hs2
          rw [key s hs1]
          subst hs1
          rw [degCast_degCast, degCast_degCast]
        exact vv _ (dim_split A hII').symm hs
      exact fin _ rfl (dim_split A hII') _
    have hk2 := key (GA.regDim A I') hm
    have eζ : ζT = (LinearEquiv.ofBijective _
        (u.excision (A.Regular I × E2) T hTo (y, 0) hq0 (GA.regDim A I'))).symm P := by
      rw [← hζT]
      exact ((LinearEquiv.ofBijective _
        (u.excision (A.Regular I × E2) T hTo (y, 0) hq0
          (GA.regDim A I'))).symm_apply_apply ζT).symm
    have hr2 : pointInclusion R (NPhi c) (y, (0 : E)) h0 (GA.regDim A I' + m3) γ =
        pointMap R (q0, (0 : E3)) (y, (0 : E)) (GA.regDim A I' + m3)
          ((⟨Subtype.val, continuous_subtype_val⟩ : C(NPhi c, VA.SliceSpace A I)).comp j)
          (fun w hw e => hj hw (Subtype.ext e)) S := by
      unfold pointInclusion
      exact pointMap_comp R _ _ _ _ _ _ _ _ _
    refine hr2.trans ?_
    show pointMap R _ _ _ _ _ (HA.pointCross R u.leibniz q0 (0 : E3) (GA.regDim A I') m3
      (ζT ⊗ₜ[R] e2 1)) = _
    rw [eζ]
    refine hk2.trans ?_
    have dd : ∀ {r s t : ℕ} (h1 : r = s) (h2 : s = t) (h3 : r = t)
        (a : pointH R (y, (0 : E)) r),
        degCast R _ h2 (degCast R _ h1 a) = degCast R _ h3 a := by
      intro r s t h1 h2 h3 a
      subst h1 h2
      rfl
    exact (dd _ _ _ _).symm
  -- apply the local map
  have hΦj : MapsTo (ContinuousMap.prodMap χ (ContinuousMap.id E3)) ({(q0, (0 : E3))}ᶜ)
      ({(z, (0 : E3))}ᶜ) := fun w hw e => hw (by
    have e' : (χ w.1, w.2) = (z, (0 : E3)) := e
    have e1 : χ w.1 = z := congrArg Prod.fst e'
    have e2' : w.2 = 0 := congrArg Prod.snd e'
    rw [← hχz] at e1
    have e1' : c.chart.symm w.1.val = c.chart.symm (y, 0) := e1
    have e3 : w.1.val = (y, 0) :=
      ((c.chart.right_inv w.1.2).symm.trans (congrArg c.chart e1')).trans (c.chart.right_inv hq0)
    exact Prod.ext (Subtype.ext e3) e2')
  have hΦγ : pointMap R (⟨(y, 0), h0⟩ : NPhi c) (z, (0 : E3)) (GA.regDim A I' + m3)
        (Phi c hII') hΦ γ =
      HA.pointCross R u.leibniz z (0 : E3) (GA.regDim A I') m3
        (pointMap R q0 z (GA.regDim A I') χ hχ ζT ⊗ₜ[R] e2 1) := by
    have hidm : MapsTo (ContinuousMap.id E3) ({0}ᶜ) ({0}ᶜ) := fun _ h => h
    have hcomp : pointMap R (⟨(y, 0), h0⟩ : NPhi c) (z, (0 : E3)) (GA.regDim A I' + m3)
          (Phi c hII') hΦ γ =
        pointMap R (q0, (0 : E3)) (z, (0 : E3)) (GA.regDim A I' + m3)
          (ContinuousMap.prodMap χ (ContinuousMap.id E3)) hΦj S := by
      refine (pointMap_comp R _ _ _ _ _ _ _ _ _).trans (pointMap_congr R _ _ (fun w => ?_) _ _ _ _)
      have e1 : r1 A I I' (psiE A hII' (w.1.val.2, w.2)) = w.1.val.2 :=
        congrArg Prod.fst ((psiE A hII').symm_apply_apply (w.1.val.2, w.2))
      have e2' : r2 A hII' (psiE A hII' (w.1.val.2, w.2)) = w.2 :=
        congrArg Prod.snd ((psiE A hII').symm_apply_apply (w.1.val.2, w.2))
      show (c.chart.symm (w.1.val.1, r1 A I I' (psiE A hII' (w.1.val.2, w.2))),
          r2 A hII' (psiE A hII' (w.1.val.2, w.2))) = (c.chart.symm w.1.val, w.2)
      rw [e1, e2']
    refine hcomp.trans ?_
    refine Eq.trans (ImplicitAtlas.Full.HA.Impl.LocalCross.pointCross_natural R u.leibniz
      q0 (0 : E3) z (0 : E3) χ (ContinuousMap.id E3) hχ hidm hΦj (GA.regDim A I') m3 ζT (e2 1)) ?_
    rw [pointMap_id']
  have hζ : pointMap R q0 z (GA.regDim A I') χ hχ ζT = ζ := by
    have hb : Function.Bijective (HA.pointCross R u.leibniz z (0 : E3) (GA.regDim A I') m3) :=
      pointCross_reg_bijective R u.leibniz A I' (Finset.univ \ I') z hz
    have eq : HA.pointCross R u.leibniz z (0 : E3) (GA.regDim A I') m3
          (pointMap R q0 z (GA.regDim A I') χ hχ ζT ⊗ₜ[R] e2 1) =
        HA.pointCross R u.leibniz z (0 : E3) (GA.regDim A I') m3 (ζ ⊗ₜ[R] e2 1) := by
      rw [← hΦγ, hγ, pointMap_degCast, hβ2]
      have dd : ∀ {r s : ℕ} (h1 : r = s) (h2 : s = r) (a : pointH R (z, (0 : E3)) r),
          degCast R _ h2 (degCast R _ h1 a) = a := by
        intro r s h1 h2 a
        subst h1
        rfl
      exact dd _ _ _
    have inj := hb.1 eq
    have key : ∀ a : pointH R z (GA.regDim A I'),
        (TensorProduct.rid R (pointH R z (GA.regDim A I')))
          (TensorProduct.map LinearMap.id (e2.symm.toLinearMap :
            pointH R (0 : E3) m3 →ₗ[R] R) (a ⊗ₜ[R] e2 1)) = a := by
      intro a
      have e : (e2.symm.toLinearMap : pointH R (0 : E3) m3 →ₗ[R] R) (e2 1) = 1 :=
        e2.symm_apply_apply 1
      rw [TensorProduct.map_tmul, e, LinearMap.id_apply, TensorProduct.rid_tmul, one_smul]
    have h := congrArg (fun t => (TensorProduct.rid R (pointH R z (GA.regDim A I')))
      (TensorProduct.map LinearMap.id (e2.symm.toLinearMap :
        pointH R (0 : E3) m3 →ₗ[R] R) t)) inj
    simpa only [key] using h
  have hgm : MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(T, A.Regular I × E2)) ({q0}ᶜ)
      ({c.chart z}ᶜ) := fun t ht e => ht (Subtype.ext (by
    have e' : t.val = c.chart z := e
    rw [c.atPoint] at e'
    exact e'))
  conv_lhs => rw [← hζ]
  have hpt := pointTransport_pointMap R u.excision c.chart z c.atSource q0 χ
    (fun t => c.chart.map_target t.2) ⟨Subtype.val, continuous_subtype_val⟩
    (fun t => (c.chart.right_inv t.2).symm) hχ hgm (GA.regDim A I') ζT
  refine hpt.trans ?_
  rw [show degCast R (y, (0 : E2)) hm
      (HA.pointCross R u.leibniz y (0 : E2) m m2 (η ⊗ₜ[R] n)) = P from rfl, ← hζT]
  unfold castPt pointInclusion
  rw [pointMap_comp]
  exact pointMap_congr R _ _ (fun _ => rfl) _ _ _ _

end Normal

/-! ## Group actions on the normal factor -/

section Act
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (u : GA.NormalProductLaws A R) (I : Finset ι)

theorem obs_act (g : GA.Gamma A.lab Finset.univ)
    (hg : ∀ a : ↥(Finset.univ : Finset ι), a.val ∈ I → g a = 1)
    (w : GA.ObsLine A.lab I R) (v : GA.ObsLine A.lab (Finset.univ \ I) R) :
    (GA.obsLineAction (R := R) A.lab Finset.univ g).hom (VA.obsCross A R u I w v) =
      VA.obsCross A R u I w ((GA.obsLineAction (R := R) A.lab (Finset.univ \ I)
        (GA.gammaRes A.lab Finset.sdiff_subset g)).hom v) := by
  unfold VA.obsCross
  rw [obsDecomposition_symm_tmul, obsDecomposition_symm_tmul]
  let gN := GA.gammaRes A.lab (Finset.sdiff_subset : Finset.univ \ I ⊆ Finset.univ) g
  let ρN := GA.rhoMap A.lab (Finset.univ \ I) gN
  have hid : MapsTo (ContinuousMap.id (GA.E A.lab I)) ({0}ᶜ) ({0}ᶜ) := fun _ h => h
  have hρ : MapsTo ρN ({0}ᶜ) ({0}ᶜ) := GA.rhoMap_mapsTo A.lab (Finset.univ \ I) gN
  have hp : MapsTo (ContinuousMap.prodMap (ContinuousMap.id (GA.E A.lab I)) ρN)
      ({((0 : GA.E A.lab I), (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ)
      ({((0 : GA.E A.lab I), (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ) := fun w hw e => hw (by
    have e' : (w.1, ρN w.2) = ((0 : GA.E A.lab I), (0 : GA.E A.lab (Finset.univ \ I))) := e
    have e1 : w.1 = 0 := congrArg Prod.fst e'
    have e2 : ρN w.2 = 0 := congrArg Prod.snd e'
    have e3 : ρN w.2 = ρN 0 := by
      rw [e2]
      exact (map_zero (GA.rhoI A.lab (Finset.univ \ I) gN)).symm
    exact Prod.ext e1 (GA.rhoMap_injective A.lab (Finset.univ \ I) gN e3))
  have nat := ImplicitAtlas.Full.HA.Impl.LocalCross.pointCross_natural R u.leibniz
    (0 : GA.E A.lab I) (0 : GA.E A.lab (Finset.univ \ I)) (0 : GA.E A.lab I)
    (0 : GA.E A.lab (Finset.univ \ I)) (ContinuousMap.id (GA.E A.lab I)) ρN hid hρ hp
    (GA.dimE A.lab I) (GA.dimE A.lab (Finset.univ \ I)) w v
  rw [pointMap_id'] at nat
  change pointMap R (0 : GA.E A.lab Finset.univ) (0 : GA.E A.lab Finset.univ)
      (GA.dimE A.lab Finset.univ) (GA.rhoMap A.lab Finset.univ g)
      (GA.rhoMap_mapsTo A.lab Finset.univ g) (coordsSymm R A I Finset.univ
        (Finset.subset_univ I) (GA.dimE A.lab Finset.univ) (degCast R _
          (sum_dim A.lab (Finset.subset_univ I)).symm _)) =
    coordsSymm R A I Finset.univ (Finset.subset_univ I) (GA.dimE A.lab Finset.univ)
      (degCast R _ (sum_dim A.lab (Finset.subset_univ I)).symm
        (HA.pointCross R u.leibniz (0 : GA.E A.lab I) (0 : GA.E A.lab (Finset.univ \ I))
          (GA.dimE A.lab I) (GA.dimE A.lab (Finset.univ \ I))
          (w ⊗ₜ[R] pointMap R (0 : GA.E A.lab (Finset.univ \ I)) 0
            (GA.dimE A.lab (Finset.univ \ I)) ρN hρ v)))
  rw [← nat]
  unfold coordsSymm
  rw [← pointMap_degCast, pointMap_comp, pointMap_comp]
  refine pointMap_congr R _ _ (fun p => ?_) _ _ _ _
  show GA.rhoMap A.lab Finset.univ g
      ((coordinates A.lab (Finset.subset_univ I)).symm p) =
    (coordinates A.lab (Finset.subset_univ I)).symm (p.1, ρN p.2)
  funext a
  show A.lab.ρ a.val (g a) ((coordinates A.lab (Finset.subset_univ I)).symm p a) =
    (coordinates A.lab (Finset.subset_univ I)).symm (p.1, ρN p.2) a
  change A.lab.ρ a.val (g a) (dite (a.val ∈ I) _ _) = dite (a.val ∈ I) _ _
  by_cases h : a.val ∈ I
  · rw [dif_pos h, dif_pos h, hg a h, map_one]
    rfl
  · rw [dif_neg h, dif_neg h]
    rfl

include u in
theorem slice_act (y : A.Regular I) (hy : y.val ∉ A.charts.bd I)
    (g : GA.Gamma A.lab Finset.univ)
    (hg : ∀ a : ↥(Finset.univ : Finset ι), a.val ∈ I → g a = 1) (k : ℕ)
    (hk : GA.regDim A I + GA.dimE A.lab (Finset.univ \ I) = k) (δ : R)
    (hδ : ∀ v : GA.ObsLine A.lab (Finset.univ \ I) R,
      (GA.obsLineAction (R := R) A.lab (Finset.univ \ I)
        (GA.gammaRes A.lab Finset.sdiff_subset g)).hom v = δ • v)
    (h : MapsTo (VA.sliceAct A I g) ({(y, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ)
      ({(y, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ))
    (α : pointH R (y, (0 : GA.E A.lab (Finset.univ \ I))) k) :
    pointMap R (y, (0 : GA.E A.lab (Finset.univ \ I)))
      (y, (0 : GA.E A.lab (Finset.univ \ I))) k (VA.sliceAct A I g) h α = δ • α := by
  subst hk
  obtain ⟨t, rfl⟩ := (pointCross_reg_bijective R u.leibniz A I (Finset.univ \ I) y hy).2 α
  let gN := GA.gammaRes A.lab (Finset.sdiff_subset : Finset.univ \ I ⊆ Finset.univ) g
  let ρN := GA.rhoMap A.lab (Finset.univ \ I) gN
  have hid : MapsTo (ContinuousMap.id (A.Regular I)) ({y}ᶜ) ({y}ᶜ) := fun _ h => h
  have hρ : MapsTo ρN ({0}ᶜ) ({0}ᶜ) := GA.rhoMap_mapsTo A.lab (Finset.univ \ I) gN
  have hsl : ∀ m, VA.sliceAct A I g m =
      ContinuousMap.prodMap (ContinuousMap.id (A.Regular I)) ρN m := by
    intro m
    refine Prod.ext (Subtype.ext ?_) rfl
    show A.charts.act I (GA.gammaRes A.lab (Finset.subset_univ I) g) m.1.val = m.1.val
    rw [gamma_res_one g hg, A.charts.act_one]
  have hp : MapsTo (ContinuousMap.prodMap (ContinuousMap.id (A.Regular I)) ρN)
      ({(y, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ)
      ({(y, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ) := fun m hm e =>
    h hm (by
      rw [← hsl] at e
      exact e)
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | add a b ha hb => simp only [map_add, smul_add, ha, hb]
  | tmul η ν =>
    rw [pointMap_congr R _ _ hsl h hp]
    refine (ImplicitAtlas.Full.HA.Impl.LocalCross.pointCross_natural R u.leibniz y
      (0 : GA.E A.lab (Finset.univ \ I)) y (0 : GA.E A.lab (Finset.univ \ I))
      (ContinuousMap.id (A.Regular I)) ρN hid hρ hp (GA.regDim A I)
      (GA.dimE A.lab (Finset.univ \ I)) η ν).trans ?_
    rw [pointMap_id']
    have e : pointMap R (0 : GA.E A.lab (Finset.univ \ I)) 0
        (GA.dimE A.lab (Finset.univ \ I)) ρN hρ ν = δ • ν := hδ ν
    rw [e, TensorProduct.tmul_smul, map_smul]

end Act

/-! ## The compatibility -/

theorem loc_at {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
    (R : Type) [CommRing R] (u : GA.NormalProductLaws A R) (O : GA.OrientationSystem X R)
    (e : GA.OrientationIdentification A R O) (J : Finset ι) (x : X)
    (θ : ((VA.partialRel A R J J).obj ⟨{x}, isCompact_singleton⟩).homology 0 ≃ₗ[R]
      HA.openStalk (VA.vanishingOpen O (VA.outsideFoot A J J ∪ A.boundary)) x)
    (hθ : ∀ (y : A.Regular J) (p : GA.Foot A.transitions ∅ J y.val (A.base x))
      (hy : y.val ∉ A.charts.bd J)
      (hN : (chainIndex (VA.chainShift A)).f
        (GA.regDim A J + GA.dimE A.lab (Finset.univ \ J)) = 0)
      (c : (VA.sliceChains A R J ⟨{x}, isCompact_singleton⟩).homology
        (GA.regDim A J + GA.dimE A.lab (Finset.univ \ J)))
      (w : GA.ObsLine A.lab J R) (v : GA.ObsLine A.lab (Finset.univ \ J) R),
      (HomologicalComplex.homologyMap
          (VA.evalChains A.lab Finset.univ _ (VA.sliceChainAct A R J ⟨{x}, isCompact_singleton⟩)
              (VA.obsCross A R u J w v) ≫
            VA.toPoint (VA.sliceSupport A J ⟨{x}, isCompact_singleton⟩) (y, 0)
              (VA.slice_point_mem A J ⟨{x}, isCompact_singleton⟩ x rfl y p))
          (GA.regDim A J + GA.dimE A.lab (Finset.univ \ J))).hom c =
        HA.pointCross R u.leibniz y (0 : GA.E A.lab (Finset.univ \ J))
          (GA.regDim A J) (GA.dimE A.lab (Finset.univ \ J))
          ((eqToHom (GA.chartLine_of_not_bd A J y hy R)).hom
            (e J x y p
              ((HA.aroundStalkMap (VA.vanishingIncl O (VA.outsideFoot A J J ∪ A.boundary)) {x}).hom
                (θ
                  (((VA.twistedChains A R J J ⟨{x}, isCompact_singleton⟩).extendHomologyIso
                      (chainIndex (VA.chainShift A)) hN).inv.hom
                    ((HomologicalComplex.homologyMap
                      (VA.sliceChainMap A R J ⟨{x}, isCompact_singleton⟩)
                      (GA.regDim A J + GA.dimE A.lab (Finset.univ \ J))).hom c)))) w) ⊗ₜ[R] v))
    (y : A.Regular J) (p : GA.Foot A.transitions ∅ J y.val (A.base x))
    (hy : y.val ∉ A.charts.bd J) (k : ℕ)
    (hk : GA.regDim A J + GA.dimE A.lab (Finset.univ \ J) = k)
    (hN : (chainIndex (VA.chainShift A)).f k = 0)
    (c : (VA.sliceChains A R J ⟨{x}, isCompact_singleton⟩).homology k)
    (w : GA.ObsLine A.lab J R) (v : GA.ObsLine A.lab (Finset.univ \ J) R) :
    (HomologicalComplex.homologyMap
        (VA.toPoint (R := R) (VA.sliceSupport A J ⟨{x}, isCompact_singleton⟩) (y, 0)
          (VA.slice_point_mem A J ⟨{x}, isCompact_singleton⟩ x rfl y p)) k).hom
        ((HomologicalComplex.homologyMap
          (VA.evalChains A.lab Finset.univ _ (VA.sliceChainAct A R J ⟨{x}, isCompact_singleton⟩)
            (VA.obsCross A R u J w v)) k).hom c) =
      degCast R (y, (0 : GA.E A.lab (Finset.univ \ J))) hk
        (HA.pointCross R u.leibniz y (0 : GA.E A.lab (Finset.univ \ J))
          (GA.regDim A J) (GA.dimE A.lab (Finset.univ \ J))
          ((eqToHom (GA.chartLine_of_not_bd A J y hy R)).hom
            (e J x y p
              ((HA.aroundStalkMap (VA.vanishingIncl O (VA.outsideFoot A J J ∪ A.boundary)) {x}).hom
                (θ
                  (((VA.twistedChains A R J J ⟨{x}, isCompact_singleton⟩).extendHomologyIso
                      (chainIndex (VA.chainShift A)) hN).inv.hom
                    ((HomologicalComplex.homologyMap
                      (VA.sliceChainMap A R J ⟨{x}, isCompact_singleton⟩) k).hom c)))) w) ⊗ₜ[R] v)) := by
  subst hk
  rw [hmap_comp_apply]
  exact hθ y p hy hN c w v

/-- Evaluation on the coefficient line commutes with equivariant maps, on homology classes. -/
theorem hm_eval_fixedMap (R : Type) [CommRing R] {ι : Type} (L : GA.Labels.{0, 0} ι)
    (J : Finset ι) (C : ChainComplex (ModuleCat.{0} R) ℕ) (ρ : GA.Gamma L J → (C ⟶ C))
    (D : ChainComplex (ModuleCat.{0} R) ℕ) (σ : GA.Gamma L J → (D ⟶ D)) (f : C ⟶ D)
    (hf : ∀ g, ρ g ≫ f = f ≫ σ g) (ω : GA.ObsLine L J R) (n : ℕ)
    (a : (VA.fixedChains R L J C ρ).homology n) :
    (HomologicalComplex.homologyMap (VA.evalChains L J D σ ω) n).hom
        ((HomologicalComplex.homologyMap (VA.fixedMap R L J C ρ D σ f hf) n).hom a) =
      (HomologicalComplex.homologyMap f n).hom
        ((HomologicalComplex.homologyMap (VA.evalChains L J C ρ ω) n).hom a) := by
  rw [hmap_comp_apply, evalChains_fixedMap, HomologicalComplex.homologyMap_comp]
  rfl

set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 4000000 in
theorem proved :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R]
      (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R),
      GA.LocallyOrientable A →
      ∀ (u : GA.NormalProductLaws A R) (e : GA.OrientationIdentification A R O),
      GA.CompatibleIdentification A R O e →
      ∀ (I I' : Finset ι) (hII' : I ⊆ I') (x : X), x ∈ A.regularImage I ∩ A.regularImage I' →
      ∀ (θ : ((VA.partialRel A R I I).obj ⟨{x}, isCompact_singleton⟩).homology 0 ≃ₗ[R]
          HA.openStalk (VA.vanishingOpen O (VA.outsideFoot A I I ∪ A.boundary)) x)
        (θ' : ((VA.partialRel A R I' I').obj ⟨{x}, isCompact_singleton⟩).homology 0 ≃ₗ[R]
          HA.openStalk (VA.vanishingOpen O (VA.outsideFoot A I' I' ∪ A.boundary)) x),
      (∀ (y : A.Regular I) (p : GA.Foot A.transitions ∅ I y.val (A.base x))
            (hy : y.val ∉ A.charts.bd I)
            (hN : (chainIndex (VA.chainShift A)).f
              (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)) = 0)
            (c : (VA.sliceChains A R I ⟨{x}, isCompact_singleton⟩).homology
              (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)))
            (w : GA.ObsLine A.lab I R) (v : GA.ObsLine A.lab (Finset.univ \ I) R),
            (HomologicalComplex.homologyMap
                (VA.evalChains A.lab Finset.univ _ (VA.sliceChainAct A R I ⟨{x}, isCompact_singleton⟩)
                    (VA.obsCross A R u I w v) ≫
                  VA.toPoint (VA.sliceSupport A I ⟨{x}, isCompact_singleton⟩) (y, 0)
                    (VA.slice_point_mem A I ⟨{x}, isCompact_singleton⟩ x rfl y p))
                (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom c =
              HA.pointCross R u.leibniz y (0 : GA.E A.lab (Finset.univ \ I))
                (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I))
                ((eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom
                  (e I x y p
                    ((HA.aroundStalkMap (VA.vanishingIncl O (VA.outsideFoot A I I ∪ A.boundary)) {x}).hom
                      (θ
                        (((VA.twistedChains A R I I ⟨{x}, isCompact_singleton⟩).extendHomologyIso
                            (chainIndex (VA.chainShift A)) hN).inv.hom
                          ((HomologicalComplex.homologyMap
                            (VA.sliceChainMap A R I ⟨{x}, isCompact_singleton⟩)
                            (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom c)))) w) ⊗ₜ[R] v)) →
      (∀ (y : A.Regular I') (p : GA.Foot A.transitions ∅ I' y.val (A.base x))
            (hy : y.val ∉ A.charts.bd I')
            (hN : (chainIndex (VA.chainShift A)).f
              (GA.regDim A I' + GA.dimE A.lab (Finset.univ \ I')) = 0)
            (c : (VA.sliceChains A R I' ⟨{x}, isCompact_singleton⟩).homology
              (GA.regDim A I' + GA.dimE A.lab (Finset.univ \ I')))
            (w : GA.ObsLine A.lab I' R) (v : GA.ObsLine A.lab (Finset.univ \ I') R),
            (HomologicalComplex.homologyMap
                (VA.evalChains A.lab Finset.univ _ (VA.sliceChainAct A R I' ⟨{x}, isCompact_singleton⟩)
                    (VA.obsCross A R u I' w v) ≫
                  VA.toPoint (VA.sliceSupport A I' ⟨{x}, isCompact_singleton⟩) (y, 0)
                    (VA.slice_point_mem A I' ⟨{x}, isCompact_singleton⟩ x rfl y p))
                (GA.regDim A I' + GA.dimE A.lab (Finset.univ \ I'))).hom c =
              HA.pointCross R u.leibniz y (0 : GA.E A.lab (Finset.univ \ I'))
                (GA.regDim A I') (GA.dimE A.lab (Finset.univ \ I'))
                ((eqToHom (GA.chartLine_of_not_bd A I' y hy R)).hom
                  (e I' x y p
                    ((HA.aroundStalkMap (VA.vanishingIncl O (VA.outsideFoot A I' I' ∪ A.boundary)) {x}).hom
                      (θ'
                        (((VA.twistedChains A R I' I' ⟨{x}, isCompact_singleton⟩).extendHomologyIso
                            (chainIndex (VA.chainShift A)) hN).inv.hom
                          ((HomologicalComplex.homologyMap
                            (VA.sliceChainMap A R I' ⟨{x}, isCompact_singleton⟩)
                            (GA.regDim A I' + GA.dimE A.lab (Finset.univ \ I'))).hom c)))) w) ⊗ₜ[R] v)) →
      ∀ z : ((VA.partialRel A R I I').obj ⟨{x}, isCompact_singleton⟩).homology 0,
        (HA.aroundStalkMap (VA.vanishingIncl O (VA.outsideFoot A I' I' ∪ A.boundary)) {x}).hom
            (θ' ((HomologicalComplex.homologyMap
              (VA.transitionWeight A.lab R h I' I' •
                (VA.relTransfer A R I I' hII' (Finset.Subset.refl I') (Finset.Subset.refl I')).app
                  ⟨{x}, isCompact_singleton⟩) 0).hom z)) =
          (HA.aroundStalkMap (VA.vanishingIncl O (VA.outsideFoot A I I ∪ A.boundary)) {x}).hom
            (θ ((HomologicalComplex.homologyMap
              (VA.transitionWeight A.lab R h I' I •
                (VA.relTransfer A R I I' (Finset.Subset.refl I) (Finset.Subset.refl I) hII').app
                  ⟨{x}, isCompact_singleton⟩) 0).hom z)) := by
  intro X _ _ _ ι _ _ d A R _ h O hLO u e he I I' hII' x hx θ θ' hθ hθ' z
  by_cases hxb : x ∈ A.boundary
  · have h0 : ∀ B : Set X, x ∈ B →
        HA.aroundStalkMap (VA.vanishingIncl O B) {x} = 0 := by
      intro B hxB
      apply colimit.hom_ext
      intro U
      rw [HA.aroundStalkMap_ι, Limits.comp_zero]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      exact s.property x (Set.singleton_subset_iff.1 U.unop.2) hxB
    rw [h0 _ (Or.inr hxb), h0 _ (Or.inr hxb)]
    rfl
  -- interior points
  obtain ⟨y0, hy0, hf0⟩ := hx.1
  obtain ⟨y1, hy1, hf1⟩ := hx.2
  have hfoot0 : A.base x ∈ A.charts.foot ∅ I' := by
    obtain ⟨_, z1, h1⟩ := hf1
    rw [← h1]
    exact (A.transitions.psi ∅ I' _ ⟨y1, z1⟩).property
  have hy0I : y0 ∈ A.charts.foot I I' :=
    (A.compatible.2.2.2.2.2.1 ∅ I I' hII' y0 (A.base x) hf0).1 hfoot0
  obtain ⟨⟨w0, hw0z⟩, hw0⟩ := A.transitions.surj I I' hII' ⟨y0, hy0I⟩
  have hfw : GA.Foot A.transitions I I' w0 y0 := ⟨hII', hw0z, congrArg Subtype.val hw0⟩
  have hw0reg : w0 ∈ A.charts.reg I' := (A.lifts I I' hII' w0 y0 hfw hy0).1
  have q : GA.Foot A.transitions ∅ I' w0 (A.base x) :=
    (A.compatible.2.1 ∅ I I' (Finset.empty_subset I) hII' w0 (A.base x)).2 ⟨y0, hfw, hf0⟩
  have hcoord : ∀ a : ↥I', A.charts.coord I' a w0 = 0 := fun a =>
    VA.coord_zero_of_foot A I' ⟨w0, hw0reg⟩ q a.val a.2
  have hmem : ((0 : GA.E A.lab Finset.univ), timeOne I, w0) ∈ VA.deform A I I' := by
    refine (VA.mem_deform A I I').2 ⟨hII', hw0reg, fun a => ?_, fun a ha => if_neg ha,
      fun a => ?_, ?_⟩
    · show (0 : ℝ) ≤ timeOne I a
      unfold timeOne
      split_ifs <;> norm_num
    · show A.charts.coord I' a w0 = timeOne I a.val • (0 : GA.E A.lab Finset.univ)
        ⟨a.val, Finset.mem_univ _⟩
      rw [hcoord a]
      exact (smul_zero _).symm
    · have key : ∀ P : Finset ι, P = I →
          ∃ y' ∈ A.charts.reg P, GA.Foot A.transitions P I' w0 y' := by
        rintro P rfl
        exact ⟨y0, hy0, hfw⟩
      exact key _ (positiveIndex_timeOne I)
  let p0 : PartialPurity.Slice A I I' :=
    ⟨⟨(0, timeOne I, w0), hmem⟩, fun a ha => if_pos ha⟩
  have hp0 : p0 ∈ slSupp A I I' (K0 x) := (mem_slSupp A x p0).2 ⟨rfl, q⟩
  have hfy : GA.Foot A.transitions ∅ I (piY A hII' p0).val (A.base x) :=
    foot_x hII' x p0 hp0
  have hfp : GA.Foot A.transitions I I' (zS A p0).val (piY A hII' p0).val := foot_piY A hII' p0
  have hfq : GA.Foot A.transitions ∅ I' (zS A p0).val (A.base x) := q
  have hbx : A.base x ∉ A.charts.bd ∅ := hxb
  have hyI : (piY A hII' p0).val ∉ A.charts.bd I := fun h' =>
    hbx ((A.compatible.2.2.2.2.2.2 ∅ I _ _ hfy).1 h')
  have hzI : (zS A p0).val ∉ A.charts.bd I' := fun h' =>
    hbx ((A.compatible.2.2.2.2.2.2 ∅ I' _ _ hfq).1 h')
  -- degrees
  obtain ⟨n, hn⟩ : ∃ n, n = GA.regDim A I + GA.dimE A.lab (Finset.univ \ I) := ⟨_, rfl⟩
  have hdm : GA.regDim A I + GA.dimE A.lab (I' \ I) = GA.regDim A I' := by
    have h1 := (A.regular_dimension I (piY A hII' p0).val (piY A hII' p0).property).1
    have h2 := sum_dim A.lab hII'
    unfold GA.regDim
    omega
  have hn' : GA.regDim A I' + GA.dimE A.lab (Finset.univ \ I') = n := by
    have h2 := dim_split A hII' (I := I) (I' := I')
    omega
  have hN : (chainIndex (VA.chainShift A)).f n = 0 := by
    have h1 := (A.regular_dimension I (piY A hII' p0).val (piY A hII' p0).property).1
    have h2 := sum_dim A.lab (Finset.subset_univ I)
    have h3 : (GA.regDim A I : ℤ) = d + (GA.dimE A.lab I : ℤ) := Int.toNat_of_nonneg h1
    show d + (GA.dimE A.lab Finset.univ : ℤ) - (n : ℤ) = 0
    omega
  -- the classes
  obtain ⟨z0, hz0⟩ : ∃ z0 : (VA.twistedChains A R I I' ⟨{x}, isCompact_singleton⟩).homology n,
      z0 = ((VA.twistedChains A R I I' ⟨{x}, isCompact_singleton⟩).extendHomologyIso
        (chainIndex (VA.chainShift A)) hN).hom.hom z := ⟨_, rfl⟩
  obtain ⟨ct, hct⟩ := homology_surj R (slMap A R I I' ⟨{x}, isCompact_singleton⟩)
    (slMap_quasiIso A R I I' x hII' h) n z0
  obtain ⟨T, hT⟩ : ∃ T : VA.twistedChains A R I I' ⟨{x}, isCompact_singleton⟩ ⟶
      VA.twistedChains A R I I ⟨{x}, isCompact_singleton⟩,
      T = VA.twistedTransfer A R I I' (Finset.Subset.refl I) (Finset.Subset.refl I) hII' _ :=
    ⟨_, rfl⟩
  obtain ⟨T', hT'⟩ : ∃ T' : VA.twistedChains A R I I' ⟨{x}, isCompact_singleton⟩ ⟶
      VA.twistedChains A R I' I' ⟨{x}, isCompact_singleton⟩,
      T' = VA.twistedTransfer A R I I' hII' (Finset.Subset.refl I') (Finset.Subset.refl I') _ :=
    ⟨_, rfl⟩
  obtain ⟨w, hwdef⟩ : ∃ w : R, w = VA.transitionWeight A.lab R h I' I := ⟨_, rfl⟩
  -- the two sides
  have E1 : (HomologicalComplex.homologyMap
        (VA.transitionWeight A.lab R h I' I' •
          (VA.relTransfer A R I I' hII' (Finset.Subset.refl I') (Finset.Subset.refl I')).app
            ⟨{x}, isCompact_singleton⟩) 0).hom z =
      ((VA.twistedChains A R I' I' ⟨{x}, isCompact_singleton⟩).extendHomologyIso
        (chainIndex (VA.chainShift A)) hN).inv.hom
          ((HomologicalComplex.homologyMap T' n).hom z0) := by
    rw [VA.transitionWeight_self, one_smul, hz0, hT']
    exact extend_hmap R (VA.twistedTransfer A R I I' hII' (Finset.Subset.refl I')
      (Finset.Subset.refl I') ⟨{x}, isCompact_singleton⟩) _ n 0 hN z
  have E2 : (HomologicalComplex.homologyMap
        (VA.transitionWeight A.lab R h I' I •
          (VA.relTransfer A R I I' (Finset.Subset.refl I) (Finset.Subset.refl I) hII').app
            ⟨{x}, isCompact_singleton⟩) 0).hom z =
      ((VA.twistedChains A R I I ⟨{x}, isCompact_singleton⟩).extendHomologyIso
        (chainIndex (VA.chainShift A)) hN).inv.hom
          (w • (HomologicalComplex.homologyMap T n).hom z0) := by
    have h2 : (HomologicalComplex.homologyMap
          ((VA.relTransfer A R I I' (Finset.Subset.refl I) (Finset.Subset.refl I) hII').app
            ⟨{x}, isCompact_singleton⟩) 0).hom z =
        ((VA.twistedChains A R I I ⟨{x}, isCompact_singleton⟩).extendHomologyIso
          (chainIndex (VA.chainShift A)) hN).inv.hom
            ((HomologicalComplex.homologyMap T n).hom z0) := by
      rw [hz0, hT]
      exact extend_hmap R (VA.twistedTransfer A R I I' (Finset.Subset.refl I)
        (Finset.Subset.refl I) hII' ⟨{x}, isCompact_singleton⟩) _ n 0 hN z
    rw [hmap_smul, h2, ← hwdef]
    exact (map_smul _ w _).symm
  rw [E1, E2]
  -- compare the values in the orientation line
  obtain ⟨u0, NM, -⟩ := he.2.2
  apply (e I' x (zS A p0) hfq).injective
  apply LinearMap.ext
  intro w''
  obtain ⟨t, rfl⟩ : ∃ t, w'' = (GA.obsDecomposition A R u I I' hII').symm t :=
    ⟨GA.obsDecomposition A R u I I' hII' w'', (LinearEquiv.symm_apply_apply _ _).symm⟩
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul w1 nn =>
  -- the local data for this element
  obtain ⟨e2⟩ := ImplicitAtlas.Full.GA.Impl.LineRank.obs_rank R A.lab (Finset.univ \ I')
  obtain ⟨v, hv⟩ : ∃ v : GA.ObsLine A.lab (Finset.univ \ I) R,
      v = vOf A R u hII' nn (e2 1) := ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ : ∃ ω : GA.ObsLine A.lab Finset.univ R, ω = VA.obsCross A R u I w1 v :=
    ⟨_, rfl⟩
  obtain ⟨dd, hdd⟩ : ∃ dd : (singularPair R (slSupp A I I' (K0 x))ᶜ).homology n,
      dd = (HomologicalComplex.homologyMap (VA.evalChains A.lab Finset.univ _
        (slAct A R I I' ⟨{x}, isCompact_singleton⟩) ω) n).hom ct := ⟨_, rfl⟩
  -- the class on the slice of `(I, I)`
  have hpiF : ∀ g, slAct A R I I' ⟨{x}, isCompact_singleton⟩ g ≫
        HA.pairMap R _ _ (piS A hII') (piS_mapsTo A hII' x) =
      HA.pairMap R _ _ (piS A hII') (piS_mapsTo A hII' x) ≫
        VA.sliceChainAct A R I ⟨{x}, isCompact_singleton⟩ g := by
    intro g
    unfold slAct VA.sliceChainAct
    rw [HA.pairMap_comp, HA.pairMap_comp]
    exact RelativePartial.pairCongr fun m => piS_equivariant A hII' g m
  obtain ⟨piF, hpiFdef⟩ : ∃ piF : slChains A R I I' ⟨{x}, isCompact_singleton⟩ ⟶
      VA.sliceChains A R I ⟨{x}, isCompact_singleton⟩,
      piF = fixedMap R A.lab Finset.univ _ (slAct A R I I' _) _
        (VA.sliceChainAct A R I _) (HA.pairMap R _ _ (piS A hII') (piS_mapsTo A hII' x)) hpiF :=
    ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : (VA.sliceChains A R I ⟨{x}, isCompact_singleton⟩).homology n,
      c = w • (HomologicalComplex.homologyMap piF n).hom ct := ⟨_, rfl⟩
  have hcomm : piF ≫ VA.sliceChainMap A R I ⟨{x}, isCompact_singleton⟩ =
      slMap A R I I' ⟨{x}, isCompact_singleton⟩ ≫ T := by
    rw [hpiFdef, hT]
    unfold VA.sliceChainMap slMap VA.twistedTransfer
    rw [fixedMap_comp, fixedMap_comp]
    apply RelativePartial.fixedCongr
    unfold VA.sliceRawMap slRaw VA.rawTransfer
    rw [HA.pairMap_comp, HA.pairMap_comp]
    exact RelativePartial.pairCongr fun m => sliceMap_piS A hII' m
  have hcS : (HomologicalComplex.homologyMap
        (VA.sliceChainMap A R I ⟨{x}, isCompact_singleton⟩) n).hom c =
      w • (HomologicalComplex.homologyMap T n).hom z0 := by
    rw [hcdef, map_smul, hmap_comp_apply, hcomm, ← hct, hmap_comp_apply]
  have hcE : (HomologicalComplex.homologyMap (VA.evalChains A.lab Finset.univ _
        (VA.sliceChainAct A R I ⟨{x}, isCompact_singleton⟩) ω) n).hom c =
      w • hm R (piS A hII') (piS_mapsTo A hII' x) n dd := by
    rw [hcdef, map_smul, hdd]
    congr 1
    rw [hpiFdef]
    exact hm_eval_fixedMap R A.lab Finset.univ _ _ _ _
      (HA.pairMap R _ _ (piS A hII') (piS_mapsTo A hII' x)) _ ω n ct
  -- the class on the slice of `(I', I')`
  obtain ⟨c', hc'⟩ := homology_surj R (VA.sliceChainMap A R I' ⟨{x}, isCompact_singleton⟩)
    (ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice.proved X ι d A R h hLO I' x) n
    ((HomologicalComplex.homologyMap T' n).hom z0)
  -- invariance of the class
  have hsym : ∀ g : GA.Gamma A.lab Finset.univ,
      (∀ a : ↥(Finset.univ : Finset ι), a.val ∈ I → g a = 1) →
      ∃ δ : R, IsUnit δ ∧ hm R (actS A I I' g) (actS_mapsTo A x g) n dd = δ • dd ∧
        ∀ (hmt : MapsTo (VA.sliceAct A I g)
              ({(piY A hII' p0, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ)
              ({(piY A hII' p0, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ))
          (α : pointH R (piY A hII' p0, (0 : GA.E A.lab (Finset.univ \ I))) n),
          pointMap R (piY A hII' p0, (0 : GA.E A.lab (Finset.univ \ I)))
            (piY A hII' p0, (0 : GA.E A.lab (Finset.univ \ I))) n (VA.sliceAct A I g) hmt α =
          δ • α := by
    intro g hg
    have hg' : ∀ a : ↥(Finset.univ : Finset ι), a.val ∈ I → g⁻¹ a = 1 := fun a ha => by
      show (g a)⁻¹ = 1
      rw [hg a ha, inv_one]
    let gN := GA.gammaRes A.lab (Finset.sdiff_subset : Finset.univ \ I ⊆ Finset.univ) g
    obtain ⟨e3⟩ := ImplicitAtlas.Full.GA.Impl.LineRank.obs_rank R A.lab (Finset.univ \ I)
    let f1 := (GA.obsLineAction (R := R) A.lab (Finset.univ \ I) gN).hom
    let f2 := (GA.obsLineAction (R := R) A.lab (Finset.univ \ I) gN⁻¹).hom
    let δ := e3.symm (f1 (e3 1))
    let δ' := e3.symm (f2 (e3 1))
    have hδ : ∀ m, f1 m = δ • m := end_line_scalar e3 f1
    have hδ' : ∀ m, f2 m = δ' • m := end_line_scalar e3 f2
    have hinv : ∀ m, f2 (f1 m) = m := by
      intro m
      have h1 : (GA.obsLineAction (R := R) A.lab (Finset.univ \ I) (gN⁻¹ * gN) :
          GA.ObsLine A.lab (Finset.univ \ I) R ⟶ GA.ObsLine A.lab (Finset.univ \ I) R) = 𝟙 _ := by
        rw [inv_mul_cancel, GA.obsLineAction_one]
      rw [GA.obsLineAction_mul] at h1
      exact congrArg (fun φ => φ.hom m) h1
    have hdd' : δ' * δ = 1 := by
      have h1 := hinv (e3 1)
      rw [hδ, map_smul, hδ', smul_smul] at h1
      have h2 := congrArg e3.symm h1
      rw [map_smul, e3.symm_apply_apply, smul_eq_mul, mul_one, mul_comm] at h2
      exact h2
    have hω' : (GA.obsLineAction (R := R) A.lab Finset.univ g⁻¹).hom ω = δ' • ω := by
      rw [hω, obs_act A R u I g⁻¹ hg']
      have e4 : GA.gammaRes A.lab (Finset.sdiff_subset : Finset.univ \ I ⊆ Finset.univ) g⁻¹ =
          gN⁻¹ := map_inv _ g
      rw [e4]
      change VA.obsCross A R u I w1 (f2 v) = _
      rw [hδ']
      unfold VA.obsCross
      rw [TensorProduct.tmul_smul, map_smul]
    have hdg : dd = δ' • hm R (actS A I I' g) (actS_mapsTo A x g) n dd := by
      conv_lhs => rw [hdd, evalChains_act R A.lab Finset.univ _
        (slAct A R I I' ⟨{x}, isCompact_singleton⟩) ω g, HomologicalComplex.homologyMap_comp]
      change hm R (actS A I I' g) (actS_mapsTo A x g) n
        ((HomologicalComplex.homologyMap (VA.evalChains A.lab Finset.univ _
          (slAct A R I I' ⟨{x}, isCompact_singleton⟩)
          ((GA.obsLineAction (R := R) A.lab Finset.univ g⁻¹).hom ω)) n).hom ct) = _
      rw [hω', evalChains_smul, ← hdd, map_smul]
    refine ⟨δ, isUnit_of_mul_eq_one δ δ' (by rw [mul_comm]; exact hdd'), ?_, fun hmt α => ?_⟩
    · conv_rhs => rw [hdg]
      rw [smul_smul, mul_comm, hdd', one_smul]
    · exact slice_act A R u I (piY A hII' p0) hyI g hg n hn.symm δ hδ hmt α
  -- the geometry
  have ht : w * (Nat.card (GA.Gamma A.lab (I' \ I)) : R) = 1 := by
    rw [hwdef]
    exact VA.transitionWeight_spec A.lab R h I' I
  obtain ⟨cc, wc, hwc, h0, β, hβ, hΦ, hβ'⟩ :=
    geometry (A := A) (hII' := hII') (x0 := x) R NM u.excision p0 hp0 n dd w ht hsym
  -- identify the class on the slice of `(I', I')`
  have hMsl : MapsTo (VA.sliceMap A I') (VA.sliceSupport A I' (K0 x))ᶜ
      (VA.supp A I' I' (K0 x))ᶜ := fun _ hm' h' => hm' h'
  have hMd : MapsTo ((VA.deformMap A I I' hII' (Finset.Subset.refl I')
        (Finset.Subset.refl I')).comp (slIncl A I I'))
      (slSupp A I I' (K0 x))ᶜ (VA.supp A I' I' (K0 x))ᶜ := fun m hm' h' =>
    hm' ((VA.deformMap_mem_supp_iff A I I' _ _ _ (K0 x) _).1 h')
  have hc'E : (HomologicalComplex.homologyMap (VA.evalChains A.lab Finset.univ _
        (VA.sliceChainAct A R I' ⟨{x}, isCompact_singleton⟩) ω) n).hom c' = wc := by
    have hinj : Function.Injective (hm R (VA.sliceMap A I') hMsl n) := by
      have : IsIso (HomologicalComplex.homologyMap
          (HA.pairMap R _ _ (VA.sliceMap A I') hMsl) n) :=
        ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice.slice_pair_iso A R I' x _ rfl
          hMsl n
      exact (ModuleCat.mono_iff_injective _).1 inferInstance
    apply hinj
    rw [hwc hMsl hMd]
    have e1 : hm R (VA.sliceMap A I') hMsl n
          ((HomologicalComplex.homologyMap (VA.evalChains A.lab Finset.univ _
            (VA.sliceChainAct A R I' ⟨{x}, isCompact_singleton⟩) ω) n).hom c') =
        (HomologicalComplex.homologyMap (VA.evalChains A.lab Finset.univ _
          (VA.deformChainAct A R I' I' ⟨{x}, isCompact_singleton⟩) ω) n).hom
          ((HomologicalComplex.homologyMap
            (VA.sliceChainMap A R I' ⟨{x}, isCompact_singleton⟩) n).hom c') := by
      exact (hm_eval_fixedMap R A.lab Finset.univ _ _ _ _
        (VA.sliceRawMap A R I' ⟨{x}, isCompact_singleton⟩) _ ω n c').symm
    rw [e1, hc', ← hct, hdd, hT']
    refine (hm_eval_fixedMap R A.lab Finset.univ _ _ _ _
      (VA.rawTransfer A R I I' hII' (Finset.Subset.refl I') (Finset.Subset.refl I')
        ⟨{x}, isCompact_singleton⟩) _ ω n _).trans ?_
    refine (congrArg _ (hm_eval_fixedMap R A.lab Finset.univ _ (slAct A R I I' _) _
      (VA.deformChainAct A R I I' _) (slRaw A R I I' ⟨{x}, isCompact_singleton⟩)
      (slRaw_equivariant A R I I' _) ω n ct)).trans ?_
    exact hm_comp R (slIncl A I I') (VA.deformMap A I I' hII' (Finset.Subset.refl I')
      (Finset.Subset.refl I')) _ _ n _
  -- the two local descriptions
  have L1 := loc_at A R u O e I x θ hθ (piY A hII' p0) hfy hyI n hn.symm hN c w1 v
  have L2 := loc_at A R u O e I' x θ' hθ' (zS A p0) hfq hzI n hn' hN c'
    ((GA.obsDecomposition A R u I I' hII').symm (w1 ⊗ₜ[R] nn)) (e2 1)
  have hobs : VA.obsCross A R u I' ((GA.obsDecomposition A R u I I' hII').symm (w1 ⊗ₜ[R] nn))
      (e2 1) = ω := by
    rw [hω, hv, obsCross_assoc]
  rw [hobs, hc'E] at L2
  rw [← hω, hcE] at L1
  rw [hcS] at L1
  rw [hc'] at L2
  obtain ⟨a, ha⟩ : ∃ a, a = (HA.aroundStalkMap (VA.vanishingIncl O
      (VA.outsideFoot A I I ∪ A.boundary)) {x}).hom
        (θ (((VA.twistedChains A R I I ⟨{x}, isCompact_singleton⟩).extendHomologyIso
          (chainIndex (VA.chainShift A)) hN).inv.hom
            (w • (HomologicalComplex.homologyMap T n).hom z0))) := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a', a' = (HA.aroundStalkMap (VA.vanishingIncl O
      (VA.outsideFoot A I' I' ∪ A.boundary)) {x}).hom
        (θ' (((VA.twistedChains A R I' I' ⟨{x}, isCompact_singleton⟩).extendHomologyIso
          (chainIndex (VA.chainShift A)) hN).inv.hom
            ((HomologicalComplex.homologyMap T' n).hom z0))) := ⟨_, rfl⟩
  rw [← ha] at L1 ⊢
  rw [← ha'] at L2 ⊢
  -- the comparison of the orientation data
  have hcmp := he.compare u0 hII' x (piY A hII' p0) (zS A p0) hfp hfq cc
  have hNE : GA.normalExtension A R u I I' hII' (piY A hII' p0) (zS A p0) hfp cc
      (e I x (piY A hII' p0) hfy a) = e I' x (zS A p0) hfq a := by
    have h1 := congrArg (fun φ => φ a) hcmp
    change e I x (piY A hII' p0) hfy a =
      GA.NormalComparison A R u0 I I' hII' (piY A hII' p0) (zS A p0) hfp cc
        (e I' x (zS A p0) hfq a) at h1
    rw [h1]
    exact (LinearEquiv.ofBijective _ (u0.extension_bijective I I' hII' (piY A hII' p0)
      (zS A p0) hfp cc)).apply_symm_apply _
  have hNA : ∀ (f : GA.ObsLine A.lab I R →ₗ[R] GA.chartLine A I (piY A hII' p0) R)
      (t : GA.ObsLine A.lab I' R),
      GA.normalExtension A R u I I' hII' (piY A hII' p0) (zS A p0) hfp cc f t =
        (GA.chartDecomposition A R u I I' hII' (piY A hII' p0) (zS A p0) hfp cc).symm
          (TensorProduct.map f
            (LinearMap.id : GA.ObsLine A.lab (I' \ I) R →ₗ[R] GA.ObsLine A.lab (I' \ I) R)
            (GA.obsDecomposition A R u I I' hII' t)) := fun _ _ => rfl
  rw [← hNE, hNA, LinearEquiv.apply_symm_apply,
    TensorProduct.map_tmul, LinearMap.id_apply]
  rw [GA.Impl.BoundaryExact.chartDecomposition_symm_interior A R u I I' hII' (piY A hII' p0)
    (zS A p0) hfp cc hyI hzI hdm.symm]
  obtain ⟨η, hη⟩ : ∃ η : pointH R (piY A hII' p0) (GA.regDim A I),
      η = (eqToHom (GA.chartLine_of_not_bd A I (piY A hII' p0) hyI R)).hom
        (e I x (piY A hII' p0) hfy a w1) := ⟨_, rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : pointH R (zS A p0) (GA.regDim A I'),
      ζ = (eqToHom (GA.chartLine_of_not_bd A I' (zS A p0) hzI R)).hom
        (e I' x (zS A p0) hfq a' ((GA.obsDecomposition A R u I I' hII').symm (w1 ⊗ₜ[R] nn))) :=
    ⟨_, rfl⟩
  rw [← hη]
  rw [← hη] at L1
  rw [← hζ] at L2
  have hpt : HA.pointTransport R u.excision cc.chart (zS A p0) cc.atSource (GA.regDim A I') ζ =
      castPt R cc.atPoint.symm (GA.regDim A I')
        (degCast R (piY A hII' p0, (0 : GA.E A.lab (I' \ I))) hdm
          (HA.pointCross R u.leibniz (piY A hII' p0) (0 : GA.E A.lab (I' \ I))
            (GA.regDim A I) (GA.dimE A.lab (I' \ I)) (η ⊗ₜ[R] nn))) := by
    refine normal_cross A R u hII' (piY A hII' p0) (zS A p0) hzI cc η nn e2 ζ hdm n hn.symm hn'
      h0 β ?_ hΦ ?_
    · have hMi : MapsTo (ContinuousMap.id (VA.SliceSpace A I)) (VA.sliceSupport A I (K0 x))ᶜ
          ({(piY A hII' p0, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ) := fun q' hq' e' => by
        have e'' : q' = (piY A hII' p0, (0 : GA.E A.lab (Finset.univ \ I))) := e'
        exact hq' (e'' ▸ VA.slice_point_mem A I (K0 x) x rfl (piY A hII' p0) hfy)
      rw [hβ hMi, ← hv]
      exact L1
    · have hMi' : MapsTo (ContinuousMap.id (VA.SliceSpace A I')) (VA.sliceSupport A I' (K0 x))ᶜ
          ({(zS A p0, (0 : GA.E A.lab (Finset.univ \ I')))}ᶜ) := fun q' hq' e' => by
        have e'' : q' = (zS A p0, (0 : GA.E A.lab (Finset.univ \ I'))) := e'
        exact hq' (e'' ▸ VA.slice_point_mem A I' (K0 x) x rfl (zS A p0) hfq)
      rw [hβ' hMi']
      exact L2
  have hinv : (inverseCross R u.leibniz (cc.chart (zS A p0)) (piY A hII' p0)
        (0 : GA.E A.lab (I' \ I)) cc.atPoint (GA.regDim A I') (GA.regDim A I)
        (GA.dimE A.lab (I' \ I)) hdm.symm
        (u.interior I I' hII' (piY A hII' p0) (zS A p0) hfp cc hyI)).symm (η ⊗ₜ[R] nn) =
      HA.pointTransport R u.excision cc.chart (zS A p0) cc.atSource (GA.regDim A I') ζ := by
    rw [inverseCross_symm_tmul', hpt]
  rw [hinv, LinearEquiv.symm_apply_apply, hζ, eqToHom_symm_hom]

end ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh
