import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.BoundaryId.Total

/-!
# The obstruction pushforward and the boundary

The pushforward (4.2.12) of the virtual cochains of `X`, restricted along the boundary arrow of
(4.4.1), is the pushforward of the boundary atlas, read through the chain isomorphism `bdIso`
(which carries the sign `(-1)^q`).
-/

open CategoryTheory
open scoped TensorProduct
noncomputable section

namespace ImplicitAtlas.Full.VA.BdPushAux

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.BdStalk
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.BoundaryId

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

section Casts

open scoped Classical

variable {R : Type} [CommRing R] {S : Type} [PartialOrder S] [Fintype S] (F : HA.Diagram R S)

/-- Transport of the total complex between equal degrees. -/
def sumCast {m n : ℤ} (e : m = n) : HA.flagSum (R := R) F m ≃ₗ[R] HA.flagSum (R := R) F n := by
  subst e
  exact LinearEquiv.refl _ _

/-- Transport of a column between equal degrees. -/
def colCast (p : ℕ) {a b : ℤ} (e : a = b) :
    HA.flagColumn F p a ≃ₗ[R] HA.flagColumn F p b := by
  subst e
  exact LinearEquiv.refl _ _

theorem sumCast_heq {m n : ℤ} (e : m = n) (x : HA.flagSum (R := R) F m) :
    HEq (sumCast F e x) x := by
  subst e
  rfl

theorem sumCast_in {m n : ℤ} (e : m = n) (p : ℕ) (y : HA.flagColumn F p (m + (p : ℤ))) :
    sumCast F e (HA.flagSumIn F p m y) =
      HA.flagSumIn F p n (colCast F p (by rw [e]) y) := by
  subst e
  rfl

theorem colCast_flagIn (p : ℕ) {a b : ℤ} (e : a = b) (σ : HA.BarFlag S p)
    (x : (HA.flagValue F σ).X a) :
    ∃ y : (HA.flagValue F σ).X b, HEq y x ∧
      colCast F p e (HA.flagIn F p a σ x) = HA.flagIn F p b σ y := by
  subst e
  exact ⟨x, HEq.rfl, rfl⟩

theorem castX_heq (C : HA.ComplexOf R) {a b : ℤ} (e : a = b) (x : C.X a) :
    HEq (HA.castX C e x) x := by
  subst e
  simp [HA.castX]

end Casts

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)

/-- The obstruction projection of `A` on the boundary chains is that of the boundary atlas. -/
theorem obstruction_boundary (I : Finset ι) :
    boundaryChainIncl A R I I (fullSupport X) ≫ twistedObstruction A R I I =
      chainFwd A R I I (fullSupport X) (bdK A (fullSupport X)) (mem_bdK A _) ≫
        twistedObstruction (dA A) R I I := by
  unfold boundaryChainIncl twistedObstruction chainFwd
  refine (fixedMap_comp R A.lab Finset.univ _ _ _ _ _ _ _ _ _ _).trans
    (Eq.trans ?_ (fixedMap_comp R A.lab Finset.univ _ _ _ _ _ _ _ _ _ _).symm)
  apply VA.RelativePartial.fixedCongr
  unfold rawBoundaryIncl rawObstruction fwdRaw
  rw [HA.pairMap_comp]
  refine Eq.trans ?_ (HA.pairMap_comp R (boundarySupport A I I (fullSupport X))ᶜ
    (supp (dA A) I I (bdK A (fullSupport X)))ᶜ ({0}ᶜ : Set (GA.E A.lab Finset.univ))
    (bdMap A I I) (obstructionProj (dA A) I I)
    (fun p hp h' => hp ((bdMap_mem_supp_iff A I I (fullSupport X) (bdK A (fullSupport X))
      (mem_bdK A _) p).mp h'))
    (obstructionProj_mapsTo (dA A) I I)).symm
  exact VA.RelativePartial.pairCongr fun p => rfl

theorem vertex_push (I : Finset ι) (hdeg : d + 0 = d - 1 + 0 + 1)
    (z : ((boundaryK A R I I).obj (fullSupport X)).X (d + 0)) :
    ((partialPush A R I I).f 0).hom (((boundaryArrow A R I I).app (fullSupport X)).f (d + 0) z) =
      ((partialPush (dA A) R I I).f 0).hom
        (shF A R I I (fullSupport X) (bdK A (fullSupport X)) (mem_bdK A _) (d - 1 + 0) (d + 0)
          hdeg z) := by
  have hm : (0 : ℤ) ≤ (GA.dimE A.lab Finset.univ : ℤ) := Int.natCast_nonneg _
  have h1 := Offset.map_precomp (R := R) d (GA.dimE A.lab Finset.univ : ℤ)
    (boundaryChainIncl A R I I (fullSupport X)) (twistedObstruction A R I I)
  have h2 := congrArg (fun φ => φ.f 0 z) h1
  refine Eq.trans h2 ?_
  rw [obstruction_boundary]
  have hk : (d + (GA.dimE A.lab Finset.univ : ℤ)) -
      ((((GA.dimE A.lab Finset.univ : ℤ) - 0).toNat : ℕ) : ℤ) = d + 0 := by omega
  have e1 := StratumTotal.regradeShift_eq (R := R)
    (fun i => ((chainFwd A R I I (fullSupport X) (bdK A (fullSupport X)) (mem_bdK A _)).f i).hom)
    (d + (GA.dimE A.lab Finset.univ : ℤ)) (d - 1 + (GA.dimE (dA A).lab Finset.univ : ℤ))
    (d + 0) (d - 1 + 0)
    (by have : GA.dimE (dA A).lab Finset.univ = GA.dimE A.lab Finset.univ := rfl; omega)
    (((GA.dimE A.lab Finset.univ : ℤ) - 0).toNat) hk z
  change (Offset.component d (GA.dimE A.lab Finset.univ : ℤ) _ 0).hom z =
    (Offset.component (d - 1) (GA.dimE (dA A).lab Finset.univ : ℤ)
      (twistedObstruction (dA A) R I I) 0).hom
      (StratumTotal.regradeShift (fun i => ((chainFwd A R I I (fullSupport X) (bdK A (fullSupport X))
        (mem_bdK A _)).f i).hom) _ _ (d + 0) (d - 1 + 0) _ z)
  rw [e1]
  unfold Offset.component
  have hm' : (0 : ℤ) ≤ (GA.dimE (dA A).lab Finset.univ : ℤ) := Int.natCast_nonneg _
  rw [dif_pos hm, dif_pos hm']
  simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply]
  refine congrArg _ (congrArg _ ?_)
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (Iso.inv_hom_id (((twistedChains (dA A) R I I
      (bdK A (fullSupport X))).extendXIso
      (chainIndex (d - 1 + (GA.dimE (dA A).lab Finset.univ : ℤ)))
      (i := ((GA.dimE A.lab Finset.univ : ℤ) - 0).toNat)
      (Offset.sourceEq (d - 1) (GA.dimE (dA A).lab Finset.univ : ℤ) hm'))))) _).symm

/-- A vertex class of the relative complex is pushed forward with the weight `1/#Γ_I`. -/
theorem vertex_eval (σ : HA.BarFlag (Finset ι) 0)
    (z0 : ((partialRel A R (σ 0) (σ 0)).obj (fullSupport X)).X (d + 0))
    (z : (HA.flagValue (relDiagram A R h (fullSupport X)) σ).X (d + 0 + ((0 : ℕ) : ℤ)))
    (hz : HEq z0 z) :
    ((virtualPush A R h).f 0).hom
        (HA.flagSumIn (relDiagram A R h (fullSupport X)) 0 (d + 0)
          (HA.flagIn (relDiagram A R h (fullSupport X)) 0 (d + 0 + ((0 : ℕ) : ℤ)) σ z)) =
      transitionWeight A.lab R h (σ 0) ∅ • ((partialPush A R (σ 0) (σ 0)).f 0).hom z0 := by
  obtain ⟨I, rfl⟩ : ∃ I, σ = HA.vertexFlag I := ⟨σ 0, by
    ext i : 1
    rw [Fin.eq_zero i]
    rfl⟩
  have e1 := congrArg (fun φ => φ.f 0 z0) (virtualPush_vertex A R h I)
  have e2 : HA.vertexInclAux (relDiagram A R h (fullSupport X)) I (d + 0) z0 =
      HA.flagSumIn (relDiagram A R h (fullSupport X)) 0 (d + 0)
        (HA.flagIn (relDiagram A R h (fullSupport X)) 0 (d + 0 + ((0 : ℕ) : ℤ))
          (HA.vertexFlag I) z) := by
    have e3 : HA.castX (HA.flagValue (relDiagram A R h (fullSupport X)) (HA.vertexFlag I))
        (show d + 0 = d + 0 + ((0 : ℕ) : ℤ) by simp) z0 = z :=
      eq_of_heq ((castX_heq _ _ z0).trans hz)
    rw [← e3]
    rfl
  rw [← e2]
  exact e1

open scoped Classical in
/-- The chain identity of the two pushforwards, on the total complexes. -/
theorem push_total (e1 : d - 1 + 1 = d + 0) (e2 : d - 1 = d - 1 + 0)
    (x : HA.flagSum (bdDiagram A R h (fullSupport X)) (d - 1 + 1)) :
    ((virtualPush A R h).f 0).hom (sumCast (relDiagram A R h (fullSupport X)) e1
        (HA.flagSumMap (bdDiagramArrow A R h (fullSupport X)) (d - 1 + 1) x)) =
      sg R (d - 1) • ((virtualPush (dA A) R h).f 0).hom
        (sumCast (relDiagram (dA A) R h (bdK A (fullSupport X))) e2
          (fwd A R h (fullSupport X) (d - 1) x)) := by
  have key : (((virtualPush A R h).f 0).hom ∘ₗ
        (sumCast (relDiagram A R h (fullSupport X)) e1).toLinearMap ∘ₗ
        HA.flagSumMap (bdDiagramArrow A R h (fullSupport X)) (d - 1 + 1) :
        HA.flagSum (bdDiagram A R h (fullSupport X)) (d - 1 + 1) →ₗ[R] _) =
      sg R (d - 1) • (((virtualPush (dA A) R h).f 0).hom ∘ₗ
        (sumCast (relDiagram (dA A) R h (bdK A (fullSupport X))) e2).toLinearMap ∘ₗ
        fwd A R h (fullSupport X) (d - 1)) := by
    refine sum_ext R fun p y => ?_
    change ((virtualPush A R h).f 0).hom (sumCast (relDiagram A R h (fullSupport X)) e1
        (HA.flagSumMap (bdDiagramArrow A R h (fullSupport X)) (d - 1 + 1)
          (HA.flagSumIn (bdDiagram A R h (fullSupport X)) p (d - 1 + 1) y))) =
      sg R (d - 1) • ((virtualPush (dA A) R h).f 0).hom
        (sumCast (relDiagram (dA A) R h (bdK A (fullSupport X))) e2
          (fwd A R h (fullSupport X) (d - 1)
            (HA.flagSumIn (bdDiagram A R h (fullSupport X)) p (d - 1 + 1) y)))
    rw [HA.flagSumMap_in, sumCast_in, fwd_in, map_smul, sumCast_in, map_smul, smul_smul,
      sg_sq, one_smul]
    cases p with
    | succ p =>
      exact (virtualPush_positive A R h 0 p _).trans
        (virtualPush_positive (dA A) R h 0 p _).symm
    | zero =>
      have col : (((virtualPush A R h).f 0).hom ∘ₗ
            HA.flagSumIn (relDiagram A R h (fullSupport X)) 0 (d + 0) ∘ₗ
            (colCast (relDiagram A R h (fullSupport X)) 0
              (show d - 1 + 1 + ((0 : ℕ) : ℤ) = d + 0 + ((0 : ℕ) : ℤ) by omega)).toLinearMap ∘ₗ
            HA.flagColumnMap (bdDiagramArrow A R h (fullSupport X)) 0
              (d - 1 + 1 + ((0 : ℕ) : ℤ)) :
            HA.flagColumn (bdDiagram A R h (fullSupport X)) 0 (d - 1 + 1 + ((0 : ℕ) : ℤ)) →ₗ[R]
              _) =
          ((virtualPush (dA A) R h).f 0).hom ∘ₗ
            HA.flagSumIn (relDiagram (dA A) R h (bdK A (fullSupport X))) 0 (d - 1 + 0) ∘ₗ
            (colCast (relDiagram (dA A) R h (bdK A (fullSupport X))) 0
              (show d - 1 + ((0 : ℕ) : ℤ) = d - 1 + 0 + ((0 : ℕ) : ℤ) by omega)).toLinearMap ∘ₗ
            colF A R h (fullSupport X) 0 (d - 1 + 1 + ((0 : ℕ) : ℤ)) (d - 1 + ((0 : ℕ) : ℤ))
              (by omega) := by
        refine col_ext R fun σ z => ?_
        change ((virtualPush A R h).f 0).hom
            (HA.flagSumIn (relDiagram A R h (fullSupport X)) 0 (d + 0)
              (colCast (relDiagram A R h (fullSupport X)) 0 _
                (HA.flagColumnMap (bdDiagramArrow A R h (fullSupport X)) 0 _
                  (HA.flagIn (bdDiagram A R h (fullSupport X)) 0 _ σ z)))) =
          ((virtualPush (dA A) R h).f 0).hom
            (HA.flagSumIn (relDiagram (dA A) R h (bdK A (fullSupport X))) 0 (d - 1 + 0)
              (colCast (relDiagram (dA A) R h (bdK A (fullSupport X))) 0 _
                (colF A R h (fullSupport X) 0 (d - 1 + 1 + ((0 : ℕ) : ℤ))
                  (d - 1 + ((0 : ℕ) : ℤ)) _
                  (HA.flagIn (bdDiagram A R h (fullSupport X)) 0 _ σ z))))
        rw [HA.flagColumnMap_in, colF_in]
        obtain ⟨u, hu, hu'⟩ := colCast_flagIn (relDiagram A R h (fullSupport X)) 0
          (show d - 1 + 1 + ((0 : ℕ) : ℤ) = d + 0 + ((0 : ℕ) : ℤ) by omega) σ
          (((bdDiagramArrow A R h (fullSupport X)).app (σ 0) (σ (Fin.last 0))
            (σ.monotone (Fin.zero_le _))).f (d - 1 + 1 + ((0 : ℕ) : ℤ)) z)
        obtain ⟨v, hv, hv'⟩ := colCast_flagIn (relDiagram (dA A) R h (bdK A (fullSupport X))) 0
          (show d - 1 + ((0 : ℕ) : ℤ) = d - 1 + 0 + ((0 : ℕ) : ℤ) by omega) σ
          (shF A R (σ 0) (σ (Fin.last 0)) (fullSupport X) (bdK A (fullSupport X)) (mem_bdK A _)
            (d - 1 + ((0 : ℕ) : ℤ)) (d - 1 + 1 + ((0 : ℕ) : ℤ)) (by omega) z)
        rw [hu', hv']
        have hz : ∀ (m : ℤ) (em : d - 1 + 1 + ((0 : ℕ) : ℤ) = m),
            ∃ z1 : ((boundaryK A R (σ 0) (σ 0)).obj (fullSupport X)).X m, HEq z1 z := by
          intro m em
          subst em
          exact ⟨z, HEq.rfl⟩
        obtain ⟨z1, hz1⟩ := hz (d + 0) (by omega)
        have hA : HEq (((boundaryArrow A R (σ 0) (σ 0)).app (fullSupport X)).f (d + 0) z1) u := by
          refine HEq.trans ?_ hu.symm
          have : ∀ (m m' : ℤ) (em : m = m')
              (a : ((boundaryK A R (σ 0) (σ 0)).obj (fullSupport X)).X m)
              (b : ((boundaryK A R (σ 0) (σ 0)).obj (fullSupport X)).X m'), HEq a b →
              HEq (((boundaryArrow A R (σ 0) (σ 0)).app (fullSupport X)).f m a)
                (((boundaryArrow A R (σ 0) (σ 0)).app (fullSupport X)).f m' b) := by
            intro m m' em a b hab
            subst em
            rw [eq_of_heq hab]
          exact this _ _ (by omega) z1 z hz1
        have hB : shF A R (σ 0) (σ 0) (fullSupport X) (bdK A (fullSupport X)) (mem_bdK A _)
              (d - 1 + 0) (d + 0) (by omega) z1 =
            shF A R (σ 0) (σ 0) (fullSupport X) (bdK A (fullSupport X)) (mem_bdK A _)
              (d - 1 + ((0 : ℕ) : ℤ)) (d - 1 + 1 + ((0 : ℕ) : ℤ)) (by omega) z := by
          have : ∀ (m m' : ℤ) (em : m = m') (e3 : m = d - 1 + 0 + 1) (e4 : m' = d - 1 + 0 + 1)
              (a : ((boundaryK A R (σ 0) (σ 0)).obj (fullSupport X)).X m)
              (b : ((boundaryK A R (σ 0) (σ 0)).obj (fullSupport X)).X m'), HEq a b →
              shF A R (σ 0) (σ 0) (fullSupport X) (bdK A (fullSupport X)) (mem_bdK A _)
                  (d - 1 + 0) m e3 a =
                shF A R (σ 0) (σ 0) (fullSupport X) (bdK A (fullSupport X)) (mem_bdK A _)
                  (d - 1 + 0) m' e4 b := by
            intro m m' em e3 e4 a b hab
            subst em
            rw [eq_of_heq hab]
          exact this _ _ (by omega) (by omega) (by omega) z1 z hz1
        refine (vertex_eval A R h σ _ u hA).trans ?_
        refine Eq.trans ?_ (vertex_eval (dA A) R h σ
          (shF A R (σ 0) (σ (Fin.last 0)) (fullSupport X) (bdK A (fullSupport X)) (mem_bdK A _)
            (d - 1 + ((0 : ℕ) : ℤ)) (d - 1 + 1 + ((0 : ℕ) : ℤ)) (by omega) z) v hv.symm).symm
        refine congrArg (transitionWeight A.lab R h (σ 0) ∅ • ·) ?_
        refine (vertex_push A R (σ 0) (by omega) z1).trans ?_
        exact congrArg _ hB
      exact LinearMap.congr_fun col y
  exact LinearMap.congr_fun key x

end ImplicitAtlas.Full.VA.BdPushAux
end
