import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex.Identification

/-!
Pardon, arXiv:1309.2370v6, Lemma 4.3.2 and Definition 5.1.1: an identification (4.3.2) for
`A|_S` with its restricted frames induces one for `(A|_T)|_{S'}`.
-/
open CategoryTheory TopologicalSpace Topology Opposite
open scoped TensorProduct
open ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.GA.UniversalIdent

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

theorem homology_comp_apply {R : Type} [CommRing R] {C D E : ChainComplex (ModuleCat.{0} R) ℕ}
    (f : C ⟶ D) (g : D ⟶ E) (n : ℕ) (c : C.homology n) :
    (HomologicalComplex.homologyMap (f ≫ g) n).hom c =
      (HomologicalComplex.homologyMap g n).hom ((HomologicalComplex.homologyMap f n).hom c) := by
  rw [HomologicalComplex.homologyMap_comp]
  rfl

theorem homology_congr {R : Type} [CommRing R] {C D : ChainComplex (ModuleCat.{0} R) ℕ}
    {f g : C ⟶ D} (h : f = g) (n : ℕ) (c : C.homology n) :
    (HomologicalComplex.homologyMap f n).hom c = (HomologicalComplex.homologyMap g n).hom c := by
  rw [h]

theorem castL_castL {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] (x : X) {n m : ℕ}
    (h : n = m) (h' : m = n) (v : HA.pointH R x n) : castL x h' (castL x h v) = v := by
  subst h
  rfl

theorem t2_obstruction {ι : Type} [DecidableEq ι] (L : GA.Labels.{0, 0} ι) (I : Finset ι) :
    T2Space (GA.E L I) := by
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hxy
  have h0 : 0 < dist (x a) (y a) := dist_pos.2 ha
  have hd : Disjoint (Metric.ball (x a) (dist (x a) (y a) / 2))
      (Metric.ball (y a) (dist (x a) (y a) / 2)) :=
    Metric.ball_disjoint_ball (add_halves (dist (x a) (y a))).le
  exact ⟨(fun z : GA.E L I => z a) ⁻¹' Metric.ball (x a) (dist (x a) (y a) / 2),
    (fun z : GA.E L I => z a) ⁻¹' Metric.ball (y a) (dist (x a) (y a) / 2),
    Metric.isOpen_ball.preimage (continuous_apply a),
    Metric.isOpen_ball.preimage (continuous_apply a),
    Metric.mem_ball_self (half_pos h0), Metric.mem_ball_self (half_pos h0),
    hd.preimage _⟩

section Eval

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] {d : ℤ}
  {P : GA.Atlas X ι d} {Q : GA.Atlas X κ d} (φ : AtlasMap P Q) (hs : SuppIff φ)
  (R : Type) [CommRing R]

theorem eval_natural_at (I : Finset ι) (Z : KSet X) (ω : GA.ObsLine P.lab Finset.univ R)
    (m : SliceSpace P I) (hm : m ∈ sliceSupport P I Z) (m' : SliceSpace Q (φ.intervalEmb I))
    (e : sliceIncl φ I m = m') (hm' : m' ∈ sliceSupport Q (φ.intervalEmb I) Z)
    (hfg : Set.MapsTo (sliceIncl φ I) {m}ᶜ {m'}ᶜ) :
    sliceTw φ hs R I Z ≫
        evalChains Q.lab Finset.univ _ (sliceChainAct Q R (φ.intervalEmb I) Z)
          ((obsLineIso (finU φ) R).hom ω) ≫
        toPoint (sliceSupport Q (φ.intervalEmb I) Z) m' hm' =
      (evalChains P.lab Finset.univ _ (sliceChainAct P R I Z) ω ≫
          toPoint (sliceSupport P I Z) m hm) ≫
        HA.pairMap R _ _ (sliceIncl φ I) hfg := by
  subst e
  exact eval_natural φ hs R I Z ω m hm hm' hfg

end Eval

section Concrete

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d) (S T : Finset ι) (hST : S ⊆ T)
  (hv : GA.RestrictionValid A (↑T : Set ι)) (hvS : GA.RestrictionValid A (↑S : Set ι))
  (hv' : GA.RestrictionValid (A.restrict (↑T : Set ι) hv)
    (↑(sub S T) : Set ↥(↑T : Set ι)))

theorem castSpace_bd' {J J₂ : Finset ι} (h : J = J₂) (y : A.charts.space J) :
    castSpace A.charts h y ∈ A.charts.bd J₂ ↔ y ∈ A.charts.bd J := by
  subst h
  exact Iff.rfl

variable (R : Type) [CommRing R]

theorem formula_fwd (hP : GA.UnitsAt (atlasT A S T hv hv').lab R)
    (hQ : GA.UnitsAt (atlasS A S hvS).lab R) (O : GA.OrientationSystem X R)
    (e : GA.OrientationIdentification A R O)
    (uQ : GA.NormalProductLaws (atlasS A S hvS) R)
    (uP : GA.NormalProductLaws (atlasT A S T hv hv') R)
    (j : HA.KArrow (HA.degreeZero (virtualRel (atlasS A S hvS) R hQ))
      (orientationComplex O (atlasS A S hvS).boundary))
    (hj : IsRelativeOrientationIdentification (atlasS A S hvS) R hQ O uQ
      (restrictFrames A (↑S : Set ι) hvS R O e) j)
    (j' : HA.KArrow (HA.degreeZero (virtualRel (atlasT A S T hv hv') R hP))
      (orientationComplex O (atlasT A S T hv hv').boundary))
    (hj' : ∀ K : KSet X, zerothMap j' K =
      HomologicalComplex.homologyMap
          ((phi (fwd A S T hST hv hvS hv') (fwd_supp A S T hST hv hvS hv') R hP hQ).app K) 0 ≫
        zerothMap j K) :
    IsRelativeOrientationIdentification (atlasT A S T hv hv') R hP O uP
      (restrictFrames (A.restrict (↑T : Set ι) hv) (↑(sub S T) : Set ↥(↑T : Set ι)) hv' R O
        (restrictFrames A (↑T : Set ι) hv R O e)) j' := by
  refine ⟨fun K => ?_, ?_⟩
  · haveI := phi_isIso (fwd A S T hST hv hvS hv') (fwd_supp A S T hST hv hvS hv') R hP hQ
      (fwd_inverse A S T hST hv hvS hv') K
    rw [hj' K]
    have b := Function.Bijective.comp (hj.1 K) (ConcreteCategory.bijective_of_isIso
      (HomologicalComplex.homologyMap
        ((phi (fwd A S T hST hv hvS hv') (fwd_supp A S T hST hv hvS hv') R hP hQ).app K) 0))
    exact b
  · intro I K x hx y p hy hN c w v
    set φ := fwd A S T hST hv hvS hv' with hφ
    have hs : SuppIff φ := fwd_supp A S T hST hv hvS hv'
    let y' := regMap φ I y
    have hE : ∀ a, a ∈ (∅ : Finset ↥(↑(sub S T) : Set ↥(↑T : Set ι))) ↔
        idx S T hST a ∈ (∅ : Finset ↥(↑S : Set ι)) := fun _ => by simp
    have p' : GA.Foot (atlasS A S hvS).transitions ∅ (φ.intervalEmb I) y'.val
        ((atlasS A S hvS).base x) :=
      (foot_iff A S T hST hv hvS hv' ∅ I ∅ _ hE (φ.mem_intervalEmb I) y.val
        ((atlasT A S T hv hv').base x)).2 p
    have hy' : y'.val ∉ (atlasS A S hvS).charts.bd (φ.intervalEmb I) := fun h =>
      hy ((castSpace_bd' A (upEq S T hST I _ (φ.mem_intervalEmb I)) y.val).1 h)
    have hk : GA.regDim (atlasS A S hvS) (φ.intervalEmb I) =
        GA.regDim (atlasT A S T hv hv') I :=
      (regDim_r (A := A) hvS _).trans
        ((congrArg (GA.regDim A) (upEq S T hST I _ (φ.mem_intervalEmb I)).symm).trans
          ((regDim_r (A := A.restrict (↑T : Set ι) hv) hv' I).trans
            (regDim_r (A := A) hv _)).symm)
    have hl : GA.dimE (atlasS A S hvS).lab (Finset.univ \ φ.intervalEmb I) =
        GA.dimE (atlasT A S T hv hv').lab (Finset.univ \ I) := (dimE_eq (finC φ I)).symm
    have hN' : (chainIndex (chainShift (atlasS A S hvS))).f
        (GA.regDim (atlasT A S T hv hv') I +
          GA.dimE (atlasT A S T hv hv').lab (Finset.univ \ I)) = 0 := by
      rw [show chainShift (atlasS A S hvS) = chainShift (atlasT A S T hv hv') from
        φ.total_eq.symm]
      exact hN
    set c' := (HomologicalComplex.homologyMap (sliceTw φ hs R I K)
      (GA.regDim (atlasT A S T hv hv') I +
        GA.dimE (atlasT A S T hv hv').lab (Finset.univ \ I))).hom c with hc'
    set w' := (obsLineIso (finI φ I) R).hom w with hw'
    set v'' := castL (0 : GA.E (atlasS A S hvS).lab (Finset.univ \ φ.intervalEmb I)) hl
      ((obsLineIso (finC φ I) R).hom v) with hv''
    have key := formula_at (atlasS A S hvS) R hQ O uQ
      (restrictFrames A (↑S : Set ι) hvS R O e) j hj (φ.intervalEmb I) K x hx y' p' hy'
      _ _ hk hl hN' c' w' v''
    have hw2 : castL (0 : GA.E (atlasS A S hvS).lab (Finset.univ \ φ.intervalEmb I)) hl.symm v'' =
        (obsLineIso (finC φ I) R).hom v := castL_castL _ hl _ _
    rw [hw2, hw', obsCross_natural φ R uP uQ I w v] at key
    have hmY : Set.MapsTo (regMap φ I) {y}ᶜ {y'}ᶜ := fun z hz hc =>
      hz (Set.mem_singleton_iff.2 ((regHomeo A S T hST hv hvS hv' I).injective
        (Set.mem_singleton_iff.1 hc)))
    have hfg : Set.MapsTo (sliceIncl φ I)
        {((y, (0 : GA.E (atlasT A S T hv hv').lab (Finset.univ \ I))) :
          SliceSpace (atlasT A S T hv hv') I)}ᶜ
        {((y', (0 : GA.E (atlasS A S hvS).lab (Finset.univ \ φ.intervalEmb I))) :
          SliceSpace (atlasS A S hvS) (φ.intervalEmb I))}ᶜ := by
      intro z hz hc
      refine hz (Set.mem_singleton_iff.mpr ?_)
      have hc1 := Set.mem_singleton_iff.mp hc
      have h1 : regMap φ I z.1 = regMap φ I y := congrArg Prod.fst hc1
      have h2 : obsEq (finC φ I) z.2 = 0 := congrArg Prod.snd hc1
      exact Prod.ext ((regHomeo A S T hST hv hvS hv' I).injective h1)
        ((obsEq (finC φ I)).map_eq_zero_iff.mp h2)
    have hopen : IsOpenEmbedding (sliceIncl φ I) :=
      (regHomeo A S T hST hv hvS hv' I).isOpenEmbedding.prodMap
        (obsEq (finC φ I)).toHomeomorph.isOpenEmbedding
    haveI h1 : T2Space ((atlasS A S hvS).Regular (φ.intervalEmb I)) :=
      inferInstanceAs (T2Space {p // p ∈ (atlasS A S hvS).charts.reg (φ.intervalEmb I)})
    haveI h2 : T2Space (GA.E (atlasS A S hvS).lab (Finset.univ \ φ.intervalEmb I)) :=
      t2_obstruction _ _
    haveI h3 : T2Space (SliceSpace (atlasS A S hvS) (φ.intervalEmb I)) :=
      @Prod.t2Space ((atlasS A S hvS).Regular (φ.intervalEmb I))
        (GA.E (atlasS A S hvS).lab (Finset.univ \ φ.intervalEmb I)) _ h1 _ h2
    have he0 : sliceIncl φ I (y, 0) = (y', 0) := Prod.ext rfl (map_zero (obsEq (finC φ I)))
    have inj := (ImplicitAtlas.Full.HA.Impl.LocalCross.pointMap_bijective (R := R)
      (sliceIncl φ I) hopen (y, 0) (y', 0) he0
      (GA.regDim (atlasT A S T hv hv') I +
        GA.dimE (atlasT A S T hv hv').lab (Finset.univ \ I)) hfg).1
    have evn := eval_natural_at φ hs R I K (obsCross (atlasT A S T hv hv') R uP I w v) (y, 0)
      (slice_point_mem (atlasT A S T hv hv') I K x hx y p) (y', 0) he0
      (slice_point_mem (atlasS A S hvS) (φ.intervalEmb I) K x hx y' p') hfg
    have lhs := (homology_comp_apply
      (evalChains (atlasT A S T hv hv').lab Finset.univ _
          (sliceChainAct (atlasT A S T hv hv') R I K)
          (obsCross (atlasT A S T hv hv') R uP I w v) ≫
        toPoint (sliceSupport (atlasT A S T hv hv') I K) (y, 0)
          (slice_point_mem (atlasT A S T hv hv') I K x hx y p))
      (HA.pairMap R _ _ (sliceIncl φ I) hfg)
      (GA.regDim (atlasT A S T hv hv') I +
        GA.dimE (atlasT A S T hv hv').lab (Finset.univ \ I)) c).symm.trans
      ((homology_congr evn.symm _ c).trans
        (homology_comp_apply (sliceTw φ hs R I K) _ _ c))
    refine inj (lhs.trans (key.trans ?_))
    have h3' : (HomologicalComplex.homologyMap (twisted φ hs R I I K)
          (GA.regDim (atlasT A S T hv hv') I +
            GA.dimE (atlasT A S T hv hv').lab (Finset.univ \ I))).hom
          ((HomologicalComplex.homologyMap (sliceChainMap (atlasT A S T hv hv') R I K)
            (GA.regDim (atlasT A S T hv hv') I +
              GA.dimE (atlasT A S T hv hv').lab (Finset.univ \ I))).hom c) =
        (HomologicalComplex.homologyMap
          (sliceChainMap (atlasS A S hvS) R (φ.intervalEmb I) K)
          (GA.regDim (atlasT A S T hv hv') I +
            GA.dimE (atlasT A S T hv hv').lab (Finset.univ \ I))).hom c' :=
      (homology_comp_apply _ _ _ c).symm.trans
        ((homology_congr (slice_natural φ hs R I K).symm _ c).trans
          (homology_comp_apply _ _ _ c))
    have hval : (zerothMap j' K).hom
          ((relVertexClass (atlasT A S T hv hv') R hP I K
              (GA.regDim (atlasT A S T hv hv') I +
                GA.dimE (atlasT A S T hv hv').lab (Finset.univ \ I)) hN).hom
            ((HomologicalComplex.homologyMap (sliceChainMap (atlasT A S T hv hv') R I K)
              (GA.regDim (atlasT A S T hv hv') I +
                GA.dimE (atlasT A S T hv hv').lab (Finset.univ \ I))).hom c)) =
        (zerothMap j K).hom
          ((relVertexClass (atlasS A S hvS) R hQ (φ.intervalEmb I) K
              (GA.regDim (atlasT A S T hv hv') I +
                GA.dimE (atlasT A S T hv hv').lab (Finset.univ \ I)) hN').hom
            ((HomologicalComplex.homologyMap
              (sliceChainMap (atlasS A S hvS) R (φ.intervalEmb I) K)
              (GA.regDim (atlasT A S T hv hv') I +
                GA.dimE (atlasT A S T hv hv').lab (Finset.univ \ I))).hom c')) := by
      rw [hj' K, ← h3', ← relVertex_natural φ hs R hP hQ I K _ hN hN']
      rfl
    have cross := ImplicitAtlas.Full.HA.Impl.LocalCross.pointCross_natural (R := R) uP.leibniz
      y (0 : GA.E (atlasT A S T hv hv').lab (Finset.univ \ I)) y'
      (0 : GA.E (atlasS A S hvS).lab (Finset.univ \ φ.intervalEmb I)) (regMap φ I)
      (obsMapC (finC φ I)) hmY (obsMapC_mapsTo (finC φ I)) hfg
      (GA.regDim (atlasT A S T hv hv') I)
      (GA.dimE (atlasT A S T hv hv').lab (Finset.univ \ I))
      ((eqToHom (GA.chartLine_of_not_bd (atlasT A S T hv hv') I y hy R)).hom
        (restrictFrames (A.restrict (↑T : Set ι) hv) (↑(sub S T) : Set ↥(↑T : Set ι)) hv' R O
          (restrictFrames A (↑T : Set ι) hv R O e) I x y p
          ((valueAt O (atlasT A S T hv hv').boundary K x hx).hom
            ((zerothMap j' K).hom
              ((relVertexClass (atlasT A S T hv hv') R hP I K
                  (GA.regDim (atlasT A S T hv hv') I +
                    GA.dimE (atlasT A S T hv hv').lab (Finset.univ \ I)) hN).hom
                ((HomologicalComplex.homologyMap
                  (sliceChainMap (atlasT A S T hv hv') R I K)
                  (GA.regDim (atlasT A S T hv hv') I +
                    GA.dimE (atlasT A S T hv hv').lab (Finset.univ \ I))).hom c)))) w)) v
    refine Eq.trans ?_ cross.symm
    have fr := fwd_frames A S T hST hv hvS hv' R O e I x y p p' hy hy'
      ((valueAt O (atlasT A S T hv hv').boundary K x hx).hom
        ((zerothMap j' K).hom
          ((relVertexClass (atlasT A S T hv hv') R hP I K
              (GA.regDim (atlasT A S T hv hv') I +
                GA.dimE (atlasT A S T hv hv').lab (Finset.univ \ I)) hN).hom
            ((HomologicalComplex.homologyMap
              (sliceChainMap (atlasT A S T hv hv') R I K)
              (GA.regDim (atlasT A S T hv hv') I +
                GA.dimE (atlasT A S T hv hv').lab (Finset.univ \ I))).hom c)))) w hmY
    have hvq : v'' = HA.pointMap R
        (0 : GA.E (atlasT A S T hv hv').lab (Finset.univ \ I))
        (0 : GA.E (atlasS A S hvS).lab (Finset.univ \ φ.intervalEmb I))
        (GA.dimE (atlasT A S T hv hv').lab (Finset.univ \ I)) (obsMapC (finC φ I))
        (obsMapC_mapsTo (finC φ I)) v :=
      eq_of_heq ((castL_heq _ hl _).trans (obsLineIso_heq (finC φ I) R v))
    refine congrArg₂ (fun a b => HA.pointCross R uP.leibniz y'
      (0 : GA.E (atlasS A S hvS).lab (Finset.univ \ φ.intervalEmb I))
      (GA.regDim (atlasT A S T hv hv') I)
      (GA.dimE (atlasT A S T hv hv').lab (Finset.univ \ I)) (a ⊗ₜ[R] b)) ?_ hvq
    refine eq_of_heq ((castL_heq _ hk _).trans (HEq.trans ?_ fr))
    refine heq_of_eq (congrArg (fun s => (eqToHom (GA.chartLine_of_not_bd (atlasS A S hvS)
      (φ.intervalEmb I) y' hy' R)).hom (restrictFrames A (↑S : Set ι) hvS R O e
        (φ.intervalEmb I) x y' p' s w')) ?_)
    exact congrArg (fun m => (valueAt O (atlasS A S hvS).boundary K x hx).hom m) hval.symm

end Concrete

end ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex
end
