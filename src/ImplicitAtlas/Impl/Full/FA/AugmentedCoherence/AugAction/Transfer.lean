import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugAction.Act
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugAction.Value
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugAction.Coeff
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.OddOmega.LineGerm
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Orientation.Pinned

/-!
Naturality of the local functionals (4.3.1) of a top closed stratum under the action (Pardon,
arXiv:1309.2370v6, Definition 7.2.6 and Lemma 4.3.2): a local description at a point of the
translated stratum gives the local description at the original point.
-/

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugAction

open CategoryTheory TopologicalSpace Topology
open scoped TensorProduct
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Full.GA.UniversalIdent
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex
open ImplicitAtlas.Full.FA.ResolutionPullback
open ImplicitAtlas.Full.FA.ResolutionPullback.Orient (LineIso)
open ImplicitAtlas.Full.FA.AugmentedCoherence.OddOmega (actHomeo liftEquiv)

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

theorem eqToHom_inj {A B : ModuleCat.{0} ℤ} (e : A = B) : Function.Injective (eqToHom e).hom := by
  subst e
  exact fun _ _ h => h

theorem eqToHom_cancel' {A B : ModuleCat.{0} ℤ} (e : A = B) (a : B) :
    (eqToHom e).hom ((eqToHom e.symm).hom a) = a := by
  subst e
  rfl

theorem pointMap_chain {U V W T : Type} [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace W] [TopologicalSpace T] (u : U) (v : V) (w : W) (t : T) {n1 n2 n3 : ℕ}
    (h12 : n1 = n2) (h23 : n2 = n3) (f1 : C(U, V)) (f2 : C(V, W)) (f3 : C(W, T)) (F : C(U, T))
    (hF : ∀ z, f3 (f2 (f1 z)) = F z) (h1 : Set.MapsTo f1 {u}ᶜ {v}ᶜ)
    (h2 : Set.MapsTo f2 {v}ᶜ {w}ᶜ) (h3 : Set.MapsTo f3 {w}ᶜ {t}ᶜ)
    (hF' : Set.MapsTo F {u}ᶜ {t}ᶜ) (a : HA.pointH ℤ u n1) :
    HEq (HA.pointMap ℤ w t n3 f3 h3 (castL w h23 (HA.pointMap ℤ v w n2 f2 h2
        (castL v h12 (HA.pointMap ℤ u v n1 f1 h1 a)))))
      (HA.pointMap ℤ u t n1 F hF' a) := by
  subst h12 h23
  have e : F = f3.comp (f2.comp f1) := ContinuousMap.ext fun z => (hF z).symm
  subst e
  apply heq_of_eq
  change HA.pointMap ℤ w t n1 f3 h3 (HA.pointMap ℤ v w n1 f2 h2
    (HA.pointMap ℤ u v n1 f1 h1 a)) = _
  rw [HA.Impl.LocalCross.pointMap_comp, HA.Impl.LocalCross.pointMap_comp]

/-! ### Lines of the regular loci -/

section Lines

variable {X X' ι κ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace X'] [CompactSpace X'] [T2Space X'] [DecidableEq ι] [DecidableEq κ] {d d' : ℤ}
  (A : GA.Atlas X κ d) (A' : GA.Atlas X' ι d') {I : Finset κ} {J : Finset ι}

theorem intPart_injective (y : A.Regular I) (hy : y.val ∉ A.charts.bd I) :
    Function.Injective (FA.intPart y hy) :=
  eqToHom_inj _

theorem bdPart_injective (y : A.Regular I) (hy : y.val ∈ A.charts.bd I) :
    Function.Injective (FA.bdPart y hy) :=
  eqToHom_inj _

theorem intPart_interiorLineMap {y : A.Regular I} {y' : A'.Regular J}
    (χ : C(A.Regular I, A'.Regular J)) (hχ : Set.MapsTo χ {y}ᶜ {y'}ᶜ)
    (hb : y.val ∉ A.charts.bd I) (hb' : y'.val ∉ A'.charts.bd J)
    (hn : GA.regDim A I = GA.regDim A' J) (v : GA.chartLine A I y ℤ) :
    FA.intPart y' hb' ((interiorLineMap A A' χ hχ hb hb' hn).hom v) =
      castL y' hn (HA.pointMap ℤ y y' (GA.regDim A I) χ hχ (FA.intPart y hb v)) := by
  apply eq_of_heq
  refine HEq.trans ?_ (castL_heq y' hn _).symm
  unfold FA.intPart interiorLineMap
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  refine (heq_eqToHom _ _).trans ((heq_eqToHom _ _).trans ((heq_eqToHom _ _).trans ?_))
  rfl

theorem bdPart_boundaryLineMap {y : A.Regular I} {y' : A'.Regular J}
    (χ : C(GA.BoundaryRegular A I, GA.BoundaryRegular A' J))
    (hb : y.val ∈ A.charts.bd I) (hb' : y'.val ∈ A'.charts.bd J)
    (hχ : Set.MapsTo χ {(⟨y, hb⟩ : GA.BoundaryRegular A I)}ᶜ
      {(⟨y', hb'⟩ : GA.BoundaryRegular A' J)}ᶜ)
    (hn : GA.regDim A I = GA.regDim A' J) (v : GA.chartLine A I y ℤ) :
    FA.bdPart y' hb' ((boundaryLineMap A A' χ hb hb' hχ hn).hom v) =
      castL (⟨y', hb'⟩ : GA.BoundaryRegular A' J) (congrArg (fun n => n - 1) hn)
        (HA.pointMap ℤ (⟨y, hb⟩ : GA.BoundaryRegular A I) ⟨y', hb'⟩ (GA.regDim A I - 1) χ hχ
          (FA.bdPart y hb v)) := by
  apply eq_of_heq
  refine HEq.trans ?_ (castL_heq _ _ _).symm
  unfold FA.bdPart boundaryLineMap
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  refine (heq_eqToHom _ _).trans ((heq_eqToHom _ _).trans ((heq_eqToHom _ _).trans ?_))
  rfl

variable {A A'}

theorem line_injective (L : LineIso A I A' J) (y : A.Regular I) :
    Function.Injective (L.line y) := by
  intro a b h
  by_cases hy : y.val ∈ A.charts.bd I
  · have hy' := (L.bd y).1 hy
    have ha := L.line_bd y hy hy' a
    have hb := L.line_bd y hy hy' b
    rw [h] at ha
    refine bdPart_injective A y hy ?_
    exact Orient.pointMap_homeo_inj L.beta _ _
      (Subtype.ext (L.beta_val ⟨y, hy⟩)) _ (eq_of_heq (ha.symm.trans hb))
  · have hy' : (L.chi y).val ∉ A'.charts.bd J := fun h' => hy ((L.bd y).2 h')
    have ha := L.line_int y hy hy' a
    have hb := L.line_int y hy hy' b
    rw [h] at ha
    refine intPart_injective A y hy ?_
    exact Orient.pointMap_homeo_inj L.chi y (L.chi y) rfl _ (eq_of_heq (ha.symm.trans hb))

theorem line_eq_of_germPush (L : LineIso A I A' J) (y : A.Regular I)
    (v : GA.chartLine A I y ℤ) (v' : GA.chartLine A' J (L.chi y) ℤ)
    (H : GermPush (A₁ := A) (A₂ := A') ⟨L.chi, L.chi.continuous⟩ y v v') : v' = L.line y v := by
  refine OddOmega.germPush_unique (A₁ := A) (A₂ := A') ⟨L.chi, L.chi.continuous⟩
    L.chi.injective y (fun N hN => ?_) v v' (L.line y v) H (OddOmega.lineIso_germPush L y v)
  obtain ⟨z, hz, hzb⟩ := OddOmega.interior_dense A I y N hN
  exact ⟨z, hz, hzb, fun h => hzb ((L.bd z).2 h)⟩

section Chain

variable {X1 X2 κ1 κ2 : Type} [TopologicalSpace X1] [CompactSpace X1] [T2Space X1]
  [TopologicalSpace X2] [CompactSpace X2] [T2Space X2] [DecidableEq κ1] [DecidableEq κ2]
  {d1 d2 : ℤ} {P : GA.Atlas X1 κ1 d1} {Q : GA.Atlas X2 κ2 d2} {S : Finset κ1} {T : Finset κ2}

theorem line_chain_int (L : LineIso A I A' J) (y : P.Regular S) (y' : Q.Regular T)
    (f : C(Q.Regular T, P.Regular S)) (hf : Set.MapsTo f {y'}ᶜ {y}ᶜ)
    (χ1 : C(P.Regular S, A.Regular I)) (χ' : C(Q.Regular T, A'.Regular J)) (y1 : A.Regular I)
    (hsq : ∀ z, L.chi (χ1 (f z)) = χ' z)
    (hχ1m : Set.MapsTo χ1 {y}ᶜ {y1}ᶜ) (hχ'm : Set.MapsTo χ' {y'}ᶜ {L.chi y1}ᶜ)
    (hy : y.val ∉ P.charts.bd S) (hy' : y'.val ∉ Q.charts.bd T)
    (hb1 : y1.val ∉ A.charts.bd I) (hb1' : (L.chi y1).val ∉ A'.charts.bd J)
    (hm : GA.regDim Q T = GA.regDim P S) (hn1 : GA.regDim P S = GA.regDim A I)
    (hn' : GA.regDim Q T = GA.regDim A' J)
    (cz : GA.chartLine P S y ℤ) (cz' : GA.chartLine Q T y' ℤ)
    (hcz : FA.intPart y hy cz = HA.pointMap ℤ y' y (GA.regDim P S) f hf
      (castL y' hm (FA.intPart y' hy' cz'))) :
    L.line y1 ((interiorLineMap P A χ1 hχ1m hy hb1 hn1).hom cz) =
      (interiorLineMap Q A' χ' hχ'm hy' hb1' hn').hom cz' := by
  apply intPart_injective A' (L.chi y1) hb1'
  apply eq_of_heq
  refine (L.line_int y1 hb1 hb1' _).trans ?_
  rw [intPart_interiorLineMap, intPart_interiorLineMap]
  refine HEq.trans ?_ (castL_heq _ _ _).symm
  rw [hcz, ← castL_pointMap (R := ℤ) y' y hm f hf]
  exact pointMap_chain y' y y1 (L.chi y1) hm hn1 f χ1 ⟨L.chi, L.chi.continuous⟩ χ' hsq hf hχ1m
    (TransportOrient.mapsTo_homeo L.chi _ _ rfl) hχ'm (FA.intPart y' hy' cz')

theorem line_chain_bd (L : LineIso A I A' J) (y : GA.BoundaryRegular P S)
    (y' : GA.BoundaryRegular Q T)
    (f : C(GA.BoundaryRegular Q T, GA.BoundaryRegular P S)) (hf : Set.MapsTo f {y'}ᶜ {y}ᶜ)
    (χ1 : C(GA.BoundaryRegular P S, GA.BoundaryRegular A I))
    (χ' : C(GA.BoundaryRegular Q T, GA.BoundaryRegular A' J)) (y1 : A.Regular I)
    (hsq : ∀ z, L.beta (χ1 (f z)) = χ' z)
    (hb1 : y1.val ∈ A.charts.bd I) (hb1' : (L.chi y1).val ∈ A'.charts.bd J)
    (hχ1m : Set.MapsTo χ1 {y}ᶜ {(⟨y1, hb1⟩ : GA.BoundaryRegular A I)}ᶜ)
    (hχ'm : Set.MapsTo χ' {y'}ᶜ {(⟨L.chi y1, hb1'⟩ : GA.BoundaryRegular A' J)}ᶜ)
    (hm : GA.regDim Q T = GA.regDim P S) (hn1 : GA.regDim P S = GA.regDim A I)
    (hn' : GA.regDim Q T = GA.regDim A' J)
    (cz : GA.chartLine P S y.val ℤ) (cz' : GA.chartLine Q T y'.val ℤ)
    (hcz : FA.bdPart y.val y.property cz = HA.pointMap ℤ y' y (GA.regDim P S - 1) f hf
      (castL y' (congrArg (fun n => n - 1) hm) (FA.bdPart y'.val y'.property cz'))) :
    L.line y1 ((boundaryLineMap P A χ1 (y := y.val) y.property hb1 hχ1m hn1).hom cz) =
      (boundaryLineMap Q A' χ' (y := y'.val) y'.property hb1' hχ'm hn').hom cz' := by
  apply bdPart_injective A' (L.chi y1) hb1'
  apply eq_of_heq
  refine (L.line_bd y1 hb1 hb1' _).trans ?_
  rw [bdPart_boundaryLineMap, bdPart_boundaryLineMap]
  refine HEq.trans ?_ (castL_heq _ _ _).symm
  rw [hcz, ← castL_pointMap (R := ℤ) y' y (congrArg (fun n => n - 1) hm) f hf]
  exact pointMap_chain (T := GA.BoundaryRegular A' J) y' y (⟨y1, hb1⟩ : GA.BoundaryRegular A I)
    (⟨L.chi y1, hb1'⟩ : GA.BoundaryRegular A' J) (congrArg (fun n => n - 1) hm)
    (congrArg (fun n => n - 1) hn1) f χ1 ⟨L.beta, L.beta.continuous⟩ χ' hsq hf hχ1m
    (TransportOrient.mapsTo_homeo L.beta _ _ (Subtype.ext (L.beta_val ⟨y1, hb1⟩))) hχ'm
    (FA.bdPart y'.val y'.property cz')

theorem smul_transport {R : Type} [CommRing R] {U V : Type} [TopologicalSpace U]
    [TopologicalSpace V] (u : U) (v : V) {n n' : ℕ} (h : n' = n) (f : C(U, V)) (g : C(V, U))
    (gf : ∀ z, g (f z) = z) (hf : Set.MapsTo f {u}ᶜ {v}ᶜ) (hg : Set.MapsTo g {v}ᶜ {u}ᶜ)
    (c : HA.pointH R u n) (r : R) (c' : HA.pointH R v n')
    (hcr : castL v h.symm (HA.pointMap R u v n f hf c) = r • c') :
    c = r • HA.pointMap R v u n g hg (castL v h c') := by
  subst h
  have e : HA.pointMap R u v n' f hf c = r • c' := hcr
  have e2 : castL v (rfl : n' = n') c' = c' := rfl
  rw [e2, ← map_smul, ← e]
  exact (pointMap_cancel u v n' f g gf hf hg c).symm

end Chain

end Lines

theorem footBase {ι X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [DecidableEq ι]
    {d : ℤ} (B : GA.Atlas X ι d) {I0 J : Finset ι} (h0 : I0 = ∅) (z : B.charts.space I0) (x : X)
    (hz : HEq z (B.base x)) (y : B.charts.space J) (H : GA.Foot B.transitions I0 J y z) :
    GA.Foot B.transitions ∅ J y (B.base x) := by
  subst h0
  obtain rfl := eq_of_heq hz
  exact H

/-! ### Obstruction spaces -/

section Obs

variable {κ1 κ2 : Type} [DecidableEq κ1] [DecidableEq κ2] (L : GA.Labels.{0, 0} κ1)
  (M : GA.Labels.{0, 0} κ2) (r : κ1 → κ2) (hr : Function.Injective r)
  (h : ∀ a, labelAt M (r a) = labelAt L a)

def epsIncl (a : κ1) : L.E a ≃L[ℝ] M.E (r a) :=
  Classical.choose (Classical.choose_spec
    (TransportOrient.label_transport (labelAt L a) (labelAt M (r a)) (h a).symm))

theorem epsIncl_heq (a : κ1) (v : L.E a) : HEq (epsIncl L M r h a v) v :=
  (Classical.choose_spec (Classical.choose_spec
    (TransportOrient.label_transport (labelAt L a) (labelAt M (r a)) (h a).symm))).2.1 v

def inclEquiv (I : Finset κ1) : ↥I ≃ ↥(I.image r) :=
  Equiv.ofBijective (fun a => ⟨r a.1, Finset.mem_image_of_mem r a.2⟩)
    ⟨fun a b hab => Subtype.ext (hr (congrArg Subtype.val hab)), fun b => by
      obtain ⟨a, ha, hab⟩ := Finset.mem_image.1 b.2
      exact ⟨⟨a, ha⟩, Subtype.ext hab⟩⟩

/-- The identification of obstruction spaces along an injection of index sets. -/
def obsIncl (I : Finset κ1) : C(GA.E L I, GA.E M (I.image r)) where
  toFun v := Homeomorph.piCongrLeft (Y := fun b : ↥(I.image r) => M.E b.1) (inclEquiv r hr I)
    (fun a => epsIncl L M r h a.1 (v a))
  continuous_toFun :=
    (Homeomorph.piCongrLeft (Y := fun b : ↥(I.image r) => M.E b.1)
      (inclEquiv r hr I)).continuous.comp
      (continuous_pi fun a => (epsIncl L M r h a.1).continuous.comp (continuous_apply a))

theorem obsIncl_apply (I : Finset κ1) (v : GA.E L I) (a : ↥I) :
    obsIncl L M r hr h I v (inclEquiv r hr I a) = epsIncl L M r h a.1 (v a) :=
  Equiv.piCongrLeft_apply_apply (fun b : ↥(I.image r) => M.E b.1) (inclEquiv r hr I)
    (fun a => epsIncl L M r h a.1 (v a)) a

theorem obsIncl_heq (I : Finset κ1) (v : GA.E L I) (a : ↥I) (ha : r a.1 ∈ I.image r) :
    HEq (obsIncl L M r hr h I v ⟨r a.1, ha⟩) (v a) := by
  show HEq (obsIncl L M r hr h I v (inclEquiv r hr I a)) (v a)
  rw [obsIncl_apply]
  exact epsIncl_heq L M r h a.1 (v a)

theorem obsIncl_mapsTo (I : Finset κ1) : Set.MapsTo (obsIncl L M r hr h I) {0}ᶜ {0}ᶜ := by
  intro v hv h0
  refine hv (show v = 0 from funext fun a => ?_)
  have e := congrFun (Set.mem_singleton_iff.1 h0) (inclEquiv r hr I a)
  rw [obsIncl_apply] at e
  exact (epsIncl L M r h a.1).map_eq_zero_iff.1 e

end Obs

theorem obsLineMap_apply {ι κ : Type} {L : GA.Labels.{0, 0} ι} {M : GA.Labels.{0, 0} κ}
    {I : Finset ι} {J : Finset κ} (φ : C(GA.E L I, GA.E M J)) (hφ : Set.MapsTo φ {0}ᶜ {0}ᶜ)
    (hd : GA.dimE L I = GA.dimE M J) (a : GA.ObsLine L I ℤ) :
    (obsLineMap φ hφ hd).hom a = castL (0 : GA.E M J) hd
      (HA.pointMap ℤ (0 : GA.E L I) (0 : GA.E M J) (GA.dimE L I) φ hφ a) := by
  apply eq_of_heq
  refine HEq.trans ?_ (castL_heq _ _ _).symm
  unfold obsLineMap
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  exact heq_eqToHom _ _

theorem obs_transfer {κ1 κ2 κ3 κ4 : Type} [DecidableEq κ1] [DecidableEq κ2] [DecidableEq κ3]
    [DecidableEq κ4] {L : GA.Labels.{0, 0} κ1} {M : GA.Labels.{0, 0} κ2}
    {N : GA.Labels.{0, 0} κ3} {N' : GA.Labels.{0, 0} κ4} {I : Finset κ1} {K : Finset κ2}
    {I1 : Finset κ3} {K' : Finset κ4} (ψ : FinIso L I M K) (R : Type) [CommRing R]
    (φ1 : C(GA.E L I, GA.E N I1)) (hφ1 : Set.MapsTo φ1 {0}ᶜ {0}ᶜ)
    (hd1 : GA.dimE L I = GA.dimE N I1) (φ' : C(GA.E M K, GA.E N' K'))
    (hφ' : Set.MapsTo φ' {0}ᶜ {0}ᶜ) (hd' : GA.dimE M K = GA.dimE N' K')
    (Φ1 : C(GA.E N I1, GA.E N' K')) (hsq : ∀ v, φ' (AugmentedFlow.obsEq ψ v) = Φ1 (φ1 v))
    (wz' : GA.ObsLine M K ℤ) (w : GA.ObsLine L I R)
    (hcw : GA.IsCoeffClass R {0}ᶜ (GA.dimE M K) wz' ((obsLineIso ψ R).hom w)) :
    ∃ wz : GA.ObsLine L I ℤ, GA.IsCoeffClass R {0}ᶜ (GA.dimE L I) wz w ∧
      PushesTo Φ1 0 0 (n := GA.dimE N I1) (m := GA.dimE N' K')
        ((obsLineMap φ1 hφ1 hd1).hom wz) ((obsLineMap φ' hφ' hd').hom wz') := by
  let g : C(GA.E M K, GA.E L I) :=
    ⟨(AugmentedFlow.obsEq ψ).symm, (AugmentedFlow.obsEq ψ).symm.continuous⟩
  have hg : Set.MapsTo g {0}ᶜ {0}ᶜ := fun v hv h =>
    hv ((AugmentedFlow.obsEq ψ).symm.map_eq_zero_iff.1 h)
  have hdψ : GA.dimE L I = GA.dimE M K := dimE_eq ψ
  refine ⟨HA.pointMap ℤ (0 : GA.E M K) (0 : GA.E L I) (GA.dimE L I) g hg
    (castL (0 : GA.E M K) hdψ.symm wz'), ?_, ?_⟩
  · have hw : (obsLineIso ψ R).hom w = castL (0 : GA.E M K) hdψ
        (HA.pointMap R (0 : GA.E L I) (0 : GA.E M K) (GA.dimE L I) (obsMapC ψ)
          (obsMapC_mapsTo ψ) w) :=
      obsLineIso_castL ψ R (GA.dimE L I) rfl hdψ.symm w
    rw [hw] at hcw
    have h2 := isCoeffClass_pointMap (R := R) (0 : GA.E M K) (0 : GA.E L I) (GA.dimE L I) g hg
      _ _ (isCoeffClass_castL (0 : GA.E M K) hdψ.symm _ _ hcw)
    rw [castL_trans] at h2
    have h3 : HA.pointMap R (0 : GA.E M K) (0 : GA.E L I) (GA.dimE L I) g hg
        (castL (0 : GA.E M K) (hdψ.trans hdψ.symm)
          (HA.pointMap R (0 : GA.E L I) (0 : GA.E M K) (GA.dimE L I) (obsMapC ψ)
            (obsMapC_mapsTo ψ) w)) = w :=
      pointMap_cancel (0 : GA.E L I) (0 : GA.E M K) (GA.dimE L I) (obsMapC ψ) g
        (fun z => (AugmentedFlow.obsEq ψ).symm_apply_apply z) (obsMapC_mapsTo ψ) hg w
    rw [h3] at h2
    exact h2
  · intro h
    rw [obsLineMap_apply, obsLineMap_apply]
    refine HEq.trans ?_ (castL_heq _ _ _).symm
    rw [← castL_pointMap (0 : GA.E M K) (0 : GA.E L I) hdψ.symm g hg wz']
    exact pointMap_chain _ _ _ _ hdψ.symm hd1 g φ1 Φ1 φ'
      (fun z => by
        rw [← hsq]
        exact congrArg φ' ((AugmentedFlow.obsEq ψ).apply_symm_apply z)) hg hφ1 h hφ' wz'

/-! ### The top closed strata -/

section Top

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
  {F : EquivariantFlowCategoryDiagram Z P H} (Atl : EquivariantCornerAtlas F)
  {subB : CornerAtlas F.toFlowCategoryDiagram} [∀ t, Finite (subB.index t)]
  (inc : ∀ (t : FlowTriple P) (u : F.X.Strata t),
    cornerIndex F.toFlowCategoryDiagram subB.index t u →
      cornerIndex F.toFlowCategoryDiagram Atl.index t u)
  (hc : ∀ (t : FlowTriple P) (u : F.X.Strata t)
    (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t u)),
    (subB.atlas t u).atlas.charts.space I ≃ₜ
      (Atl.atlas t u).atlas.charts.space (I.image (inc t u)))
  (hR : ∀ (t : FlowTriple P) (s : F.X.Strata t),
    IsRestriction (subB.atlas t s).atlas.toPre (Atl.atlas t s).atlas.toPre (inc t s)
      (fun x y => x = y) (hc t s))
  (hL : ∀ (t : FlowTriple P) (s : F.X.Strata t)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s))
      (y : (subB.atlas t s).atlas.charts.space I),
      ((subB.atlas t s).chartLevel I y).1 = ((Atl.atlas t s).chartLevel _ (hc t s I y)).1)
  {R : Type} [CommRing R] (data : AugmentationData subB R)

/-- The embeddings of the charts of a top closed stratum into those of the large atlas. -/
abbrev mTop (t : FlowTriple P) (s : F.X.Strata t)
    (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s)) :
    C((closedA data t (le_refl s)).charts.space I,
      (Atl.atlas t s).atlas.charts.space (I.image (inc t s))) :=
  ⟨fun y => hc t s I y.val, (hc t s I).continuous.comp continuous_subtype_val⟩

variable (g : H) (t : FlowTriple P) (s : F.X.Strata t)

/-- The values of the fibre maps `θ` at `x` are computed by all charts (Def. 7.2.6). -/
def ThetaValue (O0 : GA.OrientationSystem (CornerSpace F.toFlowCategoryDiagram t s) ℤ)
    (e0 : GA.OrientationIdentification (Atl.atlas t s).atlas ℤ O0)
    (O1 : GA.OrientationSystem (CornerSpace F.toFlowCategoryDiagram (F.gen.triple g t)
      (F.strataAct g s)) ℤ)
    (e1 : GA.OrientationIdentification
      (Atl.atlas (F.gen.triple g t) (F.strataAct g s)).atlas ℤ O1)
    (x : CornerSpace F.toFlowCategoryDiagram t s)
    (θ : O0.fiber x ≃ₗ[ℤ] O1.fiber (actHomeo Atl g t s x)) : Prop :=
  ∀ (I1 : Finset (cornerIndex F.toFlowCategoryDiagram Atl.index t s))
    (y : (Atl.atlas t s).atlas.Regular I1)
    (hf : GA.Foot (Atl.atlas t s).atlas.transitions ∅ I1 y.val ((Atl.atlas t s).atlas.base x))
    (I' : Finset (cornerIndex F.toFlowCategoryDiagram Atl.index (F.gen.triple g t)
      (F.strataAct g s)))
    (_ : HEq I' (I1.image (Atl.lift g t s)))
    (f : C((Atl.atlas t s).atlas.Regular I1,
      (Atl.atlas (F.gen.triple g t) (F.strataAct g s)).atlas.Regular I'))
    (_ : Function.Injective f) (_ : ∀ y'', HEq (f y'').val (Atl.chartAct g t s I1 y''.val))
    (hf' : GA.Foot (Atl.atlas (F.gen.triple g t) (F.strataAct g s)).atlas.transitions ∅ I'
      (f y).val ((Atl.atlas (F.gen.triple g t) (F.strataAct g s)).atlas.base
        (actHomeo Atl g t s x)))
    (ψ : C(GA.E (Atl.atlas t s).atlas.lab I1,
      GA.E (Atl.atlas (F.gen.triple g t) (F.strataAct g s)).atlas.lab I'))
    (_ : Function.Injective ψ) (_ : ψ 0 = 0)
    (_ : ∀ (e : GA.E (Atl.atlas t s).atlas.lab I1) (a : ↥I1) (b : ↥I'),
      HEq b.val (Atl.lift g t s a.val) → HEq (ψ e b) (e a))
    (v : O0.fiber x) (w : GA.ObsLine (Atl.atlas t s).atlas.lab I1 ℤ)
    (w' : GA.ObsLine (Atl.atlas (F.gen.triple g t) (F.strataAct g s)).atlas.lab I' ℤ)
    (_ : PushesTo ψ 0 0 (n := GA.dimE (Atl.atlas t s).atlas.lab I1)
      (m := GA.dimE (Atl.atlas (F.gen.triple g t) (F.strataAct g s)).atlas.lab I') w w'),
    GermPush f y (e0 I1 x y hf v w)
      (e1 I' (actHomeo Atl g t s x) (f y) hf' (θ v) w')

variable (φ : ChartActFamily data g t) (hφ : IsChartAct Atl inc hc data g t φ)
  (O0 : GA.OrientationSystem (CornerSpace F.toFlowCategoryDiagram t s) ℤ)
  (e0 : GA.OrientationIdentification (Atl.atlas t s).atlas ℤ O0)
  (O1 : GA.OrientationSystem (CornerSpace F.toFlowCategoryDiagram (F.gen.triple g t)
    (F.strataAct g s)) ℤ)
  (e1 : GA.OrientationIdentification
    (Atl.atlas (F.gen.triple g t) (F.strataAct g s)).atlas ℤ O1)
  (x : ↥(closedStratum (subB.atlas t s).baseStrata ⟨s, le_refl s⟩))
  (θ : O0.fiber x.val ≃ₗ[ℤ] O1.fiber (actHomeo Atl g t s x.val))
  (hθ : ThetaValue Atl g t s O0 e0 O1 e1 x.val θ)
  (sx : R ⊗[ℤ] ↥(O0.fiber x.val))

include hR hθ in
theorem int_transfer (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s))
    (y : (closedA data t (le_refl s)).Regular I)
    (hy : y.val ∉ (closedA data t (le_refl s)).charts.bd I)
    (p : GA.Foot (closedA data t (le_refl s)).transitions ∅ I y.val
      ((closedA data t (le_refl s)).base x))
    (hy' : (regMap (topIso Atl inc hc hR hL data g t s φ hφ) I y).val ∉
      (closedA data (F.gen.triple g t) (F.strataAct_mono g (le_refl s))).charts.bd
        (emb (topIso Atl inc hc hR hL data g t s φ hφ) I))
    (w : GA.ObsLine (closedA data t (le_refl s)).lab I R)
    (c : GA.interiorLine (closedA data t (le_refl s)) I y R)
    (Hv : IntValue data (F.strataAct g s)
      (Atl.atlas (F.gen.triple g t) (F.strataAct g s)).atlas O1 e1
      (inc (F.gen.triple g t) (F.strataAct g s))
      (mTop Atl inc hc data (F.gen.triple g t) (F.strataAct g s))
      ((topIso Atl inc hc hR hL data g t s φ hφ).σ x)
      (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R) θ sx)
      (emb (topIso Atl inc hc hR hL data g t s φ hφ) I)
      (regMap (topIso Atl inc hc hR hL data g t s φ hφ) I y) hy'
      ((obsLineIso (finI (topIso Atl inc hc hR hL data g t s φ hφ) I) R).hom w)
      (castL (regMap (topIso Atl inc hc hR hL data g t s φ hφ) I y)
        (regDim_emb (topIso Atl inc hc hR hL data g t s φ hφ) I).symm
        (HA.pointMap R y (regMap (topIso Atl inc hc hR hL data g t s φ hφ) I y)
          (GA.regDim (closedA data t (le_refl s)) I)
          (regMap (topIso Atl inc hc hR hL data g t s φ hφ) I)
          (regMap_mapsTo (topIso Atl inc hc hR hL data g t s φ hφ) I y) c))) :
    IntValue data s (Atl.atlas t s).atlas O0 e0 (inc t s) (mTop Atl inc hc data t s) x sx I y hy
      w c := by
  obtain ⟨g', r, hsx, y1', hy1'v, hf', hy1'bd, φ', hφ'v, hφ'm, hd', χ', hχ'v, hχ'm, hn', wz',
    cz', cR', heq, hcw, hcc, hcr⟩ := Hv
  let I1 := I.image (inc t s)
  have hK' : (emb (topIso Atl inc hc hR hL data g t s φ hφ) I).image
      (inc (F.gen.triple g t) (F.strataAct g s)) = I1.image (liftEquiv Atl g t s) :=
    (img_eq Atl inc g t s (topIso Atl inc hc hR hL data g t s φ hφ).idx (hφ.idx s s le_rfl) I
      _ (memEmb (topIso Atl inc hc hR hL data g t s φ hφ) I)).symm
  have hm : ∀ a, a ∈ I1 ↔ liftEquiv Atl g t s a ∈
      (emb (topIso Atl inc hc hR hL data g t s φ hφ) I).image
        (inc (F.gen.triple g t) (F.strataAct g s)) := fun a => by
    rw [hK']
    exact (Function.Injective.mem_finset_image (liftEquiv Atl g t s).injective).symm
  let y1 : (Atl.atlas t s).atlas.Regular I1 :=
    ⟨hc t s I y.val.val, ((hR t s).2.2.2.2.2.1 I y.val.val).1 y.property⟩
  let χ1 : C((closedA data t (le_refl s)).Regular I, (Atl.atlas t s).atlas.Regular I1) :=
    ⟨fun z => ⟨hc t s I z.val.val, ((hR t s).2.2.2.2.2.1 I z.val.val).1 z.property⟩,
      Continuous.subtype_mk
        ((hc t s I).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)) _⟩
  have hχ1 : Function.Injective χ1 := fun a b h =>
    Subtype.ext (Subtype.ext ((hc t s I).injective (congrArg Subtype.val h)))
  let L := LineIso.ofRestriction (OddOmega.isRestriction Atl g t s)
    (OddOmega.stratumDim_act Atl g t s) I1 _ hK'
  have hchi : ∀ z, HEq (L.chi z).val (Atl.chartAct g t s I1 z.val) := fun z =>
    LineIso.ofRestriction_chi (OddOmega.isRestriction Atl g t s)
      (OddOmega.stratumDim_act Atl g t s) I1 _ hK' z
  have hsq : ∀ z : (closedA data (F.gen.triple g t) (F.strataAct_mono g (le_refl s))).Regular
        (emb (topIso Atl inc hc hR hL data g t s φ hφ) I),
      (L.chi (χ1 (regInv (topIso Atl inc hc hR hL data g t s φ hφ) I z))).val =
        hc (F.gen.triple g t) (F.strataAct g s) _ z.val.val := by
    intro z
    apply eq_of_heq
    refine (hchi _).trans ?_
    have h1 := hφ.chart s s le_rfl I _ (memEmb (topIso Atl inc hc hR hL data g t s φ hφ) I)
      (regInv (topIso Atl inc hc hR hL data g t s φ hφ) I z).val
    have h2 : (φ s s le_rfl).chart I (emb (topIso Atl inc hc hR hL data g t s φ hφ) I)
        (memEmb (topIso Atl inc hc hR hL data g t s φ hφ) I)
        (regInv (topIso Atl inc hc hR hL data g t s φ hφ) I z).val = z.val :=
      (topIso Atl inc hc hR hL data g t s φ hφ).chart_inv I _
        (memEmb (topIso Atl inc hc hR hL data g t s φ hφ) I) z.val
    rw [h2] at h1
    exact h1.symm
  have hy1' : y1' = L.chi y1 := by
    apply Subtype.ext
    rw [hy1'v]
    have e := hsq (regMap (topIso Atl inc hc hR hL data g t s φ hφ) I y)
    rw [regInv_regMap] at e
    exact e.symm
  subst hy1'
  have hbdA : ∀ z : (closedA data t (le_refl s)).charts.space I,
      z ∈ (closedA data t (le_refl s)).charts.bd I ↔
        hc t s I z.val ∈ (Atl.atlas t s).atlas.charts.bd I1 := fun z => by
    refine Iff.trans ?_ ((hR t s).2.2.2.2.2.2.1 I z.val)
    refine Iff.trans ?_ (Set.ext_iff.1 ((subB.atlas t s).chart_bd I) z.val)
    have e : (subB.atlas t s).baseStrata.boundary =
        ((F.toFlowCategoryDiagram.stratification t).restrictClosed s).boundary := by
      rw [subB.baseStrata_eq t s]
    rw [Set.mem_preimage, e]
    exact Iff.rfl
  have hy1bd : y1.val ∉ (Atl.atlas t s).atlas.charts.bd I1 := fun h => hy ((hbdA y.val).2 h)
  have hfoot : GA.Foot (Atl.atlas t s).atlas.transitions ∅ I1 y1.val
      ((Atl.atlas t s).atlas.base x.val) := by
    rw [StratumTotal.foot_closed] at p
    exact footBase (Atl.atlas t s).atlas (Finset.image_empty (inc t s)) _ x.val
      ((hR t s).2.2.2.2.2.2.2.2.2.2 x.val x.val rfl) _
      (((hR t s).2.2.2.2.2.2.2.1 ∅ I y.val.val _).1 p)
  have hlab : ∀ a, labelAt (Atl.atlas t s).atlas.lab (inc t s a) =
      labelAt (subB.atlas t s).atlas.lab a := (hR t s).2.1
  let φ1 := obsIncl (subB.atlas t s).atlas.lab (Atl.atlas t s).atlas.lab (inc t s) (hR t s).1
    hlab I
  have hd1 := (Orient.dimE_image (subB.atlas t s).atlas.lab (Atl.atlas t s).atlas.lab (inc t s)
    (hR t s).1 hlab I).symm
  let Ψ := TransportOrient.phi (OddOmega.isRestriction Atl g t s) hm
  have hφsq : ∀ v, φ' (AugmentedFlow.obsEq
      (finI (topIso Atl inc hc hR hL data g t s φ hφ) I) v) = Ψ (φ1 v) := by
    intro v
    funext ⟨b, hb⟩
    obtain ⟨c0, hc0, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨a, rfl⟩ := (topIso Atl inc hc hR hL data g t s φ hφ).idx.surjective c0
    have ha : a ∈ I := (memEmb (topIso Atl inc hc hR hL data g t s φ hφ) I a).2 hc0
    apply eq_of_heq
    have h1 := hφ'v (AugmentedFlow.obsEq
      (finI (topIso Atl inc hc hR hL data g t s φ hφ) I) v)
      ⟨(topIso Atl inc hc hR hL data g t s φ hφ).idx a, hc0⟩
    have h2 : HEq (AugmentedFlow.obsEq (finI (topIso Atl inc hc hR hL data g t s φ hφ) I) v
        ⟨(topIso Atl inc hc hR hL data g t s φ hφ).idx a, hc0⟩) (v ⟨a, ha⟩) :=
      (heq_of_eq (obsEq_apply (finI (topIso Atl inc hc hR hL data g t s φ hφ) I) v
        ⟨a, ha⟩)).trans (hφ.obs s s le_rfl a _)
    have h3 : HEq (Ψ (φ1 v) ⟨inc (F.gen.triple g t) (F.strataAct g s)
        ((topIso Atl inc hc hR hL data g t s φ hφ).idx a), hb⟩) (v ⟨a, ha⟩) := by
      have e : (⟨inc (F.gen.triple g t) (F.strataAct g s)
            ((topIso Atl inc hc hR hL data g t s φ hφ).idx a), hb⟩ :
            ↥((emb (topIso Atl inc hc hR hL data g t s φ hφ) I).image
              (inc (F.gen.triple g t) (F.strataAct g s)))) =
          ⟨liftEquiv Atl g t s (inc t s a), (hm _).1 (Finset.mem_image_of_mem _ ha)⟩ :=
        Subtype.ext (hφ.idx s s le_rfl a)
      rw [e]
      exact (TransportOrient.phi_heq (OddOmega.isRestriction Atl g t s) hm (φ1 v)
        ⟨inc t s a, Finset.mem_image_of_mem _ ha⟩).trans
        (obsIncl_heq (subB.atlas t s).atlas.lab (Atl.atlas t s).atlas.lab (inc t s) (hR t s).1
          hlab I v ⟨a, ha⟩ _)
    exact h1.trans (h2.trans h3.symm)
  obtain ⟨wz, hwz, hpush⟩ := obs_transfer (finI (topIso Atl inc hc hR hL data g t s φ hφ) I) R
    φ1 (obsIncl_mapsTo _ _ _ _ _ I) hd1 φ' hφ'm hd' ⟨Ψ, Ψ.continuous⟩ hφsq wz' w hcw
  have hψa : ∀ (e : GA.E (Atl.atlas t s).atlas.lab I1) (a : ↥I1)
      (b : ↥((emb (topIso Atl inc hc hR hL data g t s φ hφ) I).image
        (inc (F.gen.triple g t) (F.strataAct g s)))),
      HEq b.val (Atl.lift g t s a.val) → HEq (Ψ e b) (e a) := by
    intro e a b hb
    have : b = ⟨liftEquiv Atl g t s a.1, (hm a.1).1 a.2⟩ := Subtype.ext (eq_of_heq hb)
    subst this
    exact TransportOrient.phi_heq (OddOmega.isRestriction Atl g t s) hm e a
  have hG := hθ I1 y1 hfoot _ (heq_of_eq hK') ⟨L.chi, L.chi.continuous⟩ L.chi.injective hchi hf'
    ⟨Ψ, Ψ.continuous⟩ Ψ.injective
    (TransportOrient.phi_zero (OddOmega.isRestriction Atl g t s) hm) hψa (θ.symm g') _ _ hpush
  rw [θ.apply_symm_apply] at hG
  have hline := line_eq_of_germPush L y1 _ _ hG
  have hn1 : GA.regDim (closedA data t (le_refl s)) I = GA.regDim (Atl.atlas t s).atlas I1 :=
    (regDim_emb (topIso Atl inc hc hR hL data g t s φ hφ) I).symm.trans (hn'.trans L.dim.symm)
  have hχ1m : Set.MapsTo χ1 {y}ᶜ {y1}ᶜ := fun z hz h => hz (hχ1 (Set.mem_singleton_iff.1 h))
  let cz : GA.chartLine (closedA data t (le_refl s)) I y ℤ :=
    (eqToHom (GA.chartLine_of_not_bd (closedA data t (le_refl s)) I y hy ℤ).symm).hom
      (HA.pointMap ℤ (regMap (topIso Atl inc hc hR hL data g t s φ hφ) I y) y
        (GA.regDim (closedA data t (le_refl s)) I)
        (regInv (topIso Atl inc hc hR hL data g t s φ hφ) I)
        (regInv_mapsTo (topIso Atl inc hc hR hL data g t s φ hφ) I y)
        (castL _ (regDim_emb (topIso Atl inc hc hR hL data g t s φ hφ) I)
          (FA.intPart (regMap (topIso Atl inc hc hR hL data g t s φ hφ) I y) hy' cz')))
  let cR : GA.interiorLine (closedA data t (le_refl s)) I y R :=
    HA.pointMap R (regMap (topIso Atl inc hc hR hL data g t s φ hφ) I y) y
      (GA.regDim (closedA data t (le_refl s)) I)
      (regInv (topIso Atl inc hc hR hL data g t s φ hφ) I)
      (regInv_mapsTo (topIso Atl inc hc hR hL data g t s φ hφ) I y)
      (castL _ (regDim_emb (topIso Atl inc hc hR hL data g t s φ hφ) I) cR')
  have hcz : FA.intPart y hy cz =
      HA.pointMap ℤ (regMap (topIso Atl inc hc hR hL data g t s φ hφ) I y) y
        (GA.regDim (closedA data t (le_refl s)) I)
        (regInv (topIso Atl inc hc hR hL data g t s φ hφ) I)
        (regInv_mapsTo (topIso Atl inc hc hR hL data g t s φ hφ) I y)
        (castL _ (regDim_emb (topIso Atl inc hc hR hL data g t s φ hφ) I)
          (FA.intPart (regMap (topIso Atl inc hc hR hL data g t s φ hφ) I y) hy' cz')) :=
    eqToHom_cancel' _ _
  refine ⟨θ.symm g', r, ?_, y1, rfl, hfoot, hy1bd, φ1,
    fun v a => obsIncl_heq _ _ _ _ _ I v a _, obsIncl_mapsTo _ _ _ _ _ I, hd1, χ1, fun _ => rfl,
    hχ1m, hn1, wz, cz, cR, ?_, hwz, ?_, ?_⟩
  · apply (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R) θ).injective
    rw [hsx, TensorProduct.AlgebraTensorModule.congr_tmul, θ.apply_symm_apply,
      LinearEquiv.refl_apply]
  · apply line_injective L y1
    refine Eq.trans ?_ (heq.trans hline)
    exact line_chain_int L y (regMap (topIso Atl inc hc hR hL data g t s φ hφ) I y)
      (regInv (topIso Atl inc hc hR hL data g t s φ hφ) I)
      (regInv_mapsTo (topIso Atl inc hc hR hL data g t s φ hφ) I y) χ1 χ' y1
      (fun z => Subtype.ext ((hsq z).trans (hχ'v z).symm)) hχ1m hχ'm hy hy' hy1bd hy1'bd
      (regDim_emb (topIso Atl inc hc hR hL data g t s φ hφ) I) hn1 hn' cz cz' hcz
  · rw [show (eqToHom (GA.chartLine_of_not_bd (closedA data t (le_refl s)) I y hy ℤ)).hom cz = _
      from hcz]
    exact isCoeffClass_pointMap _ _ _ _ _ _ _
      (isCoeffClass_castL _ (regDim_emb (topIso Atl inc hc hR hL data g t s φ hφ) I) _ _ hcc)
  · show c = r • HA.pointMap R _ _ _ _ _
      (castL _ (regDim_emb (topIso Atl inc hc hR hL data g t s φ hφ) I) cR')
    rw [← map_smul, ← map_smul, ← hcr, castL_symm_cancel]
    exact (pointMap_cancel _ _ _ (regMap (topIso Atl inc hc hR hL data g t s φ hφ) I)
      (regInv (topIso Atl inc hc hR hL data g t s φ hφ) I)
      (regInv_regMap (topIso Atl inc hc hR hL data g t s φ hφ) I) _ _ c).symm

include hR hθ in
theorem bd_transfer (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s))
    (y : GA.BoundaryRegular (closedA data t (le_refl s)) I)
    (p : GA.Foot (closedA data t (le_refl s)).transitions ∅ I y.val.val
      ((closedA data t (le_refl s)).base x))
    (w : GA.ObsLine (closedA data t (le_refl s)).lab I R)
    (c : GA.boundaryLine (closedA data t (le_refl s)) I y.val y.property R)
    (Hv : BdValue data (F.strataAct g s)
      (Atl.atlas (F.gen.triple g t) (F.strataAct g s)).atlas O1 e1
      (inc (F.gen.triple g t) (F.strataAct g s))
      (mTop Atl inc hc data (F.gen.triple g t) (F.strataAct g s))
      ((topIso Atl inc hc hR hL data g t s φ hφ).σ x)
      (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R) θ sx)
      (emb (topIso Atl inc hc hR hL data g t s φ hφ) I)
      (bregMap (topIso Atl inc hc hR hL data g t s φ hφ) I y)
      ((obsLineIso (finI (topIso Atl inc hc hR hL data g t s φ hφ) I) R).hom w)
      (castL (bregMap (topIso Atl inc hc hR hL data g t s φ hφ) I y)
        (congrArg (fun n => n - 1)
          (regDim_emb (topIso Atl inc hc hR hL data g t s φ hφ) I)).symm
        (HA.pointMap R y (bregMap (topIso Atl inc hc hR hL data g t s φ hφ) I y)
          (GA.regDim (closedA data t (le_refl s)) I - 1)
          (bregMap (topIso Atl inc hc hR hL data g t s φ hφ) I)
          (bregMap_mapsTo (topIso Atl inc hc hR hL data g t s φ hφ) I y) c))) :
    BdValue data s (Atl.atlas t s).atlas O0 e0 (inc t s) (mTop Atl inc hc data t s) x sx I y
      w c := by
  obtain ⟨g', r, hsx, y1', hy1'v, hf', hy1'bd, φ', hφ'v, hφ'm, hd', χ', hχ'v, hχ'm, hn', wz',
    cz', cR', heq, hcw, hcc, hcr⟩ := Hv
  let I1 := I.image (inc t s)
  have hK' : (emb (topIso Atl inc hc hR hL data g t s φ hφ) I).image
      (inc (F.gen.triple g t) (F.strataAct g s)) = I1.image (liftEquiv Atl g t s) :=
    (img_eq Atl inc g t s (topIso Atl inc hc hR hL data g t s φ hφ).idx (hφ.idx s s le_rfl) I
      _ (memEmb (topIso Atl inc hc hR hL data g t s φ hφ) I)).symm
  have hm : ∀ a, a ∈ I1 ↔ liftEquiv Atl g t s a ∈
      (emb (topIso Atl inc hc hR hL data g t s φ hφ) I).image
        (inc (F.gen.triple g t) (F.strataAct g s)) := fun a => by
    rw [hK']
    exact (Function.Injective.mem_finset_image (liftEquiv Atl g t s).injective).symm
  let y1 : (Atl.atlas t s).atlas.Regular I1 :=
    ⟨hc t s I y.val.val.val, ((hR t s).2.2.2.2.2.1 I y.val.val.val).1 y.val.property⟩
  let χ1 : C((closedA data t (le_refl s)).Regular I, (Atl.atlas t s).atlas.Regular I1) :=
    ⟨fun z => ⟨hc t s I z.val.val, ((hR t s).2.2.2.2.2.1 I z.val.val).1 z.property⟩,
      Continuous.subtype_mk
        ((hc t s I).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)) _⟩
  have hχ1 : Function.Injective χ1 := fun a b h =>
    Subtype.ext (Subtype.ext ((hc t s I).injective (congrArg Subtype.val h)))
  let L := LineIso.ofRestriction (OddOmega.isRestriction Atl g t s)
    (OddOmega.stratumDim_act Atl g t s) I1 _ hK'
  have hchi : ∀ z, HEq (L.chi z).val (Atl.chartAct g t s I1 z.val) := fun z =>
    LineIso.ofRestriction_chi (OddOmega.isRestriction Atl g t s)
      (OddOmega.stratumDim_act Atl g t s) I1 _ hK' z
  have hsq : ∀ z : (closedA data (F.gen.triple g t) (F.strataAct_mono g (le_refl s))).Regular
        (emb (topIso Atl inc hc hR hL data g t s φ hφ) I),
      (L.chi (χ1 (regInv (topIso Atl inc hc hR hL data g t s φ hφ) I z))).val =
        hc (F.gen.triple g t) (F.strataAct g s) _ z.val.val := by
    intro z
    apply eq_of_heq
    refine (hchi _).trans ?_
    have h1 := hφ.chart s s le_rfl I _ (memEmb (topIso Atl inc hc hR hL data g t s φ hφ) I)
      (regInv (topIso Atl inc hc hR hL data g t s φ hφ) I z).val
    have h2 : (φ s s le_rfl).chart I (emb (topIso Atl inc hc hR hL data g t s φ hφ) I)
        (memEmb (topIso Atl inc hc hR hL data g t s φ hφ) I)
        (regInv (topIso Atl inc hc hR hL data g t s φ hφ) I z).val = z.val :=
      (topIso Atl inc hc hR hL data g t s φ hφ).chart_inv I _
        (memEmb (topIso Atl inc hc hR hL data g t s φ hφ) I) z.val
    rw [h2] at h1
    exact h1.symm
  have hy1' : y1' = L.chi y1 := by
    apply Subtype.ext
    rw [hy1'v]
    have e := hsq (regMap (topIso Atl inc hc hR hL data g t s φ hφ) I y.val)
    rw [regInv_regMap] at e
    exact e.symm
  subst hy1'
  have hbdA : ∀ z : (closedA data t (le_refl s)).charts.space I,
      z ∈ (closedA data t (le_refl s)).charts.bd I ↔
        hc t s I z.val ∈ (Atl.atlas t s).atlas.charts.bd I1 := fun z => by
    refine Iff.trans ?_ ((hR t s).2.2.2.2.2.2.1 I z.val)
    refine Iff.trans ?_ (Set.ext_iff.1 ((subB.atlas t s).chart_bd I) z.val)
    have e : (subB.atlas t s).baseStrata.boundary =
        ((F.toFlowCategoryDiagram.stratification t).restrictClosed s).boundary := by
      rw [subB.baseStrata_eq t s]
    rw [Set.mem_preimage, e]
    exact Iff.rfl
  have hy1bd : y1.val ∈ (Atl.atlas t s).atlas.charts.bd I1 := (hbdA y.val.val).1 y.property
  let χ1b : C(GA.BoundaryRegular (closedA data t (le_refl s)) I,
      GA.BoundaryRegular (Atl.atlas t s).atlas I1) :=
    ⟨fun z => ⟨χ1 z.val, (hbdA z.val.val).1 z.property⟩,
      Continuous.subtype_mk (χ1.continuous.comp continuous_subtype_val) _⟩
  have hfoot : GA.Foot (Atl.atlas t s).atlas.transitions ∅ I1 y1.val
      ((Atl.atlas t s).atlas.base x.val) := by
    rw [StratumTotal.foot_closed] at p
    exact footBase (Atl.atlas t s).atlas (Finset.image_empty (inc t s)) _ x.val
      ((hR t s).2.2.2.2.2.2.2.2.2.2 x.val x.val rfl) _
      (((hR t s).2.2.2.2.2.2.2.1 ∅ I y.val.val.val _).1 p)
  have hlab : ∀ a, labelAt (Atl.atlas t s).atlas.lab (inc t s a) =
      labelAt (subB.atlas t s).atlas.lab a := (hR t s).2.1
  let φ1 := obsIncl (subB.atlas t s).atlas.lab (Atl.atlas t s).atlas.lab (inc t s) (hR t s).1
    hlab I
  have hd1 := (Orient.dimE_image (subB.atlas t s).atlas.lab (Atl.atlas t s).atlas.lab (inc t s)
    (hR t s).1 hlab I).symm
  let Ψ := TransportOrient.phi (OddOmega.isRestriction Atl g t s) hm
  have hφsq : ∀ v, φ' (AugmentedFlow.obsEq
      (finI (topIso Atl inc hc hR hL data g t s φ hφ) I) v) = Ψ (φ1 v) := by
    intro v
    funext ⟨b, hb⟩
    obtain ⟨c0, hc0, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨a, rfl⟩ := (topIso Atl inc hc hR hL data g t s φ hφ).idx.surjective c0
    have ha : a ∈ I := (memEmb (topIso Atl inc hc hR hL data g t s φ hφ) I a).2 hc0
    apply eq_of_heq
    have h1 := hφ'v (AugmentedFlow.obsEq
      (finI (topIso Atl inc hc hR hL data g t s φ hφ) I) v)
      ⟨(topIso Atl inc hc hR hL data g t s φ hφ).idx a, hc0⟩
    have h2 : HEq (AugmentedFlow.obsEq (finI (topIso Atl inc hc hR hL data g t s φ hφ) I) v
        ⟨(topIso Atl inc hc hR hL data g t s φ hφ).idx a, hc0⟩) (v ⟨a, ha⟩) :=
      (heq_of_eq (obsEq_apply (finI (topIso Atl inc hc hR hL data g t s φ hφ) I) v
        ⟨a, ha⟩)).trans (hφ.obs s s le_rfl a _)
    have h3 : HEq (Ψ (φ1 v) ⟨inc (F.gen.triple g t) (F.strataAct g s)
        ((topIso Atl inc hc hR hL data g t s φ hφ).idx a), hb⟩) (v ⟨a, ha⟩) := by
      have e : (⟨inc (F.gen.triple g t) (F.strataAct g s)
            ((topIso Atl inc hc hR hL data g t s φ hφ).idx a), hb⟩ :
            ↥((emb (topIso Atl inc hc hR hL data g t s φ hφ) I).image
              (inc (F.gen.triple g t) (F.strataAct g s)))) =
          ⟨liftEquiv Atl g t s (inc t s a), (hm _).1 (Finset.mem_image_of_mem _ ha)⟩ :=
        Subtype.ext (hφ.idx s s le_rfl a)
      rw [e]
      exact (TransportOrient.phi_heq (OddOmega.isRestriction Atl g t s) hm (φ1 v)
        ⟨inc t s a, Finset.mem_image_of_mem _ ha⟩).trans
        (obsIncl_heq (subB.atlas t s).atlas.lab (Atl.atlas t s).atlas.lab (inc t s) (hR t s).1
          hlab I v ⟨a, ha⟩ _)
    exact h1.trans (h2.trans h3.symm)
  obtain ⟨wz, hwz, hpush⟩ := obs_transfer (finI (topIso Atl inc hc hR hL data g t s φ hφ) I) R
    φ1 (obsIncl_mapsTo _ _ _ _ _ I) hd1 φ' hφ'm hd' ⟨Ψ, Ψ.continuous⟩ hφsq wz' w hcw
  have hψa : ∀ (e : GA.E (Atl.atlas t s).atlas.lab I1) (a : ↥I1)
      (b : ↥((emb (topIso Atl inc hc hR hL data g t s φ hφ) I).image
        (inc (F.gen.triple g t) (F.strataAct g s)))),
      HEq b.val (Atl.lift g t s a.val) → HEq (Ψ e b) (e a) := by
    intro e a b hb
    have : b = ⟨liftEquiv Atl g t s a.1, (hm a.1).1 a.2⟩ := Subtype.ext (eq_of_heq hb)
    subst this
    exact TransportOrient.phi_heq (OddOmega.isRestriction Atl g t s) hm e a
  have hG := hθ I1 y1 hfoot _ (heq_of_eq hK') ⟨L.chi, L.chi.continuous⟩ L.chi.injective hchi hf'
    ⟨Ψ, Ψ.continuous⟩ Ψ.injective
    (TransportOrient.phi_zero (OddOmega.isRestriction Atl g t s) hm) hψa (θ.symm g') _ _ hpush
  rw [θ.apply_symm_apply] at hG
  have hline := line_eq_of_germPush L y1 _ _ hG
  have hn1 : GA.regDim (closedA data t (le_refl s)) I = GA.regDim (Atl.atlas t s).atlas I1 :=
    (regDim_emb (topIso Atl inc hc hR hL data g t s φ hφ) I).symm.trans (hn'.trans L.dim.symm)
  have hχ1m : Set.MapsTo χ1b
      {(⟨y.val, y.property⟩ : GA.BoundaryRegular (closedA data t (le_refl s)) I)}ᶜ
      {(⟨y1, hy1bd⟩ : GA.BoundaryRegular (Atl.atlas t s).atlas I1)}ᶜ := fun z hz h =>
    hz (Subtype.ext (hχ1 (congrArg Subtype.val (Set.mem_singleton_iff.1 h))))
  let cz : GA.chartLine (closedA data t (le_refl s)) I y.val ℤ :=
    (eqToHom (GA.chartLine_of_bd (closedA data t (le_refl s)) I y.val y.property ℤ).symm).hom
      (HA.pointMap ℤ (bregMap (topIso Atl inc hc hR hL data g t s φ hφ) I y) y
        (GA.regDim (closedA data t (le_refl s)) I - 1)
        (bregInv (topIso Atl inc hc hR hL data g t s φ hφ) I)
        (bregInv_mapsTo (topIso Atl inc hc hR hL data g t s φ hφ) I y)
        (castL _ (congrArg (fun n => n - 1)
            (regDim_emb (topIso Atl inc hc hR hL data g t s φ hφ) I))
          (FA.bdPart (bregMap (topIso Atl inc hc hR hL data g t s φ hφ) I y).val
            (bregMap (topIso Atl inc hc hR hL data g t s φ hφ) I y).property cz')))
  let cR : GA.boundaryLine (closedA data t (le_refl s)) I y.val y.property R :=
    HA.pointMap R (bregMap (topIso Atl inc hc hR hL data g t s φ hφ) I y) y
      (GA.regDim (closedA data t (le_refl s)) I - 1)
      (bregInv (topIso Atl inc hc hR hL data g t s φ hφ) I)
      (bregInv_mapsTo (topIso Atl inc hc hR hL data g t s φ hφ) I y)
      (castL _ (congrArg (fun n => n - 1)
        (regDim_emb (topIso Atl inc hc hR hL data g t s φ hφ) I)) cR')
  have hcz : FA.bdPart y.val y.property cz =
      HA.pointMap ℤ (bregMap (topIso Atl inc hc hR hL data g t s φ hφ) I y) y
        (GA.regDim (closedA data t (le_refl s)) I - 1)
        (bregInv (topIso Atl inc hc hR hL data g t s φ hφ) I)
        (bregInv_mapsTo (topIso Atl inc hc hR hL data g t s φ hφ) I y)
        (castL _ (congrArg (fun n => n - 1)
            (regDim_emb (topIso Atl inc hc hR hL data g t s φ hφ) I))
          (FA.bdPart (bregMap (topIso Atl inc hc hR hL data g t s φ hφ) I y).val
            (bregMap (topIso Atl inc hc hR hL data g t s φ hφ) I y).property cz')) :=
    eqToHom_cancel' _ _
  refine ⟨θ.symm g', r, ?_, y1, rfl, hfoot, hy1bd, φ1,
    fun v a => obsIncl_heq _ _ _ _ _ I v a _, obsIncl_mapsTo _ _ _ _ _ I, hd1, χ1b, fun _ => rfl,
    hχ1m, hn1, wz, cz, cR, ?_, hwz, ?_, ?_⟩
  · apply (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R) θ).injective
    rw [hsx, TensorProduct.AlgebraTensorModule.congr_tmul, θ.apply_symm_apply,
      LinearEquiv.refl_apply]
  · apply line_injective L y1
    refine Eq.trans ?_ (heq.trans hline)
    exact line_chain_bd L y (bregMap (topIso Atl inc hc hR hL data g t s φ hφ) I y)
      (bregInv (topIso Atl inc hc hR hL data g t s φ hφ) I)
      (bregInv_mapsTo (topIso Atl inc hc hR hL data g t s φ hφ) I y) χ1b χ' y1
      (fun z => Subtype.ext ((L.beta_val _).trans
        (Subtype.ext ((hsq z.val).trans (hχ'v z).symm)))) hy1bd hy1'bd hχ1m hχ'm
      (regDim_emb (topIso Atl inc hc hR hL data g t s φ hφ) I) hn1 hn' cz cz' hcz
  · rw [show (eqToHom (GA.chartLine_of_bd (closedA data t (le_refl s)) I y.val y.property
      ℤ)).hom cz = _ from hcz]
    exact isCoeffClass_pointMap _ _ _ _ _ _ _
      (isCoeffClass_castL _ (congrArg (fun n => n - 1)
        (regDim_emb (topIso Atl inc hc hR hL data g t s φ hφ) I)) _ _ hcc)
  · show c = r • HA.pointMap R _ _ _ _ _
      (castL _ (congrArg (fun n => n - 1)
        (regDim_emb (topIso Atl inc hc hR hL data g t s φ hφ) I)) cR')
    exact smul_transport (R := R) y (bregMap (topIso Atl inc hc hR hL data g t s φ hφ) I y)
      (congrArg (fun n => n - 1)
        (regDim_emb (topIso Atl inc hc hR hL data g t s φ hφ) I))
      (bregMap (topIso Atl inc hc hR hL data g t s φ hφ) I)
      (bregInv (topIso Atl inc hc hR hL data g t s φ hφ) I)
      (bregInv_bregMap (topIso Atl inc hc hR hL data g t s φ hφ) I)
      (bregMap_mapsTo (topIso Atl inc hc hR hL data g t s φ hφ) I y)
      (bregInv_mapsTo (topIso Atl inc hc hR hL data g t s φ hφ) I y) c r cR' hcr

end Top

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugAction

end
