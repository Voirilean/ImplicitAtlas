import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.Orient

/-!
# Witnesses of reference values at interior regular points
-/

noncomputable section

open CategoryTheory TopologicalSpace
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.GA.Impl.ScalarOrient (Chg chg_exists chg_unique)
open ImplicitAtlas.Full.GA.UniversalIdent (heq_eqToHom)
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugConeScalar
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport
open scoped TensorProduct Classical

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

theorem exists_point_preimage {V W : Type} [TopologicalSpace V] [TopologicalSpace W] [T2Space V]
    [T2Space W] (χ : C(V, W)) (hχo : Topology.IsOpenEmbedding χ) (y : V) (y' : W) (hz : χ y = y')
    (hχ : Set.MapsTo χ {y}ᶜ {y'}ᶜ) (m n : ℕ) (h : n = m) (u : HA.pointH ℤ y' m) :
    ∃ a : HA.pointH ℤ y n, HEq (HA.pointMap ℤ y y' n χ hχ a) u := by
  subst h
  obtain ⟨a, ha⟩ :=
    (ImplicitAtlas.Full.HA.Impl.LocalCross.pointMap_bijective ℤ χ hχo y y' hz _ hχ).2 u
  exact ⟨a, heq_of_eq ha⟩

section Line

variable {X X' ι κ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace X'] [CompactSpace X'] [T2Space X'] [DecidableEq ι] [DecidableEq κ] {d d' : ℤ}
  (𝔄 : GA.Atlas X ι d) (𝔅 : GA.Atlas X' κ d') {I : Finset ι} {J : Finset κ}
  {y : 𝔄.Regular I} {y' : 𝔅.Regular J}

theorem intPart_heq (b : y.val ∉ 𝔄.charts.bd I) (a : GA.chartLine 𝔄 I y ℤ) :
    HEq (intPart y b a) a :=
  heq_eqToHom _ _

theorem interiorLineMap_heq (χ : C(𝔄.Regular I, 𝔅.Regular J)) (hχ : Set.MapsTo χ {y}ᶜ {y'}ᶜ)
    (hb : y.val ∉ 𝔄.charts.bd I) (hb' : y'.val ∉ 𝔅.charts.bd J)
    (hn : GA.regDim 𝔄 I = GA.regDim 𝔅 J) (u : GA.chartLine 𝔄 I y ℤ) :
    HEq ((interiorLineMap 𝔄 𝔅 χ hχ hb hb' hn).hom u)
      (HA.pointMap ℤ y y' (GA.regDim 𝔄 I) χ hχ (intPart y hb u)) :=
  (heq_eqToHom _ _).trans (heq_eqToHom _ _)

end Line

section Witness

variable {X Z μ κ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Z]
  [CompactSpace Z] [T2Space Z] [DecidableEq μ] [Fintype μ] [DecidableEq κ] {d d' : ℤ}
  (P : GA.Atlas X μ d) (pA : GA.Atlas Z κ d') (f : μ → κ) (g : X ≃ₜ Z)
  (hc : ∀ I : Finset μ, P.charts.space I ≃ₜ pA.charts.space (I.image f))
  (hr : IsRestriction P.toPre pA.toPre f (fun x z => z = g x) hc)
  (hdim : d = d')

include hr

theorem dimE_ref (I : Finset μ) : GA.dimE P.lab I = GA.dimE pA.lab (I.image f) := by
  unfold GA.dimE
  rw [Finset.sum_image (hr.1.injOn)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := hr.2.1 a
  have key : ∃ _e : P.lab.E a ≃L[ℝ] pA.lab.E (f a), True := by
    obtain ⟨_, e, _, _, _⟩ := ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient.label_transport
      (labelAt P.lab a) (labelAt pA.lab (f a)) h.symm
    exact ⟨e, trivial⟩
  obtain ⟨e, _⟩ := key
  exact e.toLinearEquiv.finrank_eq

include hdim

theorem regDim_ref (I : Finset μ) : GA.regDim P I = GA.regDim pA (I.image f) := by
  unfold GA.regDim
  rw [dimE_ref P pA f g hc hr I]
  exact congrArg (fun z : ℤ => (z + (GA.dimE pA.lab (I.image f) : ℤ)).toNat) hdim

/-- A reference value at an interior regular point, for a prescribed integral obstruction
class. -/
theorem witness (O : GA.OrientationSystem Z ℤ) (e : GA.OrientationIdentification pA ℤ O)
    (R : Type) [CommRing R] (m : ∀ I : Finset μ, C(P.charts.space I, pA.charts.space (I.image f)))
    (hm : ∀ I y, m I y = hc I y) (x : X) (I : Finset μ) (y : P.Regular I)
    (hf : GA.Foot P.transitions ∅ I y.val (P.base x)) (hy : y.val ∉ P.charts.bd I)
    (v : O.fiber (g x)) (wz : GA.ObsLine P.lab I ℤ) :
    ∃ (y' : pA.Regular (I.image f))
      (hf' : GA.Foot pA.transitions ∅ (I.image f) y'.val (pA.base (g x)))
      (hy' : y'.val ∉ pA.charts.bd (I.image f))
      (φ : C(GA.E P.lab I, GA.E pA.lab (I.image f))) (hφ : Set.MapsTo φ {0}ᶜ {0}ᶜ)
      (hd : GA.dimE P.lab I = GA.dimE pA.lab (I.image f))
      (χ : C(P.Regular I, pA.Regular (I.image f))) (hχ : Set.MapsTo χ {y}ᶜ {y'}ᶜ)
      (cz : GA.chartLine P I y ℤ) (w : GA.ObsLine P.lab I R) (cR : GA.interiorLine P I y R),
      y'.val = hc I y.val ∧ (∀ z, (χ z).val = hc I z.val) ∧
      (∀ v (a : ↥I), HEq (φ v ⟨f a.1, Finset.mem_image_of_mem f a.2⟩) (v a)) ∧
      HEq (HA.pointMap ℤ y y' (GA.regDim P I) χ hχ (intPart y hy cz))
        (intPart y' hy' (e (I.image f) (g x) y' hf' v ((obsLineMap φ hφ hd).hom wz))) ∧
      Chg ℤ R ({0}ᶜ : Set (GA.E P.lab I)) (GA.dimE P.lab I) wz w ∧
      Chg ℤ R ({y}ᶜ : Set (P.Regular I)) (GA.regDim P I) (intPart y hy cz)
        ((eqToHom (GA.chartLine_of_not_bd P I y hy R)).hom
          ((eqToHom (GA.chartLine_of_not_bd P I y hy R).symm).hom cR)) ∧
      RefValue P R pA O e f m (g x) ((1 : R) ⊗ₜ[ℤ] v) I y hy w cR := by
  have hr' := hr
  obtain ⟨hinj, hlab, hact, hcoord, hfoot, hreg, hbd, hF, _, _, hbase⟩ := hr'
  have hy'r : hc I y.val ∈ pA.charts.reg (I.image f) := (hreg I y.val).1 y.property
  set y' : pA.Regular (I.image f) := ⟨hc I y.val, hy'r⟩ with hy'def
  have hy' : y'.val ∉ pA.charts.bd (I.image f) := fun h => hy ((hbd I y.val).2 h)
  have hbase' : HEq (hc ∅ (P.base x)) (pA.base (g x)) := hbase x (g x) rfl
  have hf' : GA.Foot pA.transitions ∅ (I.image f) y'.val (pA.base (g x)) :=
    footEmpty pA (Finset.image_empty f) _ _ hbase' _ ((hF ∅ I y.val (P.base x)).1 hf)
  have hupS := upS P pA f g hc hr I
  -- the obstruction map
  obtain ⟨φ, hφ0, hφ, hd⟩ := exists_phi_aux pA P.lab I f hupS
    ⟨psiE P pA f g hc hr I, fun w a hm' => psiE_coord P pA f g hc hr I w a hm',
      psiE_mapsTo P pA f g hc hr I, (dimE_ref P pA f g hc hr I).trans (by rw [hupS])⟩
  -- the map of regular loci
  set χh : P.Regular I ≃ₜ pA.Regular (I.image f) :=
    (hc I).subtype (p := fun z => z ∈ P.charts.reg I)
      (q := fun z => z ∈ pA.charts.reg (I.image f)) (fun z => hreg I z) with hχh
  set χ : C(P.Regular I, pA.Regular (I.image f)) := ⟨χh, χh.continuous⟩ with hχdef
  have hχy : χ y = y' := Subtype.ext rfl
  have hχo : Topology.IsOpenEmbedding χ := χh.isOpenEmbedding
  have hχ : Set.MapsTo χ {y}ᶜ {y'}ᶜ := fun z hz h => hz (χh.injective (h.trans hχy.symm))
  haveI : T2Space (P.Regular I) := inferInstanceAs (T2Space {p // p ∈ P.charts.reg I})
  haveI : T2Space (pA.Regular (I.image f)) :=
    inferInstanceAs (T2Space {p // p ∈ pA.charts.reg (I.image f)})
  have hn := regDim_ref P pA f g hc hr hdim I
  obtain ⟨a, ha⟩ := exists_point_preimage χ hχo y y' hχy hχ _ (GA.regDim P I) hn
    (intPart y' hy' (e (I.image f) (g x) y' hf' v ((obsLineMap φ hφ hd).hom wz)))
  set cz : GA.chartLine P I y ℤ :=
    (eqToHom (GA.chartLine_of_not_bd P I y hy ℤ).symm).hom a with hcz
  have hcza : intPart y hy cz = a := eqToHom_cancel' (GA.chartLine_of_not_bd P I y hy ℤ).symm a
  obtain ⟨w, hw⟩ := chg_exists ℤ R ({0}ᶜ : Set (GA.E P.lab I)) (GA.dimE P.lab I) wz
  obtain ⟨cq, hcq⟩ := chg_exists ℤ R ({y}ᶜ : Set (P.Regular I)) (GA.regDim P I) a
  set cR : GA.interiorLine P I y R := cq with hcR
  have hc2 : (eqToHom (GA.chartLine_of_not_bd P I y hy R)).hom
      ((eqToHom (GA.chartLine_of_not_bd P I y hy R).symm).hom cR) = cR :=
    eqToHom_cancel' (GA.chartLine_of_not_bd P I y hy R).symm cR
  have hcz' : (interiorLineMap P pA χ hχ hy hy' hn).hom cz =
      e (I.image f) (g x) y' hf' v ((obsLineMap φ hφ hd).hom wz) := by
    apply eq_of_heq
    refine (interiorLineMap_heq P pA χ hχ hy hy' hn cz).trans ?_
    rw [hcza]
    exact ha.trans (intPart_heq pA hy' _)
  refine ⟨y', hf', hy', φ, hφ, hd, χ, hχ, cz, w, cR, rfl, fun z => rfl,
    fun w a => hφ0 w a (Finset.mem_image_of_mem f a.2), by rw [hcza]; exact ha, hw,
    by rw [hcza, hc2]; exact hcq, ?_⟩
  refine ⟨v, 1, rfl, y', (hm I y.val).symm, hf', hy', φ,
    fun w a => hφ0 w a (Finset.mem_image_of_mem f a.2), hφ, hd, χ,
    fun z => (hm I z.val).symm, hχ, hn, wz, cz, cR, hcz', hw, ?_, (one_smul R cR).symm⟩
  change Chg ℤ R ({y}ᶜ : Set (P.Regular I)) (GA.regDim P I) (intPart y hy cz) cR
  rw [hcza]
  exact hcq

end Witness

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

end
