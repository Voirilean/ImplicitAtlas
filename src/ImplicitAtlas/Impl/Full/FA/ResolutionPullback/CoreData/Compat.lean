import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.TransportSheaf.Normal

/-!
Compatibility of the pulled back orientation identification (Pardon, arXiv:1309.2370v6,
Definition 7.2.4). The statements agree with those of `TransportSheaf.Main`; they are proved here
so that the definitions of the pulled back coherent orientations do not depend on
`ResolutionAtlasData`.
-/

open CategoryTheory TopologicalSpace
open scoped TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.GA.UniversalIdent (heq_eqToHom heq_pointMap pointMap_congr)
open ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient

noncomputable section

namespace ImplicitAtlas.Full.FA.ResolutionPullback.CoreData

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable {X X' : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace X']
  [CompactSpace X'] [T2Space X'] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {d d' : ℤ}
  {A : GA.Atlas X κ d} {A' : GA.Atlas X' ι d'} {g : X ≃ₜ X'} {r : κ ≃ ι}
  {h : ∀ I : Finset κ, A.charts.space I ≃ₜ A'.charts.space (I.image r)}
  (hr : IsRestriction A.toPre A'.toPre r (fun x y => y = g x) h) (hd : d = d')
  {R : Type} [CommRing R]

include hr

theorem act_fixed_push (I : Finset κ) (c : GA.Gamma A.lab I) (y : A.charts.space I)
    (hc : A.charts.act I c y = y) :
    A'.charts.act (I.image r) (gph hr (memI I) c) (h I y) = h I y := by
  have h1 := R_act hr I c (gph hr (memI I) c) (fun a => gph_heq hr (memI I) c a) y
  rw [hc] at h1
  exact h1.symm

include hd in
theorem locallyOrientable_pullback (hlo : GA.LocallyOrientableOver A' R) :
    GA.LocallyOrientableOver A R := by
  intro I x hx c hc f
  have hx' : (chi hr I x).val ∈ GA.extraZero A'.charts ∅ (I.image r) := by
    have h1 := extraZero_natural hr ∅ I x.val hx
    rwa [Finset.image_empty] at h1
  have hc' : A'.charts.act (I.image r) (gph hr (memI I) c) (chi hr I x).val =
      (chi hr I x).val := act_fixed_push hr I c x.val hc
  let f' : GA.ObsLine A'.lab (I.image r) R ⟶ GA.chartLine A' (I.image r) (chi hr I x) R :=
    ModuleCat.ofHom ((chartEq hr hd I x).toLinearMap ∘ₗ f.hom ∘ₗ
      (obsEq (R := R) hr (memI I)).symm.toLinearMap)
  have key := hlo (I.image r) (chi hr I x) hx' (gph hr (memI I) c) hc' f'
  have hf' : ∀ w : GA.ObsLine A.lab I R,
      f'.hom (obsEq hr (memI I) w) = chartEq hr hd I x (f.hom w) := by
    intro w
    change chartEq hr hd I x (f.hom ((obsEq hr (memI I)).symm (obsEq hr (memI I) w))) = _
    rw [LinearEquiv.symm_apply_apply]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  have k := congrArg (fun m => m.hom (obsEq (R := R) hr (memI I) w)) key
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at k
  rw [← obsEq_action hr (memI I) c w, hf', hf'] at k
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  apply (chartEq (R := R) hr hd I x).injective
  rw [chartEq_action hr hd I x c hc hc']
  exact k

variable (O : GA.OrientationSystem X' R) (e : GA.OrientationIdentification A' R O)

omit hr in
theorem identification_congr_point {J : Finset ι} (x : X') (y1 y2 : A'.Regular J) (hy : y1 = y2)
    (p1 : GA.Foot A'.transitions ∅ J y1.val (A'.base x))
    (p2 : GA.Foot A'.transitions ∅ J y2.val (A'.base x)) (v : O.fiber x)
    (w : GA.ObsLine A'.lab J R) :
    HEq (e J x y1 p1 v w) (e J x y2 p2 v w) := by
  subst hy
  rfl

theorem equivariant_pullback (he : GA.EquivariantIdentification A' R O e) :
    GA.EquivariantIdentification A R (pullbackOrientation g O)
      (pullbackIdentification hr hd O e) := by
  constructor
  · intro I x y p c p' v w
    apply (chartEq hr hd I (A.regularAct I c y)).injective
    rw [chartEq_pullbackIdentification, obsEq_action]
    have h1 := chartEq_transport hr hd I y c (pullbackIdentification hr hd O e I x y p v w)
    rw [chartEq_pullbackIdentification] at h1
    have hact := chi_act hr I c y
    have p'' : GA.Foot A'.transitions ∅ (I.image r)
        (A'.regularAct (I.image r) (gph hr (memI I) c) (chi hr I y)).val (A'.base (g x)) := by
      rw [← hact]
      exact footPush hr I x _ p'
    have h2 := he.1 (I.image r) (g x) (chi hr I y) (footPush hr I x y p)
      (gph hr (memI I) c) p'' (pullbackFiber g O x v) (obsEq hr (memI I) w)
    apply eq_of_heq
    refine (identification_congr_point O e (g x) _ _ hact _ p'' _ _).trans ?_
    exact (heq_of_eq h2).trans h1.symm
  · intro I x y p c hc v w
    have hc' : A'.charts.act (I.image r) (gph hr (memI I) c) (chi hr I y).val =
        (chi hr I y).val := act_fixed_push hr I c y.val hc
    apply (chartEq hr hd I y).injective
    rw [chartEq_pullbackIdentification, chartEq_action hr hd I y c hc hc',
      chartEq_pullbackIdentification, obsEq_action]
    exact he.2 (I.image r) (g x) (chi hr I y) (footPush hr I x y p) (gph hr (memI I) c) hc'
      (pullbackFiber g O x v) (obsEq hr (memI I) w)

theorem compatible_pullback (he : GA.CompatibleIdentification A' R O e) :
    GA.CompatibleIdentification A R (pullbackOrientation g O)
      (pullbackIdentification hr hd O e) :=
  ⟨sheaf_pullback hr hd O e he.1, equivariant_pullback hr hd O e he.2.1,
    normalCompatible_pullback hr hd O e he.2.2⟩

end ImplicitAtlas.Full.FA.ResolutionPullback.CoreData
