import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Orientation.Defn

/-!
`(f^*X, f^*A, f^*ω)` is identified with the pullback of `(X, A, ω)` in the sense of
`PullbackIdentification` (Pardon, arXiv:1309.2370v6, Remark 7.5.4).
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

namespace ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient

open CategoryTheory TopologicalSpace
open ImplicitAtlas ImplicitAtlas.Full
open ImplicitAtlas.Full.GA.UniversalIdent (heq_eqToHom)

section Lines

variable {X X' ι κ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace X'] [CompactSpace X'] [T2Space X'] [DecidableEq ι] [DecidableEq κ] {d d' : ℤ}
  {A : GA.Atlas X κ d} {A' : GA.Atlas X' ι d'} {r : κ ≃ ι} {g : X ≃ₜ X'}
  {h : ∀ I, A.charts.space I ≃ₜ A'.charts.space (I.image r)}
  (hr : FA.IsRestriction A.toPre A'.toPre r (fun x y => y = g x) h) (hd : d = d')

theorem interiorLineMap_eq_chartEq (I : Finset κ) (y : A.Regular I)
    (hy : y.val ∉ A.charts.bd I) (hy' : (chi hr I y).val ∉ A'.charts.bd (I.image r))
    (χ : C(A.Regular I, A'.Regular (I.image r))) (hχs : ∀ z, (χ z).val = h I z.val)
    (hχ : Set.MapsTo χ {y}ᶜ {chi hr I y}ᶜ)
    (hn : GA.regDim A I = GA.regDim A' (I.image r)) (m : GA.chartLine A I y ℤ) :
    (ImplicitAtlas.Full.FA.interiorLineMap A A' χ hχ hy hy' hn).hom m =
      chartEq hr hd I y m := by
  have hχe : χ = ⟨chi hr I, (chi hr I).continuous⟩ :=
    ContinuousMap.ext fun z => Subtype.ext ((hχs z).trans (chi_val hr I z).symm)
  subst hχe
  apply eq_of_heq
  refine HEq.trans ?_ (chartEq_heq_int hr hd I y hy m).symm
  unfold ImplicitAtlas.Full.FA.interiorLineMap
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  refine (heq_eqToHom _ _).trans ((heq_eqToHom _ _).trans ?_)
  exact HEq.rfl

theorem boundaryLineMap_eq_chartEq (I : Finset κ) (y : A.Regular I)
    (hy : y.val ∈ A.charts.bd I) (hy' : (chi hr I y).val ∈ A'.charts.bd (I.image r))
    (χ : C(GA.BoundaryRegular A I, GA.BoundaryRegular A' (I.image r)))
    (hχs : ∀ z, (χ z).val.val = h I z.val.val)
    (hχ : Set.MapsTo χ {(⟨y, hy⟩ : GA.BoundaryRegular A I)}ᶜ
      {(⟨chi hr I y, hy'⟩ : GA.BoundaryRegular A' (I.image r))}ᶜ)
    (hn : GA.regDim A I = GA.regDim A' (I.image r)) (m : GA.chartLine A I y ℤ) :
    (ImplicitAtlas.Full.FA.boundaryLineMap A A' χ hy hy' hχ hn).hom m =
      chartEq hr hd I y m := by
  have hχe : χ = ⟨beta hr I, (beta hr I).continuous⟩ :=
    ContinuousMap.ext fun z => Subtype.ext (Subtype.ext (hχs z))
  subst hχe
  apply eq_of_heq
  refine HEq.trans ?_ (chartEq_heq_bd hr hd I y hy m).symm
  unfold ImplicitAtlas.Full.FA.boundaryLineMap
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  refine (heq_eqToHom _ _).trans ((heq_eqToHom _ _).trans ?_)
  exact HEq.rfl

theorem obsLineMap_eq_obsEq (I : Finset κ) (φ : C(GA.E A.lab I, GA.E A'.lab (I.image r)))
    (hφs : ∀ w (a : ↥I), HEq (φ w ⟨r a.1, Finset.mem_image_of_mem _ a.2⟩) (w a))
    (hφ : Set.MapsTo φ {0}ᶜ {0}ᶜ) (hdim : GA.dimE A.lab I = GA.dimE A'.lab (I.image r))
    (ℓ : GA.ObsLine A.lab I ℤ) :
    (ImplicitAtlas.Full.FA.obsLineMap φ hφ hdim).hom ℓ = obsEq hr (memI I) ℓ := by
  have hφe : φ = ⟨phi hr (memI I), (phi hr (memI I)).continuous⟩ := by
    refine ContinuousMap.ext fun w => funext fun b => ?_
    obtain ⟨b, hb⟩ := b
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact eq_of_heq ((hφs w ⟨a, ha⟩).trans (phi_heq hr (memI I) w ⟨a, ha⟩).symm)
  subst hφe
  apply eq_of_heq
  refine HEq.trans ?_ (obsEq_heq hr (memI I) ℓ).symm
  unfold ImplicitAtlas.Full.FA.obsLineMap
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  refine (heq_eqToHom _ _).trans ?_
  exact HEq.rfl

end Lines

end ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient

namespace ImplicitAtlas.Full.FA.ResolutionPullback

open CategoryTheory TopologicalSpace FlowFactors
open scoped TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.CornerAtlas
open ImplicitAtlas.Full.FA.ResolutionPullback.Diagram
open ImplicitAtlas.Full.FA.ResolutionPullback.CoreData

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
variable {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}

/-- **Remark 7.5.4.**  The pulled back triple is identified with the pullback of `(X, A, ω)`. -/
def pullbackIdentificationData (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z) :
    PullbackIdentification A ω f (ResolutionPullback.atlas A f) (orientation ω f) where
  κ := fun t => kappa E f t
  κ_stratum := fun _ s => isPullbackStratum_alongF f s.1
  κ_level := fun t x x' h => by
    obtain rfl : x = x' := eq_of_heq h
    exact ((kappa E f t).apply_symm_apply _).symm
  e := fun t s => Atlas.cornerHomeo E f t s
  e_point := fun _ _ _ => HEq.rfl
  index_eq := fun _ => rfl
  r := fun t s => Atlas.idxEquiv A f t s
  r_bijective := fun t s => (Atlas.idxEquiv A f t s).bijective
  r_spec := fun t s a => ⟨Atlas.isPullbackSlot_toSlot f a.1.1, Atlas.idxEquiv_heq A f t s a⟩
  h := fun t s I => Atlas.chartSpace A f t s I
  h_restriction := fun t s => by
    have e : (fun (x : CornerSpace (diagram E f).toFlowCategoryDiagram t s)
          (y : CornerSpace E.toFlowCategoryDiagram (t.along f) (kappa E f t s)) => HEq x.1 y.1) =
        fun x y => y = Atlas.cornerHomeo E f t s x := by
      funext x y
      refine propext ⟨fun h => Subtype.ext (eq_of_heq h).symm, fun h => ?_⟩
      subst h
      exact HEq.rfl
    have key : ∀ R : CornerSpace (diagram E f).toFlowCategoryDiagram t s →
          CornerSpace E.toFlowCategoryDiagram (t.along f) (kappa E f t s) → Prop,
        R = (fun x y => y = Atlas.cornerHomeo E f t s x) →
        IsRestriction (Atlas.chartAtlas A f t s).atlas.toPre
          (A.atlas (t.along f) (kappa E f t s)).atlas.toPre (Atlas.idxEquiv A f t s) R
          (Atlas.chartSpace A f t s) :=
      fun R h => h ▸ Atlas.chartSpace_isRestriction A f t s
    exact key _ e
  h_level := fun t s I y => Atlas.chartSpace_level_val A f t s I y
  gen_act := fun _ _ _ => rfl
  gen_gr := rfl
  gen_a := rfl
  act_eq := fun g t x x' h => by
    obtain rfl : x = x' := eq_of_heq h
    exact pullAct_heq E f g t x
  strataAct_eq := fun g _ s => kappa_pullStrataAct E f g s
  barAct_eq := fun g t a _ haa =>
    (Atlas.barAct_heq A f g t a).trans (Atlas.barAct_base_congr A g rfl haa)
  chartAct_eq := fun g t s I y => Atlas.chartAct_heq A f g t s I y
  θ := fun t s x => pfib ω.toCoherentOrientationCore f t s x
  θ_ω := fun t hF _ x x' hxx' => by
    show HEq (pfib ω.toCoherentOrientationCore f t _ x
      (pomega ω.toCoherentOrientationCore f t hF x)) _
    rw [pfib_pomega]
    exact omegaAt_heq ω.toCoherentOrientationCore rfl _ _ _ (kappa_top f t hF) _ x' hxx'
  θ_act := fun g t hF hE x x' v v' z w hxx' hvv' hz hw =>
    Orient.thetaPb_pfib ω f g t hF x v hE x' v' hxx' hvv' z hz w hw
  θ_interior := fun t s I x y hf y' hf' hy' hb hb' φ hφs hφ χ hχs hχ hdim hn v ℓ => by
    have hchi : y' = TransportOrient.chi (Atlas.chartSpace_isRestriction A f t s) I y :=
      Subtype.ext hy'
    subst hchi
    refine (congrArg _ (TransportOrient.obsLineMap_eq_obsEq
      (Atlas.chartSpace_isRestriction A f t s) I φ hφs hφ hdim ℓ)).trans (Eq.trans ?_
      (TransportOrient.interiorLineMap_eq_chartEq (Atlas.chartSpace_isRestriction A f t s)
        (Atlas.cornerDim_eq E f t s) I y hb hb' χ hχs hχ hn _).symm)
    exact (TransportOrient.chartEq_pullbackIdentification
      (Atlas.chartSpace_isRestriction A f t s) (Atlas.cornerDim_eq E f t s)
      (ω.O (t.along f) (kappa E f t s)) (ω.isOrientation (t.along f) (kappa E f t s))
      I x y hf v ℓ).symm
  θ_boundary := fun t s I x y hf y' hf' hy' hb hb' φ hφs hφ χ hχs hχ hdim hn v ℓ => by
    have hchi : y' = TransportOrient.chi (Atlas.chartSpace_isRestriction A f t s) I y :=
      Subtype.ext hy'
    subst hchi
    refine (congrArg _ (TransportOrient.obsLineMap_eq_obsEq
      (Atlas.chartSpace_isRestriction A f t s) I φ hφs hφ hdim ℓ)).trans (Eq.trans ?_
      (TransportOrient.boundaryLineMap_eq_chartEq (Atlas.chartSpace_isRestriction A f t s)
        (Atlas.cornerDim_eq E f t s) I y hb hb' χ hχs hχ hn _).symm)
    exact (TransportOrient.chartEq_pullbackIdentification
      (Atlas.chartSpace_isRestriction A f t s) (Atlas.cornerDim_eq E f t s)
      (ω.O (t.along f) (kappa E f t s)) (ω.isOrientation (t.along f) (kappa E f t s))
      I x y hf v ℓ).symm

end ImplicitAtlas.Full.FA.ResolutionPullback
end
