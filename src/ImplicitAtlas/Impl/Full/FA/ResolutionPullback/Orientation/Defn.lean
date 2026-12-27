import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Orientation.Theta

/-!
The pullback `f^*ω` of equivariant coherent orientations along `f : Y → Z` (Pardon,
arXiv:1309.2370v6, Definition 7.2.6 (pullback) and Remark 7.5.4), its identification with `ω`,
and its compatibility with composition along faces of simplices.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

namespace ImplicitAtlas.Full.FA.ResolutionPullback.Orient

open CategoryTheory TopologicalSpace FlowFactors
open scoped TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.CornerAtlas
open ImplicitAtlas.Full.FA.ResolutionPullback ImplicitAtlas.Full.FA.ResolutionPullback.Diagram
open ImplicitAtlas.Full.FA.ResolutionPullback.CoreData
open ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient (obsEq phi mapsTo_homeo)

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
variable {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
variable (ω : CornerAtlas.EquivariantCoherentOrientation E A)
variable {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z)

theorem theta_section_pb (g : H) (t : FlowTriple (Generators.pullback f P))
    (h : (diagram E f).X.Supp t)
    (K : Set (CornerSpace (diagram E f).toFlowCategoryDiagram t
      (FModule.Strata.top (diagram E f).X t h)))
    (ν : ∀ x : ↥K, (pO ω.toCoherentOrientationCore f t
      (FModule.Strata.top (diagram E f).X t h)).fiber x.1)
    (hν : GA.IsSection (pO ω.toCoherentOrientationCore f t
      (FModule.Strata.top (diagram E f).X t h)) K ν)
    (K' : Set (CornerSpace (diagram E f).toFlowCategoryDiagram ((genAction E f).triple g t)
      (FModule.Strata.top (diagram E f).X _ ((diagram E f).suppAct g t h))))
    (μ : ∀ z : ↥K', (pO ω.toCoherentOrientationCore f ((genAction E f).triple g t)
      (FModule.Strata.top (diagram E f).X _ ((diagram E f).suppAct g t h))).fiber z.1)
    (hμ : ∀ z : ↥K', ∃ x : ↥K, (diagram E f).act g t x.1.val = z.1.val ∧
      HEq (μ z) (thetaPb ω f g t h x.1 (ν x))) :
    GA.IsSection (pO ω.toCoherentOrientationCore f ((genAction E f).triple g t)
      (FModule.Strata.top (diagram E f).X _ ((diagram E f).suppAct g t h))) K' μ := by
  let c := ω.toCoherentOrientationCore
  let D1 := datum c f t (FModule.Strata.top (diagram E f).X t h) (t.along f)
    (FModule.Strata.top E.X _ (suppAlong f t h)) rfl (heq_of_eq (kappa_top f t h))
  have hS2 : HEq (kappa E f ((genAction E f).triple g t)
        (FModule.Strata.top (diagram E f).X _ ((diagram E f).suppAct g t h)))
      (FModule.Strata.top E.X _ (E.suppAct g _ (suppAlong f t h))) :=
    (heq_of_eq (kappa_top f _ ((diagram E f).suppAct g t h))).trans
      (top_heq E.X (triple_along E f g t) _ (E.suppAct g _ (suppAlong f t h)))
  let D2 := datum c f ((genAction E f).triple g t)
    (FModule.Strata.top (diagram E f).X _ ((diagram E f).suppAct g t h))
    (E.gen.triple g (t.along f)) (FModule.Strata.top E.X _ (E.suppAct g _ (suppAlong f t h)))
    (triple_along E f g t) hS2
  obtain ⟨ν₁, r1, i1⟩ := exists_along c f t (FModule.Strata.top (diagram E f).X t h) rfl
    (heq_of_eq (kappa_top f t h)) D1.g D1.g_val K ν
  obtain ⟨μ₁, r2, i2⟩ := exists_along c f ((genAction E f).triple g t)
    (FModule.Strata.top (diagram E f).X _ ((diagram E f).suppAct g t h))
    (triple_along E f g t) hS2 D2.g D2.g_val K' μ
  refine i2.2 ?_
  refine ω.theta_pinned.theta_section g (t.along f) (suppAlong f t h) (D1.g.symm ⁻¹' K) ν₁
    (i1.1 hν) (D2.g.symm ⁻¹' K') μ₁ (fun z => ?_)
  obtain ⟨x, hx, hxμ⟩ := hμ ⟨D2.g.symm z.1, z.2⟩
  have hx1 : D1.g x.1 ∈ D1.g.symm ⁻¹' K := by
    show D1.g.symm (D1.g x.1) ∈ K
    rw [D1.g.symm_apply_apply]
    exact x.2
  have e1 : HEq ((diagram E f).act g t x.1.val) z.1.val := by
    rw [hx]
    have := D2.g_val (D2.g.symm z.1)
    rwa [D2.g.apply_symm_apply] at this
  have e2 : HEq ((diagram E f).act g t x.1.val) (E.act g (t.along f) (D1.g x.1).val) :=
    (pullAct_heq E f g t x.1.val).trans
      (heq_of_eq (congrArg _ (eq_of_heq (D1.g_val x.1))))
  refine ⟨⟨D1.g x.1, hx1⟩, eq_of_heq (e2.symm.trans e1), ?_⟩
  have hr2 := r2 ⟨D2.g.symm z.1, z.2⟩ z (D2.g.apply_symm_apply z.1).symm
  have hr1 := r1 x ⟨D1.g x.1, hx1⟩ rfl
  exact hr2.trans (thetaPb_pfib ω f g t h x.1 (ν x) (suppAlong f t h) (D1.g x.1) (ν₁ ⟨D1.g x.1, hx1⟩)
    (D1.g_val x.1) hr1.symm (D2.g.symm z.1) hx.symm (μ ⟨D2.g.symm z.1, z.2⟩) hxμ)

end ImplicitAtlas.Full.FA.ResolutionPullback.Orient

namespace ImplicitAtlas.Full.FA.ResolutionPullback

open CategoryTheory TopologicalSpace FlowFactors
open scoped TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.CornerAtlas
open ImplicitAtlas.Full.FA.ResolutionPullback.Diagram
open ImplicitAtlas.Full.FA.ResolutionPullback.CoreData

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
variable {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}

/-- The pullback `f^*ω` of equivariant coherent orientations (Definition 7.2.6). -/
def orientation (ω : CornerAtlas.EquivariantCoherentOrientation E A) {Y : SemiBase.{0}}
    (f : SemiBase.Hom Y Z) :
    CornerAtlas.EquivariantCoherentOrientation (diagram E f) (ResolutionPullback.atlas A f) where
  toCoherentOrientationCore := orientationCore ω.toCoherentOrientationCore f
  identification := Atlas.identification A f
  pinned := by
    have h := ω.pinned
    rw [ω.identification_eq] at h
    exact Orient.pinned_pullback ω.toCoherentOrientationCore f h
  continuous := Orient.continuous_pullback ω.toCoherentOrientationCore f ω.continuous
  θ := Orient.thetaPb ω f
  invariant := Orient.thetaPb_omega ω f
  identification_eq := rfl
  theta_pinned :=
    { theta_value := by
        intro g t h x I y foot I' hI' fm fminj fmc x' hx' foot' φ φinj φ0 φc v v' hv w w' hp
        refine Orient.theta_value_pb ω f g t (suppAlong f t h)
          (FModule.Strata.top (diagram E f).X t h) (kappa_top f t h)
          (FModule.Strata.top (diagram E f).X _ ((diagram E f).suppAct g t h))
          (Orient.strataAct_top (ResolutionPullback.atlas A f) g t h) x I y foot I' hI' fm fminj
          fmc x' hx' foot' φ φinj φ0 φc v v' ?_ w w' hp
        intro x0 v0 h1 h2
        obtain ⟨xv', hxp⟩ := x'
        dsimp only at hx'
        subst hx'
        have hv' : Orient.thetaPb ω f g t h x v = v' := eq_of_heq hv
        exact (Orient.thetaPb_pfib ω f g t h x v _ x0 v0 h1.symm h2.symm
          ⟨(diagram E f).act g t x.val, hxp⟩ rfl v' (heq_of_eq hv'.symm)).symm
      theta_section := fun g t h K ν hν K' μ hμ =>
        Orient.theta_section_pb ω f g t h K ν hν K' μ hμ }

end ImplicitAtlas.Full.FA.ResolutionPullback
end
