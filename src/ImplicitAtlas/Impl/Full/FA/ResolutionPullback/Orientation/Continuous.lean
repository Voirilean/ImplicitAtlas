import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Orientation.PinnedProd

/-!
The boundary, face and product isomorphisms of the pulled back data preserve local sections.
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

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
variable {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
variable (c : CoherentOrientationCore A.toCornerAtlas)
variable {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z)

/-- A family over `f*X` read on `X`: it is a section of the pulled back orientation sheaf exactly
when the transported family is a section. -/
theorem exists_along (t : FlowTriple (Generators.pullback f P)) (s : (diagram E f).X.Strata t)
    {T : FlowTriple P} {S : E.X.Strata T} (hT : t.along f = T) (hS : HEq (kappa E f t s) S)
    (g : CornerSpace (diagram E f).toFlowCategoryDiagram t s ≃ₜ
      CornerSpace E.toFlowCategoryDiagram T S)
    (hg : ∀ z, HEq z.val (g z).val)
    (K : Set (CornerSpace (diagram E f).toFlowCategoryDiagram t s))
    (ν : ∀ x : K, (pO c f t s).fiber x.1) :
    ∃ ν' : ∀ y : g.symm ⁻¹' K, (c.O T S).fiber y.1,
      (∀ (x : K) (y : g.symm ⁻¹' K), y.1 = g x.1 → HEq (ν' y) (pfib c f t s x.1 (ν x))) ∧
      (GA.IsSection (pO c f t s) K ν ↔ GA.IsSection (c.O T S) (g.symm ⁻¹' K) ν') := by
  subst hT
  obtain rfl := eq_of_heq hS
  obtain rfl : g = Atlas.cornerHomeo E f t s :=
    Homeomorph.ext fun z => Subtype.ext (eq_of_heq (hg z)).symm
  have key : ∀ (x : K) (y : (Atlas.cornerHomeo E f t s).symm ⁻¹' K),
      y.1 = Atlas.cornerHomeo E f t s x.1 →
      HEq (pfib c f t s ((Atlas.cornerHomeo E f t s).symm y.1)
        (ν ⟨(Atlas.cornerHomeo E f t s).symm y.1, y.2⟩)) (pfib c f t s x.1 (ν x)) := by
    rintro x ⟨y, hy⟩ h
    dsimp only at h
    subst h
    rfl
  refine ⟨fun y => pfib c f t s ((Atlas.cornerHomeo E f t s).symm y.1) (ν ⟨_, y.2⟩), key, ?_⟩
  exact TransportOrient.isSection_pullback_iff (Atlas.cornerHomeo E f t s)
    (c.O (t.along f) (kappa E f t s)) K ν _ _ (Homeomorph.image_eq_preimage _ _).symm
    (fun x y h => key x y h)

theorem continuous_pullback (hC : c.Continuous) : (orientationCore c f).Continuous where
  boundary_section := by
    intro t s s' h K ν hν
    obtain ⟨ν₁, r1, i1⟩ := exists_along c f t s rfl HEq.rfl (Atlas.cornerHomeo E f t s)
      (fun _ => HEq.rfl) K ν
    obtain ⟨μ₁, r2, i2⟩ := exists_along c f t s' rfl HEq.rfl (Atlas.cornerHomeo E f t s')
      (fun _ => HEq.rfl) {x : CornerSpace (diagram E f).toFlowCategoryDiagram t s' |
        (⟨x.1, le_trans x.2 h.1⟩ : CornerSpace (diagram E f).toFlowCategoryDiagram t s) ∈ K}
      (fun x => (orientationCore c f).boundaryIso t s s' h x.1.1 x.1.2
        (ν ⟨⟨x.1.1, le_trans x.1.2 h.1⟩, x.2⟩))
    refine i2.2 ?_
    have hb := hC.boundary_section (t.along f) (kappa E f t s) (kappa E f t s')
      (faceIncidence_along f h) _ ν₁ (i1.1 hν)
    refine Eq.mpr (congrArg (GA.IsSection (c.O (t.along f) (kappa E f t s')) _) ?_) hb
    funext y
    apply eq_of_heq
    refine (r2 ⟨(Atlas.cornerHomeo E f t s').symm y.1, y.2⟩ y rfl).trans ?_
    have hx : ((diagram E f).stratification t).level y.1.1 ≤ s' :=
      ((Atlas.cornerHomeo E f t s').symm y.1).2
    have e1 := r1 ⟨⟨y.1.1, le_trans hx h.1⟩, y.2⟩
      ⟨⟨y.1.1, le_trans y.1.2 (faceIncidence_along f h).1⟩, y.2⟩ rfl
    refine HEq.trans (heq_of_eq (LinearEquiv.apply_symm_apply _ _)) ?_
    exact heq_of_eq (congrArg _ (eq_of_heq e1).symm)
  face_section := by
    intro t k h0 hn h' K ν hν K' μ hμ
    let D1 := datum c f (t.omit k h0 hn) (FModule.Strata.top (diagram E f).X _ h')
      ((t.along f).omit k h0 hn) (FModule.Strata.top E.X _ (suppOmit f t k h0 hn h'))
      (FlowTriple.along_omit f t k h0 hn) (kappa_omit f t k h0 hn h')
    let D2 := datum c f t (omittedFace (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn h')
      (t.along f) (omittedFace (D := E.toFlowCategoryDiagram) (t.along f) k h0 hn
        (suppOmit f t k h0 hn h')) rfl (heq_of_eq (kappa_omittedFace f t k h0 hn h'))
    obtain ⟨ν₁, r1, i1⟩ := exists_along c f (t.omit k h0 hn)
      (FModule.Strata.top (diagram E f).X _ h') (FlowTriple.along_omit f t k h0 hn)
      (kappa_omit f t k h0 hn h') D1.g D1.g_val K ν
    obtain ⟨μ₁, r2, i2⟩ := exists_along c f t
      (omittedFace (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn h') rfl
      (heq_of_eq (kappa_omittedFace f t k h0 hn h')) D2.g D2.g_val K' μ
    refine i2.2 ?_
    refine hC.face_section (t.along f) k h0 hn (suppOmit f t k h0 hn h') _ ν₁ (i1.1 hν) _ μ₁ ?_
    intro z
    obtain ⟨x, hx1, hx2⟩ := hμ ⟨D2.g.symm z.1, z.2⟩
    have hg1 : D1.g x.1 = ptOmit f t k h0 hn h' x.1 :=
      Subtype.ext (eq_of_heq ((D1.g_val x.1).symm.trans (ptOmit_heq f t k h0 hn h' x.1)))
    have hm : D1.g x.1 ∈ D1.g.symm ⁻¹' K := by
      show D1.g.symm (D1.g x.1) ∈ K
      rw [Homeomorph.symm_apply_apply]
      exact x.2
    have hz : facePoint (D := E.toFlowCategoryDiagram) (t.along f) k h0 hn (D1.g x.1).val =
        z.1.val := by
      have e2 : HEq (D2.g.symm z.1).val z.1.val := by
        have h3 := D2.g_val (D2.g.symm z.1)
        rwa [D2.g.apply_symm_apply] at h3
      refine Eq.trans ?_ (eq_of_heq e2)
      refine Eq.trans ?_ hx1
      rw [hg1]
      exact (facePoint_along f t k h0 hn x.1.val).symm
    refine ⟨⟨D1.g x.1, hm⟩, hz, ?_⟩
    refine (r2 ⟨D2.g.symm z.1, z.2⟩ z (D2.g.apply_symm_apply _).symm).trans ?_
    have hw : D2.g.symm z.1 = ⟨facePoint (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn
          x.1.val, omittedFace_point_le (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn h'
          x.1⟩ := Subtype.ext hx1.symm
    refine (pfib_heq c f rfl HEq.rfl _ _ (heq_of_eq (congrArg Subtype.val hw)) _
      ((orientationCore c f).faceIso t k h0 hn h' x.1 (ν x)) hx2).trans ?_
    refine (pfib_pfaceIso c f t k h0 hn h' x.1 (ν x)).trans ?_
    refine faceIso_heq c rfl HEq.rfl h0 hn h0 hn _ _ _ _
      (heq_of_eq (congrArg Subtype.val hg1).symm) _ _ ?_
    exact (theta_heq c f _ _ (FlowTriple.along_omit f t k h0 hn) (kappa_omit f t k h0 hn h')
      x.1 (ptOmit f t k h0 hn h' x.1) (ptOmit_heq f t k h0 hn h' x.1) (ν x)).trans
      (r1 x ⟨D1.g x.1, hm⟩ rfl).symm
  prod_section := by
    intro t k q hl hr h₁ h₂ K₁ K₂ ν₁ ν₂ s1 s2 K' μ hμ
    let D1 := datum c f (t.left k q hl) (FModule.Strata.top (diagram E f).X _ h₁)
      ((t.along f).left k (castVertexAt f t.σ k q) (left_cond_along f t k q hl))
      (FModule.Strata.top E.X _ (suppLeft f t k q hl h₁))
      (FlowTriple.along_left f t k q hl) (kappa_left f t k q hl h₁)
    let D2 := datum c f (t.right k q hr) (FModule.Strata.top (diagram E f).X _ h₂)
      ((t.along f).right k (castVertexAt f t.σ k q) (right_cond_along f t k q hr))
      (FModule.Strata.top E.X _ (suppRight f t k q hr h₂))
      (FlowTriple.along_right f t k q hr) (kappa_right f t k q hr h₂)
    let D3 := datum c f t (productFace (D := (diagram E f).toFlowCategoryDiagram)
        t k q hl hr h₁ h₂)
      (t.along f) (productFace (D := E.toFlowCategoryDiagram) (t.along f) k
        (castVertexAt f t.σ k q) (left_cond_along f t k q hl) (right_cond_along f t k q hr)
        (suppLeft f t k q hl h₁) (suppRight f t k q hr h₂))
      rfl (heq_of_eq (kappa_productFace f t k q hl hr h₁ h₂))
    obtain ⟨ν₁', r1, i1⟩ := exists_along c f (t.left k q hl)
      (FModule.Strata.top (diagram E f).X _ h₁) (FlowTriple.along_left f t k q hl)
      (kappa_left f t k q hl h₁) D1.g D1.g_val K₁ ν₁
    obtain ⟨ν₂', r2, i2⟩ := exists_along c f (t.right k q hr)
      (FModule.Strata.top (diagram E f).X _ h₂) (FlowTriple.along_right f t k q hr)
      (kappa_right f t k q hr h₂) D2.g D2.g_val K₂ ν₂
    obtain ⟨μ₁, r3, i3⟩ := exists_along c f t
      (productFace (D := (diagram E f).toFlowCategoryDiagram) t k q hl hr h₁ h₂) rfl
      (heq_of_eq (kappa_productFace f t k q hl hr h₁ h₂)) D3.g D3.g_val K' μ
    refine i3.2 ?_
    refine hC.prod_section (t.along f) k (castVertexAt f t.σ k q) (left_cond_along f t k q hl)
      (right_cond_along f t k q hr) (suppLeft f t k q hl h₁) (suppRight f t k q hr h₂)
      _ _ ν₁' ν₂' (i1.1 s1) (i2.1 s2) _ μ₁ ?_
    intro z
    obtain ⟨x, y, hxy, hx2⟩ := hμ ⟨D3.g.symm z.1, z.2⟩
    have hg1 : D1.g x.1 = ptLeft f t k q hl h₁ x.1 :=
      Subtype.ext (eq_of_heq ((D1.g_val x.1).symm.trans (ptLeft_heq f t k q hl h₁ x.1)))
    have hg2 : D2.g y.1 = ptRight f t k q hr h₂ y.1 :=
      Subtype.ext (eq_of_heq ((D2.g_val y.1).symm.trans (ptRight_heq f t k q hr h₂ y.1)))
    have hm1 : D1.g x.1 ∈ D1.g.symm ⁻¹' K₁ := by
      show D1.g.symm (D1.g x.1) ∈ K₁
      rw [Homeomorph.symm_apply_apply]
      exact x.2
    have hm2 : D2.g y.1 ∈ D2.g.symm ⁻¹' K₂ := by
      show D2.g.symm (D2.g y.1) ∈ K₂
      rw [Homeomorph.symm_apply_apply]
      exact y.2
    have hz : prodPoint (D := E.toFlowCategoryDiagram) (t.along f) k (castVertexAt f t.σ k q)
        (left_cond_along f t k q hl) (right_cond_along f t k q hr) (D1.g x.1).val
        (D2.g y.1).val = z.1.val := by
      have e2 : HEq (D3.g.symm z.1).val z.1.val := by
        have h3 := D3.g_val (D3.g.symm z.1)
        rwa [D3.g.apply_symm_apply] at h3
      refine Eq.trans ?_ (eq_of_heq e2)
      refine Eq.trans ?_ hxy
      rw [hg1, hg2]
      exact (prodPoint_along f t k q hl hr x.1.val y.1.val).symm
    refine ⟨⟨D1.g x.1, hm1⟩, ⟨D2.g y.1, hm2⟩, hz, ?_⟩
    refine (r3 ⟨D3.g.symm z.1, z.2⟩ z (D3.g.apply_symm_apply _).symm).trans ?_
    have hw : D3.g.symm z.1 = ⟨prodPoint (D := (diagram E f).toFlowCategoryDiagram) t k q hl hr
          x.1.val y.1.val, productFace_point_le (D := (diagram E f).toFlowCategoryDiagram)
          t k q hl hr h₁ h₂ x.1 y.1⟩ := Subtype.ext hxy.symm
    refine (pfib_heq c f rfl HEq.rfl _ _ (heq_of_eq (congrArg Subtype.val hw)) _
      ((orientationCore c f).prodIso t k q hl hr h₁ h₂ x.1 y.1 (ν₁ x ⊗ₜ[ℤ] ν₂ y)) hx2).trans ?_
    refine (pfib_pprodIso c f t k q hl hr h₁ h₂ x.1 y.1 (ν₁ x) (ν₂ y)).trans ?_
    refine prodIso_heq c rfl HEq.rfl HEq.rfl _ _ _ _ _ _ _ _ _ _
      (heq_of_eq (congrArg Subtype.val hg1).symm) _ _
      (heq_of_eq (congrArg Subtype.val hg2).symm) _ _ ?_ _ _ ?_
    · exact (theta_heq c f _ _ (FlowTriple.along_left f t k q hl) (kappa_left f t k q hl h₁)
        x.1 (ptLeft f t k q hl h₁ x.1) (ptLeft_heq f t k q hl h₁ x.1) (ν₁ x)).trans
        (r1 x ⟨D1.g x.1, hm1⟩ rfl).symm
    · exact (theta_heq c f _ _ (FlowTriple.along_right f t k q hr) (kappa_right f t k q hr h₂)
        y.1 (ptRight f t k q hr h₂ y.1) (ptRight_heq f t k q hr h₂ y.1) (ν₂ y)).trans
        (r2 y ⟨D2.g y.1, hm2⟩ rfl).symm

end ImplicitAtlas.Full.FA.ResolutionPullback.Orient
end
