import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Orientation.PinnedFace

/-!
The product isomorphisms of the pulled back data are pinned by the product chart maps of `f*A`.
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
variable (c : CoherentOrientationCore A.toCornerAtlas)
variable {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z)

private theorem vdim_prod' {T X X' : FlowTriple (Generators.pullback f P)}
    (d : ProdDatum T X X') : T.vdim = X.vdim + X'.vdim + 1 := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  unfold FlowTriple.vdim
  rw [AugmentedFlow.grade_total (T.left_p_total k q hl),
    AugmentedFlow.grade_total (T.left_q_total k q hl),
    AugmentedFlow.grade_total (T.right_p_total k q hr),
    AugmentedFlow.grade_total (T.right_q_total k q hr),
    FlowTriple.left_n, FlowTriple.right_n]
  have := k.isLt
  omega

theorem cross_transport' (l : HA.RelativeShuffleLeibniz ℤ) {U V U' V' : Type}
    [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace U'] [TopologicalSpace V']
    (e1 : U ≃ₜ U') (e2 : V ≃ₜ V') (x : U) (y : V) (x' : U') (y' : V') (hx : e1 x = x')
    (hy : e2 y = y') {p q p' q' : ℕ} (hp : p' = p) (hq : q' = q)
    (a : HA.pointH ℤ x p) (b : HA.pointH ℤ y q) (a' : HA.pointH ℤ x' p')
    (b' : HA.pointH ℤ y' q')
    (ha : HEq a' (HA.pointMap ℤ x x' p ⟨e1, e1.continuous⟩ (mapsTo_homeo e1 x x' hx) a))
    (hb : HEq b' (HA.pointMap ℤ y y' q ⟨e2, e2.continuous⟩ (mapsTo_homeo e2 y y' hy) b)) :
    HEq (HA.pointCrossBilinear ℤ l x' y' p' q' a' b')
      (HA.pointMap ℤ (x, y) (x', y') (p + q)
        ⟨e1.prodCongr e2, (e1.prodCongr e2).continuous⟩
        (mapsTo_homeo (e1.prodCongr e2) (x, y) (x', y') (Prod.ext hx hy))
        (HA.pointCrossBilinear ℤ l x y p q a b)) := by
  subst hx hy
  exact cross_transport l e1 e2 x y hp hq a b a' b' ha hb

theorem pinned_prod (hP : c.Pinned A.identification) (l : HA.RelativeShuffleLeibniz ℤ)
    (t : FlowTriple (Generators.pullback f P)) (k : Fin (t.n + 1))
    (q : (Generators.pullback f P).gen (Y.vertexAt t.σ k))
    (hl : 0 < k.val ∨ (Generators.pullback f P).action _ t.p <
      (Generators.pullback f P).action _ q)
    (hr : k.val < t.n ∨ (Generators.pullback f P).action _ q <
      (Generators.pullback f P).action _ t.q)
    (h₁ : (diagram E f).X.Supp (t.left k q hl)) (h₂ : (diagram E f).X.Supp (t.right k q hr))
    (x : CornerSpace (diagram E f).toFlowCategoryDiagram (t.left k q hl)
      (FModule.Strata.top (diagram E f).X _ h₁))
    (x' : CornerSpace (diagram E f).toFlowCategoryDiagram (t.right k q hr)
      (FModule.Strata.top (diagram E f).X _ h₂))
    (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (Atlas.index A f)
      (t.left k q hl) (FModule.Strata.top (diagram E f).X _ h₁)))
    (J : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (Atlas.index A f)
      (t.right k q hr) (FModule.Strata.top (diagram E f).X _ h₂)))
    (y : (Atlas.chartAtlas A f (t.left k q hl)
      (FModule.Strata.top (diagram E f).X _ h₁)).atlas.Regular I)
    (y' : (Atlas.chartAtlas A f (t.right k q hr)
      (FModule.Strata.top (diagram E f).X _ h₂)).atlas.Regular J)
    (foot : GA.Foot (Atlas.chartAtlas A f (t.left k q hl)
        (FModule.Strata.top (diagram E f).X _ h₁)).atlas.transitions ∅ I y.val
      ((Atlas.chartAtlas A f (t.left k q hl)
        (FModule.Strata.top (diagram E f).X _ h₁)).atlas.base x))
    (foot' : GA.Foot (Atlas.chartAtlas A f (t.right k q hr)
        (FModule.Strata.top (diagram E f).X _ h₂)).atlas.transitions ∅ J y'.val
      ((Atlas.chartAtlas A f (t.right k q hr)
        (FModule.Strata.top (diagram E f).X _ h₂)).atlas.base x'))
    (fm : C((Atlas.chartAtlas A f (t.left k q hl)
        (FModule.Strata.top (diagram E f).X _ h₁)).atlas.Regular I ×
      (Atlas.chartAtlas A f (t.right k q hr)
        (FModule.Strata.top (diagram E f).X _ h₂)).atlas.Regular J,
      (Atlas.chartAtlas A f t (productFace (D := (diagram E f).toFlowCategoryDiagram)
        t k q hl hr h₁ h₂)).atlas.Regular
        ((I.disjSum J).image (prodIdx (D := (diagram E f).toFlowCategoryDiagram)
          (Atlas.index A f) ⟨k, q, hl, hr, rfl, rfl⟩
          (FModule.Strata.top (diagram E f).X _ h₁) (FModule.Strata.top (diagram E f).X _ h₂)))))
    (fminj : Function.Injective fm)
    (fmc : ∀ p, (fm p).val = Atlas.prodChart A f ⟨k, q, hl, hr, rfl, rfl⟩
      (FModule.Strata.top (diagram E f).X _ h₁) (FModule.Strata.top (diagram E f).X _ h₂) I J
      (p.1.val, p.2.val))
    (foot₃ : GA.Foot (Atlas.chartAtlas A f t (productFace
        (D := (diagram E f).toFlowCategoryDiagram) t k q hl hr h₁ h₂)).atlas.transitions ∅
      ((I.disjSum J).image (prodIdx (D := (diagram E f).toFlowCategoryDiagram)
        (Atlas.index A f) ⟨k, q, hl, hr, rfl, rfl⟩
        (FModule.Strata.top (diagram E f).X _ h₁) (FModule.Strata.top (diagram E f).X _ h₂)))
      (fm (y, y')).val
      ((Atlas.chartAtlas A f t (productFace (D := (diagram E f).toFlowCategoryDiagram)
        t k q hl hr h₁ h₂)).atlas.base
        ⟨prodPoint (D := (diagram E f).toFlowCategoryDiagram) t k q hl hr x.val x'.val,
          productFace_point_le (D := (diagram E f).toFlowCategoryDiagram) t k q hl hr h₁ h₂ x x'⟩))
    (φ : C(GA.E (Atlas.chartAtlas A f (t.left k q hl)
        (FModule.Strata.top (diagram E f).X _ h₁)).atlas.lab I ×
      GA.E (Atlas.chartAtlas A f (t.right k q hr)
        (FModule.Strata.top (diagram E f).X _ h₂)).atlas.lab J,
      GA.E (Atlas.chartAtlas A f t (productFace (D := (diagram E f).toFlowCategoryDiagram)
        t k q hl hr h₁ h₂)).atlas.lab
        ((I.disjSum J).image (prodIdx (D := (diagram E f).toFlowCategoryDiagram)
          (Atlas.index A f) ⟨k, q, hl, hr, rfl, rfl⟩
          (FModule.Strata.top (diagram E f).X _ h₁) (FModule.Strata.top (diagram E f).X _ h₂)))))
    (hφ : ObsMatchesProd (Atlas.chartAtlas A f (t.left k q hl)
        (FModule.Strata.top (diagram E f).X _ h₁)).atlas.lab
      (Atlas.chartAtlas A f (t.right k q hr)
        (FModule.Strata.top (diagram E f).X _ h₂)).atlas.lab
      (Atlas.chartAtlas A f t (productFace (D := (diagram E f).toFlowCategoryDiagram)
        t k q hl hr h₁ h₂)).atlas.lab
      (prodIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f)
        ⟨k, q, hl, hr, rfl, rfl⟩
        (FModule.Strata.top (diagram E f).X _ h₁) (FModule.Strata.top (diagram E f).X _ h₂)) I J φ)
    (v : ↥((pO c f (t.left k q hl) (FModule.Strata.top (diagram E f).X _ h₁)).fiber x))
    (v' : ↥((pO c f (t.right k q hr) (FModule.Strata.top (diagram E f).X _ h₂)).fiber x'))
    (w : ↥(GA.ObsLine (Atlas.chartAtlas A f (t.left k q hl)
      (FModule.Strata.top (diagram E f).X _ h₁)).atlas.lab I ℤ))
    (w' : ↥(GA.ObsLine (Atlas.chartAtlas A f (t.right k q hr)
      (FModule.Strata.top (diagram E f).X _ h₂)).atlas.lab J ℤ))
    (W : ↥(GA.ObsLine (Atlas.chartAtlas A f t (productFace
        (D := (diagram E f).toFlowCategoryDiagram) t k q hl hr h₁ h₂)).atlas.lab
      ((I.disjSum J).image (prodIdx (D := (diagram E f).toFlowCategoryDiagram)
        (Atlas.index A f) ⟨k, q, hl, hr, rfl, rfl⟩
        (FModule.Strata.top (diagram E f).X _ h₁) (FModule.Strata.top (diagram E f).X _ h₂))) ℤ))
    (hW : PushesTo φ (0, 0) 0
        (HA.pointCrossBilinear ℤ l (0 : GA.E (Atlas.chartAtlas A f (t.left k q hl)
            (FModule.Strata.top (diagram E f).X _ h₁)).atlas.lab I)
          (0 : GA.E (Atlas.chartAtlas A f (t.right k q hr)
            (FModule.Strata.top (diagram E f).X _ h₂)).atlas.lab J)
          (GA.dimE _ I) (GA.dimE _ J) w w')
        (m := GA.dimE (Atlas.chartAtlas A f t (productFace
            (D := (diagram E f).toFlowCategoryDiagram) t k q hl hr h₁ h₂)).atlas.lab
          ((I.disjSum J).image (prodIdx (D := (diagram E f).toFlowCategoryDiagram)
            (Atlas.index A f) ⟨k, q, hl, hr, rfl, rfl⟩
            (FModule.Strata.top (diagram E f).X _ h₁)
            (FModule.Strata.top (diagram E f).X _ h₂)))) W) :
    GermProd l fm y y'
      (paritySign (GA.dimE (Atlas.chartAtlas A f (t.left k q hl)
          (FModule.Strata.top (diagram E f).X _ h₁)).atlas.lab I *
        cornerDim (diagram E f).toFlowCategoryDiagram (t.right k q hr)
          (FModule.Strata.top (diagram E f).X _ h₂)))
      ((orientationCore c f).isOrientation (t.left k q hl) _ I x y foot v w)
      ((orientationCore c f).isOrientation (t.right k q hr) _ J x' y' foot' v' w')
      ((orientationCore c f).isOrientation t
        (productFace (D := (diagram E f).toFlowCategoryDiagram) t k q hl hr h₁ h₂) _
        ⟨prodPoint (D := (diagram E f).toFlowCategoryDiagram) t k q hl hr x.val x'.val,
          productFace_point_le (D := (diagram E f).toFlowCategoryDiagram) t k q hl hr h₁ h₂ x x'⟩
        (fm (y, y')) foot₃ ((orientationCore c f).prodIso t k q hl hr h₁ h₂ x x' (v ⊗ₜ v')) W) := by
  let D1 := datum c f (t.left k q hl) (FModule.Strata.top (diagram E f).X _ h₁)
    ((t.along f).left k (castVertexAt f t.σ k q) (left_cond_along f t k q hl))
    (FModule.Strata.top E.X _ (suppLeft f t k q hl h₁))
    (FlowTriple.along_left f t k q hl) (kappa_left f t k q hl h₁)
  let D2 := datum c f (t.right k q hr) (FModule.Strata.top (diagram E f).X _ h₂)
    ((t.along f).right k (castVertexAt f t.σ k q) (right_cond_along f t k q hr))
    (FModule.Strata.top E.X _ (suppRight f t k q hr h₂))
    (FlowTriple.along_right f t k q hr) (kappa_right f t k q hr h₂)
  let D3 := datum c f t (productFace (D := (diagram E f).toFlowCategoryDiagram) t k q hl hr h₁ h₂)
    (t.along f) (productFace (D := E.toFlowCategoryDiagram) (t.along f) k (castVertexAt f t.σ k q)
      (left_cond_along f t k q hl) (right_cond_along f t k q hr) (suppLeft f t k q hl h₁)
      (suppRight f t k q hr h₂))
    rfl (heq_of_eq (kappa_productFace f t k q hl hr h₁ h₂))
  have hg1 : D1.g x = ptLeft f t k q hl h₁ x :=
    Subtype.ext (eq_of_heq ((D1.g_val x).symm.trans (ptLeft_heq f t k q hl h₁ x)))
  have hg2 : D2.g x' = ptRight f t k q hr h₂ x' :=
    Subtype.ext (eq_of_heq ((D2.g_val x').symm.trans (ptRight_heq f t k q hr h₂ x')))
  have hfp : D3.g ⟨prodPoint (D := (diagram E f).toFlowCategoryDiagram) t k q hl hr x.val x'.val,
        productFace_point_le (D := (diagram E f).toFlowCategoryDiagram) t k q hl hr h₁ h₂ x x'⟩ =
      ⟨prodPoint (D := E.toFlowCategoryDiagram) (t.along f) k (castVertexAt f t.σ k q)
          (left_cond_along f t k q hl) (right_cond_along f t k q hr) (D1.g x).val (D2.g x').val,
        productFace_point_le (D := E.toFlowCategoryDiagram) (t.along f) k
          (castVertexAt f t.σ k q) (left_cond_along f t k q hl) (right_cond_along f t k q hr)
          (suppLeft f t k q hl h₁) (suppRight f t k q hr h₂) (D1.g x) (D2.g x')⟩ := by
    refine Subtype.ext (eq_of_heq ((D3.g_val _).symm.trans (heq_of_eq ?_)))
    change prodPoint (D := (diagram E f).toFlowCategoryDiagram) t k q hl hr x.val x'.val =
      prodPoint (D := E.toFlowCategoryDiagram) (t.along f) k (castVertexAt f t.σ k q)
        (left_cond_along f t k q hl) (right_cond_along f t k q hr) (D1.g x).val (D2.g x').val
    rw [hg1, hg2]
    exact prodPoint_along f t k q hl hr x.val x'.val
  have hidx : ∀ a, prodIdx (D := E.toFlowCategoryDiagram) A.index
        (⟨k, castVertexAt f t.σ k q, left_cond_along f t k q hl, right_cond_along f t k q hr,
          rfl, rfl⟩ : ProdDatum (t.along f)
            ((t.along f).left k (castVertexAt f t.σ k q) (left_cond_along f t k q hl))
            ((t.along f).right k (castVertexAt f t.σ k q) (right_cond_along f t k q hr)))
        (FModule.Strata.top E.X _ (suppLeft f t k q hl h₁))
        (FModule.Strata.top E.X _ (suppRight f t k q hr h₂)) (Sum.map D1.r D2.r a) =
      D3.r (prodIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f)
        ⟨k, q, hl, hr, rfl, rfl⟩ (FModule.Strata.top (diagram E f).X _ h₁)
        (FModule.Strata.top (diagram E f).X _ h₂) a) := fun a =>
    prod_idx (c := c) (f := f)
      (⟨k, q, hl, hr, rfl, rfl⟩ : ProdDatum t (t.left k q hl) (t.right k q hr))
      (⟨k, castVertexAt f t.σ k q, left_cond_along f t k q hl, right_cond_along f t k q hr,
        rfl, rfl⟩ : ProdDatum (t.along f)
          ((t.along f).left k (castVertexAt f t.σ k q) (left_cond_along f t k q hl))
          ((t.along f).right k (castVertexAt f t.σ k q) (right_cond_along f t k q hr)))
      (FlowTriple.along_left f t k q hl) (FlowTriple.along_right f t k q hr) rfl HEq.rfl
      D1 D2 D3 a
  have hK : ((I.image D1.r).disjSum (J.image D2.r)).image (prodIdx (D := E.toFlowCategoryDiagram)
        A.index (⟨k, castVertexAt f t.σ k q, left_cond_along f t k q hl,
          right_cond_along f t k q hr, rfl, rfl⟩ : ProdDatum (t.along f)
            ((t.along f).left k (castVertexAt f t.σ k q) (left_cond_along f t k q hl))
            ((t.along f).right k (castVertexAt f t.σ k q) (right_cond_along f t k q hr)))
        (FModule.Strata.top E.X _ (suppLeft f t k q hl h₁))
        (FModule.Strata.top E.X _ (suppRight f t k q hr h₂))) =
      ((I.disjSum J).image (prodIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f)
        ⟨k, q, hl, hr, rfl, rfl⟩ (FModule.Strata.top (diagram E f).X _ h₁)
        (FModule.Strata.top (diagram E f).X _ h₂))).image D3.r := by
    rw [Atlas.disjSum_image_map, Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun a _ => hidx a
  let L1 := LineIso.ofRestriction D1.hr D1.hd I (I.image D1.r) rfl
  let L2 := LineIso.ofRestriction D2.hr D2.hd J (J.image D2.r) rfl
  let L3 := LineIso.ofRestriction D3.hr D3.hd _ _ hK
  have hm1 : ∀ a, a ∈ I ↔ D1.r a ∈ I.image D1.r := TransportOrient.memI I
  have hm2 : ∀ a, a ∈ J ↔ D2.r a ∈ J.image D2.r := TransportOrient.memI J
  have hm3 : ∀ a, a ∈ (I.disjSum J).image (prodIdx (D := (diagram E f).toFlowCategoryDiagram)
        (Atlas.index A f) ⟨k, q, hl, hr, rfl, rfl⟩ (FModule.Strata.top (diagram E f).X _ h₁)
        (FModule.Strata.top (diagram E f).X _ h₂)) ↔
      D3.r a ∈ ((I.image D1.r).disjSum (J.image D2.r)).image (prodIdx
        (D := E.toFlowCategoryDiagram) A.index (⟨k, castVertexAt f t.σ k q,
          left_cond_along f t k q hl, right_cond_along f t k q hr, rfl, rfl⟩ :
          ProdDatum (t.along f)
            ((t.along f).left k (castVertexAt f t.σ k q) (left_cond_along f t k q hl))
            ((t.along f).right k (castVertexAt f t.σ k q) (right_cond_along f t k q hr)))
        (FModule.Strata.top E.X _ (suppLeft f t k q hl h₁))
        (FModule.Strata.top E.X _ (suppRight f t k q hr h₂))) := by
    intro a
    rw [hK]
    exact TransportOrient.memI _ a
  let fE : C((A.atlas ((t.along f).left k (castVertexAt f t.σ k q) (left_cond_along f t k q hl))
        (FModule.Strata.top E.X _ (suppLeft f t k q hl h₁))).atlas.Regular (I.image D1.r) ×
      (A.atlas ((t.along f).right k (castVertexAt f t.σ k q) (right_cond_along f t k q hr))
        (FModule.Strata.top E.X _ (suppRight f t k q hr h₂))).atlas.Regular (J.image D2.r),
      (A.atlas (t.along f) (productFace (D := E.toFlowCategoryDiagram) (t.along f) k
        (castVertexAt f t.σ k q) (left_cond_along f t k q hl) (right_cond_along f t k q hr)
        (suppLeft f t k q hl h₁) (suppRight f t k q hr h₂))).atlas.Regular
        (((I.image D1.r).disjSum (J.image D2.r)).image (prodIdx (D := E.toFlowCategoryDiagram)
          A.index (⟨k, castVertexAt f t.σ k q, left_cond_along f t k q hl,
            right_cond_along f t k q hr, rfl, rfl⟩ : ProdDatum (t.along f)
              ((t.along f).left k (castVertexAt f t.σ k q) (left_cond_along f t k q hl))
              ((t.along f).right k (castVertexAt f t.σ k q) (right_cond_along f t k q hr)))
          (FModule.Strata.top E.X _ (suppLeft f t k q hl h₁))
          (FModule.Strata.top E.X _ (suppRight f t k q hr h₂))))) :=
    ⟨fun z => L3.chi (fm (L1.chi.symm z.1, L2.chi.symm z.2)),
      L3.chi.continuous.comp (fm.continuous.comp
        ((L1.chi.symm.continuous.comp continuous_fst).prod_mk
          (L2.chi.symm.continuous.comp continuous_snd)))⟩
  have sq : ∀ p : (Atlas.chartAtlas A f (t.left k q hl)
        (FModule.Strata.top (diagram E f).X _ h₁)).atlas.Regular I ×
      (Atlas.chartAtlas A f (t.right k q hr)
        (FModule.Strata.top (diagram E f).X _ h₂)).atlas.Regular J,
      fE (L1.chi p.1, L2.chi p.2) = L3.chi (fm p) := fun p => by
    change L3.chi (fm (L1.chi.symm (L1.chi p.1), L2.chi.symm (L2.chi p.2))) = _
    rw [L1.chi.symm_apply_apply, L2.chi.symm_apply_apply]
  have finj : Function.Injective fE := by
    intro a b e
    have h := fminj (L3.chi.injective e)
    exact Prod.ext (L1.chi.symm.injective (Prod.ext_iff.1 h).1)
      (L2.chi.symm.injective (Prod.ext_iff.1 h).2)
  have fcompat : ∀ p, (fE p).val = A.identification.prod
      (⟨k, castVertexAt f t.σ k q, left_cond_along f t k q hl, right_cond_along f t k q hr,
        rfl, rfl⟩ : ProdDatum (t.along f)
          ((t.along f).left k (castVertexAt f t.σ k q) (left_cond_along f t k q hl))
          ((t.along f).right k (castVertexAt f t.σ k q) (right_cond_along f t k q hr)))
      (FModule.Strata.top E.X _ (suppLeft f t k q hl h₁))
      (FModule.Strata.top E.X _ (suppRight f t k q hr h₂)) (I.image D1.r) (J.image D2.r)
      (p.1.val, p.2.val) := by
    rintro ⟨a, b⟩
    obtain ⟨z1, rfl⟩ := L1.chi.surjective a
    obtain ⟨z2, rfl⟩ := L2.chi.surjective b
    rw [sq (z1, z2)]
    have e1 : (L1.chi z1).val = D1.h I z1.val :=
      eq_of_heq (LineIso.ofRestriction_chi D1.hr D1.hd I _ rfl z1)
    have e2 : (L2.chi z2).val = D2.h J z2.val :=
      eq_of_heq (LineIso.ofRestriction_chi D2.hr D2.hd J _ rfl z2)
    dsimp only
    rw [e1, e2]
    refine eq_of_heq ((LineIso.ofRestriction_chi D3.hr D3.hd _ _ hK (fm (z1, z2))).trans ?_)
    rw [fmc (z1, z2)]
    exact prod_compat
      (⟨k, q, hl, hr, rfl, rfl⟩ : ProdDatum t (t.left k q hl) (t.right k q hr))
      (⟨k, castVertexAt f t.σ k q, left_cond_along f t k q hl, right_cond_along f t k q hr,
        rfl, rfl⟩ : ProdDatum (t.along f)
          ((t.along f).left k (castVertexAt f t.σ k q) (left_cond_along f t k q hl))
          ((t.along f).right k (castVertexAt f t.σ k q) (right_cond_along f t k q hr)))
      (FlowTriple.along_left f t k q hl) (FlowTriple.along_right f t k q hr) rfl HEq.rfl
      (kappa_left f t k q hl h₁) (kappa_right f t k q hr h₂) D1 D2 D3 I J (z1.val, z2.val)
  have footE := ofRestriction_foot D1.hr D1.hd I (I.image D1.r) rfl x y foot
  have foot'E := ofRestriction_foot D2.hr D2.hd J (J.image D2.r) rfl x' y' foot'
  have foot₃E : GA.Foot (A.atlas (t.along f) (productFace (D := E.toFlowCategoryDiagram)
        (t.along f) k (castVertexAt f t.σ k q) (left_cond_along f t k q hl)
        (right_cond_along f t k q hr) (suppLeft f t k q hl h₁)
        (suppRight f t k q hr h₂))).atlas.transitions ∅
      (((I.image D1.r).disjSum (J.image D2.r)).image (prodIdx (D := E.toFlowCategoryDiagram)
        A.index (⟨k, castVertexAt f t.σ k q, left_cond_along f t k q hl,
          right_cond_along f t k q hr, rfl, rfl⟩ : ProdDatum (t.along f)
            ((t.along f).left k (castVertexAt f t.σ k q) (left_cond_along f t k q hl))
            ((t.along f).right k (castVertexAt f t.σ k q) (right_cond_along f t k q hr)))
        (FModule.Strata.top E.X _ (suppLeft f t k q hl h₁))
        (FModule.Strata.top E.X _ (suppRight f t k q hr h₂))))
      (fE (L1.chi y, L2.chi y')).val
      ((A.atlas (t.along f) (productFace (D := E.toFlowCategoryDiagram)
        (t.along f) k (castVertexAt f t.σ k q) (left_cond_along f t k q hl)
        (right_cond_along f t k q hr) (suppLeft f t k q hl h₁)
        (suppRight f t k q hr h₂))).atlas.base
        ⟨prodPoint (D := E.toFlowCategoryDiagram) (t.along f) k (castVertexAt f t.σ k q)
            (left_cond_along f t k q hl) (right_cond_along f t k q hr) (D1.g x).val (D2.g x').val,
          productFace_point_le (D := E.toFlowCategoryDiagram) (t.along f) k
            (castVertexAt f t.σ k q) (left_cond_along f t k q hl) (right_cond_along f t k q hr)
            (suppLeft f t k q hl h₁) (suppRight f t k q hr h₂) (D1.g x) (D2.g x')⟩) := by
    rw [sq (y, y'), ← hfp]
    exact ofRestriction_foot D3.hr D3.hd _ _ hK _ (fm (y, y')) foot₃
  let p1 := phi D1.hr hm1
  let p2 := phi D2.hr hm2
  let p3 := phi D3.hr hm3
  let φE : C(GA.E (A.atlas ((t.along f).left k (castVertexAt f t.σ k q)
        (left_cond_along f t k q hl))
        (FModule.Strata.top E.X _ (suppLeft f t k q hl h₁))).atlas.lab (I.image D1.r) ×
      GA.E (A.atlas ((t.along f).right k (castVertexAt f t.σ k q)
        (right_cond_along f t k q hr))
        (FModule.Strata.top E.X _ (suppRight f t k q hr h₂))).atlas.lab (J.image D2.r),
      GA.E (A.atlas (t.along f) (productFace (D := E.toFlowCategoryDiagram) (t.along f) k
        (castVertexAt f t.σ k q) (left_cond_along f t k q hl) (right_cond_along f t k q hr)
        (suppLeft f t k q hl h₁) (suppRight f t k q hr h₂))).atlas.lab
        (((I.image D1.r).disjSum (J.image D2.r)).image (prodIdx (D := E.toFlowCategoryDiagram)
          A.index (⟨k, castVertexAt f t.σ k q, left_cond_along f t k q hl,
            right_cond_along f t k q hr, rfl, rfl⟩ : ProdDatum (t.along f)
              ((t.along f).left k (castVertexAt f t.σ k q) (left_cond_along f t k q hl))
              ((t.along f).right k (castVertexAt f t.σ k q) (right_cond_along f t k q hr)))
          (FModule.Strata.top E.X _ (suppLeft f t k q hl h₁))
          (FModule.Strata.top E.X _ (suppRight f t k q hr h₂))))) :=
    ⟨fun u => p3 (φ (p1.symm u.1, p2.symm u.2)), p3.continuous.comp (φ.continuous.comp
      ((p1.symm.continuous.comp continuous_fst).prod_mk
        (p2.symm.continuous.comp continuous_snd)))⟩
  have hφE : ObsMatchesProd (A.atlas ((t.along f).left k (castVertexAt f t.σ k q)
        (left_cond_along f t k q hl))
        (FModule.Strata.top E.X _ (suppLeft f t k q hl h₁))).atlas.lab
      (A.atlas ((t.along f).right k (castVertexAt f t.σ k q) (right_cond_along f t k q hr))
        (FModule.Strata.top E.X _ (suppRight f t k q hr h₂))).atlas.lab
      (A.atlas (t.along f) (productFace (D := E.toFlowCategoryDiagram) (t.along f) k
        (castVertexAt f t.σ k q) (left_cond_along f t k q hl) (right_cond_along f t k q hr)
        (suppLeft f t k q hl h₁) (suppRight f t k q hr h₂))).atlas.lab
      (prodIdx (D := E.toFlowCategoryDiagram) A.index (⟨k, castVertexAt f t.σ k q,
        left_cond_along f t k q hl, right_cond_along f t k q hr, rfl, rfl⟩ :
          ProdDatum (t.along f)
            ((t.along f).left k (castVertexAt f t.σ k q) (left_cond_along f t k q hl))
            ((t.along f).right k (castVertexAt f t.σ k q) (right_cond_along f t k q hr)))
        (FModule.Strata.top E.X _ (suppLeft f t k q hl h₁))
        (FModule.Strata.top E.X _ (suppRight f t k q hr h₂)))
      (I.image D1.r) (J.image D2.r) φE :=
    obsMatchesProd_transport _ _ _ _ _ _ D1.r D2.r D3.r
      (prodIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f)
        ⟨k, q, hl, hr, rfl, rfl⟩ (FModule.Strata.top (diagram E f).X _ h₁)
        (FModule.Strata.top (diagram E f).X _ h₂))
      (prodIdx (D := E.toFlowCategoryDiagram) A.index (⟨k, castVertexAt f t.σ k q,
        left_cond_along f t k q hl, right_cond_along f t k q hr, rfl, rfl⟩ :
          ProdDatum (t.along f)
            ((t.along f).left k (castVertexAt f t.σ k q) (left_cond_along f t k q hl))
            ((t.along f).right k (castVertexAt f t.σ k q) (right_cond_along f t k q hr)))
        (FModule.Strata.top E.X _ (suppLeft f t k q hl h₁))
        (FModule.Strata.top E.X _ (suppRight f t k q hr h₂)))
      hidx I J φ hφ p1 p2 p3
      (fun w a => phi_heq' D1.hr hm1 w a _) (fun w a => phi_heq' D2.hr hm2 w a _)
      (fun w b hb => phi_heq' D3.hr hm3 w b hb)
      (TransportOrient.phi_zero D1.hr hm1) (TransportOrient.phi_zero D2.hr hm2)
      (TransportOrient.phi_zero D3.hr hm3) φE (fun _ => rfl)
  let vE := D1.fib x v
  let v'E := D2.fib x' v'
  let wE := obsEq (R := ℤ) D1.hr hm1 w
  let w'E := obsEq (R := ℤ) D2.hr hm2 w'
  let WE := obsEq (R := ℤ) D3.hr hm3 W
  have hprod := Atlas.prodChart_isRestrictionOfProd A f
    (⟨k, q, hl, hr, rfl, rfl⟩ : ProdDatum t (t.left k q hl) (t.right k q hr))
    (FModule.Strata.top (diagram E f).X _ h₁) (FModule.Strata.top (diagram E f).X _ h₂)
  have hdimE : GA.dimE (Atlas.chartAtlas A f t (productFace
        (D := (diagram E f).toFlowCategoryDiagram) t k q hl hr h₁ h₂)).atlas.lab
        ((I.disjSum J).image (prodIdx (D := (diagram E f).toFlowCategoryDiagram)
          (Atlas.index A f) ⟨k, q, hl, hr, rfl, rfl⟩ (FModule.Strata.top (diagram E f).X _ h₁)
          (FModule.Strata.top (diagram E f).X _ h₂))) =
      GA.dimE (Atlas.chartAtlas A f (t.left k q hl)
          (FModule.Strata.top (diagram E f).X _ h₁)).atlas.lab I +
        GA.dimE (Atlas.chartAtlas A f (t.right k q hr)
          (FModule.Strata.top (diagram E f).X _ h₂)).atlas.lab J :=
    dimE_prod _ _ _ _ hprod.1 hprod.2.1 hprod.2.2.1 I J
  have hpush : PushesTo φE (0, 0) 0
      (HA.pointCrossBilinear ℤ l (0 : GA.E (A.atlas ((t.along f).left k (castVertexAt f t.σ k q)
          (left_cond_along f t k q hl))
          (FModule.Strata.top E.X _ (suppLeft f t k q hl h₁))).atlas.lab (I.image D1.r))
        (0 : GA.E (A.atlas ((t.along f).right k (castVertexAt f t.σ k q)
          (right_cond_along f t k q hr))
          (FModule.Strata.top E.X _ (suppRight f t k q hr h₂))).atlas.lab (J.image D2.r))
        (GA.dimE _ (I.image D1.r)) (GA.dimE _ (J.image D2.r)) wE w'E)
      (m := GA.dimE (A.atlas (t.along f) (productFace (D := E.toFlowCategoryDiagram) (t.along f) k
          (castVertexAt f t.σ k q) (left_cond_along f t k q hl) (right_cond_along f t k q hr)
          (suppLeft f t k q hl h₁) (suppRight f t k q hr h₂))).atlas.lab
        (((I.image D1.r).disjSum (J.image D2.r)).image (prodIdx (D := E.toFlowCategoryDiagram)
          A.index (⟨k, castVertexAt f t.σ k q, left_cond_along f t k q hl,
            right_cond_along f t k q hr, rfl, rfl⟩ : ProdDatum (t.along f)
              ((t.along f).left k (castVertexAt f t.σ k q) (left_cond_along f t k q hl))
              ((t.along f).right k (castVertexAt f t.σ k q) (right_cond_along f t k q hr)))
          (FModule.Strata.top E.X _ (suppLeft f t k q hl h₁))
          (FModule.Strata.top E.X _ (suppRight f t k q hr h₂))))) WE := by
    have d1 := TransportOrient.dim_eq D1.hr hm1
    have d2 := TransportOrient.dim_eq D2.hr hm2
    have d3 := TransportOrient.dim_eq D3.hr hm3
    have z1 : p1 0 = 0 := TransportOrient.phi_zero D1.hr hm1
    have z2 : p2 0 = 0 := TransportOrient.phi_zero D2.hr hm2
    refine pushesTo_forward (p1.prodCongr p2) p3 φ φE (fun u => by
        change p3 (φ (p1.symm (p1 u.1), p2.symm (p2 u.2))) = p3 (φ u)
        rw [p1.symm_apply_apply, p2.symm_apply_apply])
      (0, 0) 0 (0, 0) 0 (Prod.ext z1 z2) (TransportOrient.phi_zero D3.hr hm3) hφ.2.1
      (by rw [d1, d2]) d3.symm hdimE.symm _ W _ WE ?_
      (TransportOrient.obsEq_heq D3.hr hm3 W) hW
    exact cross_transport' l p1 p2 0 0 0 0 z1 z2 d1.symm d2.symm w w' wE w'E
      (TransportOrient.obsEq_heq D1.hr hm1 w) (TransportOrient.obsEq_heq D2.hr hm2 w')
  have G := hP.prod_value l (t.along f) k (castVertexAt f t.σ k q) (left_cond_along f t k q hl)
    (right_cond_along f t k q hr) (suppLeft f t k q hl h₁) (suppRight f t k q hr h₂) (D1.g x)
    (D2.g x') (I.image D1.r) (J.image D2.r) (L1.chi y) (L2.chi y') footE foot'E fE finj fcompat
    foot₃E φE hφE vE v'E wE w'E WE hpush
  obtain ⟨hf1, hv1⟩ := D1.line I (I.image D1.r) rfl hm1 x y foot v w
  obtain ⟨hf2, hv2⟩ := D2.line J (J.image D2.r) rfl hm2 x' y' foot' v' w'
  obtain ⟨hf3, hv3⟩ := D3.line _ _ hK hm3
    ⟨prodPoint (D := (diagram E f).toFlowCategoryDiagram) t k q hl hr x.val x'.val,
      productFace_point_le (D := (diagram E f).toFlowCategoryDiagram) t k q hl hr h₁ h₂ x x'⟩
    (fm (y, y')) foot₃ ((orientationCore c f).prodIso t k q hl hr h₁ h₂ x x' (v ⊗ₜ v')) W
  have hdeg : GA.regDim (Atlas.chartAtlas A f (t.left k q hl)
          (FModule.Strata.top (diagram E f).X _ h₁)).atlas I +
        GA.regDim (Atlas.chartAtlas A f (t.right k q hr)
          (FModule.Strata.top (diagram E f).X _ h₂)).atlas J =
      GA.regDim (Atlas.chartAtlas A f t (productFace (D := (diagram E f).toFlowCategoryDiagram)
        t k q hl hr h₁ h₂)).atlas
        ((I.disjSum J).image (prodIdx (D := (diagram E f).toFlowCategoryDiagram)
          (Atlas.index A f) ⟨k, q, hl, hr, rfl, rfl⟩ (FModule.Strata.top (diagram E f).X _ h₁)
          (FModule.Strata.top (diagram E f).X _ h₂))) := by
    have r1 := regDim_int (Atlas.chartAtlas A f (t.left k q hl)
      (FModule.Strata.top (diagram E f).X _ h₁)).atlas I y
    have r2 := regDim_int (Atlas.chartAtlas A f (t.right k q hr)
      (FModule.Strata.top (diagram E f).X _ h₂)).atlas J y'
    have r3 := regDim_int (Atlas.chartAtlas A f t (productFace
      (D := (diagram E f).toFlowCategoryDiagram) t k q hl hr h₁ h₂)).atlas _ (fm (y, y'))
    have h3 : cornerDim (diagram E f).toFlowCategoryDiagram (t.left k q hl)
          (FModule.Strata.top (diagram E f).X _ h₁) +
        cornerDim (diagram E f).toFlowCategoryDiagram (t.right k q hr)
          (FModule.Strata.top (diagram E f).X _ h₂) =
        cornerDim (diagram E f).toFlowCategoryDiagram t
          (productFace (D := (diagram E f).toFlowCategoryDiagram) t k q hl hr h₁ h₂) := by
      have hv := vdim_prod' (f := f)
        (⟨k, q, hl, hr, rfl, rfl⟩ : ProdDatum t (t.left k q hl) (t.right k q hr))
      have hc : (productFace (D := (diagram E f).toFlowCategoryDiagram)
            t k q hl hr h₁ h₂).codim =
          (FModule.Strata.top (diagram E f).X _ h₁).codim +
            (FModule.Strata.top (diagram E f).X _ h₂).codim + 1 :=
        AugmentedFlow.codim_prodStratum (D := (diagram E f).toFlowCategoryDiagram)
          (⟨k, q, hl, hr, rfl, rfl⟩ : ProdDatum t (t.left k q hl) (t.right k q hr))
          (FModule.Strata.top (diagram E f).X _ h₁) (FModule.Strata.top (diagram E f).X _ h₂)
      have t1 : (FModule.Strata.top (diagram E f).X _ h₁).codim = 0 := FlowFactors.codim_top _
      have t2 : (FModule.Strata.top (diagram E f).X _ h₂).codim = 0 := FlowFactors.codim_top _
      unfold cornerDim
      omega
    have h4 : ((GA.dimE (Atlas.chartAtlas A f t (productFace
          (D := (diagram E f).toFlowCategoryDiagram) t k q hl hr h₁ h₂)).atlas.lab
          ((I.disjSum J).image (prodIdx (D := (diagram E f).toFlowCategoryDiagram)
            (Atlas.index A f) ⟨k, q, hl, hr, rfl, rfl⟩ (FModule.Strata.top (diagram E f).X _ h₁)
            (FModule.Strata.top (diagram E f).X _ h₂))) : ℕ) : ℤ) =
        (GA.dimE (Atlas.chartAtlas A f (t.left k q hl)
            (FModule.Strata.top (diagram E f).X _ h₁)).atlas.lab I : ℤ) +
          (GA.dimE (Atlas.chartAtlas A f (t.right k q hr)
            (FModule.Strata.top (diagram E f).X _ h₂)).atlas.lab J : ℤ) := by
      exact_mod_cast hdimE
    omega
  refine germProd_transport L1 L2 L3 l fm fE sq hdeg y y' _
    (paritySign (GA.dimE (A.atlas ((t.along f).left k (castVertexAt f t.σ k q)
        (left_cond_along f t k q hl))
        (FModule.Strata.top E.X _ (suppLeft f t k q hl h₁))).atlas.lab (I.image D1.r) *
      cornerDim E.toFlowCategoryDiagram
        ((t.along f).right k (castVertexAt f t.σ k q) (right_cond_along f t k q hr))
        (FModule.Strata.top E.X _ (suppRight f t k q hr h₂)))) ?_ _ _ _ _ ?_
    (Eq.mpr (congrArg₂ (fun a b => GermProd l fE (L1.chi y) (L2.chi y') _ a b _) hv1 hv2) G)
  · have d1 := TransportOrient.dim_eq D1.hr hm1
    have cd : cornerDim E.toFlowCategoryDiagram
          ((t.along f).right k (castVertexAt f t.σ k q) (right_cond_along f t k q hr))
          (FModule.Strata.top E.X _ (suppRight f t k q hr h₂)) =
        cornerDim (diagram E f).toFlowCategoryDiagram (t.right k q hr)
          (FModule.Strata.top (diagram E f).X _ h₂) := D2.hd.symm
    rw [cd, ← d1]
  refine HEq.trans ?_ (heq_of_eq hv3).symm
  have hpt : fE (L1.chi y, L2.chi y') = L3.chi (fm (y, y')) := sq (y, y')
  have hv : HEq (c.prodIso (t.along f) k (castVertexAt f t.σ k q) (left_cond_along f t k q hl)
        (right_cond_along f t k q hr) (suppLeft f t k q hl h₁) (suppRight f t k q hr h₂)
        (D1.g x) (D2.g x') (vE ⊗ₜ v'E))
      (D3.fib _ ((orientationCore c f).prodIso t k q hl hr h₁ h₂ x x' (v ⊗ₜ v'))) := by
    refine HEq.trans ?_ (D3.fib_heq _ _).symm
    refine HEq.trans ?_ (pfib_pprodIso c f t k q hl hr h₁ h₂ x x' v v').symm
    refine prodIso_heq c rfl HEq.rfl HEq.rfl _ _ _ _ _ _ _ _ _ _ (by rw [hg1]) _ _
      (by rw [hg2]) _ _ ?_ _ _ ?_
    · exact (D1.fib_heq x v).trans (theta_heq c f _ _ (FlowTriple.along_left f t k q hl)
        (kappa_left f t k q hl h₁) x (ptLeft f t k q hl h₁ x) (ptLeft_heq f t k q hl h₁ x) v).symm
    · exact (D2.fib_heq x' v').trans (theta_heq c f _ _ (FlowTriple.along_right f t k q hr)
        (kappa_right f t k q hr h₂) x' (ptRight f t k q hr h₂ x')
        (ptRight_heq f t k q hr h₂ x') v').symm
  exact TransportOrient.identification_congr _ _ rfl hfp.symm _ _ (heq_of_eq hpt) _ _ _ _ hv _ _
    HEq.rfl

/-- The pulled back orientation data are pinned by the chart maps of `f*A`. -/
theorem pinned_pullback (hP : c.Pinned A.identification) :
    (orientationCore c f).Pinned (Atlas.identification A f) where
  boundary_value := pinned_boundary c f hP
  face_value := pinned_face c f hP
  prod_value := pinned_prod c f hP

end ImplicitAtlas.Full.FA.ResolutionPullback.Orient
end
