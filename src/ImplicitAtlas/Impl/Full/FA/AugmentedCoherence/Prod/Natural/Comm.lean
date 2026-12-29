import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Chart
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Typed
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R]
variable {R}
variable {Z : SemiBase.{0}} {P : Generators.{0,0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)]
  (data : AugmentationData A R) {T X Y : FlowTriple P} (d : ProdDatum T X Y)
variable (pin : ProductInput data d) {a b c e : D.X.Strata X} {a' b' c' e' : D.X.Strata Y}
  (h : a ≤ b) (i : c ≤ e) (l : a ≤ c) (r : e ≤ b)
  (h' : a' ≤ b') (i' : c' ≤ e') (l' : a' ≤ c') (r' : e' ≤ b')
  {I J : Finset (cornerIndex D A.index X b)} {K L : Finset (cornerIndex D A.index Y b')}
  (e₁ : I ⊆ J) (e₂ : K ⊆ L)

theorem down_mono (t : FlowTriple P) {a e b : D.X.Strata t} (h : a ≤ e) (r : e ≤ b)
    {I J : Finset (cornerIndex D A.index t b)} (e : I ⊆ J) :
    down data t h r I ⊆ down data t h r J := by
  unfold down
  rw [enlI_restr R data t,enlI_restr R data t]
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_image.mpr ⟨x,e hx,rfl⟩

include e₁ e₂ in
theorem joint_mono :
    joint data d pin h h' I K ⊆ joint data d pin h h' J L := by
  rw [joint_image,joint_image,ProdInput.disjSum_eq_productIndex,ProdInput.disjSum_eq_productIndex]
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_image.mpr ⟨x,productIndex_mono e₁ e₂ hx,rfl⟩

theorem deform_heq {U : Type} [TopologicalSpace U] [CompactSpace U] [T2Space U]
    {α : Type} [DecidableEq α] [Fintype α] {n : ℤ} (B : GA.Atlas U α n)
    {K J K' J' : Finset α} (hK : K = K') (hJ : J = J')
    (z : ↥(deform B K J)) (w : ↥(deform B K' J'))
    (he : z.val.1 = w.val.1) (ht : z.val.2.1 = w.val.2.1) (hx : HEq z.val.2.2 w.val.2.2) :
    HEq z w := by
  subst K' J'
  exact heq_of_eq (Subtype.ext (Prod.ext he (Prod.ext ht (eq_of_heq hx))))
theorem square_geom
    (u : crossPair (closedA data X h) (closedA data Y h') (pin.atlas h h') I J K L)
    (hu : Combines (A.atlas X b).atlas.lab (A.atlas Y b').atlas.lab (pin.atlas h h').lab u.obs)
    (fu : IsProductDeformMap _ _ _ (pin.exterior h h').chart u.obs I J K L u.f)
    (g : crossPair (closedA data X i) (closedA data Y i') (pin.atlas i i')
      (down data X (l.trans i) r I) (down data X (l.trans i) r J)
      (down data Y (l'.trans i') r' K) (down data Y (l'.trans i') r' L))
    (hg : Combines (A.atlas X e).atlas.lab (A.atlas Y e').atlas.lab (pin.atlas i i').lab g.obs)
    (fg : IsProductDeformMap _ _ _ (pin.exterior i i').chart g.obs _ _ _ _ g.f)
    (x : (atPair data X h I J).X) (y : (atPair data Y h' K L).X)
    (E : GA.E (A.atlas X e).atlas.lab (extra (restrIdx A.index r)))
    (F : GA.E (A.atlas Y e').atlas.lab (extra (restrIdx A.index r')))
    (G : GA.E (A.atlas T (prodStratum D.X d e e')).atlas.lab (extra (prodIdx A.index d e e')))
    (H : GA.E (A.atlas T (prodStratum D.X d b b')).atlas.lab (extra (prodIdx A.index d b b')))
    (K₀ : GA.E (A.atlas T (prodStratum D.X d e e')).atlas.lab
      (extra (restrIdx A.index (prodStratum_mono D.X d r r'))))
    (matchEF : Same (L' := (A.atlas X e).atlas.lab) (M' := (A.atlas Y e').atlas.lab)
      (N := (A.atlas T (prodStratum D.X d b b')).atlas.lab)
      (N' := (A.atlas T (prodStratum D.X d e e')).atlas.lab)
      (restrIdx A.index r) (restrIdx A.index r') (prodIdx A.index d e e') (prodIdx A.index d b b')
      (restrIdx A.index (prodStratum_mono D.X d r r')) E F G H K₀) :
    HEq ((assembled data d pin i i' (down_mono data X (l.trans i) r e₁)
      (down_mono data Y (l'.trans i') r' e₂)).f
        (g.f ((stepPair data X i l r I J e₁).f (x,E),(stepPair data Y i' l' r' K L e₂).f (y,F)),G))
      ((stepPair data T (prodStratum_mono D.X d i i') (prodStratum_mono D.X d l l')
        (prodStratum_mono D.X d r r') _ _ (joint_mono data d pin h h' e₁ e₂)).f
          ((assembled data d pin h h' e₁ e₂).f (u.f (x,y),H),K₀)) := by
  let s := prodStratum_mono D.X d i i'
  let m := prodStratum_mono D.X d l l'
  let t := prodStratum_mono D.X d r r'
  let X₁ := stepPair data X i l r I J e₁
  let Y₁ := stepPair data Y i' l' r' K L e₂
  let Z₁ := assembled data d pin h h' e₁ e₂
  let x' := X₁.f (x,E)
  let y' := Y₁.f (y,F)
  let z := Z₁.f (u.f (x,y),H)
  have hI := joint_comm data d pin h h' i l r i' l' r' I K
  have hJ := joint_comm data d pin h h' i l r i' l' r' J L
  have e₃ := down_mono data X (l.trans i) r e₁
  have e₄ := down_mono data Y (l'.trans i') r' e₂
  have e₅ := joint_mono data d pin h h' e₁ e₂
  have eq := idx_square (A := A) d r r'
  refine deform_heq (closedA data T s) hI hJ _ _ ?_ ?_ ?_
  · change enlΦ (pin.ident i i') ((g.f (x',y')).val.1,G) =
      enlΦ (restrMap data T (m.trans s) t) (enlΦ (pin.ident h h') ((u.f (x,y)).val.1,H),K₀)
    rw [(fg (x',y')).1,(fu (x,y)).1]
    exact same_value eq (step_extends data X i l r I J e₁) (step_extends data Y i' l' r' K L e₂)
      hg (grow_extends (pin.ident i i') (pin.ident_idx i i') (pin.ident_obs i i') _ _
        (productIndex_mono e₃ e₄)) hu
      (grow_extends (pin.ident h h') (pin.ident_idx h h') (pin.ident_obs h h') _ _
        (productIndex_mono e₁ e₂))
      (step_extends data T s m t _ _ e₅) x.val.1 y.val.1 E F G H K₀ matchEF
  · exact time_square eq (step_time data X i l r I J e₁ x E) (step_time data Y i' l' r' K L e₂ y F)
      ⟨(fg (x',y')).2.1,(fg (x',y')).2.2.1⟩
      ⟨grow_time (pin.ident i i') (pin.ident_idx i i') _ _ (productIndex_mono e₃ e₄) _ G,
        grow_zero (pin.ident i i') _ _ (productIndex_mono e₃ e₄) _ G⟩
      ⟨(fu (x,y)).2.1,(fu (x,y)).2.2.1⟩
      ⟨grow_time (pin.ident h h') (pin.ident_idx h h') _ _ (productIndex_mono e₁ e₂) _ H,
        grow_zero (pin.ident h h') _ _ (productIndex_mono e₁ e₂) _ H⟩
      (step_time data T s m t _ _ e₅ z K₀)
  · have hx : (A.atlas X b).chartLevel J x.val.2.2.val ≤ ⟨e,r⟩ :=
      le_trans x.val.2.2.property (l.trans i)
    have hy : (A.atlas Y b').chartLevel L y.val.2.2.val ≤ ⟨e',r'⟩ :=
      le_trans y.val.2.2.property (l'.trans i')
    have hz : (A.atlas T (prodStratum D.X d b b')).chartLevel _ z.val.2.2.val ≤
        ⟨prodStratum D.X d e e',t⟩ := le_trans z.val.2.2.property (m.trans s)
    have hv : (A.atlas T (prodStratum D.X d b b')).chartLevel _
        (data.ident.prod d b b' J L (x.val.2.2.val,y.val.2.2.val)) ≤
        ⟨prodStratum D.X d e e',t⟩ := by
      change ((A.atlas T _).chartLevel _ (data.ident.prod d b b' J L
        (x.val.2.2.val,y.val.2.2.val))).val ≤ prodStratum D.X d e e'
      rw [data.ident.prod_level]
      exact prodStratum_mono D.X d hx hy
    refine closed_heq R data T s hJ _ _ ?_
    refine (assembled_chart data d pin i i' e₃ e₄ g fg x' y' G).trans (HEq.trans ?_
      (step_chart data T s m t _ _ e₅ z K₀ hz).symm)
    refine (prod_congr data d (enlI_restr R data X (l.trans i) r J)
      (enlI_restr R data Y (l'.trans i') r' L) (step_chart data X i l r I J e₁ x E hx)
      (step_chart data Y i' l' r' K L e₂ y F hy)).trans ?_
    exact (data.ident.prod_restr d e b e' b' r r' J L (x.val.2.2.val,y.val.2.2.val) hx hy hv).trans
      (restr_congr R data T t (joint_image data d pin h h' J L).symm _ _
        (assembled_chart data d pin h h' e₁ e₂ u fu x y H).symm hv hz)
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
