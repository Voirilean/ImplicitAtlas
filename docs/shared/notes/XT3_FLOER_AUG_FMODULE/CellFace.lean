import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.ObsMixed
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.Cells
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Comm

noncomputable section

open CategoryTheory MonoidalCategory
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM
open AugmentedFlow ResolutionPinning

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  {data : AugmentationData A R}
open ResolutionPullback.Atlas FaceObs ActObs ProdNatural VA
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 500000


open scoped TensorProduct DirectSum
open HA VA.ExteriorDual CycleProduct Enlarge
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex (comapHom)
variable {T X Y : FlowTriple P}


namespace Cell

def Adds (w : Cell data X) (v : Cell data Y) (r : w.B.idx → v.B.idx)
    (a : Pairing w.pair (newPair v.B.lab r) v.pair) (f : w.cx ⟶ v.cx) : Prop :=
  w.B.dim = v.B.dim ∧ Preserves R w.B.lab v.B.lab w.B.seed v.B.seed r ∧
  Extends r w.B.lab v.B.lab a.obs ∧
  (∀ (x : w.pair.X) (e : GA.E v.B.lab (extra r)), (a.f (x,e)).val.1 = a.obs (x.val.1,e)) ∧
  (∀ (x : w.pair.X) (e : GA.E v.B.lab (extra r)), ZeroExtend r x.val.2.1 (a.f (x,e)).val.2.1) ∧
  ∀ (m : ℤ) (p n : ℕ) (hp : w.wt - p = m) (hn : v.wt - n = m) (eq : p + added v.B.lab r = n) (x : w.cx.X m),
    v.pc m n hn ((f.f m).hom x) =
      a.mul R eq (w.pc m p hp x) (seedTop R v.B.lab v.B.seed (extra r))

abbrev fi (e : FaceDatum T X) (w : Cell data X) := faceIdx A.index e w.B.t
abbrev fg (e : FaceDatum T X) (w : Cell data X) := grow (faceRestrMap data e w.B.h) w.I w.J w.le

theorem faceAdds (e : FaceDatum T X) (w : Cell data X) :
    Adds w (w.f e) (w.fi e) (w.fg e) (w.fm e) := by
  refine ⟨?_, faceSeeds data e w.B.t, grow_extends (faceRestrMap data e w.B.h)
    (fun _ => rfl) (FaceExtendGeom.faceRestrMap_obs_heq R data e w.B.h) _ _ w.le,
    fun _ _ => rfl, fun _ _ => ⟨grow_time (faceRestrMap data e w.B.h) (fun _ => rfl) _ _ w.le _ _,
      grow_zero (faceRestrMap data e w.B.h) _ _ w.le _ _⟩,
    grow_pcv R (faceRestrMap data e w.B.h) (data.seedAt T _) w.I w.J w.le⟩
  change (D.stratification X).dim w.B.s = (D.stratification T).dim (faceStratum D.X e w.B.s)
  rw [D.stratification_dim,D.stratification_dim,codim_faceStratum]
  have v := vdim_face e
  omega

theorem faceChart (e : FaceDatum T X) (w : Cell data X)
    (x : w.pair.X) (z : GA.E (w.f e).B.lab (extra (w.fi e))) :
    HEq ((w.fg e).f (x,z)).val.2.2.val (data.ident.face e w.B.t w.J x.val.2.2.val) :=
  FaceExtendGeom.faceRestrMap_chart_heq R data e w.B.h w.J _
    ((faceRestrMap data e w.B.h).mem_intervalEmb w.J) x.val.2.2

theorem tUnique {α β U : Type} [Zero U] {r s : α → β} {x : α → U} {y z : β → U}
    (eq : ∀ i, r i=s i) (h : ZeroExtend r x y) (k : ZeroExtend s x z) : y=z := by
  obtain rfl := funext eq
  funext i
  by_cases hi : i ∈ Set.range r
  · obtain ⟨j,rfl⟩ := hi
    exact (h.1 j).trans (k.1 j).symm
  exact (h.2 i hi).trans (k.2 i hi).symm

theorem pointExt (w : Cell data T) (x y : w.pair.X)
    (h : x.val.1 = y.val.1) (k : x.val.2.1=y.val.2.1) (l : HEq x.val.2.2.val y.val.2.2.val) :
    x=y := Subtype.ext (Prod.ext h (Prod.ext k (Subtype.ext (eq_of_heq l))))

theorem double {V : FlowTriple P} {w : Cell data V} {m : Cell data X} {n : Cell data Y}
    {z z' : Cell data T}
    {r : w.B.idx → m.B.idx} {s : m.B.idx → z.B.idx}
    {t : w.B.idx → n.B.idx} {u : n.B.idx → z'.B.idx}
    {a : Pairing w.pair (newPair m.B.lab r) m.pair}
    {b : Pairing m.pair (newPair z.B.lab s) z.pair}
    {c : Pairing w.pair (newPair n.B.lab t) n.pair}
    {d : Pairing n.pair (newPair z'.B.lab u) z'.pair}
    {A₁ : w.cx ⟶ m.cx} {A₂ : m.cx ⟶ z.cx}
    {A₃ : w.cx ⟶ n.cx} {A₄ : n.cx ⟶ z'.cx}
    (hz : z=z') (eq : ∀ i, HEq (s (r i)) (u (t i)))
    (ha : Adds w m r a A₁) (hb : Adds m z s b A₂)
    (hc : Adds w n t c A₃) (hd : Adds n z' u d A₄)
    (hch : ∀ x e f g h,
      HEq (b.f (a.f (x,e),f)).val.2.2.val (d.f (c.f (x,g),h)).val.2.2.val) :
    HEq (A₁ ≫ A₂) (A₃ ≫ A₄) := by
  subst z'
  have e₀ : ∀ i, s (r i) = u (t i) := fun i => eq_of_heq (eq i)
  obtain ⟨d₁,_,a₁,a₂,a₃,a₄⟩ := ha
  obtain ⟨d₂,s₂,b₁,b₂,b₃,b₄⟩ := hb
  obtain ⟨d₃,_,c₁,c₂,c₃,c₄⟩ := hc
  obtain ⟨_,s₄,d₄,d₅,d₆,d₇⟩ := hd
  apply heq_of_eq
  refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  by_cases h : w.wt < i
  · rw [show x=0 from pcv_zero R w.B.atlas w.I w.J i h x,map_zero,map_zero]
  obtain ⟨p,hp⟩ : ∃ p : ℕ, w.wt-p=i := ⟨(w.wt-i).toNat, by omega⟩
  have da : rank w.B.lab + added m.B.lab r=rank m.B.lab := a.dim
  have db : rank m.B.lab + added z.B.lab s=rank z.B.lab := b.dim
  have dc : rank w.B.lab + added n.B.lab t=rank n.B.lab := c.dim
  have dd : rank n.B.lab + added z.B.lab u=rank z.B.lab := d.dim
  let l := p+added m.B.lab r+added z.B.lab s
  have hl : p+added n.B.lab t+added z.B.lab u=l := by unfold l; omega
  have hm : m.wt-(p+added m.B.lab r:ℕ)=i := by unfold wt at *; omega
  have hn : n.wt-(p+added n.B.lab t:ℕ)=i := by unfold wt at *; omega
  have hz : z.wt-l=i := by unfold l; unfold wt at *; omega
  apply z.liftEq hz
  simp only [HomologicalComplex.comp_f,ModuleCat.hom_comp,LinearMap.comp_apply]
  rw [b₄ _ _ _ hm hz rfl,a₄ _ _ _ hp hm rfl,d₇ _ _ _ hn hz hl,c₄ _ _ _ hp hn rfl]
  refine doubleBlocks R e₀ m.B.seed n.B.seed z.B.seed s₂ s₄ a b c d a₁ b₁ c₁ d₄ ?_ rfl hl _
  intro y e f g h same
  refine pointExt z _ _ ?_ (tUnique e₀ ((a₃ y e).trans (b₃ _ f))
    ((c₃ y g).trans (d₆ _ h))) (hch y e f g h)
  rw [b₂,d₅,a₂,c₂]
  exact doubleValue e₀ a₁ b₁ c₁ d₄ y.val.1 e f g h same

end Cell

theorem Stage.ext' {w v : Stage data T} (h : w.s=v.s) (k : w.t=v.t) : w=v := by
  cases w; cases v; cases h; cases k; rfl

theorem heq_image {α : Type} {w v : Stage data T} (e : w=v)
    (r : α → w.idx) (s : α → v.idx) (eq : ∀ x, HEq (r x) (s x)) (I : Finset α) :
    HEq (I.image r) (I.image s) := by
  subst v
  exact heq_of_eq (congrArg (fun f => I.image f) (funext fun x => eq_of_heq (eq x)))

section
variable {T X Y V : FlowTriple P} (a : FaceDatum T X) (b : FaceDatum T Y)
  (c : FaceDatum X V) (d : FaceDatum Y V) (h₁ : a.k.val < b.k.val)
  (h₂ : c.k.val = b.k.val - 1) (h₃ : d.k.val = a.k.val)

include h₁ h₂ h₃


theorem ffIdx (v : D.X.Strata V) (x : cornerIndex D A.index V v) :
    HEq (faceIdx A.index a _ (faceIdx A.index c v x))
      (faceIdx A.index b _ (faceIdx A.index d v x)) := by
  refine cornerIndex_heq (A := A) (faceStratum_faceStratum D.X a b c d h₁ h₂ h₃ v)
    (slotFaces a b c d h₁ h₂ h₃ x.1.1) ?_
  simp only [faceIdx]
  exact (cast_heq _ _).trans ((cast_heq _ _).trans
    ((cast_heq _ _).trans (cast_heq _ _)).symm)

theorem ffStage (w : Stage data V) : (w.f c).f a=(w.f d).f b :=
  Stage.ext' (faceStratum_faceStratum D.X a b c d h₁ h₂ h₃ w.s)
    (faceStratum_faceStratum D.X a b c d h₁ h₂ h₃ w.t)

theorem ffFin (w : Stage data V) (I : Finset w.idx) :
    HEq ((w.f c).fi a (w.fi c I)) ((w.f d).fi b (w.fi d I)) := by
  rw [Stage.fi_image,Stage.fi_image,Stage.fi_image,Stage.fi_image,
    Finset.image_image,Finset.image_image]
  exact heq_image (ffStage a b c d h₁ h₂ h₃ w) _ _ (ffIdx a b c d h₁ h₂ h₃ w.t) I

theorem ffCell (w : Cell data V) :
    HEq (w.fm c ≫ (w.f c).fm a) (w.fm d ≫ (w.f d).fm b) := by
  have ez : (w.f c).f a=(w.f d).f b :=
    Cell.ext' _ (ffStage a b c d h₁ h₂ h₃ w.B)
      (ffFin a b c d h₁ h₂ h₃ w.B w.I) (ffFin a b c d h₁ h₂ h₃ w.B w.J)
  refine Cell.double ez (ffIdx a b c d h₁ h₂ h₃ w.B.t) (w.faceAdds c) ((w.f c).faceAdds a)
    (w.faceAdds d) ((w.f d).faceAdds b) ?_
  intro x e f g h
  refine ((w.f c).faceChart a _ f).trans ?_
  refine (FaceExtendGeom.face_congr R data a _ (w.B.fi_image c w.J) _ _
    (w.faceChart c x e)).trans ?_
  refine (data.ident.face_face a b c d h₁ h₂ h₃ w.B.t w.J x.val.2.2.val).trans ?_
  exact (((w.f d).faceChart b _ h).trans
    (FaceExtendGeom.face_congr R data b _ (w.B.fi_image d w.J) _ _
      (w.faceChart d x g))).symm

theorem ffCore (w : Stage data V) :
    HEq (faceVirtual data c w.h ≫ faceVirtual data a (faceStratum_mono D.X c w.h))
      (faceVirtual data d w.h ≫ faceVirtual data b (faceStratum_mono D.X d w.h)) := by
  change HEq (faceVirtual data c w.h ≫ faceVirtual data a (w.f c).h)
    (faceVirtual data d w.h ≫ faceVirtual data b (w.f d).h)
  rw [w.fm_eq c,w.fm_eq d,(w.f c).fm_eq a,(w.f d).fm_eq b]
  erw [ActObs.totalMap_reindex_comp, ActObs.totalMap_reindex_comp]
  exact ActObs.totalMap_reindex_congr (G := fun w : Stage data T => w.dg)
    (ffStage a b c d h₁ h₂ h₃ w) _ _ _ _ (ffFin a b c d h₁ h₂ h₃ w) _ _
    (fun I J e => ffCell a b c d h₁ h₂ h₃ ⟨w,I,J,e⟩)

end
end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
