import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.CellId
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.DegreeTriple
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

open Degree
namespace Cell
variable {U V₀ W T' : FlowTriple P}

structure Crossing (x : Cell data X) (y : Cell data Y) (z : Cell data T) where
  i : x.B.idx ⊕ y.B.idx → z.B.idx
  Q : GA.Labels.{0,0} (x.B.idx ⊕ y.B.idx)
  space : Base
  g : Pairing x.pair y.pair (based Q space)
  a : Pairing (based Q space) (newPair z.B.lab i) z.pair

namespace Crossing
variable {x : Cell data X} {y : Cell data Y} {z : Cell data T}
  (c : Crossing x y z)
abbrev extraN := added z.B.lab c.i
abbrev params := GA.E z.B.lab (extra c.i)
abbrev apply (u : x.pair.X) (v : y.pair.X) (e : c.params) :=
  c.a.f (c.g.f (u,v),e)
abbrev top := seedTop R z.B.lab z.B.seed (extra c.i)
abbrev act {p q n : ℕ} (h : p+q+c.extraN=n) (u : Chains R x.pair p) (v : Chains R y.pair q) :=
  c.a.mul R h (c.g.mul R rfl u v) c.top

def Realizes (f : HA.tensorCx x.cx y.cx ⟶ z.cx) : Prop :=
  x.B.dim+y.B.dim=z.B.dim ∧
  Preserves R x.B.lab z.B.lab x.B.seed z.B.seed (c.i ∘ Sum.inl) ∧
  Preserves R y.B.lab z.B.lab y.B.seed z.B.seed (c.i ∘ Sum.inr) ∧
  Function.Injective c.i ∧ Combines x.B.lab y.B.lab c.Q c.g.obs ∧
  Extends c.i c.Q z.B.lab c.a.obs ∧
  (∀ u v e, (c.apply u v e).val.1 = c.a.obs (c.g.obs (u.val.1,v.val.1),e)) ∧
  (∀ u v e, ZeroExtend c.i (Sum.elim u.val.2.1 v.val.2.1) (c.apply u v e).val.2.1) ∧
  ∀ (m k n : ℤ) (t : m+k=n) (p q r : ℕ)
      (hp : x.wt-p=m) (hq : y.wt-q=k) (hr : z.wt-r=n) (e : p+q+c.extraN=r)
      (u : x.cx.X m) (v : y.cx.X k),
    z.pc n r hr (atMul f t u v) =
      HA.shiftSign R (x.wt*k + (rank x.B.lab:ℤ)*y.B.dim) •
        c.act e (x.pc m p hp u) (y.pc k q hq v)

theorem count : rank x.B.lab + rank y.B.lab + c.extraN = rank z.B.lab :=
  (congrArg (· + c.extraN) c.g.dim).trans c.a.dim

theorem degree {f : HA.tensorCx x.cx y.cx ⟶ z.cx} (h : c.Realizes f) :
    x.wt+y.wt+c.extraN=z.wt := by
  have e := c.count
  have h' := h.1
  unfold wt
  omega

theorem left_smul {p q n : ℕ} (h : p+q+c.extraN=n) (u : Chains R x.pair p) (v : Chains R y.pair q)
    (s : R) : c.act h (s • u) v = s • c.act h u v := by
  unfold act
  simp only [map_smul, LinearMap.smul_apply]

theorem right_smul {p q n : ℕ} (h : p+q+c.extraN=n) (u : Chains R x.pair p) (v : Chains R y.pair q)
    (s : R) : c.act h u (s • v) = s • c.act h u v := by
  unfold act
  simp only [map_smul, LinearMap.smul_apply]
end Crossing

theorem mixed {w : Cell data X} {v : Cell data Y} {m : Cell data U} {n : Cell data V₀}
    {p : Cell data T'} {z z' : Cell data T}
    {r : w.B.idx → m.B.idx} {s : v.B.idx → n.B.idx} {t : p.B.idx → z'.B.idx}
    {a : Pairing w.pair (newPair m.B.lab r) m.pair}
    {b : Pairing v.pair (newPair n.B.lab s) n.pair}
    {c : Crossing m n z} {u : Crossing w v p}
    {d : Pairing p.pair (newPair z'.B.lab t) z'.pair}
    {A₁ : w.cx ⟶ m.cx} {A₂ : v.cx ⟶ n.cx} {A₃ : HA.tensorCx m.cx n.cx ⟶ z.cx}
    {A₄ : HA.tensorCx w.cx v.cx ⟶ p.cx} {A₅ : p.cx ⟶ z'.cx}
    (hz : z=z') (eq : ∀ i, HEq (c.i (Sum.map r s i)) (t (u.i i)))
    (ha : Adds w m r a A₁) (hb : Adds v n s b A₂)
    (hc : c.Realizes A₃) (hu : u.Realizes A₄) (hd : Adds p z' t d A₅)
    (hch : ∀ x y e f g h k,
      HEq (c.apply (a.f (x,e)) (b.f (y,f)) g).val.2.2.val
        (d.f (u.apply x y h,k)).val.2.2.val) :
    HEq (A₄ ≫ A₅) (HA.tensorMap A₁ A₂ ≫ A₃) := by
  subst z'
  have e₀ : ∀ i, c.i (Sum.map r s i) = t (u.i i) := fun i => eq_of_heq (eq i)
  have dc := c.degree hc
  have du := u.degree hu
  obtain ⟨d₁,_,a₁,a₂,a₃,a₄⟩ := ha
  obtain ⟨d₂,_,b₁,b₂,b₃,b₄⟩ := hb
  obtain ⟨_,cl,cr,ci,c₁,c₂,c₃,c₄,c₅⟩ := hc
  obtain ⟨_,_,_,_,u₁,u₂,u₃,u₄,u₅⟩ := hu
  obtain ⟨d₃,s₄,d₄,d₅,d₆,d₇⟩ := hd
  have geom : ∀ x y e f g h k, Same (L' := m.B.lab) (M' := n.B.lab)
      (N:=p.B.lab) (N':=z.B.lab) r s c.i u.i t e f g h k →
      c.apply (a.f (x,e)) (b.f (y,f)) g = d.f (u.apply x y h,k) := by
    intro x y e f g h k same
    refine pointExt z _ _ ?_ ?_ (hch x y e f g h k)
    · rw [c₃,d₅,u₃,a₂,b₂]
      exact same_value e₀ a₁ b₁ c₁ c₂ u₁ u₂ d₄ x.val.1 y.val.1 e f g h k same
    · exact time_square e₀ (a₃ x e) (b₃ y f) ⟨fun _ => rfl,fun _ => rfl⟩
        (c₄ _ _ g) ⟨fun _ => rfl,fun _ => rfl⟩ (u₄ x y h) (d₆ _ k)
  apply heq_of_eq
  refine pair_ext fun i j x y => ?_
  by_cases hx : w.wt < i
  · rw [show x=0 from pcv_zero R w.B.atlas w.I w.J i hx x]
    simp only [pureT,TensorProduct.zero_tmul,map_zero]
  by_cases hy : v.wt < j
  · rw [show y=0 from pcv_zero R v.B.atlas v.I v.J j hy y]
    simp only [pureT,TensorProduct.tmul_zero,map_zero]
  obtain ⟨P₁,hp⟩ : ∃ q : ℕ, w.wt-q=i := ⟨(w.wt-i).toNat, by omega⟩
  obtain ⟨P₂,hq⟩ : ∃ q : ℕ, v.wt-q=j := ⟨(v.wt-j).toNat, by omega⟩
  have da : rank w.B.lab + added m.B.lab r=rank m.B.lab := a.dim
  have db : rank v.B.lab + added n.B.lab s=rank n.B.lab := b.dim
  have dd : rank p.B.lab + added z.B.lab t=rank z.B.lab := d.dim
  let l := P₁+P₂+u.extraN+added z.B.lab t
  have hm : m.wt-(P₁+added m.B.lab r:ℕ)=i := by unfold wt at *; omega
  have hn : n.wt-(P₂+added n.B.lab s:ℕ)=j := by unfold wt at *; omega
  have hp' : p.wt-(P₁+P₂+u.extraN:ℕ)=i+j := by omega
  have hz : z.wt-l=i+j := by unfold l; unfold wt at *; omega
  have hl : (P₁+added m.B.lab r)+(P₂+added n.B.lab s)+c.extraN=l := by omega
  apply z.liftEq hz
  simp only [HomologicalComplex.comp_f,ModuleCat.hom_comp,LinearMap.comp_apply,pure_map]
  change z.pc _ _ hz ((A₅.f _).hom (atMul A₄ rfl x y)) =
    z.pc _ _ hz (atMul A₃ rfl ((A₁.f i).hom x) ((A₂.f j).hom y))
  rw [d₇ _ _ _ hp' hz rfl, u₅ _ _ _ rfl _ _ _ hp hq hp' rfl,
      c₅ _ _ _ rfl _ _ _ hm hn hz hl, a₄ _ _ _ hp hm rfl,b₄ _ _ _ hq hn rfl]
  have H := compareBlocks R m.B.seed n.B.seed p.B.seed z.B.seed cl cr s₄ ci e₀
    a b c.g c.a u.g u.a d a₁ b₁ c₁ c₂ u₁ u₂ d₄ geom hl rfl (w.pc _ _ hp x) (v.pc _ _ hq y)
  unfold Crossing.act Crossing.top wt
  rw [H,map_smul,LinearMap.smul_apply,smul_smul,← d₁,← d₂,
    cancel_sign R _ _ _ _ _ _ _ _ da hq]

end Cell
end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
