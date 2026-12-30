import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.Crossing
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

open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator

theorem times3 {A B C I J K E : Type} [Zero E] {i : A ⊕ B → I} {j : I ⊕ C → K}
    {k : B ⊕ C → J} {l : A ⊕ J → K}
    (hA : ∀ a, j (.inl (i (.inl a))) = l (.inl a))
    (hB : ∀ b, j (.inl (i (.inr b))) = l (.inr (k (.inl b))))
    (hC : ∀ c, j (.inr c) = l (.inr (k (.inr c))))
    {x : A → E} {y : B → E} {z : C → E} {s : I → E} {t : J → E} {u v : K → E}
    (a : ZeroExtend i (Sum.elim x y) s) (b : ZeroExtend j (Sum.elim s z) u)
    (c : ZeroExtend k (Sum.elim y z) t) (d : ZeroExtend l (Sum.elim x t) v) : u=v := by
  let f : A ⊕ B ⊕ C → I ⊕ C :=
    Sum.elim (fun w => .inl (i (.inl w))) (Sum.elim (fun w => .inl (i (.inr w))) Sum.inr)
  have pf : ZeroExtend f (Sum.elim x (Sum.elim y z)) (Sum.elim s z) := by
    constructor
    · rintro (w|w|w)
      · exact a.1 (.inl w)
      · exact a.1 (.inr w)
      · rfl
    · rintro (w|w) h
      · refine a.2 _ ?_
        rintro ⟨(p|p),rfl⟩
        · exact h ⟨.inl p,rfl⟩
        · exact h ⟨.inr (.inl p),rfl⟩
      · exact False.elim (h ⟨.inr (.inr w),rfl⟩)
  have pg : ZeroExtend (Sum.map (@id A) k) (Sum.elim x (Sum.elim y z)) (Sum.elim x t) := by
    constructor
    · rintro (w|w)
      · rfl
      · exact c.1 w
    · rintro (w|w) h
      · exact False.elim (h ⟨.inl w,rfl⟩)
      · refine c.2 _ ?_
        rintro ⟨p,rfl⟩
        exact h ⟨.inr p,rfl⟩
  refine tUnique ?_ (pf.trans b) (pg.trans d)
  rintro (w|w|w)
  · exact hA w
  · exact hB w
  · exact hC w

theorem vertexSign (a b c e r : ℕ) (x y z j k : ℤ) (hk : z+(c:ℤ)-r=k) :
    HA.shiftSign R ((x+a)*j+(a:ℤ)*y) *
      HA.shiftSign R ((x+y+((a+b+e:ℕ):ℤ))*k+((a+b+e:ℕ):ℤ)*z) *
      (-1:R)^(r*e+c*e) =
    HA.shiftSign R ((y+b)*k+(b:ℤ)*z) * HA.shiftSign R ((x+a)*(j+k)+(a:ℤ)*(y+z)) := by
  rw [← shift_pow, ← shift_add, ← shift_add, ← shift_add, ← hk]
  push_cast
  convert shift_double R (((y+b)*(z+c-r)+(b:ℤ)*z)+((x+a)*(j+(z+c-r))+(a:ℤ)*(y+z)))
    ((z+c)*e) using 2
  ring

theorem triple {x : Cell data X} {y : Cell data Y} {z : Cell data V₀}
    {u : Cell data U} {v : Cell data W} {t t' : Cell data T}
    {a : Crossing x y u} {b : Crossing u z t} {c : Crossing y z v} {d : Crossing x v t'}
    {A₁ : HA.tensorCx x.cx y.cx ⟶ u.cx} {A₂ : HA.tensorCx u.cx z.cx ⟶ t.cx}
    {A₃ : HA.tensorCx y.cx z.cx ⟶ v.cx} {A₄ : HA.tensorCx x.cx v.cx ⟶ t'.cx}
    (ht : t=t')
    (eA : ∀ p, HEq (b.i (.inl (a.i (.inl p)))) (d.i (.inl p)))
    (eB : ∀ p, HEq (b.i (.inl (a.i (.inr p)))) (d.i (.inr (c.i (.inl p)))))
    (eC : ∀ p, HEq (b.i (.inr p)) (d.i (.inr (c.i (.inr p)))))
    (ha : a.Realizes A₁) (hb : b.Realizes A₂) (hc : c.Realizes A₃) (hd : d.Realizes A₄)
    (hch : ∀ x y z e f g h, HEq (b.apply (a.apply x y e) z f).val.2.2.val
      (d.apply x (c.apply y z g) h).val.2.2.val) :
    HEq ((assocIso x.cx y.cx z.cx).inv ≫ HA.tensorMap A₁ (𝟙 _) ≫ A₂)
      (HA.tensorMap (𝟙 _) A₃ ≫ A₄) := by
  subst t'
  have hA : ∀ p, b.i (.inl (a.i (.inl p))) = d.i (.inl p) := fun p => eq_of_heq (eA p)
  have hB : ∀ p, b.i (.inl (a.i (.inr p))) = d.i (.inr (c.i (.inl p))) := fun p => eq_of_heq (eB p)
  have hC : ∀ p, b.i (.inr p) = d.i (.inr (c.i (.inr p))) := fun p => eq_of_heq (eC p)
  have da := a.degree ha
  have db := b.degree hb
  have dc := c.degree hc
  have dd := d.degree hd
  obtain ⟨ax,_,_,_,a₁,a₂,a₃,a₄,a₅⟩ := ha
  obtain ⟨_,bl,_,bi,b₁,b₂,b₃,b₄,b₅⟩ := hb
  obtain ⟨cx,_,_,_,c₁,c₂,c₃,c₄,c₅⟩ := hc
  obtain ⟨_,_,dr,di,d₁,d₂,d₃,d₄,d₅⟩ := hd
  have geom : ∀ x' y' z' e f g h, SameTriple (U := u.B.lab) (T := t.B.lab)
      (W := v.B.lab) a.i b.i c.i d.i e f g h →
      b.apply (a.apply x' y' e) z' f = d.apply x' (c.apply y' z' g) h := by
    intro x' y' z' e f g h same
    refine pointExt t _ _ ?_ (times3 hA hB hC (a₄ x' y' e) (b₄ _ z' f)
      (c₄ y' z' g) (d₄ x' _ h)) (hch _ _ _ e f g h)
    rw [b₃,d₃,a₃,c₃]
    obtain ⟨m,me,mf,mg,mh⟩ := same
    exact tripleValue hA hB hC a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ x'.val.1 y'.val.1 z'.val.1
      e f g h m me mf mg mh
  apply heq_of_eq
  apply (assoc_iff A₁ A₂ A₃ A₄).mpr
  intro i j k n e f X₀ Y₀ Z₀
  by_cases hx : x.wt < i
  · rw [show X₀=0 from pcv_zero R x.B.atlas x.I x.J i hx X₀]
    simp only [atMul,TensorProduct.zero_tmul,map_zero]
  by_cases hy : y.wt < j
  · rw [show Y₀=0 from pcv_zero R y.B.atlas y.I y.J j hy Y₀]
    simp only [atMul,TensorProduct.tmul_zero,TensorProduct.zero_tmul,map_zero]
  by_cases hz : z.wt < k
  · rw [show Z₀=0 from pcv_zero R z.B.atlas z.I z.J k hz Z₀]
    simp only [atMul,TensorProduct.tmul_zero,map_zero]
  obtain ⟨p,hp⟩ : ∃ p : ℕ, x.wt-p=i := ⟨(x.wt-i).toNat, by omega⟩
  obtain ⟨q,hq⟩ : ∃ q : ℕ, y.wt-q=j := ⟨(y.wt-j).toNat, by omega⟩
  obtain ⟨r,hr⟩ : ∃ r : ℕ, z.wt-r=k := ⟨(z.wt-k).toNat, by omega⟩
  let l := p+q+a.extraN+r+b.extraN
  have hl : p+(q+r+c.extraN)+d.extraN=l := by unfold l; omega
  have hu : u.wt-(p+q+a.extraN:ℕ)=i+j := by omega
  have hv : v.wt-(q+r+c.extraN:ℕ)=j+k := by omega
  have ht : t.wt-l=n := by unfold l; omega
  apply t.liftEq ht
  rw [b₅ _ _ _ e _ _ _ hu hr ht rfl, a₅ _ _ _ rfl _ _ _ hp hq hu rfl,
    d₅ _ _ _ f _ _ _ hp hv ht hl, c₅ _ _ _ rfl _ _ _ hq hr hv rfl,
    Crossing.left_smul, Crossing.right_smul]
  have H := tripleBlocks R hA hB hC u.B.seed v.B.seed t.B.seed bl dr bi di
    a.g a.a b.g b.a c.g c.a d.g d.a a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ geom rfl hl
    (x.pc _ _ hp X₀) (y.pc _ _ hq Y₀) (z.pc _ _ hr Z₀)
  unfold Crossing.act Crossing.top
  rw [H, smul_smul,smul_smul,smul_smul]
  unfold wt
  rw [← ax, ← cx, ← a.count, mul_comm (HA.shiftSign _ _), mul_comm (HA.shiftSign _ _)
    (HA.shiftSign R ((y.B.dim+rank y.B.lab)*k+(rank y.B.lab:ℤ)*z.B.dim))]
  rw [vertexSign (R:=R) _ _ _ _ _ _ _ _ _ _ hr]
end Cell
end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
