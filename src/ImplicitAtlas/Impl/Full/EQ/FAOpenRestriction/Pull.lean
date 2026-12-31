import ImplicitAtlas.Impl.Full.EQ.FAOpenRestriction.Branch

noncomputable section
namespace ImplicitAtlas.Full.EQ.OpenCorner
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
open FA
open GA

theorem congrH {ι : Type} {X Y : ι → Type} (g : ∀ i, X i → Y i)
    {i j : ι} (h : i = j) {x : X i} {y : X j} (he : HEq x y) : HEq (g i x) (g j y) := by
  subst j
  rw [eq_of_heq he]

theorem heqInj {ι : Type} {X Y : ι → Type} (g : ∀ i, X i → Y i)
    (hi : ∀ i, Function.Injective (g i)) {i j : ι} (h : i = j) {x : X i} {y : X j}
    (he : HEq (g i x) (g j y)) : HEq x y := by
  subst j
  exact heq_of_eq (hi _ (eq_of_heq he))

variable {X X₀ Y Y₀ : Type} [TopologicalSpace X] [TopologicalSpace X₀]
  [TopologicalSpace Y] [TopologicalSpace Y₀]
  {ι ι₀ κ κ₀ : Type} [DecidableEq ι] [DecidableEq ι₀] [DecidableEq κ] [DecidableEq κ₀]
  {L : Labels.{0,0} ι} {L₀ : Labels.{0,0} ι₀} {M : Labels.{0,0} κ} {M₀ : Labels.{0,0} κ₀}
  {P : PreAtlas X L} {P₀ : PreAtlas X₀ L₀} {Q : PreAtlas Y M} {Q₀ : PreAtlas Y₀ M₀}
  {f : ι₀ ≃ ι} {k : κ₀ ≃ κ} {j : X₀ → X} {l : Y₀ → Y}

omit [DecidableEq κ₀] in
theorem Branch.baseInj (b : Branch Q₀ Q k l) {I : Finset κ₀} (h : I = ∅)
    {x : Q₀.charts.space I} {y : Y₀} (he : HEq (b.e I x) (Q.base (l y))) :
    HEq x (Q₀.base y) :=
  heqInj b.e (fun i => (b.emb i).injective) h (he.trans (b.base y).symm)

omit [DecidableEq ι₀] in
theorem im_eq {u : ι → κ} {u₀ : ι₀ → κ₀}
    (h : ∀ a, k (u₀ a) = u (f a)) (I : Finset ι₀) :
    (I.image u₀).image k = (I.image f).image u := by
  rw [Finset.image_image, Finset.image_image]
  exact Finset.image_congr (fun a _ => h a)

theorem pull (p : Branch P₀ P f j) (q : Branch Q₀ Q k l)
    {u : ι → κ} {u₀ : ι₀ → κ₀} (hu : ∀ a, k (u₀ a) = u (f a))
    {r : X → Y → Prop} (r₀ : X₀ → Y₀ → Prop)
    (hr : ∀ x y, r₀ x y → r (j x) (l y)) (hf : ∀ x, ∃ y, r₀ x y)
    (g : ∀ I : Finset ι, P.charts.space I ≃ₜ Q.charts.space (I.image u))
    (hg : IsRestriction P Q u r g)
    (hv : ∀ I x, g (I.image f) x ∈ Set.range (q.atSet _ _ (im_eq hu I)) ↔
      x ∈ Set.range (p.e I)) :
    ∃ h : ∀ I : Finset ι₀, P₀.charts.space I ≃ₜ Q₀.charts.space (I.image u₀),
      IsRestriction P₀ Q₀ u₀ r₀ h ∧ ∀ I x, HEq (q.e _ (h I x)) (g _ (p.e I x)) := by
  choose h hh using fun I => across (p.emb I) (q.embAt (im_eq hu I)) (g _) (hv I)
  have cmp I x := (q.heqAt (im_eq hu I) (h I x)).trans (heq_of_eq (hh I x))
  obtain ⟨hin,hl,ha,hc,ht,he,hb,hm,_,_,hz⟩ := hg
  have base (x y) (hxy : r₀ x y) : HEq (h ∅ (P₀.base x)) (Q₀.base y) := by
    apply q.baseInj (Finset.image_empty _)
    refine (cmp _ _).trans (HEq.trans ?_ (hz _ _ (hr x y hxy)))
    exact congrH (X := P.charts.space) (Y := fun I => Q.charts.space (I.image u))
      (fun I z => g I z) (Finset.image_empty _) (p.base x)
  refine ⟨h, ⟨?_,?_,?_,?_,?_,?_,?_,?_,hf,?_,base⟩, cmp⟩
  · exact fun a b e => f.injective (hin ((hu a).symm.trans ((congrArg k e).trans (hu b))))
  · intro a
    rw [← q.label, hu, hl, p.label]
  · intro I a c hac x
    obtain ⟨a',ha'⟩ := p.push (I := I) rfl a
    obtain ⟨c',hc'⟩ := q.push (im_eq hu I) c
    apply (q.embAt (im_eq hu I)).injective
    rw [hh, q.actAt _ hc', hh, p.act I a a' (fun z => ha' z _ rfl)]
    apply ha
    rintro ⟨b,hb'⟩
    obtain ⟨z,hz',rfl⟩ := Finset.mem_image.mp hb'
    exact (hc' ⟨u₀ z,Finset.mem_image_of_mem _ hz'⟩ _ (hu z)).trans
      ((hac ⟨z,hz'⟩).trans (ha' ⟨z,hz'⟩ _ rfl).symm)
  · intro I a x
    let a' : ↥(I.image f) := ⟨f a,Finset.mem_image_of_mem _ a.2⟩
    refine (q.coordAt (im_eq hu I) _ ⟨u a',Finset.mem_image_of_mem _ a'.2⟩
      (hu a) (h I x)).symm.trans ?_
    rw [hh]
    exact (hc _ a' _).trans (p.coord I a x)
  · intro I J hij x
    rw [p.foot _ _ hij, q.footAt (im_eq hu I) (im_eq hu J) (Finset.image_mono _ hij), hh]
    exact ht _ _ (Finset.image_mono _ hij) _
  · intro I x
    rw [p.reg, q.regAt (im_eq hu I), hh]
    exact he _ _
  · intro I x
    rw [p.bd, q.bdAt (im_eq hu I), hh]
    exact hb _ _
  · intro I J y x
    rw [p.foot_iff, q.graphAt (im_eq hu I) (im_eq hu J), hh, hh]
    exact hm _ _ _ _
  · intro y
    have surj : Function.Surjective ((h ∅) ∘ P₀.base) := (h ∅).surjective.comp P₀.base.surjective
    have aux {I : Finset κ₀} (e : I = ∅) (m : X₀ → Q₀.charts.space I)
        (s : Function.Surjective m) : ∃ x, HEq (m x) (Q₀.base y) := by
      subst I
      obtain ⟨x,hx⟩ := s (Q₀.base y)
      exact ⟨x,heq_of_eq hx⟩
    obtain ⟨x,hx⟩ := aux (Finset.image_empty _) _ surj
    obtain ⟨z,hz'⟩ := hf x
    have : z = y := Q₀.base.injective (eq_of_heq ((base x z hz').symm.trans hx))
    exact ⟨x,this ▸ hz'⟩
end ImplicitAtlas.Full.EQ.OpenCorner
end

noncomputable section
namespace ImplicitAtlas.Full.EQ.OpenCorner
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
open FA
open GA

theorem disj_image {α β γ : Type} [DecidableEq γ] (I : Finset α) (J : Finset β)
    (f : α ⊕ β → γ) : (I.disjSum J).image f =
      I.image (fun a => f (.inl a)) ∪ J.image (fun b => f (.inr b)) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_union]
  constructor
  · rintro ⟨a|b, h, rfl⟩
    · exact Or.inl ⟨a,Finset.inl_mem_disjSum.mp h,rfl⟩
    · exact Or.inr ⟨b,Finset.inr_mem_disjSum.mp h,rfl⟩
  · rintro (⟨a,h,rfl⟩ | ⟨b,h,rfl⟩)
    · exact ⟨.inl a,Finset.inl_mem_disjSum.mpr h,rfl⟩
    · exact ⟨.inr b,Finset.inr_mem_disjSum.mpr h,rfl⟩

theorem map_range {X X' Y Y' : Type} (f : X → X') (g : Y → Y') (x : X') (y : Y') :
    (x,y) ∈ Set.range (Prod.map f g) ↔ x ∈ Set.range f ∧ y ∈ Set.range g := by
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    exact ⟨⟨a,congrArg Prod.fst h⟩,⟨b,congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
    exact ⟨(x,y),rfl⟩

variable {X X₀ Y Y₀ : Type} [TopologicalSpace X] [TopologicalSpace X₀]
  [TopologicalSpace Y] [TopologicalSpace Y₀]
  {ι ι₀ κ κ₀ : Type} [DecidableEq ι] [DecidableEq ι₀] [DecidableEq κ] [DecidableEq κ₀]
  {L : Labels.{0,0} ι} {L₀ : Labels.{0,0} ι₀} {M : Labels.{0,0} κ} {M₀ : Labels.{0,0} κ₀}
  {P : PreAtlas X L} {P₀ : PreAtlas X₀ L₀} {Q : PreAtlas Y M} {Q₀ : PreAtlas Y₀ M₀}
  {f : ι₀ ≃ ι} {k : κ₀ ≃ κ} {j : X₀ → X} {l : Y₀ → Y}
  {Z Z₀ : Type} [TopologicalSpace Z] [TopologicalSpace Z₀]
  {τ τ₀ : Type} [DecidableEq τ] [DecidableEq τ₀]
  {N : Labels.{0,0} τ} {N₀ : Labels.{0,0} τ₀}
  {R : PreAtlas Z N} {R₀ : PreAtlas Z₀ N₀} {m : τ₀ ≃ τ} {n : Z₀ → Z}
  {u : ι ⊕ τ → κ} {u₀ : ι₀ ⊕ τ₀ → κ₀}

omit [DecidableEq ι₀] [DecidableEq τ₀] in
theorem im₂_eq (h : ∀ a, k (u₀ a) = u (Sum.map f m a)) (I : Finset ι₀) (J : Finset τ₀) :
    ((I.disjSum J).image u₀).image k = ((I.image f).disjSum (J.image m)).image u := by
  simp only [disj_image, Finset.image_union, Finset.image_image]
  exact congrArg₂ (· ∪ ·) (Finset.image_congr (fun a _ => h (.inl a)))
    (Finset.image_congr (fun a _ => h (.inr a)))

theorem pullProd (p : Branch P₀ P f j) (b : Branch R₀ R m n) (q : Branch Q₀ Q k l)
    (hu : ∀ a, k (u₀ a) = u (Sum.map f m a))
    {r : X × Z → Y → Prop} (r₀ : X₀ × Z₀ → Y₀ → Prop)
    (hr : ∀ x y, r₀ x y → r (j x.1,n x.2) (l y)) (hf : ∀ x, ∃ y, r₀ x y)
    (g : ∀ I J, P.charts.space I × R.charts.space J ≃ₜ Q.charts.space ((I.disjSum J).image u))
    (hg : IsRestrictionOfProd P R Q u r g)
    (hv : ∀ I J x y, g (I.image f) (J.image m) (x,y) ∈ Set.range (q.atSet _ _ (im₂_eq hu I J)) ↔
      x ∈ Set.range (p.e I) ∧ y ∈ Set.range (b.e J)) :
    ∃ h : ∀ I J, P₀.charts.space I × R₀.charts.space J ≃ₜ Q₀.charts.space ((I.disjSum J).image u₀),
      IsRestrictionOfProd P₀ R₀ Q₀ u₀ r₀ h ∧
      ∀ I J x y, HEq (q.e _ (h I J (x,y))) (g _ _ (p.e I x,b.e J y)) := by
  choose h hh using fun I J => across ((p.emb I).prodMap (b.emb J)) (q.embAt (im₂_eq hu I J))
    (g _ _) (fun z => (hv I J z.1 z.2).trans (map_range _ _ _ _).symm)
  have cmp I J x y := (q.heqAt (im₂_eq hu I J) (h I J (x,y))).trans (heq_of_eq (hh I J (x,y)))
  obtain ⟨hin,hl,hl',ha,hc,hc',ht,he,hb,hm,_,_,hz⟩ := hg
  have empty : (((∅ : Finset ι₀).disjSum (∅ : Finset τ₀)).image u₀) = ∅ := by simp
  have base (x y) (hxy : r₀ x y) :
      HEq (h ∅ ∅ (P₀.base x.1,R₀.base x.2)) (Q₀.base y) := by
    apply q.baseInj empty
    refine (cmp _ _ _ _).trans (HEq.trans ?_ (hz _ _ (hr x y hxy)))
    have aux {I : Finset ι} {J : Finset τ} (e : I = ∅) (e' : J = ∅)
        {a : P.charts.space I} {c : R.charts.space J}
        (h₁ : HEq a (P.base (j x.1))) (h₂ : HEq c (R.base (n x.2))) :
        HEq (g I J (a,c)) (g ∅ ∅ (P.base (j x.1), R.base (n x.2))) := by
      subst I J
      rw [eq_of_heq h₁,eq_of_heq h₂]
    exact aux (Finset.image_empty _) (Finset.image_empty _) (p.base _) (b.base _)
  refine ⟨h, ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hf,?_,base⟩,cmp⟩
  · intro a c e
    have eq := hin ((hu a).symm.trans ((congrArg k e).trans (hu c)))
    exact (Equiv.sumCongr f m).injective eq
  · intro a
    rw [← q.label,hu,Sum.map_inl,hl,p.label]
  · intro a
    rw [← q.label,hu,Sum.map_inr,hl',b.label]
  · intro I J a d c hac hdc x y
    obtain ⟨a',ha'⟩ := p.push (I := I) rfl a
    obtain ⟨d',hd'⟩ := b.push (I := J) rfl d
    obtain ⟨c',hc1⟩ := q.push (im₂_eq hu I J) c
    apply (q.embAt (im₂_eq hu I J)).injective
    rw [hh, q.actAt _ hc1, hh]
    simp only [Prod.map_apply, p.act I a a' (fun z => ha' z _ rfl),
      b.act J d d' (fun z => hd' z _ rfl)]
    apply ha
    · rintro ⟨w,hw⟩
      obtain ⟨z,hz',rfl⟩ := Finset.mem_image.mp hw
      exact (hc1 ⟨u₀ (.inl z),Finset.mem_image_of_mem _ (Finset.inl_mem_disjSum.mpr hz')⟩ _
        (hu (.inl z))).trans ((hac ⟨z,hz'⟩).trans (ha' ⟨z,hz'⟩ _ rfl).symm)
    · rintro ⟨w,hw⟩
      obtain ⟨z,hz',rfl⟩ := Finset.mem_image.mp hw
      exact (hc1 ⟨u₀ (.inr z),Finset.mem_image_of_mem _ (Finset.inr_mem_disjSum.mpr hz')⟩ _
        (hu (.inr z))).trans ((hdc ⟨z,hz'⟩).trans (hd' ⟨z,hz'⟩ _ rfl).symm)
  · intro I J a x
    let a' : ↥(I.image f) := ⟨f a,Finset.mem_image_of_mem _ a.2⟩
    refine (q.coordAt (im₂_eq hu I J) _ ⟨u (.inl a'),Finset.mem_image_of_mem _
      (Finset.inl_mem_disjSum.mpr a'.2)⟩ (hu (.inl a)) (h I J x)).symm.trans ?_
    rw [hh]
    exact (hc _ _ a' _).trans (p.coord I a x.1)
  · intro I J a x
    let a' : ↥(J.image m) := ⟨m a,Finset.mem_image_of_mem _ a.2⟩
    refine (q.coordAt (im₂_eq hu I J) _ ⟨u (.inr a'),Finset.mem_image_of_mem _
      (Finset.inr_mem_disjSum.mpr a'.2)⟩ (hu (.inr a)) (h I J x)).symm.trans ?_
    rw [hh]
    exact (hc' _ _ a' _).trans (b.coord J a x.2)
  · intro I I' J J' hi hj x
    have sub : I.disjSum J ⊆ I'.disjSum J' := by
      rintro (a|a) h
      · exact Finset.inl_mem_disjSum.mpr (hi (Finset.inl_mem_disjSum.mp h))
      · exact Finset.inr_mem_disjSum.mpr (hj (Finset.inr_mem_disjSum.mp h))
    rw [p.foot _ _ hi, b.foot _ _ hj, q.footAt (im₂_eq hu I J) (im₂_eq hu I' J')
      (Finset.image_mono _ sub), hh]
    exact ht _ _ _ _ (Finset.image_mono _ hi) (Finset.image_mono _ hj) (p.e I x.1,b.e J x.2)
  · intro I J x
    rw [p.reg,b.reg,q.regAt (im₂_eq hu I J),hh]
    exact he _ _ (p.e I x.1,b.e J x.2)
  · intro I J x
    rw [p.bd,b.bd,q.bdAt (im₂_eq hu I J),hh]
    exact hb _ _ (p.e I x.1,b.e J x.2)
  · intro I I' J J' y x
    rw [p.foot_iff,b.foot_iff,q.graphAt (im₂_eq hu I J) (im₂_eq hu I' J'),hh,hh]
    exact hm _ _ _ _ (p.e I' y.1,b.e J' y.2) (p.e I x.1,b.e J x.2)
  · intro y
    have surj : Function.Surjective ((h ∅ ∅) ∘ Prod.map P₀.base R₀.base) := by
      apply (h ∅ ∅).surjective.comp
      rintro ⟨x,z⟩
      exact ⟨(P₀.base.symm x,R₀.base.symm z),by simp⟩
    have aux {I : Finset κ₀} (e : I = ∅) (v : X₀ × Z₀ → Q₀.charts.space I)
        (s : Function.Surjective v) : ∃ x, HEq (v x) (Q₀.base y) := by
      subst I
      obtain ⟨x,hx⟩ := s (Q₀.base y)
      exact ⟨x,heq_of_eq hx⟩
    obtain ⟨x,hx⟩ := aux empty _ surj
    obtain ⟨z,hz'⟩ := hf x
    have : z = y := Q₀.base.injective (eq_of_heq ((base x z hz').symm.trans hx))
    exact ⟨x,this ▸ hz'⟩
end ImplicitAtlas.Full.EQ.OpenCorner
end
