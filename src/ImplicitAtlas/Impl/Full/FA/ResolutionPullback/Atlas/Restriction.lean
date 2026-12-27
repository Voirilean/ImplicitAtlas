import Mathlib
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.TransportAtlas.Main

/-!
Subatlas identifications (Pardon, arXiv:1309.2370v6, Definition 7.2.4 (i)–(iii)) are invariant
under conjugation by identifications of the four atlases, and pass to closed strata.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace ImplicitAtlas.Full.FA.ResolutionPullback.Atlas

open ImplicitAtlas.Full.FA.ResolutionPullback

/-! ### Congruences over equal index sets -/

section Congr

variable {ι : Type} {L : GA.Labels.{0, 0} ι} (C : GA.Charts.{0, 0, 0} L)

theorem act_heq {A B : Finset ι} (h : A = B) (g : GA.Gamma L A) (g' : GA.Gamma L B)
    (hg : ∀ (a : ↥A) (b : ↥B), a.1 = b.1 → HEq (g a) (g' b)) {y : C.space A} {y' : C.space B}
    (hy : HEq y y') : HEq (C.act A g y) (C.act B g' y') := by
  subst h
  obtain rfl := eq_of_heq hy
  have : g = g' := funext fun a => eq_of_heq (hg a a rfl)
  subst this
  rfl

theorem coord_congr [DecidableEq ι] {A B : Finset ι} (h : A = B) {i j : ι} (hij : i = j)
    (hi : i ∈ A) (hj : j ∈ B) {y : C.space A} {y' : C.space B} (hy : HEq y y') :
    HEq (C.coord A ⟨i, hi⟩ y) (C.coord B ⟨j, hj⟩ y') := by
  subst h hij
  obtain rfl := eq_of_heq hy
  rfl

theorem gamma_apply_heq {A : Finset ι} (g : GA.Gamma L A) (a b : ↥A) (h : a.1 = b.1) :
    HEq (g a) (g b) := by
  obtain rfl : a = b := Subtype.ext h
  rfl

variable {Y₀ : Finset ι → Type} [∀ A, TopologicalSpace (Y₀ A)]

end Congr

theorem homeo_heq_congr {I : Type*} {X Y : I → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, TopologicalSpace (Y i)] (e : ∀ i, X i ≃ₜ Y i) {a b : I} (h : a = b) {u : X a}
    {v : X b} (huv : HEq u v) : HEq (e a u) (e b v) := by
  subst h
  rw [eq_of_heq huv]

theorem heq_of_homeo_heq {I J : Type*} {X : I → Type*} {Y : J → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ j, TopologicalSpace (Y j)] (φ : I → J)
    (e : ∀ i, X i ≃ₜ Y (φ i)) {a b : I} (h : a = b) {u : X a} {v : X b}
    (huv : HEq (e a u) (e b v)) : HEq u v := by
  subst h
  exact heq_of_eq ((e a).injective (eq_of_heq huv))

theorem subtype_heq {ι : Type} {X : Finset ι → Type*} (q : ∀ A, X A → Prop) {A B : Finset ι}
    (h : A = B) (u : {z : X A // q A z}) (v : {z : X B // q B z}) (huv : HEq u.1 v.1) :
    HEq u v := by
  subst h
  exact heq_of_eq (Subtype.ext (eq_of_heq huv))

/-- Restriction of a homeomorphism to subtypes. -/
def subtypeHomeo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    {p : X → Prop} {q : Y → Prop} (h : ∀ x, p x ↔ q (e x)) : {x // p x} ≃ₜ {y // q y} where
  toEquiv := e.toEquiv.subtypeEquiv h
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem subtypeHomeo_val {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {p : X → Prop} {q : Y → Prop} (h : ∀ x, p x ↔ q (e x)) (x : {x // p x}) :
    (subtypeHomeo e h x).1 = e x.1 := rfl

/-! ### Transport of group elements along a label preserving inclusion -/

theorem exists_gamma_push {ι κ : Type} [DecidableEq κ] {labP : GA.Labels.{0, 0} ι}
    {labQ : GA.Labels.{0, 0} κ} (f : ι → κ) (hf : Function.Injective f)
    (hlab : ∀ a, labelAt labQ (f a) = labelAt labP a) (I : Finset ι) (g : GA.Gamma labP I) :
    ∃ g' : GA.Gamma labQ (I.image f),
      ∀ a : ↥I, HEq (g' ⟨f a.1, Finset.mem_image_of_mem f a.2⟩) (g a) := by
  have hΓ : ∀ a, labQ.Γ (f a) = labP.Γ a := fun a => congrArg IndexLabel.Γ (hlab a)
  have hc : ∀ c : ↥(I.image f), ∃ a : ↥I, f a.1 = c.1 := fun c => by
    obtain ⟨a, ha, h⟩ := Finset.mem_image.1 c.2
    exact ⟨⟨a, ha⟩, h⟩
  choose s hs using hc
  have key : ∀ c : ↥(I.image f), labQ.Γ c.1 = labP.Γ (s c).1 := fun c =>
    (congrArg labQ.Γ (hs c)).symm.trans (hΓ (s c).1)
  refine ⟨fun c => cast (key c).symm (g (s c)), fun a => ?_⟩
  refine (cast_heq _ _).trans ?_
  have : s ⟨f a.1, Finset.mem_image_of_mem f a.2⟩ = a := Subtype.ext (hf (hs _))
  rw [this]

/-! ### Invariance under conjugation -/

section Sandwich

variable {ι κ ι₀ κ₀ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq ι₀] [DecidableEq κ₀]

theorem isRestriction_sandwich {X Y X₀ Y₀ : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X₀] [TopologicalSpace Y₀] {labP : GA.Labels.{0, 0} ι}
    {labQ : GA.Labels.{0, 0} κ} {labP₀ : GA.Labels.{0, 0} ι₀} {labQ₀ : GA.Labels.{0, 0} κ₀}
    {P : GA.PreAtlas X labP} {Q : GA.PreAtlas Y labQ} {P₀ : GA.PreAtlas X₀ labP₀}
    {Q₀ : GA.PreAtlas Y₀ labQ₀} {a : ι → ι₀} {b : κ → κ₀} {f : ι → κ} {f₀ : ι₀ → κ₀}
    (gA : X ≃ X₀) (gB : Y ≃ Y₀) {rel₀ : X₀ → Y₀ → Prop} {rel : X → Y → Prop}
    {hA : ∀ I, P.charts.space I ≃ₜ P₀.charts.space (I.image a)}
    {hB : ∀ I, Q.charts.space I ≃ₜ Q₀.charts.space (I.image b)}
    {h₀ : ∀ I, P₀.charts.space I ≃ₜ Q₀.charts.space (I.image f₀)}
    {h : ∀ I, P.charts.space I ≃ₜ Q.charts.space (I.image f)}
    (RA : IsRestriction P P₀ a (fun x y => y = gA x) hA)
    (RB : IsRestriction Q Q₀ b (fun x y => y = gB x) hB)
    (R₀ : IsRestriction P₀ Q₀ f₀ rel₀ h₀)
    (hab : ∀ i, b (f i) = f₀ (a i))
    (hh : ∀ I y, HEq (hB (I.image f) (h I y)) (h₀ (I.image a) (hA I y)))
    (hrel : ∀ x y, rel x y ↔ rel₀ (gA x) (gB y)) :
    IsRestriction P Q f rel h := by
  obtain ⟨Ainj, Alab, Aact, Acoord, Afoot, Areg, Abd, Agraph, _, _, Abase⟩ := RA
  obtain ⟨Binj, Blab, Bact, Bcoord, Bfoot, Breg, Bbd, Bgraph, _, _, Bbase⟩ := RB
  obtain ⟨Finj, Flab, Fact, Fcoord, Ffoot, Freg, Fbd, Fgraph, Ftot, Ftot', Fbase⟩ := R₀
  have E : ∀ I : Finset ι, (I.image a).image f₀ = (I.image f).image b := fun I => by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun i _ => (hab i).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    apply Ainj
    apply Finj
    rw [← hab, ← hab, hxy]
  · intro i
    rw [← Blab (f i), hab, Flab, Alab]
  · intro I g g' hg y
    obtain ⟨g₀, hg₀⟩ := exists_gamma_push a Ainj Alab I g
    obtain ⟨g₁, hg₁⟩ := exists_gamma_push f₀ Finj Flab (I.image a) g₀
    obtain ⟨g₂, hg₂⟩ := exists_gamma_push b Binj Blab (I.image f) g'
    apply (hB (I.image f)).injective
    rw [Bact (I.image f) g' g₂ hg₂]
    apply eq_of_heq
    refine (hh I _).trans ?_
    rw [Aact I g g₀ hg₀, Fact (I.image a) g₀ g₁ hg₁]
    refine act_heq _ (E I) g₁ g₂ (fun c₁ c₂ hc => ?_) (hh I y).symm
    obtain ⟨c₁, m₁⟩ := c₁
    obtain ⟨c₂, m₂⟩ := c₂
    change c₁ = c₂ at hc
    obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.1 m₁
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi₀
    obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_image.1 m₂
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hj₀
    have hij : i = j := Ainj (Finj (hc.trans (hab j)))
    subst hij
    refine (hg₁ ⟨a i, hi₀⟩).trans ((hg₀ ⟨i, hi⟩).trans ?_)
    exact ((hg₂ ⟨f i, hj₀⟩).trans (hg ⟨i, hi⟩)).symm
  · intro I i y
    have c1 := Bcoord (I.image f) ⟨f i.1, Finset.mem_image_of_mem f i.2⟩ (h I y)
    have c2 := Fcoord (I.image a) ⟨a i.1, Finset.mem_image_of_mem a i.2⟩ (hA I y)
    have c3 := Acoord I i y
    exact c1.symm.trans ((coord_congr _ (E I).symm (hab i.1) _ _ (hh I y)).trans (c2.trans c3))
  · intro I J hIJ y
    rw [Afoot I J hIJ y, Ffoot (I.image a) (J.image a) (Finset.image_subset_image hIJ) (hA I y),
      Bfoot (I.image f) (J.image f) (Finset.image_subset_image hIJ) (h I y)]
    exact foot_mem_congr _ (E I) (E J) (hh I y).symm
  · intro I y
    rw [Areg I y, Freg (I.image a) (hA I y), Breg (I.image f) (h I y)]
    exact reg_mem_congr _ (E I) (hh I y).symm
  · intro I y
    rw [Abd I y, Fbd (I.image a) (hA I y), Bbd (I.image f) (h I y)]
    exact bd_mem_congr _ (E I) (hh I y).symm
  · intro I J y x
    rw [Agraph I J y x, Fgraph (I.image a) (J.image a) (hA J y) (hA I x),
      Bgraph (I.image f) (J.image f) (h J y) (h I x)]
    exact graph_congr _ Q₀.transitions (E I) (E J) (hh J y).symm (hh I x).symm
  · intro x
    obtain ⟨y₀, hy₀⟩ := Ftot (gA x)
    refine ⟨gB.symm y₀, (hrel _ _).2 ?_⟩
    rw [gB.apply_symm_apply]
    exact hy₀
  · intro y
    obtain ⟨x₀, hx₀⟩ := Ftot' (gB y)
    refine ⟨gA.symm x₀, (hrel _ _).2 ?_⟩
    rw [gA.apply_symm_apply]
    exact hx₀
  · intro x y hxy
    have h1 := Abase x (gA x) rfl
    have h2 := Fbase (gA x) (gB y) ((hrel _ _).1 hxy)
    have h3 := Bbase y (gB y) rfl
    have e1 : (∅ : Finset ι).image a = ∅ := Finset.image_empty _
    have e2 : (∅ : Finset ι).image f = ∅ := Finset.image_empty _
    refine heq_of_homeo_heq (fun A : Finset κ => A.image b) hB e2 ?_
    exact (hh ∅ _).trans ((homeo_heq_congr (X := fun A => P₀.charts.space A)
      (Y := fun A => Q₀.charts.space (A.image f₀)) h₀ e1 h1).trans (h2.trans h3.symm))

theorem disjSum_image_map {ι₁ ι₂ κ₁ κ₂ : Type} [DecidableEq κ₁] [DecidableEq κ₂] (a₁ : ι₁ → κ₁)
    (a₂ : ι₂ → κ₂) (I : Finset ι₁) (J : Finset ι₂) :
    (I.image a₁).disjSum (J.image a₂) = (I.disjSum J).image (Sum.map a₁ a₂) := by
  ext (x | x) <;> simp

end Sandwich

section ProdSandwich

variable {ι₁ ι₂ κ ι₁₀ ι₂₀ κ₀ : Type} [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ]
  [DecidableEq ι₁₀] [DecidableEq ι₂₀] [DecidableEq κ₀]

theorem isRestrictionOfProd_sandwich {X₁ X₂ Y X₁₀ X₂₀ Y₀ : Type} [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace Y] [TopologicalSpace X₁₀] [TopologicalSpace X₂₀]
    [TopologicalSpace Y₀] {lab₁ : GA.Labels.{0, 0} ι₁} {lab₂ : GA.Labels.{0, 0} ι₂}
    {labQ : GA.Labels.{0, 0} κ} {lab₁₀ : GA.Labels.{0, 0} ι₁₀} {lab₂₀ : GA.Labels.{0, 0} ι₂₀}
    {labQ₀ : GA.Labels.{0, 0} κ₀} {P₁ : GA.PreAtlas X₁ lab₁} {P₂ : GA.PreAtlas X₂ lab₂}
    {Q : GA.PreAtlas Y labQ} {P₁₀ : GA.PreAtlas X₁₀ lab₁₀} {P₂₀ : GA.PreAtlas X₂₀ lab₂₀}
    {Q₀ : GA.PreAtlas Y₀ labQ₀} {a₁ : ι₁ → ι₁₀} {a₂ : ι₂ → ι₂₀} {b : κ → κ₀}
    {f : ι₁ ⊕ ι₂ → κ} {f₀ : ι₁₀ ⊕ ι₂₀ → κ₀} (g₁ : X₁ ≃ X₁₀) (g₂ : X₂ ≃ X₂₀) (gQ : Y ≃ Y₀)
    {rel₀ : X₁₀ × X₂₀ → Y₀ → Prop} {rel : X₁ × X₂ → Y → Prop}
    {h₁ : ∀ I, P₁.charts.space I ≃ₜ P₁₀.charts.space (I.image a₁)}
    {h₂ : ∀ I, P₂.charts.space I ≃ₜ P₂₀.charts.space (I.image a₂)}
    {hQ : ∀ I, Q.charts.space I ≃ₜ Q₀.charts.space (I.image b)}
    {h₀ : ∀ (I : Finset ι₁₀) (J : Finset ι₂₀),
      P₁₀.charts.space I × P₂₀.charts.space J ≃ₜ Q₀.charts.space ((I.disjSum J).image f₀)}
    {h : ∀ (I : Finset ι₁) (J : Finset ι₂),
      P₁.charts.space I × P₂.charts.space J ≃ₜ Q.charts.space ((I.disjSum J).image f)}
    (RA : IsRestriction P₁ P₁₀ a₁ (fun x y => y = g₁ x) h₁)
    (RB : IsRestriction P₂ P₂₀ a₂ (fun x y => y = g₂ x) h₂)
    (RQ : IsRestriction Q Q₀ b (fun x y => y = gQ x) hQ)
    (R₀ : IsRestrictionOfProd P₁₀ P₂₀ Q₀ f₀ rel₀ h₀)
    (hab : ∀ i, b (f i) = f₀ (Sum.map a₁ a₂ i))
    (hh : ∀ I J y, HEq (hQ ((I.disjSum J).image f) (h I J y))
      (h₀ (I.image a₁) (J.image a₂) (h₁ I y.1, h₂ J y.2)))
    (hrel : ∀ x y, rel x y ↔ rel₀ (g₁ x.1, g₂ x.2) (gQ y)) :
    IsRestrictionOfProd P₁ P₂ Q f rel h := by
  obtain ⟨Ainj, Alab, Aact, Acoord, Afoot, Areg, Abd, Agraph, _, _, Abase⟩ := RA
  obtain ⟨Binj, Blab, Bact, Bcoord, Bfoot, Breg, Bbd, Bgraph, _, _, Bbase⟩ := RB
  obtain ⟨Qinj, Qlab, Qact, Qcoord, Qfoot, Qreg, Qbd, Qgraph, _, _, Qbase⟩ := RQ
  obtain ⟨Finj, Flabl, Flabr, Fact, Fcoordl, Fcoordr, Ffoot, Freg, Fbd, Fgraph, Ftot, Ftot',
    Fbase⟩ := R₀
  have E : ∀ (I : Finset ι₁) (J : Finset ι₂),
      ((I.image a₁).disjSum (J.image a₂)).image f₀ = ((I.disjSum J).image f).image b :=
    fun I J => by
      rw [disjSum_image_map, Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun i _ => (hab i).symm
  have habl : ∀ i, b (f (Sum.inl i)) = f₀ (Sum.inl (a₁ i)) := fun i => hab (Sum.inl i)
  have habr : ∀ i, b (f (Sum.inr i)) = f₀ (Sum.inr (a₂ i)) := fun i => hab (Sum.inr i)
  have finj : Function.Injective f := fun x y hxy =>
    (Sum.map_injective.2 ⟨Ainj, Binj⟩) (Finj (by rw [← hab, ← hab, hxy]))
  refine ⟨finj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [← Qlab (f (Sum.inl i)), habl, Flabl, Alab]
  · intro i
    rw [← Qlab (f (Sum.inr i)), habr, Flabr, Blab]
  · intro I J k₁ k₂ g' hk₁ hk₂ y₁ y₂
    obtain ⟨k₁₀, hk₁₀⟩ := exists_gamma_push a₁ Ainj Alab I k₁
    obtain ⟨k₂₀, hk₂₀⟩ := exists_gamma_push a₂ Binj Blab J k₂
    obtain ⟨gb, hgb⟩ := exists_gamma_push b Qinj Qlab ((I.disjSum J).image f) g'
    let g'0 : GA.Gamma labQ₀ (((I.image a₁).disjSum (J.image a₂)).image f₀) := fun c =>
      gb ⟨c.1, E I J ▸ c.2⟩
    have c1 : ∀ x : ↥(I.image a₁), HEq (g'0 ⟨f₀ (Sum.inl x.1),
        Finset.mem_image_of_mem f₀ (Finset.inl_mem_disjSum.mpr x.2)⟩) (k₁₀ x) := by
      rintro ⟨x, hx⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      have m : f (Sum.inl i) ∈ (I.disjSum J).image f :=
        Finset.mem_image_of_mem f (Finset.inl_mem_disjSum.mpr hi)
      refine (gamma_apply_heq gb _ ⟨b (f (Sum.inl i)), Finset.mem_image_of_mem b m⟩
        (habl i).symm).trans ?_
      exact (hgb ⟨_, m⟩).trans ((hk₁ ⟨i, hi⟩).trans (hk₁₀ ⟨i, hi⟩).symm)
    have c2 : ∀ x : ↥(J.image a₂), HEq (g'0 ⟨f₀ (Sum.inr x.1),
        Finset.mem_image_of_mem f₀ (Finset.inr_mem_disjSum.mpr x.2)⟩) (k₂₀ x) := by
      rintro ⟨x, hx⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      have m : f (Sum.inr i) ∈ (I.disjSum J).image f :=
        Finset.mem_image_of_mem f (Finset.inr_mem_disjSum.mpr hi)
      refine (gamma_apply_heq gb _ ⟨b (f (Sum.inr i)), Finset.mem_image_of_mem b m⟩
        (habr i).symm).trans ?_
      exact (hgb ⟨_, m⟩).trans ((hk₂ ⟨i, hi⟩).trans (hk₂₀ ⟨i, hi⟩).symm)
    apply (hQ ((I.disjSum J).image f)).injective
    rw [Qact _ g' gb hgb]
    apply eq_of_heq
    refine (hh I J _).trans ?_
    simp only
    rw [Aact I k₁ k₁₀ hk₁₀, Bact J k₂ k₂₀ hk₂₀,
      Fact (I.image a₁) (J.image a₂) k₁₀ k₂₀ g'0 c1 c2]
    refine act_heq _ (E I J) g'0 gb (fun c c' hc => ?_) (hh I J (y₁, y₂)).symm
    exact gamma_apply_heq gb _ c' hc
  · intro I J i y
    have m : f (Sum.inl i.1) ∈ (I.disjSum J).image f :=
      Finset.mem_image_of_mem f (Finset.inl_mem_disjSum.mpr i.2)
    have c1 := Qcoord ((I.disjSum J).image f) ⟨_, m⟩ (h I J y)
    have c2 := Fcoordl (I.image a₁) (J.image a₂) ⟨a₁ i.1, Finset.mem_image_of_mem a₁ i.2⟩
      (h₁ I y.1, h₂ J y.2)
    have c3 := Acoord I i y.1
    exact c1.symm.trans ((coord_congr _ (E I J).symm (habl i.1) _ _ (hh I J y)).trans
      (c2.trans c3))
  · intro I J i y
    have m : f (Sum.inr i.1) ∈ (I.disjSum J).image f :=
      Finset.mem_image_of_mem f (Finset.inr_mem_disjSum.mpr i.2)
    have c1 := Qcoord ((I.disjSum J).image f) ⟨_, m⟩ (h I J y)
    have c2 := Fcoordr (I.image a₁) (J.image a₂) ⟨a₂ i.1, Finset.mem_image_of_mem a₂ i.2⟩
      (h₁ I y.1, h₂ J y.2)
    have c3 := Bcoord J i y.2
    exact c1.symm.trans ((coord_congr _ (E I J).symm (habr i.1) _ _ (hh I J y)).trans
      (c2.trans c3))
  · intro I I' J J' hI hJ y
    have hsub : (I.disjSum J).image f ⊆ (I'.disjSum J').image f :=
      Finset.image_subset_image (Finset.disjSum_mono hI hJ)
    rw [Afoot I I' hI y.1, Bfoot J J' hJ y.2, Qfoot _ _ hsub (h I J y)]
    exact (Ffoot (I.image a₁) (I'.image a₁) (J.image a₂) (J'.image a₂)
      (Finset.image_subset_image hI) (Finset.image_subset_image hJ) (h₁ I y.1, h₂ J y.2)).trans
      (foot_mem_congr _ (E I J) (E I' J') (hh I J y).symm)
  · intro I J y
    rw [Areg I y.1, Breg J y.2, Qreg _ (h I J y)]
    exact (Freg (I.image a₁) (J.image a₂) (h₁ I y.1, h₂ J y.2)).trans
      (reg_mem_congr _ (E I J) (hh I J y).symm)
  · intro I J y
    rw [Abd I y.1, Bbd J y.2, Qbd _ (h I J y)]
    exact (Fbd (I.image a₁) (J.image a₂) (h₁ I y.1, h₂ J y.2)).trans
      (bd_mem_congr _ (E I J) (hh I J y).symm)
  · intro I I' J J' y x
    rw [Agraph I I' y.1 x.1, Bgraph J J' y.2 x.2, Qgraph _ _ (h I' J' y) (h I J x)]
    exact (Fgraph (I.image a₁) (I'.image a₁) (J.image a₂) (J'.image a₂)
      (h₁ I' y.1, h₂ J' y.2) (h₁ I x.1, h₂ J x.2)).trans
      (graph_congr _ Q₀.transitions (E I J) (E I' J') (hh I' J' y).symm (hh I J x).symm)
  · intro x
    obtain ⟨y₀, hy₀⟩ := Ftot (g₁ x.1, g₂ x.2)
    refine ⟨gQ.symm y₀, (hrel _ _).2 ?_⟩
    rw [gQ.apply_symm_apply]
    exact hy₀
  · intro y
    obtain ⟨x₀, hx₀⟩ := Ftot' (gQ y)
    refine ⟨(g₁.symm x₀.1, g₂.symm x₀.2), (hrel _ _).2 ?_⟩
    simp only [Equiv.apply_symm_apply]
    exact hx₀
  · intro x y hxy
    have k1 := Abase x.1 (g₁ x.1) rfl
    have k2 := Bbase x.2 (g₂ x.2) rfl
    have k3 := Fbase (g₁ x.1, g₂ x.2) (gQ y) ((hrel _ _).1 hxy)
    have k4 := Qbase y (gQ y) rfl
    have e1 : (∅ : Finset ι₁).image a₁ = ∅ := Finset.image_empty _
    have e2 : (∅ : Finset ι₂).image a₂ = ∅ := Finset.image_empty _
    have e3 : ((∅ : Finset ι₁).disjSum (∅ : Finset ι₂)).image f = ∅ := rfl
    refine heq_of_homeo_heq (fun A : Finset κ => A.image b) hQ e3 ?_
    have congr₀ : ∀ {A A' : Finset ι₁₀} {B B' : Finset ι₂₀}, A = A' → B = B' →
        ∀ {u : P₁₀.charts.space A} {u' : P₁₀.charts.space A'} {v : P₂₀.charts.space B}
          {v' : P₂₀.charts.space B'}, HEq u u' → HEq v v' → HEq (h₀ A B (u, v)) (h₀ A' B' (u', v')) := by
      rintro A _ B _ rfl rfl u u' v v' hu hv
      rw [eq_of_heq hu, eq_of_heq hv]
    exact (hh ∅ ∅ _).trans ((congr₀ e1 e2 k1 k2).trans (k3.trans k4.symm))

end ProdSandwich

/-! ### Closed strata -/

section Closed

variable {X X' S S' ι κ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace X'] [CompactSpace X'] [T2Space X'] [PartialOrder S] [Fintype S]
  [PartialOrder S'] [Fintype S'] [DecidableEq ι] [DecidableEq κ] {d d' : ℤ}
  (T : VA.StratifiedAtlas X S κ d) (SA : VA.StratifiedAtlas X' S' ι d')

theorem foot_closed (s : S') (I J : Finset ι) (y : (SA.closedStratumCharts s).space J)
    (x : (SA.closedStratumCharts s).space I) :
    GA.Foot (SA.closedStratumTransitions s) I J y x ↔
      GA.Foot SA.atlas.transitions I J y.1 x.1 := by
  constructor
  · rintro ⟨h, z, e⟩
    exact ⟨h, z, congrArg Subtype.val e⟩
  · rintro ⟨h, z, e⟩
    exact ⟨h, z, Subtype.ext e⟩

theorem isRestriction_closedStratum (G : X ≃ₜ X') {r : κ → ι}
    (h : ∀ I, T.atlas.charts.space I ≃ₜ SA.atlas.charts.space (I.image r))
    (R : IsRestriction T.atlas.toPre SA.atlas.toPre r (fun x y => y = G x) h) (s : S) (s' : S')
    (hle : ∀ I y, SA.chartLevel _ (h I y) ≤ s' ↔ T.chartLevel I y ≤ s)
    (hlt : ∀ I y, SA.chartLevel _ (h I y) < s' ↔ T.chartLevel I y < s)
    (gA : ↥(VA.closedStratum T.baseStrata s) ≃ ↥(VA.closedStratum SA.baseStrata s'))
    (hgA : ∀ x, (gA x).1 = G x.1) :
    IsRestriction (T.closedStratumPre s) (SA.closedStratumPre s') r (fun x y => y = gA x)
      (fun I => subtypeHomeo (h I) (fun y => (hle I y).symm)) := by
  obtain ⟨Rinj, Rlab, Ract, Rcoord, Rfoot, Rreg, Rbd, Rgraph, _, _, Rbase⟩ := R
  refine ⟨Rinj, Rlab, ?_, ?_, ?_, ?_, ?_, ?_, fun x => ⟨gA x, rfl⟩,
    fun y => ⟨gA.symm y, (gA.apply_symm_apply y).symm⟩, ?_⟩
  · intro I g g' hg y
    exact Subtype.ext (Ract I g g' hg y.1)
  · intro I a y
    exact Rcoord I a y.1
  · intro I J hIJ y
    exact Rfoot I J hIJ y.1
  · intro I y
    exact Rreg I y.1
  · intro I y
    exact (hlt I y.1).symm
  · intro I J y x
    refine (foot_closed T s I J y x).trans ((Rgraph I J y.1 x.1).trans ?_)
    exact (foot_closed SA s' (I.image r) (J.image r)
      (subtypeHomeo (h J) (fun y => (hle J y).symm) y)
      (subtypeHomeo (h I) (fun y => (hle I y).symm) x)).symm
  · rintro x y rfl
    refine subtype_heq (ι := ι) (X := fun A => SA.atlas.charts.space A)
      (fun A z => SA.chartLevel A z ≤ s') (Finset.image_empty r) _ _ ?_
    show HEq (h ∅ (T.atlas.base x.1)) (SA.atlas.base (gA x).1)
    rw [hgA]
    exact Rbase x.1 (G x.1) rfl

end Closed

end ImplicitAtlas.Full.FA.ResolutionPullback.Atlas

end
