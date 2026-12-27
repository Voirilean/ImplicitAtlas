import ImplicitAtlas.Impl.Full.FA.CofibrantExists.Solve.Shapes
import ImplicitAtlas.Impl.Full.FA.CofibrantExists.Order

/-!
Pardon §7.1, proof of Lemma 7.4.4 and Definition 7.4.5: an F-module built over a given one from
compatible maps out of the proper tensor words. The product and face maps of the new F-module are
the maps at the codimension one choices, and its composites are the given maps.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA.CofibrantExists.Solve

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.FModule ImplicitAtlas.Full.FA.FlowFactors
open scoped Classical

universe v u

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C]

theorem prod_dim {T X Y : FlowTriple P} (d : ProdDatum T X Y) : X.n + Y.n = T.n := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  show k.val + (T.n - k.val) = T.n
  have := k.isLt
  omega

theorem prod_dim_left {T X Y : FlowTriple P} (d : ProdDatum T X Y) : X.n = d.k.val :=
  (congrArg FlowTriple.n d.left_eq).symm

theorem face_dim {T X : FlowTriple P} (d : FaceDatum T X) : X.n + 1 = T.n := by
  obtain ⟨k, h0, hn, rfl⟩ := d
  show T.n - 1 + 1 = T.n
  omega

theorem sface_j_ne {T X : FlowTriple P} (e : FaceDatum T X) (a : FlowFactors X)
    (x : Fin ((sface e a).ell + 1)) : (sface e a).j x ≠ e.k := by
  obtain ⟨k, h0, hn, rfl⟩ := e
  exact FlowFactors.insertVertex_avoids T k h0 hn a x

theorem sface_top_gap {T X : FlowTriple P} (e : FaceDatum T X) (u : FlowFactors X)
    (k : Fin (X.n + 1)) (hu : ∀ y, u.j y ≠ k)
    (g : Fin ((sface e (FlowFactors.top X)).ell + 1)) (hg : g.val = k.val)
    (y : Fin ((sface e u).ell + 1)) : (sface e u).j y ≠ (sface e (FlowFactors.top X)).j g := by
  obtain ⟨k0, h0, hn, rfl⟩ := e
  intro h
  exact hu y (((omitPos k0 h0 hn).strict.injective h).trans (Fin.ext hg))

theorem sprod_top_j {T X Y : FlowTriple P} (d : ProdDatum T X Y)
    (g : Fin ((sprod d (FlowFactors.top X) (FlowFactors.top Y)).ell + 1)) :
    ((sprod d (FlowFactors.top X) (FlowFactors.top Y)).j g).val = g.val := by
  have h := CofibrantExists.val_eq_of_strictMono _
    (sprod d (FlowFactors.top X) (FlowFactors.top Y)).j_mono
    (show (sprod d (FlowFactors.top X) (FlowFactors.top Y)).ell = T.n by
      rw [sprod_ell]; exact prod_dim d) g
  exact h

theorem sprod_top_a1 {T X Y : FlowTriple P} (d : ProdDatum T X Y)
    (h : 1 < (sprod d (FlowFactors.top X) (FlowFactors.top Y)).m + 1) :
    ((sprod d (FlowFactors.top X) (FlowFactors.top Y)).a ⟨1, h⟩).val = X.n := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  have h1 := FlowFactors.Join.cutsL T k q hl hr (FlowFactors.top (T.left k q hl))
    (FlowFactors.top (T.right k q hr)) ⟨1, h⟩ ⟨1, by show 1 < 1 + 1; omega⟩ rfl
  exact congrArg Fin.val h1

theorem datum_of_slot_zero {t : FlowTriple P} {a b : FlowFactors t} {c : Coarsens a b}
    {h : c.IsFace} (p : c.FacePosition h) (hs : p.slot.val = 0) : p.datum.k.val = p.gap := by
  have h0 : p.slot.castSucc = 0 := Fin.ext (by simpa using hs)
  rw [p.index, h0, b.a_first]
  simp

theorem via_iso {K M3 K' M2 N : C} (k3 : K ≅ M3) (k2 : K' ≅ M2) (e : K ⟶ K') (m : M3 ⟶ M2)
    (j : K' ⟶ N) (h : e ≫ k2.hom = k3.hom ≫ m) : m ≫ k2.inv ≫ j = k3.inv ≫ e ≫ j := by
  have hm : m = k3.inv ≫ e ≫ k2.hom := by rw [h, Iso.inv_hom_id_assoc]
  rw [hm]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-! ## The data -/

structure LiftData (A : FModule C P) where
  S : FlowTriple P → Prop
  Sprod : ∀ {T X Y : FlowTriple P}, ProdDatum T X Y → S X → S Y → S T
  Sface : ∀ {T X : FlowTriple P}, FaceDatum T X → S X → S T
  X : FlowTriple P → C
  hzero : ∀ M N : C, IsZero M ∨ IsZero N → IsZero (M ⊗ N)
  hA0 : ∀ t, ¬S t → IsZero (A.obj t)
  ρ : ∀ t, X t ⟶ A.obj t
  J : ∀ {t : FlowTriple P} (u : FlowFactors t), (∀ i, S (u.factor i)) → u.codim ≠ 0 →
    (A.tensorFactors u ⟶ X t)
  J_block : ∀ {t : FlowTriple P} {u v : FlowFactors t} (c : Coarsens u v)
    (hu : ∀ i, S (u.factor i)) (hv : ∀ i, S (v.factor i)) (hu0 : u.codim ≠ 0) (hv0 : v.codim ≠ 0),
    A.blockArrow c ≫ J v hv hv0 = J u hu hu0
  J_ρ : ∀ {t : FlowTriple P} (u : FlowFactors t) (hu : ∀ i, S (u.factor i)) (hu0 : u.codim ≠ 0),
    J u hu hu0 ≫ ρ t = A.compose u

namespace LiftData

variable {A : FModule C P} (L : LiftData A)

/-! ### The codimension one choices -/

def Pc {T X Y : FlowTriple P} (d : ProdDatum T X Y) : FlowFactors T :=
  sprod d (FlowFactors.top X) (FlowFactors.top Y)

def Fc {T X : FlowTriple P} (e : FaceDatum T X) : FlowFactors T := sface e (FlowFactors.top X)

theorem Pm {T X Y : FlowTriple P} (d : ProdDatum T X Y) : (Pc d).m = 2 :=
  (sprod_m d _ _).trans rfl

theorem Pell {T X Y : FlowTriple P} (d : ProdDatum T X Y) : (Pc d).ell = T.n :=
  (sprod_ell d _ _).trans (prod_dim d)

theorem Pf0 {T X Y : FlowTriple P} (d : ProdDatum T X Y) :
    (Pc d).factor ⟨0, by rw [Pm]; omega⟩ = X :=
  (sprod_factor_left d _ _ _ ⟨0, Nat.one_pos⟩ rfl).trans (FlowFactors.top_factor X _)

theorem Pf1 {T X Y : FlowTriple P} (d : ProdDatum T X Y) :
    (Pc d).factor ⟨1, by rw [Pm]; omega⟩ = Y :=
  (sprod_factor_right d _ _ _ ⟨0, Nat.one_pos⟩ rfl).trans (FlowFactors.top_factor Y _)

theorem Pa1 {T X Y : FlowTriple P} (d : ProdDatum T X Y) (h : 1 < (Pc d).m + 1) :
    ((Pc d).a ⟨1, h⟩).val = X.n := sprod_top_a1 d h

theorem Pj {T X Y : FlowTriple P} (d : ProdDatum T X Y) (g : Fin ((Pc d).ell + 1)) :
    ((Pc d).j g).val = g.val := sprod_top_j d g

theorem Pcodim {T X Y : FlowTriple P} (d : ProdDatum T X Y) : (Pc d).codim ≠ 0 := by
  have := Pm d
  unfold FlowFactors.codim
  omega

theorem Psupp {T X Y : FlowTriple P} (d : ProdDatum T X Y) (hX : L.S X) (hY : L.S Y) :
    ∀ i, L.S ((Pc d).factor i) :=
  sprod_supp d _ _ L.S (fun i => by rw [FlowFactors.top_factor]; exact hX)
    (fun i => by rw [FlowFactors.top_factor]; exact hY)

theorem Fm {T X : FlowTriple P} (e : FaceDatum T X) : (Fc e).m = 1 := (sface_m e _).trans rfl

theorem Fell {T X : FlowTriple P} (e : FaceDatum T X) : (Fc e).ell = X.n :=
  (sface_ell e _).trans rfl

theorem Ff {T X : FlowTriple P} (e : FaceDatum T X) :
    (Fc e).factor ⟨0, by rw [Fm]; omega⟩ = X :=
  (sface_factor e _ _ ⟨0, Nat.one_pos⟩ rfl).trans (FlowFactors.top_factor X _)

theorem Fj {T X : FlowTriple P} (e : FaceDatum T X) (y : Fin ((Fc e).ell + 1)) :
    ((Fc e).j y).val = if y.val < e.k.val then y.val else y.val + 1 := by
  obtain ⟨k, hk0, hkn, hX'⟩ := e
  revert hX'
  generalize X = X'
  intro hX'
  subst hX'
  intro y
  exact succAbove_val k _

theorem Fcodim {T X : FlowTriple P} (e : FaceDatum T X) : (Fc e).codim ≠ 0 := by
  have h1 := Fm e
  have h2 := Fell e
  have h3 := face_dim e
  unfold FlowFactors.codim
  omega

theorem Fsupp {T X : FlowTriple P} (e : FaceDatum T X) (hX : L.S X) :
    ∀ i, L.S ((Fc e).factor i) :=
  sface_supp e _ L.S (fun i => by rw [FlowFactors.top_factor]; exact hX)

/-! ### The product and face maps -/

def piM {T X Y : FlowTriple P} (d : ProdDatum T X Y) : A.obj X ⊗ A.obj Y ⟶ L.X T :=
  if h : L.S X ∧ L.S Y then
    (kap2 A (Pc d) (Pm d) (Pf0 d) (Pf1 d)).inv ≫ L.J (Pc d) (L.Psupp d h.1 h.2) (Pcodim d)
  else 0

def sg {T X : FlowTriple P} (e : FaceDatum T X) : A.obj X ⟶ L.X T :=
  if h : L.S X then (kap1 A (Fc e) (Fm e) (Ff e)).inv ≫ L.J (Fc e) (L.Fsupp e h) (Fcodim e)
  else 0

theorem piM_ρ {T X Y : FlowTriple P} (d : ProdDatum T X Y) :
    L.piM d ≫ L.ρ T = A.toFModuleData.prodMap d := by
  unfold piM
  split
  · rename_i h
    obtain ⟨c⟩ := (FlowFactors.le_def _ _).mp (FlowFactors.le_top (Pc d))
    have hp : c.IsProd := ⟨by rw [Pm]; rfl, (Pell d).symm⟩
    rw [Category.assoc, L.J_ρ, ← A.elemStep_compose c (Or.inl hp), compose_top_kap,
      shape_prod21 A c hp (Or.inl hp) (Pm d) rfl d (FlowFactors.top_factor T _) (Pf0 d) (Pf1 d),
      Iso.inv_hom_id_assoc]
  · rename_i h
    exact (L.hzero _ _ ((not_and_or.mp h).imp (L.hA0 X) (L.hA0 Y))).eq_of_src _ _

theorem sg_ρ {T X : FlowTriple P} (e : FaceDatum T X) :
    L.sg e ≫ L.ρ T = A.toFModuleData.faceMap e := by
  unfold sg
  split
  · rename_i h
    obtain ⟨c⟩ := (FlowFactors.le_def _ _).mp (FlowFactors.le_top (Fc e))
    have hf : c.IsFace := ⟨by rw [Fm]; rfl, by rw [Fell]; exact (face_dim e).symm⟩
    have hk : ∀ p : c.FacePosition hf, p.datum.k.val = e.k.val := by
      intro p
      have hs : p.slot.val = 0 := by
        have : p.slot.val < 1 := p.slot.isLt
        omega
      rw [datum_of_slot_zero p hs]
      refine gap_eq p ⟨e.k.val, e.k.isLt⟩ (fun y hy => ?_)
      exact sface_j_ne e _ y (hy.trans (Fin.ext rfl))
    rw [Category.assoc, L.J_ρ, ← A.elemStep_compose c (Or.inr hf), compose_top_kap,
      shape_face11 A c hf (Or.inr hf) (Fm e) rfl e (FlowFactors.top_factor T _) (Ff e) hk,
      Iso.inv_hom_id_assoc]
  · rename_i h
    exact (L.hA0 X h).eq_of_src _ _

/-! ### The F-module -/

def data : FModuleData C P where
  obj := L.X
  prod T k q hl hr := (L.ρ _ ⊗ L.ρ _) ≫ L.piM (ProdDatum.self T k q hl hr)
  face T k h0 hn := L.ρ _ ≫ L.sg (FaceDatum.self T k h0 hn)

theorem data_prodMap {T X Y : FlowTriple P} (d : ProdDatum T X Y) :
    L.data.prodMap d = (L.ρ X ⊗ L.ρ Y) ≫ L.piM d := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  exact L.data.prodMap_self T k q hl hr

theorem data_faceMap {T X : FlowTriple P} (e : FaceDatum T X) :
    L.data.faceMap e = L.ρ X ≫ L.sg e := by
  obtain ⟨k, h0, hn, rfl⟩ := e
  exact L.data.faceMap_self T k h0 hn

theorem assocK {T T1 T2 X Y D : FlowTriple P} (d1 : ProdDatum T1 X Y) (d2 : ProdDatum T T1 D)
    (d3 : ProdDatum T2 Y D) (d4 : ProdDatum T X T2) :
    (A.toFModuleData.prodMap d1 ⊗ 𝟙 (A.obj D)) ≫ L.piM d2 =
      (α_ (A.obj X) (A.obj Y) (A.obj D)).hom ≫
        (𝟙 (A.obj X) ⊗ A.toFModuleData.prodMap d3) ≫ L.piM d4 := by
  by_cases h : L.S X ∧ L.S Y ∧ L.S D
  swap
  · have hz : IsZero ((A.obj X ⊗ A.obj Y) ⊗ A.obj D) := by
      refine L.hzero _ _ ?_
      by_cases hX : L.S X
      · by_cases hY : L.S Y
        · exact Or.inr (L.hA0 D fun hD => h ⟨hX, hY, hD⟩)
        · exact Or.inl (L.hzero _ _ (Or.inr (L.hA0 Y hY)))
      · exact Or.inl (L.hzero _ _ (Or.inl (L.hA0 X hX)))
    exact hz.eq_of_src _ _
  obtain ⟨hX, hY, hD⟩ := h
  have h1 : L.S T1 := L.Sprod d1 hX hY
  have h2 : L.S T2 := L.Sprod d3 hY hD
  let x : FlowFactors T := sprod d2 (Pc d1) (FlowFactors.top D)
  have xm : x.m = 3 := (sprod_m d2 _ _).trans (by rw [Pm]; rfl)
  have xf0 : x.factor ⟨0, by omega⟩ = X :=
    (sprod_factor_left d2 _ _ _ ⟨0, by rw [Pm]; omega⟩ rfl).trans (Pf0 d1)
  have xf1 : x.factor ⟨1, by omega⟩ = Y :=
    (sprod_factor_left d2 _ _ _ ⟨1, by rw [Pm]; omega⟩ rfl).trans (Pf1 d1)
  have xf2 : x.factor ⟨2, by omega⟩ = D :=
    (sprod_factor_right d2 _ _ _ ⟨0, Nat.one_pos⟩ (by rw [Pm]; rfl)).trans
      (FlowFactors.top_factor D _)
  have xsupp : ∀ i, L.S (x.factor i) :=
    sprod_supp d2 _ _ L.S (L.Psupp d1 hX hY) (fun i => by rw [FlowFactors.top_factor]; exact hD)
  have xcodim : x.codim ≠ 0 := by
    unfold FlowFactors.codim
    omega
  have xell : x.ell = X.n + Y.n + D.n :=
    (sprod_ell d2 _ _).trans (by rw [show (Pc d1).ell = X.n + Y.n from sprod_ell d1 _ _]; rfl)
  have hx : x = sprod d4 (FlowFactors.top X) (Pc d3) :=
    FlowFactors.concat_assoc d1 d2 d3 d4 _ _ _
  obtain ⟨c⟩ := (FlowFactors.le_def _ _).mp
    (show x ≤ Pc d2 from sprod_mono d2 (FlowFactors.le_top _) le_rfl)
  obtain ⟨c'⟩ := (FlowFactors.le_def _ _).mp (show x ≤ Pc d4 by
    rw [hx]
    exact sprod_mono d4 le_rfl (FlowFactors.le_top _))
  have hp : c.IsProd := ⟨by rw [Pm, xm], by
    rw [Pell, xell, prod_dim d1, prod_dim d2]⟩
  have hp' : c'.IsProd := ⟨by rw [Pm, xm], by
    rw [Pell, xell, Nat.add_assoc, prod_dim d3, prod_dim d4]⟩
  have s1 := shape_prod32_zero A c hp (Or.inl hp) xm (Pm d2) d1 (Pf0 d2) (Pf1 d2) xf0 xf1 xf2
  have s2 := shape_prod32_one A c' hp' (Or.inl hp') xm (Pm d4) d3 (Pf0 d4) (Pf1 d4) xf0 xf1 xf2
  rw [← Category.assoc (α_ (A.obj X) (A.obj Y) (A.obj D)).hom]
  unfold piM
  rw [dif_pos ⟨h1, hD⟩, dif_pos ⟨hX, h2⟩]
  rw [via_iso _ _ _ _ _ s1, via_iso _ _ _ _ _ s2, ← A.blockArrow_elem c (Or.inl hp),
    ← A.blockArrow_elem c' (Or.inl hp'), L.J_block c xsupp _ xcodim,
    L.J_block c' xsupp _ xcodim]

theorem side {T X V : FlowTriple P} (a : FaceDatum T X) (c : FaceDatum X V) (x : FlowFactors T)
    (hx : x = sface a (Fc c)) (hV : L.S V) (xm : x.m = 1) (xf : x.factor ⟨0, by omega⟩ = V)
    (xsupp : ∀ i, L.S (x.factor i)) (xcodim : x.codim ≠ 0) :
    A.toFModuleData.faceMap c ≫ L.sg a =
      (kap1 A x xm xf).inv ≫ L.J x xsupp xcodim := by
  subst hx
  have hX : L.S X := L.Sface c hV
  obtain ⟨c1⟩ := (FlowFactors.le_def _ _).mp
    (show sface a (Fc c) ≤ Fc a from sface_mono a (FlowFactors.le_top _))
  have hxe : (sface a (Fc c)).ell = V.n := (sface_ell a _).trans (Fell c)
  have hf : c1.IsFace := ⟨by rw [Fm, xm], by rw [Fell, hxe]; exact (face_dim c).symm⟩
  have hk : ∀ p : c1.FacePosition hf, p.datum.k.val = c.k.val := by
    intro p
    have hs : p.slot.val = 0 := by
      have h1 := p.slot.isLt
      have h2 := Fm a
      omega
    rw [datum_of_slot_zero p hs]
    have hlt : c.k.val < (Fc a).ell + 1 := by
      rw [Fell]
      exact c.k.isLt
    refine gap_eq p ⟨c.k.val, hlt⟩ (fun y => ?_)
    exact sface_top_gap a (Fc c) c.k (fun z => sface_j_ne c _ z) ⟨c.k.val, hlt⟩ rfl y
  have s := shape_face11 A c1 hf (Or.inr hf) xm (Fm a) c (Ff a) xf hk
  unfold sg
  rw [dif_pos hX, via_iso _ _ _ _ _ s, ← A.blockArrow_elem c1 (Or.inr hf),
    L.J_block c1 xsupp _ xcodim]

theorem faceK {T X Y V : FlowTriple P} (a : FaceDatum T X) (b : FaceDatum T Y)
    (c : FaceDatum X V) (d : FaceDatum Y V) (h1 : a.k.val < b.k.val) (h2 : c.k.val = b.k.val - 1)
    (h3 : d.k.val = a.k.val) :
    A.toFModuleData.faceMap c ≫ L.sg a = A.toFModuleData.faceMap d ≫ L.sg b := by
  by_cases hV : L.S V
  swap
  · exact (L.hA0 V hV).eq_of_src _ _
  let x : FlowFactors T := sface a (Fc c)
  have hx : x = sface b (Fc d) :=
    FlowFactors.insertVertex_insertVertex a b c d h1 h2 h3 (FlowFactors.top V)
  have xm : x.m = 1 := (sface_m a _).trans (Fm c)
  have xf : x.factor ⟨0, by omega⟩ = V :=
    (sface_factor a _ _ ⟨0, by rw [Fm]; omega⟩ rfl).trans (Ff c)
  have xsupp : ∀ i, L.S (x.factor i) := sface_supp a _ L.S (L.Fsupp c hV)
  have xcodim : x.codim ≠ 0 := by
    have hxe : x.ell = V.n := (sface_ell a _).trans (Fell c)
    have h4 := face_dim c
    have h5 := face_dim a
    unfold FlowFactors.codim
    omega
  rw [L.side a c x rfl hV xm xf xsupp xcodim, L.side b d x hx hV xm xf xsupp xcodim]

theorem prodFaceLeftK {T X Y X' T' : FlowTriple P} (d : ProdDatum T X Y) (e : FaceDatum X X')
    (d' : ProdDatum T' X' Y) (e' : FaceDatum T T') (h1 : e'.k.val = e.k.val)
    (h2 : d'.k.val + 1 = d.k.val) :
    (A.toFModuleData.faceMap e ⊗ 𝟙 (A.obj Y)) ≫ L.piM d =
      A.toFModuleData.prodMap d' ≫ L.sg e' := by
  by_cases h : L.S X' ∧ L.S Y
  swap
  · exact (L.hzero _ _ ((not_and_or.mp h).imp (L.hA0 X') (L.hA0 Y))).eq_of_src _ _
  obtain ⟨hX', hY⟩ := h
  have hX : L.S X := L.Sface e hX'
  have hT' : L.S T' := L.Sprod d' hX' hY
  let x : FlowFactors T := sprod d (Fc e) (FlowFactors.top Y)
  have hx : x = sface e' (Pc d') :=
    FlowFactors.concat_insertVertex_left d e d' e' h1 h2 _ _
  have xm : x.m = 2 := (sprod_m d _ _).trans (by rw [Fm]; rfl)
  have xf0 : x.factor ⟨0, by omega⟩ = X' :=
    (sprod_factor_left d _ _ _ ⟨0, by rw [Fm]; omega⟩ rfl).trans (Ff e)
  have xf1 : x.factor ⟨1, by omega⟩ = Y :=
    (sprod_factor_right d _ _ _ ⟨0, Nat.one_pos⟩ (by rw [Fm]; rfl)).trans (FlowFactors.top_factor Y _)
  have xsupp : ∀ i, L.S (x.factor i) :=
    sprod_supp d _ _ L.S (L.Fsupp e hX') (fun i => by rw [FlowFactors.top_factor]; exact hY)
  have xell : x.ell = X'.n + Y.n :=
    (sprod_ell d _ _).trans (by rw [Fell]; rfl)
  have xcodim : x.codim ≠ 0 := by
    unfold FlowFactors.codim
    omega
  obtain ⟨c1⟩ := (FlowFactors.le_def _ _).mp
    (show x ≤ Pc d from sprod_mono d (FlowFactors.le_top _) le_rfl)
  obtain ⟨c2⟩ := (FlowFactors.le_def _ _).mp (show x ≤ Fc e' by
    rw [hx]
    exact sface_mono e' (FlowFactors.le_top _))
  have hf : c1.IsFace := ⟨by rw [Pm, xm], by
    have h4 := face_dim e
    have h5 := prod_dim d
    rw [Pell, xell]
    omega⟩
  have hp : c2.IsProd := ⟨by rw [Fm, xm], by rw [Fell, xell, prod_dim d']⟩
  have hk : ∀ p : c1.FacePosition hf, p.datum.k.val = e.k.val := by
    intro p
    have hlt : e'.k.val < (Pc d).ell + 1 := by
      rw [Pell]
      exact e'.k.isLt
    have hgap : p.gap = e'.k.val := by
      refine gap_eq p ⟨e'.k.val, hlt⟩ (fun y hy => ?_)
      have hne : ∀ z, x.j z ≠ e'.k := by
        rw [hx]
        exact fun z => sface_j_ne e' _ z
      exact hne y (hy.trans (Fin.ext (Pj d ⟨e'.k.val, hlt⟩)))
    have hs : p.slot.val = 0 := by
      have h3 := p.slot.isLt
      have h4 := Pm d
      by_contra hne
      have h5 : p.slot.val = 1 := by omega
      have h6 := p.lo
      have h7 : (Pc d).a p.slot.castSucc = (Pc d).a ⟨1, by omega⟩ :=
        congrArg (Pc d).a (Fin.ext (by simpa using h5))
      rw [h7, Pa1 d, hgap, h1] at h6
      have h8 := e.hn
      omega
    rw [datum_of_slot_zero p hs, hgap, h1]
  have s1 := shape_face22_left A c1 hf (Or.inr hf) xm (Pm d) e (Pf0 d) (Pf1 d) xf0 xf1 hk
  have s2 := shape_prod21 A c2 hp (Or.inl hp) xm (Fm e') d' (Ff e') xf0 xf1
  unfold piM sg
  rw [dif_pos ⟨hX, hY⟩, dif_pos hT', via_iso _ _ _ _ _ s1, via_iso _ _ _ _ _ s2,
    ← A.blockArrow_elem c1 (Or.inr hf), ← A.blockArrow_elem c2 (Or.inl hp),
    L.J_block c1 xsupp _ xcodim, L.J_block c2 xsupp _ xcodim]

theorem prodFaceRightK {T X Y Y' T' : FlowTriple P} (d : ProdDatum T X Y) (e : FaceDatum Y Y')
    (d' : ProdDatum T' X Y') (e' : FaceDatum T T') (h1 : d'.k.val = d.k.val)
    (h2 : e'.k.val = d.k.val + e.k.val) :
    (𝟙 (A.obj X) ⊗ A.toFModuleData.faceMap e) ≫ L.piM d =
      A.toFModuleData.prodMap d' ≫ L.sg e' := by
  by_cases h : L.S X ∧ L.S Y'
  swap
  · exact (L.hzero _ _ ((not_and_or.mp h).imp (L.hA0 X) (L.hA0 Y'))).eq_of_src _ _
  obtain ⟨hX, hY'⟩ := h
  have hY : L.S Y := L.Sface e hY'
  have hT' : L.S T' := L.Sprod d' hX hY'
  let x : FlowFactors T := sprod d (FlowFactors.top X) (Fc e)
  have hx : x = sface e' (Pc d') :=
    FlowFactors.concat_insertVertex_right d e d' e' h1 h2 _ _
  have xm : x.m = 2 := (sprod_m d _ _).trans (by rw [Fm]; rfl)
  have xf0 : x.factor ⟨0, by omega⟩ = X :=
    (sprod_factor_left d _ _ _ ⟨0, Nat.one_pos⟩ rfl).trans (FlowFactors.top_factor X _)
  have xf1 : x.factor ⟨1, by omega⟩ = Y' :=
    (sprod_factor_right d _ _ _ ⟨0, by rw [Fm]; omega⟩ rfl).trans (Ff e)
  have xsupp : ∀ i, L.S (x.factor i) :=
    sprod_supp d _ _ L.S (fun i => by rw [FlowFactors.top_factor]; exact hX) (L.Fsupp e hY')
  have xell : x.ell = X.n + Y'.n :=
    (sprod_ell d _ _).trans (by rw [Fell]; rfl)
  have xcodim : x.codim ≠ 0 := by
    unfold FlowFactors.codim
    omega
  obtain ⟨c1⟩ := (FlowFactors.le_def _ _).mp
    (show x ≤ Pc d from sprod_mono d le_rfl (FlowFactors.le_top _))
  obtain ⟨c2⟩ := (FlowFactors.le_def _ _).mp (show x ≤ Fc e' by
    rw [hx]
    exact sface_mono e' (FlowFactors.le_top _))
  have hf : c1.IsFace := ⟨by rw [Pm, xm], by
    have h4 := face_dim e
    have h5 := prod_dim d
    rw [Pell, xell]
    omega⟩
  have hp : c2.IsProd := ⟨by rw [Fm, xm], by rw [Fell, xell, prod_dim d']⟩
  have hk : ∀ p : c1.FacePosition hf, p.datum.k.val = e.k.val := by
    intro p
    have hlt : e'.k.val < (Pc d).ell + 1 := by
      rw [Pell]
      exact e'.k.isLt
    have hgap : p.gap = e'.k.val := by
      refine gap_eq p ⟨e'.k.val, hlt⟩ (fun y hy => ?_)
      have hne : ∀ z, x.j z ≠ e'.k := by
        rw [hx]
        exact fun z => sface_j_ne e' _ z
      exact hne y (hy.trans (Fin.ext (Pj d ⟨e'.k.val, hlt⟩)))
    have hXn := prod_dim_left d
    have hs : p.slot = ⟨1, by rw [Pm]; omega⟩ := by
      have h3 := p.slot.isLt
      have h4 := Pm d
      refine Fin.ext ?_
      by_contra hne
      have h5 : p.slot.val = 0 := by
        have : p.slot.val ≠ 1 := hne
        omega
      have h6 := p.hi
      have h7 : (Pc d).a p.slot.succ = (Pc d).a ⟨1, by omega⟩ :=
        congrArg (Pc d).a (Fin.ext (by simp [h5]))
      rw [h7, Pa1 d, hgap, h2] at h6
      omega
    have h9 : (Pc d).a p.slot.castSucc = (Pc d).a ⟨1, by rw [Pm]; omega⟩ :=
      congrArg (Pc d).a (by rw [hs]; rfl)
    rw [p.index, h9, Pa1 d, hgap, h2, hXn]
    omega
  have s1 := shape_face22_right A c1 hf (Or.inr hf) xm (Pm d) e (Pf0 d) (Pf1 d) xf0 xf1 hk
  have s2 := shape_prod21 A c2 hp (Or.inl hp) xm (Fm e') d' (Ff e') xf0 xf1
  unfold piM sg
  rw [dif_pos ⟨hX, hY⟩, dif_pos hT', via_iso _ _ _ _ _ s1, via_iso _ _ _ _ _ s2,
    ← A.blockArrow_elem c1 (Or.inr hf), ← A.blockArrow_elem c2 (Or.inl hp),
    L.J_block c1 xsupp _ xcodim, L.J_block c2 xsupp _ xcodim]

/-! ### The module and its projection -/


omit [HasZeroMorphisms C] in
theorem glue_assoc {a b c a' b' c' p q r w : C} (ρa : a ⟶ a') (ρb : b ⟶ b') (ρc : c ⟶ c')
    (f1 : a ⊗ b ⟶ p) (f3 : b ⊗ c ⟶ q) (ρp : p ⟶ r) (ρq : q ⟶ w)
    (m1 : a' ⊗ b' ⟶ r) (m3 : b' ⊗ c' ⟶ w) {T : C} (π2 : r ⊗ c' ⟶ T) (π4 : a' ⊗ w ⟶ T)
    (h1 : f1 ≫ ρp = (ρa ⊗ ρb) ≫ m1) (h3 : f3 ≫ ρq = (ρb ⊗ ρc) ≫ m3)
    (K : (m1 ⊗ 𝟙 c') ≫ π2 = (α_ a' b' c').hom ≫ (𝟙 a' ⊗ m3) ≫ π4) :
    (f1 ⊗ 𝟙 c) ≫ (ρp ⊗ ρc) ≫ π2 = (α_ a b c).hom ≫ (𝟙 a ⊗ f3) ≫ (ρa ⊗ ρq) ≫ π4 := by
  have l : (f1 ⊗ 𝟙 c) ≫ (ρp ⊗ ρc) = ((ρa ⊗ ρb) ⊗ ρc) ≫ (m1 ⊗ 𝟙 c') := by
    rw [← tensor_comp, ← tensor_comp, h1, Category.id_comp, Category.comp_id]
  have r : (𝟙 a ⊗ f3) ≫ (ρa ⊗ ρq) = (ρa ⊗ (ρb ⊗ ρc)) ≫ (𝟙 a' ⊗ m3) := by
    rw [← tensor_comp, ← tensor_comp, h3, Category.id_comp, Category.comp_id]
  rw [← Category.assoc (f1 ⊗ 𝟙 c), l, ← Category.assoc (𝟙 a ⊗ f3), r, Category.assoc,
    Category.assoc, K, associator_naturality_assoc]

omit [HasZeroMorphisms C] in
theorem glue_left {a b a' b' p r T : C} (ρa : a ⟶ a') (ρb : b ⟶ b') (f : a ⟶ p) (ρp : p ⟶ r)
    (m : a' ⟶ r) (π : r ⊗ b' ⟶ T) (h : f ≫ ρp = ρa ≫ m) :
    (f ⊗ 𝟙 b) ≫ (ρp ⊗ ρb) ≫ π = (ρa ⊗ ρb) ≫ (m ⊗ 𝟙 b') ≫ π := by
  have l : (f ⊗ 𝟙 b) ≫ (ρp ⊗ ρb) = (ρa ⊗ ρb) ≫ (m ⊗ 𝟙 b') := by
    rw [← tensor_comp, ← tensor_comp, h, Category.id_comp, Category.comp_id]
  rw [← Category.assoc, l, Category.assoc]

omit [HasZeroMorphisms C] in
theorem glue_right {a b a' b' p r T : C} (ρa : a ⟶ a') (ρb : b ⟶ b') (f : b ⟶ p) (ρp : p ⟶ r)
    (m : b' ⟶ r) (π : a' ⊗ r ⟶ T) (h : f ≫ ρp = ρb ≫ m) :
    (𝟙 a ⊗ f) ≫ (ρa ⊗ ρp) ≫ π = (ρa ⊗ ρb) ≫ (𝟙 a' ⊗ m) ≫ π := by
  have l : (𝟙 a ⊗ f) ≫ (ρa ⊗ ρp) = (ρa ⊗ ρb) ≫ (𝟙 a' ⊗ m) := by
    rw [← tensor_comp, ← tensor_comp, h, Category.id_comp, Category.comp_id]
  rw [← Category.assoc, l, Category.assoc]

theorem prod_ρ {T X Y : FlowTriple P} (d : ProdDatum T X Y) :
    L.data.prodMap d ≫ L.ρ T = (L.ρ X ⊗ L.ρ Y) ≫ A.toFModuleData.prodMap d := by
  rw [data_prodMap, Category.assoc, piM_ρ]

theorem face_ρ {T X : FlowTriple P} (e : FaceDatum T X) :
    L.data.faceMap e ≫ L.ρ T = L.ρ X ≫ A.toFModuleData.faceMap e := by
  rw [data_faceMap, Category.assoc, sg_ρ]

def module : FModule C P where
  toFModuleData := L.data
  assoc {T T1 T2 X Y D} d1 d2 d3 d4 := by
    rw [← tensorHom_id, ← id_tensorHom, L.data_prodMap d2, L.data_prodMap d4]
    exact glue_assoc (L.ρ X) (L.ρ Y) (L.ρ D) (L.data.prodMap d1) (L.data.prodMap d3)
      (L.ρ T1) (L.ρ T2) (A.toFModuleData.prodMap d1) (A.toFModuleData.prodMap d3)
      (L.piM d2) (L.piM d4) (L.prod_ρ d1) (L.prod_ρ d3) (L.assocK d1 d2 d3 d4)
  face_face {T X Y V} a b c d h1 h2 h3 := by
    have l : L.data.faceMap c ≫ L.data.faceMap a =
        L.ρ V ≫ A.toFModuleData.faceMap c ≫ L.sg a := by
      rw [L.data_faceMap a, ← Category.assoc, L.face_ρ c, Category.assoc]
    have r : L.data.faceMap d ≫ L.data.faceMap b =
        L.ρ V ≫ A.toFModuleData.faceMap d ≫ L.sg b := by
      rw [L.data_faceMap b, ← Category.assoc, L.face_ρ d, Category.assoc]
    rw [l, r, L.faceK a b c d h1 h2 h3]
  prod_face_left {T X Y X' T'} d e d' e' h1 h2 := by
    have r : L.data.prodMap d' ≫ L.data.faceMap e' =
        (L.ρ X' ⊗ L.ρ Y) ≫ A.toFModuleData.prodMap d' ≫ L.sg e' := by
      rw [L.data_faceMap e', ← Category.assoc, L.prod_ρ d', Category.assoc]
    rw [r, ← tensorHom_id, L.data_prodMap d, ← L.prodFaceLeftK d e d' e' h1 h2]
    exact glue_left (L.ρ X') (L.ρ Y) (L.data.faceMap e) (L.ρ X) (A.toFModuleData.faceMap e)
      (L.piM d) (L.face_ρ e)
  prod_face_right {T X Y Y' T'} d e d' e' h1 h2 := by
    have r : L.data.prodMap d' ≫ L.data.faceMap e' =
        (L.ρ X ⊗ L.ρ Y') ≫ A.toFModuleData.prodMap d' ≫ L.sg e' := by
      rw [L.data_faceMap e', ← Category.assoc, L.prod_ρ d', Category.assoc]
    rw [r, ← id_tensorHom, L.data_prodMap d, ← L.prodFaceRightK d e d' e' h1 h2]
    exact glue_right (L.ρ X) (L.ρ Y') (L.data.faceMap e) (L.ρ Y) (A.toFModuleData.faceMap e)
      (L.piM d) (L.face_ρ e)

/-- The projection onto the given F-module. -/
def proj : TMor (Reindex.idR P) L.module A where
  app t := L.ρ t
  prod d := L.prod_ρ d
  face d := L.face_ρ d

/-! ### Recognising the two codimension one choices -/

theorem label_zero {t : FlowTriple P} (u v : FlowFactors t) (i : Fin (u.m + 1))
    (i' : Fin (v.m + 1)) (hi : i.val = 0) (hi' : i'.val = 0) :
    (⟨_, u.label i⟩ : P.total) = ⟨_, v.label i'⟩ := by
  obtain rfl : i = 0 := Fin.ext hi
  obtain rfl : i' = 0 := Fin.ext hi'
  exact u.label_first.trans v.label_first.symm

theorem label_end {t : FlowTriple P} (u v : FlowFactors t) (i : Fin (u.m + 1))
    (i' : Fin (v.m + 1)) (hi : i.val = u.m) (hi' : i'.val = v.m) :
    (⟨_, u.label i⟩ : P.total) = ⟨_, v.label i'⟩ := by
  obtain rfl : i = Fin.last u.m := Fin.ext hi
  obtain rfl : i' = Fin.last v.m := Fin.ext hi'
  exact u.label_last.trans v.label_last.symm

theorem label_mid {t : FlowTriple P} (u v : FlowFactors t) (um : 1 < u.m + 1) (vm : 1 < v.m + 1)
    (q : P.total) (hu : q = ⟨_, u.label ⟨1, um⟩⟩) (hv : q = ⟨_, v.label ⟨1, vm⟩⟩)
    (i : Fin (u.m + 1)) (i' : Fin (v.m + 1)) (hi : i.val = 1) (hi' : i'.val = 1) :
    (⟨_, u.label i⟩ : P.total) = ⟨_, v.label i'⟩ := by
  obtain rfl : i = ⟨1, um⟩ := Fin.ext hi
  obtain rfl : i' = ⟨1, vm⟩ := Fin.ext hi'
  exact hu.symm.trans hv

theorem a_zero {t : FlowTriple P} (u v : FlowFactors t) (i : Fin (u.m + 1))
    (i' : Fin (v.m + 1)) (hi : i.val = 0) (hi' : i'.val = 0) : (u.a i).val = (v.a i').val := by
  obtain rfl : i = 0 := Fin.ext hi
  obtain rfl : i' = 0 := Fin.ext hi'
  rw [u.a_first, v.a_first]
  rfl

theorem a_end {t : FlowTriple P} (u v : FlowFactors t) (i : Fin (u.m + 1))
    (i' : Fin (v.m + 1)) (hi : i.val = u.m) (hi' : i'.val = v.m) (h : u.ell = v.ell) :
    (u.a i).val = (v.a i').val := by
  obtain rfl : i = Fin.last u.m := Fin.ext hi
  obtain rfl : i' = Fin.last v.m := Fin.ext hi'
  rw [u.a_last, v.a_last]
  exact h

theorem a_mid {t : FlowTriple P} (u v : FlowFactors t) (um : 1 < u.m + 1) (vm : 1 < v.m + 1)
    (n : ℕ) (hu : (u.a ⟨1, um⟩).val = n) (hv : (v.a ⟨1, vm⟩).val = n)
    (i : Fin (u.m + 1)) (i' : Fin (v.m + 1)) (hi : i.val = 1) (hi' : i'.val = 1) :
    (u.a i).val = (v.a i').val := by
  obtain rfl : i = ⟨1, um⟩ := Fin.ext hi
  obtain rfl : i' = ⟨1, vm⟩ := Fin.ext hi'
  exact hu.trans hv.symm

theorem Pq {t X Y : FlowTriple P} (d : ProdDatum t X Y) (h : 1 < (Pc d).m + 1) :
    (⟨_, d.q⟩ : P.total) = ⟨_, (Pc d).label ⟨1, h⟩⟩ := by
  have h0 : 0 < (Pc d).m := by omega
  have h3 := FlowFactors.factor_q_total (Pc d) ⟨0, h0⟩
  have h4 : (⟨_, ((Pc d).factor ⟨0, h0⟩).q⟩ : P.total) = ⟨_, X.q⟩ :=
    congrArg (fun s : FlowTriple P => (⟨_, s.q⟩ : P.total)) (Pf0 d)
  have h5 : (⟨_, X.q⟩ : P.total) = ⟨_, d.q⟩ :=
    (congrArg (fun s : FlowTriple P => (⟨_, s.q⟩ : P.total)) d.left_eq).symm.trans
      (FlowTriple.left_q_total t d.k d.q d.hl)
  exact (h5.symm.trans h4.symm).trans h3

theorem eq_Pc {t X Y : FlowTriple P} (d : ProdDatum t X Y) (u : FlowFactors t) (um : u.m = 2)
    (uell : u.ell = t.n) (ha : (u.a ⟨1, by omega⟩).val = X.n)
    (hq : (⟨_, d.q⟩ : P.total) = ⟨_, u.label ⟨1, by omega⟩⟩) : u = Pc d := by
  have hPm := Pm d
  have hPell := Pell d
  have hsum := prod_dim d
  apply ResolutionPullback.Diagram.SameData.eq
  refine ⟨by omega, by omega, fun i i' h => ?_, fun i i' h => ?_, fun i i' h => ?_⟩
  · rw [CofibrantExists.val_eq_of_strictMono u.j u.j_mono uell i]
    exact h.trans (Pj d i').symm
  · have hi := i.isLt
    have cases3 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases cases3 with hc | hc | hc
    · exact a_zero u (Pc d) i i' hc (h.symm.trans hc)
    · exact a_mid u (Pc d) (by omega) (by omega) X.n ha (Pa1 d _) i i' hc (h.symm.trans hc)
    · exact a_end u (Pc d) i i' (by omega) (by omega) (by omega)
  · have hi := i.isLt
    have cases3 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases cases3 with hc | hc | hc
    · exact label_zero u (Pc d) i i' hc (h.symm.trans hc)
    · exact label_mid u (Pc d) (by omega) (by omega) _ hq (Pq d _) i i' hc (h.symm.trans hc)
    · exact label_end u (Pc d) i i' (by omega) (by omega)

theorem eq_Fc {t X : FlowTriple P} (d : FaceDatum t X) (u : FlowFactors t) (um : u.m = 1)
    (uell : u.ell + 1 = t.n)
    (hj : ∀ i : Fin (u.ell + 1), (u.j i).val = if i.val < d.k.val then i.val else i.val + 1) :
    u = Fc d := by
  have hFm := Fm d
  have hFell := Fell d
  have hXn := face_dim d
  apply ResolutionPullback.Diagram.SameData.eq
  refine ⟨by omega, by omega, fun i i' h => ?_, fun i i' h => ?_, fun i i' h => ?_⟩
  · rw [hj i, Fj d i', h]
  · have hi := i.isLt
    have cases2 : i.val = 0 ∨ i.val = 1 := by omega
    rcases cases2 with hc | hc
    · exact a_zero u (Fc d) i i' hc (h.symm.trans hc)
    · exact a_end u (Fc d) i i' (by omega) (by omega) (by omega)
  · have hi := i.isLt
    have cases2 : i.val = 0 ∨ i.val = 1 := by omega
    rcases cases2 with hc | hc
    · exact label_zero u (Fc d) i i' hc (h.symm.trans hc)
    · exact label_end u (Fc d) i i' (by omega) (by omega)

/-! ### The composites -/

attribute [local irreducible] Pc Fc

theorem supp_step {t : FlowTriple P} {u w : FlowFactors t} (c : Coarsens u w)
    (hc : c.IsProd ∨ c.IsFace) (hu : ∀ i, L.S (u.factor i)) : ∀ i, L.S (w.factor i) := by
  intro i
  rcases hc with hpr | hfa
  · rcases c.prod_factor hpr i with ⟨j, e⟩ | ⟨j, l, _, ⟨d⟩⟩
    · rw [e]
      exact hu j
    · exact L.Sprod d (hu j) (hu l)
  · obtain ⟨j, _, e | hd⟩ := c.face_factor hfa i
    · rw [e]
      exact hu j
    · obtain ⟨d⟩ := hd
      exact L.Sface d (hu j)

theorem compose_last_prod {t : FlowTriple P} {u : FlowFactors t}
    (c : Coarsens u (FlowFactors.top t)) (hc : c.IsProd) (hu : ∀ i, L.S (u.factor i))
    (h0 : u.codim ≠ 0) :
    L.module.elemStep c (Or.inl hc) ≫ L.module.compose (FlowFactors.top t) =
      word L.proj u ≫ L.J u hu h0 := by
  have um : u.m = 2 := hc.1.symm
  have uell : u.ell = t.n := hc.2.symm
  have hv0 : 0 < (FlowFactors.top t).m := Nat.one_pos
  obtain ⟨slot, skip, before, after, datum, cut, middle⟩ := c.productPosition hc
  obtain rfl : slot = ⟨0, hv0⟩ := Fin.ext (by
    have h1 := slot.isLt
    change slot.val < 1 at h1
    show slot.val = 0
    omega)
  let X := u.factor ⟨0, by omega⟩
  let Y := u.factor ⟨1, by omega⟩
  have d : ProdDatum t X Y := FlowFactors.top_factor t ⟨0, hv0⟩ ▸ datum
  have hq : (⟨_, d.q⟩ : P.total) = ⟨_, u.label ⟨1, by omega⟩⟩ := by
    have h1 := FlowTriple.left_q_total t d.k d.q d.hl
    have h2 : (⟨_, (t.left d.k d.q d.hl).q⟩ : P.total) = ⟨_, X.q⟩ :=
      congrArg (fun s : FlowTriple P => (⟨_, s.q⟩ : P.total)) d.left_eq
    exact h1.symm.trans (h2.trans (FlowFactors.factor_q_total u ⟨0, by omega⟩))
  have hXn : X.n = (u.a ⟨1, by omega⟩).val := by
    have h1 : X.n = (u.a ⟨1, by omega⟩).val - (u.a 0).val := rfl
    rw [h1, u.a_first]
    simp
  have hu_eq : u = Pc d := eq_Pc d u um uell hXn.symm hq
  have hX : L.S X := hu _
  have hY : L.S Y := hu _
  have s1 := shape_prod21 L.module c hc (Or.inl hc) um rfl d (FlowFactors.top_factor t _)
    (rfl : u.factor ⟨0, by omega⟩ = X) (rfl : u.factor ⟨1, by omega⟩ = Y)
  rw [compose_top_kap, s1]
  change (kap2 L.module u um rfl rfl).hom ≫ L.data.prodMap d = _
  rw [L.data_prodMap d, ← Category.assoc]
  have nat := kap2_natural L.proj u um (L := X) (R := Y) rfl rfl
    (Reindex.idR P |>.factor_fac u _) (Reindex.idR P |>.factor_fac u _)
  have nat' : (kap2 L.module u um rfl rfl).hom ≫ (L.ρ X ⊗ L.ρ Y) =
      word L.proj u ≫ (kap2 A u um rfl rfl).hom := nat.symm
  rw [nat', Category.assoc]
  refine congrArg (fun z => word L.proj u ≫ z) ?_
  have key : ∀ (v : FlowFactors t) (hv : u = v) (vm : v.m = 2)
      (vX : v.factor ⟨0, by omega⟩ = X) (vY : v.factor ⟨1, by omega⟩ = Y)
      (vs : ∀ i, L.S (v.factor i)) (vc : v.codim ≠ 0),
      (kap2 A u um rfl rfl).hom ≫ (kap2 A v vm vX vY).inv ≫ L.J v vs vc = L.J u hu h0 := by
    intro v hv vm vX vY vs vc
    subst hv
    exact Iso.hom_inv_id_assoc _ _
  unfold piM
  rw [dif_pos ⟨hX, hY⟩]
  exact key (Pc d) hu_eq (Pm d) (Pf0 d) (Pf1 d) _ _

theorem compose_last_face {t : FlowTriple P} {u : FlowFactors t}
    (c : Coarsens u (FlowFactors.top t)) (hc : c.IsFace) (hu : ∀ i, L.S (u.factor i))
    (h0 : u.codim ≠ 0) :
    L.module.elemStep c (Or.inr hc) ≫ L.module.compose (FlowFactors.top t) =
      word L.proj u ≫ L.J u hu h0 := by
  have um : u.m = 1 := hc.1.symm
  have uell : u.ell + 1 = t.n := hc.2.symm
  have p := c.facePosition hc
  have hv0 : 0 < (FlowFactors.top t).m := Nat.one_pos
  have hs : p.slot = ⟨0, hv0⟩ := Fin.ext (by
    have h1 := p.slot.isLt
    change p.slot.val < 1 at h1
    show p.slot.val = 0
    omega)
  let X := u.factor ⟨0, by omega⟩
  have hdX : ∀ (i : Fin (FlowFactors.top t).m) (hi : i = ⟨0, hv0⟩)
      (dt : FaceDatum ((FlowFactors.top t).factor i) (u.factor (i.cast hc.1))),
      ∃ d : FaceDatum t X, d.k.val = dt.k.val := by
    intro i hi dt
    subst hi
    have key : ∀ (T : FlowTriple P) (hT : T = t) (dt : FaceDatum T X),
        ∃ d : FaceDatum t X, d.k.val = dt.k.val := by
      intro T hT dt
      subst hT
      exact ⟨dt, rfl⟩
    exact key _ (FlowFactors.top_factor t _) dt
  obtain ⟨d, hd⟩ := hdX p.slot hs p.datum
  have hgap : p.gap = d.k.val := by
    rw [hd, datum_of_slot_zero p (by rw [hs])]
  have hu_eq : u = Fc d := by
    refine eq_Fc d u um uell (fun i => ?_)
    have h1 := c.j_comp i
    have h2 : ((FlowFactors.top t).j (c.ιj i)).val = (c.ιj i).val := rfl
    rw [← h1, h2, ← hgap]
    exact p.skip i
  have hX : L.S X := hu _
  have hk : ∀ p' : c.FacePosition hc, p'.datum.k.val = d.k.val := by
    intro p'
    rw [Subsingleton.elim p' p]
    exact hd.symm
  have s1 := shape_face11 L.module c hc (Or.inr hc) um rfl d (FlowFactors.top_factor t _)
    (rfl : u.factor ⟨0, by omega⟩ = X) hk
  rw [compose_top_kap, s1]
  change (kap1 L.module u um rfl).hom ≫ L.data.faceMap d = _
  rw [L.data_faceMap d, ← Category.assoc]
  have nat := kap1_natural L.proj u um (T := X) rfl (Reindex.idR P |>.factor_fac u _)
  have nat' : (kap1 L.module u um rfl).hom ≫ L.ρ X = word L.proj u ≫ (kap1 A u um rfl).hom :=
    nat.symm
  rw [nat', Category.assoc]
  refine congrArg (fun z => word L.proj u ≫ z) ?_
  have key : ∀ (v : FlowFactors t) (hv : u = v) (vm : v.m = 1)
      (vX : v.factor ⟨0, by omega⟩ = X) (vs : ∀ i, L.S (v.factor i)) (vc : v.codim ≠ 0),
      (kap1 A u um rfl).hom ≫ (kap1 A v vm vX).inv ≫ L.J v vs vc = L.J u hu h0 := by
    intro v hv vm vX vs vc
    subst hv
    exact Iso.hom_inv_id_assoc _ _
  unfold sg
  rw [dif_pos hX]
  exact key (Fc d) hu_eq (Fm d) (Ff d) _ _

theorem module_compose {t : FlowTriple P} (u : FlowFactors t) (hu : ∀ i, L.S (u.factor i))
    (h0 : u.codim ≠ 0) : L.module.compose u = word L.proj u ≫ L.J u hu h0 := by
  suffices ∀ n : ℕ, ∀ (u : FlowFactors t) (hu : ∀ i, L.S (u.factor i)) (h0 : u.codim ≠ 0),
      u.codim ≤ n → L.module.compose u = word L.proj u ≫ L.J u hu h0 from
    this u.codim u hu h0 le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hu h0 hn
    have hne : u ≠ FlowFactors.top t := fun e => h0 ((FlowFactors.codim_eq_zero_iff u).mpr e)
    obtain ⟨c0⟩ := (FlowFactors.le_def _ _).mp (FlowFactors.le_top u)
    obtain ⟨w, ⟨e⟩, ⟨f⟩, he⟩ := FlowFactors.exists_single_step c0 hne
    have hstep : e.IsProd ∨ e.IsFace := he
    rw [← L.module.elemStep_compose e hstep]
    by_cases hw : w.codim = 0
    · obtain rfl := (FlowFactors.codim_eq_zero_iff w).mp hw
      rcases hstep with hp | hf
      · exact L.compose_last_prod e hp hu h0
      · exact L.compose_last_face e hf hu h0
    · have hlt : w.codim < n := Nat.lt_of_succ_le ((e.codim_elementary hstep).le.trans hn)
      have hws := L.supp_step e hstep hu
      have hstepw : word L.proj u ≫ A.elemStep e hstep =
          L.module.elemStep e hstep ≫ word L.proj w := word_step L.proj e hstep
      rw [ih _ hlt w hws hw le_rfl, ← Category.assoc, ← hstepw, Category.assoc,
        ← A.blockArrow_elem e hstep, L.J_block e hu hws h0 hw]

end LiftData

end ImplicitAtlas.Full.FA.CofibrantExists.Solve
end
