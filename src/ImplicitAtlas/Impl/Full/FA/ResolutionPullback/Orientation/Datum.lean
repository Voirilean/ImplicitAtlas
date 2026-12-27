import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Orientation.Germ

/-!
The pulled back orientation data of `(σ,p,q)` and `s ∈ S_{f*X}(σ,p,q)` read on the data of
`(T,S)`, for any `T`, `S` equal to `(fσ,p,q)` and the image of `s` (Pardon,
arXiv:1309.2370v6, Remark 7.5.4), and the index identities of (7.2.1) used with it.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2000000

namespace ImplicitAtlas.Full.FA.ResolutionPullback.Orient

open CategoryTheory TopologicalSpace FlowFactors
open scoped TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.CornerAtlas
open ImplicitAtlas.Full.FA.ResolutionPullback ImplicitAtlas.Full.FA.ResolutionPullback.Diagram
open ImplicitAtlas.Full.FA.ResolutionPullback.CoreData
open ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient (obsEq phi)

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
variable {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
variable (c : CoherentOrientationCore A.toCornerAtlas)
variable {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z)

structure Datum (t : FlowTriple (Generators.pullback f P)) (s : (diagram E f).X.Strata t)
    (T : FlowTriple P) (S : E.X.Strata T) where
  g : CornerSpace (diagram E f).toFlowCategoryDiagram t s ≃ₜ
    CornerSpace E.toFlowCategoryDiagram T S
  g_val : ∀ z, HEq z.val (g z).val
  r : cornerIndex (diagram E f).toFlowCategoryDiagram (Atlas.index A f) t s ≃
    cornerIndex E.toFlowCategoryDiagram A.index T S
  r_heq : HEq r (Atlas.idxEquiv A f t s)
  r_pos : ∀ a, HEq (r a).1.1 (Atlas.toSlot f a.1.1)
  r_elt : ∀ a, HEq (r a).2 a.2
  h : ∀ I, (Atlas.chartAtlas A f t s).atlas.charts.space I ≃ₜ
    (A.atlas T S).atlas.charts.space (I.image r)
  h_heq : ∀ I y, HEq (h I y) y
  hr : IsRestriction (Atlas.chartAtlas A f t s).atlas.toPre (A.atlas T S).atlas.toPre r
    (fun x y => y = g x) h
  hd : cornerDim (diagram E f).toFlowCategoryDiagram t s =
    cornerDim E.toFlowCategoryDiagram T S
  fib : ∀ x, ↥((pO c f t s).fiber x) ≃ₗ[ℤ] ↥((c.O T S).fiber (g x))
  fib_heq : ∀ x v, HEq (fib x v) (pfib c f t s x v)
  line : ∀ (K : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (Atlas.index A f) t s))
    (K' : Finset (cornerIndex E.toFlowCategoryDiagram A.index T S)) (hK : K' = K.image r)
    (hKm : ∀ a, a ∈ K ↔ r a ∈ K')
    (x : CornerSpace (diagram E f).toFlowCategoryDiagram t s)
    (y : (Atlas.chartAtlas A f t s).atlas.Regular K)
    (hf : GA.Foot (Atlas.chartAtlas A f t s).atlas.transitions ∅ K y.val
      ((Atlas.chartAtlas A f t s).atlas.base x))
    (v : (pO c f t s).fiber x) (ℓ : GA.ObsLine (Atlas.chartAtlas A f t s).atlas.lab K ℤ),
    ∃ hf' : GA.Foot (A.atlas T S).atlas.transitions ∅ K'
        ((LineIso.ofRestriction hr hd K K' hK).chi y).val ((A.atlas T S).atlas.base (g x)),
      (LineIso.ofRestriction hr hd K K' hK).line y
          ((orientationCore c f).isOrientation t s K x y hf v ℓ) =
        c.isOrientation T S K' (g x) ((LineIso.ofRestriction hr hd K K' hK).chi y) hf'
          (fib x v) (obsEq (R := ℤ) hr hKm ℓ)

def datum (t : FlowTriple (Generators.pullback f P)) (s : (diagram E f).X.Strata t)
    (T : FlowTriple P) (S : E.X.Strata T) (hT : t.along f = T) (hS : HEq (kappa E f t s) S) :
    Datum c f t s T S := by
  subst hT
  obtain rfl := eq_of_heq hS
  exact
    { g := Atlas.cornerHomeo E f t s
      g_val := fun _ => HEq.rfl
      r := Atlas.idxEquiv A f t s
      r_heq := HEq.rfl
      r_pos := fun a => heq_of_eq (Atlas.idxEquiv_slot A f t s a)
      r_elt := fun a => Atlas.idxEquiv_heq A f t s a
      h := Atlas.chartSpace A f t s
      h_heq := fun I y => Atlas.chartSpace_heq A f t s I y
      hr := Atlas.chartSpace_isRestriction A f t s
      hd := Atlas.cornerDim_eq E f t s
      fib := fun x => pfib c f t s x
      fib_heq := fun _ _ => HEq.rfl
      line := fun K K' hK hKm x y hf v ℓ =>
        LineIso.ofRestriction_ident (Atlas.chartSpace_isRestriction A f t s)
          (Atlas.cornerDim_eq E f t s) K K' hK hKm (c.O (t.along f) (kappa E f t s))
          (c.isOrientation (t.along f) (kappa E f t s)) x y hf v ℓ }

theorem ofRestriction_foot {X X' ι κ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace X'] [CompactSpace X'] [T2Space X'] [DecidableEq ι] [DecidableEq κ]
    {d d' : ℤ} {𝔄 : GA.Atlas X κ d} {𝔅 : GA.Atlas X' ι d'} {g : X ≃ₜ X'} {r : κ ≃ ι}
    {h : ∀ I : Finset κ, 𝔄.charts.space I ≃ₜ 𝔅.charts.space (I.image r)}
    (hr : IsRestriction 𝔄.toPre 𝔅.toPre r (fun x y => y = g x) h) (hd : d = d')
    (S : Finset κ) (T : Finset ι) (hT : T = S.image r) (x : X) (y : 𝔄.Regular S)
    (hf : GA.Foot 𝔄.transitions ∅ S y.val (𝔄.base x)) :
    GA.Foot 𝔅.transitions ∅ T ((LineIso.ofRestriction hr hd S T hT).chi y).val
      (𝔅.base (g x)) := by
  subst hT
  exact TransportOrient.footPush hr S x y hf

theorem ofFace_congr {Z' : SemiBase.{0}} {Q : Generators.{0, 0} Z'} {T X X' : FlowTriple Q}
    (d : FaceDatum T X) (d' : FaceDatum T X') (hX : X = X') (hk : d.k = d'.k)
    (x : CornerSlot X) (x' : CornerSlot X') (hx : HEq x x') : x.ofFace d = x'.ofFace d' := by
  subst hX
  obtain rfl := eq_of_heq hx
  obtain ⟨k, _, _, _⟩ := d
  obtain ⟨k', _, _, _⟩ := d'
  subst hk
  rfl

theorem ofLeft_congr {Z' : SemiBase.{0}} {Q : Generators.{0, 0} Z'} {T A₁ B A₁' B' : FlowTriple Q}
    (d : ProdDatum T A₁ B) (d' : ProdDatum T A₁' B') (hA : A₁ = A₁') (hB : B = B')
    (hk : d.k = d'.k) (hq : HEq d.q d'.q) (x : CornerSlot A₁) (x' : CornerSlot A₁')
    (hx : HEq x x') : x.ofLeft d = x'.ofLeft d' := by
  subst hA hB
  obtain rfl := eq_of_heq hx
  obtain ⟨k, q, _, _, _, _⟩ := d
  obtain ⟨k', q', _, _, _, _⟩ := d'
  dsimp only at hk hq
  subst hk
  obtain rfl := eq_of_heq hq
  rfl

theorem ofRight_congr {Z' : SemiBase.{0}} {Q : Generators.{0, 0} Z'} {T A₁ B A₁' B' : FlowTriple Q}
    (d : ProdDatum T A₁ B) (d' : ProdDatum T A₁' B') (hA : A₁ = A₁') (hB : B = B')
    (hk : d.k = d'.k) (hq : HEq d.q d'.q) (x : CornerSlot B) (x' : CornerSlot B')
    (hx : HEq x x') : x.ofRight d = x'.ofRight d' := by
  subst hA hB
  obtain rfl := eq_of_heq hx
  obtain ⟨k, q, _, _, _, _⟩ := d
  obtain ⟨k', q', _, _, _, _⟩ := d'
  dsimp only at hk hq
  subst hk
  obtain rfl := eq_of_heq hq
  rfl

/-! ### The index identities -/

section Index

variable {c f}

theorem restr_idx {t : FlowTriple (Generators.pullback f P)} {s s' : (diagram E f).X.Strata t}
    {S S' : E.X.Strata (t.along f)} (D : Datum c f t s (t.along f) S)
    (D' : Datum c f t s' (t.along f) S') (h : s' ≤ s) (hS : S' ≤ S)
    (a : cornerIndex (diagram E f).toFlowCategoryDiagram (Atlas.index A f) t s) :
    restrIdx (D := E.toFlowCategoryDiagram) A.index hS (D.r a) =
      D'.r (restrIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f) h a) := by
  refine Atlas.cornerIndex_ext _ _ ?_ ?_
  · exact eq_of_heq ((D.r_pos a).trans (D'.r_pos (restrIdx (D := (diagram E f).toFlowCategoryDiagram)
      (Atlas.index A f) h a)).symm)
  · exact (D.r_elt a).trans (D'.r_elt (restrIdx (D := (diagram E f).toFlowCategoryDiagram)
      (Atlas.index A f) h a)).symm

theorem face_idx {X T : FlowTriple (Generators.pullback f P)} (d : FaceDatum T X)
    {s : (diagram E f).X.Strata X} {X' : FlowTriple P} {S' : E.X.Strata X'}
    (d' : FaceDatum (T.along f) X') (hX : X.along f = X') (hk : d'.k = (d.along f).k)
    (D1 : Datum c f X s X' S')
    (D2 : Datum c f T (faceStratum (diagram E f).X d s) (T.along f) (faceStratum E.X d' S'))
    (a : cornerIndex (diagram E f).toFlowCategoryDiagram (Atlas.index A f) X s) :
    faceIdx (D := E.toFlowCategoryDiagram) A.index d' S' (D1.r a) =
      D2.r (faceIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f) d s a) := by
  refine Atlas.cornerIndex_ext _ _ ?_ ?_
  · have h2 := eq_of_heq (D2.r_pos
      (faceIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f) d s a))
    refine Eq.trans ?_ h2.symm
    refine Eq.trans ?_ (Atlas.toSlot_ofFace f d a.1.1).symm
    exact ofFace_congr d' (d.along f) hX.symm hk _ _ (D1.r_pos a)
  · have h2 := D2.r_elt
      (faceIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f) d s a)
    refine HEq.trans ?_ h2.symm
    refine HEq.trans (cast_heq _ _) ?_
    exact (D1.r_elt a).trans (cast_heq _ _).symm

theorem prod_idx {T A₁ B₁ : FlowTriple (Generators.pullback f P)} (d : ProdDatum T A₁ B₁)
    {sA : (diagram E f).X.Strata A₁} {sB : (diagram E f).X.Strata B₁} {A' B' : FlowTriple P}
    {SA : E.X.Strata A'} {SB : E.X.Strata B'} (d' : ProdDatum (T.along f) A' B')
    (hA : A₁.along f = A') (hB : B₁.along f = B') (hk : d'.k = (d.along f).k)
    (hq : HEq d'.q (d.along f).q) (D1 : Datum c f A₁ sA A' SA) (D2 : Datum c f B₁ sB B' SB)
    (D3 : Datum c f T (prodStratum (diagram E f).X d sA sB) (T.along f)
      (prodStratum E.X d' SA SB))
    (a : cornerIndex (diagram E f).toFlowCategoryDiagram (Atlas.index A f) A₁ sA ⊕
      cornerIndex (diagram E f).toFlowCategoryDiagram (Atlas.index A f) B₁ sB) :
    prodIdx (D := E.toFlowCategoryDiagram) A.index d' SA SB (Sum.map D1.r D2.r a) =
      D3.r (prodIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f) d sA sB a) := by
  rcases a with a | b
  · refine Atlas.cornerIndex_ext _ _ ?_ ?_
    · have h3 := eq_of_heq (D3.r_pos (prodIdx (D := (diagram E f).toFlowCategoryDiagram)
        (Atlas.index A f) d sA sB (Sum.inl a)))
      refine Eq.trans ?_ h3.symm
      refine Eq.trans ?_ (Atlas.toSlot_ofLeft f d a.1.1).symm
      exact ofLeft_congr d' (d.along f) hA.symm hB.symm hk hq _ _ (D1.r_pos a)
    · have h3 := D3.r_elt (prodIdx (D := (diagram E f).toFlowCategoryDiagram)
        (Atlas.index A f) d sA sB (Sum.inl a))
      refine HEq.trans ?_ h3.symm
      refine HEq.trans (cast_heq _ _) ?_
      exact (D1.r_elt a).trans (cast_heq _ _).symm
  · refine Atlas.cornerIndex_ext _ _ ?_ ?_
    · have h3 := eq_of_heq (D3.r_pos (prodIdx (D := (diagram E f).toFlowCategoryDiagram)
        (Atlas.index A f) d sA sB (Sum.inr b)))
      refine Eq.trans ?_ h3.symm
      refine Eq.trans ?_ (Atlas.toSlot_ofRight f d b.1.1).symm
      exact ofRight_congr d' (d.along f) hA.symm hB.symm hk hq _ _ (D2.r_pos b)
    · have h3 := D3.r_elt (prodIdx (D := (diagram E f).toFlowCategoryDiagram)
        (Atlas.index A f) d sA sB (Sum.inr b))
      refine HEq.trans ?_ h3.symm
      refine HEq.trans (cast_heq _ _) ?_
      exact (D2.r_elt b).trans (cast_heq _ _).symm

end Index

/-! ### The chart identifications -/

section Charts

variable {c f}

theorem face_compat {X T : FlowTriple (Generators.pullback f P)} (d : FaceDatum T X)
    {s : (diagram E f).X.Strata X} {X' : FlowTriple P} {S' : E.X.Strata X'}
    (d' : FaceDatum (T.along f) X') (hX : X.along f = X') (hk : d'.k = (d.along f).k)
    (hS : HEq (kappa E f X s) S') (D1 : Datum c f X s X' S')
    (D2 : Datum c f T (faceStratum (diagram E f).X d s) (T.along f) (faceStratum E.X d' S'))
    (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (Atlas.index A f) X s))
    (y : (Atlas.chartAtlas A f X s).atlas.charts.space I) :
    HEq (D2.h _ (Atlas.faceChart A f d s I y))
      (A.identification.face d' S' (I.image D1.r) (D1.h I y)) := by
  subst hX
  obtain rfl := eq_of_heq hS
  have hd : d' = d.along f := by
    obtain ⟨k, _, _, _⟩ := d'
    revert hk
    generalize d.along f = e
    obtain ⟨k', _, _, _⟩ := e
    intro hk
    dsimp only at hk
    subst hk
    rfl
  subst hd
  obtain ⟨g1, gv1, r1, rh1, rp1, re1, h1, hh1, hr1, hdim1, fib1, fh1, ln1⟩ := D1
  obtain rfl := eq_of_heq rh1
  have e1 : h1 I y = Atlas.chartSpace A f X s I y :=
    eq_of_heq ((hh1 I y).trans (Atlas.chartSpace_heq A f X s I y).symm)
  dsimp only
  rw [e1]
  exact (D2.h_heq _ _).trans ((Atlas.chartSpace_heq A f T _ _ _).symm.trans
    (Atlas.faceChart_heq' A f d s I y))

theorem prod_compat {T A₁ B₁ : FlowTriple (Generators.pullback f P)} (d : ProdDatum T A₁ B₁)
    {sA : (diagram E f).X.Strata A₁} {sB : (diagram E f).X.Strata B₁} {A' B' : FlowTriple P}
    {SA : E.X.Strata A'} {SB : E.X.Strata B'} (d' : ProdDatum (T.along f) A' B')
    (hA : A₁.along f = A') (hB : B₁.along f = B') (hk : d'.k = (d.along f).k)
    (hq : HEq d'.q (d.along f).q) (hSA : HEq (kappa E f A₁ sA) SA)
    (hSB : HEq (kappa E f B₁ sB) SB) (D1 : Datum c f A₁ sA A' SA)
    (D2 : Datum c f B₁ sB B' SB)
    (D3 : Datum c f T (prodStratum (diagram E f).X d sA sB) (T.along f)
      (prodStratum E.X d' SA SB))
    (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (Atlas.index A f) A₁ sA))
    (J : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (Atlas.index A f) B₁ sB))
    (y : (Atlas.chartAtlas A f A₁ sA).atlas.charts.space I ×
      (Atlas.chartAtlas A f B₁ sB).atlas.charts.space J) :
    HEq (D3.h _ (Atlas.prodChart A f d sA sB I J y))
      (A.identification.prod d' SA SB (I.image D1.r) (J.image D2.r)
        (D1.h I y.1, D2.h J y.2)) := by
  subst hA hB
  obtain rfl := eq_of_heq hSA
  obtain rfl := eq_of_heq hSB
  have hdd : d' = d.along f := by
    obtain ⟨k, q, _, _, _, _⟩ := d'
    revert hk hq
    generalize d.along f = e
    obtain ⟨k', q', _, _, _, _⟩ := e
    intro hk hq
    dsimp only at hk hq
    subst hk
    obtain rfl := eq_of_heq hq
    rfl
  subst hdd
  obtain ⟨g1, gv1, r1, rh1, rp1, re1, h1, hh1, hr1, hdim1, fib1, fh1, ln1⟩ := D1
  obtain ⟨g2, gv2, r2, rh2, rp2, re2, h2, hh2, hr2, hdim2, fib2, fh2, ln2⟩ := D2
  obtain rfl := eq_of_heq rh1
  obtain rfl := eq_of_heq rh2
  have e1 : h1 I y.1 = Atlas.chartSpace A f A₁ sA I y.1 :=
    eq_of_heq ((hh1 I y.1).trans (Atlas.chartSpace_heq A f A₁ sA I y.1).symm)
  have e2 : h2 J y.2 = Atlas.chartSpace A f B₁ sB J y.2 :=
    eq_of_heq ((hh2 J y.2).trans (Atlas.chartSpace_heq A f B₁ sB J y.2).symm)
  dsimp only
  rw [e1, e2]
  exact (D3.h_heq _ _).trans ((Atlas.chartSpace_heq A f T _ _ _).symm.trans
    (Atlas.prodChart_heq' A f d sA sB I J y))

end Charts

end ImplicitAtlas.Full.FA.ResolutionPullback.Orient
end
