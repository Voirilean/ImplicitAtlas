import ImplicitAtlas.Impl.Full.EQ.FAOpenRestriction.Pull

noncomputable section
namespace ImplicitAtlas.Full.EQ.OpenCorner
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
open FA
variable {X X₀ S S₀ : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace X₀] [CompactSpace X₀] [T2Space X₀]
    [PartialOrder S] [Fintype S] [PartialOrder S₀] [Fintype S₀]
    {ι ι₀ : Type} [DecidableEq ι] [DecidableEq ι₀] {d d₀ : ℤ}
    {A : VA.StratifiedAtlas X S ι d} {N : VA.StratifiedAtlas X₀ S₀ ι₀ d₀}
    {f : ι₀ ≃ ι} {j : X₀ → X} {V : ∀ I, Set (A.atlas.charts.space I)}
    (R : GA.OpenRestriction A.atlas f N.atlas.toPre j V)

theorem closedGraph (s : S) (I J)
    (y : (A.closedStratumCharts s).space J) (x : (A.closedStratumCharts s).space I) :
    GA.Foot (A.closedStratumTransitions s) I J y x ↔
      GA.Foot A.atlas.transitions I J y.1 x.1 := by
  constructor
  · rintro ⟨h,z,e⟩
    exact ⟨h,z,congrArg (fun a : (A.closedStratumCharts s).space I => a.1) e⟩
  · rintro ⟨h,z,e⟩
    exact ⟨h,z,Subtype.ext e⟩

def plain : Branch N.atlas.toPre A.atlas.toPre f j :=
  ⟨R.label,R.e,fun I => (R.openEmbedding I).isEmbedding,R.act,R.coord,R.foot,
   R.reg,R.bd,R.foot_iff,R.base⟩

variable (φ : S₀ ↪o S)
  (hc : ∀ I y, φ (N.chartLevel I y) = A.chartLevel _ (R.e I y))
  (hb : ∀ x, φ (N.baseStrata.level x) = A.baseStrata.level (j x))
  (s : S₀)

def closedBase (x : ↥(VA.closedStratum N.baseStrata s)) :
    ↥(VA.closedStratum A.baseStrata (φ s)) :=
  ⟨j x.1, (hb x.1).symm.le.trans (φ.monotone x.2)⟩

def closedE (I) (y : (N.closedStratumCharts s).space I) :
    (A.closedStratumCharts (φ s)).space (I.image f) :=
  ⟨R.e I y.1, (hc I y.1).symm.le.trans (φ.monotone y.2)⟩

theorem sub_heq {α : Type} {F : α → Type} {p : ∀ i, F i → Prop}
    {a b : α} (h : a = b) {x : Subtype (p a)} {y : Subtype (p b)}
    (e : HEq x.1 y.1) : HEq x y := by
  subst b
  exact heq_of_eq (Subtype.ext (eq_of_heq e))

def closed : Branch (N.closedStratumPre s) (A.closedStratumPre (φ s)) f
    (closedBase φ hb s) where
  label := R.label
  e := closedE R φ hc s
  emb I := by
    have e : Topology.IsEmbedding (Subtype.val ∘ (closedE R φ hc s I)) :=
      (R.openEmbedding I).isEmbedding.comp Topology.IsEmbedding.subtypeVal
    exact e.of_comp
      (((R.openEmbedding I).continuous.comp continuous_subtype_val).subtype_mk _) continuous_subtype_val
  act I g g' h y := Subtype.ext (R.act I g g' h y.1)
  coord I a y := R.coord I a y.1
  foot I J h y := R.foot I J h y.1
  reg I y := R.reg I y.1
  bd I y := by
    change N.chartLevel I y.1 < s ↔ A.chartLevel _ (R.e I y.1) < φ s
    rw [← hc,φ.lt_iff_lt]
  foot_iff I J y x := (closedGraph (A := N) s I J y x).trans
    ((R.foot_iff I J y.1 x.1).trans (closedGraph (A := A) (φ s) _ _ (closedE R φ hc s J y) (closedE R φ hc s I x)).symm)
  base x := sub_heq (F := A.atlas.charts.space) (p := fun I y => A.chartLevel I y ≤ φ s)
    (Finset.image_empty _) (R.base x.1)

theorem closedRange (I) (y : (A.closedStratumCharts (φ s)).space (I.image f)) :
    y ∈ Set.range (closedE R φ hc s I) ↔ y.1 ∈ V (I.image f) := by
  rw [← R.range_eq]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.1,rfl⟩
  · rintro ⟨x,hx⟩
    have h : N.chartLevel I x ≤ s := by
      apply φ.le_iff_le.mp
      rw [hc,hx]
      exact y.2
    exact ⟨⟨x,h⟩,Subtype.ext hx⟩

end ImplicitAtlas.Full.EQ.OpenCorner
end

noncomputable section
namespace ImplicitAtlas.Full.EQ.OpenCorner
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
open FA
variable {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase}
  {H : Type} [Group H] {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
  {A : FA.EquivariantCornerAtlas E} {C : CircleFlowStructure E A}
  {B : ClosedFlowPartition C} {E0 : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}

variable {i : ClosedFlowInclusion B E0} {V : CornerDomains A} (hv : CompatibleOpens i V)

def smaller : CornerAtlas E0.toFlowCategoryDiagram where
  index := A.index
  atlas t s := (localAtlas i V hv t s).choose
  baseStrata_eq t s := (localAtlas i V hv t s).choose_spec.choose_spec.1

def geo (t : FlowTriple P) (s : E0.X.Strata t) :
    GA.OpenRestriction (A.atlas t (i.stratum t s)).atlas (idx i t s)
      ((smaller hv).atlas t s).atlas.toPre (i.cornerJ t s) (V t (i.stratum t s)) :=
  (localAtlas i V hv t s).choose_spec.choose

theorem levels (t : FlowTriple P) (s : E0.X.Strata t) :
    ∀ I y, i.cornerPhi t s (((smaller hv).atlas t s).chartLevel I y) =
      (A.atlas t (i.stratum t s)).chartLevel _ ((geo hv t s).e I y) :=
  (localAtlas i V hv t s).choose_spec.choose_spec.2.1

theorem bases (t : FlowTriple P) (s : E0.X.Strata t) :
    ∀ x, i.cornerPhi t s (((smaller hv).atlas t s).baseStrata.level x) =
      (A.atlas t (i.stratum t s)).baseStrata.level (i.cornerJ t s x) := by
  intro x
  rw [(smaller hv).baseStrata_eq,A.baseStrata_eq]
  exact Subtype.ext (i.stratum_level t x.1)

variable {t : FlowTriple P} {s : E0.X.Strata t} {u : E.X.Strata t}

def retag (e : i.stratum t s = u) :
    cornerIndex E0.toFlowCategoryDiagram A.index t s ≃
      cornerIndex E.toFlowCategoryDiagram A.index t u where
  toFun a := ⟨⟨a.1.1, by rw [← e]; exact (idx i t s a).1.2⟩,a.2⟩
  invFun a := ⟨⟨a.1.1, (occurs i t s _).mpr (by rw [e]; exact a.1.2)⟩,a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def cj (e : i.stratum t s = u) (x : CornerSpace E0.toFlowCategoryDiagram t s) :
    CornerSpace E.toFlowCategoryDiagram t u :=
  ⟨(i.incl t x.1).1, by rw [← e]; exact (i.cornerJ t s x).2⟩

def dest (e : i.stratum t s = u) :
    Branch ((smaller hv).atlas t s).atlas.toPre (A.atlas t u).atlas.toPre (retag e) (cj e) := by
  subst u
  exact plain (A := A.atlas t _) (N := (smaller hv).atlas t s) (f := idx i t s) (geo hv t s)

theorem destRange (e : i.stratum t s = u) {I J} (h : I.image (retag e) = J) :
    Set.range ((dest hv e).atSet I J h) = V t u J := by
  subst u J
  exact (geo hv t s).range_eq I

theorem faceEq (i : ClosedFlowInclusion B E0) {T X : FlowTriple P}
    (d : FaceDatum T X) (a : E0.X.Strata X) :
    i.stratum T (faceStratum E0.X d a) = faceStratum E.X d (i.stratum X a) := by
  apply Subtype.ext
  rw [i.stratum_factors]
  obtain ⟨k,h₀,hn,rfl⟩ := d
  change _ = FlowFactors.insertVertex _ _ _ _ (i.stratum _ a).1
  rw [i.stratum_factors]
  rfl

theorem prodEq (i : ClosedFlowInclusion B E0) {T X Y : FlowTriple P}
    (d : ProdDatum T X Y) (a : E0.X.Strata X) (b : E0.X.Strata Y) :
    i.stratum T (prodStratum E0.X d a b) = prodStratum E.X d (i.stratum X a) (i.stratum Y b) := by
  apply Subtype.ext
  rw [i.stratum_factors]
  obtain ⟨k,q,hl,hr,rfl,rfl⟩ := d
  change _ = FlowFactors.concat _ _ _ _ _ (i.stratum _ a).1 (i.stratum _ b).1
  rw [i.stratum_factors,i.stratum_factors]
  rfl

end ImplicitAtlas.Full.EQ.OpenCorner
end

noncomputable section
namespace ImplicitAtlas.Full.EQ.OpenCorner
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
open FA

section
variable {Z : SemiBase.{0}} {P : Generators.{0,0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} {t : FlowTriple P}

/-- A chart point with its stratum and finite set of labels. -/
abbrev Point (A : CornerAtlas D) (t : FlowTriple P) :=
  Σ s : D.X.Strata t, Σ I, (A.atlas t s).atlas.charts.space I

abbrev pt (A : CornerAtlas D) {t : FlowTriple P} {s : D.X.Strata t} {I}
    (x : (A.atlas t s).atlas.charts.space I) : Point A t := ⟨s,I,x⟩

theorem ptEq {s u : D.X.Strata t} {I J} {x : (A.atlas t s).atlas.charts.space I}
    {y : (A.atlas t u).atlas.charts.space J}
    (h : s = u) (hi : HEq I J) (hx : HEq x y) : pt A x = pt A y := by
  subst u
  obtain rfl := eq_of_heq hi
  rw [eq_of_heq hx]

theorem ptElim {s u : D.X.Strata t} {I J} {x : (A.atlas t s).atlas.charts.space I}
    {y : (A.atlas t u).atlas.charts.space J} (h : pt A x = pt A y) :
    s = u ∧ HEq I J ∧ HEq x y := by
  cases h
  exact ⟨rfl,HEq.rfl,HEq.rfl⟩

def ptLevel (x : Point A t) : D.X.Strata t :=
  ((A.atlas t x.1).chartLevel x.2.1 x.2.2).1

def ptFace (g : CornerIdentification A) {T X : FlowTriple P} (d : FaceDatum T X)
    (x : Point A X) : Point A T := pt A (g.face d _ _ x.2.2)

def ptProd (g : CornerIdentification A) {T X Y : FlowTriple P} (d : ProdDatum T X Y)
    (x : Point A X) (y : Point A Y) : Point A T := pt A (g.prod d _ _ _ _ (x.2.2,y.2.2))

theorem ptRestr (g : CornerIdentification A) {s u s' u' : D.X.Strata t}
    {h : s ≤ u} {h' : s' ≤ u'} {I J}
    {x : (A.atlas t u).atlas.charts.space I} {y : (A.atlas t u').atlas.charts.space J}
    {hx : (A.atlas t u).chartLevel I x ≤ ⟨s,h⟩}
    {hy : (A.atlas t u').chartLevel J y ≤ ⟨s',h'⟩}
    (hs : s = s') (e : pt A x = pt A y) :
    pt A (g.restr t s u h I ⟨x,hx⟩) = pt A (g.restr t s' u' h' J ⟨y,hy⟩) := by
  subst s'
  cases e
  rfl
end

variable {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase}
  {H : Type} [Group H] {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
  {A : FA.EquivariantCornerAtlas E} {C : CircleFlowStructure E A}
  {B : ClosedFlowPartition C} {E0 : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}

variable {i : ClosedFlowInclusion B E0} {V : CornerDomains A} (hv : CompatibleOpens i V)
variable {t : FlowTriple P}

abbrev up {s : E0.X.Strata t} {I} (x : ((smaller hv).atlas t s).atlas.charts.space I) :
    Point A.toCornerAtlas t := pt A.toCornerAtlas ((geo hv t s).e I x)

theorem upLevel {s : E0.X.Strata t} {I} (x : ((smaller hv).atlas t s).atlas.charts.space I) :
    i.stratum t (((smaller hv).atlas t s).chartLevel I x).1 = ptLevel (up hv x) :=
  congrArg Subtype.val (levels hv t s I x)

theorem upInj {s u : E0.X.Strata t} {I J} {x : ((smaller hv).atlas t s).atlas.charts.space I}
    {y : ((smaller hv).atlas t u).atlas.charts.space J} (h : up hv x = up hv y) : HEq x y := by
  obtain ⟨hs,hi,hy⟩ := ptElim h
  have hsu := (i.stratum t).injective hs
  subst u
  have eq : I = J := by
    have he := eq_of_heq hi
    ext a
    have aux (K : Finset (cornerIndex E0.toFlowCategoryDiagram A.index t s)) :
        idx i t s a ∈ K.image (idx i t s) ↔ a ∈ K :=
      by
        constructor
        · intro h'
          obtain ⟨b,hb,e⟩ := Finset.mem_image.mp h'
          exact (idx i t s).injective e ▸ hb
        · exact Finset.mem_image_of_mem _
    rw [← aux I,← aux J,he]
  subst J
  exact heq_of_eq ((geo hv t s).openEmbedding I |>.injective <| eq_of_heq hy)

theorem upDest {s : E0.X.Strata t} {u : E.X.Strata t} (e : i.stratum t s = u)
    {I J} {x : ((smaller hv).atlas t s).atlas.charts.space I}
    {y : (A.atlas t u).atlas.charts.space J}
    (hi : I.image (retag e) = J) (he : HEq ((dest hv e).e I x) y) :
    up hv x = pt A.toCornerAtlas y := by
  subst u
  exact ptEq rfl (heq_of_eq hi) he
end ImplicitAtlas.Full.EQ.OpenCorner
end

noncomputable section
namespace ImplicitAtlas.Full.EQ.OpenCorner
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
open FA
open CategoryTheory MonoidalCategory
variable {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase}
  {H : Type} [Group H] {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
  {A : FA.EquivariantCornerAtlas E} {C : CircleFlowStructure E A}
  {B : ClosedFlowPartition C} {E0 : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}

variable {i : ClosedFlowInclusion B E0} {V : CornerDomains A} (hv : CompatibleOpens i V)

/-- Restrict the face identification and record its value in the original atlas. -/
theorem makeFace {T X : FlowTriple P} (d : FaceDatum T X) (s : E0.X.Strata X) :
    ∃ h : ∀ I, ((smaller hv).atlas X s).atlas.charts.space I ≃ₜ
        ((smaller hv).atlas T (faceStratum E0.X d s)).atlas.charts.space
          (I.image (faceIdx (smaller hv).index d s)),
      IsRestriction ((smaller hv).atlas X s).atlas.toPre
        ((smaller hv).atlas T (faceStratum E0.X d s)).atlas.toPre
        (faceIdx (smaller hv).index d s)
        (fun x y => y.1 = E0.X.toFModuleData.faceMap d x.1) h ∧
      ∀ I x, up hv (h I x) = ptFace A.identification d (up hv x) := by
  have he := faceEq i d s
  have hu : ∀ a, retag he (faceIdx (smaller hv).index d s a) =
      faceIdx A.index d (i.stratum X s) (idx i X s a) := fun _ => rfl
  have hf : ∀ x : CornerSpace E0.toFlowCategoryDiagram X s,
      ∃ y : CornerSpace E0.toFlowCategoryDiagram T (faceStratum E0.X d s),
        y.1 = E0.X.toFModuleData.faceMap d x.1 := by
    intro x
    refine ⟨⟨_,?_⟩,rfl⟩
    obtain ⟨k,h₀,hn,rfl⟩ := d
    exact (E0.level_face T k h₀ hn x.1).le.trans
      (faceStratum_mono E0.X ⟨k,h₀,hn,rfl⟩ (show (E0.stratification _).level x.1 ≤ s from x.2))
  obtain ⟨h,hh,hc⟩ := pull (dest hv (t := X) (s := s) rfl) (dest hv he) hu
    (fun x y => y.1 = E0.X.toFModuleData.faceMap d x.1) (by
      intro x y h
      change (i.incl T y.1).1 = E.X.toFModuleData.faceMap d (i.incl X x.1).1
      rw [h]
      obtain ⟨k,h₀,hn,rfl⟩ := d
      exact i.face T k h₀ hn x.1) hf
    _ (A.identification.face_isRestriction d (i.stratum X s)) (by
      intro I x
      rw [destRange]
      change _ ↔ x ∈ Set.range ((geo hv X s).e I)
      rw [(geo hv X s).range_eq]
      exact hv.2.2.2.2.2.2.1 d _ _ x)
  exact ⟨h,hh,fun I x => upDest hv he (im_eq hu I) (hc I x)⟩

/-- The product image condition supplies both directions of the chart correspondence. -/
theorem makeProd {T X Y : FlowTriple P} (d : ProdDatum T X Y)
    (s : E0.X.Strata X) (u : E0.X.Strata Y) :
    ∃ h : ∀ I J, ((smaller hv).atlas X s).atlas.charts.space I ×
        ((smaller hv).atlas Y u).atlas.charts.space J ≃ₜ
        ((smaller hv).atlas T (prodStratum E0.X d s u)).atlas.charts.space
          ((I.disjSum J).image (prodIdx (smaller hv).index d s u)),
      IsRestrictionOfProd ((smaller hv).atlas X s).atlas.toPre ((smaller hv).atlas Y u).atlas.toPre
        ((smaller hv).atlas T (prodStratum E0.X d s u)).atlas.toPre
        (prodIdx (smaller hv).index d s u) (fun x y => y.1 = E0.X.toFModuleData.prodMap d
          ((FA.TopCat.tensorHomeo (E0.X.obj X) (E0.X.obj Y)).symm (x.1.1,x.2.1))) h ∧
      ∀ I J x y, up hv (h I J (x,y)) = ptProd A.identification d (up hv x) (up hv y) := by
  have he := prodEq i d s u
  have hu : ∀ a, retag he (prodIdx (smaller hv).index d s u a) =
      prodIdx A.index d (i.stratum X s) (i.stratum Y u) (Sum.map (idx i X s) (idx i Y u) a) := by
    rintro (a|a) <;> rfl
  have hf : ∀ x : CornerSpace E0.toFlowCategoryDiagram X s × CornerSpace E0.toFlowCategoryDiagram Y u,
      ∃ y : CornerSpace E0.toFlowCategoryDiagram T (prodStratum E0.X d s u),
        y.1 = E0.X.toFModuleData.prodMap d
          ((FA.TopCat.tensorHomeo (E0.X.obj X) (E0.X.obj Y)).symm (x.1.1,x.2.1)) := by
    rintro ⟨x,y⟩
    refine ⟨⟨_,?_⟩,rfl⟩
    obtain ⟨k,q,hl,hr,rfl,rfl⟩ := d
    simp only [FModuleData.prodMap, eqToHom_refl, tensor_id, Category.id_comp]
    exact (E0.level_prod T k q hl hr x.1 y.1).le.trans
      (prodStratum_mono E0.X ⟨k,q,hl,hr,rfl,rfl⟩
        (show (E0.stratification _).level x.1 ≤ s from x.2)
        (show (E0.stratification _).level y.1 ≤ u from y.2))
  obtain ⟨h,hh,hc⟩ := pullProd (dest hv (t := X) (s := s) rfl)
    (dest hv (t := Y) (s := u) rfl) (dest hv he) hu
    (fun x y => y.1 = E0.X.toFModuleData.prodMap d
      ((FA.TopCat.tensorHomeo (E0.X.obj X) (E0.X.obj Y)).symm (x.1.1,x.2.1))) (by
      intro x y h
      change (i.incl T y.1).1 = E.X.toFModuleData.prodMap d
        ((FA.TopCat.tensorHomeo (E.X.obj X) (E.X.obj Y)).symm
          ((i.incl X x.1.1).1,(i.incl Y x.2.1).1))
      rw [h]
      obtain ⟨k,q,hl,hr,rfl,rfl⟩ := d
      simp only [FModuleData.prodMap, eqToHom_refl, tensor_id, Category.id_comp]
      exact i.prod T k q hl hr x.1.1 x.2.1) hf
    _ (A.identification.prod_isRestrictionOfProd d (i.stratum X s) (i.stratum Y u)) (by
      intro I J x y
      rw [destRange]
      change _ ↔ x ∈ Set.range ((geo hv X s).e I) ∧ y ∈ Set.range ((geo hv Y u).e J)
      rw [(geo hv X s).range_eq,(geo hv Y u).range_eq]
      exact hv.2.2.2.2.2.2.2 d _ _ _ _ x y)
  exact ⟨h,hh,fun I J x y => upDest hv he (im₂_eq hu I J) (hc I J x y)⟩

end ImplicitAtlas.Full.EQ.OpenCorner
end

noncomputable section
namespace ImplicitAtlas.Full.EQ.OpenCorner
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
open FA
variable {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase}
  {H : Type} [Group H] {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
  {A : FA.EquivariantCornerAtlas E} {C : CircleFlowStructure E A}
  {B : ClosedFlowPartition C} {E0 : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}

variable {i : ClosedFlowInclusion B E0} {V : CornerDomains A} (hv : CompatibleOpens i V)

theorem upper (t : FlowTriple P) (s u : E0.X.Strata t) (h : s ≤ u) {I}
    {x : ((smaller hv).atlas t u).atlas.charts.space I}
    (hx : ((smaller hv).atlas t u).chartLevel I x ≤ ⟨s,h⟩) :
    (A.atlas t (i.stratum t u)).chartLevel _ ((geo hv t u).e I x) ≤
      ⟨i.stratum t s,(i.stratum t).monotone h⟩ :=
  (levels hv t u I x).symm.le.trans ((i.cornerPhi t u).monotone hx)

theorem makeRestr (t : FlowTriple P) (s u : E0.X.Strata t) (h : s ≤ u) :
    ∃ g : ∀ I, {y : ((smaller hv).atlas t u).atlas.charts.space I //
        ((smaller hv).atlas t u).chartLevel I y ≤ ⟨s,h⟩} ≃ₜ
        ((smaller hv).atlas t s).atlas.charts.space (I.image (restrIdx (smaller hv).index h)),
      IsRestriction (((smaller hv).atlas t u).closedStratumPre ⟨s,h⟩)
        ((smaller hv).atlas t s).atlas.toPre (restrIdx (smaller hv).index h)
        (fun x y => y.1 = x.1.1) g ∧
      ∀ I x hx, up hv (g I ⟨x,hx⟩) = pt A.toCornerAtlas (A.identification.restr t _ _
        ((i.stratum t).monotone h) _ ⟨(geo hv t u).e I x,upper hv t s u h hx⟩) := by
  have hu : ∀ a, idx i t s (restrIdx (smaller hv).index h a) =
      restrIdx A.index ((i.stratum t).monotone h) (idx i t u a) := fun _ => rfl
  have hf : ∀ x : ↥(VA.closedStratum ((smaller hv).atlas t u).baseStrata ⟨s,h⟩),
      ∃ y : CornerSpace E0.toFlowCategoryDiagram t s, y.1 = x.1.1 := by
    rintro ⟨x,hx⟩
    refine ⟨⟨x.1,?_⟩,rfl⟩
    change ((smaller hv).atlas t u).baseStrata.level x ≤ ⟨s,h⟩ at hx
    rw [(smaller hv).baseStrata_eq] at hx
    exact hx
  obtain ⟨g,hg,hc⟩ := pull
    (closed (A := A.atlas t (i.stratum t u)) (N := (smaller hv).atlas t u)
      (f := idx i t u) (geo hv t u) (i.cornerPhi t u) (levels hv t u) (bases hv t u) ⟨s,h⟩)
    (dest hv (t := t) (s := s) rfl) hu
    (fun x y => y.1 = x.1.1) (by
      intro x y e
      exact congrArg (fun z => (i.incl t z).1) e) hf
    _ (A.identification.restr_isRestriction t _ _ ((i.stratum t).monotone h)) (by
      intro I x
      rw [destRange]
      exact (hv.2.2.2.2.2.1 t _ _ ((i.stratum t).monotone h) _ x).trans
        (closedRange (A := A.atlas t (i.stratum t u)) (N := (smaller hv).atlas t u)
          (f := idx i t u) (geo hv t u) (i.cornerPhi t u) (levels hv t u) ⟨s,h⟩ I x).symm)
  exact ⟨g,hg,fun I x hx => ptEq rfl (heq_of_eq (im_eq hu I)) (hc I ⟨x,hx⟩)⟩

abbrev res (t : FlowTriple P) (s u : E0.X.Strata t) (h : s ≤ u) :=
  (makeRestr hv t s u h).choose

abbrev fac {T X : FlowTriple P} (d : FaceDatum T X) (s : E0.X.Strata X) :=
  (makeFace hv d s).choose

abbrev prd {T X Y : FlowTriple P} (d : ProdDatum T X Y) (s : E0.X.Strata X) (u : E0.X.Strata Y) :=
  (makeProd hv d s u).choose

theorem cmpR (t : FlowTriple P) (s u : E0.X.Strata t) (h : s ≤ u) (I) x hx :
    up hv (res hv t s u h I ⟨x,hx⟩) = pt A.toCornerAtlas (A.identification.restr t _ _
      ((i.stratum t).monotone h) _ ⟨(geo hv t u).e I x,upper hv t s u h hx⟩) :=
  (makeRestr hv t s u h).choose_spec.2 I x hx

theorem cmpF {T X : FlowTriple P} (d : FaceDatum T X) (s : E0.X.Strata X) I x :
    up hv (fac hv d s I x) = ptFace A.identification d (up hv x) :=
  (makeFace hv d s).choose_spec.2 I x

theorem cmpP {T X Y : FlowTriple P} (d : ProdDatum T X Y) (s : E0.X.Strata X)
    (u : E0.X.Strata Y) I J x y :
    up hv (prd hv d s u I J (x,y)) = ptProd A.identification d (up hv x) (up hv y) :=
  (makeProd hv d s u).choose_spec.2 I J x y

end ImplicitAtlas.Full.EQ.OpenCorner
end
