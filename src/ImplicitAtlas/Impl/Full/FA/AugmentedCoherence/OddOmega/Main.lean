import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.OddOmega.Tools

/-!
# Boundary terms of a coherent orientation vanish when `H` has an element of odd degree

If `g : H` has odd degree, the sign `(−1)^{k + gr p}` in the two boundary laws changes under `g`,
while the orientations, the boundary operator and the product and face isomorphisms are all
determined by the charts and therefore commute with the action.  Hence every boundary term is
equal to its negative, and the orientation sheaves are torsion free.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.OddOmega

open CategoryTheory TopologicalSpace Topology
open scoped TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.ResolutionPullback
open ImplicitAtlas.Full.FA.ResolutionPullback.Atlas
open ImplicitAtlas.Full.FA.ResolutionPullback.Orient (LineIso)

/-! ### Numerical facts -/

theorem paritySign_cases (k : ℤ) : paritySign k = 1 ∨ paritySign k = -1 := by
  unfold paritySign
  split_ifs <;> simp

theorem paritySign_mul_self (k : ℤ) : paritySign k * paritySign k = 1 := by
  rcases paritySign_cases k with h | h <;> rw [h] <;> norm_num

theorem paritySign_odd_shift (k m n : ℤ) (hm : Odd m) :
    paritySign (k + (m + n)) = -paritySign (k + n) := by
  obtain ⟨j, rfl⟩ := hm
  unfold paritySign
  split_ifs <;> omega

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z}

theorem grade_of_total {a b : Z.cell 0} {x : P.gen a} {y : P.gen b}
    (h : (⟨a, x⟩ : P.total) = ⟨b, y⟩) : P.grade a x = P.grade b y := by
  cases h
  rfl

theorem vdim_face' {T X : FlowTriple P} (d : FaceDatum T X) : T.vdim = X.vdim + 1 := by
  obtain ⟨k, h0, hn, rfl⟩ := d
  unfold FlowTriple.vdim
  rw [grade_of_total (T.omit_p_total k h0 hn), grade_of_total (T.omit_q_total k h0 hn),
    FlowTriple.omit_n]
  omega

theorem vdim_prod' {T X Y : FlowTriple P} (d : ProdDatum T X Y) :
    T.vdim = X.vdim + Y.vdim + 1 := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  unfold FlowTriple.vdim
  rw [grade_of_total (T.left_p_total k q hl), grade_of_total (T.left_q_total k q hl),
    grade_of_total (T.right_p_total k q hr), grade_of_total (T.right_q_total k q hr),
    FlowTriple.left_n, FlowTriple.right_n]
  have := k.isLt
  omega

theorem finrank_E {κ : Type} [DecidableEq κ] (L : GA.Labels.{0, 0} κ) (I : Finset κ) :
    Module.finrank ℝ (GA.E L I) = GA.dimE L I := by
  unfold GA.dimE GA.E
  rw [Module.finrank_pi_fintype]
  exact Finset.sum_coe_sort I fun a => Module.finrank ℝ (L.E a)

/-! ### Rank one fibres -/

theorem addEquiv_int_of_homs {M N V : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup V]
    {iM : Module ℤ M} {iN : Module ℤ N} {iV : Module ℤ V} {iH : Module ℤ (M →ₗ[ℤ] N)}
    (c1 : ℤ ≃ₗ[ℤ] M) (c2 : ℤ ≃ₗ[ℤ] N) (e : V ≃ₗ[ℤ] (M →ₗ[ℤ] N)) : Nonempty (V ≃+ ℤ) :=
  ⟨(addEquivOfLinear e).trans ((addEquivOfLinear (LinearEquiv.arrowCongr c1.symm c2.symm)).trans
    (addEquivOfLinear (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ)))⟩

theorem linear_ext_of_int {M N : Type} [AddCommGroup M] [AddCommGroup N] {iM : Module ℤ M}
    {iN : Module ℤ N} (c : ℤ ≃ₗ[ℤ] M) (c' : ℤ ≃ₗ[ℤ] N) (f f' : M →ₗ[ℤ] N) (W : M) (hW : W ≠ 0)
    (h : f W = f' W) : f = f' := by
  obtain rfl : iM = AddCommGroup.toIntModule M :=
    Module.ext' _ _ fun r m => int_smul_eq_zsmul iM r m
  obtain rfl : iN = AddCommGroup.toIntModule N :=
    Module.ext' _ _ fun r m => int_smul_eq_zsmul iN r m
  have e := line_ext (addEquivOfLinear c) (addEquivOfLinear c') f.toAddMonoidHom f'.toAddMonoidHom
    W hW h
  exact LinearMap.ext fun m => DFunLike.congr_fun e m

theorem fiber_int {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [DecidableEq ι]
    {d : ℤ} (A : GA.Atlas X ι d) (O : GA.OrientationSystem X ℤ)
    (e : GA.OrientationIdentification A ℤ O) (x : X) : Nonempty (O.fiber x ≃+ ℤ) := by
  obtain ⟨I, y, hy, hf⟩ := A.covering x
  obtain ⟨c1⟩ := (GA.Impl.LineRank.lineRanks ι X d A ℤ).1 I
  obtain ⟨c2⟩ := (GA.Impl.LineRank.lineRanks ι X d A ℤ).2.1 I ⟨y, hy⟩
  exact addEquiv_int_of_homs c1 c2 (e I x ⟨y, hy⟩ hf)

theorem tmul_zero_of_int {M N : Type} [AddCommGroup M] [AddCommGroup N] {iM : Module ℤ M}
    {iN : Module ℤ N} (em : M ≃+ ℤ) (en : N ≃+ ℤ) (a : M) (b : N) (h : a ⊗ₜ[ℤ] b = 0) :
    a = 0 ∨ b = 0 := by
  obtain rfl : iM = AddCommGroup.toIntModule M :=
    Module.ext' _ _ fun r m => int_smul_eq_zsmul iM r m
  obtain rfl : iN = AddCommGroup.toIntModule N :=
    Module.ext' _ _ fun r m => int_smul_eq_zsmul iN r m
  let m : M →ₗ[ℤ] N →ₗ[ℤ] ℤ :=
    LinearMap.mk₂ ℤ (fun a b => em a * en b)
      (fun a a' b => by dsimp only; rw [map_add, add_mul])
      (fun k a b => by dsimp only; rw [map_zsmul, smul_eq_mul, smul_eq_mul, mul_assoc])
      (fun a b b' => by dsimp only; rw [map_add, mul_add])
      (fun k a b => by dsimp only; rw [map_zsmul, smul_eq_mul, smul_eq_mul, mul_left_comm])
  have h' := congrArg (TensorProduct.lift m) h
  rw [TensorProduct.lift.tmul, map_zero] at h'
  change em a * en b = 0 at h'
  rcases mul_eq_zero.1 h' with h0 | h0
  · exact Or.inl (em.injective (by rw [h0, map_zero]))
  · exact Or.inr (en.injective (by rw [h0, map_zero]))

/-! ### Data along the face and product maps -/

section Datum

variable {D : FlowCategoryDiagram Z P} {A : CornerAtlas D}

theorem codim_face' {T X : FlowTriple P} (d : FaceDatum T X) (s : D.X.Strata X) :
    (faceStratum D.X d s).codim = s.codim + 1 := by
  obtain ⟨k, h0, hn, rfl⟩ := d
  exact FModule.Strata.codim_innerFace ..

theorem codim_prod' {T X Y : FlowTriple P} (d : ProdDatum T X Y) (a : D.X.Strata X)
    (b : D.X.Strata Y) : (prodStratum D.X d a b).codim = a.codim + b.codim + 1 := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  exact FModule.Strata.codim_product ..

theorem cornerIndex_heq {t : FlowTriple P} {s₁ s₂ : D.X.Strata t} (hs : s₁ = s₂)
    (a : cornerIndex D A.index t s₁) (b : cornerIndex D A.index t s₂) (h1 : a.1.1 = b.1.1)
    (h2 : HEq a.2 b.2) : HEq a b := by
  subst hs
  exact heq_of_eq (cornerIndex_ext a b h1 h2)

theorem isOr_heq (c : CornerAtlas.CoherentOrientationCore A) (t : FlowTriple P)
    (s : D.X.Strata t) (I : Finset (cornerIndex D A.index t s)) (x : CornerSpace D t s)
    (p q : (A.atlas t s).atlas.Regular I) (hpq : p = q)
    (hp : GA.Foot (A.atlas t s).atlas.transitions ∅ I p.val ((A.atlas t s).atlas.base x))
    (hq : GA.Foot (A.atlas t s).atlas.transitions ∅ I q.val ((A.atlas t s).atlas.base x))
    (v : (c.O t s).fiber x) (w : GA.ObsLine (A.atlas t s).atlas.lab I ℤ) :
    HEq (c.isOrientation t s I x p hp v w) (c.isOrientation t s I x q hq v w) := by
  subst hpq
  rfl

theorem foot_closed (t : FlowTriple P) (s s' : D.X.Strata t) (h : s' ≤ s)
    (I J : Finset (cornerIndex D A.index t s))
    (y : ((A.atlas t s).closedStratumPre ⟨s', h⟩).charts.space J)
    (x : ((A.atlas t s).closedStratumPre ⟨s', h⟩).charts.space I)
    (hf : GA.Foot (A.atlas t s).atlas.transitions I J y.val x.val) :
    GA.Foot ((A.atlas t s).closedStratumPre ⟨s', h⟩).transitions I J y x := by
  obtain ⟨hIJ, hy, he⟩ := hf
  exact ⟨hIJ, hy, Subtype.ext he⟩

/-- The boundary embeddings of the charts of a face of a stratum. -/
theorem exists_faceBd (ident : CornerIdentification A) (t : FlowTriple P) (s s' : D.X.Strata t)
    (h : CornerAtlas.FaceIncidence t s' s) (I : Finset (cornerIndex D A.index t s)) :
    ∃ j : C((A.atlas t s').atlas.Regular (I.image (restrIdx A.index h.1)),
        GA.BoundaryRegular (A.atlas t s).atlas I), Function.Injective j ∧
      ∀ y', (j y').val.val = ((ident.restr t s' s h.1 I).symm y'.val).val := by
  have hR := ident.restr_isRestriction t s' s h.1
  have hcod : s'.codim = s.codim + 1 := h.2.2
  have hbd : ∀ y' : (A.atlas t s').atlas.Regular (I.image (restrIdx A.index h.1)),
      ((ident.restr t s' s h.1 I).symm y'.val).val ∈ (A.atlas t s).atlas.charts.reg I ∧
      ((ident.restr t s' s h.1 I).symm y'.val).val ∈ (A.atlas t s).atlas.charts.bd I := by
    intro y'
    constructor
    · refine (hR.2.2.2.2.2.1 I ((ident.restr t s' s h.1 I).symm y'.val)).2 ?_
      have e : ident.restr t s' s h.1 I ((ident.restr t s' s h.1 I).symm y'.val) = y'.val :=
        (ident.restr t s' s h.1 I).apply_symm_apply _
      exact e.symm ▸ y'.property
    · rw [← (A.atlas t s).chart_bd]
      have h1 := ((ident.restr t s' s h.1 I).symm y'.val).property
      show (A.atlas t s).chartLevel I ((ident.restr t s' s h.1 I).symm y'.val).val ∈
        (A.atlas t s).baseStrata.boundary
      rw [A.baseStrata_eq]
      show ((A.atlas t s).chartLevel I ((ident.restr t s' s h.1 I).symm y'.val).val).1 < s
      refine lt_of_le_of_lt h1 (lt_of_le_of_ne h.1 fun e => ?_)
      have e' : s' = s := e
      rw [e'] at hcod
      omega
  refine ⟨⟨fun y' => ⟨⟨((ident.restr t s' s h.1 I).symm y'.val).val, (hbd y').1⟩, (hbd y').2⟩,
    ((continuous_subtype_val.comp ((ident.restr t s' s h.1 I).symm.continuous.comp
      continuous_subtype_val)).subtype_mk _).subtype_mk _⟩, ?_, fun y' => rfl⟩
  intro a b hab
  have e := congrArg (fun q => q.val.val) hab
  exact Subtype.ext ((ident.restr t s' s h.1 I).symm.injective (Subtype.ext e))

/-- The value of an isomorphism along a face map is computed by the chart embeddings. -/
def FaceValue (c : CornerAtlas.CoherentOrientationCore A) (ident : CornerIdentification A)
    {T X : FlowTriple P} (d : FaceDatum T X) (S : D.X.Strata X) (x : CornerSpace D X S)
    (z : CornerSpace D T (faceStratum D.X d S))
    (F : (c.O X S).fiber x → (c.O T (faceStratum D.X d S)).fiber z) : Prop :=
  ∀ (I : Finset (cornerIndex D A.index X S)) (y : (A.atlas X S).atlas.Regular I)
    (foot : GA.Foot (A.atlas X S).atlas.transitions ∅ I y.val ((A.atlas X S).atlas.base x))
    (f : C((A.atlas X S).atlas.Regular I,
      (A.atlas T (faceStratum D.X d S)).atlas.Regular (I.image (faceIdx A.index d S))))
    (_ : Function.Injective f) (_ : ∀ y', (f y').val = ident.face d S I y'.val)
    (foot₂ : GA.Foot (A.atlas T (faceStratum D.X d S)).atlas.transitions ∅
      (I.image (faceIdx A.index d S)) (f y).val ((A.atlas T (faceStratum D.X d S)).atlas.base z))
    (φ : C(GA.E (A.atlas X S).atlas.lab I,
      GA.E (A.atlas T (faceStratum D.X d S)).atlas.lab (I.image (faceIdx A.index d S))))
    (_ : ObsMatches (A.atlas X S).atlas.lab (A.atlas T (faceStratum D.X d S)).atlas.lab
      (faceIdx A.index d S) I φ)
    (v : (c.O X S).fiber x) (w : GA.ObsLine (A.atlas X S).atlas.lab I ℤ)
    (w' : GA.ObsLine (A.atlas T (faceStratum D.X d S)).atlas.lab
      (I.image (faceIdx A.index d S)) ℤ),
    PushesTo φ 0 0 (n := GA.dimE (A.atlas X S).atlas.lab I)
        (m := GA.dimE (A.atlas T (faceStratum D.X d S)).atlas.lab
          (I.image (faceIdx A.index d S))) w w' →
    GermPush f y (c.isOrientation X S I x y foot v w)
      (c.isOrientation T (faceStratum D.X d S) (I.image (faceIdx A.index d S)) z (f y) foot₂
        (F v) w')

theorem face_datum (c : CornerAtlas.CoherentOrientationCore A) (ident : CornerIdentification A)
    (hP : c.Pinned ident) {T X : FlowTriple P} (d : FaceDatum T X) (hT : D.X.Supp T)
    (hX : D.X.Supp X) (S : D.X.Strata X) (hS : S = FModule.Strata.top D.X X hX) :
    ∃ (hp : ∀ x : CornerSpace D X S,
        (D.stratification T).level (D.X.toFModuleData.faceMap d x.1) ≤ faceStratum D.X d S)
      (hinc : CornerAtlas.FaceIncidence T (faceStratum D.X d S) (FModule.Strata.top D.X T hT))
      (F : ∀ x : CornerSpace D X S, (c.O X S).fiber x ≃+
        (c.O T (faceStratum D.X d S)).fiber ⟨D.X.toFModuleData.faceMap d x.1, hp x⟩),
      (∀ (x : CornerSpace D X S) (x0 : CornerSpace D X (FModule.Strata.top D.X X hX)),
        x0.val = x.val → ∀ v : (c.O X S).fiber x, HEq v (c.ω X hX x0) →
        (paritySign (((d.k : ℕ) : ℤ) + P.grade (Z.vertex T.σ) T.p) = 1 →
          -(F x v) = c.boundaryIso T (FModule.Strata.top D.X T hT) (faceStratum D.X d S) hinc
            (D.X.toFModuleData.faceMap d x.1) (hp x)
            (c.ω T hT ⟨D.X.toFModuleData.faceMap d x.1, (hp x).trans hinc.1⟩)) ∧
        (paritySign (((d.k : ℕ) : ℤ) + P.grade (Z.vertex T.σ) T.p) = -1 →
          -(F x v) = -(c.boundaryIso T (FModule.Strata.top D.X T hT) (faceStratum D.X d S) hinc
            (D.X.toFModuleData.faceMap d x.1) (hp x)
            (c.ω T hT ⟨D.X.toFModuleData.faceMap d x.1, (hp x).trans hinc.1⟩)))) ∧
      ∀ x, FaceValue c ident d S x ⟨D.X.toFModuleData.faceMap d x.1, hp x⟩ (F x) := by
  subst hS
  obtain ⟨k, h0, hn, rfl⟩ := d
  refine ⟨fun x => CornerAtlas.omittedFace_point_le T k h0 hn hX x,
    CornerAtlas.omittedFace_incidence T hT k h0 hn hX,
    fun x => addEquivOfLinear (c.faceIso T k h0 hn hX x), fun x x0 hx0 v hv => ?_,
    fun x I y foot f finj hf foot₂ φ hφ v w w' h =>
      hP.face_value T k h0 hn hX x I y foot f finj hf foot₂ φ hφ v w w' h⟩
  obtain rfl : x = x0 := Subtype.ext hx0.symm
  obtain rfl := eq_of_heq hv
  have h := c.face_law T hT k h0 hn hX x
  rw [c.boundaryReadout T (FModule.Strata.top D.X T hT) (CornerAtlas.omittedFace T k h0 hn hX)
    (CornerAtlas.omittedFace_incidence T hT k h0 hn hX) (c.ω T hT)
    (CornerAtlas.facePoint T k h0 hn x.val)
    (CornerAtlas.omittedFace_point_le T k h0 hn hX x)] at h
  constructor <;> intro hε
  · change paritySign (((k : ℕ) : ℤ) + P.grade (Z.vertex T.σ) T.p) = 1 at hε
    rw [hε] at h
    simp only [one_smul, one_zsmul] at h
    exact h
  · change paritySign (((k : ℕ) : ℤ) + P.grade (Z.vertex T.σ) T.p) = -1 at hε
    rw [hε] at h
    simp only [neg_smul, one_smul, neg_zsmul, one_zsmul] at h
    exact h

/-- The value of an isomorphism along a product map is computed by the product charts. -/
def ProdValue (c : CornerAtlas.CoherentOrientationCore A) (ident : CornerIdentification A)
    (l : HA.RelativeShuffleLeibniz ℤ) {T X Y : FlowTriple P} (d : ProdDatum T X Y)
    (SX : D.X.Strata X) (SY : D.X.Strata Y) (x : CornerSpace D X SX) (y : CornerSpace D Y SY)
    (z : CornerSpace D T (prodStratum D.X d SX SY))
    (F : (c.O X SX).fiber x → (c.O Y SY).fiber y →
      (c.O T (prodStratum D.X d SX SY)).fiber z) : Prop :=
  ∀ (I : Finset (cornerIndex D A.index X SX)) (J : Finset (cornerIndex D A.index Y SY))
    (u : (A.atlas X SX).atlas.Regular I) (u' : (A.atlas Y SY).atlas.Regular J)
    (foot : GA.Foot (A.atlas X SX).atlas.transitions ∅ I u.val ((A.atlas X SX).atlas.base x))
    (foot' : GA.Foot (A.atlas Y SY).atlas.transitions ∅ J u'.val ((A.atlas Y SY).atlas.base y))
    (f : C((A.atlas X SX).atlas.Regular I × (A.atlas Y SY).atlas.Regular J,
      (A.atlas T (prodStratum D.X d SX SY)).atlas.Regular
        ((I.disjSum J).image (prodIdx A.index d SX SY))))
    (_ : Function.Injective f)
    (_ : ∀ p, (f p).val = ident.prod d SX SY I J (p.1.val, p.2.val))
    (foot₃ : GA.Foot (A.atlas T (prodStratum D.X d SX SY)).atlas.transitions ∅
      ((I.disjSum J).image (prodIdx A.index d SX SY)) (f (u, u')).val
      ((A.atlas T (prodStratum D.X d SX SY)).atlas.base z))
    (φ : C(GA.E (A.atlas X SX).atlas.lab I × GA.E (A.atlas Y SY).atlas.lab J,
      GA.E (A.atlas T (prodStratum D.X d SX SY)).atlas.lab
        ((I.disjSum J).image (prodIdx A.index d SX SY))))
    (_ : ObsMatchesProd (A.atlas X SX).atlas.lab (A.atlas Y SY).atlas.lab
      (A.atlas T (prodStratum D.X d SX SY)).atlas.lab (prodIdx A.index d SX SY) I J φ)
    (v : (c.O X SX).fiber x) (v' : (c.O Y SY).fiber y)
    (w : GA.ObsLine (A.atlas X SX).atlas.lab I ℤ) (w' : GA.ObsLine (A.atlas Y SY).atlas.lab J ℤ)
    (W : GA.ObsLine (A.atlas T (prodStratum D.X d SX SY)).atlas.lab
      ((I.disjSum J).image (prodIdx A.index d SX SY)) ℤ),
    PushesTo φ (0, 0) 0
        (HA.pointCrossBilinear ℤ l (0 : GA.E (A.atlas X SX).atlas.lab I)
          (0 : GA.E (A.atlas Y SY).atlas.lab J) (GA.dimE (A.atlas X SX).atlas.lab I)
          (GA.dimE (A.atlas Y SY).atlas.lab J) w w')
        (m := GA.dimE (A.atlas T (prodStratum D.X d SX SY)).atlas.lab
          ((I.disjSum J).image (prodIdx A.index d SX SY))) W →
    GermProd l f u u'
      (paritySign ((GA.dimE (A.atlas X SX).atlas.lab I : ℤ) * cornerDim D Y SY))
      (c.isOrientation X SX I x u foot v w) (c.isOrientation Y SY J y u' foot' v' w')
      (c.isOrientation T (prodStratum D.X d SX SY)
        ((I.disjSum J).image (prodIdx A.index d SX SY)) z (f (u, u')) foot₃ (F v v') W)

theorem prod_datum (c : CornerAtlas.CoherentOrientationCore A) (ident : CornerIdentification A)
    (hP : c.Pinned ident) (l : HA.RelativeShuffleLeibniz ℤ) {T X Y : FlowTriple P}
    (d : ProdDatum T X Y) (hT : D.X.Supp T) (hX : D.X.Supp X) (hY : D.X.Supp Y)
    (SX : D.X.Strata X) (hSX : SX = FModule.Strata.top D.X X hX)
    (SY : D.X.Strata Y) (hSY : SY = FModule.Strata.top D.X Y hY) :
    ∃ (hp : ∀ (x : CornerSpace D X SX) (y : CornerSpace D Y SY),
        (D.stratification T).level (D.X.toFModuleData.prodMap d
          ((TopCat.tensorHomeo (D.X.obj X) (D.X.obj Y)).symm (x.1, y.1))) ≤
          prodStratum D.X d SX SY)
      (hinc : CornerAtlas.FaceIncidence T (prodStratum D.X d SX SY)
        (FModule.Strata.top D.X T hT))
      (F : ∀ (x : CornerSpace D X SX) (y : CornerSpace D Y SY),
        (c.O X SX).fiber x → (c.O Y SY).fiber y →
        (c.O T (prodStratum D.X d SX SY)).fiber
          ⟨D.X.toFModuleData.prodMap d
            ((TopCat.tensorHomeo (D.X.obj X) (D.X.obj Y)).symm (x.1, y.1)), hp x y⟩),
      (∀ x y v v', F x y v v' = 0 → v = 0 ∨ v' = 0) ∧
      (∀ (x : CornerSpace D X SX) (y : CornerSpace D Y SY)
        (x0 : CornerSpace D X (FModule.Strata.top D.X X hX))
        (y0 : CornerSpace D Y (FModule.Strata.top D.X Y hY)),
        x0.val = x.val → y0.val = y.val → ∀ (v : (c.O X SX).fiber x) (v' : (c.O Y SY).fiber y),
        HEq v (c.ω X hX x0) → HEq v' (c.ω Y hY y0) →
        (paritySign (((d.k : ℕ) : ℤ) + P.grade (Z.vertex T.σ) T.p) = 1 →
          F x y v v' = c.boundaryIso T (FModule.Strata.top D.X T hT) (prodStratum D.X d SX SY)
            hinc _ (hp x y) (c.ω T hT ⟨_, (hp x y).trans hinc.1⟩)) ∧
        (paritySign (((d.k : ℕ) : ℤ) + P.grade (Z.vertex T.σ) T.p) = -1 →
          F x y v v' = -(c.boundaryIso T (FModule.Strata.top D.X T hT) (prodStratum D.X d SX SY)
            hinc _ (hp x y) (c.ω T hT ⟨_, (hp x y).trans hinc.1⟩)))) ∧
      ∀ x y, ProdValue c ident l d SX SY x y ⟨_, hp x y⟩ (F x y) := by
  subst hSX hSY
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  have hm : D.X.toFModuleData.prodMap ⟨k, q, hl, hr, rfl, rfl⟩ =
      D.X.toFModuleData.prod T k q hl hr := by
    simp only [FModuleData.prodMap, eqToHom_refl, MonoidalCategory.tensor_id, Category.id_comp]
  rw [hm]
  refine ⟨fun x y => CornerAtlas.productFace_point_le T k q hl hr hX hY x y,
    CornerAtlas.productFace_incidence T hT k q hl hr hX hY,
    fun x y v v' => c.prodIso T k q hl hr hX hY x y (v ⊗ₜ[ℤ] v'), ?_, ?_,
    fun x y I J u u' foot foot' f finj hf foot₃ φ hφ v v' w w' W h =>
      hP.prod_value l T k q hl hr hX hY x y I J u u' foot foot' f finj hf foot₃ φ hφ v v' w w' W
        h⟩
  · intro x y v v' h
    have h' : v ⊗ₜ[ℤ] v' = 0 :=
      (c.prodIso T k q hl hr hX hY x y).injective (h.trans (map_zero _).symm)
    obtain ⟨em⟩ := fiber_int (A.atlas (T.left k q hl) (FModule.Strata.top D.X _ hX)).atlas
      (c.O _ _) (c.isOrientation _ _) x
    obtain ⟨en⟩ := fiber_int (A.atlas (T.right k q hr) (FModule.Strata.top D.X _ hY)).atlas
      (c.O _ _) (c.isOrientation _ _) y
    exact tmul_zero_of_int em en v v' h'
  · intro x y x0 y0 hx0 hy0 v v' hv hv'
    obtain rfl : x = x0 := Subtype.ext hx0.symm
    obtain rfl : y = y0 := Subtype.ext hy0.symm
    obtain rfl := eq_of_heq hv
    obtain rfl := eq_of_heq hv'
    have h := c.prod_law T hT k q hl hr hX hY x y
    rw [c.boundaryReadout T (FModule.Strata.top D.X T hT)
      (CornerAtlas.productFace T k q hl hr hX hY)
      (CornerAtlas.productFace_incidence T hT k q hl hr hX hY) (c.ω T hT)
      (CornerAtlas.prodPoint T k q hl hr x.val y.val)
      (CornerAtlas.productFace_point_le T k q hl hr hX hY x y)] at h
    constructor <;> intro hε
    · change paritySign (((k : ℕ) : ℤ) + P.grade (Z.vertex T.σ) T.p) = 1 at hε
      rw [hε] at h
      simp only [one_smul, one_zsmul] at h
      exact h
    · change paritySign (((k : ℕ) : ℤ) + P.grade (Z.vertex T.σ) T.p) = -1 at hε
      rw [hε] at h
      simp only [neg_smul, one_smul, neg_zsmul, one_zsmul] at h
      exact h

end Datum

/-! ### The action commutes with the boundary, face and product isomorphisms -/

variable {H : Type} [Group H] {E : EquivariantFlowCategoryDiagram Z P H}
  (A : EquivariantCornerAtlas E) (c : CornerAtlas.CoherentOrientationCore A.toCornerAtlas)

theorem exists_actedAt (g : H) (t : FlowTriple P) (s : E.X.Strata t)
    (R : E.X.Strata (E.gen.triple g t)) (hR : R = E.strataAct g s)
    (x : CornerSpace E.toFlowCategoryDiagram t s)
    (x' : CornerSpace E.toFlowCategoryDiagram (E.gen.triple g t) R)
    (hx : x'.val = E.act g t x.val) :
    ∃ F : (c.O t s).fiber x ≃+ (c.O (E.gen.triple g t) R).fiber x',
      IsActed A c g t s R x x' F := by
  obtain ⟨G, hG, F, hF⟩ := exists_acted A c g t s R hR
  obtain rfl : G x = x' := Subtype.ext ((hG x).trans hx.symm)
  exact ⟨F x, hF x⟩

theorem bd_comm (hP : c.Pinned A.identification) (g : H) (t : FlowTriple P)
    (s s' : E.X.Strata t) (h : CornerAtlas.FaceIncidence t s' s)
    (r r' : E.X.Strata (E.gen.triple g t))
    (h' : CornerAtlas.FaceIncidence (E.gen.triple g t) r' r) (hr : r = E.strataAct g s)
    (hr' : r' = E.strataAct g s') (z : E.X.obj t) (hz : (E.stratification t).level z ≤ s')
    (z' : E.X.obj (E.gen.triple g t))
    (hz' : (E.stratification (E.gen.triple g t)).level z' ≤ r')
    (F3 : (c.O t s).fiber ⟨z, hz.trans h.1⟩ ≃+
      (c.O (E.gen.triple g t) r).fiber ⟨z', hz'.trans h'.1⟩)
    (hF3 : IsActed A c g t s r ⟨z, hz.trans h.1⟩ ⟨z', hz'.trans h'.1⟩ F3)
    (F2 : (c.O t s').fiber ⟨z, hz⟩ ≃+ (c.O (E.gen.triple g t) r').fiber ⟨z', hz'⟩)
    (hF2 : IsActed A c g t s' r' ⟨z, hz⟩ ⟨z', hz'⟩ F2)
    (u : (c.O t s).fiber ⟨z, hz.trans h.1⟩) :
    F2 (c.boundaryIso t s s' h z hz u) =
      c.boundaryIso (E.gen.triple g t) r r' h' z' hz' (F3 u) := by
  subst hr hr'
  obtain ⟨I, y0, hy0, hf0⟩ := (A.atlas t s).atlas.covering ⟨z, hz.trans h.1⟩
  have hlev : (A.atlas t s).chartLevel I y0 ≤ ⟨s', h.1⟩ := by
    have e : ((A.atlas t s).chartLevel I y0).1 = (E.stratification t).level z := by
      rw [(A.atlas t s).agree.2.2 ∅ I y0 _ hf0, (A.atlas t s).agree.2.1, A.baseStrata_eq]
      rfl
    show ((A.atlas t s).chartLevel I y0).1 ≤ s'
    rw [e]
    exact hz
  have hR := A.identification.restr_isRestriction t s' s h.1
  have hy1reg : A.identification.restr t s' s h.1 I ⟨y0, hlev⟩ ∈
      (A.atlas t s').atlas.charts.reg (I.image (restrIdx A.index h.1)) :=
    (hR.2.2.2.2.2.1 I ⟨y0, hlev⟩).1 hy0
  let y1 : (A.atlas t s').atlas.Regular (I.image (restrIdx A.index h.1)) := ⟨_, hy1reg⟩
  have hx0 : (A.atlas t s).baseStrata.level ⟨z, hz.trans h.1⟩ ≤ ⟨s', h.1⟩ := by
    rw [A.baseStrata_eq]
    exact hz
  have foot1 : GA.Foot (A.atlas t s').atlas.transitions ∅ (I.image (restrIdx A.index h.1)) y1.val
      ((A.atlas t s').atlas.base ⟨z, hz⟩) :=
    foot_restrict hR I ⟨y0, hlev⟩ ⟨⟨z, hz.trans h.1⟩, hx0⟩ ⟨z, hz⟩ rfl
      (foot_closed t s s' h.1 ∅ I ⟨y0, hlev⟩ _ hf0)
  obtain ⟨j, jinj, hj⟩ := exists_faceBd A.identification t s s' h I
  have hj1 : (j y1).val.val = y0 := by
    rw [hj]
    exact congrArg Subtype.val
      ((A.identification.restr t s' s h.1 I).symm_apply_apply ⟨y0, hlev⟩)
  have foot2 : GA.Foot (A.atlas t s).atlas.transitions ∅ I (j y1).val.val
      ((A.atlas t s).atlas.base ⟨z, hz.trans h.1⟩) := by
    rw [hj1]
    exact hf0
  obtain ⟨j', jinj', hj'⟩ := exists_faceBd A.identification (E.gen.triple g t) _ _ h'
    (I.image (A.lift g t s))
  have hJ' : HEq ((I.image (A.lift g t s)).image (restrIdx A.index h'.1))
      ((I.image (restrIdx A.index h.1)).image (A.lift g t s')) := by
    apply heq_of_eq
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun a _ => (lift_restrIdx A g t s' s h.1 h'.1 a).symm
  obtain ⟨Ls, φs, ψs, hchis, hφs0, hφs, hpushs, hlines⟩ := hF3 I _ HEq.rfl
  obtain ⟨Lt, φt, ψt, hchit, hφt0, hφt, hpusht, hlinet⟩ :=
    hF2 (I.image (restrIdx A.index h.1)) _ hJ'
  obtain ⟨φ, hφ0, hdim, hφ⟩ := exists_obsIso (A.atlas t s).atlas.lab (A.atlas t s').atlas.lab
    (restrIdx A.index h.1) hR.1 hR.2.1 I
  obtain ⟨ψ, hψ⟩ := exists_obsLine _ _ I (I.image (restrIdx A.index h.1)) φ hφ0 hdim
  have hR' := A.identification.restr_isRestriction (E.gen.triple g t) _ _ h'.1
  obtain ⟨φ', hφ'0, hdim', hφ'⟩ := exists_obsIso
    (A.atlas (E.gen.triple g t) (E.strataAct g s)).atlas.lab
    (A.atlas (E.gen.triple g t) (E.strataAct g s')).atlas.lab
    (restrIdx A.index h'.1) hR'.1 hR'.2.1 (I.image (A.lift g t s))
  obtain ⟨ψ', hψ'⟩ := exists_obsLine _ _ (I.image (A.lift g t s))
    ((I.image (A.lift g t s)).image (restrIdx A.index h'.1)) φ' hφ'0 hdim'
  have hdimI' : GA.dimE (A.atlas (E.gen.triple g t) (E.strataAct g s)).atlas.lab
      (I.image (A.lift g t s)) = GA.dimE (A.atlas t s).atlas.lab I :=
    ResolutionPullback.Orient.dimE_image _ _ (A.lift g t s)
      (A.chartAct_isRestriction g t s).1 (A.chartAct_isRestriction g t s).2.1 I
  have hsq : ∀ e, φt (φ e) = φ' (φs e) := by
    intro e
    funext b
    obtain ⟨a', ha', hab⟩ := Finset.mem_image.1 b.2
    obtain ⟨a, ha, haa⟩ := Finset.mem_image.1 ha'
    have hbJ : restrIdx A.index h.1 a ∈ I.image (restrIdx A.index h.1) :=
      Finset.mem_image_of_mem _ ha
    have e1 : HEq (φt (φ e) b) (e ⟨a, ha⟩) :=
      (hφt (φ e) ⟨_, hbJ⟩ b (heq_of_eq (by
        rw [← hab, ← haa]
        exact (lift_restrIdx A g t s' s h.1 h'.1 a).symm))).trans (hφ e ⟨a, ha⟩ ⟨_, hbJ⟩ rfl)
    have haI' : A.lift g t s a ∈ I.image (A.lift g t s) := Finset.mem_image_of_mem _ ha
    have e2 : HEq (φ' (φs e) b) (e ⟨a, ha⟩) :=
      (hφ' (φs e) ⟨_, haI'⟩ b (by rw [← hab, ← haa])).trans
        (hφs e ⟨a, ha⟩ ⟨_, haI'⟩ HEq.rfl)
    exact eq_of_heq (e1.trans e2.symm)
  have hψsq : ∀ w, ψt (ψ w) = ψ' (ψs w) := fun w =>
    pushes_square ⟨φ, φ.continuous⟩ ⟨φt, φt.continuous⟩ ⟨φs, φs.continuous⟩ ⟨φ', φ'.continuous⟩
      hsq φ.injective φt.injective φs.injective φ'.injective 0 0 0 0 hφ0 hφt0 hφs0 hφ'0 hdim
      hdimI' (hdim'.trans hdimI') w (ψ w) (ψs w) _ _ (hψ w) (hpusht (ψ w)) (hpushs w)
      (hψ' (ψs w))
  have hsqv : ∀ z0, (j' (Lt.chi z0)).val.val = (Ls.chi (j z0).val).val := by
    intro z0
    obtain ⟨y, hy⟩ : ∃ y, (A.identification.restr t s' s h.1 I).symm z0.val = y := ⟨_, rfl⟩
    have hzy : z0.val = A.identification.restr t s' s h.1 I ⟨y.val, y.property⟩ := by
      rw [Subtype.coe_eta, ← hy]
      exact ((A.identification.restr t s' s h.1 I).apply_symm_apply _).symm
    have hlev' : (A.atlas (E.gen.triple g t) (E.strataAct g s)).chartLevel
        (I.image (A.lift g t s)) (A.chartAct g t s I y.val) ≤
          ⟨E.strataAct g s', h'.1⟩ := by
      show ((A.atlas (E.gen.triple g t) (E.strataAct g s)).chartLevel
        (I.image (A.lift g t s)) (A.chartAct g t s I y.val)).1 ≤ E.strataAct g s'
      rw [A.chartAct_level]
      exact E.strataAct_mono g y.property
    have key := chartAct_restr_gen A g t s' s h.1 (E.strataAct g s') (E.strataAct g s) h'.1 rfl
      rfl I (I.image (A.lift g t s)) HEq.rfl y.val y.property (A.chartAct g t s I y.val) HEq.rfl
      hlev'
    have e : (Lt.chi z0).val = A.identification.restr (E.gen.triple g t) (E.strataAct g s')
        (E.strataAct g s) h'.1 (I.image (A.lift g t s)) ⟨A.chartAct g t s I y.val, hlev'⟩ := by
      apply eq_of_heq
      refine (hchit z0).trans ?_
      rw [hzy]
      exact key.symm
    rw [hj', e]
    refine (congrArg Subtype.val ((A.identification.restr (E.gen.triple g t) (E.strataAct g s')
      (E.strataAct g s) h'.1 (I.image (A.lift g t s))).symm_apply_apply
        ⟨A.chartAct g t s I y.val, hlev'⟩)).trans ?_
    rw [eq_of_heq (hchis (j z0).val), hj, hy]
  have hsqj : ∀ z0, j' (Lt.chi z0) = Ls.beta (j z0) := fun z0 =>
    Subtype.ext (by
      rw [Ls.beta_val]
      exact Subtype.ext (hsqv z0))
  have hdeg : GA.regDim (A.atlas t s').atlas (I.image (restrIdx A.index h.1)) =
      GA.regDim (A.atlas t s).atlas I - 1 := by
    have r1 := ResolutionPullback.Orient.regDim_int (A.atlas t s').atlas
      (I.image (restrIdx A.index h.1)) y1
    have r2 := ResolutionPullback.Orient.regDim_int (A.atlas t s).atlas I (j y1).val
    have hcod : s'.codim = s.codim + 1 := h.2.2
    have r3 : cornerDim E.toFlowCategoryDiagram t s' =
        cornerDim E.toFlowCategoryDiagram t s - 1 := by
      unfold cornerDim
      rw [hcod]
      push_cast
      ring
    omega
  obtain ⟨u'', hu''⟩ : ∃ u'' : (c.O t s).fiber ⟨z, hz.trans h.1⟩,
      c.boundaryIso (E.gen.triple g t) _ _ h' z' hz' (F3 u'') =
        F2 (c.boundaryIso t s s' h z hz u) :=
    ⟨F3.symm ((c.boundaryIso (E.gen.triple g t) _ _ h' z' hz').symm
      (F2 (c.boundaryIso t s s' h z hz u))), by
      rw [F3.apply_symm_apply, LinearEquiv.apply_symm_apply]⟩
  suffices e : u'' = u by rw [← hu'', e]
  have key : ∀ w, c.isOrientation t s I ⟨z, hz.trans h.1⟩ (j y1).val foot2 u'' w =
      c.isOrientation t s I ⟨z, hz.trans h.1⟩ (j y1).val foot2 u w := by
    intro w
    have H1 := hP.boundary_value t s s' h z hz I y1 foot1 j jinj hj foot2 ⟨φ, φ.continuous⟩
      ⟨φ.injective, hφ0, fun e a => hφ e a ⟨_, Finset.mem_image_of_mem _ a.2⟩ rfl⟩ u w (ψ w)
      (hψ w)
    obtain ⟨hft, hlt⟩ := hlinet y1 foot1
    obtain ⟨hfs, hls⟩ := hlines (j y1).val foot2
    have hpt : (j' (Lt.chi y1)).val = Ls.chi (j y1).val := Subtype.ext (hsqv y1)
    have foot2' : GA.Foot (A.atlas (E.gen.triple g t) (E.strataAct g s)).atlas.transitions ∅
        (I.image (A.lift g t s)) (j' (Lt.chi y1)).val.val
        ((A.atlas (E.gen.triple g t) (E.strataAct g s)).atlas.base ⟨z', hz'.trans h'.1⟩) := by
      rw [hpt]
      exact hfs
    have H2 := hP.boundary_value (E.gen.triple g t) _ _ h' z' hz' (I.image (A.lift g t s))
      (Lt.chi y1) hft j' jinj' hj' foot2' ⟨φ', φ'.continuous⟩
      ⟨φ'.injective, hφ'0, fun e a => hφ' e a ⟨_, Finset.mem_image_of_mem _ a.2⟩ rfl⟩ (F3 u'')
      (ψs w) (ψ' (ψs w)) (hψ' (ψs w))
    rw [hu'', ← hψsq w, ← hlt (c.boundaryIso t s s' h z hz u) (ψ w)] at H2
    have H3 := ResolutionPullback.Orient.germBoundary_transport Lt Ls j j' hsqj hdeg y1
      (c.isOrientation t s' (I.image (restrIdx A.index h.1)) ⟨z, hz⟩ y1 foot1
        (c.boundaryIso t s s' h z hz u) (ψ w))
      (c.isOrientation t s I ⟨z, hz.trans h.1⟩ (j y1).val foot2 u'' w) _ (by
        rw [hls u'' w]
        exact isOr_heq c (E.gen.triple g t) _ (I.image (A.lift g t s)) ⟨z', hz'.trans h'.1⟩ _ _
          hpt foot2' hfs (F3 u'') (ψs w)) H2
    exact germBoundary_unique j jinj y1 _ _ _ H3 H1
  exact (c.isOrientation t s I ⟨z, hz.trans h.1⟩ (j y1).val foot2).injective
    (DFunLike.ext _ _ key)

theorem face_comm (g : H) (t X : FlowTriple P) (d : FaceDatum t X)
    (d' : FaceDatum (E.gen.triple g t) (E.gen.triple g X)) (hk : d'.k.val = d.k.val)
    (S : E.X.Strata X) (x : CornerSpace E.toFlowCategoryDiagram X S)
    (x' : CornerSpace E.toFlowCategoryDiagram (E.gen.triple g X) (E.strataAct g S))
    (z : CornerSpace E.toFlowCategoryDiagram t (faceStratum E.X d S))
    (hz : z.val = E.X.toFModuleData.faceMap d x.val)
    (z' : CornerSpace E.toFlowCategoryDiagram (E.gen.triple g t)
      (faceStratum E.X d' (E.strataAct g S)))
    (hz' : z'.val = E.X.toFModuleData.faceMap d' x'.val)
    (F1 : (c.O X S).fiber x ≃+ (c.O (E.gen.triple g X) (E.strataAct g S)).fiber x')
    (hF1 : IsActed A c g X S (E.strataAct g S) x x' F1)
    (F2 : (c.O t (faceStratum E.X d S)).fiber z ≃+
      (c.O (E.gen.triple g t) (faceStratum E.X d' (E.strataAct g S))).fiber z')
    (hF2 : IsActed A c g t (faceStratum E.X d S) (faceStratum E.X d' (E.strataAct g S)) z z' F2)
    (G : (c.O X S).fiber x → (c.O t (faceStratum E.X d S)).fiber z)
    (hG : FaceValue c A.identification d S x z G)
    (G' : (c.O (E.gen.triple g X) (E.strataAct g S)).fiber x' →
      (c.O (E.gen.triple g t) (faceStratum E.X d' (E.strataAct g S))).fiber z')
    (hG' : FaceValue c A.identification d' (E.strataAct g S) x' z' G')
    (v : (c.O X S).fiber x) : F2 (G v) = G' (F1 v) := by
  have hR2 : faceStratum E.X d' (E.strataAct g S) = E.strataAct g (faceStratum E.X d S) :=
    (translate_faceStratum (act := fun z p => E.gen.act z g p) d d' hk
      (fun s => E.strataAct g s) (fun s => E.strataAct g s)
      (fun s => A.strataAct_translate g X s) (fun s => A.strataAct_translate g t s) S).symm
  obtain ⟨I, y, hy, hf⟩ := (A.atlas X S).atlas.covering x
  let y1 : (A.atlas X S).atlas.Regular I := ⟨y, hy⟩
  have hrF := A.identification.face_isRestriction d S
  have hrF' := A.identification.face_isRestriction d' (E.strataAct g S)
  obtain ⟨φf, hφf0, hdimf, hφf⟩ := exists_obsIso (A.atlas X S).atlas.lab
    (A.atlas t (faceStratum E.X d S)).atlas.lab (faceIdx A.index d S) hrF.1 hrF.2.1 I
  obtain ⟨ψf, hψf⟩ := exists_obsLine _ _ I (I.image (faceIdx A.index d S)) φf hφf0 hdimf
  obtain ⟨f, finj, hfv⟩ := exists_regMap (A.atlas X S).atlas
    (A.atlas t (faceStratum E.X d S)).atlas hrF I
  have foot2 : GA.Foot (A.atlas t (faceStratum E.X d S)).atlas.transitions ∅
      (I.image (faceIdx A.index d S)) (f y1).val
      ((A.atlas t (faceStratum E.X d S)).atlas.base z) := by
    rw [hfv]
    exact foot_restrict hrF I y1.val x z hz hf
  have hJ' : HEq ((I.image (A.lift g X S)).image (faceIdx A.index d' (E.strataAct g S)))
      ((I.image (faceIdx A.index d S)).image (A.lift g t (faceStratum E.X d S))) := by
    rw [Finset.image_image, Finset.image_image]
    exact image_heq hR2 I _ _ (fun a => (lift_faceIdx A g t X d d' hk S a).1.symm)
      (fun a => (lift_faceIdx A g t X d d' hk S a).2.symm)
  obtain ⟨L1, φ1, ψ1, hchi1, hφ10, hφ1, hpush1, hline1⟩ := hF1 I _ HEq.rfl
  obtain ⟨L2, φ2, ψ2, hchi2, hφ20, hφ2, hpush2, hline2⟩ :=
    hF2 (I.image (faceIdx A.index d S)) _ hJ'
  obtain ⟨φf', hφf'0, hdimf', hφf'⟩ := exists_obsIso
    (A.atlas (E.gen.triple g X) (E.strataAct g S)).atlas.lab
    (A.atlas (E.gen.triple g t) (faceStratum E.X d' (E.strataAct g S))).atlas.lab
    (faceIdx A.index d' (E.strataAct g S)) hrF'.1 hrF'.2.1 (I.image (A.lift g X S))
  obtain ⟨ψf', hψf'⟩ := exists_obsLine _ _ (I.image (A.lift g X S))
    ((I.image (A.lift g X S)).image (faceIdx A.index d' (E.strataAct g S))) φf' hφf'0 hdimf'
  obtain ⟨f', finj', hfv'⟩ := exists_regMap
    (A.atlas (E.gen.triple g X) (E.strataAct g S)).atlas
    (A.atlas (E.gen.triple g t) (faceStratum E.X d' (E.strataAct g S))).atlas hrF'
    (I.image (A.lift g X S))
  have hdim1 : GA.dimE (A.atlas (E.gen.triple g X) (E.strataAct g S)).atlas.lab
      (I.image (A.lift g X S)) = GA.dimE (A.atlas X S).atlas.lab I :=
    ResolutionPullback.Orient.dimE_image _ _ (A.lift g X S)
      (A.chartAct_isRestriction g X S).1 (A.chartAct_isRestriction g X S).2.1 I
  have hsq : ∀ e, φ2 (φf e) = φf' (φ1 e) := by
    intro e
    funext b
    obtain ⟨a', ha', hab⟩ := Finset.mem_image.1 b.2
    obtain ⟨a, ha, haa⟩ := Finset.mem_image.1 ha'
    have hbJ : faceIdx A.index d S a ∈ I.image (faceIdx A.index d S) :=
      Finset.mem_image_of_mem _ ha
    have e1 : HEq (φ2 (φf e) b) (e ⟨a, ha⟩) :=
      (hφ2 (φf e) ⟨_, hbJ⟩ b (by
        rw [← hab, ← haa]
        exact cornerIndex_heq hR2 _ _ (lift_faceIdx A g t X d d' hk S a).1.symm
          (lift_faceIdx A g t X d d' hk S a).2.symm)).trans (hφf e ⟨a, ha⟩ ⟨_, hbJ⟩ rfl)
    have haI' : A.lift g X S a ∈ I.image (A.lift g X S) := Finset.mem_image_of_mem _ ha
    have e2 : HEq (φf' (φ1 e) b) (e ⟨a, ha⟩) :=
      (hφf' (φ1 e) ⟨_, haI'⟩ b (by rw [← hab, ← haa])).trans
        (hφ1 e ⟨a, ha⟩ ⟨_, haI'⟩ HEq.rfl)
    exact eq_of_heq (e1.trans e2.symm)
  have hψsq : ∀ w, ψ2 (ψf w) = ψf' (ψ1 w) := fun w =>
    pushes_square ⟨φf, φf.continuous⟩ ⟨φ2, φ2.continuous⟩ ⟨φ1, φ1.continuous⟩
      ⟨φf', φf'.continuous⟩ hsq φf.injective φ2.injective φ1.injective φf'.injective 0 0 0 0 hφf0
      hφ20 hφ10 hφf'0 hdimf hdim1 (hdimf'.trans hdim1) w (ψf w) (ψ1 w) _ _ (hψf w)
      (hpush2 (ψf w)) (hpush1 w) (hψf' (ψ1 w))
  have sq : ∀ z0, f' (L1.chi z0) = L2.chi (f z0) := by
    intro z0
    apply Subtype.ext
    rw [hfv']
    apply eq_of_heq
    rw [eq_of_heq (hchi1 z0)]
    refine (A.chartAct_face g t X d d' hk S I z0.val).symm.trans ?_
    rw [← hfv z0]
    exact (hchi2 (f z0)).symm
  have hdeg : GA.regDim (A.atlas X S).atlas I =
      GA.regDim (A.atlas t (faceStratum E.X d S)).atlas (I.image (faceIdx A.index d S)) := by
    have r1 := ResolutionPullback.Orient.regDim_int (A.atlas X S).atlas I y1
    have r2 := ResolutionPullback.Orient.regDim_int (A.atlas t (faceStratum E.X d S)).atlas
      (I.image (faceIdx A.index d S)) (f y1)
    have r3 : cornerDim E.toFlowCategoryDiagram t (faceStratum E.X d S) =
        cornerDim E.toFlowCategoryDiagram X S := by
      have hc : (faceStratum E.X d S).codim = S.codim + 1 :=
        codim_face' (D := E.toFlowCategoryDiagram) d S
      unfold cornerDim
      rw [vdim_face' d, hc]
      push_cast
      ring
    omega
  have hdense : ∀ N ∈ nhds y1, ∃ y₁ ∈ N, y₁.val ∉ (A.atlas X S).atlas.charts.bd I ∧
      (f y₁).val ∉ (A.atlas t (faceStratum E.X d S)).atlas.charts.bd
        (I.image (faceIdx A.index d S)) := by
    intro N hN
    obtain ⟨w, hw, hwb⟩ := interior_dense (A.atlas X S).atlas I y1 N hN
    refine ⟨w, hw, hwb, fun h => hwb ?_⟩
    rw [hfv] at h
    exact (hrF.2.2.2.2.2.2.1 I w.val).2 h
  obtain ⟨u, hu⟩ : ∃ u : (c.O t (faceStratum E.X d S)).fiber z, F2 u = G' (F1 v) :=
    ⟨F2.symm (G' (F1 v)), F2.apply_symm_apply _⟩
  have key : ∀ w, c.isOrientation t _ (I.image (faceIdx A.index d S)) z (f y1) foot2 u (ψf w) =
      c.isOrientation t _ (I.image (faceIdx A.index d S)) z (f y1) foot2 (G v) (ψf w) := by
    intro w
    have H1 := hG I y1 hf f finj hfv foot2 ⟨φf, φf.continuous⟩
      ⟨φf.injective, hφf0, fun e a => hφf e a ⟨_, Finset.mem_image_of_mem _ a.2⟩ rfl⟩ v w (ψf w)
      (hψf w)
    obtain ⟨hf1, hl1⟩ := hline1 y1 hf
    have foot2' : GA.Foot (A.atlas (E.gen.triple g t)
        (faceStratum E.X d' (E.strataAct g S))).atlas.transitions ∅
        ((I.image (A.lift g X S)).image (faceIdx A.index d' (E.strataAct g S)))
        (f' (L1.chi y1)).val
        ((A.atlas (E.gen.triple g t) (faceStratum E.X d' (E.strataAct g S))).atlas.base z') := by
      rw [hfv']
      exact foot_restrict hrF' (I.image (A.lift g X S)) (L1.chi y1).val x' z' hz' hf1
    have H2 := hG' (I.image (A.lift g X S)) (L1.chi y1) hf1 f' finj' hfv' foot2'
      ⟨φf', φf'.continuous⟩
      ⟨φf'.injective, hφf'0, fun e a => hφf' e a ⟨_, Finset.mem_image_of_mem _ a.2⟩ rfl⟩
      (F1 v) (ψ1 w) (ψf' (ψ1 w)) (hψf' (ψ1 w))
    rw [← hl1 v w] at H2
    obtain ⟨hf2, hl2⟩ := hline2 (f y1) foot2
    have H3 := ResolutionPullback.Orient.germPush_transport L1 L2 f f' sq hdeg y1
      (c.isOrientation X S I x y1 hf v w)
      (c.isOrientation t _ (I.image (faceIdx A.index d S)) z (f y1) foot2 u (ψf w)) _ (by
        rw [hl2 u (ψf w), hu, hψsq w]
        exact isOr_heq c (E.gen.triple g t) _
          ((I.image (A.lift g X S)).image (faceIdx A.index d' (E.strataAct g S))) z' _ _
          (sq y1) foot2' hf2 (G' (F1 v)) (ψf' (ψ1 w))) H2
    exact germPush_unique f finj y1 hdense _ _ _ H3 H1
  have e : u = G v :=
    (c.isOrientation t _ (I.image (faceIdx A.index d S)) z (f y1) foot2).injective
      (DFunLike.ext _ _ fun w' => by
        obtain ⟨w, rfl⟩ := ψf.surjective w'
        exact key w)
  rw [← e, hu]

theorem exists_obsProd {κ₁ κ₂ μ : Type} [DecidableEq κ₁] [DecidableEq κ₂] [DecidableEq μ]
    (L : GA.Labels.{0, 0} κ₁) (L' : GA.Labels.{0, 0} κ₂) (M : GA.Labels.{0, 0} μ)
    (r : κ₁ ⊕ κ₂ → μ) (hr : Function.Injective r)
    (h1 : ∀ a, labelAt M (r (Sum.inl a)) = labelAt L a)
    (h2 : ∀ b, labelAt M (r (Sum.inr b)) = labelAt L' b) (I : Finset κ₁) (J : Finset κ₂) :
    ∃ φ : GA.E L I × GA.E L' J ≃ₜ GA.E M ((I.disjSum J).image r), φ (0, 0) = 0 ∧
      GA.dimE M ((I.disjSum J).image r) = GA.dimE L I + GA.dimE L' J ∧
      (∀ p (a : ↥I) (b : ↥((I.disjSum J).image r)), b.1 = r (Sum.inl a.1) →
        HEq (φ p b) (p.1 a)) ∧
      (∀ p (a : ↥J) (b : ↥((I.disjSum J).image r)), b.1 = r (Sum.inr a.1) →
        HEq (φ p b) (p.2 a)) := by
  have εL : ∀ a : κ₁, ∃ e : L.E a ≃L[ℝ] M.E (r (Sum.inl a)), ∀ v, HEq (e v) v := by
    intro a
    obtain ⟨_, e, _, he, _⟩ :=
      TransportOrient.label_transport (labelAt L a) (labelAt M (r (Sum.inl a))) (h1 a).symm
    exact ⟨e, he⟩
  have εR : ∀ a : κ₂, ∃ e : L'.E a ≃L[ℝ] M.E (r (Sum.inr a)), ∀ v, HEq (e v) v := by
    intro a
    obtain ⟨_, e, _, he, _⟩ :=
      TransportOrient.label_transport (labelAt L' a) (labelAt M (r (Sum.inr a))) (h2 a).symm
    exact ⟨e, he⟩
  choose εL hεL using εL
  choose εR hεR using εR
  have hmemL : ∀ a : ↥I, r (Sum.inl a.1) ∈ (I.disjSum J).image r := fun a =>
    Finset.mem_image_of_mem r (Finset.inl_mem_disjSum.2 a.2)
  have hmemR : ∀ a : ↥J, r (Sum.inr a.1) ∈ (I.disjSum J).image r := fun a =>
    Finset.mem_image_of_mem r (Finset.inr_mem_disjSum.2 a.2)
  let f : ↥I ⊕ ↥J → ↥((I.disjSum J).image r) :=
    Sum.elim (fun a => ⟨_, hmemL a⟩) (fun a => ⟨_, hmemR a⟩)
  have finj : Function.Injective f := by
    rintro (a | a) (b | b) hab
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective (hr (congrArg Subtype.val hab))))
    · exact absurd (hr (congrArg Subtype.val hab)) Sum.inl_ne_inr
    · exact absurd (hr (congrArg Subtype.val hab)) Sum.inr_ne_inl
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr_injective (hr (congrArg Subtype.val hab))))
  have fsurj : Function.Surjective f := by
    intro b
    obtain ⟨s, hs, hsb⟩ := Finset.mem_image.1 b.2
    rcases s with a | a
    · exact ⟨Sum.inl ⟨a, Finset.inl_mem_disjSum.1 hs⟩, Subtype.ext hsb⟩
    · exact ⟨Sum.inr ⟨a, Finset.inr_mem_disjSum.1 hs⟩, Subtype.ext hsb⟩
  let e : ↥I ⊕ ↥J ≃ ↥((I.disjSum J).image r) := Equiv.ofBijective f ⟨finj, fsurj⟩
  let χf : GA.E L I × GA.E L' J → ∀ s : ↥I ⊕ ↥J, M.E (e s).1 := fun p s =>
    match s with
    | Sum.inl a => εL a.1 (p.1 a)
    | Sum.inr a => εR a.1 (p.2 a)
  let χg : (∀ s : ↥I ⊕ ↥J, M.E (e s).1) → GA.E L I × GA.E L' J := fun w =>
    (fun a => (εL a.1).symm (w (Sum.inl a)), fun a => (εR a.1).symm (w (Sum.inr a)))
  let χ : GA.E L I × GA.E L' J ≃ₜ ∀ s : ↥I ⊕ ↥J, M.E (e s).1 :=
    { toFun := χf
      invFun := χg
      left_inv := fun p => by
        refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
        · exact (εL a.1).symm_apply_apply _
        · exact (εR a.1).symm_apply_apply _
      right_inv := fun w => by
        funext s
        rcases s with a | a
        · exact (εL a.1).apply_symm_apply _
        · exact (εR a.1).apply_symm_apply _
      continuous_toFun := by
        refine continuous_pi fun s => ?_
        rcases s with a | a
        · exact (εL a.1).continuous.comp ((continuous_apply a).comp continuous_fst)
        · exact (εR a.1).continuous.comp ((continuous_apply a).comp continuous_snd)
      continuous_invFun :=
        (continuous_pi fun a => (εL a.1).symm.continuous.comp
          (continuous_apply (π := fun s : ↥I ⊕ ↥J => M.E (e s).1) (Sum.inl a))).prod_mk
          (continuous_pi fun a => (εR a.1).symm.continuous.comp
            (continuous_apply (π := fun s : ↥I ⊕ ↥J => M.E (e s).1) (Sum.inr a))) }
  let φ := χ.trans (Homeomorph.piCongrLeft (Y := fun b : ↥((I.disjSum J).image r) => M.E b.1) e)
  have happ : ∀ p s, φ p (e s) = χf p s := fun p s =>
    Equiv.piCongrLeft_apply_apply (fun b : ↥((I.disjSum J).image r) => M.E b.1) e (χf p) s
  refine ⟨φ, ?_, ResolutionPullback.Orient.dimE_prod L L' M r hr h1 h2 I J, ?_, ?_⟩
  · funext b
    obtain ⟨s, rfl⟩ := e.surjective b
    rw [happ]
    rcases s with a | a
    · exact map_zero (εL a.1)
    · exact map_zero (εR a.1)
  · intro p a b hb
    obtain rfl : b = e (Sum.inl a) := Subtype.ext hb
    exact (heq_of_eq (happ p (Sum.inl a))).trans (hεL a.1 (p.1 a))
  · intro p a b hb
    obtain rfl : b = e (Sum.inr a) := Subtype.ext hb
    exact (heq_of_eq (happ p (Sum.inr a))).trans (hεR a.1 (p.2 a))

theorem exists_regMapProd {X₁ X₂ Y κ₁ κ₂ μ : Type} [TopologicalSpace X₁] [CompactSpace X₁]
    [T2Space X₁] [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [DecidableEq κ₁] [DecidableEq κ₂] [DecidableEq μ]
    {d₁ d₂ d₃ : ℤ} (A₁ : GA.Atlas X₁ κ₁ d₁) (A₂ : GA.Atlas X₂ κ₂ d₂) (B : GA.Atlas Y μ d₃)
    {r : κ₁ ⊕ κ₂ → μ} {R : X₁ × X₂ → Y → Prop}
    {h : ∀ (I : Finset κ₁) (J : Finset κ₂),
      A₁.charts.space I × A₂.charts.space J ≃ₜ B.charts.space ((I.disjSum J).image r)}
    (hr : IsRestrictionOfProd A₁.toPre A₂.toPre B.toPre r R h) (I : Finset κ₁)
    (J : Finset κ₂) :
    ∃ f : C(A₁.Regular I × A₂.Regular J, B.Regular ((I.disjSum J).image r)),
      Function.Injective f ∧ ∀ p, (f p).val = h I J (p.1.val, p.2.val) := by
  refine ⟨⟨fun p => ⟨h I J (p.1.val, p.2.val),
      (hr.2.2.2.2.2.2.2.1 I J (p.1.val, p.2.val)).1 ⟨p.1.property, p.2.property⟩⟩,
    ((h I J).continuous.comp ((continuous_subtype_val.comp continuous_fst).prod_mk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩, ?_, fun p => rfl⟩
  intro a b hab
  have e := (h I J).injective (congrArg Subtype.val hab)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))

theorem cross_push (l : HA.RelativeShuffleLeibniz ℤ) {U V U' V' : Type} [TopologicalSpace U]
    [TopologicalSpace V] [TopologicalSpace U'] [TopologicalSpace V'] (e1 : U ≃ₜ U')
    (e2 : V ≃ₜ V') (x : U) (y : V) (x' : U') (y' : V') (hx : e1 x = x') (hy : e2 y = y')
    {p q p' q' : ℕ} (hp : p' = p) (hq : q' = q) (a : HA.pointH ℤ x p) (b : HA.pointH ℤ y q)
    (a' : HA.pointH ℤ x' p') (b' : HA.pointH ℤ y' q')
    (ha : PushesTo (⟨e1, e1.continuous⟩ : C(_, _)) x x' a a')
    (hb : PushesTo (⟨e2, e2.continuous⟩ : C(_, _)) y y' b b') :
    PushesTo (⟨e1.prodCongr e2, (e1.prodCongr e2).continuous⟩ : C(_, _)) (x, y) (x', y')
      (HA.pointCrossBilinear ℤ l x y p q a b) (HA.pointCrossBilinear ℤ l x' y' p' q' a' b') := by
  subst hx hy
  intro _
  have h1 := ha fun w hw h => hw (e1.injective h)
  have h2 := hb fun w hw h => hw (e2.injective h)
  exact (ResolutionPullback.Orient.cross_transport l e1 e2 x y hp hq a b a' b' h1.symm
    h2.symm).symm

theorem prod_comm (l : HA.RelativeShuffleLeibniz ℤ) (g : H) (t X Y : FlowTriple P)
    (d : ProdDatum t X Y)
    (d' : ProdDatum (E.gen.triple g t) (E.gen.triple g X) (E.gen.triple g Y))
    (hk : d'.k.val = d.k.val) (hq : HEq d'.q (E.gen.act _ g d.q))
    (SX : E.X.Strata X) (SY : E.X.Strata Y)
    (x : CornerSpace E.toFlowCategoryDiagram X SX) (y : CornerSpace E.toFlowCategoryDiagram Y SY)
    (x' : CornerSpace E.toFlowCategoryDiagram (E.gen.triple g X) (E.strataAct g SX))
    (y' : CornerSpace E.toFlowCategoryDiagram (E.gen.triple g Y) (E.strataAct g SY))
    (z : CornerSpace E.toFlowCategoryDiagram t (prodStratum E.X d SX SY))
    (hz : z.val = E.X.toFModuleData.prodMap d
      ((TopCat.tensorHomeo (E.X.obj X) (E.X.obj Y)).symm (x.val, y.val)))
    (z' : CornerSpace E.toFlowCategoryDiagram (E.gen.triple g t)
      (prodStratum E.X d' (E.strataAct g SX) (E.strataAct g SY)))
    (hz' : z'.val = E.X.toFModuleData.prodMap d'
      ((TopCat.tensorHomeo (E.X.obj (E.gen.triple g X)) (E.X.obj (E.gen.triple g Y))).symm
        (x'.val, y'.val)))
    (F1X : (c.O X SX).fiber x ≃+ (c.O (E.gen.triple g X) (E.strataAct g SX)).fiber x')
    (hF1X : IsActed A c g X SX (E.strataAct g SX) x x' F1X)
    (F1Y : (c.O Y SY).fiber y ≃+ (c.O (E.gen.triple g Y) (E.strataAct g SY)).fiber y')
    (hF1Y : IsActed A c g Y SY (E.strataAct g SY) y y' F1Y)
    (F2 : (c.O t (prodStratum E.X d SX SY)).fiber z ≃+
      (c.O (E.gen.triple g t)
        (prodStratum E.X d' (E.strataAct g SX) (E.strataAct g SY))).fiber z')
    (hF2 : IsActed A c g t (prodStratum E.X d SX SY)
      (prodStratum E.X d' (E.strataAct g SX) (E.strataAct g SY)) z z' F2)
    (G : (c.O X SX).fiber x → (c.O Y SY).fiber y → (c.O t (prodStratum E.X d SX SY)).fiber z)
    (hG : ProdValue c A.identification l d SX SY x y z G)
    (G' : (c.O (E.gen.triple g X) (E.strataAct g SX)).fiber x' →
      (c.O (E.gen.triple g Y) (E.strataAct g SY)).fiber y' →
      (c.O (E.gen.triple g t)
        (prodStratum E.X d' (E.strataAct g SX) (E.strataAct g SY))).fiber z')
    (hG' : ProdValue c A.identification l d' (E.strataAct g SX) (E.strataAct g SY) x' y' z' G')
    (v : (c.O X SX).fiber x) (v' : (c.O Y SY).fiber y) :
    F2 (G v v') = G' (F1X v) (F1Y v') := by
  have hR2 : prodStratum E.X d' (E.strataAct g SX) (E.strataAct g SY) =
      E.strataAct g (prodStratum E.X d SX SY) :=
    (translate_prodStratum (act := fun z p => E.gen.act z g p) d d' hk
      (fun s => E.strataAct g s) (fun s => E.strataAct g s) (fun s => E.strataAct g s)
      (fun s => A.strataAct_translate g X s) (fun s => A.strataAct_translate g Y s)
      (fun s => A.strataAct_translate g t s) SX SY).symm
  obtain ⟨I, u0, hu0, hf⟩ := (A.atlas X SX).atlas.covering x
  obtain ⟨J, u0', hu0', hf'⟩ := (A.atlas Y SY).atlas.covering y
  let u : (A.atlas X SX).atlas.Regular I := ⟨u0, hu0⟩
  let u' : (A.atlas Y SY).atlas.Regular J := ⟨u0', hu0'⟩
  have hrP := A.identification.prod_isRestrictionOfProd d SX SY
  have hrP' := A.identification.prod_isRestrictionOfProd d' (E.strataAct g SX)
    (E.strataAct g SY)
  obtain ⟨φp, hφp0, hdimp, hφpL, hφpR⟩ := exists_obsProd (A.atlas X SX).atlas.lab
    (A.atlas Y SY).atlas.lab (A.atlas t (prodStratum E.X d SX SY)).atlas.lab
    (prodIdx A.index d SX SY) hrP.1 hrP.2.1 hrP.2.2.1 I J
  obtain ⟨f, finj, hfv⟩ := exists_regMapProd (A.atlas X SX).atlas (A.atlas Y SY).atlas
    (A.atlas t (prodStratum E.X d SX SY)).atlas hrP I J
  have foot3 : GA.Foot (A.atlas t (prodStratum E.X d SX SY)).atlas.transitions ∅
      ((I.disjSum J).image (prodIdx A.index d SX SY)) (f (u, u')).val
      ((A.atlas t (prodStratum E.X d SX SY)).atlas.base z) := by
    rw [hfv]
    exact foot_empty _ _ _ ((Finset.disjSum ∅ ∅).image (prodIdx A.index d SX SY)) (by simp) _ _
      (hrP.2.2.2.2.2.2.2.2.2.2.2.2 (x, y) z hz)
      ((hrP.2.2.2.2.2.2.2.2.2.1 ∅ I ∅ J (u.val, u'.val)
        ((A.atlas X SX).atlas.base x, (A.atlas Y SY).atlas.base y)).1 ⟨hf, hf'⟩)
  have hK' : HEq (((I.image (A.lift g X SX)).disjSum (J.image (A.lift g Y SY))).image
        (prodIdx A.index d' (E.strataAct g SX) (E.strataAct g SY)))
      (((I.disjSum J).image (prodIdx A.index d SX SY)).image
        (A.lift g t (prodStratum E.X d SX SY))) := by
    rw [disjSum_image_map, Finset.image_image, Finset.image_image]
    exact image_heq hR2 (I.disjSum J) _ _
      (fun s => (lift_prodIdx A g t X Y d d' hk SX SY s).1.symm)
      (fun s => (lift_prodIdx A g t X Y d d' hk SX SY s).2.symm)
  obtain ⟨L1, φ1, ψ1, hchi1, hφ10, hφ1, hpush1, hline1⟩ := hF1X I _ HEq.rfl
  obtain ⟨L1', φ1', ψ1', hchi1', hφ10', hφ1', hpush1', hline1'⟩ := hF1Y J _ HEq.rfl
  obtain ⟨L2, φ2, ψ2, hchi2, hφ20, hφ2, hpush2, hline2⟩ :=
    hF2 ((I.disjSum J).image (prodIdx A.index d SX SY)) _ hK'
  obtain ⟨φp', hφp'0, hdimp', hφp'L, hφp'R⟩ := exists_obsProd
    (A.atlas (E.gen.triple g X) (E.strataAct g SX)).atlas.lab
    (A.atlas (E.gen.triple g Y) (E.strataAct g SY)).atlas.lab
    (A.atlas (E.gen.triple g t)
      (prodStratum E.X d' (E.strataAct g SX) (E.strataAct g SY))).atlas.lab
    (prodIdx A.index d' (E.strataAct g SX) (E.strataAct g SY)) hrP'.1 hrP'.2.1 hrP'.2.2.1
    (I.image (A.lift g X SX)) (J.image (A.lift g Y SY))
  obtain ⟨f', finj', hfv'⟩ := exists_regMapProd
    (A.atlas (E.gen.triple g X) (E.strataAct g SX)).atlas
    (A.atlas (E.gen.triple g Y) (E.strataAct g SY)).atlas
    (A.atlas (E.gen.triple g t)
      (prodStratum E.X d' (E.strataAct g SX) (E.strataAct g SY))).atlas hrP'
    (I.image (A.lift g X SX)) (J.image (A.lift g Y SY))
  have hdimI : GA.dimE (A.atlas (E.gen.triple g X) (E.strataAct g SX)).atlas.lab
      (I.image (A.lift g X SX)) = GA.dimE (A.atlas X SX).atlas.lab I :=
    ResolutionPullback.Orient.dimE_image _ _ (A.lift g X SX)
      (A.chartAct_isRestriction g X SX).1 (A.chartAct_isRestriction g X SX).2.1 I
  have hdimJ : GA.dimE (A.atlas (E.gen.triple g Y) (E.strataAct g SY)).atlas.lab
      (J.image (A.lift g Y SY)) = GA.dimE (A.atlas Y SY).atlas.lab J :=
    ResolutionPullback.Orient.dimE_image _ _ (A.lift g Y SY)
      (A.chartAct_isRestriction g Y SY).1 (A.chartAct_isRestriction g Y SY).2.1 J
  have hsq : ∀ p, φ2 (φp p) = φp' (φ1 p.1, φ1' p.2) := by
    intro p
    funext b
    obtain ⟨s', hs', hsb⟩ := Finset.mem_image.1 b.2
    rcases s' with a' | a'
    · obtain ⟨a, ha, haa⟩ := Finset.mem_image.1 (Finset.inl_mem_disjSum.1 hs')
      have hbK : prodIdx A.index d SX SY (Sum.inl a) ∈
          (I.disjSum J).image (prodIdx A.index d SX SY) :=
        Finset.mem_image_of_mem _ (Finset.inl_mem_disjSum.2 ha)
      have e1 : HEq (φ2 (φp p) b) (p.1 ⟨a, ha⟩) :=
        (hφ2 (φp p) ⟨_, hbK⟩ b (by
          rw [← hsb, ← haa]
          exact cornerIndex_heq hR2 _ _
            (lift_prodIdx A g t X Y d d' hk SX SY (Sum.inl a)).1.symm
            (lift_prodIdx A g t X Y d d' hk SX SY (Sum.inl a)).2.symm)).trans
          (hφpL p ⟨a, ha⟩ ⟨_, hbK⟩ rfl)
      have haI' : A.lift g X SX a ∈ I.image (A.lift g X SX) := Finset.mem_image_of_mem _ ha
      have e2 : HEq (φp' (φ1 p.1, φ1' p.2) b) (p.1 ⟨a, ha⟩) :=
        (hφp'L (φ1 p.1, φ1' p.2) ⟨_, haI'⟩ b (by rw [← hsb, ← haa])).trans
          (hφ1 p.1 ⟨a, ha⟩ ⟨_, haI'⟩ HEq.rfl)
      exact eq_of_heq (e1.trans e2.symm)
    · obtain ⟨a, ha, haa⟩ := Finset.mem_image.1 (Finset.inr_mem_disjSum.1 hs')
      have hbK : prodIdx A.index d SX SY (Sum.inr a) ∈
          (I.disjSum J).image (prodIdx A.index d SX SY) :=
        Finset.mem_image_of_mem _ (Finset.inr_mem_disjSum.2 ha)
      have e1 : HEq (φ2 (φp p) b) (p.2 ⟨a, ha⟩) :=
        (hφ2 (φp p) ⟨_, hbK⟩ b (by
          rw [← hsb, ← haa]
          exact cornerIndex_heq hR2 _ _
            (lift_prodIdx A g t X Y d d' hk SX SY (Sum.inr a)).1.symm
            (lift_prodIdx A g t X Y d d' hk SX SY (Sum.inr a)).2.symm)).trans
          (hφpR p ⟨a, ha⟩ ⟨_, hbK⟩ rfl)
      have haJ' : A.lift g Y SY a ∈ J.image (A.lift g Y SY) := Finset.mem_image_of_mem _ ha
      have e2 : HEq (φp' (φ1 p.1, φ1' p.2) b) (p.2 ⟨a, ha⟩) :=
        (hφp'R (φ1 p.1, φ1' p.2) ⟨_, haJ'⟩ b (by rw [← hsb, ← haa])).trans
          (hφ1' p.2 ⟨a, ha⟩ ⟨_, haJ'⟩ HEq.rfl)
      exact eq_of_heq (e1.trans e2.symm)
  have sq : ∀ p : (A.atlas X SX).atlas.Regular I × (A.atlas Y SY).atlas.Regular J,
      f' (L1.chi p.1, L1'.chi p.2) = L2.chi (f p) := by
    intro p
    apply Subtype.ext
    rw [hfv']
    apply eq_of_heq
    rw [eq_of_heq (hchi1 p.1), eq_of_heq (hchi1' p.2)]
    refine (A.chartAct_prod g t X Y d d' hk hq SX SY I J (p.1.val, p.2.val)).symm.trans ?_
    rw [← hfv p]
    exact (hchi2 (f p)).symm
  have hdeg : GA.regDim (A.atlas X SX).atlas I + GA.regDim (A.atlas Y SY).atlas J =
      GA.regDim (A.atlas t (prodStratum E.X d SX SY)).atlas
        ((I.disjSum J).image (prodIdx A.index d SX SY)) := by
    have r1 := ResolutionPullback.Orient.regDim_int (A.atlas X SX).atlas I u
    have r2 := ResolutionPullback.Orient.regDim_int (A.atlas Y SY).atlas J u'
    have r3 := ResolutionPullback.Orient.regDim_int
      (A.atlas t (prodStratum E.X d SX SY)).atlas
      ((I.disjSum J).image (prodIdx A.index d SX SY)) (f (u, u'))
    have r4 : cornerDim E.toFlowCategoryDiagram t (prodStratum E.X d SX SY) =
        cornerDim E.toFlowCategoryDiagram X SX + cornerDim E.toFlowCategoryDiagram Y SY := by
      have hc : (prodStratum E.X d SX SY).codim = SX.codim + SY.codim + 1 :=
        codim_prod' (D := E.toFlowCategoryDiagram) d SX SY
      unfold cornerDim
      rw [vdim_prod' d, hc]
      push_cast
      ring
    omega
  have fbd : ∀ p : (A.atlas X SX).atlas.Regular I × (A.atlas Y SY).atlas.Regular J,
      p.1.val ∉ (A.atlas X SX).atlas.charts.bd I →
      p.2.val ∉ (A.atlas Y SY).atlas.charts.bd J →
      (f p).val ∉ (A.atlas t (prodStratum E.X d SX SY)).atlas.charts.bd
        ((I.disjSum J).image (prodIdx A.index d SX SY)) := by
    intro p h1 h2 h
    rw [hfv] at h
    rcases (hrP.2.2.2.2.2.2.2.2.1 I J (p.1.val, p.2.val)).2 h with h3 | h3
    · exact h1 h3
    · exact h2 h3
  obtain ⟨c1⟩ := (GA.Impl.LineRank.lineRanks _ _ _ (A.atlas X SX).atlas ℤ).1 I
  obtain ⟨c2⟩ := (GA.Impl.LineRank.lineRanks _ _ _ (A.atlas Y SY).atlas ℤ).1 J
  obtain ⟨cK⟩ := (GA.Impl.LineRank.lineRanks _ _ _
    (A.atlas t (prodStratum E.X d SX SY)).atlas ℤ).1
      ((I.disjSum J).image (prodIdx A.index d SX SY))
  obtain ⟨cL⟩ := (GA.Impl.LineRank.lineRanks _ _ _
    (A.atlas t (prodStratum E.X d SX SY)).atlas ℤ).2.1
      ((I.disjSum J).image (prodIdx A.index d SX SY)) (f (u, u'))
  set w : GA.ObsLine (A.atlas X SX).atlas.lab I ℤ := c1 1 with hw
  set w' : GA.ObsLine (A.atlas Y SY).atlas.lab J ℤ := c2 1 with hw'
  have hne := cross_ne_zero ℤ l (finrank_E (A.atlas X SX).atlas.lab I)
    (finrank_E (A.atlas Y SY).atlas.lab J) c1 c2
  obtain ⟨W, hW, hW0⟩ : ∃ W : GA.ObsLine (A.atlas t (prodStratum E.X d SX SY)).atlas.lab
      ((I.disjSum J).image (prodIdx A.index d SX SY)) ℤ,
      PushesTo (⟨φp, φp.continuous⟩ : C(_, _)) (0, 0) 0
        (HA.pointCrossBilinear ℤ l (0 : GA.E (A.atlas X SX).atlas.lab I)
          (0 : GA.E (A.atlas Y SY).atlas.lab J) (GA.dimE (A.atlas X SX).atlas.lab I)
          (GA.dimE (A.atlas Y SY).atlas.lab J) w w')
        (m := GA.dimE (A.atlas t (prodStratum E.X d SX SY)).atlas.lab
          ((I.disjSum J).image (prodIdx A.index d SX SY))) W ∧ W ≠ 0 := by
    refine ⟨TransportOrient.ptEq (R := ℤ) φp (0, 0) 0 hφp0 hdimp.symm
      (HA.pointCrossBilinear ℤ l (0 : GA.E (A.atlas X SX).atlas.lab I)
        (0 : GA.E (A.atlas Y SY).atlas.lab J) (GA.dimE (A.atlas X SX).atlas.lab I)
        (GA.dimE (A.atlas Y SY).atlas.lab J) w w'),
      fun _ => (TransportOrient.ptEq_heq (R := ℤ) φp (0, 0) 0 hφp0 hdimp.symm _).symm,
      fun h0 => hne ?_⟩
    exact (LinearEquiv.map_eq_zero_iff _).1 h0
  have hcross := cross_push l φ1 φ1' 0 0 0 0 hφ10 hφ10' hdimI hdimJ w w' (ψ1 w) (ψ1' w')
    (hpush1 w) (hpush1' w')
  obtain ⟨W', hW'⟩ : ∃ W' : GA.ObsLine (A.atlas (E.gen.triple g t)
        (prodStratum E.X d' (E.strataAct g SX) (E.strataAct g SY))).atlas.lab
      (((I.image (A.lift g X SX)).disjSum (J.image (A.lift g Y SY))).image
        (prodIdx A.index d' (E.strataAct g SX) (E.strataAct g SY))) ℤ,
      PushesTo (⟨φp', φp'.continuous⟩ : C(_, _)) (0, 0) 0
        (HA.pointCrossBilinear ℤ l
          (0 : GA.E (A.atlas (E.gen.triple g X) (E.strataAct g SX)).atlas.lab
            (I.image (A.lift g X SX)))
          (0 : GA.E (A.atlas (E.gen.triple g Y) (E.strataAct g SY)).atlas.lab
            (J.image (A.lift g Y SY))) _ _ (ψ1 w) (ψ1' w'))
        (m := GA.dimE (A.atlas (E.gen.triple g t)
          (prodStratum E.X d' (E.strataAct g SX) (E.strataAct g SY))).atlas.lab
          (((I.image (A.lift g X SX)).disjSum (J.image (A.lift g Y SY))).image
            (prodIdx A.index d' (E.strataAct g SX) (E.strataAct g SY)))) W' :=
    ⟨TransportOrient.ptEq (R := ℤ) φp' (0, 0) 0 hφp'0 hdimp'.symm _,
      fun _ => (TransportOrient.ptEq_heq (R := ℤ) φp' (0, 0) 0 hφp'0 hdimp'.symm _).symm⟩
  have h00 : (φ1.prodCongr φ1') (0, 0) = (0, 0) := Prod.ext hφ10 hφ10'
  have hsum : GA.dimE (A.atlas (E.gen.triple g X) (E.strataAct g SX)).atlas.lab
        (I.image (A.lift g X SX)) +
      GA.dimE (A.atlas (E.gen.triple g Y) (E.strataAct g SY)).atlas.lab
        (J.image (A.lift g Y SY)) =
      GA.dimE (A.atlas X SX).atlas.lab I + GA.dimE (A.atlas Y SY).atlas.lab J := by
    rw [hdimI, hdimJ]
  have hWW : ψ2 W = W' :=
    pushes_square ⟨φp, φp.continuous⟩ ⟨φ2, φ2.continuous⟩
      ⟨φ1.prodCongr φ1', (φ1.prodCongr φ1').continuous⟩ ⟨φp', φp'.continuous⟩ hsq φp.injective
      φ2.injective (φ1.prodCongr φ1').injective φp'.injective (0, 0) 0 (0, 0) 0 hφp0 hφ20 h00
      hφp'0 hdimp hsum (hdimp'.trans hsum) _ W _ _ _ hW (hpush2 W) hcross hW'
  have hsgn : paritySign ((GA.dimE (A.atlas (E.gen.triple g X) (E.strataAct g SX)).atlas.lab
        (I.image (A.lift g X SX)) : ℤ) *
        cornerDim E.toFlowCategoryDiagram (E.gen.triple g Y) (E.strataAct g SY)) =
      paritySign ((GA.dimE (A.atlas X SX).atlas.lab I : ℤ) *
        cornerDim E.toFlowCategoryDiagram Y SY) := by
    rw [hdimI, ResolutionPullback.Orient.cornerDim_act A g Y SY]
  obtain ⟨u3, hu3⟩ : ∃ u3 : (c.O t (prodStratum E.X d SX SY)).fiber z,
      F2 u3 = G' (F1X v) (F1Y v') :=
    ⟨F2.symm (G' (F1X v) (F1Y v')), F2.apply_symm_apply _⟩
  have H1 := hG I J u u' hf hf' f finj hfv foot3 ⟨φp, φp.continuous⟩
    ⟨φp.injective, hφp0,
      fun p a => hφpL p a ⟨_, Finset.mem_image_of_mem _ (Finset.inl_mem_disjSum.2 a.2)⟩ rfl,
      fun p a => hφpR p a ⟨_, Finset.mem_image_of_mem _ (Finset.inr_mem_disjSum.2 a.2)⟩ rfl⟩
    v v' w w' W hW
  obtain ⟨hf1, hl1⟩ := hline1 u hf
  obtain ⟨hf1', hl1'⟩ := hline1' u' hf'
  have foot3' : GA.Foot (A.atlas (E.gen.triple g t)
      (prodStratum E.X d' (E.strataAct g SX) (E.strataAct g SY))).atlas.transitions ∅
      (((I.image (A.lift g X SX)).disjSum (J.image (A.lift g Y SY))).image
        (prodIdx A.index d' (E.strataAct g SX) (E.strataAct g SY)))
      (f' (L1.chi u, L1'.chi u')).val
      ((A.atlas (E.gen.triple g t)
        (prodStratum E.X d' (E.strataAct g SX) (E.strataAct g SY))).atlas.base z') := by
    rw [hfv']
    exact foot_empty _ _ _ ((Finset.disjSum ∅ ∅).image
        (prodIdx A.index d' (E.strataAct g SX) (E.strataAct g SY))) (by simp) _ _
      (hrP'.2.2.2.2.2.2.2.2.2.2.2.2 (x', y') z' hz')
      ((hrP'.2.2.2.2.2.2.2.2.2.1 ∅ (I.image (A.lift g X SX)) ∅ (J.image (A.lift g Y SY))
        ((L1.chi u).val, (L1'.chi u').val)
        ((A.atlas (E.gen.triple g X) (E.strataAct g SX)).atlas.base x',
          (A.atlas (E.gen.triple g Y) (E.strataAct g SY)).atlas.base y')).1 ⟨hf1, hf1'⟩)
  have H2 := hG' (I.image (A.lift g X SX)) (J.image (A.lift g Y SY)) (L1.chi u) (L1'.chi u')
    hf1 hf1' f' finj' hfv' foot3' ⟨φp', φp'.continuous⟩
    ⟨φp'.injective, hφp'0,
      fun p a => hφp'L p a ⟨_, Finset.mem_image_of_mem _ (Finset.inl_mem_disjSum.2 a.2)⟩ rfl,
      fun p a => hφp'R p a ⟨_, Finset.mem_image_of_mem _ (Finset.inr_mem_disjSum.2 a.2)⟩ rfl⟩
    (F1X v) (F1Y v') (ψ1 w) (ψ1' w') W' hW'
  rw [← hl1 v w, ← hl1' v' w'] at H2
  obtain ⟨hf2, hl2⟩ := hline2 (f (u, u')) foot3
  have H3 := ResolutionPullback.Orient.germProd_transport L1 L1' L2 l f f' sq hdeg u u'
    (paritySign ((GA.dimE (A.atlas X SX).atlas.lab I : ℤ) *
      cornerDim E.toFlowCategoryDiagram Y SY)) _ hsgn
    (c.isOrientation X SX I x u hf v w) (c.isOrientation Y SY J y u' hf' v' w')
    (c.isOrientation t _ ((I.disjSum J).image (prodIdx A.index d SX SY)) z (f (u, u')) foot3 u3 W)
    _ (by
      rw [hl2 u3 W, hu3, hWW]
      exact isOr_heq c (E.gen.triple g t) _
        (((I.image (A.lift g X SX)).disjSum (J.image (A.lift g Y SY))).image
          (prodIdx A.index d' (E.strataAct g SX) (E.strataAct g SY))) z' _ _
        (sq (u, u')) foot3' hf2 (G' (F1X v) (F1Y v')) W') H2
  have key := germProd_unique l f finj fbd u u' _ (paritySign_mul_self _) _ _ _ _ H3 H1
  have e : u3 = G v v' :=
    (c.isOrientation t _ ((I.disjSum J).image (prodIdx A.index d SX SY)) z (f (u, u'))
      foot3).injective (DFunLike.ext _ _ fun m => by
        exact DFunLike.congr_fun (linear_ext_of_int
          cK cL
          (c.isOrientation t _
            ((I.disjSum J).image (prodIdx A.index d SX SY)) z (f (u, u')) foot3 u3)
          (c.isOrientation t _
            ((I.disjSum J).image (prodIdx A.index d SX SY)) z (f (u, u')) foot3 (G v v'))
          W hW0 key) m)
  rw [← e, hu3]

end ImplicitAtlas.Full.FA.AugmentedCoherence.OddOmega

namespace ImplicitAtlas.Full.FA.AugmentedCoherence

open OddOmega ResolutionPullback ResolutionPullback.Atlas

/-- If `H` contains an element of odd degree, every boundary term of a coherent equivariant
orientation vanishes. -/
theorem odd_omega {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    (E : EquivariantFlowCategoryDiagram Z P H) (A : EquivariantCornerAtlas E)
    (ω : CornerAtlas.EquivariantCoherentOrientation E A) (hodd : ∃ g : H, Odd (E.gen.gr g)) :
    (∀ (t : FlowTriple P) (_ : E.X.Supp t) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
      (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
      (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
      (h₁ : E.X.Supp (t.left k q hl)) (h₂ : E.X.Supp (t.right k q hr)),
      (∀ x, ω.ω (t.left k q hl) h₁ x = 0) ∨ (∀ y, ω.ω (t.right k q hr) h₂ y = 0)) ∧
    (∀ (t : FlowTriple P) (_ : E.X.Supp t) (k : Fin (t.n + 1)) (h0 : 0 < k.val)
      (hn : k.val < t.n) (h' : E.X.Supp (t.omit k h0 hn)),
      ∀ x, ω.ω (t.omit k h0 hn) h' x = 0) := by
  obtain ⟨g, hg⟩ := hodd
  have hP : ω.toCoherentOrientationCore.Pinned A.identification :=
    ω.identification_eq ▸ ω.pinned
  have hgrade : ∀ (t : FlowTriple P) (n : ℕ),
      paritySign ((n : ℤ) +
          P.grade (Z.vertex (E.gen.triple g t).σ) (E.gen.triple g t).p) =
        -paritySign ((n : ℤ) + P.grade (Z.vertex t.σ) t.p) := by
    intro t n
    have e : P.grade (Z.vertex (E.gen.triple g t).σ) (E.gen.triple g t).p =
        E.gen.gr g + P.grade (Z.vertex t.σ) t.p := E.gen.grade_act _ g t.p
    rw [e]
    exact paritySign_odd_shift _ _ _ hg
  constructor
  · intro t h k q hl hr h₁ h₂
    rw [or_iff_not_imp_left, not_forall]
    rintro ⟨x, hx⟩ y
    refine (?_ : ω.ω (t.left k q hl) h₁ x = 0 ∨ ω.ω (t.right k q hr) h₂ y = 0).resolve_left hx
    let d : ProdDatum t (t.left k q hl) (t.right k q hr) := ⟨k, q, hl, hr, rfl, rfl⟩
    obtain ⟨d', hd'k, hd'q, hd'⟩ := E.act_prod g t (t.left k q hl) (t.right k q hr) d x.val y.val
    have hk : d'.k.val = d.k.val := congrArg Fin.val hd'k
    obtain ⟨x', hx'⟩ : ∃ x' : CornerSpace E.toFlowCategoryDiagram
        (E.gen.triple g (t.left k q hl)) (E.strataAct g (FModule.Strata.top E.X _ h₁)),
        x'.val = E.act g (t.left k q hl) x.val :=
      ⟨⟨E.act g (t.left k q hl) x.val, by
        change (E.stratification _).level (E.act g (t.left k q hl) x.val) ≤ _
        rw [E.strataAct_level]; exact E.strataAct_mono g x.property⟩, rfl⟩
    obtain ⟨y', hy'⟩ : ∃ y' : CornerSpace E.toFlowCategoryDiagram
        (E.gen.triple g (t.right k q hr)) (E.strataAct g (FModule.Strata.top E.X _ h₂)),
        y'.val = E.act g (t.right k q hr) y.val :=
      ⟨⟨E.act g (t.right k q hr) y.val, by
        change (E.stratification _).level (E.act g (t.right k q hr) y.val) ≤ _
        rw [E.strataAct_level]; exact E.strataAct_mono g y.property⟩, rfl⟩
    have l : HA.RelativeShuffleLeibniz ℤ := HA.Impl.ShuffleLeibniz.relativeShuffleLeibniz ℤ
    obtain ⟨hp, hinc, F, hzero, law, val⟩ := prod_datum ω.toCoherentOrientationCore
      A.identification hP l d h h₁ h₂ (FModule.Strata.top E.X _ h₁) rfl
      (FModule.Strata.top E.X _ h₂) rfl
    obtain ⟨hp', hinc', F', _, law', val'⟩ := prod_datum ω.toCoherentOrientationCore
      A.identification hP l d' (E.suppAct g t h) (E.suppAct g _ h₁) (E.suppAct g _ h₂)
      (E.strataAct g (FModule.Strata.top E.X _ h₁))
      (ResolutionPullback.Orient.strataAct_top A g _ h₁)
      (E.strataAct g (FModule.Strata.top E.X _ h₂))
      (ResolutionPullback.Orient.strataAct_top A g _ h₂)
    have hz'z := hd'.symm
    rw [← hx', ← hy'] at hz'z
    have hR2 : prodStratum E.X d' (E.strataAct g (FModule.Strata.top E.X _ h₁))
          (E.strataAct g (FModule.Strata.top E.X _ h₂)) =
        E.strataAct g (prodStratum E.X d (FModule.Strata.top E.X _ h₁)
          (FModule.Strata.top E.X _ h₂)) :=
      (translate_prodStratum (act := fun z p => E.gen.act z g p) d d' hk
        (fun s => E.strataAct g s) (fun s => E.strataAct g s) (fun s => E.strataAct g s)
        (fun s => A.strataAct_translate g _ s) (fun s => A.strataAct_translate g _ s)
        (fun s => A.strataAct_translate g t s) _ _).symm
    have hR3 : FModule.Strata.top E.X (E.gen.triple g t) (E.suppAct g t h) =
        E.strataAct g (FModule.Strata.top E.X t h) :=
      (ResolutionPullback.Orient.strataAct_top A g t h).symm
    obtain ⟨F1X, hF1X⟩ := exists_actedAt A ω.toCoherentOrientationCore g _ _ _ rfl x x' hx'
    obtain ⟨F1Y, hF1Y⟩ := exists_actedAt A ω.toCoherentOrientationCore g _ _ _ rfl y y' hy'
    obtain ⟨F2, hF2⟩ := exists_actedAt A ω.toCoherentOrientationCore g t _ _ hR2
      ⟨_, hp x y⟩ ⟨_, hp' x' y'⟩ hz'z
    obtain ⟨F3, hF3⟩ := exists_actedAt A ω.toCoherentOrientationCore g t _ _ hR3
      ⟨_, (hp x y).trans hinc.1⟩ ⟨_, (hp' x' y').trans hinc'.1⟩ hz'z
    have hC := prod_comm A ω.toCoherentOrientationCore l g t _ _ d d' hk hd'q _ _ x y x' y'
      ⟨_, hp x y⟩ rfl ⟨_, hp' x' y'⟩ rfl F1X hF1X F1Y hF1Y F2 hF2 (F x y) (val x y) (F' x' y')
      (val' x' y') (ω.ω _ h₁ x) (ω.ω _ h₂ y)
    have hB := bd_comm A ω.toCoherentOrientationCore hP g t _ _ hinc _ _ hinc' hR3 hR2 _
      (hp x y) _ (hp' x' y') F3 hF3 F2 hF2 (ω.ω t h ⟨_, (hp x y).trans hinc.1⟩)
    have hω3 := omega_acted A ω g t h _ rfl _ hR3 _ _ hz'z F3 hF3
      (ω.ω t h ⟨_, (hp x y).trans hinc.1⟩) (fun x0 hx0 => by
        obtain rfl : x0 = ⟨_, (hp x y).trans hinc.1⟩ := Subtype.ext hx0
        exact HEq.rfl) ⟨_, (hp' x' y').trans hinc'.1⟩ rfl
    rw [eq_of_heq hω3] at hB
    obtain ⟨x1, hx1⟩ : ∃ x1 : CornerSpace E.toFlowCategoryDiagram
        (E.gen.triple g (t.left k q hl))
        (FModule.Strata.top E.X _ (E.suppAct g _ h₁)), x1.val = x'.val :=
      ⟨⟨x'.val, FModule.Strata.le_top E.X _ _ _⟩, rfl⟩
    obtain ⟨y1, hy1⟩ : ∃ y1 : CornerSpace E.toFlowCategoryDiagram
        (E.gen.triple g (t.right k q hr))
        (FModule.Strata.top E.X _ (E.suppAct g _ h₂)), y1.val = y'.val :=
      ⟨⟨y'.val, FModule.Strata.le_top E.X _ _ _⟩, rfl⟩
    have hωX := omega_acted A ω g _ h₁ _ rfl _ rfl x x' hx' F1X hF1X (ω.ω _ h₁ x)
      (fun x0 hx0 => by
        obtain rfl : x0 = x := Subtype.ext hx0
        exact HEq.rfl) x1 hx1
    have hωY := omega_acted A ω g _ h₂ _ rfl _ rfl y y' hy' F1Y hF1Y (ω.ω _ h₂ y)
      (fun x0 hx0 => by
        obtain rfl : x0 = y := Subtype.ext hx0
        exact HEq.rfl) y1 hy1
    have L := law x y x y rfl rfl (ω.ω _ h₁ x) (ω.ω _ h₂ y) HEq.rfl HEq.rfl
    have L' := law' x' y' x1 y1 hx1 hy1 _ _ hωX hωY
    have hsg : paritySign (((d'.k : ℕ) : ℤ) +
          P.grade (Z.vertex (E.gen.triple g t).σ) (E.gen.triple g t).p) =
        -paritySign (((d.k : ℕ) : ℤ) + P.grade (Z.vertex t.σ) t.p) := by
      rw [hk]
      exact hgrade t _
    have hzeroF : F x y (ω.ω _ h₁ x) (ω.ω _ h₂ y) = 0 := by
      apply F2.injective
      rw [map_zero, hC]
      have main : ∀ W : (ω.O (E.gen.triple g t) (prodStratum E.X d'
            (E.strataAct g (FModule.Strata.top E.X _ h₁))
            (E.strataAct g (FModule.Strata.top E.X _ h₂)))).fiber ⟨_, hp' x' y'⟩,
          W = -W → W = 0 := fun W hW =>
        fiber_torsionFree (A.atlas (E.gen.triple g t) _).atlas (ω.O _ _)
          (ω.isOrientation _ _) _ W (eq_neg_iff_add_eq_zero.1 hW)
      rcases paritySign_cases (((d.k : ℕ) : ℤ) + P.grade (Z.vertex t.σ) t.p) with hε | hε
      · have hε' : paritySign (((d'.k : ℕ) : ℤ) +
            P.grade (Z.vertex (E.gen.triple g t).σ) (E.gen.triple g t).p) = -1 := by
          rw [hsg, hε]
        have a := congrArg F2 (L.1 hε)
        rw [hC, hB] at a
        have b := L'.2 hε'
        have h0 := main _ (a.symm.trans b)
        rw [a]
        exact h0
      · have hε' : paritySign (((d'.k : ℕ) : ℤ) +
            P.grade (Z.vertex (E.gen.triple g t).σ) (E.gen.triple g t).p) = 1 := by
          rw [hsg, hε]
          rfl
        have a := congrArg F2 (L.2 hε)
        rw [hC, map_neg, hB] at a
        have b := L'.1 hε'
        have h0 := main _ (b.symm.trans a)
        rw [b]
        exact h0
    exact hzero x y _ _ hzeroF
  · intro t h k h0 hn h' x
    let d : FaceDatum t (t.omit k h0 hn) := ⟨k, h0, hn, rfl⟩
    obtain ⟨d', hd'k, hd'⟩ := E.act_face g t (t.omit k h0 hn) d x.val
    have hk : d'.k.val = d.k.val := congrArg Fin.val hd'k
    obtain ⟨x', hx'⟩ : ∃ x' : CornerSpace E.toFlowCategoryDiagram
        (E.gen.triple g (t.omit k h0 hn)) (E.strataAct g (FModule.Strata.top E.X _ h')),
        x'.val = E.act g (t.omit k h0 hn) x.val :=
      ⟨⟨E.act g (t.omit k h0 hn) x.val, by
        change (E.stratification _).level (E.act g (t.omit k h0 hn) x.val) ≤ _
        rw [E.strataAct_level]; exact E.strataAct_mono g x.property⟩, rfl⟩
    obtain ⟨hp, hinc, Fc, law, val⟩ := face_datum ω.toCoherentOrientationCore
      A.identification hP d h h' (FModule.Strata.top E.X _ h') rfl
    obtain ⟨hp', hinc', Fc', law', val'⟩ := face_datum ω.toCoherentOrientationCore
      A.identification hP d' (E.suppAct g t h) (E.suppAct g _ h')
      (E.strataAct g (FModule.Strata.top E.X _ h'))
      (ResolutionPullback.Orient.strataAct_top A g _ h')
    have hz'z : E.X.toFModuleData.faceMap d' x'.val =
        E.act g t (E.X.toFModuleData.faceMap d x.val) := by
      rw [hx']
      exact hd'.symm
    have hR2 : faceStratum E.X d' (E.strataAct g (FModule.Strata.top E.X _ h')) =
        E.strataAct g (faceStratum E.X d (FModule.Strata.top E.X _ h')) :=
      (translate_faceStratum (act := fun z p => E.gen.act z g p) d d' hk
        (fun s => E.strataAct g s) (fun s => E.strataAct g s)
        (fun s => A.strataAct_translate g _ s) (fun s => A.strataAct_translate g t s) _).symm
    have hR3 : FModule.Strata.top E.X (E.gen.triple g t) (E.suppAct g t h) =
        E.strataAct g (FModule.Strata.top E.X t h) :=
      (ResolutionPullback.Orient.strataAct_top A g t h).symm
    obtain ⟨F1, hF1⟩ := exists_actedAt A ω.toCoherentOrientationCore g _ _ _ rfl x x' hx'
    obtain ⟨F2, hF2⟩ := exists_actedAt A ω.toCoherentOrientationCore g t _ _ hR2
      ⟨_, hp x⟩ ⟨_, hp' x'⟩ hz'z
    obtain ⟨F3, hF3⟩ := exists_actedAt A ω.toCoherentOrientationCore g t _ _ hR3
      ⟨_, (hp x).trans hinc.1⟩ ⟨_, (hp' x').trans hinc'.1⟩ hz'z
    have hA := face_comm A ω.toCoherentOrientationCore g t _ d d' hk _ x x' ⟨_, hp x⟩ rfl
      ⟨_, hp' x'⟩ rfl F1 hF1 F2 hF2 (Fc x) (val x) (Fc' x') (val' x') (ω.ω _ h' x)
    have hB := bd_comm A ω.toCoherentOrientationCore hP g t _ _ hinc _ _ hinc' hR3 hR2 _
      (hp x) _ (hp' x') F3 hF3 F2 hF2 (ω.ω t h ⟨_, (hp x).trans hinc.1⟩)
    have hω3 := omega_acted A ω g t h _ rfl _ hR3 _ _ hz'z F3 hF3
      (ω.ω t h ⟨_, (hp x).trans hinc.1⟩) (fun x0 hx0 => by
        obtain rfl : x0 = ⟨_, (hp x).trans hinc.1⟩ := Subtype.ext hx0
        exact HEq.rfl) ⟨_, (hp' x').trans hinc'.1⟩ rfl
    rw [eq_of_heq hω3] at hB
    obtain ⟨x1, hx1⟩ : ∃ x1 : CornerSpace E.toFlowCategoryDiagram
        (E.gen.triple g (t.omit k h0 hn))
        (FModule.Strata.top E.X _ (E.suppAct g _ h')), x1.val = x'.val :=
      ⟨⟨x'.val, FModule.Strata.le_top E.X _ _ _⟩, rfl⟩
    have hωX := omega_acted A ω g _ h' _ rfl _ rfl x x' hx' F1 hF1 (ω.ω _ h' x)
      (fun x0 hx0 => by
        obtain rfl : x0 = x := Subtype.ext hx0
        exact HEq.rfl) x1 hx1
    have L := law x x rfl (ω.ω _ h' x) HEq.rfl
    have L' := law' x' x1 hx1 _ hωX
    have hsg : paritySign (((d'.k : ℕ) : ℤ) +
          P.grade (Z.vertex (E.gen.triple g t).σ) (E.gen.triple g t).p) =
        -paritySign (((d.k : ℕ) : ℤ) + P.grade (Z.vertex t.σ) t.p) := by
      rw [hk]
      exact hgrade t _
    have hzeroF : Fc x (ω.ω _ h' x) = 0 := by
      apply F2.injective
      rw [map_zero, hA]
      have main : ∀ W : (ω.O (E.gen.triple g t) (faceStratum E.X d'
            (E.strataAct g (FModule.Strata.top E.X _ h')))).fiber ⟨_, hp' x'⟩,
          W = -W → W = 0 := fun W hW =>
        fiber_torsionFree (A.atlas (E.gen.triple g t) _).atlas (ω.O _ _)
          (ω.isOrientation _ _) _ W (eq_neg_iff_add_eq_zero.1 hW)
      rcases paritySign_cases (((d.k : ℕ) : ℤ) + P.grade (Z.vertex t.σ) t.p) with hε | hε
      · have hε' : paritySign (((d'.k : ℕ) : ℤ) +
            P.grade (Z.vertex (E.gen.triple g t).σ) (E.gen.triple g t).p) = -1 := by
          rw [hsg, hε]
        have a := congrArg F2 (L.1 hε)
        rw [map_neg, hA, hB] at a
        have b := L'.2 hε'
        have h1 := main _ (a.symm.trans b)
        rw [h1] at a
        exact neg_eq_zero.1 a
      · have hε' : paritySign (((d'.k : ℕ) : ℤ) +
            P.grade (Z.vertex (E.gen.triple g t).σ) (E.gen.triple g t).p) = 1 := by
          rw [hsg, hε]
          rfl
        have a := congrArg F2 (L.2 hε)
        rw [map_neg, hA, map_neg, hB] at a
        have b := L'.1 hε'
        have h1 := main _ (b.symm.trans a)
        rw [h1] at b
        exact neg_eq_zero.1 b
    exact (map_eq_zero_iff (Fc x) (Fc x).injective).1 hzeroF

end ImplicitAtlas.Full.FA.AugmentedCoherence
end
