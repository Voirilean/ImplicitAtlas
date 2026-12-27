import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.OddOmega.Action
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.OddOmega.LineGerm
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic
import ImplicitAtlas.Impl.Full.HA.ShuffleLeibniz.Basic

/-!
General facts used in the two boundary cases: identifications of obstruction lines, torsion
freeness of orientation fibres, nonvanishing of point cross products, the commutation of the
action with the three index inclusions, and the invariance of `ω` read through any chart.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2000000

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.OddOmega

open CategoryTheory TopologicalSpace Topology
open scoped TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.ResolutionPullback
open ImplicitAtlas.Full.FA.ResolutionPullback.Atlas
open ImplicitAtlas.Full.FA.ResolutionPullback.Orient (LineIso)

/-! ### Obstruction spaces and their lines -/

theorem exists_obsIso {κ ι : Type} [DecidableEq κ] [DecidableEq ι] (L : GA.Labels.{0, 0} κ)
    (L' : GA.Labels.{0, 0} ι) (r : κ → ι) (hr : Function.Injective r)
    (h : ∀ a, labelAt L' (r a) = labelAt L a) (I : Finset κ) :
    ∃ φ : GA.E L I ≃ₜ GA.E L' (I.image r), φ 0 = 0 ∧
      GA.dimE L' (I.image r) = GA.dimE L I ∧
      ∀ (w : GA.E L I) (a : ↥I) (b : ↥(I.image r)), b.1 = r a.1 → HEq (φ w b) (w a) := by
  have ε : ∀ a : κ, ∃ e : L.E a ≃L[ℝ] L'.E (r a), ∀ v, HEq (e v) v := by
    intro a
    obtain ⟨_, e, _, he, _⟩ :=
      TransportOrient.label_transport (labelAt L a) (labelAt L' (r a)) (h a).symm
    exact ⟨e, he⟩
  choose ε hε using ε
  let e : ↥I ≃ ↥(I.image r) :=
    Equiv.ofBijective (fun a => ⟨r a.1, Finset.mem_image_of_mem r a.2⟩)
      ⟨fun a b hab => Subtype.ext (hr (congrArg Subtype.val hab)), fun b => by
        obtain ⟨a, ha, hab⟩ := Finset.mem_image.1 b.2
        exact ⟨⟨a, ha⟩, Subtype.ext hab⟩⟩
  let φ : GA.E L I ≃ₜ GA.E L' (I.image r) :=
    (Homeomorph.piCongrRight fun a : I => (ε a.1).toHomeomorph).trans
      (Homeomorph.piCongrLeft (Y := fun b : ↥(I.image r) => L'.E b.1) e)
  have happ : ∀ (w : GA.E L I) (a : ↥I), φ w (e a) = ε a.1 (w a) := fun w a =>
    Equiv.piCongrLeft_apply_apply (fun b : ↥(I.image r) => L'.E b.1) e
      (fun a => ε a.1 (w a)) a
  refine ⟨φ, ?_, ResolutionPullback.Orient.dimE_image L L' r hr h I, ?_⟩
  · funext b
    obtain ⟨a, rfl⟩ := e.surjective b
    rw [happ]
    exact map_zero (ε a.1)
  · intro w a b hb
    have hb' : b = e a := Subtype.ext hb
    subst hb'
    exact (heq_of_eq (happ w a)).trans (hε a.1 (w a))

theorem exists_obsLine {κ ι : Type} [DecidableEq κ] [DecidableEq ι] (L : GA.Labels.{0, 0} κ)
    (L' : GA.Labels.{0, 0} ι) (I : Finset κ) (J : Finset ι) (φ : GA.E L I ≃ₜ GA.E L' J)
    (φ0 : φ 0 = 0) (hd : GA.dimE L' J = GA.dimE L I) :
    ∃ ψ : GA.ObsLine L I ℤ ≃+ GA.ObsLine L' J ℤ,
      ∀ w, PushesTo (⟨φ, φ.continuous⟩ : C(_, _)) 0 0 (n := GA.dimE L I)
        (m := GA.dimE L' J) w (ψ w) := by
  refine ⟨addEquivOfLinear (TransportOrient.ptEq (R := ℤ) φ (0 : GA.E L I) (0 : GA.E L' J) φ0
    hd.symm), fun w _ => ?_⟩
  exact (TransportOrient.ptEq_heq (R := ℤ) φ (0 : GA.E L I) (0 : GA.E L' J) φ0 hd.symm w).symm

/-- Pushforwards of point classes along the two sides of a commutative square agree. -/
theorem pushes_square {U1 U2 U3 U4 : Type} [TopologicalSpace U1] [TopologicalSpace U2]
    [TopologicalSpace U3] [TopologicalSpace U4] (f12 : C(U1, U2)) (f24 : C(U2, U4))
    (f13 : C(U1, U3)) (f34 : C(U3, U4)) (sq : ∀ u, f24 (f12 u) = f34 (f13 u))
    (i12 : Function.Injective f12) (i24 : Function.Injective f24)
    (i13 : Function.Injective f13) (i34 : Function.Injective f34)
    (u1 : U1) (u2 : U2) (u3 : U3) (u4 : U4) (e12 : f12 u1 = u2) (e24 : f24 u2 = u4)
    (e13 : f13 u1 = u3) (e34 : f34 u3 = u4) {n1 n2 n3 n4 : ℕ} (h2 : n2 = n1) (h3 : n3 = n1)
    (h4 : n4 = n1) (a1 : HA.pointH ℤ u1 n1) (a2 : HA.pointH ℤ u2 n2)
    (a3 : HA.pointH ℤ u3 n3) (b b' : HA.pointH ℤ u4 n4)
    (p12 : PushesTo f12 u1 u2 a1 a2) (p24 : PushesTo f24 u2 u4 a2 b)
    (p13 : PushesTo f13 u1 u3 a1 a3) (p34 : PushesTo f34 u3 u4 a3 b') : b = b' := by
  subst h2 h3 h4 e12 e13 e24
  have m12 : Set.MapsTo f12 {u1}ᶜ {f12 u1}ᶜ := fun x hx h => hx (i12 h)
  have m13 : Set.MapsTo f13 {u1}ᶜ {f13 u1}ᶜ := fun x hx h => hx (i13 h)
  have m24 : Set.MapsTo f24 {f12 u1}ᶜ {f24 (f12 u1)}ᶜ := fun x hx h => hx (i24 h)
  have m34 : Set.MapsTo f34 {f13 u1}ᶜ {f24 (f12 u1)}ᶜ := fun x hx h =>
    hx (i34 (h.trans e34.symm))
  have q2 : HA.pointMap ℤ u1 (f12 u1) _ f12 m12 a1 = a2 := eq_of_heq (p12 m12)
  have q3 : HA.pointMap ℤ u1 (f13 u1) _ f13 m13 a1 = a3 := eq_of_heq (p13 m13)
  have q4 : HA.pointMap ℤ (f12 u1) (f24 (f12 u1)) _ f24 m24 a2 = b := eq_of_heq (p24 m24)
  have q4' : HA.pointMap ℤ (f13 u1) (f24 (f12 u1)) _ f34 m34 a3 = b' := eq_of_heq (p34 m34)
  rw [← q4, ← q4', ← q2, ← q3, ← HA.Impl.LocalCross.pointMap_comp,
    ← HA.Impl.LocalCross.pointMap_comp]
  exact ImplicitAtlas.Full.GA.UniversalIdent.pointMap_congr _ _ _
    (ContinuousMap.ext fun x => sq x) _ _ _

/-! ### Fibres of the orientation sheaves -/

theorem fiber_torsionFree {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d) (O : GA.OrientationSystem X ℤ)
    (e : GA.OrientationIdentification A ℤ O) (x : X) (v : O.fiber x) (h : v + v = 0) :
    v = 0 := by
  obtain ⟨I, y, hy, hf⟩ := A.covering x
  obtain ⟨c⟩ := (GA.Impl.LineRank.lineRanks ι X d A ℤ).2.1 I ⟨y, hy⟩
  apply (e I x ⟨y, hy⟩ hf).injective
  rw [map_zero]
  refine DFunLike.ext _ _ fun w => ?_
  apply c.symm.injective
  change c.symm ((e I x ⟨y, hy⟩ hf v) w) = c.symm 0
  rw [map_zero]
  have h' := congrArg (fun u => c.symm ((e I x ⟨y, hy⟩ hf u) w)) h
  simp only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] at h'
  omega

/-- A linear map on a line with values in a line is determined by one nonzero value. -/
theorem line_ext {M N : Type} [AddCommGroup M] [AddCommGroup N] (c : ℤ ≃+ M) (c' : ℤ ≃+ N)
    (f f' : M →+ N) (W : M) (hW : W ≠ 0) (h : f W = f' W) : f = f' := by
  have key : ∀ (g : M →+ N) (k : ℤ), c'.symm (g (c k)) = k * c'.symm (g (c 1)) := by
    intro g k
    have e : c k = k • c 1 := by
      rw [← map_zsmul, smul_eq_mul, mul_one]
    rw [e, map_zsmul, map_zsmul, smul_eq_mul]
  have hk : c.symm W ≠ 0 := by
    intro h0
    apply hW
    rw [← c.apply_symm_apply W, h0, map_zero]
  have h1 : c'.symm (f (c 1)) = c'.symm (f' (c 1)) := by
    have e := congrArg c'.symm h
    rw [← c.apply_symm_apply W, key f, key f'] at e
    exact mul_left_cancel₀ hk e
  have h2 : f (c 1) = f' (c 1) := c'.symm.injective h1
  refine AddMonoidHom.ext fun m => ?_
  have e : m = (c.symm m) • c 1 := by
    rw [← map_zsmul, smul_eq_mul, mul_one, c.apply_symm_apply]
  rw [e, map_zsmul, map_zsmul, h2]

/-- The cross product of two generating point classes of Euclidean spaces is not zero. -/
theorem cross_ne_zero (R : Type) [CommRing R] [Nontrivial R] (l : HA.RelativeShuffleLeibniz R)
    {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {p q : ℕ}
    (hp : Module.finrank ℝ U = p) (hq : Module.finrank ℝ V = q)
    (c1 : R ≃ₗ[R] HA.pointH R (0 : U) p) (c2 : R ≃ₗ[R] HA.pointH R (0 : V) q) :
    HA.pointCrossBilinear R l (0 : U) (0 : V) p q (c1 1) (c2 1) ≠ 0 := by
  intro h0
  let e : PartialHomeomorph U (EuclideanSpace ℝ (Fin p)) :=
    (ContinuousLinearEquiv.ofFinrankEq (by
      rw [hp, finrank_euclideanSpace_fin])).toHomeomorph.toPartialHomeomorph
  let f : PartialHomeomorph V (EuclideanSpace ℝ (Fin q)) :=
    (ContinuousLinearEquiv.ofFinrankEq (by
      rw [hq, finrank_euclideanSpace_fin])).toHomeomorph.toPartialHomeomorph
  have hb := HA.Impl.LocalCross.pointCrossLocalIso R l (0 : U) (0 : V) p q e f (by
    exact Set.mem_univ _) (by exact Set.mem_univ _)
  have h1 : HA.pointCross R l (0 : U) (0 : V) p q (c1 1 ⊗ₜ[R] c2 1) = 0 := by
    rw [HA.pointCross, TensorProduct.lift.tmul]
    exact h0
  have h2 : c1 1 ⊗ₜ[R] c2 1 = 0 := hb.injective (by rw [h1, map_zero])
  let m : HA.pointH R (0 : U) p →ₗ[R] HA.pointH R (0 : V) q →ₗ[R] R :=
    LinearMap.mk₂ R (fun a b => c1.symm a * c2.symm b)
      (fun a a' b => by dsimp only; rw [map_add, add_mul])
      (fun k a b => by dsimp only; rw [map_smul, smul_eq_mul, smul_eq_mul, mul_assoc])
      (fun a b b' => by dsimp only; rw [map_add, mul_add])
      (fun k a b => by dsimp only; rw [map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm])
  have h3 := congrArg (TensorProduct.lift m) h2
  rw [TensorProduct.lift.tmul, map_zero] at h3
  change c1.symm (c1 1) * c2.symm (c2 1) = 0 at h3
  rw [c1.symm_apply_apply, c2.symm_apply_apply, mul_one] at h3
  exact one_ne_zero h3

/-! ### Restrictions of atlases -/

theorem foot_empty {Y ι : Type} [TopologicalSpace Y] [DecidableEq ι] {lab : GA.Labels.{0, 0} ι}
    (Q : GA.PreAtlas Y lab) (J : Finset ι) (y : Q.charts.space J) (K : Finset ι) (hK : K = ∅)
    (u : Q.charts.space K) (v : Q.charts.space ∅) (huv : HEq u v)
    (h : GA.Foot Q.transitions K J y u) : GA.Foot Q.transitions ∅ J y v := by
  subst hK
  rw [← eq_of_heq huv]
  exact h

theorem foot_restrict {X Y ι κ : Type} [TopologicalSpace X] [TopologicalSpace Y] [DecidableEq ι]
    [DecidableEq κ] {labP : GA.Labels.{0, 0} κ} {labQ : GA.Labels.{0, 0} ι}
    {P : GA.PreAtlas X labP} {Q : GA.PreAtlas Y labQ} {r : κ → ι} {R : X → Y → Prop}
    {h : ∀ I : Finset κ, P.charts.space I ≃ₜ Q.charts.space (I.image r)}
    (hr : IsRestriction P Q r R h) (I : Finset κ) (y : P.charts.space I) (x : X) (x' : Y)
    (hR : R x x') (hf : GA.Foot P.transitions ∅ I y (P.base x)) :
    GA.Foot Q.transitions ∅ (I.image r) (h I y) (Q.base x') :=
  foot_empty Q _ _ _ (Finset.image_empty r) _ _ (hr.2.2.2.2.2.2.2.2.2.2 x x' hR)
    ((hr.2.2.2.2.2.2.2.1 ∅ I y (P.base x)).1 hf)

theorem exists_regMap {X Y ι κ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [DecidableEq ι] [DecidableEq κ] {d e : ℤ}
    (A : GA.Atlas X κ d) (B : GA.Atlas Y ι e) {r : κ → ι} {R : X → Y → Prop}
    {h : ∀ I : Finset κ, A.charts.space I ≃ₜ B.charts.space (I.image r)}
    (hr : IsRestriction A.toPre B.toPre r R h) (I : Finset κ) :
    ∃ f : C(A.Regular I, B.Regular (I.image r)), Function.Injective f ∧
      ∀ y, (f y).val = h I y.val := by
  refine ⟨⟨fun y => ⟨h I y.val, (hr.2.2.2.2.2.1 I y.val).1 y.property⟩,
    ((h I).continuous.comp continuous_subtype_val).subtype_mk _⟩, ?_, fun y => rfl⟩
  intro a b hab
  exact Subtype.ext ((h I).injective (congrArg Subtype.val hab))

/-! ### The action and the inclusions of index sets -/

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
variable {E : EquivariantFlowCategoryDiagram Z P H} (A : EquivariantCornerAtlas E)

include A in
theorem lift_faceIdx (g : H) (T X : FlowTriple P) (d : FaceDatum T X)
    (d' : FaceDatum (E.gen.triple g T) (E.gen.triple g X)) (hk : d'.k.val = d.k.val)
    (s : E.X.Strata X) (a : cornerIndex E.toFlowCategoryDiagram A.index X s) :
    (A.lift g T (faceStratum E.X d s) (faceIdx A.index d s a)).1.1 =
        (faceIdx A.index d' (E.strataAct g s) (A.lift g X s a)).1.1 ∧
      HEq (A.lift g T (faceStratum E.X d s) (faceIdx A.index d s a)).2
        (faceIdx A.index d' (E.strataAct g s) (A.lift g X s a)).2 := by
  have h1 : TransSlot (fun z p => E.gen.act z g p) (a.1.1.ofFace d)
      (A.lift g T (faceStratum E.X d s) (faceIdx A.index d s a)).1.1 :=
    (A.lift_spec g T (faceStratum E.X d s) (faceIdx A.index d s a)).1
  have h2 : TransSlot (fun z p => E.gen.act z g p) a.1.1 (A.lift g X s a).1.1 :=
    (A.lift_spec g X s a).1
  refine ⟨h1.unique (h2.ofFace d d' hk), ?_⟩
  have l1 := (A.lift_spec g T (faceStratum E.X d s) (faceIdx A.index d s a)).2
  have l2 := (A.lift_spec g X s a).2
  refine l1.trans (HEq.trans ?_ (l2.symm.trans (cast_heq _ _).symm))
  exact barAct_base_congr A g (a.1.1.triple_ofFace d) (cast_heq _ _)

include A in
theorem lift_prodIdx (g : H) (T X Y : FlowTriple P) (d : ProdDatum T X Y)
    (d' : ProdDatum (E.gen.triple g T) (E.gen.triple g X) (E.gen.triple g Y))
    (hk : d'.k.val = d.k.val) (sX : E.X.Strata X) (sY : E.X.Strata Y)
    (c : cornerIndex E.toFlowCategoryDiagram A.index X sX ⊕
      cornerIndex E.toFlowCategoryDiagram A.index Y sY) :
    (A.lift g T (prodStratum E.X d sX sY) (prodIdx A.index d sX sY c)).1.1 =
        (prodIdx A.index d' (E.strataAct g sX) (E.strataAct g sY)
          (Sum.map (A.lift g X sX) (A.lift g Y sY) c)).1.1 ∧
      HEq (A.lift g T (prodStratum E.X d sX sY) (prodIdx A.index d sX sY c)).2
        (prodIdx A.index d' (E.strataAct g sX) (E.strataAct g sY)
          (Sum.map (A.lift g X sX) (A.lift g Y sY) c)).2 := by
  rcases c with a | b
  · have h1 : TransSlot (fun z p => E.gen.act z g p) (a.1.1.ofLeft d)
        (A.lift g T (prodStratum E.X d sX sY) (prodIdx A.index d sX sY (Sum.inl a))).1.1 :=
      (A.lift_spec g T _ (prodIdx A.index d sX sY (Sum.inl a))).1
    have h2 : TransSlot (fun z p => E.gen.act z g p) a.1.1 (A.lift g X sX a).1.1 :=
      (A.lift_spec g X sX a).1
    refine ⟨h1.unique (h2.ofLeft d d'), ?_⟩
    have l1 := (A.lift_spec g T _ (prodIdx A.index d sX sY (Sum.inl a))).2
    have l2 := (A.lift_spec g X sX a).2
    refine l1.trans (HEq.trans ?_ (l2.symm.trans (cast_heq _ _).symm))
    exact barAct_base_congr A g (a.1.1.triple_ofLeft d) (cast_heq _ _)
  · have h1 : TransSlot (fun z p => E.gen.act z g p) (b.1.1.ofRight d)
        (A.lift g T (prodStratum E.X d sX sY) (prodIdx A.index d sX sY (Sum.inr b))).1.1 :=
      (A.lift_spec g T _ (prodIdx A.index d sX sY (Sum.inr b))).1
    have h2 : TransSlot (fun z p => E.gen.act z g p) b.1.1 (A.lift g Y sY b).1.1 :=
      (A.lift_spec g Y sY b).1
    refine ⟨h1.unique (h2.ofRight d d' hk), ?_⟩
    have l1 := (A.lift_spec g T _ (prodIdx A.index d sX sY (Sum.inr b))).2
    have l2 := (A.lift_spec g Y sY b).2
    refine l1.trans (HEq.trans ?_ (l2.symm.trans (cast_heq _ _).symm))
    exact barAct_base_congr A g (b.1.1.triple_ofRight d) (cast_heq _ _)

theorem lift_restrIdx (g : H) (t : FlowTriple P) (s s' : E.X.Strata t) (h : s ≤ s')
    (h' : E.strataAct g s ≤ E.strataAct g s')
    (a : cornerIndex E.toFlowCategoryDiagram A.index t s') :
    A.lift g t s (restrIdx A.index h a) =
      restrIdx A.index h' (A.lift g t s' a) := by
  have h1 : TransSlot (fun z p => E.gen.act z g p) a.1.1
      (A.lift g t s (restrIdx A.index h a)).1.1 :=
    (A.lift_spec g t s (restrIdx A.index h a)).1
  have h2 : TransSlot (fun z p => E.gen.act z g p) a.1.1 (A.lift g t s' a).1.1 :=
    (A.lift_spec g t s' a).1
  refine cornerIndex_ext _ _ (h1.unique h2) ?_
  exact (A.lift_spec g t s (restrIdx A.index h a)).2.trans (A.lift_spec g t s' a).2.symm

/-- The identification (i) of the chart maps is equivariant, at any names of the strata. -/
theorem chartAct_restr_gen (g : H) (t : FlowTriple P) (s s' : E.X.Strata t) (h : s ≤ s')
    (R R' : E.X.Strata (E.gen.triple g t)) (h' : R ≤ R') (hR : R = E.strataAct g s)
    (hR' : R' = E.strataAct g s') (I : Finset (cornerIndex E.toFlowCategoryDiagram A.index t s'))
    (I' : Finset (cornerIndex E.toFlowCategoryDiagram A.index (E.gen.triple g t) R'))
    (hI : HEq I' (I.image (A.lift g t s')))
    (y : (A.atlas t s').atlas.charts.space I) (hy : (A.atlas t s').chartLevel I y ≤ ⟨s, h⟩)
    (y' : (A.atlas (E.gen.triple g t) R').atlas.charts.space I')
    (hyy : HEq y' (A.chartAct g t s' I y))
    (hy' : (A.atlas (E.gen.triple g t) R').chartLevel I' y' ≤ ⟨R, h'⟩) :
    HEq (A.identification.restr (E.gen.triple g t) R R' h' I' ⟨y', hy'⟩)
      (A.chartAct g t s (I.image (restrIdx A.index h))
        (A.identification.restr t s s' h I ⟨y, hy⟩)) := by
  subst hR hR'
  obtain rfl := eq_of_heq hI
  obtain rfl := eq_of_heq hyy
  exact (A.chartAct_restr g t s s' h I y hy hy').symm

/-! ### The action through charts -/

variable (c : CornerAtlas.CoherentOrientationCore A.toCornerAtlas)

/-- The action on a closed stratum and on the fibres of its orientation sheaf, computed by every
chart together with the induced identification of obstruction lines. -/
def IsActed (g : H) (t : FlowTriple P) (s : E.X.Strata t)
    (R : E.X.Strata (E.gen.triple g t)) (x : CornerSpace E.toFlowCategoryDiagram t s)
    (x' : CornerSpace E.toFlowCategoryDiagram (E.gen.triple g t) R)
    (F : (c.O t s).fiber x ≃+ (c.O (E.gen.triple g t) R).fiber x') : Prop :=
  ∀ (I : Finset (cornerIndex E.toFlowCategoryDiagram A.index t s))
    (J : Finset (cornerIndex E.toFlowCategoryDiagram A.index (E.gen.triple g t) R)),
    HEq J (I.image (A.lift g t s)) →
    ∃ (L : LineIso (A.atlas t s).atlas I (A.atlas (E.gen.triple g t) R).atlas J)
      (φ : GA.E (A.atlas t s).atlas.lab I ≃ₜ GA.E (A.atlas (E.gen.triple g t) R).atlas.lab J)
      (ψ : GA.ObsLine (A.atlas t s).atlas.lab I ℤ ≃+
        GA.ObsLine (A.atlas (E.gen.triple g t) R).atlas.lab J ℤ),
      (∀ y, HEq (L.chi y).val (A.chartAct g t s I y.val)) ∧ φ 0 = 0 ∧
      (∀ (e : GA.E (A.atlas t s).atlas.lab I) (a : ↥I) (b : ↥J),
        HEq b.val (A.lift g t s a.val) → HEq (φ e b) (e a)) ∧
      (∀ w, PushesTo (⟨φ, φ.continuous⟩ : C(_, _)) 0 0
        (n := GA.dimE (A.atlas t s).atlas.lab I)
        (m := GA.dimE (A.atlas (E.gen.triple g t) R).atlas.lab J) w (ψ w)) ∧
      (∀ (y : (A.atlas t s).atlas.Regular I)
        (hf : GA.Foot (A.atlas t s).atlas.transitions ∅ I y.val ((A.atlas t s).atlas.base x)),
        ∃ hf' : GA.Foot (A.atlas (E.gen.triple g t) R).atlas.transitions ∅ J (L.chi y).val
            ((A.atlas (E.gen.triple g t) R).atlas.base x'),
          ∀ v w, L.line y (c.isOrientation t s I x y hf v w) =
            c.isOrientation (E.gen.triple g t) R J x' (L.chi y) hf' (F v) (ψ w))

theorem exists_acted (g : H) (t : FlowTriple P) (s : E.X.Strata t)
    (R : E.X.Strata (E.gen.triple g t)) (hR : R = E.strataAct g s) :
    ∃ (G : CornerSpace E.toFlowCategoryDiagram t s →
        CornerSpace E.toFlowCategoryDiagram (E.gen.triple g t) R)
      (_ : ∀ x, (G x).val = E.act g t x.val)
      (F : ∀ x, (c.O t s).fiber x ≃+ (c.O (E.gen.triple g t) R).fiber (G x)),
      ∀ x, IsActed A c g t s R x (G x) (F x) := by
  subst hR
  refine ⟨actHomeo A g t s, fun x => by rw [actHomeo_apply]; rfl, fiberAct A c g t s,
    fun x I J hJ => ?_⟩
  obtain rfl := eq_of_heq hJ
  refine ⟨actIso A g t s I, actObs A g t s I, actLine A g t s I, ?_, actObs_zero A g t s I, ?_,
    actLine_pushes A g t s I, ?_⟩
  · intro y
    exact heq_of_eq (actIso_chi_val A g t s I y)
  · intro e a b hb
    obtain ⟨b, hbm⟩ := b
    have hb' : b = liftEquiv A g t s a.1 := eq_of_heq hb
    subst hb'
    exact actObs_heq A g t s I e a hbm
  · intro y hf
    exact actIso_line A c g t s I x y hf

/-- `ω` is carried to `ω` by the action on the fibres computed by the charts. -/
theorem omega_acted (ω : CornerAtlas.EquivariantCoherentOrientation E A) (g : H)
    (T : FlowTriple P) (hT : E.X.Supp T) (S : E.X.Strata T)
    (hS : S = FModule.Strata.top E.X T hT) (R : E.X.Strata (E.gen.triple g T))
    (hR : R = E.strataAct g S) (x : CornerSpace E.toFlowCategoryDiagram T S)
    (x' : CornerSpace E.toFlowCategoryDiagram (E.gen.triple g T) R)
    (hx : x'.val = E.act g T x.val)
    (F : (ω.O T S).fiber x ≃+ (ω.O (E.gen.triple g T) R).fiber x')
    (hF : IsActed A ω.toCoherentOrientationCore g T S R x x' F) (v : (ω.O T S).fiber x)
    (hv : ∀ x0 : CornerSpace E.toFlowCategoryDiagram T (FModule.Strata.top E.X T hT),
      x0.val = x.val → HEq v (ω.ω T hT x0))
    (x1 : CornerSpace E.toFlowCategoryDiagram (E.gen.triple g T)
      (FModule.Strata.top E.X (E.gen.triple g T) (E.suppAct g T hT)))
    (hx1 : x1.val = x'.val) : HEq (F v) (ω.ω (E.gen.triple g T) (E.suppAct g T hT) x1) := by
  have hR' : R = FModule.Strata.top E.X (E.gen.triple g T) (E.suppAct g T hT) := by
    rw [hR, hS]
    exact ResolutionPullback.Orient.strataAct_top A g T hT
  subst hR'
  have e1 : x1 = x' := Subtype.ext hx1
  subst e1
  apply heq_of_eq
  obtain ⟨I, y, hy, hf⟩ := (A.atlas T S).atlas.covering x
  obtain ⟨J, hJ⟩ : ∃ J : Finset (cornerIndex E.toFlowCategoryDiagram A.index (E.gen.triple g T)
      (FModule.Strata.top E.X (E.gen.triple g T) (E.suppAct g T hT))),
      HEq J (I.image (A.lift g T S)) := by
    rw [hR]
    exact ⟨_, HEq.rfl⟩
  obtain ⟨L, φ, ψ, hchi, hφ0, hφ, hpush, hline⟩ := hF I J hJ
  obtain ⟨hf', hl⟩ := hline ⟨y, hy⟩ hf
  have key : ∀ w, ω.isOrientation (E.gen.triple g T) _ J x1 (L.chi ⟨y, hy⟩) hf' (F v) (ψ w) =
      ω.isOrientation (E.gen.triple g T) _ J x1 (L.chi ⟨y, hy⟩) hf'
        (ω.ω (E.gen.triple g T) (E.suppAct g T hT) x1) (ψ w) := by
    intro w
    have hθ : ∀ (x0 : CornerSpace E.toFlowCategoryDiagram T (FModule.Strata.top E.X T hT))
        (v0 : (ω.O T (FModule.Strata.top E.X T hT)).fiber x0), HEq x0.val x.val → HEq v0 v →
        HEq (ω.θ g T hT x0 v0) (ω.ω (E.gen.triple g T) (E.suppAct g T hT) x1) := by
      intro x0 v0 h0 h1
      have e0 : v0 = ω.ω T hT x0 := eq_of_heq (h1.trans (hv x0 (eq_of_heq h0)))
      subst e0
      rw [ω.invariant g T hT x0]
      have key : ∀ (z : CornerSpace E.toFlowCategoryDiagram (E.gen.triple g T)
          (FModule.Strata.top E.X (E.gen.triple g T) (E.suppAct g T hT))), z = x1 →
          HEq (ω.ω (E.gen.triple g T) (E.suppAct g T hT) z)
            (ω.ω (E.gen.triple g T) (E.suppAct g T hT) x1) := by
        rintro z rfl
        rfl
      refine key _ (Subtype.ext ?_)
      show E.act g T x0.val = x1.val
      rw [hx, eq_of_heq h0]
    have h1 := ResolutionPullback.Orient.theta_value_at ω g T hT S hS _ rfl x I ⟨y, hy⟩ hf
      J hJ ⟨L.chi, L.chi.continuous⟩ L.chi.injective hchi x1 hx hf'
      ⟨φ, φ.continuous⟩ φ.injective hφ0 hφ v (ω.ω (E.gen.triple g T) (E.suppAct g T hT) x1)
      hθ w (ψ w) (hpush w)
    have h2 := lineIso_germPush L ⟨y, hy⟩ (ω.isOrientation T S I x ⟨y, hy⟩ hf v w)
    rw [hl v w] at h2
    refine germPush_unique ⟨L.chi, L.chi.continuous⟩ L.chi.injective ⟨y, hy⟩ (fun N hN => ?_)
      _ _ _ h2 h1
    obtain ⟨z, hz, hzb⟩ := interior_dense (A.atlas T S).atlas I ⟨y, hy⟩ N hN
    exact ⟨z, hz, hzb, fun h => hzb ((L.bd z).2 h)⟩
  apply (ω.isOrientation (E.gen.triple g T) _ J x1 (L.chi ⟨y, hy⟩) hf').injective
  refine DFunLike.ext _ _ fun w' => ?_
  obtain ⟨w, rfl⟩ := ψ.surjective w'
  exact key w

end ImplicitAtlas.Full.FA.AugmentedCoherence.OddOmega
end
