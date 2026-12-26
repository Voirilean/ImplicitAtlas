import ImplicitAtlas.Impl.Full.EQ.MFChainOps.External
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Relabel
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Natural
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Exchange

/-!
# Regression: the canonical operations are not zero

On the one-point MF-set the constant generator with a chosen orientation gives a non-zero chain,
and it stays non-zero under pushforward, relabelling, the index-wise product with a point of `E`
and the external product.  Together with the point MF-set itself (validity and strict
transitivity are proved here) this excludes that any of the canonical maps is identically zero.
-/

open Set Filter Topology
open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFChainOps

open Classical
open ImplicitAtlas.Full.HA.SmallChains (Pt)

/-! ### Orientations of one-point carriers -/

section Subsingleton

variable {N : ℕ} {A : Set (Euc N)}

theorem chart_dim_zero (hA : A.Subsingleton) (c : BallChart A) : c.k = 0 := by
  by_contra hk
  have h0 : (0 : Euc c.k) ∈ cube c.k := ⟨le_rfl, fun _ => zero_le_one⟩
  have h1 : (1 : Euc c.k) ∈ cube c.k := ⟨fun _ => zero_le_one, le_rfl⟩
  have hd : c.dom.Subsingleton := hA.anti c.dom_subset
  have h : (⟨0, h0⟩ : cube c.k) = ⟨1, h1⟩ := by
    refine c.toCube.toEquiv.symm.injective (Subtype.ext ?_)
    exact hd (c.toCube.toEquiv.symm _).2 (c.toCube.toEquiv.symm _).2
  have h2 := congrFun (congrArg Subtype.val h) ⟨0, Nat.pos_of_ne_zero hk⟩
  exact zero_ne_one h2

theorem signOf_det_of_dim_zero {k : ℕ} (hk : k = 0) (g : Euc k →ₗ[ℝ] Euc k) :
    signOf (LinearMap.det g) = 1 := by
  have h : LinearMap.det g = 1 := by
    refine LinearMap.det_eq_one_of_finrank_eq_zero ?_ g
    rw [Module.finrank_fin_fun, hk]
  rw [h]
  exact if_pos one_pos

theorem chart_dom_eq (hA : A.Subsingleton) (c : BallChart A) : c.dom = A := by
  obtain ⟨x, hx, hn⟩ := c.exists_nhd
  have hxd : x ∈ c.dom := mem_of_mem_nhdsWithin hx hn
  exact Set.Subset.antisymm c.dom_subset fun y hy => hA hx hy ▸ hxd

/-- On a one-point carrier an orientation takes the same sign on all charts. -/
theorem sign_const (hA : A.Subsingleton) (o : Orientation A) (c c' : BallChart A) :
    o.sign c' = o.sign c := by
  have hk : c.k = 0 := chart_dim_zero hA c
  have hk' : c'.k = 0 := chart_dim_zero hA c'
  obtain ⟨x, hx, -⟩ := c.exists_nhd
  have h := o.coherent c c' (hk.trans hk'.symm) x A 0 hx
    (by rw [chart_dom_eq hA c, chart_dom_eq hA c', Set.inter_self]) self_mem_nhdsWithin (by
      intro y _
      have : Subsingleton (Euc c.k) := by
        rw [hk]
        infer_instance
      exact Subsingleton.elim _ _)
  rwa [signOf_det_of_dim_zero hk, mul_one] at h

/-- The orientation with constant sign. -/
def constOr (hA : A.Subsingleton) (s : ℤˣ) : Orientation A where
  sign _ := s
  coherent := by
    intro c c' h z U g _ _ _ _
    rw [signOf_det_of_dim_zero (chart_dim_zero hA c), mul_one]

/-- A carrier with a chart has non-zero orientation classes. -/
theorem orMod_gen_ne_zero (c₀ : BallChart A) (o : Orientation A) : OrMod.gen o ≠ 0 := by
  intro h
  have h1 := congrArg (orLiftTo (fun o : Orientation A => ((o.sign c₀ : ℤˣ) : ℤ))
    (fun o => Units.val_neg _)) h
  rw [orLiftTo_gen, map_zero] at h1
  exact Units.ne_zero _ h1

end Subsingleton

/-! ### The point -/

theorem isPLMap_dim_zero {X : Type*} {a b : ℕ} (ha : a = 0) (hb : b = 0) (e : X → Euc a)
    (f : X → Euc b) : IsPLMap e f := by
  subst ha hb
  refine ⟨{{0}}, ?_, fun σ _ => ⟨AffineMap.const ℝ _ 0, fun x _ => Subsingleton.elim _ _⟩⟩
  rintro _ ⟨x, rfl⟩
  rw [Subsingleton.elim (e x) 0]
  simp

theorem isCompactPolyhedron_univ_zero : IsCompactPolyhedron (univ : Set (Euc 0)) := by
  refine ⟨{{0}}, ?_⟩
  ext x
  rw [Subsingleton.elim x 0]
  simp

theorem isPLBall_univ_zero : IsPLBall 0 (univ : Set (Euc 0)) := by
  have h0 : (0 : Euc 0) ∈ cube 0 := ⟨le_rfl, fun i => i.elim0⟩
  refine ⟨isCompactPolyhedron_univ_zero, ⟨
    { toEquiv :=
        { toFun := fun _ => ⟨0, h0⟩
          invFun := fun _ => ⟨0, mem_univ _⟩
          left_inv := fun x => Subsingleton.elim _ _
          right_inv := fun y => Subsingleton.elim _ _ }
      pl := isPLMap_dim_zero rfl rfl _ _
      pl_symm := isPLMap_dim_zero rfl rfl _ _ }⟩⟩

instance : Subsingleton PLCellsData.point.S := inferInstanceAs (Subsingleton Unit)

instance : Subsingleton PLCellsData.point.space := inferInstanceAs (Subsingleton Unit)

instance : Finite PLCellsData.point.S := inferInstanceAs (Finite Unit)

instance (i : Unit) : Subsingleton (FaceIndex.unit.face i) :=
  inferInstanceAs (Subsingleton Unit)

instance (i : Unit) : Subsingleton (FaceIndex.unit.cell i) :=
  inferInstanceAs (Subsingleton Unit)

theorem point_le (s t : PLCellsData.point.S) : s ≤ t := le_of_eq (Subsingleton.elim _ _)

theorem point_image_univ (s : Set PLCellsData.point.space) (hs : s = univ) :
    PLCellsData.point.emb '' s = (univ : Set (Euc 0)) := by
  refine Set.eq_univ_of_forall fun x => ⟨(PUnit.unit : PUnit), hs ▸ mem_univ _, ?_⟩
  exact Subsingleton.elim (α := Euc 0) _ _

theorem point_closedFace (s : PLCellsData.point.S) : PLCellsData.point.closedFace s = univ :=
  Set.eq_univ_of_forall fun x =>
    show PLCellsData.point.strat x ≤ s from point_le (PLCellsData.point.strat x) s

theorem point_carrier : PLCellsData.point.carrier = (univ : Set (Euc 0)) :=
  Set.eq_univ_of_forall fun _ => ⟨PUnit.unit, Subsingleton.elim (α := Euc 0) _ _⟩

theorem point_carrier_subsingleton : PLCellsData.point.carrier.Subsingleton :=
  fun x _ y _ => Subsingleton.elim (α := Euc 0) x y

theorem isPLCells_point : PLCellsData.point.IsPLCells := by
  refine ⟨fun a b _ => Subsingleton.elim a b, inferInstance,
    fun s => ?_, fun t => point_le t PLCellsData.point.top, fun s => ?_⟩
  · have h : {x : PLCellsData.point.space | s ≤ PLCellsData.point.strat x} = univ :=
      Set.eq_univ_of_forall fun x => point_le s (PLCellsData.point.strat x)
    rw [h]
    exact isOpen_univ
  have h := point_image_univ _ (point_closedFace s)
  have hsub : (PLCellsData.point.emb '' PLCellsData.point.closedFace s).Subsingleton :=
    fun x _ y _ => Subsingleton.elim (α := Euc 0) x y
  refine ⟨?_, ⟨constOr hsub 1⟩, ?_, fun x => ?_⟩
  · rw [h]
    exact isConnected_univ
  · show IsPLManifold 0 (PLCellsData.point.emb '' PLCellsData.point.closedFace s)
    rw [h]
    exact ⟨isCompactPolyhedron_univ_zero, fun y _ =>
      ⟨univ, subset_rfl, self_mem_nhdsWithin, isPLBall_univ_zero⟩⟩
  · refine iff_of_true ⟨by rw [point_closedFace]; exact mem_univ _, ?_⟩
      (Subsingleton.elim _ _)
    show IsPLInteriorPoint 0 (PLCellsData.point.emb '' PLCellsData.point.closedFace s)
      (PLCellsData.point.emb x)
    rw [h]
    refine ⟨univ, subset_rfl, self_mem_nhdsWithin, isPLBall_univ_zero, mem_univ _, ?_⟩
    obtain ⟨-, ⟨E⟩⟩ := isPLBall_univ_zero
    exact ⟨E, fun i => i.elim0⟩

theorem isFaceIdentification_point (s : PLCellsData.point.S) :
    IsFaceIdentification PLCellsData.point PLCellsData.point s (fun x => x) (fun t => t) := by
  have hcf := point_closedFace s
  refine ⟨fun _ _ h => h, ?_, ?_, fun _ => Subsingleton.elim _ _, fun _ => rfl,
    isPLMap_dim_zero rfl rfl _ _, fun x => x, fun _ => rfl, isPLMap_dim_zero rfl rfl _ _⟩
  · rw [hcf]
    exact Set.range_id
  · refine ⟨
      { toFun := fun t => (⟨t, point_le t s⟩ : Set.Iic s)
        invFun := fun t => t.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }, fun _ => rfl⟩

/-- The one-point MF-set. -/
def pointMF : MFSet Unit where
  toFaceIndex := FaceIndex.unit
  valid := ⟨fun _ => isPLCells_point, fun _ s => isFaceIdentification_point s⟩
  strict := by
    refine ⟨fun _ _ _ => ⟨rfl, fun _ => Subsingleton.elim _ _,
      fun _ => Subsingleton.elim _ _⟩, fun _ _ _ => rfl,
      fun _ _ _ _ _ => Subsingleton.elim _ _,
      fun _ _ _ _ _ => Subsingleton.elim _ _⟩

/-- The unit isomorphism of the point is valid. -/
theorem valid_leftUnit_point : (FaceIndex.leftUnit pointMF.toFaceIndex).Valid := by
  refine ⟨fun _ => ⟨isPLMap_dim_zero rfl rfl _ _, isPLMap_dim_zero rfl rfl _ _,
    fun _ => rfl, fun _ => rfl⟩, fun _ _ => ?_⟩
  exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- A chart of the point. -/
def pointChart : BallChart PLCellsData.point.carrier where
  k := 0
  dom := univ
  dom_subset := by
    rw [point_carrier]
  dom_ball := isPLBall_univ_zero
  exists_nhd := ⟨(0 : Euc 0), by rw [point_carrier]; exact mem_univ _, univ_mem⟩
  toCube := Classical.choice isPLBall_univ_zero.2

/-- An orientation of the point. -/
def pointOr : Orientation PLCellsData.point.carrier := constOr point_carrier_subsingleton 1

theorem prod_point_carrier_subsingleton :
    (PLCellsData.point.prod PLCellsData.point).carrier.Subsingleton :=
  fun x _ y _ => Subsingleton.elim (α := Euc 0) x y

theorem productOriented_point : ProductOriented PLCellsData.point PLCellsData.point := by
  intro o₁ o₂
  have hP := prod_point_carrier_subsingleton
  have hsign : ∀ c₁ c₂ : BallChart PLCellsData.point.carrier,
      o₁.sign c₁ * o₂.sign c₂ = o₁.sign pointChart * o₂.sign pointChart := fun c₁ c₂ => by
    rw [sign_const point_carrier_subsingleton o₁ pointChart c₁,
      sign_const point_carrier_subsingleton o₂ pointChart c₂]
  refine ⟨constOr hP (o₁.sign pointChart * o₂.sign pointChart), ?_, fun o ho => ?_⟩
  · intro c₁ c₂ c hk z U g _ _ _ _
    rw [signOf_det_of_dim_zero (chart_dim_zero hP c), mul_one]
    exact (hsign c₁ c₂).symm
  · refine orientation_ext fun c => ?_
    have hc0 : c.k = 0 := chart_dim_zero hP c
    have hmem : ∀ x : (PLCellsData.point.prod PLCellsData.point).space,
        (PLCellsData.point.prod PLCellsData.point).emb x ∈ c.dom := fun x => by
      rw [chart_dom_eq hP c]
      exact mem_range_self x
    have h := ho pointChart pointChart c hc0 (PUnit.unit, PUnit.unit) univ 0 (mem_univ _) univ_mem
      (fun x _ => ⟨mem_univ _, mem_univ _, hmem x⟩) (by
        intro y _
        have : Subsingleton (Euc c.k) := by
          rw [hc0]
          infer_instance
        exact Subsingleton.elim _ _)
    rw [signOf_det_of_dim_zero hc0, mul_one] at h
    exact h

/-! ### The constant generator and the operations on it -/

section Operations

variable {A B X X' E : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace E]

/-- A non-zero element of the orientation module carried by a generator gives a non-zero chain. -/
theorem augGen_ne_zero {I : Type} {Y : MFSet I} (n : ℕ) (g : AugmentedGen Y A X)
    (h : AugmentedGen.degree Y A g = n) (x : AugmentedOr Y A X g) (hx : x ≠ 0) :
    augGen n g x ≠ 0 := by
  intro h0
  rw [augGen_of_degree h] at h0
  have h1 := congrArg (DirectSum.component ℤ (AugmentedGenN Y A X n)
    (fun q => AugmentedOr Y A X q.1) ⟨g, h⟩) h0
  rw [DirectSum.component.lof_self, map_zero] at h1
  exact hx h1

/-- The constant generator of the point MF-set. -/
def pointG (x₀ : X) : AugmentedGen pointMF A X where
  i := ()
  k := 0
  f := fun _ => x₀
  cont := continuous_const

theorem degree_pointG (x₀ : X) :
    AugmentedGen.degree pointMF A (pointG (A := A) x₀) = 0 := rfl

/-- The chain of the constant generator with the orientation `pointOr`. -/
def pointC (x₀ : X) : augmentedChain pointMF A X 0 :=
  augGen 0 (pointG x₀) (OrMod.gen pointOr)

theorem pointC_ne_zero (x₀ : X) : pointC (A := A) x₀ ≠ 0 :=
  augGen_ne_zero 0 (pointG x₀) (degree_pointG x₀) _ (orMod_gen_ne_zero pointChart pointOr)

theorem augmentedPush_pointC_ne_zero (x₀ : X) (τ : C(X, X')) :
    augmentedPush pointMF pointMF A X X' (FaceIndex.Hom.id pointMF.toFaceIndex) τ 0
      (pointC x₀) ≠ 0 := by
  unfold pointC
  rw [augmentedPush_augGen _ (valid_id pointMF), pushOr_id]
  exact augGen_ne_zero 0 (pushG _ (valid_id pointMF) τ (pointG x₀)) rfl _
    (orMod_gen_ne_zero pointChart pointOr)

variable [LinearOrder A]

theorem relabel_pointC_ne_zero {C : Type} [LinearOrder C] (e : A ↪ C) (x₀ : X) :
    relabel e 0 (pointC x₀) ≠ 0 := by
  unfold pointC
  rw [relabel_augGen]
  intro h0
  exact augGen_ne_zero 0 (relG e (pointG x₀)) (by rw [degree_relG]; rfl) _
    (orMod_gen_ne_zero pointChart pointOr)
    ((((isUnit_one (M := ℤ)).neg).pow _).smul_eq_zero.1 h0)

/-- The index-wise product of the constant generator with a point of `E` is not zero. -/
theorem augmentedCross_pointC_ne_zero (a : A) (x₀ : X) (e : E) :
    augmentedCross a 0 0 (HA.SmallChains.single ℤ (ContinuousMap.const (Pt 0) e) 1)
      (pointC (A := A) x₀) ≠ 0 := by
  intro h0
  have h1 := augmentedPush_cross (Y := pointMF) (Y' := pointMF)
    (FaceIndex.Hom.id pointMF.toFaceIndex) (valid_id pointMF) (ContinuousMap.id X)
    (ContinuousMap.const E PUnit.unit) a 0 0
    (HA.SmallChains.single ℤ (ContinuousMap.const (Pt 0) e) 1) (pointC x₀)
  rw [h0, map_zero] at h1
  have h2 : HA.SmallChains.push ℤ 0 (ContinuousMap.const E PUnit.unit)
      (HA.SmallChains.single ℤ (ContinuousMap.const (Pt 0) e) 1) = pointChain := by
    rw [HA.SmallChains.push_single]
    rfl
  have h3 : augmentedPush pointMF pointMF A X X (FaceIndex.Hom.id pointMF.toFaceIndex)
      (ContinuousMap.id X) 0 (pointC x₀) = pointC x₀ := by
    rw [ContinuousMap.coe_id, augmentedPush_id, LinearMap.id_apply]
  rw [h2, h3] at h1
  have h4 := augmentedPush_cross_point (Y := pointMF) a 0 (pointC (A := A) x₀)
  rw [← h1, map_zero] at h4
  exact pointC_ne_zero x₀ h4.symm

variable [LinearOrder B]

/-- The external product of two constant generators is not zero. -/
theorem extCross_pointC_ne_zero (x₀ : X) (x₀' : X') :
    extCross (FaceIndex.leftUnit pointMF.toFaceIndex) valid_leftUnit_point 0 0 0
      (pointC (A := A) x₀) (pointC (A := B) x₀') ≠ 0 := by
  unfold pointC
  rw [extCross_augGen _ _ _ _ _ (pointG x₀) (degree_pointG x₀) _ (pointG x₀') (degree_pointG x₀'),
    extGen_apply]
  intro h0
  have h1 := (((isUnit_one (M := ℤ)).neg).pow _).smul_eq_zero.1 h0
  revert h1
  refine augGen_ne_zero 0 _ (by rw [degree_extG, degree_pointG, degree_pointG]) _ ?_
  obtain ⟨o, ho, -⟩ := productOriented_point pointOr pointOr
  have h : extOr (Y := pointMF) (Y' := pointMF) (Z := pointMF)
        (FaceIndex.leftUnit pointMF.toFaceIndex) valid_leftUnit_point () ()
        (OrMod.gen pointOr ⊗ₜ OrMod.gen pointOr) =
      OrMod.gen (transport (extEquiv (Y := pointMF) (Y' := pointMF) (Z := pointMF)
          (FaceIndex.leftUnit pointMF.toFaceIndex) valid_leftUnit_point () ())
        (prod_emb_injective (obj_emb_injective pointMF ()) (obj_emb_injective pointMF ()))
        (obj_emb_injective pointMF ()) o) := by
    unfold extOr
    rw [LinearMap.comp_apply]
    erw [prodOr_gen productOriented_point pointOr pointOr o ho]
    exact orLift_gen _ _ _
  rw [h]
  exact orMod_gen_ne_zero pointChart _

end Operations

end ImplicitAtlas.Full.EQ.MFChainOps

end
