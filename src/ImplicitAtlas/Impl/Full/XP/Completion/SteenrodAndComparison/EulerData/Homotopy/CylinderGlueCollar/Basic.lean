import ImplicitAtlas.Specs.Full.SA.CylinderOrientation
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Local
import ImplicitAtlas.Impl.Full.DR.DualSheaf.Basic

/-!
# (5.3.3): the cylinder fibre comparison extends over the collar

The interior identifications extend to both ends of the cylinder.  At an end point we pick a
generating section of the rank one system near it and copy the interior identification at a
nearby point of the same segment `{y} × (0, δ)`; along that segment the value of the interior
identification on the generator is locally constant.
-/

open CategoryTheory TopologicalSpace Opposite Bundle
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open scoped Manifold ContDiff Topology TensorProduct

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueCollar

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

/-! ### Frames of a rank one local system -/

section Frames

variable {R X : Type} [CommRing R] [TopologicalSpace X] (D : HA.OpenModule R X)

/-- A section which generates all sections locally and whose germs are torsion free. -/
structure Frame (U : Opens X) where
  c : D.obj U
  gen : ∀ (z : X) (W : Opens X) (hW : W ≤ U) (_ : z ∈ W) (a : D.obj W),
    ∃ (W' : Opens X) (h' : W' ≤ W) (_ : z ∈ W') (s : R),
      D.res W W' h' a = s • D.res U W' (h'.trans hW) c
  free : ∀ (z : X) (hz : z ∈ U) (s : R), s • HA.openGerm D U z hz c = 0 → s = 0

theorem germ_eq {U : Opens X} {z : X} (hz : z ∈ U) {a b : D.obj U}
    (h : HA.openGerm D U z hz a = HA.openGerm D U z hz b) :
    ∃ (V : Opens X) (i : V ≤ U) (_ : z ∈ V), D.res U V i a = D.res U V i b := by
  have h0 : DR.DualSheaf.germι D {z} U (Set.singleton_subset_iff.mpr hz) (a - b) = 0 := by
    change HA.openGerm D U z hz (a - b) = 0
    rw [map_sub, h, sub_self]
  obtain ⟨V, i, hV, hr⟩ := DR.DualSheaf.germ_eq_zero D _ _ _ _ h0
  refine ⟨V, i, hV rfl, ?_⟩
  rw [map_sub, sub_eq_zero] at hr
  exact hr

theorem germ_exists' (z : X) (g : HA.openStalk D z) :
    ∃ (U : Opens X) (hz : z ∈ U) (a : D.obj U), HA.openGerm D U z hz a = g := by
  obtain ⟨U, h, a, ha⟩ := DR.DualSheaf.germ_exists D {z} g
  exact ⟨U, h rfl, a, ha⟩

theorem germ_of_res {U W : Opens X} (hW : W ≤ U) {z : X} (hz : z ∈ W) {a : D.obj U}
    {b : D.obj W} {s : R} (h : D.res U W hW a = s • b) :
    HA.openGerm D U z (hW hz) a = s • HA.openGerm D W z hz b := by
  rw [← HA.openGerm_res D hW z hz a, h, map_smul]

variable {D}

/-- The basis of the stalk given by a frame. -/
def Frame.basis {U : Opens X} (F : Frame D U) (z : X) (hz : z ∈ U) :
    R ≃ₗ[R] HA.openStalk D z :=
  LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton R (HA.openStalk D z) (HA.openGerm D U z hz F.c))
    ⟨by
      rw [injective_iff_map_eq_zero]
      intro s hs
      exact F.free z hz s hs,
    by
      intro g
      obtain ⟨W, hzW, a, rfl⟩ := germ_exists' D z g
      have hV : W ⊓ U ≤ U := inf_le_right
      obtain ⟨W', h', hz', s, hs⟩ := F.gen z (W ⊓ U) hV ⟨hzW, hz⟩
        (D.res W (W ⊓ U) inf_le_left a)
      refine ⟨s, ?_⟩
      have e1 := germ_of_res D h' hz' hs
      rw [HA.openGerm_res D (show W ⊓ U ≤ W from inf_le_left)] at e1
      rw [LinearMap.toSpanSingleton_apply, e1,
        HA.openGerm_res D (h'.trans hV) z hz']⟩

theorem Frame.basis_apply {U : Opens X} (F : Frame D U) (z : X) (hz : z ∈ U) (s : R) :
    F.basis z hz s = s • HA.openGerm D U z hz F.c := rfl

/-- A sheaf which is locally isomorphic to the constant sheaf `R` has frames. -/
theorem exists_frame (hD : HA.OpenSheafCondition D) {U : Opens X}
    (e : (HA.restrictOpen D U).diagram ≅
      (HA.constantOpen (X := U) (ModuleCat.of R R)).diagram) :
    Nonempty (Frame D (DR.DualSheaf.img U ⊤)) := by
  let M : ModuleCat.{0} R := ModuleCat.of R R
  let ros (O : Opens U) : D.obj (DR.DualSheaf.img U O) ⟶ (HA.restrictOpen D U).obj O :=
    HA.restrictOpenSection D U O (DR.DualSheaf.img U O) subset_rfl
  let f (O : Opens U) : D.obj (DR.DualSheaf.img U O) ⟶ (HA.constantOpen (X := U) M).obj O :=
    ros O ≫ e.hom.app (op O)
  have fbij (O : Opens U) : Function.Bijective (f O) := by
    have h1 : Function.Bijective (ros O) := DR.DualSheaf.inverseOpenSection_bijective hD U O
    have h2 : Function.Bijective (e.hom.app (op O)) :=
      ConcreteCategory.bijective_of_isIso (e.hom.app (op O))
    exact h2.comp h1
  have fnat (O O' : Opens U) (h : O' ≤ O) (x : D.obj (DR.DualSheaf.img U O)) :
      (HA.constantOpen (X := U) M).res O O' h (f O x) =
        f O' (D.res (DR.DualSheaf.img U O) (DR.DualSheaf.img U O')
          (DR.DualSheaf.img_mono U h) x) := by
    have n1 := ConcreteCategory.congr_hom (e.hom.naturality (homOfLE h).op) (ros O x)
    have n2 : (HA.restrictOpen D U).res O O' h (ros O x) =
        ros O' (D.res (DR.DualSheaf.img U O) (DR.DualSheaf.img U O')
          (DR.DualSheaf.img_mono U h) x) := by
      have a1 := ConcreteCategory.congr_hom (HA.restrictOpenSection_res D U h
        (DR.DualSheaf.img U O) subset_rfl) x
      have a2 := ConcreteCategory.congr_hom (HA.restrictOpenSection_representative D U O'
        (DR.DualSheaf.img_mono U h) subset_rfl) x
      exact a1.trans a2.symm
    exact n1.symm.trans (congrArg (e.hom.app (op O')) n2)
  obtain ⟨c, hc⟩ := (fbij ⊤).2
    (DR.DualSheaf.ofLC M ⊤ (LocallyConstant.const _ (1 : R)))
  have hcv (O : Opens U) (p : U) (hp : p ∈ O) :
      DR.DualSheaf.cval M O p hp (f O (D.res (DR.DualSheaf.img U ⊤) (DR.DualSheaf.img U O)
        (DR.DualSheaf.img_mono U le_top) c)) = (1 : R) := by
    rw [← fnat ⊤ O le_top, DR.DualSheaf.cval_res, hc, DR.DualSheaf.cval_ofLC]
    rfl
  refine ⟨⟨c, ?_, ?_⟩⟩
  · intro z W hW hz a
    let W0 : Opens U := ⟨Subtype.val ⁻¹' W.1, W.2.preimage continuous_subtype_val⟩
    have hW0 : DR.DualSheaf.img U W0 ≤ W := by
      rintro _ ⟨q, hq, rfl⟩
      exact hq
    let p : U := ⟨z, DR.DualSheaf.img_le U ⊤ (hW hz)⟩
    have hp : p ∈ W0 := hz
    let a' := D.res W (DR.DualSheaf.img U W0) hW0 a
    let s : R := DR.DualSheaf.cval M W0 p hp (f W0 a')
    obtain ⟨Q, hQ, hpQ, hconst⟩ := (IsLocallyConstant.iff_exists_open _).mp
      (DR.DualSheaf.cval_locallyConstant M W0 (f W0 a')) ⟨p, hp⟩
    let O : Opens U := ⟨Subtype.val '' Q, W0.2.isOpenMap_subtype_val _ hQ⟩
    have hO : O ≤ W0 := by
      rintro _ ⟨q, _, rfl⟩
      exact q.2
    have hpO : p ∈ O := ⟨⟨p, hp⟩, hpQ, rfl⟩
    have hz' : z ∈ DR.DualSheaf.img U O := ⟨p, hpO, rfl⟩
    have h' : DR.DualSheaf.img U O ≤ W := le_trans (DR.DualSheaf.img_mono U hO) hW0
    refine ⟨DR.DualSheaf.img U O, h', hz', s, ?_⟩
    have key : f O (D.res (DR.DualSheaf.img U W0) (DR.DualSheaf.img U O)
          (DR.DualSheaf.img_mono U hO) a') =
        f O (s • D.res (DR.DualSheaf.img U ⊤) (DR.DualSheaf.img U O)
          (DR.DualSheaf.img_mono U le_top) c) := by
      refine DR.DualSheaf.c_ext M O _ _ fun y hy => ?_
      rw [map_smul (f O).hom, map_smul (DR.DualSheaf.cval M O y hy), hcv O y hy,
        ← fnat W0 O hO, DR.DualSheaf.cval_res]
      change _ = s * 1
      rw [mul_one]
      obtain ⟨w, hw, hwy⟩ := hy
      subst hwy
      exact hconst w hw
    have k2 := (fbij O).1 key
    have c1 := ConcreteCategory.congr_hom
      (D.res_comp W _ _ hW0 (DR.DualSheaf.img_mono U hO)) a
    exact c1.symm.trans k2
  · intro z hz s hs
    have h0 : DR.DualSheaf.germι D {z} (DR.DualSheaf.img U ⊤) (Set.singleton_subset_iff.mpr hz)
        (s • c) = 0 := by
      change HA.openGerm D (DR.DualSheaf.img U ⊤) z hz (s • c) = 0
      rw [map_smul]
      exact hs
    obtain ⟨N, i, hN, hr⟩ := DR.DualSheaf.germ_eq_zero D _ _ _ _ h0
    let O : Opens U := ⟨Subtype.val ⁻¹' N.1, N.2.preimage continuous_subtype_val⟩
    let p : U := ⟨z, DR.DualSheaf.img_le U ⊤ hz⟩
    have hp : p ∈ O := hN rfl
    have hO : DR.DualSheaf.img U O ≤ N := by
      rintro _ ⟨q, hq, rfl⟩
      exact hq
    have k1 : D.res (DR.DualSheaf.img U ⊤) (DR.DualSheaf.img U O)
        (DR.DualSheaf.img_mono U le_top) (s • c) = 0 := by
      have c1 := ConcreteCategory.congr_hom (D.res_comp (DR.DualSheaf.img U ⊤) N _ i hO) (s • c)
      refine c1.symm.trans ?_
      change D.res N _ hO (D.res _ N i (s • c)) = 0
      rw [hr, map_zero]
    have k2 : DR.DualSheaf.cval M O p hp (f O (D.res (DR.DualSheaf.img U ⊤)
        (DR.DualSheaf.img U O) (DR.DualSheaf.img_mono U le_top) (s • c))) =
        DR.DualSheaf.cval M O p hp (f O 0) :=
      congrArg (fun x => DR.DualSheaf.cval M O p hp (f O x)) k1
    simp only [map_smul, map_zero] at k2
    rw [hcv O p hp] at k2
    change s * 1 = 0 at k2
    rwa [mul_one] at k2

end Frames

/-! ### The collar -/

section Cylinder

variable (R : Type) [CommRing R] {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))}

/-- The target of the fibre identifications over the point `y`. -/
abbrev HomAt (n r : ℕ) {B : Type} [TopologicalSpace B] [ChartedSpace (VFC.Rn n) B]
    (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] (y : B) : Type :=
  vectorOrientation R r (E y) →ₗ[R] vectorOrientation R n (TangentFibre n B y)

/-- One end of the cylinder, over which the section is pulled back from `u`. -/
structure Collar (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))) where
  τ : Set.Icc (0 : ℝ) 1
  hτ : τ.val = 0 ∨ τ.val = 1
  u : ∀ y : B, E y
  hu : ∀ (y : B) (t : Set.Icc (0 : ℝ) 1), |t.val - τ.val| ≤ 1 / 3 → S (y, t) = u y

variable (C : Collar S)

/-- The point of the end segment at distance `a` from the end. -/
def seg (a : ℝ) : Set.Icc (0 : ℝ) 1 :=
  Set.projIcc 0 1 zero_le_one (if C.τ.val = 0 then a else 1 - a)

theorem continuous_seg : Continuous (seg C) := by
  unfold seg
  refine continuous_projIcc.comp ?_
  split_ifs
  · exact continuous_id
  · exact continuous_const.sub continuous_id

theorem dist_seg {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : |(seg C a).val - C.τ.val| = a := by
  unfold seg
  rcases C.hτ with h | h
  · rw [if_pos h, Set.projIcc_of_mem _ ⟨h0, h1⟩, h, sub_zero, abs_of_nonneg h0]
  · have hne : C.τ.val ≠ 0 := by rw [h]; exact one_ne_zero
    rw [if_neg hne, Set.projIcc_of_mem _ ⟨by linarith, by linarith⟩, h]
    change |1 - a - 1| = a
    rw [show (1 : ℝ) - a - 1 = -a by ring, abs_neg, abs_of_nonneg h0]

theorem interior_of_dist (t : Set.Icc (0 : ℝ) 1) (h0 : 0 < |t.val - C.τ.val|)
    (h1 : |t.val - C.τ.val| ≤ 1 / 3) : 0 < t.val ∧ t.val < 1 := by
  have ht := t.2
  rcases C.hτ with h | h
  · rw [h, sub_zero, abs_of_nonneg ht.1] at h0 h1
    exact ⟨h0, by linarith⟩
  · rw [h, abs_sub_comm, abs_of_nonneg (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t.val)] at h0 h1
    exact ⟨by linarith, by linarith⟩

/-- A zero of `u` gives zeros of `S` along the end segment. -/
def pt (y : B) (hy : C.u y = 0) (t : Set.Icc (0 : ℝ) 1) (ht : |t.val - C.τ.val| ≤ 1 / 3) :
    ↥(famZeros S) :=
  ⟨(y, t), (C.hu y t ht).trans hy⟩

theorem u_eq_zero (z : ↥(famZeros S)) (h : |z.val.2.val - C.τ.val| ≤ 1 / 3) :
    C.u z.val.1 = 0 :=
  (C.hu z.val.1 z.val.2 h).symm.trans z.2

/-- Product neighbourhoods of an end point. -/
theorem nbhd (W : Opens ↥(famZeros S)) (x : ↥(famZeros S)) (hx : x ∈ W) (hxt : x.val.2 = C.τ) :
    ∃ Y : Set B, IsOpen Y ∧ x.val.1 ∈ Y ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧
      ∀ z : ↥(famZeros S), z.val.1 ∈ Y → |z.val.2.val - C.τ.val| < δ → z ∈ W := by
  obtain ⟨V, hV, e⟩ := isOpen_induced_iff.mp W.2
  have hxV : x.val ∈ V := by
    have : x ∈ (Subtype.val ⁻¹' V : Set ↥(famZeros S)) := by
      rw [e]; exact hx
    exact this
  have hm : V ∈ 𝓝 (x.val.1, C.τ) := by
    rw [← hxt]
    exact hV.mem_nhds hxV
  obtain ⟨Y, Z, hY, hyY, hZ, hτZ, hsub⟩ := mem_nhds_prod_iff'.mp hm
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hZ C.τ hτZ
  refine ⟨Y, hY, hyY, min ε (1 / 4), lt_min hε (by norm_num), min_le_right _ _, ?_⟩
  intro z hzY hzd
  have hz' : z ∈ (Subtype.val ⁻¹' V : Set ↥(famZeros S)) := by
    refine hsub ⟨hzY, hball ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    exact lt_of_lt_of_le hzd (min_le_left _ _)
  rw [e] at hz'
  exact hz'

variable (O : GA.OrientationSystem ↥(famZeros S) R)
  (θ : ∀ x : ↥(famZeros S), 0 < x.val.2.val → x.val.2.val < 1 →
    (O.fiber x ≃ₗ[R] HomAt R n r E x.val.1))

/-- The continuity hypothesis on the interior identifications. -/
def InteriorContinuous : Prop :=
  ∀ (V : Opens B) (σ : homFamilies R n r (E := E) (ContinuousMap.id B) V)
    (x : ↥(famZeros S)), 0 < x.val.2.val → x.val.2.val < 1 → x.val.1 ∈ V →
    ∃ (N : Opens ↥(famZeros S)) (_ : x ∈ N) (a : O.openModule.obj N),
      ∀ (z : ↥(famZeros S)) (hz : z ∈ N),
        ∃ (h0 : 0 < z.val.2.val) (h1 : z.val.2.val < 1) (hV : z.val.1 ∈ V),
          θ z h0 h1 (HA.openGerm O.openModule N z hz a) = σ.1 ⟨z.val.1, hV⟩

/-- The interior identification evaluated on a section at a point of a segment. -/
def evalAt {U : Opens ↥(famZeros S)} (c : O.openModule.obj U) (y : B) (hy : C.u y = 0)
    (t : Set.Icc (0 : ℝ) 1) (ht : |t.val - C.τ.val| ≤ 1 / 3) (hi : 0 < t.val ∧ t.val < 1)
    (hU : pt C y hy t ht ∈ U) : HomAt R n r E y :=
  θ (pt C y hy t ht) hi.1 hi.2 (HA.openGerm O.openModule U _ hU c)

theorem evalAt_congr {U : Opens ↥(famZeros S)} (c : O.openModule.obj U) (y : B) (hy : C.u y = 0)
    (t t' : Set.Icc (0 : ℝ) 1) (e : t = t') (ht : |t.val - C.τ.val| ≤ 1 / 3)
    (hi : 0 < t.val ∧ t.val < 1) (hU : pt C y hy t ht ∈ U)
    (ht' : |t'.val - C.τ.val| ≤ 1 / 3) (hi' : 0 < t'.val ∧ t'.val < 1)
    (hU' : pt C y hy t' ht' ∈ U) :
    evalAt R C O θ c y hy t ht hi hU = evalAt R C O θ c y hy t' ht' hi' hU' := by
  subst e
  rfl

/-- The interior identification evaluated at distance `a` from the end. -/
def segValue {U : Opens ↥(famZeros S)} (c : O.openModule.obj U) (y : B) (hy : C.u y = 0)
    (a : ℝ) (ha0 : 0 < a) (ha : a ≤ 1 / 3)
    (hU : pt C y hy (seg C a) ((dist_seg C ha0.le (by linarith)).trans_le ha) ∈ U) :
    HomAt R n r E y :=
  have hd : |(seg C a).val - C.τ.val| = a := dist_seg C ha0.le (by linarith)
  evalAt R C O θ c y hy (seg C a) (hd.trans_le ha)
    (interior_of_dist C (seg C a) (by rw [hd]; exact ha0) (hd.trans_le ha)) hU

/-- Along the end segment the value on a fixed section is constant. -/
theorem segValue_const (hθ : InteriorContinuous R O θ) {U : Opens ↥(famZeros S)}
    (c : O.openModule.obj U) (y : B) (hy : C.u y = 0) (δ : ℝ) (hδ : δ ≤ 1 / 3)
    (hU : ∀ (t : Set.Icc (0 : ℝ) 1) (ht : |t.val - C.τ.val| ≤ 1 / 3),
      |t.val - C.τ.val| < δ → pt C y hy t ht ∈ U)
    (a b : ℝ) (ha : a ∈ Set.Ioo 0 δ) (hb : b ∈ Set.Ioo 0 δ) :
    segValue R C O θ c y hy a ha.1 (ha.2.le.trans hδ)
        (hU _ _ (by rw [dist_seg C ha.1.le (by linarith [ha.2])]; exact ha.2)) =
      segValue R C O θ c y hy b hb.1 (hb.2.le.trans hδ)
        (hU _ _ (by rw [dist_seg C hb.1.le (by linarith [hb.2])]; exact hb.2)) := by
  have hmem (q : Set.Ioo (0 : ℝ) δ) :
      |(seg C q.1).val - C.τ.val| = q.1 :=
    dist_seg C q.2.1.le (by linarith [q.2.2])
  let G : Set.Ioo (0 : ℝ) δ → HomAt R n r E y := fun q =>
    segValue R C O θ c y hy q.1 q.2.1 (q.2.2.le.trans hδ)
      (hU _ _ (by rw [hmem q]; exact q.2.2))
  have hcont : Continuous fun q : Set.Ioo (0 : ℝ) δ =>
      (pt C y hy (seg C q.1) ((hmem q).trans_le (q.2.2.le.trans hδ)) : ↥(famZeros S)) :=
    (Continuous.prod_mk continuous_const
      ((continuous_seg C).comp continuous_subtype_val)).subtype_mk _
  have hG : IsLocallyConstant G := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro q₀
    let z₀ : ↥(famZeros S) := pt C y hy (seg C q₀.1) ((hmem q₀).trans_le (q₀.2.2.le.trans hδ))
    have hi := interior_of_dist C (seg C q₀.1) (by rw [hmem q₀]; exact q₀.2.1)
      ((hmem q₀).trans_le (q₀.2.2.le.trans hδ))
    have hz₀U : z₀ ∈ U := hU _ _ (by rw [hmem q₀]; exact q₀.2.2)
    obtain ⟨V, hyV, β, hβ⟩ :=
      EulerData.Data.exists_homFamily R r n (E := E) y (G q₀)
    obtain ⟨N, hzN, b₀, hb₀⟩ := hθ V β z₀ hi.1 hi.2 hyV
    obtain ⟨_, _, _, h⟩ := hb₀ z₀ hzN
    have hgerm : HA.openGerm O.openModule (N ⊓ U) z₀ ⟨hzN, hz₀U⟩
          (O.openModule.res N (N ⊓ U) inf_le_left b₀) =
        HA.openGerm O.openModule (N ⊓ U) z₀ ⟨hzN, hz₀U⟩
          (O.openModule.res U (N ⊓ U) inf_le_right c) := by
      rw [HA.openGerm_res, HA.openGerm_res]
      apply (θ z₀ hi.1 hi.2).injective
      exact h.trans hβ
    obtain ⟨W, iW, hzW, hres⟩ := germ_eq O.openModule _ hgerm
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (W.2.mem_nhds hzW)] with q hq
    obtain ⟨_, _, _, h'⟩ := hb₀ _ (iW hq).1
    have e1 : HA.openGerm O.openModule U _ (iW hq).2 c =
        HA.openGerm O.openModule N _ (iW hq).1 b₀ := by
      rw [← HA.openGerm_res O.openModule (show N ⊓ U ≤ U from inf_le_right) _ (iW hq) c,
        ← HA.openGerm_res O.openModule iW _ hq
          (O.openModule.res U (N ⊓ U) inf_le_right c), ← hres,
        HA.openGerm_res, HA.openGerm_res]
    change θ _ _ _ (HA.openGerm O.openModule U _ (iW hq).2 c) = G q₀
    rw [e1]
    exact h'.trans hβ
  haveI : PreconnectedSpace (Set.Ioo (0 : ℝ) δ) :=
    Subtype.preconnectedSpace isPreconnected_Ioo
  exact hG.apply_eq_of_preconnectedSpace ⟨a, ha⟩ ⟨b, hb⟩

/-- The data chosen at an end point: a frame and a size of the collar segment. -/
structure EndData (x : ↥(famZeros S)) where
  U : Opens ↥(famZeros S)
  F : Frame O.openModule U
  hx : x ∈ U
  Y : Set B
  hY : IsOpen Y
  hyY : x.val.1 ∈ Y
  δ : ℝ
  hδ0 : 0 < δ
  hδ : δ ≤ 1 / 4
  hsub : ∀ z : ↥(famZeros S), z.val.1 ∈ Y → |z.val.2.val - C.τ.val| < δ → z ∈ U

theorem nonempty_endData (x : ↥(famZeros S)) (hx : x.val.2 = C.τ) :
    Nonempty (EndData R C O x) := by
  obtain ⟨U, hxU, ⟨e⟩⟩ := O.rankOne x
  obtain ⟨F⟩ := exists_frame O.sheaf e
  have hxU' : x ∈ DR.DualSheaf.img U ⊤ := ⟨⟨x, hxU⟩, trivial, rfl⟩
  obtain ⟨Y, hY, hyY, δ, hδ0, hδ, hsub⟩ := nbhd C _ x hxU' hx
  exact ⟨⟨_, F, hxU', Y, hY, hyY, δ, hδ0, hδ, hsub⟩⟩

variable {R C O}

theorem u_end (x : ↥(famZeros S)) (hx : x.val.2 = C.τ) : C.u x.val.1 = 0 :=
  u_eq_zero C x (by rw [hx, sub_self, abs_zero]; norm_num)

/-- The identification at an end point, copied from the segment. -/
def endEquiv (x : ↥(famZeros S)) (hx : x.val.2 = C.τ) (d : EndData R C O x) :
    O.fiber x ≃ₗ[R] HomAt R n r E x.val.1 :=
  have ha0 : 0 < d.δ / 2 := by linarith [d.hδ0]
  have ha : d.δ / 2 ≤ 1 / 3 := by linarith [d.hδ]
  have hd : |(seg C (d.δ / 2)).val - C.τ.val| = d.δ / 2 := dist_seg C ha0.le (by linarith)
  have hi := interior_of_dist C (seg C (d.δ / 2)) (by rw [hd]; exact ha0) (hd.trans_le ha)
  have hq : pt C x.val.1 (u_end x hx) (seg C (d.δ / 2)) (hd.trans_le ha) ∈ d.U :=
    d.hsub _ d.hyY (by
      change |(seg C (d.δ / 2)).val - C.τ.val| < d.δ
      rw [hd]; linarith [d.hδ0])
  (d.F.basis x d.hx).symm.trans ((d.F.basis _ hq).trans
    (θ (pt C x.val.1 (u_end x hx) (seg C (d.δ / 2)) (hd.trans_le ha)) hi.1 hi.2))

/-- The value of the end identification on the frame. -/
theorem endEquiv_frame (x : ↥(famZeros S)) (hx : x.val.2 = C.τ) (d : EndData R C O x)
    (hθ : InteriorContinuous R O θ) (t : Set.Icc (0 : ℝ) 1)
    (ht0 : 0 < |t.val - C.τ.val|) (ht : |t.val - C.τ.val| < d.δ) :
    ∃ (h13 : |t.val - C.τ.val| ≤ 1 / 3) (hi : 0 < t.val ∧ t.val < 1)
      (hz : pt C x.val.1 (u_end x hx) t h13 ∈ d.U),
      evalAt R C O θ d.F.c x.val.1 (u_end x hx) t h13 hi hz =
        endEquiv θ x hx d (HA.openGerm O.openModule d.U x d.hx d.F.c) := by
  have ha0 : 0 < d.δ / 2 := by linarith [d.hδ0]
  have h13 : |t.val - C.τ.val| ≤ 1 / 3 := by linarith [d.hδ]
  have hi := interior_of_dist C t ht0 h13
  have hz : pt C x.val.1 (u_end x hx) t h13 ∈ d.U := d.hsub _ d.hyY ht
  refine ⟨h13, hi, hz, ?_⟩
  have hbx : (d.F.basis x d.hx).symm (HA.openGerm O.openModule d.U x d.hx d.F.c) = 1 := by
    rw [LinearEquiv.symm_apply_eq, Frame.basis_apply, one_smul]
  have hseg : seg C |t.val - C.τ.val| = t := by
    unfold seg
    rcases C.hτ with h | h
    · rw [if_pos h, h, sub_zero, abs_of_nonneg t.2.1]
      exact Set.projIcc_val zero_le_one t
    · have hne : C.τ.val ≠ 0 := by rw [h]; exact one_ne_zero
      rw [if_neg hne, h, abs_sub_comm,
        abs_of_nonneg (by linarith [t.2.2] : (0 : ℝ) ≤ 1 - t.val),
        show (1 : ℝ) - (1 - t.val) = t.val by ring]
      exact Set.projIcc_val zero_le_one t
  have key := segValue_const R C O θ hθ d.F.c x.val.1 (u_end x hx) d.δ (by linarith [d.hδ])
    (fun s hs hsd => d.hsub _ d.hyY hsd) |t.val - C.τ.val| (d.δ / 2) ⟨ht0, ht⟩
    ⟨ha0, by linarith [d.hδ0]⟩
  have hsegd : |(seg C (d.δ / 2)).val - C.τ.val| < d.δ := by
    rw [dist_seg C ha0.le (by linarith [d.hδ])]; linarith [d.hδ0]
  have e1 : endEquiv θ x hx d (HA.openGerm O.openModule d.U x d.hx d.F.c) =
      segValue R C O θ d.F.c x.val.1 (u_end x hx) (d.δ / 2) ha0 (by linarith [d.hδ])
        (d.hsub _ d.hyY hsegd) := by
    unfold endEquiv segValue evalAt
    simp only [LinearEquiv.trans_apply]
    refine congrArg _ ((congrArg _ hbx).trans ?_)
    exact (Frame.basis_apply _ _ _ _).trans (one_smul R _)
  rw [e1, ← key]
  unfold segValue
  exact evalAt_congr R C O θ d.F.c x.val.1 (u_end x hx) _ _ hseg.symm _ _ _ _ _ _

/-! ### Continuity at the end points -/

theorem seg_dist (t : Set.Icc (0 : ℝ) 1) : seg C |t.val - C.τ.val| = t := by
  unfold seg
  rcases C.hτ with h | h
  · rw [if_pos h, h, sub_zero, abs_of_nonneg t.2.1]
    exact Set.projIcc_val zero_le_one t
  · have hne : C.τ.val ≠ 0 := by rw [h]; exact one_ne_zero
    rw [if_neg hne, h, abs_sub_comm,
      abs_of_nonneg (by linarith [t.2.2] : (0 : ℝ) ≤ 1 - t.val),
      show (1 : ℝ) - (1 - t.val) = t.val by ring]
    exact Set.projIcc_val zero_le_one t

/-- The data used at an end point. -/
def endData (x : ↥(famZeros S)) (hx : x.val.2 = C.τ) : EndData R C O x :=
  Classical.choice (nonempty_endData R C O x hx)

/-- Near an end point the interior identification of any section agrees with the end one. -/
theorem near_end (hθ : InteriorContinuous R O θ) (w : ↥(famZeros S)) (hw : w.val.2 = C.τ)
    {U' : Opens ↥(famZeros S)} (e : O.openModule.obj U') (hwU' : w ∈ U') :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : Set.Icc (0 : ℝ) 1, 0 < |t.val - C.τ.val| →
      |t.val - C.τ.val| < ε →
      ∃ (h13 : |t.val - C.τ.val| ≤ 1 / 3) (hi : 0 < t.val ∧ t.val < 1)
        (hU' : pt C w.val.1 (u_end w hw) t h13 ∈ U'),
        evalAt R C O θ e w.val.1 (u_end w hw) t h13 hi hU' =
          endEquiv θ w hw (endData w hw) (HA.openGerm O.openModule U' w hwU' e) := by
  set d : EndData R C O w := endData w hw
  set k : R := (d.F.basis w d.hx).symm (HA.openGerm O.openModule U' w hwU' e) with hkdef
  have hk : HA.openGerm O.openModule U' w hwU' e =
      k • HA.openGerm O.openModule d.U w d.hx d.F.c :=
    ((d.F.basis w d.hx).apply_symm_apply _).symm
  have hgerm : HA.openGerm O.openModule (U' ⊓ d.U) w ⟨hwU', d.hx⟩
        (O.openModule.res U' (U' ⊓ d.U) inf_le_left e) =
      HA.openGerm O.openModule (U' ⊓ d.U) w ⟨hwU', d.hx⟩
        (O.openModule.res d.U (U' ⊓ d.U) inf_le_right (k • d.F.c)) := by
    rw [HA.openGerm_res, HA.openGerm_res, map_smul]
    exact hk
  obtain ⟨M, i, hwM, hres⟩ := germ_eq O.openModule _ hgerm
  obtain ⟨Y, _, hyY, δ', hδ'0, _, hsub⟩ := nbhd C M w hwM hw
  refine ⟨min δ' d.δ, lt_min hδ'0 d.hδ0, fun t ht0 ht => ?_⟩
  obtain ⟨h13, hi, hz, heq⟩ := endEquiv_frame θ w hw d hθ t ht0
    (lt_of_lt_of_le ht (min_le_right _ _))
  have hqM : pt C w.val.1 (u_end w hw) t h13 ∈ M :=
    hsub _ hyY (lt_of_lt_of_le ht (min_le_left _ _))
  have hqU' : pt C w.val.1 (u_end w hw) t h13 ∈ U' := (i hqM).1
  refine ⟨h13, hi, hqU', ?_⟩
  have hg : HA.openGerm O.openModule U' _ hqU' e =
      k • HA.openGerm O.openModule d.U _ hz d.F.c := by
    have e1 : HA.openGerm O.openModule U' _ hqU' e = HA.openGerm O.openModule M _ hqM
        (O.openModule.res (U' ⊓ d.U) M i
          (O.openModule.res U' (U' ⊓ d.U) inf_le_left e)) := by
      rw [HA.openGerm_res, HA.openGerm_res]
    have e2 : HA.openGerm O.openModule M _ hqM
        (O.openModule.res (U' ⊓ d.U) M i
          (O.openModule.res d.U (U' ⊓ d.U) inf_le_right (k • d.F.c))) =
        k • HA.openGerm O.openModule d.U _ hz d.F.c := by
      rw [HA.openGerm_res, HA.openGerm_res, map_smul]
    rw [e1, hres]
    exact e2
  have h1 : evalAt R C O θ e w.val.1 (u_end w hw) t h13 hi hqU' =
      k • evalAt R C O θ d.F.c w.val.1 (u_end w hw) t h13 hi hz :=
    (congrArg _ hg).trans (LinearEquiv.map_smul _ k _)
  rw [h1, heq]
  exact (LinearEquiv.map_smul _ k _).symm.trans (congrArg _ hk.symm)

/-- Continuity of the extended identifications near an end point. -/
theorem locally_end (hθ : InteriorContinuous R O θ)
    (θ' : ∀ w : ↥(famZeros S), O.fiber w ≃ₗ[R] HomAt R n r E w.val.1)
    (hint : ∀ (w : ↥(famZeros S)) (h0 : 0 < w.val.2.val) (h1 : w.val.2.val < 1),
      θ' w = θ w h0 h1)
    (hend : ∀ (w : ↥(famZeros S)) (hw : w.val.2 = C.τ),
      θ' w = endEquiv θ w hw (endData w hw))
    (V : Opens B) (σ : homFamilies R n r (E := E) (ContinuousMap.id B) V)
    (x : ↥(famZeros S)) (hx : x.val.2 = C.τ) (hxV : x.val.1 ∈ V) :
    ∃ (N : Opens ↥(famZeros S)) (_ : x ∈ N) (a : O.openModule.obj N),
      ∀ (w : ↥(famZeros S)) (hw : w ∈ N) (hwV : w.val.1 ∈ V),
        θ' w (HA.openGerm O.openModule N w hw a) = σ.1 ⟨w.val.1, hwV⟩ := by
  set d : EndData R C O x := endData x hx
  set k : R := (d.F.basis x d.hx).symm ((θ' x).symm (σ.1 ⟨x.val.1, hxV⟩)) with hkdef
  set a : O.openModule.obj d.U := k • d.F.c with hadef
  have hax : θ' x (HA.openGerm O.openModule d.U x d.hx a) = σ.1 ⟨x.val.1, hxV⟩ := by
    have h : HA.openGerm O.openModule d.U x d.hx a = (θ' x).symm (σ.1 ⟨x.val.1, hxV⟩) := by
      rw [hadef, map_smul]
      exact (d.F.basis x d.hx).apply_symm_apply _
    exact (congrArg (θ' x) h).trans ((θ' x).apply_symm_apply _)
  obtain ⟨ε, hε, hB⟩ := near_end θ hθ x hx a d.hx
  set ρ : ℝ := min ε d.δ / 2 with hρdef
  have hρ0 : 0 < ρ := by
    have := lt_min hε d.hδ0
    linarith
  have hρε : ρ < ε := by
    have := min_le_left ε d.δ
    linarith
  have hρδ : ρ < d.δ := by
    have := min_le_right ε d.δ
    linarith
  have hρd : |(seg C ρ).val - C.τ.val| = ρ := dist_seg C hρ0.le (by linarith [d.hδ])
  obtain ⟨h13, hi, hqU, hq⟩ := hB (seg C ρ) (by rw [hρd]; exact hρ0) (by rw [hρd]; exact hρε)
  have hq' : evalAt R C O θ a x.val.1 (u_end x hx) (seg C ρ) h13 hi hqU =
      σ.1 ⟨x.val.1, hxV⟩ :=
    hq.trans ((DFunLike.congr_fun (hend x hx).symm _).trans hax)
  obtain ⟨N, hqN, b, hb⟩ := hθ V σ (pt C x.val.1 (u_end x hx) (seg C ρ) h13) hi.1 hi.2 hxV
  have hgerm : HA.openGerm O.openModule (N ⊓ d.U) _ ⟨hqN, hqU⟩
        (O.openModule.res N (N ⊓ d.U) inf_le_left b) =
      HA.openGerm O.openModule (N ⊓ d.U) _ ⟨hqN, hqU⟩
        (O.openModule.res d.U (N ⊓ d.U) inf_le_right a) := by
    rw [HA.openGerm_res, HA.openGerm_res]
    apply (θ _ hi.1 hi.2).injective
    obtain ⟨_, _, _, h⟩ := hb _ hqN
    exact h.trans hq'.symm
  obtain ⟨M, i, hqM, hres⟩ := germ_eq O.openModule _ hgerm
  obtain ⟨V2, hV2, e2⟩ := isOpen_induced_iff.mp M.2
  let Y2 : Set B := (fun y => (y, seg C ρ)) ⁻¹' V2
  have hY2 : IsOpen Y2 := hV2.preimage (Continuous.prod_mk continuous_id continuous_const)
  have hxY2 : x.val.1 ∈ Y2 := by
    have : pt C x.val.1 (u_end x hx) (seg C ρ) h13 ∈
        (Subtype.val ⁻¹' V2 : Set ↥(famZeros S)) := by
      rw [e2]; exact hqM
    exact this
  have hpr1 : Continuous fun w : ↥(famZeros S) => w.val.1 :=
    continuous_fst.comp continuous_subtype_val
  have hpr2 : Continuous fun w : ↥(famZeros S) => |w.val.2.val - C.τ.val| :=
    continuous_abs.comp
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).sub
        continuous_const)
  let N' : Opens ↥(famZeros S) :=
    ⟨(((fun w : ↥(famZeros S) => w.val.1) ⁻¹' Y2 ∩ (fun w => w.val.1) ⁻¹' d.Y) ∩
        {w | |w.val.2.val - C.τ.val| < d.δ}) ∩ (d.U : Set ↥(famZeros S)),
      (((hY2.preimage hpr1).inter (d.hY.preimage hpr1)).inter
        (isOpen_lt hpr2 continuous_const)).inter d.U.2⟩
  have hN' : N' ≤ d.U := fun _ h => h.2
  have hxN' : x ∈ N' := by
    refine ⟨⟨⟨hxY2, d.hyY⟩, ?_⟩, d.hx⟩
    show |x.val.2.val - C.τ.val| < d.δ
    rw [hx, sub_self, abs_zero]
    exact d.hδ0
  refine ⟨N', hxN', O.openModule.res d.U N' hN' a, fun w hw hwV => ?_⟩
  rw [HA.openGerm_res]
  obtain ⟨⟨⟨hwY2, hwY⟩, hwδ⟩, hwU⟩ := hw
  change |w.val.2.val - C.τ.val| < d.δ at hwδ
  have hu : C.u w.val.1 = 0 := u_eq_zero C w (by linarith [d.hδ])
  have hq'M : pt C w.val.1 hu (seg C ρ) h13 ∈ M := by
    have : pt C w.val.1 hu (seg C ρ) h13 ∈ (Subtype.val ⁻¹' V2 : Set ↥(famZeros S)) := hwY2
    rw [e2] at this
    exact this
  have hσ1 : evalAt R C O θ a w.val.1 hu (seg C ρ) h13 hi (i hq'M).2 =
      σ.1 ⟨w.val.1, hwV⟩ := by
    obtain ⟨_, _, _, h⟩ := hb _ (i hq'M).1
    have hg : HA.openGerm O.openModule d.U _ (i hq'M).2 a =
        HA.openGerm O.openModule N _ (i hq'M).1 b := by
      have e1 : HA.openGerm O.openModule M _ hq'M (O.openModule.res (N ⊓ d.U) M i
            (O.openModule.res d.U (N ⊓ d.U) inf_le_right a)) =
          HA.openGerm O.openModule d.U _ (i hq'M).2 a := by
        rw [HA.openGerm_res, HA.openGerm_res]
      have e3 : HA.openGerm O.openModule M _ hq'M (O.openModule.res (N ⊓ d.U) M i
            (O.openModule.res N (N ⊓ d.U) inf_le_left b)) =
          HA.openGerm O.openModule N _ (i hq'M).1 b := by
        rw [HA.openGerm_res, HA.openGerm_res]
      rw [← e1, ← hres]
      exact e3
    exact (congrArg _ hg).trans h
  have hsm (t : Set.Icc (0 : ℝ) 1) (h13t : |t.val - C.τ.val| ≤ 1 / 3)
      (hit : 0 < t.val ∧ t.val < 1) (htU : pt C w.val.1 hu t h13t ∈ d.U) :
      evalAt R C O θ a w.val.1 hu t h13t hit htU =
        k • evalAt R C O θ d.F.c w.val.1 hu t h13t hit htU :=
    (congrArg _ (map_smul (HA.openGerm O.openModule d.U _ htU).hom k d.F.c)).trans
      (LinearEquiv.map_smul _ k _)
  have hseg (t : Set.Icc (0 : ℝ) 1) (ht0 : 0 < |t.val - C.τ.val|)
      (htδ : |t.val - C.τ.val| < d.δ) :
      ∃ (h13t : |t.val - C.τ.val| ≤ 1 / 3) (hit : 0 < t.val ∧ t.val < 1)
        (htU : pt C w.val.1 hu t h13t ∈ d.U),
        evalAt R C O θ a w.val.1 hu t h13t hit htU = σ.1 ⟨w.val.1, hwV⟩ := by
    have h13t : |t.val - C.τ.val| ≤ 1 / 3 := by linarith [d.hδ]
    have hit := interior_of_dist C t ht0 h13t
    have htU : pt C w.val.1 hu t h13t ∈ d.U := d.hsub _ hwY htδ
    refine ⟨h13t, hit, htU, ?_⟩
    rw [← hσ1, hsm, hsm]
    congr 1
    have hc := segValue_const R C O θ hθ d.F.c w.val.1 hu d.δ (by linarith [d.hδ])
      (fun s hs hsd => d.hsub _ hwY hsd) |t.val - C.τ.val| ρ ⟨ht0, htδ⟩ ⟨hρ0, hρδ⟩
    unfold segValue at hc
    refine (evalAt_congr R C O θ d.F.c w.val.1 hu _ _ (seg_dist t).symm
      _ _ _ ?_ ?_ ?_).trans (hc.trans rfl)
    · rw [seg_dist]; exact h13t
    · rw [seg_dist]; exact hit
    · have : pt C w.val.1 hu (seg C |t.val - C.τ.val|) (by rw [seg_dist]; exact h13t) =
          pt C w.val.1 hu t h13t := Subtype.ext (by
        change (w.val.1, seg C |t.val - C.τ.val|) = (w.val.1, t)
        rw [seg_dist])
      rw [this]; exact htU
  by_cases hwτ : w.val.2 = C.τ
  · obtain ⟨ε', hε', hB'⟩ := near_end θ hθ w hwτ a hwU
    have hρ'0 : 0 < min ε' d.δ / 2 := by
      have := lt_min hε' d.hδ0
      linarith
    have hρ'ε : min ε' d.δ / 2 < ε' := by
      have := min_le_left ε' d.δ
      linarith
    have hρ'δ : min ε' d.δ / 2 < d.δ := by
      have := min_le_right ε' d.δ
      linarith
    have hd' : |(seg C (min ε' d.δ / 2)).val - C.τ.val| = min ε' d.δ / 2 :=
      dist_seg C hρ'0.le (by linarith [d.hδ])
    obtain ⟨_, _, _, h2⟩ := hB' (seg C (min ε' d.δ / 2)) (by rw [hd']; exact hρ'0)
      (by rw [hd']; exact hρ'ε)
    obtain ⟨_, _, _, h3⟩ := hseg (seg C (min ε' d.δ / 2)) (by rw [hd']; exact hρ'0)
      (by rw [hd']; exact hρ'δ)
    exact (DFunLike.congr_fun (hend w hwτ) _).trans (h2.symm.trans h3)
  · have hd : 0 < |w.val.2.val - C.τ.val| :=
      abs_pos.2 (sub_ne_zero.2 fun h => hwτ (Subtype.ext h))
    have hiw := interior_of_dist C w.val.2 hd (by linarith [d.hδ])
    obtain ⟨_, _, _, h3⟩ := hseg w.val.2 hd hwδ
    exact (DFunLike.congr_fun (hint w hiw.1 hiw.2) _).trans h3

end Cylinder

/-! ### The statement -/

theorem proved : ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] [T2Space B]
    [MetrizableSpace B] (n r : ℕ)
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (s s' : VFC.Sec n r E)
    (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))),
    IsCylCollar S s s' →
  ∀ (O : GA.OrientationSystem ↥(famZeros S) R)
    (θ : ∀ x : ↥(famZeros S), 0 < x.val.2.val → x.val.2.val < 1 →
      (O.fiber x ≃ₗ[R] (vectorOrientation R r (E x.val.1) →ₗ[R]
        vectorOrientation R n (TangentFibre n B x.val.1)))),
    (∀ (V : Opens B) (σ : homFamilies R n r (E := E) (ContinuousMap.id B) V)
      (x : ↥(famZeros S)), 0 < x.val.2.val → x.val.2.val < 1 → x.val.1 ∈ V →
      ∃ (N : Opens ↥(famZeros S)) (_ : x ∈ N) (a : O.openModule.obj N),
        ∀ (z : ↥(famZeros S)) (hz : z ∈ N),
          ∃ (h0 : 0 < z.val.2.val) (h1 : z.val.2.val < 1) (hV : z.val.1 ∈ V),
            θ z h0 h1 (HA.openGerm O.openModule N z hz a) = σ.1 ⟨z.val.1, hV⟩) →
    ∃ θ' : CylFibreComparison R S O,
      (∀ (x : ↥(famZeros S)) (h0 : 0 < x.val.2.val) (h1 : x.val.2.val < 1), θ' x = θ x h0 h1) ∧
      IsCylStalkComparison R S O θ' := by
  intro R _ B _ _ _ n r _ _ E _ _ _ _ _ _ _ s s' S hcol O θ hθ
  let C0 : Collar S :=
    { τ := ⟨0, le_rfl, zero_le_one⟩
      hτ := Or.inl rfl
      u := fun y => s y
      hu := fun y t ht => hcol.1 y t (by
        have h : |t.val - 0| ≤ 1 / 3 := ht
        rwa [sub_zero, abs_of_nonneg t.2.1] at h) }
  let C1 : Collar S :=
    { τ := ⟨1, zero_le_one, le_rfl⟩
      hτ := Or.inr rfl
      u := fun y => s' y
      hu := fun y t ht => hcol.2 y t (by
        have h : |t.val - 1| ≤ 1 / 3 := ht
        have := (abs_le.mp h).1
        linarith) }
  have hpos (x : ↥(famZeros S)) (h : ¬ x.val.2 = C0.τ) : 0 < x.val.2.val :=
    lt_of_le_of_ne x.val.2.2.1 fun e => h (Subtype.ext e.symm)
  have hlt (x : ↥(famZeros S)) (h : ¬ x.val.2 = C1.τ) : x.val.2.val < 1 :=
    lt_of_le_of_ne x.val.2.2.2 fun e => h (Subtype.ext e)
  let θ' : CylFibreComparison R S O := fun x =>
    if h0 : x.val.2 = C0.τ then endEquiv (C := C0) θ x h0 (endData (C := C0) x h0)
    else if h1 : x.val.2 = C1.τ then endEquiv (C := C1) θ x h1 (endData (C := C1) x h1)
    else θ x (hpos x h0) (hlt x h1)
  have hint (w : ↥(famZeros S)) (h0 : 0 < w.val.2.val) (h1 : w.val.2.val < 1) :
      θ' w = θ w h0 h1 := by
    have n0 : ¬ w.val.2 = C0.τ := fun h => by
      rw [h] at h0
      exact lt_irrefl (0 : ℝ) h0
    have n1 : ¬ w.val.2 = C1.τ := fun h => by
      rw [h] at h1
      exact lt_irrefl (1 : ℝ) h1
    exact (dif_neg n0).trans (dif_neg n1)
  have hend0 (w : ↥(famZeros S)) (hw : w.val.2 = C0.τ) :
      θ' w = endEquiv (C := C0) θ w hw (endData (C := C0) w hw) := dif_pos hw
  have hend1 (w : ↥(famZeros S)) (hw : w.val.2 = C1.τ) :
      θ' w = endEquiv (C := C1) θ w hw (endData (C := C1) w hw) := by
    have n0 : ¬ w.val.2 = C0.τ := fun h =>
      zero_ne_one (α := ℝ) (congrArg Subtype.val (h.symm.trans hw))
    exact (dif_neg n0).trans (dif_pos hw)
  refine ⟨θ', hint, fun V σ x hxV => ?_⟩
  have K (z : ↥(famZeros S)) (hz : z.val.1 ∈ V) :
      ∃ (N : Opens ↥(famZeros S)) (_ : z ∈ N) (a : O.openModule.obj N),
        ∀ (w : ↥(famZeros S)) (hw : w ∈ N) (hwV : w.val.1 ∈ V),
          θ' w (HA.openGerm O.openModule N w hw a) = σ.1 ⟨w.val.1, hwV⟩ := by
    by_cases h0 : z.val.2 = C0.τ
    · exact locally_end (C := C0) θ hθ θ' hint hend0 V σ z h0 hz
    by_cases h1 : z.val.2 = C1.τ
    · exact locally_end (C := C1) θ hθ θ' hint hend1 V σ z h1 hz
    obtain ⟨N, hzN, b, hb⟩ := hθ V σ z (hpos z h0) (hlt z h1) hz
    refine ⟨N, hzN, b, fun w hw hwV => ?_⟩
    obtain ⟨h0w, h1w, _, h⟩ := hb w hw
    exact (DFunLike.congr_fun (hint w h0w h1w) _).trans h
  let fam : HA.germSections O.openModule (preOpen (cylZeroBase S) V) :=
    ⟨fun z => (θ' z.val).symm (σ.1 ⟨z.val.val.1, z.property⟩), fun z => by
      obtain ⟨N, hzN, a, ha⟩ := K z.val z.property
      refine ⟨N, hzN, a, fun w hw => ?_⟩
      exact (θ' w.val).symm_apply_eq.mpr (ha w.val hw w.property).symm⟩
  obtain ⟨a, ha⟩ := DR.DualSheaf.germFamily_surjective O.sheaf _ fam
  refine ⟨V, le_rfl, hxV, a, fun z hz => ?_⟩
  have h : HA.openGerm O.openModule (preOpen (cylZeroBase S) V) z hz a =
      (θ' z).symm (σ.1 ⟨z.val.1, hz⟩) :=
    congrArg (fun f => f.val ⟨z, hz⟩) ha
  exact (congrArg (θ' z) h).trans ((θ' z).apply_symm_apply _)

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueCollar
end
