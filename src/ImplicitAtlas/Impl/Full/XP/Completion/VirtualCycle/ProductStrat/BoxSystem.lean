import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata.Orientation

/-!
# External tensor products of integral orientation systems

For rank-one systems `O₁` on `Y₁`, `O₂` on `Y₂` and continuous maps `f : Z → Y₁`, `g : Z → Y₂`, the
system on `Z` with fibres `O₁ (f z) ⊗ O₂ (g z)` whose sections are locally germs of
`O₁(V₁) ⊗ O₂(V₂)` is again a rank-one local system.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2000000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite Set Function
open ImplicitAtlas ImplicitAtlas.Full
open scoped TensorProduct

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.ProductStrat

open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata

variable {R : Type} [CommRing R] {Y₁ Y₂ Z : Type} [TopologicalSpace Y₁] [TopologicalSpace Y₂] [TopologicalSpace Z]
  (O₁ : GA.OrientationSystem Y₁ R) (O₂ : GA.OrientationSystem Y₂ R) (f : Z → Y₁) (g : Z → Y₂)

/-- The germ map of the tensor product of two sections. -/
def tgerm {V₁ : Opens Y₁} {V₂ : Opens Y₂} {y₁ : Y₁} {y₂ : Y₂} (h₁ : y₁ ∈ V₁) (h₂ : y₂ ∈ V₂) :
    O₁.openModule.obj V₁ ⊗[R] O₂.openModule.obj V₂ →ₗ[R] O₁.fiber y₁ ⊗[R] O₂.fiber y₂ :=
  TensorProduct.map (HA.openGerm O₁.openModule V₁ y₁ h₁).hom
    (HA.openGerm O₂.openModule V₂ y₂ h₂).hom

theorem tgerm_tmul {V₁ : Opens Y₁} {V₂ : Opens Y₂} {y₁ : Y₁} {y₂ : Y₂} (h₁ : y₁ ∈ V₁)
    (h₂ : y₂ ∈ V₂) (a : O₁.openModule.obj V₁) (b : O₂.openModule.obj V₂) :
    tgerm O₁ O₂ h₁ h₂ (a ⊗ₜ[R] b) =
      HA.openGerm O₁.openModule V₁ y₁ h₁ a ⊗ₜ[R] HA.openGerm O₂.openModule V₂ y₂ h₂ b := rfl

/-- Restriction of a tensor product of sections. -/
def tres {V₁ W₁ : Opens Y₁} {V₂ W₂ : Opens Y₂} (h₁ : W₁ ≤ V₁) (h₂ : W₂ ≤ V₂) :
    O₁.openModule.obj V₁ ⊗[R] O₂.openModule.obj V₂ →ₗ[R]
      O₁.openModule.obj W₁ ⊗[R] O₂.openModule.obj W₂ :=
  TensorProduct.map (O₁.openModule.res V₁ W₁ h₁).hom (O₂.openModule.res V₂ W₂ h₂).hom

theorem tgerm_res {V₁ W₁ : Opens Y₁} {V₂ W₂ : Opens Y₂} (h₁ : W₁ ≤ V₁) (h₂ : W₂ ≤ V₂)
    {y₁ : Y₁} {y₂ : Y₂} (m₁ : y₁ ∈ W₁) (m₂ : y₂ ∈ W₂)
    (w : O₁.openModule.obj V₁ ⊗[R] O₂.openModule.obj V₂) :
    tgerm O₁ O₂ m₁ m₂ (tres O₁ O₂ h₁ h₂ w) = tgerm O₁ O₂ (h₁ m₁) (h₂ m₂) w := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b =>
    show tgerm O₁ O₂ m₁ m₂ (O₁.openModule.res V₁ W₁ h₁ a ⊗ₜ[R] O₂.openModule.res V₂ W₂ h₂ b) = _
    rw [tgerm_tmul, tgerm_tmul, HA.openGerm_res, HA.openGerm_res]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Families of fibre elements locally represented by sections on the factors. -/
def boxRep (U : Opens Z) (s : ∀ z : U, O₁.fiber (f z.val) ⊗[R] O₂.fiber (g z.val)) : Prop :=
  ∀ z : U, ∃ (V₁ : Opens Y₁) (V₂ : Opens Y₂)
    (w : O₁.openModule.obj V₁ ⊗[R] O₂.openModule.obj V₂) (W : Opens Z), z.val ∈ W ∧
    ∀ z' : U, z'.val ∈ W → ∃ (h₁ : f z'.val ∈ V₁) (h₂ : g z'.val ∈ V₂),
      s z' = tgerm O₁ O₂ h₁ h₂ w

def boxSub (U : Opens Z) :
    Submodule R (∀ z : U, O₁.fiber (f z.val) ⊗[R] O₂.fiber (g z.val)) where
  carrier := {s | boxRep O₁ O₂ f g U s}
  zero_mem' := fun _ => ⟨⊤, ⊤, 0, ⊤, trivial, fun _ _ => ⟨trivial, trivial, by
    rw [map_zero]; rfl⟩⟩
  add_mem' := by
    intro s t hs ht z
    obtain ⟨V₁, V₂, a, W, hz, h⟩ := hs z
    obtain ⟨V₁', V₂', b, W', hz', h'⟩ := ht z
    refine ⟨V₁ ⊓ V₁', V₂ ⊓ V₂', tres O₁ O₂ inf_le_left inf_le_left a +
      tres O₁ O₂ inf_le_right inf_le_right b, W ⊓ W', ⟨hz, hz'⟩, fun z'' hz'' => ?_⟩
    obtain ⟨h1, h2, e1⟩ := h z'' hz''.1
    obtain ⟨h3, h4, e2⟩ := h' z'' hz''.2
    refine ⟨⟨h1, h3⟩, ⟨h2, h4⟩, ?_⟩
    rw [Pi.add_apply, map_add, tgerm_res, tgerm_res, e1, e2]
  smul_mem' := by
    intro r s hs z
    obtain ⟨V₁, V₂, a, W, hz, h⟩ := hs z
    refine ⟨V₁, V₂, r • a, W, hz, fun z' hz' => ?_⟩
    obtain ⟨h1, h2, e1⟩ := h z' hz'
    refine ⟨h1, h2, ?_⟩
    rw [Pi.smul_apply, map_smul, e1]

def boxRes {U V : Opens Z} (h : V ≤ U) : boxSub O₁ O₂ f g U →ₗ[R] boxSub O₁ O₂ f g V where
  toFun s := ⟨fun z => s.val ⟨z.val, h z.property⟩, by
    intro z
    obtain ⟨V₁, V₂, a, W, hz, e⟩ := s.property ⟨z.val, h z.property⟩
    exact ⟨V₁, V₂, a, W, hz, fun z' hz' => e ⟨z'.val, h z'.property⟩ hz'⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def boxModule : HA.OpenModule R Z where
  obj U := ModuleCat.of R (boxSub O₁ O₂ f g U)
  res _ _ h := ModuleCat.ofHom (boxRes O₁ O₂ f g h)
  res_id _ := rfl
  res_comp _ _ _ _ _ := rfl

theorem box_sheaf : HA.OpenSheafCondition (boxModule O₁ O₂ f g) := by
  classical
  intro A U s hcomp
  have hmem : ∀ z : (⨆ a, U a : Opens Z), ∃ a, z.val ∈ U a := fun z => Opens.mem_iSup.1 z.property
  have hagree : ∀ a b (z : Z) (ha : z ∈ U a) (hb : z ∈ U b),
      (s a : boxSub O₁ O₂ f g (U a)).val ⟨z, ha⟩ =
        (s b : boxSub O₁ O₂ f g (U b)).val ⟨z, hb⟩ := by
    intro a b z ha hb
    exact congrArg (fun t : boxSub O₁ O₂ f g (U a ⊓ U b) => t.val ⟨z, ⟨ha, hb⟩⟩) (hcomp a b)
  let t : ∀ z : (⨆ a, U a : Opens Z), O₁.fiber (f z.val) ⊗[R] O₂.fiber (g z.val) := fun z =>
    (s (hmem z).choose : boxSub O₁ O₂ f g _).val ⟨z.val, (hmem z).choose_spec⟩
  have ht : ∀ a (z : Z) (hz : z ∈ U a) (hz' : z ∈ (⨆ a, U a : Opens Z)),
      t ⟨z, hz'⟩ = (s a : boxSub O₁ O₂ f g (U a)).val ⟨z, hz⟩ :=
    fun a z hz _ => hagree _ _ z _ hz
  have htrep : boxRep O₁ O₂ f g (⨆ a, U a) t := by
    intro z
    obtain ⟨a, ha⟩ := hmem z
    obtain ⟨V₁, V₂, b, W, hzW, h⟩ := (s a : boxSub O₁ O₂ f g (U a)).property ⟨z.val, ha⟩
    refine ⟨V₁, V₂, b, W ⊓ U a, ⟨hzW, ha⟩, fun z' hz' => ?_⟩
    obtain ⟨h1, h2, e1⟩ := h ⟨z'.val, hz'.2⟩ hz'.1
    exact ⟨h1, h2, (ht a z'.val hz'.2 z'.property).trans e1⟩
  refine ⟨(⟨t, htrep⟩ : boxSub O₁ O₂ f g (⨆ a, U a)), fun a => ?_, fun t' ht' => ?_⟩
  · apply Subtype.ext
    funext z
    exact ht a z.val z.property _
  · apply Subtype.ext
    funext z
    obtain ⟨a, ha⟩ := hmem z
    have h := congrArg (fun w : boxSub O₁ O₂ f g (U a) => w.val ⟨z.val, ha⟩) (ht' a)
    exact h.trans (ht a z.val ha z.property).symm

def boxEvalCocone (z : Z) : Cocone (HA.openAroundDiagram (boxModule O₁ O₂ f g) {z}) where
  pt := ModuleCat.of R (O₁.fiber (f z) ⊗[R] O₂.fiber (g z))
  ι :=
    { app := fun U => ModuleCat.ofHom (X := boxSub O₁ O₂ f g U.unop.val)
        { toFun := fun s => s.val ⟨z, Set.singleton_subset_iff.1 U.unop.property⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      naturality := fun _ _ _ => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        rfl }

def boxEval (z : Z) :
    HA.openStalk (boxModule O₁ O₂ f g) z →ₗ[R] O₁.fiber (f z) ⊗[R] O₂.fiber (g z) :=
  (colimit.desc _ (boxEvalCocone O₁ O₂ f g z)).hom

theorem boxEval_germ (z : Z) (U : Opens Z) (hz : z ∈ U) (s : boxSub O₁ O₂ f g U) :
    boxEval O₁ O₂ f g z (HA.openGerm (boxModule O₁ O₂ f g) U z hz s) = s.val ⟨z, hz⟩ := by
  have h := ConcreteCategory.congr_hom
    (colimit.ι_desc (boxEvalCocone O₁ O₂ f g z) (op ⟨U, Set.singleton_subset_iff.mpr hz⟩)) s
  exact h

/-- The section induced by a tensor product of sections on the factors. -/
def boxOfSection (V₁ : Opens Y₁) (V₂ : Opens Y₂)
    (w : O₁.openModule.obj V₁ ⊗[R] O₂.openModule.obj V₂) (U : Opens Z)
    (h₁ : ∀ z ∈ U, f z ∈ V₁) (h₂ : ∀ z ∈ U, g z ∈ V₂) : boxSub O₁ O₂ f g U :=
  ⟨fun z => tgerm O₁ O₂ (h₁ z.val z.property) (h₂ z.val z.property) w,
    fun _ => ⟨V₁, V₂, w, U, Subtype.property _,
      fun z' _ => ⟨h₁ z'.val z'.property, h₂ z'.val z'.property, rfl⟩⟩⟩

/-! ### Local frames -/

/-- A local generator of a rank-one system. -/
def IsFrame {Y : Type} [TopologicalSpace Y] (O : GA.OrientationSystem Y R) (V : Opens Y)
    (σ : O.openModule.obj V) : Prop :=
  ∀ (y : Y) (hy : y ∈ V),
    Function.Bijective (fun r : R => r • HA.openGerm O.openModule V y hy σ)

/-- Near a point every section is a constant multiple of a local frame. -/
theorem frame_coeff {Y : Type} [TopologicalSpace Y] (O : GA.OrientationSystem Y R)
    {V V' : Opens Y} {σ : O.openModule.obj V} (hσ : IsFrame O V σ) (a : O.openModule.obj V')
    (y : Y) (hy : y ∈ V) (hy' : y ∈ V') :
    ∃ (c : R) (W : Opens Y), y ∈ W ∧ ∀ (y' : Y) (hW : y' ∈ W),
      ∃ (h' : y' ∈ V') (h : y' ∈ V),
        HA.openGerm O.openModule V' y' h' a = c • HA.openGerm O.openModule V y' h σ := by
  obtain ⟨c, hc⟩ := (hσ y hy).2 (HA.openGerm O.openModule V' y hy' a)
  have h0 : HA.openGerm O.openModule V' y hy' a = HA.openGerm O.openModule V y hy (c • σ) :=
    hc.symm.trans (map_smul (HA.openGerm O.openModule V y hy).hom c σ).symm
  obtain ⟨W, hyW, i₁, i₂, h⟩ := germ_eq_local O.openModule a (c • σ) y hy' hy h0
  refine ⟨c, W, hyW, fun y' hW => ⟨i₁ hW, i₂ hW, ?_⟩⟩
  have h1 := congrArg (HA.openGerm O.openModule W y' hW) h
  rw [HA.openGerm_res, HA.openGerm_res] at h1
  exact h1.trans (map_smul (HA.openGerm O.openModule V y' (i₂ hW)).hom c σ)

/-- Near a point every tensor product of sections is a constant multiple of the product frame. -/
theorem tframe_coeff {V₁ V₁' : Opens Y₁} {V₂ V₂' : Opens Y₂} {σ₁ : O₁.openModule.obj V₁}
    {σ₂ : O₂.openModule.obj V₂} (h₁ : IsFrame O₁ V₁ σ₁) (h₂ : IsFrame O₂ V₂ σ₂)
    (w : O₁.openModule.obj V₁' ⊗[R] O₂.openModule.obj V₂') (y₁ : Y₁) (y₂ : Y₂)
    (m₁ : y₁ ∈ V₁) (m₁' : y₁ ∈ V₁') (m₂ : y₂ ∈ V₂) (m₂' : y₂ ∈ V₂') :
    ∃ (c : R) (W₁ : Opens Y₁) (W₂ : Opens Y₂), y₁ ∈ W₁ ∧ y₂ ∈ W₂ ∧
      ∀ (z₁ : Y₁) (z₂ : Y₂), z₁ ∈ W₁ → z₂ ∈ W₂ →
        ∃ (a₁' : z₁ ∈ V₁') (a₂' : z₂ ∈ V₂') (a₁ : z₁ ∈ V₁) (a₂ : z₂ ∈ V₂),
          tgerm O₁ O₂ a₁' a₂' w = c • tgerm O₁ O₂ a₁ a₂ (σ₁ ⊗ₜ[R] σ₂) := by
  induction w using TensorProduct.induction_on with
  | zero =>
    refine ⟨0, V₁ ⊓ V₁', V₂ ⊓ V₂', ⟨m₁, m₁'⟩, ⟨m₂, m₂'⟩, fun z₁ z₂ k₁ k₂ =>
      ⟨k₁.2, k₂.2, k₁.1, k₂.1, ?_⟩⟩
    rw [map_zero, zero_smul]
  | tmul a b =>
    obtain ⟨c₁, W₁, n₁, e₁⟩ := frame_coeff O₁ h₁ a y₁ m₁ m₁'
    obtain ⟨c₂, W₂, n₂, e₂⟩ := frame_coeff O₂ h₂ b y₂ m₂ m₂'
    refine ⟨c₁ * c₂, W₁, W₂, n₁, n₂, fun z₁ z₂ k₁ k₂ => ?_⟩
    obtain ⟨p', p, ea⟩ := e₁ z₁ k₁
    obtain ⟨q', q, eb⟩ := e₂ z₂ k₂
    refine ⟨p', q', p, q, ?_⟩
    rw [tgerm_tmul, tgerm_tmul, ea, eb, TensorProduct.smul_tmul_smul]
  | add x y hx hy =>
    obtain ⟨c, W₁, W₂, n₁, n₂, e⟩ := hx
    obtain ⟨c', W₁', W₂', n₁', n₂', e'⟩ := hy
    refine ⟨c + c', W₁ ⊓ W₁', W₂ ⊓ W₂', ⟨n₁, n₁'⟩, ⟨n₂, n₂'⟩, fun z₁ z₂ k₁ k₂ => ?_⟩
    obtain ⟨p', q', p, q, ex⟩ := e z₁ z₂ k₁.1 k₂.1
    obtain ⟨_, _, _, _, ey⟩ := e' z₁ z₂ k₁.2 k₂.2
    refine ⟨p', q', p, q, ?_⟩
    rw [map_add, ex, ey, add_smul]

/-- The product of two frames freely generates the tensor product of the fibres. -/
theorem tframe_bijective {V₁ : Opens Y₁} {V₂ : Opens Y₂} {σ₁ : O₁.openModule.obj V₁}
    {σ₂ : O₂.openModule.obj V₂} (h₁ : IsFrame O₁ V₁ σ₁) (h₂ : IsFrame O₂ V₂ σ₂) {y₁ : Y₁}
    {y₂ : Y₂} (m₁ : y₁ ∈ V₁) (m₂ : y₂ ∈ V₂) :
    Function.Bijective (fun r : R => r • tgerm O₁ O₂ m₁ m₂ (σ₁ ⊗ₜ[R] σ₂)) := by
  set a := HA.openGerm O₁.openModule V₁ y₁ m₁ σ₁ with ha
  set b := HA.openGerm O₂.openModule V₂ y₂ m₂ σ₂ with hb
  let e₁ : R ≃ₗ[R] O₁.fiber y₁ :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ a) (by
      convert h₁ y₁ m₁ using 1)
  let e₂ : R ≃ₗ[R] O₂.fiber y₂ :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ b) (by
      convert h₂ y₂ m₂ using 1)
  let e : R ≃ₗ[R] O₁.fiber y₁ ⊗[R] O₂.fiber y₂ :=
    (TensorProduct.lid R R).symm.trans (TensorProduct.congr e₁ e₂)
  have he : (fun r : R => r • tgerm O₁ O₂ m₁ m₂ (σ₁ ⊗ₜ[R] σ₂)) = e := by
    funext r
    have h1 : e₁ 1 = a := one_smul R a
    have h2 : e₂ 1 = b := one_smul R b
    have h3 : e 1 = a ⊗ₜ[R] b := by
      show TensorProduct.congr e₁ e₂ ((TensorProduct.lid R R).symm 1) = _
      rw [TensorProduct.lid_symm_apply, TensorProduct.congr_tmul, h1, h2]
    have h4 : e r = r • e 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [tgerm_tmul, h4, h3]
  rw [he]
  exact e.bijective

theorem box_rankOne (hf : Continuous f) (hg : Continuous g) : ∀ z0 : Z,
    ∃ (U : Opens Z) (_ : z0 ∈ U),
      Nonempty ((HA.restrictOpen (boxModule O₁ O₂ f g) U).diagram ≅
        (HA.constantOpen (X := U) (ModuleCat.of R R)).diagram) := by
  classical
  intro z0
  obtain ⟨V₁, hz₁, σ₁, h₁⟩ := exists_frame O₁ (f z0)
  obtain ⟨V₂, hz₂, σ₂, h₂⟩ := exists_frame O₂ (g z0)
  let U : Opens Z := ⟨f ⁻¹' V₁.1 ∩ g ⁻¹' V₂.1, (V₁.2.preimage hf).inter (V₂.2.preimage hg)⟩
  have hz0U : z0 ∈ U := ⟨hz₁, hz₂⟩
  have hj : Topology.IsOpenEmbedding (HA.openInclusion U) := U.2.isOpenEmbedding_subtypeVal
  have hsheaf : HA.OpenSheafCondition (boxModule O₁ O₂ f g) := box_sheaf O₁ O₂ f g
  let gen : ∀ x : Z, x ∈ U → O₁.fiber (f x) ⊗[R] O₂.fiber (g x) := fun x hx =>
    tgerm O₁ O₂ hx.1 hx.2 (σ₁ ⊗ₜ[R] σ₂)
  have hgen : ∀ x hx, Function.Bijective (fun r : R => r • gen x hx) := fun x hx =>
    tframe_bijective O₁ O₂ h₁ h₂ hx.1 hx.2
  let toU (W : Opens U) (x : openImg U W) : W :=
    ⟨⟨x.1, openImg_le U W x.2⟩, by
      rcases x.2 with ⟨y, hyW, hyx⟩
      have heq : y = ⟨x.1, openImg_le U W x.2⟩ := Subtype.ext hyx
      exact heq ▸ hyW⟩
  let Φfun (W : Opens U) (s : (HA.constantOpen (X := U) (ModuleCat.of R R)).obj W) :
      ∀ x : openImg U W, O₁.fiber (f x.1) ⊗[R] O₂.fiber (g x.1) := fun x =>
    constEval R (toU W x).1 (s.val (toU W x)) • gen x.1 (openImg_le U W x.2)
  have hΦ_mem : ∀ (W : Opens U) (s : (HA.constantOpen (X := U) (ModuleCat.of R R)).obj W),
      boxRep O₁ O₂ f g (openImg U W) (Φfun W s) := by
    intro W s x
    obtain ⟨N, hyN, r, hr⟩ := s.property (toU W x)
    let r0 : R := r
    refine ⟨V₁, V₂, r0 • (σ₁ ⊗ₜ[R] σ₂), openImg U (W ⊓ N),
      ⟨(toU W x).1, ⟨(toU W x).2, hyN⟩, rfl⟩, fun z' hz' => ?_⟩
    have hz'U : z'.1 ∈ U := openImg_le U W z'.2
    have hz'N : (toU W z').1 ∈ N := by
      obtain ⟨y, hy, hyz⟩ := hz'
      have heq : (toU W z').1 = y := Subtype.ext hyz.symm
      rw [heq]; exact hy.2
    refine ⟨hz'U.1, hz'U.2, ?_⟩
    have hc : constEval R (toU W z').1 (s.val (toU W z')) = r0 := by
      rw [hr (toU W z') hz'N]
      exact constEval_openGerm R _ N hz'N r
    show constEval R (toU W z').1 (s.val (toU W z')) • gen z'.1 hz'U = tgerm O₁ O₂ hz'U.1 hz'U.2 (r0 • (σ₁ ⊗ₜ[R] σ₂))
    rw [hc, map_smul]
  let Φ (W : Opens U) :
      (HA.constantOpen (X := U) (ModuleCat.of R R)).obj W →ₗ[R]
        (boxModule O₁ O₂ f g).obj (openImg U W) :=
    { toFun := fun s => (⟨Φfun W s, hΦ_mem W s⟩ : boxSub O₁ O₂ f g (openImg U W))
      map_add' := fun s t => by
        refine Subtype.ext (funext fun x => ?_)
        show constEval R (toU W x).1 (s.val (toU W x) + t.val (toU W x)) •
            gen x.1 (openImg_le U W x.2) =
          constEval R (toU W x).1 (s.val (toU W x)) • gen x.1 (openImg_le U W x.2) +
          constEval R (toU W x).1 (t.val (toU W x)) • gen x.1 (openImg_le U W x.2)
        rw [map_add, add_smul]
      map_smul' := fun r s => by
        refine Subtype.ext (funext fun x => ?_)
        show constEval R (toU W x).1 (r • s.val (toU W x)) • gen x.1 (openImg_le U W x.2) =
          r • (constEval R (toU W x).1 (s.val (toU W x)) • gen x.1 (openImg_le U W x.2))
        rw [map_smul, smul_eq_mul, mul_smul] }
  have hΦ_bij : ∀ W : Opens U, Function.Bijective (Φ W) := by
    intro W
    constructor
    · intro s t hst
      apply Subtype.ext
      funext y
      have hyimg : y.1.1 ∈ openImg U W := ⟨y.1, y.2, rfl⟩
      have heq := congrArg (fun a : boxSub O₁ O₂ f g (openImg U W) => a.1 ⟨y.1.1, hyimg⟩) hst
      have htoU : toU W ⟨y.1.1, hyimg⟩ = y := Subtype.ext (Subtype.ext rfl)
      change Φfun W s ⟨y.1.1, hyimg⟩ = Φfun W t ⟨y.1.1, hyimg⟩ at heq
      dsimp only [Φfun] at heq
      rw [htoU] at heq
      exact (constStalkEquiv R y.1).injective ((hgen y.1.1 y.1.2).1 heq)
    · intro τ
      let τ' : boxSub O₁ O₂ f g (openImg U W) := τ
      let coeff : ∀ y : W, R := fun y =>
        ((hgen y.1.1 y.1.2).2 (τ'.1 ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩)).choose
      have hcoeff : ∀ y : W, coeff y • gen y.1.1 y.1.2 = τ'.1 ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩ := fun y =>
        ((hgen y.1.1 y.1.2).2 (τ'.1 ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩)).choose_spec
      let sfun : HA.GermFamily (HA.constantPresheaf (X := U) (ModuleCat.of R R)) W :=
        fun y => (constStalkEquiv R y.1).symm (coeff y)
      have hsfun : HA.LocallyRepresented (HA.constantPresheaf (X := U) (ModuleCat.of R R))
          W sfun := by
        intro y
        obtain ⟨V₁', V₂', a, W', hyW', e⟩ := τ'.2 ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩
        obtain ⟨k1, k2, _⟩ := e ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩ hyW'
        obtain ⟨c, W₁, W₂, n₁, n₂, hc⟩ := tframe_coeff O₁ O₂ h₁ h₂ a (f y.1.1) (g y.1.1)
          y.1.2.1 k1 y.1.2.2 k2
        let N : Opens U := Opens.comap (HA.openInclusion U)
          (W' ⊓ ⟨f ⁻¹' W₁.1 ∩ g ⁻¹' W₂.1, (W₁.2.preimage hf).inter (W₂.2.preimage hg)⟩)
        have hcy : ∀ y' : W, y'.1 ∈ N → coeff y' = c := by
          intro y' hy'
          obtain ⟨p1, p2, e4⟩ := e ⟨y'.1.1, ⟨y'.1, y'.2, rfl⟩⟩ hy'.1
          obtain ⟨_, _, a1, a2, e5⟩ := hc (f y'.1.1) (g y'.1.1) hy'.2.1 hy'.2.2
          apply (hgen y'.1.1 y'.1.2).1
          show coeff y' • gen y'.1.1 y'.1.2 = c • gen y'.1.1 y'.1.2
          rw [hcoeff y', e4]
          exact e5
        refine ⟨N, ⟨hyW', n₁, n₂⟩, c, fun y' hy' => ?_⟩
        show (constStalkEquiv R y'.1).symm (coeff y') = HA.openGerm _ N y'.1 hy' c
        rw [hcy y' hy']
        exact constStalk_symm R y'.1 N hy' c
      refine ⟨⟨sfun, hsfun⟩, ?_⟩
      show (⟨Φfun W ⟨sfun, hsfun⟩, _⟩ : boxSub O₁ O₂ f g (openImg U W)) = τ'
      refine Subtype.ext (funext fun x => ?_)
      show constEval R (toU W x).1 ((constStalkEquiv R (toU W x).1).symm (coeff (toU W x))) •
          gen x.1 (openImg_le U W x.2) = τ'.1 x
      have h7 : constEval R (toU W x).1 ((constStalkEquiv R (toU W x).1).symm (coeff (toU W x))) =
          coeff (toU W x) := (constStalkEquiv R (toU W x).1).apply_symm_apply _
      rw [h7]
      exact hcoeff (toU W x)
  let Ψ (W : Opens U) :
      (HA.constantOpen (X := U) (ModuleCat.of R R)).obj W ⟶
        (HA.restrictOpen (boxModule O₁ O₂ f g) U).obj W :=
    ModuleCat.ofHom (Φ W) ≫
      HA.restrictOpenSection (boxModule O₁ O₂ f g) U W (openImg U W) subset_rfl
  have hΨ_bij : ∀ W : Opens U, Function.Bijective ⇑(Ψ W) := fun W =>
    (HA.Impl.OpenEmbeddingSections.inverseOpenSection_bijective hj hsheaf W).comp (hΦ_bij W)
  let compIso (W : (Opens U)ᵒᵖ) :
      (HA.constantOpen (X := U) (ModuleCat.of R R)).obj W.unop ≅
        (HA.restrictOpen (boxModule O₁ O₂ f g) U).obj W.unop :=
    (LinearEquiv.ofBijective (Ψ W.unop).hom (hΨ_bij W.unop)).toModuleIso
  have hnat : ∀ {W W' : (Opens U)ᵒᵖ} (k : W ⟶ W'),
      (HA.constantOpen (X := U) (ModuleCat.of R R)).diagram.map k ≫ (compIso W').hom =
        (compIso W).hom ≫ (HA.restrictOpen (boxModule O₁ O₂ f g) U).diagram.map k := by
    intro W W' k
    have hle : W'.unop ≤ W.unop := leOfHom k.unop
    change (HA.constantOpen (X := U) (ModuleCat.of R R)).res W.unop W'.unop hle ≫ Ψ W'.unop =
      Ψ W.unop ≫ (HA.restrictOpen (boxModule O₁ O₂ f g) U).res W.unop W'.unop hle
    have hΦ_nat :
        (HA.constantOpen (X := U) (ModuleCat.of R R)).res W.unop W'.unop hle ≫
          ModuleCat.ofHom (Φ W'.unop) =
        ModuleCat.ofHom (Φ W.unop) ≫
          (boxModule O₁ O₂ f g).res (openImg U W.unop) (openImg U W'.unop)
            (openImg_mono U hle) := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      rfl
    unfold Ψ
    rw [← Category.assoc, hΦ_nat, Category.assoc,
      HA.restrictOpenSection_representative (boxModule O₁ O₂ f g) U W'.unop (openImg_mono U hle)
        subset_rfl,
      Category.assoc,
      HA.restrictOpenSection_res (boxModule O₁ O₂ f g) U hle (openImg U W.unop) subset_rfl]
  let iso : (HA.constantOpen (X := U) (ModuleCat.of R R)).diagram ≅
      (HA.restrictOpen (boxModule O₁ O₂ f g) U).diagram :=
    NatIso.ofComponents compIso (fun k => hnat k)
  exact ⟨U, hz0U, ⟨iso.symm⟩⟩

theorem boxEval_bijective (hf : Continuous f) (hg : Continuous g) (z : Z) :
    Function.Bijective (boxEval O₁ O₂ f g z) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨U, hU, s, rfl⟩ :=
      HA.Impl.AroundKernel.exists_rep (F := boxModule O₁ O₂ f g) (S := {z}) x
    have hz : z ∈ U := Set.singleton_subset_iff.mp hU
    change boxEval O₁ O₂ f g z (HA.openGerm (boxModule O₁ O₂ f g) U z hz s) = 0 at hx
    change HA.openGerm (boxModule O₁ O₂ f g) U z hz s = 0
    rw [boxEval_germ] at hx
    obtain ⟨V₁', V₂', a, W, hzW, h⟩ := (s : boxSub O₁ O₂ f g U).property ⟨z, hz⟩
    obtain ⟨k1, k2, e1⟩ := h ⟨z, hz⟩ hzW
    rw [e1] at hx
    obtain ⟨V₁, hz₁, σ₁, h₁⟩ := exists_frame O₁ (f z)
    obtain ⟨V₂, hz₂, σ₂, h₂⟩ := exists_frame O₂ (g z)
    obtain ⟨c, W₁, W₂, n₁, n₂, hc⟩ :=
      tframe_coeff O₁ O₂ h₁ h₂ a (f z) (g z) hz₁ k1 hz₂ k2
    have hc0 : c = 0 := by
      obtain ⟨_, _, a1, a2, e2⟩ := hc (f z) (g z) n₁ n₂
      apply (tframe_bijective O₁ O₂ h₁ h₂ a1 a2).1
      show c • tgerm O₁ O₂ a1 a2 (σ₁ ⊗ₜ[R] σ₂) = (0 : R) • tgerm O₁ O₂ a1 a2 (σ₁ ⊗ₜ[R] σ₂)
      rw [zero_smul, ← e2]
      exact hx
    let W' : Opens Z := U ⊓ W ⊓ ⟨f ⁻¹' W₁.1 ∩ g ⁻¹' W₂.1,
      (W₁.2.preimage hf).inter (W₂.2.preimage hg)⟩
    have hzW' : z ∈ W' := ⟨⟨hz, hzW⟩, n₁, n₂⟩
    have hW'U : W' ≤ U := fun _ h => h.1.1
    have h0 : (boxModule O₁ O₂ f g).res U W' hW'U s = 0 := by
      show boxRes O₁ O₂ f g hW'U s = 0
      apply Subtype.ext
      funext w
      obtain ⟨p1, p2, e3⟩ := h ⟨w.val, hW'U w.property⟩ w.property.1.2
      show (s : boxSub O₁ O₂ f g U).val ⟨w.val, hW'U w.property⟩ = 0
      rw [e3]
      obtain ⟨_, _, a1, a2, e4⟩ := hc (f w.val) (g w.val) w.property.2.1 w.property.2.2
      rw [hc0, zero_smul] at e4
      exact e4
    rw [← HA.openGerm_res (boxModule O₁ O₂ f g) hW'U z hzW' s, h0, map_zero]
  · intro t
    obtain ⟨V₁, hz₁, σ₁, h₁⟩ := exists_frame O₁ (f z)
    obtain ⟨V₂, hz₂, σ₂, h₂⟩ := exists_frame O₂ (g z)
    obtain ⟨r, hr⟩ := (tframe_bijective O₁ O₂ h₁ h₂ hz₁ hz₂).2 t
    let U : Opens Z := ⟨f ⁻¹' V₁.1 ∩ g ⁻¹' V₂.1, (V₁.2.preimage hf).inter (V₂.2.preimage hg)⟩
    have hz : z ∈ U := ⟨hz₁, hz₂⟩
    refine ⟨HA.openGerm (boxModule O₁ O₂ f g) U z hz
      (boxOfSection O₁ O₂ f g V₁ V₂ (r • (σ₁ ⊗ₜ[R] σ₂)) U (fun _ h => h.1) (fun _ h => h.2)), ?_⟩
    rw [boxEval_germ]
    exact (map_smul (tgerm O₁ O₂ hz₁ hz₂) r (σ₁ ⊗ₜ[R] σ₂)).trans hr

/-- The external tensor product of two orientation systems, pulled back to `Z`. -/
def boxSystem (hf : Continuous f) (hg : Continuous g) : GA.OrientationSystem Z R where
  openModule := boxModule O₁ O₂ f g
  sheaf := box_sheaf O₁ O₂ f g
  rankOne := box_rankOne O₁ O₂ f g hf hg

/-- Stalks of the external tensor product. -/
def boxFib (hf : Continuous f) (hg : Continuous g) (z : Z) :
    (boxSystem O₁ O₂ f g hf hg).fiber z ≃ₗ[R] O₁.fiber (f z) ⊗[R] O₂.fiber (g z) :=
  LinearEquiv.ofBijective (boxEval O₁ O₂ f g z) (boxEval_bijective O₁ O₂ f g hf hg z)

theorem boxFib_germ (hf : Continuous f) (hg : Continuous g) (z : Z) (U : Opens Z) (hz : z ∈ U)
    (s : boxSub O₁ O₂ f g U) :
    boxFib O₁ O₂ f g hf hg z (HA.openGerm (boxSystem O₁ O₂ f g hf hg).openModule U z hz s) =
      s.val ⟨z, hz⟩ :=
  boxEval_germ O₁ O₂ f g z U hz s

/-! ### Local sections of the external tensor product -/

section Sec

variable {K : Set Z} (hf : Continuous f) (hg : Continuous g)

/-- A family which is locally a product of sections of the factors is locally a section. -/
theorem secAlong_box {C : Type} [TopologicalSpace C] (j : C → Z) (hj : Continuous j) (L : Set C)
    (w : ∀ c : L, (boxSystem O₁ O₂ f g hf hg).fiber (j c.val))
    (h₁ : ∀ c : L, ∃ (V₁ : Opens Y₁) (V₂ : Opens Y₂)
      (a : O₁.openModule.obj V₁ ⊗[R] O₂.openModule.obj V₂) (W : Set C), IsOpen W ∧ c.val ∈ W ∧
      ∀ c' : L, c'.val ∈ W → ∃ (p₁ : f (j c'.val) ∈ V₁) (p₂ : g (j c'.val) ∈ V₂),
        boxFib O₁ O₂ f g hf hg (j c'.val) (w c') = tgerm O₁ O₂ p₁ p₂ a) :
    SecAlong (boxSystem O₁ O₂ f g hf hg) j L w := by
  intro c
  obtain ⟨V₁, V₂, a, W, hW, hcW, e⟩ := h₁ c
  let U : Opens Z := ⟨f ⁻¹' V₁.1 ∩ g ⁻¹' V₂.1, (V₁.2.preimage hf).inter (V₂.2.preimage hg)⟩
  let s : boxSub O₁ O₂ f g U :=
    boxOfSection O₁ O₂ f g V₁ V₂ a U (fun _ h => h.1) (fun _ h => h.2)
  refine ⟨U, s, W, hW, hcW, fun c' hc' => ?_⟩
  obtain ⟨p1, p2, e1⟩ := e c' hc'
  refine ⟨⟨p1, p2⟩, (boxFib O₁ O₂ f g hf hg (j c'.val)).injective ?_⟩
  exact e1.trans (boxFib_germ O₁ O₂ f g hf hg (j c'.val) U ⟨p1, p2⟩ s).symm

/-- A local section of the external tensor product is locally a product of sections. -/
theorem secAlong_unbox {C : Type} [TopologicalSpace C] (j : C → Z) (hj : Continuous j) (L : Set C)
    (w : ∀ c : L, (boxSystem O₁ O₂ f g hf hg).fiber (j c.val))
    (h : SecAlong (boxSystem O₁ O₂ f g hf hg) j L w) (c : L) :
    ∃ (V₁ : Opens Y₁) (V₂ : Opens Y₂) (a : O₁.openModule.obj V₁ ⊗[R] O₂.openModule.obj V₂)
      (W : Set C), IsOpen W ∧ c.val ∈ W ∧
      ∀ c' : L, c'.val ∈ W → ∃ (p₁ : f (j c'.val) ∈ V₁) (p₂ : g (j c'.val) ∈ V₂),
        boxFib O₁ O₂ f g hf hg (j c'.val) (w c') = tgerm O₁ O₂ p₁ p₂ a := by
  obtain ⟨U, s, W, hW, hcW, e⟩ := h c
  let s' : boxSub O₁ O₂ f g U := s
  obtain ⟨h0, _⟩ := e c hcW
  obtain ⟨V₁, V₂, a, W', hcW', e'⟩ := s'.2 ⟨j c.val, h0⟩
  refine ⟨V₁, V₂, a, W ∩ j ⁻¹' W'.1, hW.inter (W'.2.preimage hj), ⟨hcW, hcW'⟩,
    fun c' hc' => ?_⟩
  obtain ⟨h1, e1⟩ := e c' hc'.1
  obtain ⟨p1, p2, e2⟩ := e' ⟨j c'.val, h1⟩ hc'.2
  refine ⟨p1, p2, ?_⟩
  rw [e1]
  exact (boxFib_germ O₁ O₂ f g hf hg (j c'.val) U h1 s').trans e2

end Sec

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.ProductStrat
end
