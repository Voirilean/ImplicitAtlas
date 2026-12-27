import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.VA.VirtualCycleStatement.FullFixRegression
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Deform.Charts
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.ProductStrat.Topology
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.ProductStrat.BoxSystem

/-!
# Products of stratified implicit atlases (Pardon, Definition 6.3.1)

The product stratification of `X × Y` by `S × T`, and the product of two stratified implicit
atlases: its atlas is the product atlas, its chart stratifications are the products of the chart
stratifications, its orientation lines are the tensor products of the lines of the factors, and its
orientation sheaves are the external tensor products of those of the factors.  The coboundary
along the second factor carries the Koszul sign `(-1)^{|o_s|}`, and so does the boundary
identification of orientation sheaves in that direction.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2000000

open CategoryTheory TopologicalSpace Topology Set Function
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open scoped TensorProduct

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.ProductStrat

open Classical

open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Deform

/-! ### Signs -/

/-- Multiplication by the Koszul sign `(-1)^p`. -/
def sgnEquiv (p : ZMod 2) (M : Type) [AddCommGroup M] [Module ℤ M] : M ≃ₗ[ℤ] M :=
  if p = 0 then LinearEquiv.refl ℤ M else LinearEquiv.neg ℤ

theorem zmod_two (p : ZMod 2) : p = 0 ∨ p = 1 := by
  revert p; decide

theorem sgnEquiv_zero {p : ZMod 2} (h : p = 0) {M : Type} [AddCommGroup M] [Module ℤ M] (x : M) :
    sgnEquiv p M x = x := by
  unfold sgnEquiv; rw [if_pos h]; rfl

theorem sgnEquiv_one {p : ZMod 2} (h : p = 1) {M : Type} [AddCommGroup M] [Module ℤ M] (x : M) :
    sgnEquiv p M x = -x := by
  unfold sgnEquiv; rw [if_neg (by rw [h]; decide)]; rfl

/-- Consecutive signs are opposite. -/
theorem sgnEquiv_succ {p q : ZMod 2} (h : q = p + 1) {M : Type} [AddCommGroup M] [Module ℤ M]
    (x : M) : sgnEquiv q M x = -sgnEquiv p M x := by
  rcases zmod_two p with hp | hp
  · rw [sgnEquiv_zero hp, sgnEquiv_one (by rw [h, hp]; decide)]
  · rw [sgnEquiv_one hp, sgnEquiv_zero (by rw [h, hp]; decide), neg_neg]

theorem sgnEquiv_self {p : ZMod 2} {M : Type} [AddCommGroup M] [Module ℤ M] (x : M) :
    sgnEquiv p M (sgnEquiv p M x) = x := by
  rcases zmod_two p with hp | hp
  · rw [sgnEquiv_zero hp, sgnEquiv_zero hp]
  · rw [sgnEquiv_one hp, sgnEquiv_one hp, neg_neg]

theorem map_sgnEquiv {M N : Type} [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]
    (f : M ≃ₗ[ℤ] N) (p : ZMod 2) (x : M) : f (sgnEquiv p M x) = sgnEquiv p N (f x) := by
  rcases zmod_two p with hp | hp
  · rw [sgnEquiv_zero hp, sgnEquiv_zero hp]
  · rw [sgnEquiv_one hp, sgnEquiv_one hp, map_neg]

/-! ### Local models -/

/-- The product of two local models of the stratification. -/
theorem prod_model {M₁ M₂ M S T : Type} [TopologicalSpace M₁] [TopologicalSpace M₂]
    [TopologicalSpace M] [PartialOrder S] [PartialOrder T] (g : M₁ × M₂ ≃ₜ M)
    (τ₁ : Stratification M₁ S) (τ₂ : Stratification M₂ T) {m n k : ℤ} (h₁ : IsCellLike τ₁ m)
    (h₂ : IsCellLike τ₂ n) (hk : m + n = k) :
    ∃ τ : Stratification M (S × T), τ.boundary = productBoundary τ₁.boundary τ₂.boundary ∧
      (∀ s, τ.dim s = τ₁.dim s.1 + τ₂.dim s.2) ∧ IsCellLike τ k ∧
      ∀ p₁ p₂, τ.level (g (p₁, p₂)) = (τ₁.level p₁, τ₂.level p₂) := by
  refine ⟨(prodStrat τ₁ τ₂).pullback g.symm g.symm.continuous, rfl, fun _ => rfl,
    hk ▸ cellLike_pullback _ _ g.symm g.symm.isOpenEmbedding (cellLike_prod h₁ h₂),
    fun p₁ p₂ => ?_⟩
  show (prodStrat τ₁ τ₂).level (g.symm (g (p₁, p₂))) = _
  rw [g.symm_apply_apply]
  rfl

/-! ### Integral tensor products

The orientation systems are modules over `ℤ` through the structure of `ModuleCat`, while the
specification uses the canonical structure of an abelian group.  They agree, and the following
equivalences move between the two tensor products. -/

theorem intModule_eq {M : Type} [AddCommGroup M] (i j : Module ℤ M) : i = j :=
  Module.ext' i j fun r m => (int_smul_eq_zsmul i r m).trans (int_smul_eq_zsmul j r m).symm

/-- All `ℤ`-module structures agree, hence so do the tensor products. -/
def tensorFix {M N : Type} [AddCommGroup M] [AddCommGroup N] (i₁ j₁ : Module ℤ M)
    (i₂ j₂ : Module ℤ N) :
    @TensorProduct ℤ _ M N _ _ i₁ i₂ ≃+ @TensorProduct ℤ _ M N _ _ j₁ j₂ := by
  obtain rfl : i₁ = j₁ := intModule_eq _ _
  obtain rfl : i₂ = j₂ := intModule_eq _ _
  exact AddEquiv.refl _

theorem tensorFix_tmul {M N : Type} [AddCommGroup M] [AddCommGroup N] (i₁ j₁ : Module ℤ M)
    (i₂ j₂ : Module ℤ N) (a : M) (b : N) :
    tensorFix i₁ j₁ i₂ j₂ (@TensorProduct.tmul ℤ _ M N _ _ i₁ i₂ a b) =
      @TensorProduct.tmul ℤ _ M N _ _ j₁ j₂ a b := by
  obtain rfl : i₁ = j₁ := intModule_eq _ _
  obtain rfl : i₂ = j₂ := intModule_eq _ _
  rfl

theorem tensorFix_fix {M N : Type} [AddCommGroup M] [AddCommGroup N] (i₁ j₁ : Module ℤ M)
    (i₂ j₂ : Module ℤ N) (a : @TensorProduct ℤ _ M N _ _ j₁ j₂) :
    tensorFix i₁ j₁ i₂ j₂ (tensorFix j₁ i₁ j₂ i₂ a) = a := by
  obtain rfl : i₁ = j₁ := intModule_eq _ _
  obtain rfl : i₂ = j₂ := intModule_eq _ _
  rfl

/-- An additive equivalence is linear over `ℤ`, for any module structures. -/
def toLinInt {M N : Type} [AddCommGroup M] [AddCommGroup N] (i : Module ℤ M) (j : Module ℤ N)
    (e : M ≃+ N) : @LinearEquiv ℤ ℤ _ _ (RingHom.id ℤ) (RingHom.id ℤ) _ _ M N _ _ i j := by
  obtain rfl : i = AddCommGroup.toIntModule M := intModule_eq _ _
  obtain rfl : j = AddCommGroup.toIntModule N := intModule_eq _ _
  exact e.toIntLinearEquiv

theorem toLinInt_apply {M N : Type} [AddCommGroup M] [AddCommGroup N] (i : Module ℤ M)
    (j : Module ℤ N) (e : M ≃+ N) (x : M) : toLinInt i j e x = e x := by
  obtain rfl : i = AddCommGroup.toIntModule M := intModule_eq _ _
  obtain rfl : j = AddCommGroup.toIntModule N := intModule_eq _ _
  rfl

/-- An additive map is linear over `ℤ`, for any module structures. -/
def toLinMapInt {M N : Type} [AddCommGroup M] [AddCommGroup N] (i : Module ℤ M) (j : Module ℤ N)
    (e : M →+ N) : @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) M N _ _ i j := by
  obtain rfl : i = AddCommGroup.toIntModule M := intModule_eq _ _
  obtain rfl : j = AddCommGroup.toIntModule N := intModule_eq _ _
  exact e.toIntLinearMap

theorem toLinMapInt_apply {M N : Type} [AddCommGroup M] [AddCommGroup N] (i : Module ℤ M)
    (j : Module ℤ N) (e : M →+ N) (x : M) : toLinMapInt i j e x = e x := by
  obtain rfl : i = AddCommGroup.toIntModule M := intModule_eq _ _
  obtain rfl : j = AddCommGroup.toIntModule N := intModule_eq _ _
  rfl

section IntBox

variable {Y : Type} [TopologicalSpace Y]

/-- The germ map of an integral orientation system. -/
def germZ (O : GA.OrientationSystem Y ℤ) (V : Opens Y) (y : Y) (h : y ∈ V) :
    O.openModule.obj V →ₗ[ℤ] O.fiber y :=
  toLinMapInt _ _ (AddMonoidHom.mk' (fun a => HA.openGerm O.openModule V y h a)
    (fun a b => map_add (HA.openGerm O.openModule V y h).hom a b))

theorem germZ_apply (O : GA.OrientationSystem Y ℤ) (V : Opens Y) (y : Y) (h : y ∈ V)
    (a : O.openModule.obj V) : germZ O V y h a = HA.openGerm O.openModule V y h a :=
  toLinMapInt_apply _ _ _ _

/-- The restriction map of an integral orientation system. -/
def resZ (O : GA.OrientationSystem Y ℤ) {V W : Opens Y} (h : W ≤ V) :
    O.openModule.obj V →ₗ[ℤ] O.openModule.obj W :=
  toLinMapInt _ _ (AddMonoidHom.mk' (fun a => O.openModule.res V W h a)
    (fun a b => map_add (O.openModule.res V W h).hom a b))

theorem resZ_apply (O : GA.OrientationSystem Y ℤ) {V W : Opens Y} (h : W ≤ V)
    (a : O.openModule.obj V) : resZ O h a = O.openModule.res V W h a :=
  toLinMapInt_apply _ _ _ _

variable {Y₁ Y₂ Z : Type} [TopologicalSpace Y₁] [TopologicalSpace Y₂] [TopologicalSpace Z]
  (O₁ : GA.OrientationSystem Y₁ ℤ) (O₂ : GA.OrientationSystem Y₂ ℤ) (f : Z → Y₁) (g : Z → Y₂)

def tgermZ {V₁ : Opens Y₁} {V₂ : Opens Y₂} {y₁ : Y₁} {y₂ : Y₂} (h₁ : y₁ ∈ V₁) (h₂ : y₂ ∈ V₂) :
    O₁.openModule.obj V₁ ⊗[ℤ] O₂.openModule.obj V₂ →ₗ[ℤ] O₁.fiber y₁ ⊗[ℤ] O₂.fiber y₂ :=
  TensorProduct.map (germZ O₁ V₁ y₁ h₁) (germZ O₂ V₂ y₂ h₂)

theorem tgermZ_tmul {V₁ : Opens Y₁} {V₂ : Opens Y₂} {y₁ : Y₁} {y₂ : Y₂} (h₁ : y₁ ∈ V₁)
    (h₂ : y₂ ∈ V₂) (a : O₁.openModule.obj V₁) (b : O₂.openModule.obj V₂) :
    tgermZ O₁ O₂ h₁ h₂ (a ⊗ₜ[ℤ] b) =
      HA.openGerm O₁.openModule V₁ y₁ h₁ a ⊗ₜ[ℤ] HA.openGerm O₂.openModule V₂ y₂ h₂ b := by
  unfold tgermZ
  rw [TensorProduct.map_tmul, germZ_apply, germZ_apply]

def tresZ {V₁ W₁ : Opens Y₁} {V₂ W₂ : Opens Y₂} (h₁ : W₁ ≤ V₁) (h₂ : W₂ ≤ V₂) :
    O₁.openModule.obj V₁ ⊗[ℤ] O₂.openModule.obj V₂ →ₗ[ℤ]
      O₁.openModule.obj W₁ ⊗[ℤ] O₂.openModule.obj W₂ :=
  TensorProduct.map (resZ O₁ h₁) (resZ O₂ h₂)

theorem tgermZ_res {V₁ W₁ : Opens Y₁} {V₂ W₂ : Opens Y₂} (h₁ : W₁ ≤ V₁) (h₂ : W₂ ≤ V₂)
    {y₁ : Y₁} {y₂ : Y₂} (m₁ : y₁ ∈ W₁) (m₂ : y₂ ∈ W₂)
    (w : O₁.openModule.obj V₁ ⊗[ℤ] O₂.openModule.obj V₂) :
    tgermZ O₁ O₂ m₁ m₂ (tresZ O₁ O₂ h₁ h₂ w) = tgermZ O₁ O₂ (h₁ m₁) (h₂ m₂) w := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b =>
    have e : tresZ O₁ O₂ h₁ h₂ (a ⊗ₜ[ℤ] b) =
        O₁.openModule.res V₁ W₁ h₁ a ⊗ₜ[ℤ] O₂.openModule.res V₂ W₂ h₂ b := by
      unfold tresZ
      rw [TensorProduct.map_tmul, resZ_apply, resZ_apply]
    rw [e, tgermZ_tmul, tgermZ_tmul, HA.openGerm_res, HA.openGerm_res]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A tensor product of sections for the canonical structure, read in the structure used by the
external tensor product. -/
def toBox {V₁ : Opens Y₁} {V₂ : Opens Y₂} :
    O₁.openModule.obj V₁ ⊗[ℤ] O₂.openModule.obj V₂ ≃+
      @TensorProduct ℤ _ (O₁.openModule.obj V₁) (O₂.openModule.obj V₂) _ _
        (O₁.openModule.obj V₁).isModule (O₂.openModule.obj V₂).isModule :=
  tensorFix _ _ _ _

def ofFib {y₁ : Y₁} {y₂ : Y₂} :
    @TensorProduct ℤ _ (O₁.fiber y₁) (O₂.fiber y₂) _ _ (O₁.fiber y₁).isModule
        (O₂.fiber y₂).isModule ≃+
      O₁.fiber y₁ ⊗[ℤ] O₂.fiber y₂ :=
  tensorFix _ _ _ _

theorem ofFib_tgerm {V₁ : Opens Y₁} {V₂ : Opens Y₂} {y₁ : Y₁} {y₂ : Y₂} (h₁ : y₁ ∈ V₁)
    (h₂ : y₂ ∈ V₂) (a : O₁.openModule.obj V₁ ⊗[ℤ] O₂.openModule.obj V₂) :
    ofFib O₁ O₂ (tgerm O₁ O₂ h₁ h₂ (toBox O₁ O₂ a)) = tgermZ O₁ O₂ h₁ h₂ a := by
  induction a using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y =>
    have e1 : toBox O₁ O₂ (x ⊗ₜ[ℤ] y) =
        @TensorProduct.tmul ℤ _ (O₁.openModule.obj V₁) (O₂.openModule.obj V₂) _ _
          (O₁.openModule.obj V₁).isModule (O₂.openModule.obj V₂).isModule x y :=
      tensorFix_tmul _ _ _ _ _ _
    rw [e1, tgerm_tmul, tgermZ_tmul]
    exact tensorFix_tmul _ _ _ _ _ _
  | add x y hx hy => simp only [map_add, hx, hy]

variable (hf : Continuous f) (hg : Continuous g)

/-- Stalks of the external tensor product, for the canonical structure. -/
def boxFibZ (z : Z) :
    (boxSystem O₁ O₂ f g hf hg).fiber z ≃ₗ[ℤ] O₁.fiber (f z) ⊗[ℤ] O₂.fiber (g z) :=
  toLinInt _ _
    { toFun := fun x => ofFib O₁ O₂ (boxFib O₁ O₂ f g hf hg z x)
      invFun := fun y => (boxFib O₁ O₂ f g hf hg z).symm ((ofFib O₁ O₂).symm y)
      left_inv := fun x => by
        simp only [AddEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
      right_inv := fun y => by
        simp only [LinearEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
      map_add' := fun a b => by simp only [map_add] }

theorem boxFibZ_apply (z : Z) (x : (boxSystem O₁ O₂ f g hf hg).fiber z) :
    boxFibZ O₁ O₂ f g hf hg z x = ofFib O₁ O₂ (boxFib O₁ O₂ f g hf hg z x) :=
  toLinInt_apply _ _ _ _

theorem secAlong_boxZ {C : Type} [TopologicalSpace C] (j : C → Z) (hj : Continuous j) (L : Set C)
    (w : ∀ c : L, (boxSystem O₁ O₂ f g hf hg).fiber (j c.val))
    (h₁ : ∀ c : L, ∃ (V₁ : Opens Y₁) (V₂ : Opens Y₂)
      (a : O₁.openModule.obj V₁ ⊗[ℤ] O₂.openModule.obj V₂) (W : Set C), IsOpen W ∧ c.val ∈ W ∧
      ∀ c' : L, c'.val ∈ W → ∃ (p₁ : f (j c'.val) ∈ V₁) (p₂ : g (j c'.val) ∈ V₂),
        boxFibZ O₁ O₂ f g hf hg (j c'.val) (w c') = tgermZ O₁ O₂ p₁ p₂ a) :
    SecAlong (boxSystem O₁ O₂ f g hf hg) j L w := by
  refine secAlong_box O₁ O₂ f g hf hg j hj L w (fun c => ?_)
  obtain ⟨V₁, V₂, a, W, hW, hc, e⟩ := h₁ c
  refine ⟨V₁, V₂, toBox O₁ O₂ a, W, hW, hc, fun c' hc' => ?_⟩
  obtain ⟨p₁, p₂, x⟩ := e c' hc'
  refine ⟨p₁, p₂, (ofFib O₁ O₂).injective ?_⟩
  rw [boxFibZ_apply] at x
  exact x.trans (ofFib_tgerm O₁ O₂ p₁ p₂ a).symm

theorem secAlong_unboxZ {C : Type} [TopologicalSpace C] (j : C → Z) (hj : Continuous j)
    (L : Set C) (w : ∀ c : L, (boxSystem O₁ O₂ f g hf hg).fiber (j c.val))
    (h : SecAlong (boxSystem O₁ O₂ f g hf hg) j L w) (c : L) :
    ∃ (V₁ : Opens Y₁) (V₂ : Opens Y₂) (a : O₁.openModule.obj V₁ ⊗[ℤ] O₂.openModule.obj V₂)
      (W : Set C), IsOpen W ∧ c.val ∈ W ∧
      ∀ c' : L, c'.val ∈ W → ∃ (p₁ : f (j c'.val) ∈ V₁) (p₂ : g (j c'.val) ∈ V₂),
        boxFibZ O₁ O₂ f g hf hg (j c'.val) (w c') = tgermZ O₁ O₂ p₁ p₂ a := by
  obtain ⟨V₁, V₂, a, W, hW, hc, e⟩ := secAlong_unbox O₁ O₂ f g hf hg j hj L w h c
  refine ⟨V₁, V₂, (toBox O₁ O₂).symm a, W, hW, hc, fun c' hc' => ?_⟩
  obtain ⟨p₁, p₂, x⟩ := e c' hc'
  refine ⟨p₁, p₂, ?_⟩
  have h1 := ofFib_tgerm O₁ O₂ p₁ p₂ ((toBox O₁ O₂).symm a)
  rw [AddEquiv.apply_symm_apply] at h1
  rw [boxFibZ_apply, x]
  exact h1

end IntBox

/-! ### The product data -/

section Data

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {S₁ S₂ : Type} [PartialOrder S₁] [PartialOrder S₂] [Fintype S₁] [Fintype S₂]
  {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {d e : ℤ}
  (SA : StratifiedAtlas X S₁ ι d) (SB : StratifiedAtlas Y S₂ κ e)

local notation "P" => productAtlas SA.atlas SB.atlas
local notation "σ" => prodStrat SA.baseStrata SB.baseStrata

/-- The product chart stratification. -/
def pLevel (K : Finset (ι ⊕ κ)) (z : (productAtlas SA.atlas SB.atlas).charts.space K) : S₁ × S₂ :=
  (SA.chartLevel K.toLeft z.1, SB.chartLevel K.toRight z.2)

theorem level_spaceCast {I I' : Finset ι} (h : I = I') (z : SA.atlas.charts.space I) :
    SA.chartLevel I' (spaceCast SA.atlas h z) = SA.chartLevel I z := by
  subst h; rfl

theorem level_spaceCast' {I I' : Finset κ} (h : I = I') (z : SB.atlas.charts.space I) :
    SB.chartLevel I' (spaceCast SB.atlas h z) = SB.chartLevel I z := by
  subst h; rfl

theorem pLevel_lsc (K : Finset (ι ⊕ κ)) (s : S₁ × S₂) :
    IsOpen {y : (productAtlas SA.atlas SB.atlas).charts.space K | s ≤ pLevel SA SB K y} :=
  ((SA.chart_lsc K.toLeft s.1).preimage continuous_fst).inter
    ((SB.chart_lsc K.toRight s.2).preimage continuous_snd)

theorem pLevel_bd (K : Finset (ι ⊕ κ)) :
    pLevel SA SB K ⁻¹' (prodStrat SA.baseStrata SB.baseStrata).boundary =
      (productAtlas SA.atlas SB.atlas).charts.bd K := by
  ext z
  exact or_congr (Set.ext_iff.1 (SA.chart_bd K.toLeft) z.1)
    (Set.ext_iff.1 (SB.chart_bd K.toRight) z.2)

theorem pLevel_inv (K : Finset (ι ⊕ κ)) (g : GA.Gamma (productAtlas SA.atlas SB.atlas).lab K)
    (y : (productAtlas SA.atlas SB.atlas).charts.space K) :
    pLevel SA SB K ((productAtlas SA.atlas SB.atlas).charts.act K g y) = pLevel SA SB K y :=
  Prod.ext (SA.chart_inv K.toLeft _ y.1) (SB.chart_inv K.toRight _ y.2)

theorem pAgree : strataAgree (prodStrat SA.baseStrata SB.baseStrata)
    (productAtlas SA.atlas SB.atlas) (pLevel SA SB) := by
  refine ⟨?_, fun x => ?_, fun I J y x h => ?_⟩
  · rw [productAtlas_boundary]
    ext p
    exact or_congr (Set.ext_iff.1 SA.agree.1 p.1) (Set.ext_iff.1 SB.agree.1 p.2)
  · refine Prod.ext ?_ ?_
    · show SA.chartLevel _ (spaceCast SA.atlas (toLeft_empty' (ι := ι) (κ := κ)).symm
        (SA.atlas.base x.1)) = SA.baseStrata.level x.1
      rw [level_spaceCast]
      exact SA.agree.2.1 x.1
    · show SB.chartLevel _ (spaceCast SB.atlas (toRight_empty' (ι := ι) (κ := κ)).symm
        (SB.atlas.base x.2)) = SB.baseStrata.level x.2
      rw [level_spaceCast']
      exact SB.agree.2.1 x.2
  · have h' := (foot_prod SA.atlas SB.atlas I J y x).1 h
    exact Prod.ext (SA.agree.2.2 _ _ _ _ h'.1) (SB.agree.2.2 _ _ _ _ h'.2)

/-- The product of the local projection models. -/
theorem pLocal (I J : Finset (ι ⊕ κ))
    (y : SA.atlas.charts.space J.toLeft × SB.atlas.charts.space J.toRight)
    (h₁ : StratifiedLocalProjection SA.baseStrata SA.atlas SA.chartLevel I.toLeft J.toLeft y.1)
    (h₂ : StratifiedLocalProjection SB.baseStrata SB.atlas SB.chartLevel I.toRight J.toRight y.2) :
    StratifiedLocalProjection (prodStrat SA.baseStrata SB.baseStrata)
      (productAtlas SA.atlas SB.atlas) (pLevel SA SB) I J y := by
  have hdim := dimE_sides SA.atlas.lab SB.atlas.lab I
  have hadd : ∀ z : SA.atlas.charts.space J.toLeft × SB.atlas.charts.space J.toRight,
      (addedSplit SA.atlas SB.atlas I J).symm
        (GA.added SA.atlas.charts I.toLeft J.toLeft z.1,
          GA.added SB.atlas.charts I.toRight J.toRight z.2) =
        GA.added (prodCharts SA.atlas SB.atlas) I J z := by
    intro z
    rw [← addedSplit_added SA.atlas SB.atlas I J z, ContinuousLinearEquiv.symm_apply_apply]
  set W := (addedSplit SA.atlas SB.atlas I J).symm.toHomeomorph with hW
  have hbdry : ∀ (τ₁ : Set S₁) (τ₂ : Set S₂), τ₁ = SA.baseStrata.boundary →
      τ₂ = SB.baseStrata.boundary → productBoundary τ₁ τ₂ =
        (prodStrat SA.baseStrata SB.baseStrata).boundary := by
    rintro _ _ rfl rfl; rfl
  have hdims : ∀ (a b : ℤ) (s : S₁ × S₂), a = SA.baseStrata.dim s.1 +
      (GA.dimE SA.atlas.lab I.toLeft : ℤ) → b = SB.baseStrata.dim s.2 +
      (GA.dimE SB.atlas.lab I.toRight : ℤ) →
      a + b = (prodStrat SA.baseStrata SB.baseStrata).dim s +
        (GA.dimE (productAtlas SA.atlas SB.atlas).lab I : ℤ) := by
    intro a b s ha hb
    show a + b = SA.baseStrata.dim s.1 + SB.baseStrata.dim s.2 +
      (GA.dimE (productLabels SA.atlas.lab SB.atlas.lab) I : ℤ)
    rw [ha, hb, hdim]
    push_cast
    ring
  rcases h₁ with ⟨m₁, hm₁, f₁, hy₁, hf₁, τ₁, hτb₁, hτd₁, hc₁, hu₁⟩ |
      ⟨m₁, hm₁, f₁, hy₁, hb₁, hf₁, τ₁, hτb₁, hτd₁, hc₁, hu₁⟩ <;>
    rcases h₂ with ⟨m₂, hm₂, f₂, hy₂, hf₂, τ₂, hτb₂, hτd₂, hc₂, hu₂⟩ |
      ⟨m₂, hm₂, f₂, hy₂, hb₂, hf₂, τ₂, hτb₂, hτd₂, hc₂, hu₂⟩
  · let g := rnAdd m₁ m₂ (m₁ + m₂) rfl
    obtain ⟨τ, hτb, hτd, hc, hl⟩ := prod_model g τ₁ τ₂ hc₁ hc₂ (k := ((m₁ + m₂ : ℕ) : ℤ))
      (by push_cast; ring)
    refine Or.inl ⟨m₁ + m₂, by push_cast [productAtlas_lab, hdim]; omega, ?_⟩
    refine ⟨(f₁.prod f₂).transHomeomorph
      ((Homeomorph.prodProdProdComm _ _ _ _).trans (g.prodCongr W)),
      ⟨hy₁, hy₂⟩, fun z hz => ⟨?_, ?_⟩, τ, hτb.trans (hbdry _ _ hτb₁ hτb₂),
      fun s => (hτd s).trans (hdims _ _ s (hτd₁ _) (hτd₂ _)), hc, fun z hz => ?_⟩
    · show W ((f₁ z.1).2, (f₂ z.2).2) = _
      rw [(hf₁ z.1 hz.1).1, (hf₂ z.2 hz.2).1]
      exact hadd z
    · rintro (h | h)
      · exact (hf₁ z.1 hz.1).2 h
      · exact (hf₂ z.2 hz.2).2 h
    · show (SA.chartLevel _ z.1, SB.chartLevel _ z.2) = τ.level (g ((f₁ z.1).1, (f₂ z.2).1))
      rw [hl, hu₁ z.1 hz.1, hu₂ z.2 hz.2]
  · let g : VFC.Rn m₁ × (Set.Ici (0 : ℝ) × VFC.Rn m₂) ≃ₜ Set.Ici (0 : ℝ) × VFC.Rn (m₁ + m₂) :=
      (Homeomorph.prodAssoc _ _ _).symm.trans
        ((Homeomorph.prodCongr (Homeomorph.prodComm _ _) (Homeomorph.refl _)).trans
          ((Homeomorph.prodAssoc _ _ _).trans
            (Homeomorph.prodCongr (Homeomorph.refl _) (rnAdd m₁ m₂ _ rfl))))
    obtain ⟨τ, hτb, hτd, hc, hl⟩ := prod_model g τ₁ τ₂ hc₁ hc₂ (k := ((m₁ + m₂ : ℕ) : ℤ) + 1)
      (by push_cast; ring)
    refine Or.inr ⟨m₁ + m₂, by push_cast [productAtlas_lab, hdim]; omega, ?_⟩
    refine ⟨(f₁.prod f₂).transHomeomorph
      ((Homeomorph.prodProdProdComm _ _ _ _).trans (g.prodCongr W)),
      ⟨hy₁, hy₂⟩, Or.inr hb₂, fun z hz => ⟨?_, ?_⟩, τ, hτb.trans (hbdry _ _ hτb₁ hτb₂),
      fun s => (hτd s).trans (hdims _ _ s (hτd₁ _) (hτd₂ _)), hc, fun z hz => ?_⟩
    · show W ((f₁ z.1).2, (f₂ z.2).2) = _
      rw [(hf₁ z.1 hz.1).1, (hf₂ z.2 hz.2).1]
      exact hadd z
    · show (z.1 ∈ SA.atlas.charts.bd _ ∨ z.2 ∈ SB.atlas.charts.bd _) ↔ (f₂ z.2).1.1.1 = 0
      rw [← (hf₂ z.2 hz.2).2]
      exact or_iff_right (hf₁ z.1 hz.1).2
    · show (SA.chartLevel _ z.1, SB.chartLevel _ z.2) = τ.level (g ((f₁ z.1).1, (f₂ z.2).1))
      rw [hl, hu₁ z.1 hz.1, hu₂ z.2 hz.2]
  · let g : (Set.Ici (0 : ℝ) × VFC.Rn m₁) × VFC.Rn m₂ ≃ₜ Set.Ici (0 : ℝ) × VFC.Rn (m₁ + m₂) :=
      (Homeomorph.prodAssoc _ _ _).trans
        (Homeomorph.prodCongr (Homeomorph.refl _) (rnAdd m₁ m₂ _ rfl))
    obtain ⟨τ, hτb, hτd, hc, hl⟩ := prod_model g τ₁ τ₂ hc₁ hc₂ (k := ((m₁ + m₂ : ℕ) : ℤ) + 1)
      (by push_cast; ring)
    refine Or.inr ⟨m₁ + m₂, by push_cast [productAtlas_lab, hdim]; omega, ?_⟩
    refine ⟨(f₁.prod f₂).transHomeomorph
      ((Homeomorph.prodProdProdComm _ _ _ _).trans (g.prodCongr W)),
      ⟨hy₁, hy₂⟩, Or.inl hb₁, fun z hz => ⟨?_, ?_⟩, τ, hτb.trans (hbdry _ _ hτb₁ hτb₂),
      fun s => (hτd s).trans (hdims _ _ s (hτd₁ _) (hτd₂ _)), hc, fun z hz => ?_⟩
    · show W ((f₁ z.1).2, (f₂ z.2).2) = _
      rw [(hf₁ z.1 hz.1).1, (hf₂ z.2 hz.2).1]
      exact hadd z
    · show (z.1 ∈ SA.atlas.charts.bd _ ∨ z.2 ∈ SB.atlas.charts.bd _) ↔ (f₁ z.1).1.1.1 = 0
      rw [← (hf₁ z.1 hz.1).2]
      exact or_iff_left (hf₂ z.2 hz.2).2
    · show (SA.chartLevel _ z.1, SB.chartLevel _ z.2) = τ.level (g ((f₁ z.1).1, (f₂ z.2).1))
      rw [hl, hu₁ z.1 hz.1, hu₂ z.2 hz.2]
  · let g : (Set.Ici (0 : ℝ) × VFC.Rn m₁) × (Set.Ici (0 : ℝ) × VFC.Rn m₂) ≃ₜ
        Set.Ici (0 : ℝ) × VFC.Rn (m₁ + 1 + m₂) :=
      (Homeomorph.prodProdProdComm _ _ _ _).trans
        ((Homeomorph.prodCongr quadrant (Homeomorph.refl _)).trans
          ((Homeomorph.prodAssoc _ _ _).trans
            (Homeomorph.prodCongr (Homeomorph.refl _)
              (((Homeomorph.prodAssoc ℝ (VFC.Rn m₁) (VFC.Rn m₂)).symm.trans
                ((Homeomorph.prodCongr (Homeomorph.prodComm _ _) (Homeomorph.refl _)).trans
                  (Homeomorph.prodAssoc _ _ _))).trans (rnAddOne m₁ m₂ _ rfl)))))
    obtain ⟨τ, hτb, hτd, hc, hl⟩ := prod_model g τ₁ τ₂ hc₁ hc₂
      (k := ((m₁ + 1 + m₂ : ℕ) : ℤ) + 1) (by push_cast; ring)
    refine Or.inr ⟨m₁ + 1 + m₂, by push_cast [productAtlas_lab, hdim]; omega, ?_⟩
    refine ⟨(f₁.prod f₂).transHomeomorph
      ((Homeomorph.prodProdProdComm _ _ _ _).trans (g.prodCongr W)),
      ⟨hy₁, hy₂⟩, Or.inl hb₁, fun z hz => ⟨?_, ?_⟩, τ, hτb.trans (hbdry _ _ hτb₁ hτb₂),
      fun s => (hτd s).trans (hdims _ _ s (hτd₁ _) (hτd₂ _)), hc, fun z hz => ?_⟩
    · show W ((f₁ z.1).2, (f₂ z.2).2) = _
      rw [(hf₁ z.1 hz.1).1, (hf₂ z.2 hz.2).1]
      exact hadd z
    · show (z.1 ∈ SA.atlas.charts.bd _ ∨ z.2 ∈ SB.atlas.charts.bd _) ↔
        (quadrant ((f₁ z.1).1.1, (f₂ z.2).1.1)).1.1 = 0
      rw [quadrant_fst_eq_zero, (hf₁ z.1 hz.1).2, (hf₂ z.2 hz.2).2]
    · show (SA.chartLevel _ z.1, SB.chartLevel _ z.2) = τ.level (g ((f₁ z.1).1, (f₂ z.2).1))
      rw [hl, hu₁ z.1 hz.1, hu₂ z.2 hz.2]

theorem pLifts (I J : Finset (ι ⊕ κ)) (h : I ⊆ J)
    (y : (productAtlas SA.atlas SB.atlas).charts.space J)
    (x : (productAtlas SA.atlas SB.atlas).charts.space I)
    (hf : GA.Foot (productAtlas SA.atlas SB.atlas).transitions I J y x)
    (hx : x ∈ (productAtlas SA.atlas SB.atlas).charts.reg I) :
    StratifiedLocalProjection (prodStrat SA.baseStrata SB.baseStrata)
      (productAtlas SA.atlas SB.atlas) (pLevel SA SB) I J y := by
  have h' := (foot_prod SA.atlas SB.atlas I J y x).1 hf
  exact pLocal SA SB I J y
    (SA.stratified_lifts _ _ (toLeft_mono h) _ _ h'.1 hx.1)
    (SB.stratified_lifts _ _ (toRight_mono h) _ _ h'.2 hx.2)

/-! ### Orientation lines -/

/-- The product orientation lines. -/
def pLine (s : S₁ × S₂) : GradedOrientationLine :=
  (SA.orientData.line s.1).tensor (SB.orientData.line s.2)

/-- A codimension one incidence of the product moves in exactly one factor. -/
theorem step_split {s t : S₁ × S₂} (h : s ≤ t)
    (hd : (prodStrat SA.baseStrata SB.baseStrata).dim t =
      (prodStrat SA.baseStrata SB.baseStrata).dim s + 1)
    (hm₁ : StrictMono SA.baseStrata.dim) (hm₂ : StrictMono SB.baseStrata.dim) :
    (t.2 = s.2 ∧ SA.baseStrata.dim t.1 = SA.baseStrata.dim s.1 + 1) ∨
      (t.2 ≠ s.2 ∧ t.1 = s.1 ∧ SB.baseStrata.dim t.2 = SB.baseStrata.dim s.2 + 1) := by
  have hd' : SA.baseStrata.dim t.1 + SB.baseStrata.dim t.2 =
      SA.baseStrata.dim s.1 + SB.baseStrata.dim s.2 + 1 := hd
  by_cases h2 : t.2 = s.2
  · refine Or.inl ⟨h2, ?_⟩
    rw [h2] at hd'
    omega
  · have lt2 := hm₂ (lt_of_le_of_ne h.2 (Ne.symm h2))
    have h1 : t.1 = s.1 := by
      by_contra h1
      have lt1 := hm₁ (lt_of_le_of_ne h.1 (Ne.symm h1))
      omega
    refine Or.inr ⟨h2, h1, ?_⟩
    rw [h1] at hd'
    omega

theorem step_dims {a c : S₁} {b e : S₂} (h : ((a, b) : S₁ × S₂) ≤ (c, e))
    (hd : (prodStrat SA.baseStrata SB.baseStrata).dim (c, e) =
      (prodStrat SA.baseStrata SB.baseStrata).dim (a, b) + 1)
    (hm₁ : StrictMono SA.baseStrata.dim) (hm₂ : StrictMono SB.baseStrata.dim) :
    (e = b ∧ SA.baseStrata.dim c = SA.baseStrata.dim a + 1 ∧
        SB.baseStrata.dim e = SB.baseStrata.dim b) ∨
      (e ≠ b ∧ c = a ∧ SA.baseStrata.dim c = SA.baseStrata.dim a ∧
        SB.baseStrata.dim e = SB.baseStrata.dim b + 1) := by
  rcases step_split SA SB h hd hm₁ hm₂ with ⟨x, z⟩ | ⟨x, x', z⟩
  · exact Or.inl ⟨x, z, congrArg _ x⟩
  · exact Or.inr ⟨x, x', congrArg _ x', z⟩

/-- Identification of the lines of equal strata. -/
def lineCast {a b : S₁} (h : a = b) :
    (SA.orientData.line a).carrier ≃ₗ[ℤ] (SA.orientData.line b).carrier := by
  subst h; exact LinearEquiv.refl ℤ _

def lineCast' {a b : S₂} (h : a = b) :
    (SB.orientData.line a).carrier ≃ₗ[ℤ] (SB.orientData.line b).carrier := by
  subst h; exact LinearEquiv.refl ℤ _

/-- The product coboundary: `∂ ⊗ 1` along the first factor and `(-1)^{|o_s|} ⊗ ∂` along the
second one. -/
def pCob (hm₁ : StrictMono SA.baseStrata.dim)
    (hm₂ : StrictMono SB.baseStrata.dim) (s t : S₁ × S₂) (h : s ≤ t)
    (hd : (prodStrat SA.baseStrata SB.baseStrata).dim t =
      (prodStrat SA.baseStrata SB.baseStrata).dim s + 1) :
    (pLine SA SB s).carrier ≃ₗ[ℤ] (pLine SA SB t).carrier :=
  if h2 : t.2 = s.2 then
    TensorProduct.congr
      (SA.orientData.coboundary h.1 (by
        rcases step_split SA SB h hd hm₁ hm₂ with x | x
        · exact x.2
        · exact (x.1 h2).elim))
      (lineCast' SB h2.symm)
  else
    (TensorProduct.congr
      (lineCast SA (show s.1 = t.1 from by
        rcases step_split SA SB h hd hm₁ hm₂ with x | x
        · exact (h2 x.1).elim
        · exact x.2.1.symm))
      (SB.orientData.coboundary h.2 (by
        rcases step_split SA SB h hd hm₁ hm₂ with x | x
        · exact (h2 x.1).elim
        · exact x.2.2))).trans (sgnEquiv (SA.orientData.line s.1).parity _)

theorem pCob_odd (hm₁ : StrictMono SA.baseStrata.dim)
    (hm₂ : StrictMono SB.baseStrata.dim) (s t : S₁ × S₂) (h : s ≤ t)
    (hd : (prodStrat SA.baseStrata SB.baseStrata).dim t =
      (prodStrat SA.baseStrata SB.baseStrata).dim s + 1) :
    (pLine SA SB t).parity = (pLine SA SB s).parity + 1 := by
  show (SA.orientData.line t.1).parity + (SB.orientData.line t.2).parity =
    (SA.orientData.line s.1).parity + (SB.orientData.line s.2).parity + 1
  rcases step_split SA SB h hd hm₁ hm₂ with ⟨h2, h1⟩ | ⟨_, h1, h2⟩
  · rw [SA.orientData.coboundary_odd h.1 h1, h2]
    ring
  · rw [SB.orientData.coboundary_odd h.2 h2, h1]
    ring

/-- The product orientation data. -/
def pOrient (hm₁ : StrictMono SA.baseStrata.dim)
    (hm₂ : StrictMono SB.baseStrata.dim) :
    StratumOrientationData (S₁ × S₂) (prodStrat SA.baseStrata SB.baseStrata).dim where
  line := pLine SA SB
  coboundary s t h hd := pCob SA SB hm₁ hm₂ s t h hd
  coboundary_odd s t h hd := pCob_odd SA SB hm₁ hm₂ s t h hd

/-! ### Orientation sheaves -/

/-- The first factor of a regular point. -/
def pr₁ (K : Finset (ι ⊕ κ)) (y : (productAtlas SA.atlas SB.atlas).Regular K) :
    SA.atlas.Regular K.toLeft := ⟨y.val.1, y.property.1⟩

def pr₂ (K : Finset (ι ⊕ κ)) (y : (productAtlas SA.atlas SB.atlas).Regular K) :
    SB.atlas.Regular K.toRight := ⟨y.val.2, y.property.2⟩

theorem continuous_pr₁ (K : Finset (ι ⊕ κ)) : Continuous (pr₁ SA SB K) :=
  (continuous_fst.comp continuous_subtype_val).subtype_mk _

theorem continuous_pr₂ (K : Finset (ι ⊕ κ)) : Continuous (pr₂ SA SB K) :=
  (continuous_snd.comp continuous_subtype_val).subtype_mk _

/-- The first factor of a point of a closed stratum. -/
def q₁ (K : Finset (ι ⊕ κ)) (s : S₁ × S₂)
    (y : ↥(regClosedStratum (productAtlas SA.atlas SB.atlas) (pLevel SA SB) K s)) :
    ↥(regClosedStratum SA.atlas SA.chartLevel K.toLeft s.1) :=
  ⟨pr₁ SA SB K y.val, y.property.1⟩

def q₂ (K : Finset (ι ⊕ κ)) (s : S₁ × S₂)
    (y : ↥(regClosedStratum (productAtlas SA.atlas SB.atlas) (pLevel SA SB) K s)) :
    ↥(regClosedStratum SB.atlas SB.chartLevel K.toRight s.2) :=
  ⟨pr₂ SA SB K y.val, y.property.2⟩

theorem continuous_q₁ (K : Finset (ι ⊕ κ)) (s : S₁ × S₂) : Continuous (q₁ SA SB K s) :=
  ((continuous_pr₁ SA SB K).comp continuous_subtype_val).subtype_mk _

theorem continuous_q₂ (K : Finset (ι ⊕ κ)) (s : S₁ × S₂) : Continuous (q₂ SA SB K s) :=
  ((continuous_pr₂ SA SB K).comp continuous_subtype_val).subtype_mk _

local notation "NA" => SA.normalCompat
local notation "NB" => SB.normalCompat

/-- The orientation system of the product regular locus. -/
def pRegOrient (K : Finset (ι ⊕ κ)) :
    GA.OrientationSystem ((productAtlas SA.atlas SB.atlas).Regular K) ℤ :=
  boxSystem (SA.normalCompat.regOrient K.toLeft) (SB.normalCompat.regOrient K.toRight)
    (pr₁ SA SB K) (pr₂ SA SB K) (continuous_pr₁ SA SB K) (continuous_pr₂ SA SB K)

/-- The orientation system of a product closed stratum. -/
def pStrOrient (K : Finset (ι ⊕ κ)) (s : S₁ × S₂) :
    GA.OrientationSystem
      ↥(regClosedStratum (productAtlas SA.atlas SB.atlas) (pLevel SA SB) K s) ℤ :=
  boxSystem (SA.normalCompat.stratumOrient K.toLeft s.1)
    (SB.normalCompat.stratumOrient K.toRight s.2)
    (q₁ SA SB K s) (q₂ SA SB K s) (continuous_q₁ SA SB K s) (continuous_q₂ SA SB K s)

def ΦR (K : Finset (ι ⊕ κ)) (y : (productAtlas SA.atlas SB.atlas).Regular K) :
    (pRegOrient SA SB K).fiber y ≃ₗ[ℤ]
      (SA.normalCompat.regOrient K.toLeft).fiber (pr₁ SA SB K y) ⊗[ℤ]
        (SB.normalCompat.regOrient K.toRight).fiber (pr₂ SA SB K y) :=
  boxFibZ (SA.normalCompat.regOrient K.toLeft) (SB.normalCompat.regOrient K.toRight)
    (pr₁ SA SB K) (pr₂ SA SB K) (continuous_pr₁ SA SB K) (continuous_pr₂ SA SB K) y

def ΦS (K : Finset (ι ⊕ κ)) (s : S₁ × S₂)
    (y : ↥(regClosedStratum (productAtlas SA.atlas SB.atlas) (pLevel SA SB) K s)) :
    (pStrOrient SA SB K s).fiber y ≃ₗ[ℤ]
      (SA.normalCompat.stratumOrient K.toLeft s.1).fiber (q₁ SA SB K s y) ⊗[ℤ]
        (SB.normalCompat.stratumOrient K.toRight s.2).fiber (q₂ SA SB K s y) :=
  boxFibZ (SA.normalCompat.stratumOrient K.toLeft s.1)
    (SB.normalCompat.stratumOrient K.toRight s.2) (q₁ SA SB K s) (q₂ SA SB K s)
    (continuous_q₁ SA SB K s) (continuous_q₂ SA SB K s) y

/-- The product normal identification. -/
def pNormal (K : Finset (ι ⊕ κ)) (s : S₁ × S₂)
    (y : ↥(regClosedStratum (productAtlas SA.atlas SB.atlas) (pLevel SA SB) K s)) :
    (pStrOrient SA SB K s).fiber y ⊗[ℤ] (pLine SA SB s).carrier ≃ₗ[ℤ]
      (pRegOrient SA SB K).fiber y.val :=
  (TensorProduct.congr (ΦS SA SB K s y) (LinearEquiv.refl ℤ _)).trans
    ((TensorProduct.tensorTensorTensorComm ℤ
        ((SA.normalCompat.stratumOrient K.toLeft s.1).fiber (q₁ SA SB K s y))
        ((SB.normalCompat.stratumOrient K.toRight s.2).fiber (q₂ SA SB K s y))
        (SA.orientData.line s.1).carrier (SB.orientData.line s.2).carrier).trans
      ((TensorProduct.congr (SA.normalCompat.normalIso K.toLeft s.1 (q₁ SA SB K s y))
        (SB.normalCompat.normalIso K.toRight s.2 (q₂ SA SB K s y))).trans
        (ΦR SA SB K y.val).symm))

theorem pNormal_tmul (K : Finset (ι ⊕ κ)) (s : S₁ × S₂)
    (y : ↥(regClosedStratum (productAtlas SA.atlas SB.atlas) (pLevel SA SB) K s))
    (w : (pStrOrient SA SB K s).fiber y)
    (a : (SA.normalCompat.stratumOrient K.toLeft s.1).fiber (q₁ SA SB K s y))
    (b : (SB.normalCompat.stratumOrient K.toRight s.2).fiber (q₂ SA SB K s y))
    (hw : ΦS SA SB K s y w = a ⊗ₜ[ℤ] b) (v₁ : (SA.orientData.line s.1).carrier)
    (v₂ : (SB.orientData.line s.2).carrier) :
    ΦR SA SB K y.val (pNormal SA SB K s y (w ⊗ₜ[ℤ] (v₁ ⊗ₜ[ℤ] v₂))) =
      SA.normalCompat.normalIso K.toLeft s.1 (q₁ SA SB K s y) (a ⊗ₜ[ℤ] v₁) ⊗ₜ[ℤ]
        SB.normalCompat.normalIso K.toRight s.2 (q₂ SA SB K s y) (b ⊗ₜ[ℤ] v₂) := by
  unfold pNormal
  simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply, hw]
  exact LinearEquiv.apply_symm_apply _ _

/-- Linear maps out of `fibre ⊗ line` agree if they agree on pure tensors. -/
theorem pExt {M : Type} [AddCommGroup M] [Module ℤ M] (K : Finset (ι ⊕ κ)) (s : S₁ × S₂)
    (y : ↥(regClosedStratum (productAtlas SA.atlas SB.atlas) (pLevel SA SB) K s))
    (f g : (pStrOrient SA SB K s).fiber y ⊗[ℤ] (pLine SA SB s).carrier → M)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hfa : ∀ x z, f (x + z) = f x + f z)
    (hga : ∀ x z, g (x + z) = g x + g z)
    (h : ∀ (w : (pStrOrient SA SB K s).fiber y)
      (a : (SA.normalCompat.stratumOrient K.toLeft s.1).fiber (q₁ SA SB K s y))
      (b : (SB.normalCompat.stratumOrient K.toRight s.2).fiber (q₂ SA SB K s y)),
      ΦS SA SB K s y w = a ⊗ₜ[ℤ] b → ∀ (v₁ : (SA.orientData.line s.1).carrier)
        (v₂ : (SB.orientData.line s.2).carrier),
        f (w ⊗ₜ[ℤ] (v₁ ⊗ₜ[ℤ] v₂)) = g (w ⊗ₜ[ℤ] (v₁ ⊗ₜ[ℤ] v₂))) (x) : f x = g x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [hf0, hg0]
  | add x z hx hz => rw [hfa, hga, hx, hz]
  | tmul w v =>
    obtain ⟨t, rfl⟩ := (ΦS SA SB K s y).symm.surjective w
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, TensorProduct.zero_tmul, hf0, hg0]
    | add x z hx hz => rw [map_add, TensorProduct.add_tmul, hfa, hga, hx, hz]
    | tmul a b =>
      change TensorProduct ℤ (SA.orientData.line s.1).carrier (SB.orientData.line s.2).carrier at v
      induction v using TensorProduct.induction_on with
      | zero =>
        exact (congrArg f (TensorProduct.tmul_zero _ _)).trans
          (hf0.trans (hg0.symm.trans (congrArg g (TensorProduct.tmul_zero _ _)).symm))
      | add x z hx hz =>
        exact (congrArg f (TensorProduct.tmul_add _ _ _)).trans ((hfa _ _).trans
          ((congrArg₂ (· + ·) hx hz).trans ((hga _ _).symm.trans
            (congrArg g (TensorProduct.tmul_add _ _ _)).symm)))
      | tmul v₁ v₂ => exact h _ a b (LinearEquiv.apply_symm_apply _ _) v₁ v₂

/-! ### Boundary identifications -/

/-- Identification of stalks of the same closed stratum. -/
def strCast {I : Finset ι} {a b : S₁} (h : a = b)
    (p : ↥(regClosedStratum SA.atlas SA.chartLevel I a))
    (p' : ↥(regClosedStratum SA.atlas SA.chartLevel I b)) (hp : p.val = p'.val) :
    (SA.normalCompat.stratumOrient I a).fiber p ≃ₗ[ℤ]
      (SA.normalCompat.stratumOrient I b).fiber p' := by
  subst h
  obtain rfl : p = p' := Subtype.ext hp
  exact LinearEquiv.refl ℤ _

def strCast' {I : Finset κ} {a b : S₂} (h : a = b)
    (p : ↥(regClosedStratum SB.atlas SB.chartLevel I a))
    (p' : ↥(regClosedStratum SB.atlas SB.chartLevel I b)) (hp : p.val = p'.val) :
    (SB.normalCompat.stratumOrient I a).fiber p ≃ₗ[ℤ]
      (SB.normalCompat.stratumOrient I b).fiber p' := by
  subst h
  obtain rfl : p = p' := Subtype.ext hp
  exact LinearEquiv.refl ℤ _

/-- Normal identifications are compatible with equal strata. -/
theorem normal_cast {I : Finset ι} {a b : S₁} (h : a = b)
    (p : ↥(regClosedStratum SA.atlas SA.chartLevel I a))
    (p' : ↥(regClosedStratum SA.atlas SA.chartLevel I b)) (hp : p.val = p'.val)
    (ω : (SA.normalCompat.stratumOrient I a).fiber p) (v : (SA.orientData.line a).carrier)
    (z : (SA.normalCompat.regOrient I).fiber p.val)
    (z' : (SA.normalCompat.regOrient I).fiber p'.val) (hz : HEq z z')
    (hω : SA.normalCompat.normalIso I a p (ω ⊗ₜ[ℤ] v) = z) :
    SA.normalCompat.normalIso I b p' (strCast SA h p p' hp ω ⊗ₜ[ℤ] lineCast SA h v) = z' := by
  subst h
  obtain rfl : p = p' := Subtype.ext hp
  obtain rfl := eq_of_heq hz
  exact hω

theorem normal_cast' {I : Finset κ} {a b : S₂} (h : a = b)
    (p : ↥(regClosedStratum SB.atlas SB.chartLevel I a))
    (p' : ↥(regClosedStratum SB.atlas SB.chartLevel I b)) (hp : p.val = p'.val)
    (ω : (SB.normalCompat.stratumOrient I a).fiber p) (v : (SB.orientData.line a).carrier)
    (z : (SB.normalCompat.regOrient I).fiber p.val)
    (z' : (SB.normalCompat.regOrient I).fiber p'.val) (hz : HEq z z')
    (hω : SB.normalCompat.normalIso I a p (ω ⊗ₜ[ℤ] v) = z) :
    SB.normalCompat.normalIso I b p' (strCast' SB h p p' hp ω ⊗ₜ[ℤ] lineCast' SB h v) = z' := by
  subst h
  obtain rfl : p = p' := Subtype.ext hp
  obtain rfl := eq_of_heq hz
  exact hω

/-- The product boundary identification. -/
def pBoundary (hm₁ : StrictMono SA.baseStrata.dim)
    (hm₂ : StrictMono SB.baseStrata.dim) (K : Finset (ι ⊕ κ)) (s t : S₁ × S₂) (h : s ≤ t)
    (hd : (prodStrat SA.baseStrata SB.baseStrata).dim t =
      (prodStrat SA.baseStrata SB.baseStrata).dim s + 1)
    (y : ↥(regClosedStratum (productAtlas SA.atlas SB.atlas) (pLevel SA SB) K s)) :
    (pStrOrient SA SB K t).fiber ⟨y.val, le_trans y.property h⟩ ≃ₗ[ℤ]
      (pStrOrient SA SB K s).fiber y :=
  if h2 : t.2 = s.2 then
    (ΦS SA SB K t ⟨y.val, le_trans y.property h⟩).trans
      ((TensorProduct.congr
        (SA.normalCompat.boundaryIso K.toLeft h.1 (by
          rcases step_split SA SB h hd hm₁ hm₂ with x | x
          · exact x.2
          · exact (x.1 h2).elim) (q₁ SA SB K s y))
        (strCast' SB h2 (q₂ SA SB K t ⟨y.val, le_trans y.property h⟩) (q₂ SA SB K s y)
          rfl)).trans (ΦS SA SB K s y).symm)
  else
    (ΦS SA SB K t ⟨y.val, le_trans y.property h⟩).trans
      ((TensorProduct.congr
        (strCast SA (show t.1 = s.1 from by
          rcases step_split SA SB h hd hm₁ hm₂ with x | x
          · exact (h2 x.1).elim
          · exact x.2.1) (q₁ SA SB K t ⟨y.val, le_trans y.property h⟩) (q₁ SA SB K s y) rfl)
        (SB.normalCompat.boundaryIso K.toRight h.2 (by
          rcases step_split SA SB h hd hm₁ hm₂ with x | x
          · exact (h2 x.1).elim
          · exact x.2.2) (q₂ SA SB K s y))).trans
        ((sgnEquiv (SA.orientData.line s.1).parity _).trans (ΦS SA SB K s y).symm))

/-! ### Comparison along footprints -/

def pFootReg (I J : Finset (ι ⊕ κ)) (y : (productAtlas SA.atlas SB.atlas).Regular J)
    (x : (productAtlas SA.atlas SB.atlas).Regular I)
    (hf : GA.Foot (productAtlas SA.atlas SB.atlas).transitions I J y.val x.val) :
    (pRegOrient SA SB I).fiber x ≃ₗ[ℤ] (pRegOrient SA SB J).fiber y :=
  (ΦR SA SB I x).trans
    ((TensorProduct.congr
      (SA.normalCompat.footRegIso I.toLeft J.toLeft (pr₁ SA SB J y) (pr₁ SA SB I x)
        ((foot_prod SA.atlas SB.atlas I J y.val x.val).1 hf).1)
      (SB.normalCompat.footRegIso I.toRight J.toRight (pr₂ SA SB J y) (pr₂ SA SB I x)
        ((foot_prod SA.atlas SB.atlas I J y.val x.val).1 hf).2)).trans (ΦR SA SB J y).symm)

def pFootStr (I J : Finset (ι ⊕ κ)) (s : S₁ × S₂)
    (y : ↥(regClosedStratum (productAtlas SA.atlas SB.atlas) (pLevel SA SB) J s))
    (x : ↥(regClosedStratum (productAtlas SA.atlas SB.atlas) (pLevel SA SB) I s))
    (hf : GA.Foot (productAtlas SA.atlas SB.atlas).transitions I J y.val.val x.val.val) :
    (pStrOrient SA SB I s).fiber x ≃ₗ[ℤ] (pStrOrient SA SB J s).fiber y :=
  (ΦS SA SB I s x).trans
    ((TensorProduct.congr
      (SA.normalCompat.footStratumIso I.toLeft J.toLeft s.1 (q₁ SA SB J s y) (q₁ SA SB I s x)
        ((foot_prod SA.atlas SB.atlas I J y.val.val x.val.val).1 hf).1)
      (SB.normalCompat.footStratumIso I.toRight J.toRight s.2 (q₂ SA SB J s y) (q₂ SA SB I s x)
        ((foot_prod SA.atlas SB.atlas I J y.val.val x.val.val).1 hf).2)).trans
      (ΦS SA SB J s y).symm)

theorem p_foot_compat (I J : Finset (ι ⊕ κ)) (s : S₁ × S₂)
    (y : ↥(regClosedStratum (productAtlas SA.atlas SB.atlas) (pLevel SA SB) J s))
    (x : ↥(regClosedStratum (productAtlas SA.atlas SB.atlas) (pLevel SA SB) I s))
    (hf : GA.Foot (productAtlas SA.atlas SB.atlas).transitions I J y.val.val x.val.val)
    (ω : (pStrOrient SA SB I s).fiber x) (v : (pLine SA SB s).carrier) :
    pNormal SA SB J s y (pFootStr SA SB I J s y x hf ω ⊗ₜ[ℤ] v) =
      pFootReg SA SB I J y.val x.val hf (pNormal SA SB I s x (ω ⊗ₜ[ℤ] v)) := by
  refine pExt SA SB I s x
    (fun z => pNormal SA SB J s y
      (TensorProduct.congr (pFootStr SA SB I J s y x hf) (LinearEquiv.refl ℤ _) z))
    (fun z => pFootReg SA SB I J y.val x.val hf (pNormal SA SB I s x z))
    (by simp only [map_zero]) (by simp only [map_zero])
    (fun a b => by simp only [map_add]) (fun a b => by simp only [map_add])
    (fun w a b hw v₁ v₂ => ?_) (ω ⊗ₜ[ℤ] v)
  apply (ΦR SA SB J y.val).injective
  show ΦR SA SB J y.val (pNormal SA SB J s y
      (pFootStr SA SB I J s y x hf w ⊗ₜ[ℤ] (v₁ ⊗ₜ[ℤ] v₂))) =
    ΦR SA SB J y.val (pFootReg SA SB I J y.val x.val hf
      (pNormal SA SB I s x (w ⊗ₜ[ℤ] (v₁ ⊗ₜ[ℤ] v₂))))
  have h1 : ΦS SA SB J s y (pFootStr SA SB I J s y x hf w) =
      SA.normalCompat.footStratumIso I.toLeft J.toLeft s.1 (q₁ SA SB J s y) (q₁ SA SB I s x)
        ((foot_prod SA.atlas SB.atlas I J y.val.val x.val.val).1 hf).1 a ⊗ₜ[ℤ]
      SB.normalCompat.footStratumIso I.toRight J.toRight s.2 (q₂ SA SB J s y) (q₂ SA SB I s x)
        ((foot_prod SA.atlas SB.atlas I J y.val.val x.val.val).1 hf).2 b := by
    unfold pFootStr
    simp only [LinearEquiv.trans_apply, hw, TensorProduct.congr_tmul,
      LinearEquiv.apply_symm_apply]
  rw [pNormal_tmul SA SB J s y _ _ _ h1,
    SA.normalCompat.foot_compat _ _ _ _ (q₁ SA SB I s x),
    SB.normalCompat.foot_compat _ _ _ _ (q₂ SA SB I s x)]
  unfold pFootReg
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    pNormal_tmul SA SB I s x w a b hw, TensorProduct.congr_tmul]
  rfl

theorem p_diagram (hm₁ : StrictMono SA.baseStrata.dim)
    (hm₂ : StrictMono SB.baseStrata.dim)
    (K : Finset (ι ⊕ κ)) (s t : S₁ × S₂) (h : s ≤ t)
    (hd : (prodStrat SA.baseStrata SB.baseStrata).dim t =
      (prodStrat SA.baseStrata SB.baseStrata).dim s + 1)
    (y : ↥(regClosedStratum (productAtlas SA.atlas SB.atlas) (pLevel SA SB) K s))
    (θ : (pStrOrient SA SB K t).fiber ⟨y.val, le_trans y.property h⟩)
    (v : (pLine SA SB s).carrier) :
    pNormal SA SB K t ⟨y.val, le_trans y.property h⟩
        (θ ⊗ₜ[ℤ] pCob SA SB hm₁ hm₂ s t h hd v) =
      pNormal SA SB K s y (pBoundary SA SB hm₁ hm₂ K s t h hd y θ ⊗ₜ[ℤ] v) := by
  obtain ⟨w, rfl⟩ := (ΦS SA SB K t ⟨y.val, le_trans y.property h⟩).symm.surjective θ
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.zero_tmul]
  | add x z hx hz => simp only [map_add, TensorProduct.add_tmul, hx, hz]
  | tmul a b =>
    refine LinearMap.congr_fun (show
      (pNormal SA SB K t ⟨y.val, le_trans y.property h⟩).toLinearMap ∘ₗ
        (TensorProduct.mk ℤ _ _ ((ΦS SA SB K t ⟨y.val, le_trans y.property h⟩).symm
          (a ⊗ₜ[ℤ] b))) ∘ₗ (pCob SA SB hm₁ hm₂ s t h hd).toLinearMap =
      (pNormal SA SB K s y).toLinearMap ∘ₗ
        (TensorProduct.mk ℤ _ _ (pBoundary SA SB hm₁ hm₂ K s t h hd y
          ((ΦS SA SB K t ⟨y.val, le_trans y.property h⟩).symm (a ⊗ₜ[ℤ] b))))
      from TensorProduct.ext' fun v₁ v₂ => ?_) v
    show pNormal SA SB K t ⟨y.val, le_trans y.property h⟩
          ((ΦS SA SB K t ⟨y.val, le_trans y.property h⟩).symm (a ⊗ₜ[ℤ] b) ⊗ₜ[ℤ]
            pCob SA SB hm₁ hm₂ s t h hd (v₁ ⊗ₜ[ℤ] v₂)) =
        pNormal SA SB K s y (pBoundary SA SB hm₁ hm₂ K s t h hd y
          ((ΦS SA SB K t ⟨y.val, le_trans y.property h⟩).symm (a ⊗ₜ[ℤ] b)) ⊗ₜ[ℤ]
            (v₁ ⊗ₜ[ℤ] v₂) :
          (pStrOrient SA SB K s).fiber y ⊗[ℤ] (pLine SA SB s).carrier)
    apply (ΦR SA SB K y.val).injective
    have hθ : ΦS SA SB K t ⟨y.val, le_trans y.property h⟩
        ((ΦS SA SB K t ⟨y.val, le_trans y.property h⟩).symm (a ⊗ₜ[ℤ] b)) = a ⊗ₜ[ℤ] b :=
      LinearEquiv.apply_symm_apply _ _
    by_cases h2 : t.2 = s.2
    · have h1 : SA.baseStrata.dim t.1 = SA.baseStrata.dim s.1 + 1 := by
        rcases step_split SA SB h hd hm₁ hm₂ with x | x
        · exact x.2
        · exact (x.1 h2).elim
      have hcob : pCob SA SB hm₁ hm₂ s t h hd (v₁ ⊗ₜ[ℤ] v₂) =
          SA.orientData.coboundary h.1 h1 v₁ ⊗ₜ[ℤ] lineCast' SB h2.symm v₂ := by
        unfold pCob
        rw [dif_pos h2]
        rfl
      have hbd : ΦS SA SB K s y (pBoundary SA SB hm₁ hm₂ K s t h hd y
          ((ΦS SA SB K t ⟨y.val, le_trans y.property h⟩).symm (a ⊗ₜ[ℤ] b))) =
          SA.normalCompat.boundaryIso K.toLeft h.1 h1 (q₁ SA SB K s y) a ⊗ₜ[ℤ]
            strCast' SB h2 (q₂ SA SB K t ⟨y.val, le_trans y.property h⟩)
              (q₂ SA SB K s y) rfl b := by
        unfold pBoundary
        rw [dif_pos h2]
        simp only [LinearEquiv.trans_apply, hθ, TensorProduct.congr_tmul,
          LinearEquiv.apply_symm_apply]
        rfl
      have hA := SA.normalCompat.diagram_611 K.toLeft h.1 h1 (q₁ SA SB K s y)
        (SA.normalCompat.boundaryIso K.toLeft h.1 h1 (q₁ SA SB K s y) a) v₁
      rw [LinearEquiv.symm_apply_apply] at hA
      have hB : SB.normalCompat.normalIso K.toRight s.2 (q₂ SA SB K s y)
            (strCast' SB h2 (q₂ SA SB K t ⟨y.val, le_trans y.property h⟩)
              (q₂ SA SB K s y) rfl b ⊗ₜ[ℤ] v₂) =
          SB.normalCompat.normalIso K.toRight t.2
            (q₂ SA SB K t ⟨y.val, le_trans y.property h⟩)
            (b ⊗ₜ[ℤ] lineCast' SB h2.symm v₂) := by
        have := normal_cast' SB h2 (q₂ SA SB K t ⟨y.val, le_trans y.property h⟩)
          (q₂ SA SB K s y) rfl b (lineCast' SB h2.symm v₂) _ _ HEq.rfl rfl
        have hv : lineCast' SB h2 (lineCast' SB h2.symm v₂) = v₂ := by
          obtain ⟨s1, s2⟩ := s
          obtain ⟨t1, t2⟩ := t
          dsimp only at h2 v₂ ⊢
          subst h2
          rfl
        rw [hv] at this
        exact this
      rw [hcob, pNormal_tmul SA SB K t _ _ a b hθ,
        pNormal_tmul SA SB K s y _ _ _ hbd]
      exact congrArg₂ (· ⊗ₜ[ℤ] ·) hA hB.symm
    · have h1 : t.1 = s.1 := by
        rcases step_split SA SB h hd hm₁ hm₂ with x | x
        · exact (h2 x.1).elim
        · exact x.2.1
      have h3 : SB.baseStrata.dim t.2 = SB.baseStrata.dim s.2 + 1 := by
        rcases step_split SA SB h hd hm₁ hm₂ with x | x
        · exact (h2 x.1).elim
        · exact x.2.2
      have hcob : pCob SA SB hm₁ hm₂ s t h hd (v₁ ⊗ₜ[ℤ] v₂) =
          sgnEquiv (SA.orientData.line s.1).parity _
            (lineCast SA h1.symm v₁ ⊗ₜ[ℤ] SB.orientData.coboundary h.2 h3 v₂) := by
        unfold pCob
        rw [dif_neg h2]
        rfl
      have hbd : ΦS SA SB K s y (pBoundary SA SB hm₁ hm₂ K s t h hd y
          ((ΦS SA SB K t ⟨y.val, le_trans y.property h⟩).symm (a ⊗ₜ[ℤ] b))) =
          sgnEquiv (SA.orientData.line s.1).parity _
            (strCast SA h1 (q₁ SA SB K t ⟨y.val, le_trans y.property h⟩)
              (q₁ SA SB K s y) rfl a ⊗ₜ[ℤ]
            SB.normalCompat.boundaryIso K.toRight h.2 h3 (q₂ SA SB K s y) b) := by
        unfold pBoundary
        rw [dif_neg h2]
        simp only [LinearEquiv.trans_apply, hθ, TensorProduct.congr_tmul,
          LinearEquiv.apply_symm_apply]
        rfl
      have hB := SB.normalCompat.diagram_611 K.toRight h.2 h3 (q₂ SA SB K s y)
        (SB.normalCompat.boundaryIso K.toRight h.2 h3 (q₂ SA SB K s y) b) v₂
      rw [LinearEquiv.symm_apply_apply] at hB
      have hA : SA.normalCompat.normalIso K.toLeft s.1 (q₁ SA SB K s y)
            (strCast SA h1 (q₁ SA SB K t ⟨y.val, le_trans y.property h⟩)
              (q₁ SA SB K s y) rfl a ⊗ₜ[ℤ] v₁) =
          SA.normalCompat.normalIso K.toLeft t.1
            (q₁ SA SB K t ⟨y.val, le_trans y.property h⟩)
            (a ⊗ₜ[ℤ] lineCast SA h1.symm v₁) := by
        have := normal_cast SA h1 (q₁ SA SB K t ⟨y.val, le_trans y.property h⟩)
          (q₁ SA SB K s y) rfl a (lineCast SA h1.symm v₁) _ _ HEq.rfl rfl
        have hv : lineCast SA h1 (lineCast SA h1.symm v₁) = v₁ := by
          obtain ⟨s1, s2⟩ := s
          obtain ⟨t1, t2⟩ := t
          dsimp only at h1 v₁ ⊢
          subst h1
          rfl
        rw [hv] at this
        exact this
      rw [hcob]
      rcases zmod_two (SA.orientData.line s.1).parity with hp | hp
      · rw [sgnEquiv_zero hp]
        rw [sgnEquiv_zero hp] at hbd
        rw [pNormal_tmul SA SB K t _ _ a b hθ, pNormal_tmul SA SB K s y _ _ _ hbd]
        exact congrArg₂ (· ⊗ₜ[ℤ] ·) hA.symm hB
      · rw [sgnEquiv_one hp]
        rw [sgnEquiv_one hp, ← TensorProduct.neg_tmul] at hbd
        rw [TensorProduct.tmul_neg, map_neg, map_neg,
          pNormal_tmul SA SB K t _ _ a b hθ, pNormal_tmul SA SB K s y _ _ _ hbd,
          TensorProduct.neg_tmul, map_neg, TensorProduct.neg_tmul]
        exact congrArg Neg.neg (congrArg₂ (· ⊗ₜ[ℤ] ·) hA.symm hB)

/-! ### Corners -/

theorem pBoundary_first (hm₁ : StrictMono SA.baseStrata.dim)
    (hm₂ : StrictMono SB.baseStrata.dim)
    (K : Finset (ι ⊕ κ)) {a c : S₁} {b : S₂}
    (h : ((a, b) : S₁ × S₂) ≤ (c, b))
    (hd : (prodStrat SA.baseStrata SB.baseStrata).dim (c, b) =
      (prodStrat SA.baseStrata SB.baseStrata).dim (a, b) + 1)
    (hdA : SA.baseStrata.dim c = SA.baseStrata.dim a + 1)
    (y : ↥(regClosedStratum (productAtlas SA.atlas SB.atlas) (pLevel SA SB) K (a, b)))
    (θ : (pStrOrient SA SB K (c, b)).fiber ⟨y.val, le_trans y.property h⟩) :
    ΦS SA SB K (a, b) y (pBoundary SA SB hm₁ hm₂ K (a, b) (c, b) h hd y θ) =
      TensorProduct.congr
        (SA.normalCompat.boundaryIso K.toLeft h.1 hdA (q₁ SA SB K (a, b) y))
        (LinearEquiv.refl ℤ
          ((SB.normalCompat.stratumOrient K.toRight b).fiber (q₂ SA SB K (a, b) y)))
        (ΦS SA SB K (c, b) ⟨y.val, le_trans y.property h⟩ θ) := by
  unfold pBoundary
  rw [dif_pos (show ((c, b) : S₁ × S₂).2 = (a, b).2 from rfl)]
  exact LinearEquiv.apply_symm_apply _ _

theorem pBoundary_second (hm₁ : StrictMono SA.baseStrata.dim)
    (hm₂ : StrictMono SB.baseStrata.dim)
    (K : Finset (ι ⊕ κ)) {a : S₁} {b c : S₂}
    (h : ((a, b) : S₁ × S₂) ≤ (a, c))
    (hd : (prodStrat SA.baseStrata SB.baseStrata).dim (a, c) =
      (prodStrat SA.baseStrata SB.baseStrata).dim (a, b) + 1)
    (hdB : SB.baseStrata.dim c = SB.baseStrata.dim b + 1) (hne : c ≠ b)
    (y : ↥(regClosedStratum (productAtlas SA.atlas SB.atlas) (pLevel SA SB) K (a, b)))
    (θ : (pStrOrient SA SB K (a, c)).fiber ⟨y.val, le_trans y.property h⟩) :
    ΦS SA SB K (a, b) y (pBoundary SA SB hm₁ hm₂ K (a, b) (a, c) h hd y θ) =
      sgnEquiv (SA.orientData.line a).parity _
        (TensorProduct.congr
          (LinearEquiv.refl ℤ
            ((SA.normalCompat.stratumOrient K.toLeft a).fiber (q₁ SA SB K (a, b) y)))
          (SB.normalCompat.boundaryIso K.toRight h.2 hdB (q₂ SA SB K (a, b) y))
          (ΦS SA SB K (a, c) ⟨y.val, le_trans y.property h⟩ θ)) := by
  unfold pBoundary
  rw [dif_neg (show ¬((a, c) : S₁ × S₂).2 = (a, b).2 from hne)]
  exact LinearEquiv.apply_symm_apply _ _

/-- The two composites around a square mixing the two factors are opposite. -/
theorem p_mixed (hm₁ : StrictMono SA.baseStrata.dim)
    (hm₂ : StrictMono SB.baseStrata.dim)
    (K : Finset (ι ⊕ κ)) {a c : S₁} {b f : S₂} (hac : a ≤ c) (hbf : b ≤ f)
    (hA : SA.baseStrata.dim c = SA.baseStrata.dim a + 1)
    (hB : SB.baseStrata.dim f = SB.baseStrata.dim b + 1) (hne : f ≠ b)
    (h₁ : ((a, b) : S₁ × S₂) ≤ (c, b)) (h₁' : ((c, b) : S₁ × S₂) ≤ (c, f))
    (h₂ : ((a, b) : S₁ × S₂) ≤ (a, f)) (h₂' : ((a, f) : S₁ × S₂) ≤ (c, f))
    (d₁ : (prodStrat SA.baseStrata SB.baseStrata).dim (c, b) =
      (prodStrat SA.baseStrata SB.baseStrata).dim (a, b) + 1)
    (d₁' : (prodStrat SA.baseStrata SB.baseStrata).dim (c, f) =
      (prodStrat SA.baseStrata SB.baseStrata).dim (c, b) + 1)
    (d₂ : (prodStrat SA.baseStrata SB.baseStrata).dim (a, f) =
      (prodStrat SA.baseStrata SB.baseStrata).dim (a, b) + 1)
    (d₂' : (prodStrat SA.baseStrata SB.baseStrata).dim (c, f) =
      (prodStrat SA.baseStrata SB.baseStrata).dim (a, f) + 1)
    (y : ↥(regClosedStratum (productAtlas SA.atlas SB.atlas) (pLevel SA SB) K (a, b)))
    (θ : (pStrOrient SA SB K (c, f)).fiber
      ⟨y.val, le_trans y.property (le_trans h₁ h₁')⟩) :
    pBoundary SA SB hm₁ hm₂ K (a, b) (c, b) h₁ d₁ y
        (pBoundary SA SB hm₁ hm₂ K (c, b) (c, f) h₁' d₁' ⟨y.val, le_trans y.property h₁⟩ θ) =
      -pBoundary SA SB hm₁ hm₂ K (a, b) (a, f) h₂ d₂ y
        (pBoundary SA SB hm₁ hm₂ K (a, f) (c, f) h₂' d₂' ⟨y.val, le_trans y.property h₂⟩ θ) := by
  have hpar : (SA.orientData.line c).parity = (SA.orientData.line a).parity + 1 :=
    SA.orientData.coboundary_odd hac hA
  apply (ΦS SA SB K (a, b) y).injective
  rw [map_neg, pBoundary_first SA SB hm₁ hm₂ K h₁ d₁ hA,
    pBoundary_second SA SB hm₁ hm₂ K h₁' d₁' hB hne,
    pBoundary_second SA SB hm₁ hm₂ K h₂ d₂ hB hne,
    pBoundary_first SA SB hm₁ hm₂ K h₂' d₂' hA]
  obtain ⟨w, rfl⟩ := (ΦS SA SB K (c, f)
    ⟨y.val, le_trans y.property (le_trans h₁ h₁')⟩).symm.surjective θ
  rw [LinearEquiv.apply_symm_apply]
  rw [sgnEquiv_succ hpar, map_neg]
  refine congrArg Neg.neg ?_
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x z hx hz => simp only [map_add, hx, hz]
  | tmul u v =>
    rcases zmod_two (SA.orientData.line a).parity with hp | hp
    · simp only [sgnEquiv_zero hp, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
      rfl
    · simp only [sgnEquiv_one hp, TensorProduct.congr_tmul, LinearEquiv.refl_apply, map_neg]
      rfl

/-- Two composites moving twice along the first factor are opposite. -/
theorem p_first (hm₁ : StrictMono SA.baseStrata.dim)
    (hm₂ : StrictMono SB.baseStrata.dim)
    (K : Finset (ι ⊕ κ)) {a c₁ c₂ c : S₁} {b : S₂} (hc : c₁ ≠ c₂)
    (h₁ : ((a, b) : S₁ × S₂) ≤ (c₁, b)) (h₁' : ((c₁, b) : S₁ × S₂) ≤ (c, b))
    (h₂ : ((a, b) : S₁ × S₂) ≤ (c₂, b)) (h₂' : ((c₂, b) : S₁ × S₂) ≤ (c, b))
    (d₁ : (prodStrat SA.baseStrata SB.baseStrata).dim (c₁, b) =
      (prodStrat SA.baseStrata SB.baseStrata).dim (a, b) + 1)
    (d₁' : (prodStrat SA.baseStrata SB.baseStrata).dim (c, b) =
      (prodStrat SA.baseStrata SB.baseStrata).dim (c₁, b) + 1)
    (d₂ : (prodStrat SA.baseStrata SB.baseStrata).dim (c₂, b) =
      (prodStrat SA.baseStrata SB.baseStrata).dim (a, b) + 1)
    (d₂' : (prodStrat SA.baseStrata SB.baseStrata).dim (c, b) =
      (prodStrat SA.baseStrata SB.baseStrata).dim (c₂, b) + 1)
    (z₁ : SA.baseStrata.dim c₁ = SA.baseStrata.dim a + 1)
    (z₁' : SA.baseStrata.dim c = SA.baseStrata.dim c₁ + 1)
    (z₂ : SA.baseStrata.dim c₂ = SA.baseStrata.dim a + 1)
    (z₂' : SA.baseStrata.dim c = SA.baseStrata.dim c₂ + 1)
    (y : ↥(regClosedStratum (productAtlas SA.atlas SB.atlas) (pLevel SA SB) K (a, b)))
    (θ : (pStrOrient SA SB K (c, b)).fiber
      ⟨y.val, le_trans y.property (le_trans h₁ h₁')⟩) :
    pBoundary SA SB hm₁ hm₂ K (a, b) (c₁, b) h₁ d₁ y
        (pBoundary SA SB hm₁ hm₂ K (c₁, b) (c, b) h₁' d₁' ⟨y.val, le_trans y.property h₁⟩ θ) =
      -pBoundary SA SB hm₁ hm₂ K (a, b) (c₂, b) h₂ d₂ y
        (pBoundary SA SB hm₁ hm₂ K (c₂, b) (c, b) h₂' d₂' ⟨y.val, le_trans y.property h₂⟩ θ) := by
  apply (ΦS SA SB K (a, b) y).injective
  rw [map_neg, pBoundary_first SA SB hm₁ hm₂ K h₁ d₁ z₁,
    pBoundary_first SA SB hm₁ hm₂ K h₁' d₁' z₁',
    pBoundary_first SA SB hm₁ hm₂ K h₂ d₂ z₂,
    pBoundary_first SA SB hm₁ hm₂ K h₂' d₂' z₂']
  obtain ⟨u, rfl⟩ := (ΦS SA SB K (c, b)
    ⟨y.val, le_trans y.property (le_trans h₁ h₁')⟩).symm.surjective θ
  rw [LinearEquiv.apply_symm_apply]
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero, neg_zero]
  | add x z hx hz => simp only [map_add, neg_add, hx, hz]
  | tmul u v =>
    simp only [TensorProduct.congr_tmul, LinearEquiv.refl_apply]
    exact (congrArg (fun z => z ⊗ₜ[ℤ] v) (SA.normalCompat.boundaryIso_anticomm K.toLeft h₁.1
      h₁'.1 h₂.1 h₂'.1 z₁ z₁' z₂ z₂' hc (q₁ SA SB K (a, b) y) u)).trans
      (TensorProduct.neg_tmul _ _)

/-- Two composites moving twice along the second factor are opposite. -/
theorem p_second (hm₁ : StrictMono SA.baseStrata.dim)
    (hm₂ : StrictMono SB.baseStrata.dim)
    (K : Finset (ι ⊕ κ)) {a : S₁} {b e₁ e₂ f : S₂} (he : e₁ ≠ e₂)
    (n₁ : e₁ ≠ b) (n₁' : f ≠ e₁) (n₂ : e₂ ≠ b) (n₂' : f ≠ e₂)
    (h₁ : ((a, b) : S₁ × S₂) ≤ (a, e₁)) (h₁' : ((a, e₁) : S₁ × S₂) ≤ (a, f))
    (h₂ : ((a, b) : S₁ × S₂) ≤ (a, e₂)) (h₂' : ((a, e₂) : S₁ × S₂) ≤ (a, f))
    (d₁ : (prodStrat SA.baseStrata SB.baseStrata).dim (a, e₁) =
      (prodStrat SA.baseStrata SB.baseStrata).dim (a, b) + 1)
    (d₁' : (prodStrat SA.baseStrata SB.baseStrata).dim (a, f) =
      (prodStrat SA.baseStrata SB.baseStrata).dim (a, e₁) + 1)
    (d₂ : (prodStrat SA.baseStrata SB.baseStrata).dim (a, e₂) =
      (prodStrat SA.baseStrata SB.baseStrata).dim (a, b) + 1)
    (d₂' : (prodStrat SA.baseStrata SB.baseStrata).dim (a, f) =
      (prodStrat SA.baseStrata SB.baseStrata).dim (a, e₂) + 1)
    (y₁ : SB.baseStrata.dim e₁ = SB.baseStrata.dim b + 1)
    (y₁' : SB.baseStrata.dim f = SB.baseStrata.dim e₁ + 1)
    (y₂ : SB.baseStrata.dim e₂ = SB.baseStrata.dim b + 1)
    (y₂' : SB.baseStrata.dim f = SB.baseStrata.dim e₂ + 1)
    (y : ↥(regClosedStratum (productAtlas SA.atlas SB.atlas) (pLevel SA SB) K (a, b)))
    (θ : (pStrOrient SA SB K (a, f)).fiber
      ⟨y.val, le_trans y.property (le_trans h₁ h₁')⟩) :
    pBoundary SA SB hm₁ hm₂ K (a, b) (a, e₁) h₁ d₁ y
        (pBoundary SA SB hm₁ hm₂ K (a, e₁) (a, f) h₁' d₁' ⟨y.val, le_trans y.property h₁⟩ θ) =
      -pBoundary SA SB hm₁ hm₂ K (a, b) (a, e₂) h₂ d₂ y
        (pBoundary SA SB hm₁ hm₂ K (a, e₂) (a, f) h₂' d₂' ⟨y.val, le_trans y.property h₂⟩ θ) := by
  apply (ΦS SA SB K (a, b) y).injective
  rw [map_neg, pBoundary_second SA SB hm₁ hm₂ K h₁ d₁ y₁ n₁,
    pBoundary_second SA SB hm₁ hm₂ K h₁' d₁' y₁' n₁',
    pBoundary_second SA SB hm₁ hm₂ K h₂ d₂ y₂ n₂,
    pBoundary_second SA SB hm₁ hm₂ K h₂' d₂' y₂' n₂']
  obtain ⟨u, rfl⟩ := (ΦS SA SB K (a, f)
    ⟨y.val, le_trans y.property (le_trans h₁ h₁')⟩).symm.surjective θ
  rw [LinearEquiv.apply_symm_apply]
  rcases zmod_two (SA.orientData.line a).parity with hp | hp
  · simp only [sgnEquiv_zero hp]
    induction u using TensorProduct.induction_on with
    | zero => simp only [map_zero, neg_zero]
    | add x z hx hz => simp only [map_add, neg_add, hx, hz]
    | tmul u v =>
      simp only [TensorProduct.congr_tmul, LinearEquiv.refl_apply]
      exact (congrArg (fun z => u ⊗ₜ[ℤ] z) (SB.normalCompat.boundaryIso_anticomm K.toRight h₁.2
        h₁'.2 h₂.2 h₂'.2 y₁ y₁' y₂ y₂' he (q₂ SA SB K (a, b) y) v)).trans
        (TensorProduct.tmul_neg _ _)
  · simp only [sgnEquiv_one hp, map_neg, neg_neg]
    induction u using TensorProduct.induction_on with
    | zero => simp only [map_zero, neg_zero]
    | add x z hx hz => simp only [map_add, neg_add, hx, hz]
    | tmul u v =>
      simp only [TensorProduct.congr_tmul, LinearEquiv.refl_apply]
      exact (congrArg (fun z => u ⊗ₜ[ℤ] z) (SB.normalCompat.boundaryIso_anticomm K.toRight h₁.2
        h₁'.2 h₂.2 h₂'.2 y₁ y₁' y₂ y₂' he (q₂ SA SB K (a, b) y) v)).trans
        (TensorProduct.tmul_neg _ _)

theorem p_anticomm (hm₁ : StrictMono SA.baseStrata.dim)
    (hm₂ : StrictMono SB.baseStrata.dim)
    (K : Finset (ι ⊕ κ)) (s t₁ t₂ w : S₁ × S₂) (h₁ : s ≤ t₁) (h₁' : t₁ ≤ w)
    (h₂ : s ≤ t₂) (h₂' : t₂ ≤ w)
    (d₁ : (prodStrat SA.baseStrata SB.baseStrata).dim t₁ =
      (prodStrat SA.baseStrata SB.baseStrata).dim s + 1)
    (d₁' : (prodStrat SA.baseStrata SB.baseStrata).dim w =
      (prodStrat SA.baseStrata SB.baseStrata).dim t₁ + 1)
    (d₂ : (prodStrat SA.baseStrata SB.baseStrata).dim t₂ =
      (prodStrat SA.baseStrata SB.baseStrata).dim s + 1)
    (d₂' : (prodStrat SA.baseStrata SB.baseStrata).dim w =
      (prodStrat SA.baseStrata SB.baseStrata).dim t₂ + 1) (hne : t₁ ≠ t₂)
    (y : ↥(regClosedStratum (productAtlas SA.atlas SB.atlas) (pLevel SA SB) K s))
    (θ : (pStrOrient SA SB K w).fiber
      ⟨y.val, le_trans y.property (le_trans h₁ h₁')⟩) :
    pBoundary SA SB hm₁ hm₂ K s t₁ h₁ d₁ y
        (pBoundary SA SB hm₁ hm₂ K t₁ w h₁' d₁' ⟨y.val, le_trans y.property h₁⟩ θ) =
      -pBoundary SA SB hm₁ hm₂ K s t₂ h₂ d₂ y
        (pBoundary SA SB hm₁ hm₂ K t₂ w h₂' d₂' ⟨y.val, le_trans y.property h₂⟩ θ) := by
  obtain ⟨a, b⟩ := s
  obtain ⟨c₁, e₁⟩ := t₁
  obtain ⟨c₂, e₂⟩ := t₂
  obtain ⟨c, f⟩ := w
  -- each of the four steps moves in exactly one factor
  rcases step_dims SA SB h₁ d₁ hm₁ hm₂ with ⟨x₁, z₁, y₁⟩ | ⟨x₁, x₁', z₁, y₁⟩ <;>
    rcases step_dims SA SB h₁' d₁' hm₁ hm₂ with ⟨x₁'', z₁', y₁'⟩ | ⟨x₁'', x₁''', z₁', y₁'⟩ <;>
    rcases step_dims SA SB h₂ d₂ hm₁ hm₂ with ⟨x₂, z₂, y₂⟩ | ⟨x₂, x₂', z₂, y₂⟩ <;>
    rcases step_dims SA SB h₂' d₂' hm₁ hm₂ with ⟨x₂'', z₂', y₂'⟩ | ⟨x₂'', x₂''', z₂', y₂'⟩ <;>
    try omega
  · subst x₁ x₁'' x₂
    exact p_first SA SB hm₁ hm₂ K (fun h => hne (by rw [h])) h₁ h₁' h₂ h₂' d₁ d₁' d₂ d₂'
      z₁ z₁' z₂ z₂' y θ
  · exact absurd (Prod.ext (x₁'''.symm.trans x₂''') (x₁.trans x₂.symm)) hne
  · subst x₁ x₁''' x₂' x₂''
    exact p_mixed SA SB hm₁ hm₂ K h₁.1 h₂.2 z₁ y₂ x₂ h₁ h₁' h₂ h₂' d₁ d₁' d₂ d₂' y θ
  · subst x₁' x₁'' x₂ x₂'''
    rw [p_mixed SA SB hm₁ hm₂ K h₂.1 h₁.2 z₂ y₁ x₁ h₂ h₂' h₁ h₁' d₂ d₂' d₁ d₁' y θ, neg_neg]
  · exact absurd (Prod.ext (x₁'.trans x₂'.symm) (x₁''.symm.trans x₂'')) hne
  · subst x₁' x₁''' x₂'
    exact p_second SA SB hm₁ hm₂ K (fun h => hne (by rw [h])) x₁ x₁'' x₂ x₂'' h₁ h₁' h₂ h₂'
      d₁ d₁' d₂ d₂' y₁ y₁' y₂ y₂' y θ

/-! ### Local sections -/

theorem secAlong_germ {Z : Type} [TopologicalSpace Z] (O : GA.OrientationSystem Z ℤ)
    (V : Opens Z) (a : O.openModule.obj V) :
    SecAlong O (fun z : Z => z) V.1 (fun z => HA.openGerm O.openModule V z.val z.property a) :=
  fun z => ⟨V, a, V.1, V.2, z.property, fun z' _ => ⟨z'.property, rfl⟩⟩

/-- The normal identification of a germ is locally a germ. -/
theorem normal_germ {I : Finset ι} {s : S₁}
    (V : Opens ↥(regClosedStratum SA.atlas SA.chartLevel I s))
    (a : (SA.normalCompat.stratumOrient I s).openModule.obj V) (v : (SA.orientData.line s).carrier)
    (p₀ : ↥(regClosedStratum SA.atlas SA.chartLevel I s)) (hp₀ : p₀ ∈ V) :
    ∃ (V' : Opens (SA.atlas.Regular I)) (b : (SA.normalCompat.regOrient I).openModule.obj V')
      (W : Set ↥(regClosedStratum SA.atlas SA.chartLevel I s)), IsOpen W ∧ p₀ ∈ W ∧
      ∀ p ∈ W, ∃ (h : p ∈ V) (h' : p.val ∈ V'),
        SA.normalCompat.normalIso I s p
            (HA.openGerm (SA.normalCompat.stratumOrient I s).openModule V p h a ⊗ₜ[ℤ] v) =
          HA.openGerm (SA.normalCompat.regOrient I).openModule V' p.val h' b := by
  have h := normal_secAlong SA.normalCompat I s (fun p => p) V.1 continuous_id _ v
    (secAlong_germ (SA.normalCompat.stratumOrient I s) V a)
  obtain ⟨V', b, W, hW, hm, e⟩ := h ⟨p₀, hp₀⟩
  refine ⟨V', b, W ∩ V.1, hW.inter V.2, ⟨hm, hp₀⟩, fun p hp => ?_⟩
  obtain ⟨h1, e1⟩ := e ⟨p, hp.2⟩ hp.1
  exact ⟨hp.2, h1, e1⟩

theorem normal_germ' {I : Finset κ} {s : S₂}
    (V : Opens ↥(regClosedStratum SB.atlas SB.chartLevel I s))
    (a : (SB.normalCompat.stratumOrient I s).openModule.obj V) (v : (SB.orientData.line s).carrier)
    (p₀ : ↥(regClosedStratum SB.atlas SB.chartLevel I s)) (hp₀ : p₀ ∈ V) :
    ∃ (V' : Opens (SB.atlas.Regular I)) (b : (SB.normalCompat.regOrient I).openModule.obj V')
      (W : Set ↥(regClosedStratum SB.atlas SB.chartLevel I s)), IsOpen W ∧ p₀ ∈ W ∧
      ∀ p ∈ W, ∃ (h : p ∈ V) (h' : p.val ∈ V'),
        SB.normalCompat.normalIso I s p
            (HA.openGerm (SB.normalCompat.stratumOrient I s).openModule V p h a ⊗ₜ[ℤ] v) =
          HA.openGerm (SB.normalCompat.regOrient I).openModule V' p.val h' b := by
  have h := normal_secAlong SB.normalCompat I s (fun p => p) V.1 continuous_id _ v
    (secAlong_germ (SB.normalCompat.stratumOrient I s) V a)
  obtain ⟨V', b, W, hW, hm, e⟩ := h ⟨p₀, hp₀⟩
  refine ⟨V', b, W ∩ V.1, hW.inter V.2, ⟨hm, hp₀⟩, fun p hp => ?_⟩
  obtain ⟨h1, e1⟩ := e ⟨p, hp.2⟩ hp.1
  exact ⟨hp.2, h1, e1⟩

/-- A family of stalks of the product regular locus is locally a product germ near `c₀`. -/
def LocRep {C : Type} [TopologicalSpace C] {K : Finset (ι ⊕ κ)}
    (j : C → (productAtlas SA.atlas SB.atlas).Regular K) (L : Set C) (c₀ : L)
    (w : ∀ c : L, (pRegOrient SA SB K).fiber (j c.val)) : Prop :=
  ∃ (V₁ : Opens (SA.atlas.Regular K.toLeft)) (V₂ : Opens (SB.atlas.Regular K.toRight))
    (b : (SA.normalCompat.regOrient K.toLeft).openModule.obj V₁ ⊗[ℤ]
      (SB.normalCompat.regOrient K.toRight).openModule.obj V₂)
    (W : Set C), IsOpen W ∧ c₀.val ∈ W ∧
    ∀ c : L, c.val ∈ W → ∃ (p₁ : pr₁ SA SB K (j c.val) ∈ V₁) (p₂ : pr₂ SA SB K (j c.val) ∈ V₂),
      ΦR SA SB K (j c.val) (w c) = tgermZ _ _ p₁ p₂ b

theorem locRep_add {C : Type} [TopologicalSpace C] {K : Finset (ι ⊕ κ)}
    {j : C → (productAtlas SA.atlas SB.atlas).Regular K} {L : Set C} {c₀ : L}
    {w w' w'' : ∀ c : L, (pRegOrient SA SB K).fiber (j c.val)}
    (h : LocRep SA SB j L c₀ w) (h' : LocRep SA SB j L c₀ w')
    (e : ∃ W : Set C, IsOpen W ∧ c₀.val ∈ W ∧ ∀ c : L, c.val ∈ W → w'' c = w c + w' c) :
    LocRep SA SB j L c₀ w'' := by
  obtain ⟨V₁, V₂, b, W, hW, hc, x⟩ := h
  obtain ⟨V₁', V₂', b', W', hW', hc', x'⟩ := h'
  obtain ⟨W'', hW'', hc'', x''⟩ := e
  refine ⟨V₁ ⊓ V₁', V₂ ⊓ V₂', tresZ _ _ inf_le_left inf_le_left b +
    tresZ _ _ inf_le_right inf_le_right b', W ∩ W' ∩ W'', (hW.inter hW').inter hW'',
    ⟨⟨hc, hc'⟩, hc''⟩, fun c hcw => ?_⟩
  obtain ⟨p₁, p₂, y⟩ := x c hcw.1.1
  obtain ⟨p₁', p₂', y'⟩ := x' c hcw.1.2
  refine ⟨⟨p₁, p₁'⟩, ⟨p₂, p₂'⟩, ?_⟩
  rw [x'' c hcw.2, map_add, map_add, tgermZ_res, tgermZ_res, y, y']

theorem locRep_zero {C : Type} [TopologicalSpace C] {K : Finset (ι ⊕ κ)}
    {j : C → (productAtlas SA.atlas SB.atlas).Regular K} {L : Set C} {c₀ : L}
    {w : ∀ c : L, (pRegOrient SA SB K).fiber (j c.val)}
    (e : ∃ W : Set C, IsOpen W ∧ c₀.val ∈ W ∧ ∀ c : L, c.val ∈ W → w c = 0) :
    LocRep SA SB j L c₀ w := by
  obtain ⟨W, hW, hc, x⟩ := e
  refine ⟨⊤, ⊤, 0, W, hW, hc, fun c hcw => ⟨trivial, trivial, ?_⟩⟩
  rw [x c hcw, map_zero, map_zero]

theorem p_sections (K : Finset (ι ⊕ κ)) (s : S₁ × S₂)
    (L : Set ↥(regClosedStratum (productAtlas SA.atlas SB.atlas) (pLevel SA SB) K s))
    (sec : ∀ y : L, (pStrOrient SA SB K s).fiber y.val) (v : (pLine SA SB s).carrier)
    (hsec : GA.IsSection (pStrOrient SA SB K s) L sec) :
    SecAlong (pRegOrient SA SB K) (fun p => p.val) L
      (fun c => pNormal SA SB K s c.val (sec c ⊗ₜ[ℤ] v)) := by
  have hsec' : SecAlong (pStrOrient SA SB K s) (fun p => p) L sec := by
    intro z
    obtain ⟨V, hz, a, h⟩ := hsec z
    exact ⟨V, a, V.1, V.2, hz, fun z' hz' => ⟨hz', h z' hz'⟩⟩
  refine secAlong_boxZ (SA.normalCompat.regOrient K.toLeft)
    (SB.normalCompat.regOrient K.toRight) (pr₁ SA SB K) (pr₂ SA SB K) (continuous_pr₁ SA SB K)
    (continuous_pr₂ SA SB K) (fun p => p.val) continuous_subtype_val L _ (fun c₀ => ?_)
  obtain ⟨V₁, V₂, a, W, hW, hc, x⟩ := secAlong_unboxZ
    (SA.normalCompat.stratumOrient K.toLeft s.1) (SB.normalCompat.stratumOrient K.toRight s.2)
    (q₁ SA SB K s) (q₂ SA SB K s) (continuous_q₁ SA SB K s) (continuous_q₂ SA SB K s)
    (fun p => p) continuous_id L sec hsec' c₀
  change ∀ c' : L, c'.val ∈ W → ∃ (p₁ : q₁ SA SB K s c'.val ∈ V₁)
    (p₂ : q₂ SA SB K s c'.val ∈ V₂), ΦS SA SB K s c'.val (sec c') = tgermZ _ _ p₁ p₂ a at x
  show LocRep SA SB (fun p => p.val) L c₀
    (fun c => pNormal SA SB K s c.val (sec c ⊗ₜ[ℤ] v))
  obtain ⟨p₁0, p₂0, -⟩ := x c₀ hc
  -- it suffices to treat pure tensors of sections and of line elements
  suffices H : ∀ (a : (SA.normalCompat.stratumOrient K.toLeft s.1).openModule.obj V₁ ⊗[ℤ]
        (SB.normalCompat.stratumOrient K.toRight s.2).openModule.obj V₂)
      (u : ∀ c : L, (pStrOrient SA SB K s).fiber c.val)
      (W : Set ↥(regClosedStratum (productAtlas SA.atlas SB.atlas) (pLevel SA SB) K s)),
      IsOpen W → c₀.val ∈ W →
      (∀ c : L, c.val ∈ W → ∃ (p₁ : q₁ SA SB K s c.val ∈ V₁) (p₂ : q₂ SA SB K s c.val ∈ V₂),
        ΦS SA SB K s c.val (u c) = tgermZ _ _ p₁ p₂ a) →
      ∀ v : (SA.orientData.line s.1).carrier ⊗[ℤ] (SB.orientData.line s.2).carrier,
        LocRep SA SB (fun p => p.val) L c₀
          (fun c => pNormal SA SB K s c.val (u c ⊗ₜ[ℤ] v)) from H a sec W hW hc x v
  intro a
  induction a using TensorProduct.induction_on with
  | zero =>
    intro u W hW hc x v
    refine locRep_zero SA SB ⟨W, hW, hc, fun c hcw => ?_⟩
    obtain ⟨p₁, p₂, y⟩ := x c hcw
    have : u c = 0 := by
      apply (ΦS SA SB K s c.val).injective
      rw [y, map_zero, map_zero]
    rw [this, TensorProduct.zero_tmul, map_zero]
  | add a a' ha ha' =>
    intro u W hW hc x v
    have hex : ∀ (b : (SA.normalCompat.stratumOrient K.toLeft s.1).openModule.obj V₁ ⊗[ℤ]
        (SB.normalCompat.stratumOrient K.toRight s.2).openModule.obj V₂),
        ∃ u' : ∀ c : L, (pStrOrient SA SB K s).fiber c.val, ∀ c : L, c.val ∈ W →
          ∃ (p₁ : q₁ SA SB K s c.val ∈ V₁) (p₂ : q₂ SA SB K s c.val ∈ V₂),
            ΦS SA SB K s c.val (u' c) = tgermZ _ _ p₁ p₂ b := by
      intro b
      classical
      refine ⟨fun c => if h : q₁ SA SB K s c.val ∈ V₁ ∧ q₂ SA SB K s c.val ∈ V₂ then
        (ΦS SA SB K s c.val).symm (tgermZ _ _ h.1 h.2 b) else 0, fun c hcw => ?_⟩
      obtain ⟨p₁, p₂, -⟩ := x c hcw
      refine ⟨p₁, p₂, ?_⟩
      dsimp only
      rw [dif_pos ⟨p₁, p₂⟩, LinearEquiv.apply_symm_apply]
    obtain ⟨u₁, e₁⟩ := hex a
    obtain ⟨u₂, e₂⟩ := hex a'
    refine locRep_add SA SB (ha u₁ W hW hc e₁ v) (ha' u₂ W hW hc e₂ v)
      ⟨W, hW, hc, fun c hcw => ?_⟩
    have : u c = u₁ c + u₂ c := by
      apply (ΦS SA SB K s c.val).injective
      obtain ⟨p₁, p₂, y⟩ := x c hcw
      obtain ⟨_, _, y₁⟩ := e₁ c hcw
      obtain ⟨_, _, y₂⟩ := e₂ c hcw
      rw [map_add, y, y₁, y₂, map_add]
    rw [this, TensorProduct.add_tmul, map_add]
  | tmul a₁ a₂ =>
    intro u W hW hc x v
    induction v using TensorProduct.induction_on with
    | zero =>
      refine locRep_zero SA SB ⟨W, hW, hc, fun c _ => ?_⟩
      exact (congrArg _ (TensorProduct.tmul_zero _ _)).trans (map_zero _)
    | add v v' hv hv' =>
      refine locRep_add SA SB hv hv' ⟨W, hW, hc, fun c _ => ?_⟩
      exact (congrArg _ (TensorProduct.tmul_add _ _ _)).trans (map_add _ _ _)
    | tmul v₁ v₂ =>
      obtain ⟨V₁', b₁, W₁, hW₁, hm₁, z₁⟩ := normal_germ SA V₁ a₁ v₁ (q₁ SA SB K s c₀.val) p₁0
      obtain ⟨V₂', b₂, W₂, hW₂, hm₂, z₂⟩ := normal_germ' SB V₂ a₂ v₂ (q₂ SA SB K s c₀.val) p₂0
      refine ⟨V₁', V₂', b₁ ⊗ₜ[ℤ] b₂,
        W ∩ q₁ SA SB K s ⁻¹' W₁ ∩ q₂ SA SB K s ⁻¹' W₂,
        (hW.inter (hW₁.preimage (continuous_q₁ SA SB K s))).inter
          (hW₂.preimage (continuous_q₂ SA SB K s)), ⟨⟨hc, hm₁⟩, hm₂⟩, fun c hcw => ?_⟩
      obtain ⟨p₁, p₂, y⟩ := x c hcw.1.1
      obtain ⟨h₁, h₁', e₁⟩ := z₁ _ hcw.1.2
      obtain ⟨h₂, h₂', e₂⟩ := z₂ _ hcw.2
      refine ⟨h₁', h₂', ?_⟩
      have y' : ΦS SA SB K s c.val (u c) =
          HA.openGerm (SA.normalCompat.stratumOrient K.toLeft s.1).openModule V₁
              (q₁ SA SB K s c.val) h₁ a₁ ⊗ₜ[ℤ]
            HA.openGerm (SB.normalCompat.stratumOrient K.toRight s.2).openModule V₂
              (q₂ SA SB K s c.val) h₂ a₂ := y.trans (tgermZ_tmul _ _ _ _ _ _)
      rw [pNormal_tmul SA SB K s c.val _ _ _ y', e₁, e₂]
      exact (tgermZ_tmul _ _ _ _ _ _).symm

theorem p_sections' (K : Finset (ι ⊕ κ)) (s : S₁ × S₂)
    (L : Set ↥(regClosedStratum (productAtlas SA.atlas SB.atlas) (pLevel SA SB) K s))
    (sec : ∀ y : L, (pStrOrient SA SB K s).fiber y.val) (v : (pLine SA SB s).carrier)
    (hsec : GA.IsSection (pStrOrient SA SB K s) L sec) :
    GA.IsSection (pRegOrient SA SB K) (Subtype.val '' L)
      (fun z =>
        let hz : ∃ y : L, y.val.val = z.val := by
          rcases z.property with ⟨y, hy, heq⟩
          exact ⟨⟨y, hy⟩, heq⟩
        pNormal SA SB K s hz.choose.val (TensorProduct.tmul ℤ (sec hz.choose) v) |>
          fun w => by
            have hEq : hz.choose.val.val = z.val := hz.choose_spec
            exact hEq ▸ w) := by
  refine isSection_image (O := pRegOrient SA SB K) (j := fun p => p.val) (K := L)
    IsInducing.subtypeVal (p_sections SA SB K s L sec v hsec) _ (fun z => ?_)
  have key : ∀ (w : L) (hw : w.val.val = z.val.val),
      (hw ▸ pNormal SA SB K s w.val (TensorProduct.tmul ℤ (sec w) v) :
        (pRegOrient SA SB K).fiber z.val.val) =
      pNormal SA SB K s z.val (TensorProduct.tmul ℤ (sec z) v) := by
    intro w hw
    have : w = z := Subtype.ext (Subtype.ext hw)
    subst this
    rfl
  exact key _ _

/-- The product normal orientation compatibility. -/
def pCompat (hm₁ : StrictMono SA.baseStrata.dim)
    (hm₂ : StrictMono SB.baseStrata.dim) :
    NormalOrientationCompatibility (prodStrat SA.baseStrata SB.baseStrata)
    (productAtlas SA.atlas SB.atlas) (pLevel SA SB) (pOrient SA SB hm₁ hm₂) where
  regOrient := pRegOrient SA SB
  stratumOrient := pStrOrient SA SB
  boundaryIso K s t h hd y := pBoundary SA SB hm₁ hm₂ K s t h hd y
  footRegIso := pFootReg SA SB
  footStratumIso := pFootStr SA SB
  normalIso := pNormal SA SB
  normalIso_sections K s L sec v hsec := p_sections' SA SB K s L sec v hsec
  foot_compat := p_foot_compat SA SB
  diagram_611 K s t h hd y ω v := by
    have e := p_diagram SA SB hm₁ hm₂ K s t h hd y
      ((pBoundary SA SB hm₁ hm₂ K s t h hd y).symm ω) v
    rw [LinearEquiv.apply_symm_apply] at e
    exact e
  boundaryIso_anticomm K s t₁ t₂ w h₁ h₁' h₂ h₂' d₁ d₁' d₂ d₂' hne y θ :=
    p_anticomm SA SB hm₁ hm₂ K s t₁ t₂ w h₁ h₁' h₂ h₂' d₁ d₁' d₂ d₂' hne y θ

/-- The product stratified implicit atlas. -/
def prodStratified (hm₁ : StrictMono SA.baseStrata.dim)
    (hm₂ : StrictMono SB.baseStrata.dim) :
    StratifiedAtlas (X × Y) (S₁ × S₂) (ι ⊕ κ) (d + e) where
  atlas := productAtlas SA.atlas SB.atlas
  baseStrata := prodStrat SA.baseStrata SB.baseStrata
  chartLevel := pLevel SA SB
  chart_lsc := pLevel_lsc SA SB
  chart_bd := pLevel_bd SA SB
  chart_inv := pLevel_inv SA SB
  agree := pAgree SA SB
  stratified_lifts := pLifts SA SB
  orientData := pOrient SA SB hm₁ hm₂
  normalCompat := pCompat SA SB hm₁ hm₂

end Data

/-- Conjuncts 14 and 15 of the virtual cycle statement: products of stratifications, of their
orientation lines and of stratified implicit atlases. -/
theorem proved :
  ((∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {S₁ S₂ : Type} [PartialOrder S₁]
    [PartialOrder S₂] (σ₁ : Stratification X S₁) (σ₂ : Stratification Y S₂),
    ProductStratificationStatement σ₁ σ₂) ∧
    (∀ {S₁ S₂ : Type} [PartialOrder S₁] [PartialOrder S₂] {dim₁ : S₁ → ℤ} {dim₂ : S₂ → ℤ}
    (O₁ : StratumOrientationData S₁ dim₁) (O₂ : StratumOrientationData S₂ dim₂),
    ProductOrientationStatement O₁ O₂)) ∧
  (∀ {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] {S₁ S₂ : Type} [PartialOrder S₁] [PartialOrder S₂]
    [Fintype S₁] [Fintype S₂] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {d e : ℤ}
    (SA : StratifiedAtlas X S₁ ι d) (SB : StratifiedAtlas Y S₂ κ e),
    ProductStratifiedAtlasStatement SA SB) := by
  refine ⟨⟨fun σ₁ σ₂ => ⟨prodStrat σ₁ σ₂, prodStrat_data σ₁ σ₂⟩, fun O₁ O₂ =>
    ImplicitAtlas.Impl.Full.VA.VirtualCycleStatement.FullFixRegression.productOrientation O₁ O₂⟩,
    ?_⟩
  intro X Y _ _ _ _ _ _ S₁ S₂ _ _ _ _ ι κ _ _ d e SA SB hm₁ hm₂
  exact ⟨prodStratified SA SB hm₁ hm₂,
    ⟨rfl, productAtlas_boundary SA.atlas SB.atlas, prodChart SA.atlas SB.atlas,
      isProductCharts SA.atlas SB.atlas⟩,
    prodStrat_data SA.baseStrata SB.baseStrata,
    ImplicitAtlas.Impl.Full.VA.VirtualCycleStatement.FullFixRegression.productOrientation
      SA.orientData SB.orientData,
    fun _ => rfl⟩

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.ProductStrat
end
