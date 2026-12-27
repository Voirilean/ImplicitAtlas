import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderChart.Product
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderChart.Transport
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart.Frame
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.Basic

-- on the frame proofs below the unused-variable linter runs far longer than the compilation itself
set_option linter.all false
set_option linter.unusedVariables false

/-! XT3, (5.3.3): the canonical orientation frame at an interior regular point of the section atlas
of the cylinder `B × [0,1]`.  There is a unique isomorphism
`KK : Hom(o_E, o_reg) ≃ Hom(o_{E_x}, o_{T_x B})` such that for every local product structure `ψ`
around `y`, a local class which is `ε × f w` in `ℝ^r × X^reg` is `(KK f ε × [ℝ]) × w` in
(chart of `B × ℝ`) `× E_I`. -/

noncomputable section
open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderChart

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA ImplicitAtlas.Full.HA.Impl.LocalCross
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart

/-- The chart `(c b - c x, t - t₀, e)` of `(B × [0,1]) × Z` at an interior point. -/
def shiftChart {B : Type} [TopologicalSpace B] (Z : Type) [TopologicalSpace Z] {n : ℕ}
    (c : PartialHomeomorph B (VFC.Rn n)) (x : B) (t₀ : ℝ) :
    PartialHomeomorph ((B × Set.Icc (0 : ℝ) 1) × Z) ((VFC.Rn n × VFC.Rn 1) × Z) :=
  ((c.prod iccLine).trans
    (Homeomorph.addRight
      (-(c x), -(EuclideanSpace.single (0 : Fin 1) t₀ : VFC.Rn 1))).toPartialHomeomorph).prod
    (PartialHomeomorph.refl Z)

theorem shiftChart_apply {B : Type} [TopologicalSpace B] {Z : Type} [TopologicalSpace Z] {n : ℕ}
    (c : PartialHomeomorph B (VFC.Rn n)) (x : B) (t₀ : ℝ) (q : (B × Set.Icc (0 : ℝ) 1) × Z) :
    shiftChart Z c x t₀ q =
      ((c q.1.1 - c x, EuclideanSpace.single (0 : Fin 1) ((q.1.2 : ℝ) - t₀)), q.2) := by
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · show c q.1.1 + -(c x) = c q.1.1 - c x
    rw [sub_eq_add_neg]
  · show (EuclideanSpace.single (0 : Fin 1) (q.1.2 : ℝ) : VFC.Rn 1) +
        -(EuclideanSpace.single (0 : Fin 1) t₀) =
      EuclideanSpace.single (0 : Fin 1) ((q.1.2 : ℝ) - t₀)
    rw [single_eq_smul (q.1.2 : ℝ), single_eq_smul t₀, single_eq_smul ((q.1.2 : ℝ) - t₀),
      sub_smul, sub_eq_add_neg]

theorem shiftChart_eq_zero {B : Type} [TopologicalSpace B] {Z : Type} [TopologicalSpace Z]
    [Zero Z] {n : ℕ} (c : PartialHomeomorph B (VFC.Rn n)) (x : B) (t₀ : ℝ)
    (q : (B × Set.Icc (0 : ℝ) 1) × Z) (h1 : q.1.1 = x) (h2 : (q.1.2 : ℝ) = t₀) (h3 : q.2 = 0) :
    shiftChart Z c x t₀ q = 0 := by
  rw [shiftChart_apply, h1, h2, h3, sub_self, sub_self, single_eq_smul, zero_smul]
  rfl

theorem mem_shiftChart_source {B : Type} [TopologicalSpace B] {Z : Type} [TopologicalSpace Z]
    {n : ℕ} (c : PartialHomeomorph B (VFC.Rn n)) (x : B) (t₀ : ℝ)
    (q : (B × Set.Icc (0 : ℝ) 1) × Z) (h1 : q.1.1 ∈ c.source) (h2 : 0 < (q.1.2 : ℝ))
    (h3 : (q.1.2 : ℝ) < 1) : q ∈ (shiftChart Z c x t₀).source :=
  ⟨⟨⟨h1, h2, h3⟩, trivial⟩, trivial⟩

section Fibre

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  {ι : Type} (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))

theorem cylFibreEq_coordChange (I : Finset ι)
    (e₀ e₁ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e₀] [MemTrivializationAtlas e₁]
    (p : (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) I) (hp : p.1.1 ∈ e₁.baseSet ∩ e₀.baseSet) :
    cylFibreEq S φ e₀ I p = e₁.coordChangeL ℝ e₀ p.1.1 (cylFibreEq S φ e₁ I p) := by
  rw [e₁.coordChangeL_apply e₀ hp]
  have h : e₁.symm p.1.1 (cylFibreEq S φ e₁ I p) = (famEq S φ I p.1 p.2 : E p.1.1) :=
    e₁.symm_apply_apply_mk hp.1 _
  rw [h]
  rfl

theorem cylFibreEq_eq_zero (I : Finset ι)
    (e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e₀] (p : (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) I)
    (hp : p.1.1 ∈ e₀.baseSet) (h : famEq S φ I p.1 p.2 = 0) : cylFibreEq S φ e₀ I p = 0 := by
  show e₀.continuousLinearEquivAt ℝ p.1.1 hp (famEq S φ I p.1 p.2) = 0
  rw [h]
  exact (e₀.continuousLinearEquivAt ℝ _ hp).map_zero

end Fibre

set_option maxHeartbeats 1000000 in
/-- The frame in abstract form: `Y` is the regular locus, inside a space `Q` over `B`, with
equation `F e₀` in a trivialization `e₀` and chart `T`. -/
theorem exists_unique_frame_gen (R : Type) [CommRing R] (l : HA.RelativeShuffleLeibniz R)
    {B Y Q Z : Type} [TopologicalSpace B] [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Q]
    [TopologicalSpace Z] [T2Space Z] [AddCommGroup Z] [Module ℝ Z] {n r : ℕ}
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    (β : C(Q, B)) (pt : C(Y, Q)) (hptinj : Function.Injective pt)
    (F : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B) → Q → VFC.Rn r)
    (P : Q → Prop)
    (hG : ∀ (e₀ e₁ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
      [MemTrivializationAtlas e₀] [MemTrivializationAtlas e₁] (q : Q),
      β q ∈ e₁.baseSet ∩ e₀.baseSet → F e₀ q = e₁.coordChangeL ℝ e₀ (β q) (F e₁ q))
    (hzero : ∀ (e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
      [MemTrivializationAtlas e₀] (z : Y), β (pt z) ∈ e₀.baseSet → F e₀ (pt z) = 0)
    (y : Y) (x : B) (hβy : β (pt y) = x)
    (T : PartialHomeomorph Q ((VFC.Rn n × VFC.Rn 1) × Z)) (hTy : T (pt y) = 0)
    {m : ℕ} (κ : PartialHomeomorph Y (VFC.Rn m)) (hκ : y ∈ κ.source)
    (M₀ : Opens (VFC.Rn r × Y)) (hyM₀ : ((0 : VFC.Rn r), y) ∈ M₀)
    (ψ₀ : C(M₀, Q)) (hψ₀ : Topology.IsOpenEmbedding ψ₀)
    (h00 : ∀ z : M₀, z.val.1 = 0 → ψ₀ z = pt z.val.2)
    (hb₀ : ∀ z, β (ψ₀ z) ∈ (trivializationAt (VFC.Rn r) E x).baseSet)
    (hP₀ : ∀ z, P (ψ₀ z))
    (heq₀ : ∀ z : M₀, F (trivializationAt (VFC.Rn r) E x) (ψ₀ z) = z.val.1)
    (hT₀ : ∀ z, ψ₀ z ∈ T.source)
    {d : ℕ} (LE : Z ≃L[ℝ] VFC.Rn d) (hk : n + 1 + d = r + m)
    {C W V O : Type} [AddCommGroup C] [Module R C] [AddCommGroup W] [Module R W]
    [AddCommGroup V] [Module R V] [AddCommGroup O] [Module R O]
    (le : C ≃ₗ[R] HA.pointH R y m)
    (oB : W ≃ₗ[R] HA.pointH R (0 : VFC.Rn n × VFC.Rn 1) (n + 1)) (gV : R ≃ₗ[R] V)
    (oR : ∀ e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B),
      [MemTrivializationAtlas e₀] → x ∈ e₀.baseSet → (V ≃ₗ[R] HA.pointH R (0 : VFC.Rn r) r))
    (hoR : ∀ (e₀ e₁ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
      [MemTrivializationAtlas e₀] [MemTrivializationAtlas e₁] (h₀ : x ∈ e₀.baseSet)
      (h₁ : x ∈ e₁.baseSet) (L : VFC.Rn r ≃L[ℝ] VFC.Rn r),
      (∀ v, L (e₁.continuousLinearEquivAt ℝ x h₁ v) = e₀.continuousLinearEquivAt ℝ x h₀ v) →
      ∀ (mL : Set.MapsTo (⟨L, L.continuous⟩ : C(VFC.Rn r, VFC.Rn r)) {(0 : VFC.Rn r)}ᶜ
        {(0 : VFC.Rn r)}ᶜ) (ε : V),
        HA.pointMap R (0 : VFC.Rn r) (0 : VFC.Rn r) r ⟨L, L.continuous⟩ mL (oR e₁ h₁ ε) =
          oR e₀ h₀ ε)
    (eO : R ≃ₗ[R] O) (oO : O ≃ₗ[R] HA.pointH R (0 : Z) d) :
    ∃! KK : (O →ₗ[R] C) ≃ₗ[R] (V →ₗ[R] W),
      ∀ (e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
        [MemTrivializationAtlas e₀] (hx : x ∈ e₀.baseSet)
        (M : Opens (VFC.Rn r × Y)) (hyM : ((0 : VFC.Rn r), y) ∈ M)
        (ψ : C(M, Q)) (_hψ : Topology.IsOpenEmbedding ψ)
        (_h0 : ∀ m : M, m.val.1 = 0 → ψ m = pt m.val.2)
        (_hbase : ∀ m : M, β (ψ m) ∈ e₀.baseSet ∧ P (ψ m))
        (_heq : ∀ m : M, F e₀ (ψ m) = m.val.1)
        (ιM : C(M, VFC.Rn r × Y)) (_hιM : ∀ m : M, ιM m = m.val)
        (χ : C(M, (VFC.Rn n × VFC.Rn 1) × Z))
        (_hχ : ∀ m : M, χ m = T (ψ m))
        (hincl : Set.MapsTo ιM {(⟨(0, y), hyM⟩ : M)}ᶜ {((0 : VFC.Rn r), y)}ᶜ)
        (hchart : Set.MapsTo χ {(⟨(0, y), hyM⟩ : M)}ᶜ
          {(((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : Z))}ᶜ)
        (kk : ℕ) (h1 : r + m = kk) (h2 : n + 1 + d = kk) (f : O →ₗ[R] C) (w : O) (ε : V)
        (a : HA.pointH R (⟨(0, y), hyM⟩ : M) kk),
        HA.pointMap R (⟨(0, y), hyM⟩ : M) ((0 : VFC.Rn r), y) kk ιM hincl a =
          HA.relCast R (congrArg (HA.pointH R ((0 : VFC.Rn r), y)) h1)
            (HA.pointCross R l (0 : VFC.Rn r) y r m (oR e₀ hx ε ⊗ₜ[R] le (f w))) →
        HA.pointMap R (⟨(0, y), hyM⟩ : M)
            (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : Z)) kk χ hchart a =
          HA.relCast R (congrArg (HA.pointH R
              (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : Z))) h2)
            (HA.pointCross R l ((0 : VFC.Rn n), (0 : VFC.Rn 1)) (0 : Z) (n + 1) d
              (oB (KK f ε) ⊗ₜ[R] oO w)) := by
  let LV : (VFC.Rn n × VFC.Rn 1) ≃L[ℝ] VFC.Rn (n + 1) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have crossR : Function.Bijective (HA.pointCross R l (0 : VFC.Rn r) y r m) :=
    pointCrossLocalIso R l _ _ _ _ (PartialHomeomorph.refl (VFC.Rn r)) κ trivial hκ
  have crossB : Function.Bijective (HA.pointCross R l ((0 : VFC.Rn n), (0 : VFC.Rn 1))
      (0 : Z) (n + 1) d) :=
    pointCrossLocalIso R l _ _ _ _ LV.toHomeomorph.toPartialHomeomorph
      LE.toHomeomorph.toPartialHomeomorph trivial trivial
  -- the canonical product structure and its two maps of pairs
  let e₀ := trivializationAt (VFC.Rn r) E x
  have hx₀ : x ∈ e₀.baseSet := FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x
  let z₀ : M₀ := ⟨(0, y), hyM₀⟩
  let ι₀ : C(M₀, VFC.Rn r × Y) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨χ₀, hχ₀def⟩ : ∃ χ₀ : C(M₀, (VFC.Rn n × VFC.Rn 1) × Z), ∀ z, χ₀ z = T (ψ₀ z) :=
    ⟨⟨_, T.continuousOn.comp_continuous ψ₀.continuous hT₀⟩, fun _ => rfl⟩
  have hχ₀ : Topology.IsOpenEmbedding χ₀ := by
    let ψ' : M₀ → T.source := fun z => ⟨ψ₀ z, hT₀ z⟩
    have hψ' : Topology.IsOpenEmbedding ψ' :=
      (T.open_source.isOpenEmbedding_subtypeVal.of_comp_iff ψ').1 hψ₀
    have e : ⇑χ₀ = T.source.restrict T ∘ ψ' := funext fun z => hχ₀def z
    rw [e]
    exact T.isOpenEmbedding_restrict.comp hψ'
  have hι₀ : Topology.IsOpenEmbedding ι₀ := M₀.2.isOpenEmbedding_subtypeVal
  have mι : Set.MapsTo ι₀ {z₀}ᶜ {((0 : VFC.Rn r), y)}ᶜ :=
    mapsTo_punctured ι₀ hι₀.injective z₀ _ rfl
  have hχz : χ₀ z₀ = ((0, 0), 0) := by
    rw [hχ₀def, h00 z₀ rfl]
    exact hTy
  have mχ : Set.MapsTo χ₀ {z₀}ᶜ
      {(((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : Z))}ᶜ :=
    mapsTo_punctured χ₀ hχ₀.injective z₀ _ hχz
  have bι : ∀ j, Function.Bijective (HA.pointMap R z₀ ((0 : VFC.Rn r), y) j ι₀ mι) :=
    fun j => pointMap_bijective R ι₀ hι₀ z₀ _ rfl j mι
  have bχ : ∀ j, Function.Bijective (HA.pointMap R z₀
      (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : Z)) j χ₀ mχ) :=
    fun j => pointMap_bijective R χ₀ hχ₀ z₀ _ hχz j mχ
  obtain ⟨cR, hcR⟩ : ∃ cR : (HA.pointH R (0 : VFC.Rn r) r ⊗[R] HA.pointH R y m) ≃ₗ[R]
        HA.pointH R ((0 : VFC.Rn r), y) (r + m),
      ∀ t, cR t = HA.pointCross R l (0 : VFC.Rn r) y r m t :=
    ⟨LinearEquiv.ofBijective _ crossR, fun _ => rfl⟩
  obtain ⟨cB, hcB⟩ : ∃ cB : (HA.pointH R (0 : VFC.Rn n × VFC.Rn 1) (n + 1) ⊗[R] O) ≃ₗ[R]
        HA.pointH R (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : Z)) (n + 1 + d),
      ∀ a w, cB (a ⊗ₜ[R] w) = HA.pointCross R l ((0 : VFC.Rn n), (0 : VFC.Rn 1))
        (0 : Z) (n + 1) d (a ⊗ₜ[R] oO w) :=
    ⟨TensorProduct.congr (LinearEquiv.refl R _) oO ≪≫ₗ LinearEquiv.ofBijective _ crossB,
      fun _ _ => rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : HA.pointH R ((0 : VFC.Rn r), y) (r + m) ≃ₗ[R]
        HA.pointH R (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : Z)) (n + 1 + d),
      ∀ v, HA.pointMap R z₀ (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : Z))
          (r + m) χ₀ mχ v =
        castH R _ hk (Φ (HA.pointMap R z₀ ((0 : VFC.Rn r), y) (r + m) ι₀ mι v)) := by
    refine ⟨(LinearEquiv.ofBijective _ (bι (r + m))).symm ≪≫ₗ
      LinearEquiv.ofBijective _ (bχ (r + m)) ≪≫ₗ (castH R _ hk).symm, fun v => ?_⟩
    have h1 : (LinearEquiv.ofBijective _ (bι (r + m))).symm
        (HA.pointMap R z₀ ((0 : VFC.Rn r), y) (r + m) ι₀ mι v) = v :=
      (LinearEquiv.ofBijective _ (bι (r + m))).symm_apply_apply v
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, h1, LinearEquiv.apply_symm_apply,
      LinearEquiv.ofBijective_apply]
  obtain ⟨K, hK, hKu⟩ := exists_frame R (W := W) (O := O) (C := C) gV eO (oR e₀ hx₀) le oB cR cB Φ
  refine ⟨K, ?_, ?_⟩
  · intro e₁ _ hx₁ M₁ hyM₁ ψ₁ hψ₁ h01 hbase₁ heq₁ ιM hιM χ hχ hincl hchart kk h1 h2 f w ε a ha
    subst h1
    obtain ⟨M, hyM, j, θ, hj, hjv, hθψ, hθ0, hhom⟩ :=
      exists_transport_gen R β pt hptinj e₀ e₁ (F e₀) (F e₁) (hG e₀ e₁) (hzero e₀) y
        (hβy ▸ hx₀) (hβy ▸ hx₁) M₀ M₁ hyM₀ hyM₁ ψ₀ ψ₁ hψ₀ h00 h01 hb₀ (fun z => (hbase₁ z).1)
        heq₀ heq₁
    let z : M := ⟨(0, y), hyM⟩
    let z₁ : M₁ := ⟨(0, y), hyM₁⟩
    have hjz : j z = z₁ := Subtype.ext (hjv z)
    have mj : Set.MapsTo j {z}ᶜ {z₁}ᶜ := mapsTo_punctured j hj.injective z z₁ hjz
    have hθz : θ z = z₀ := Subtype.ext hθ0
    have mθ : Set.MapsTo θ {z}ᶜ {z₀}ᶜ := by
      intro v hv hvz
      have h : ψ₁ (j v) = ψ₁ (j z) :=
        ((hθψ v).symm.trans (congrArg ψ₀ (hvz.trans hθz.symm))).trans (hθψ z)
      exact hv (hj.injective (hψ₁.injective h))
    -- the linear automorphism of `ℝ^r` relating the two trivializations
    let L : VFC.Rn r ≃L[ℝ] VFC.Rn r :=
      (e₁.continuousLinearEquivAt ℝ x hx₁).symm.trans (e₀.continuousLinearEquivAt ℝ x hx₀)
    have hLb : ∀ b : B, x = b → ∀ (g₀ : b ∈ e₀.baseSet) (g₁ : b ∈ e₁.baseSet) (v : VFC.Rn r),
        (e₀.continuousLinearEquivAt ℝ b g₀) ((e₁.continuousLinearEquivAt ℝ b g₁).symm v) = L v := by
      rintro b rfl g₀ g₁ v
      rfl
    have hL : ∀ v, L (e₁.continuousLinearEquivAt ℝ x hx₁ v) =
        e₀.continuousLinearEquivAt ℝ x hx₀ v := by
      intro v
      show e₀.continuousLinearEquivAt ℝ x hx₀ ((e₁.continuousLinearEquivAt ℝ x hx₁).symm
        (e₁.continuousLinearEquivAt ℝ x hx₁ v)) = _
      rw [ContinuousLinearEquiv.symm_apply_apply]
    obtain ⟨PL, hPL⟩ : ∃ PL : C(VFC.Rn r × Y,
        VFC.Rn r × Y), ∀ v, PL v = (L v.1, v.2) :=
      ⟨(⟨L, L.continuous⟩ : C(VFC.Rn r, VFC.Rn r)).prodMap (ContinuousMap.id Y), fun _ => rfl⟩
    have mPL : Set.MapsTo PL {((0 : VFC.Rn r), y)}ᶜ {((0 : VFC.Rn r), y)}ᶜ := by
      intro v hv h
      rw [hPL] at h
      have h1 : L v.1 = 0 := congrArg Prod.fst h
      have h2 : v.2 = y := congrArg Prod.snd h
      exact hv (Prod.ext (L.map_eq_zero_iff.1 h1) h2)
    have hχj : ∀ v, χ (j v) = χ₀ (θ v) := by
      intro v
      rw [hχ, hχ₀def, hθψ]
    obtain ⟨a₀, ha₀ι, ha₀χ⟩ := transport_classes R z z₁ z₀ ((0 : VFC.Rn r), y)
      (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : Z)) (r + m) j θ ιM ι₀ χ χ₀ PL mj mθ
      hincl mι hchart mχ mPL (pointMap_bijective R j hj z z₁ hjz _ mj).2 hχj
      (fun f g hf hg mf mg b => hhom f g (fun v =>
        (hf v).trans ((congrArg PL ((hιM _).trans (hjv v))).trans
          ((hPL v.val).trans (Prod.ext (hLb _ hβy.symm _ _ _).symm rfl)))) hg mf mg _ b) a
    have key : HA.pointMap R z₀ ((0 : VFC.Rn r), y) (r + m) ι₀ mι a₀ =
        cR (oR e₀ hx₀ ε ⊗ₜ[R] le (f w)) := by
      have ha1 : HA.pointMap R z₁ ((0 : VFC.Rn r), y) (r + m) ιM hincl a =
          HA.pointCross R l (0 : VFC.Rn r) y r m (oR e₁ hx₁ ε ⊗ₜ[R] le (f w)) := ha
      rw [ha₀ι, ha1, cross_linear R l y r m L PL hPL mPL (linear_punctured L),
        hoR e₀ e₁ hx₀ hx₁ L hL (linear_punctured L) ε, hcR]
    rw [← ha₀χ, hΦ, key, hK, castH_apply, hcB]
  · intro K' hK'
    apply LinearEquiv.ext
    intro f
    apply LinearMap.ext
    intro ε
    symm
    apply hKu f ε
    obtain ⟨a, ha⟩ := (bι (r + m)).2 (cR (oR e₀ hx₀ ε ⊗ₜ[R] le (f (eO 1))))
    have ha' : HA.pointMap R z₀ ((0 : VFC.Rn r), y) (r + m) ι₀ mι a =
        HA.pointCross R l (0 : VFC.Rn r) y r m (oR e₀ hx₀ ε ⊗ₜ[R] le (f (eO 1))) := by
      rw [ha, hcR]
    have h := hK' e₀ hx₀ M₀ hyM₀ ψ₀ hψ₀ h00 (fun z => ⟨hb₀ z, hP₀ z⟩) heq₀ ι₀
      (fun _ => rfl) χ₀ hχ₀def mι mχ (r + m) rfl hk f (eO 1) ε a ha'
    apply (castH R (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : Z)) hk).injective
    rw [← ha, ← hΦ, castH_apply, hcB]
    exact h

set_option maxHeartbeats 1000000 in
-- the statement over the atlas types is large
set_option synthInstance.maxHeartbeats 1000000 in
/-- The conclusion of `proved`, named so that the goal stays small while the facts about the
cylinder atlas are collected. -/
def FrameProp (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] [T2Space B]
    [MetrizableSpace B] (n r : ℕ)
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    (ι : Type) [DecidableEq ι]
    (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    [CompactSpace ↥(famZeros S)]
    (hv : (famPre S φ).Valid
      ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r))
    (l : HA.RelativeShuffleLeibniz R)
    (I : Finset ι) (x : ↥(famZeros S)) (y : (boundaryAtlas S φ hv).Regular I)
      (p : GA.Foot (boundaryAtlas S φ hv).transitions ∅ I y.val ((boundaryAtlas S φ hv).base x))
      (hy : y.val ∉ (boundaryAtlas S φ hv).charts.bd I) : Prop :=
    ∃! KK : (GA.ObsLine (boundaryAtlas S φ hv).lab I R →ₗ[R]
          GA.chartLine (boundaryAtlas S φ hv) I y R) ≃ₗ[R]
        (vectorOrientation R r (E x.val.1) →ₗ[R]
          vectorOrientation R n (TangentFibre n B x.val.1)),
      ∀ (e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
        [MemTrivializationAtlas e₀] (hx : x.val.1 ∈ e₀.baseSet)
        (M : Opens (VFC.Rn r × (boundaryAtlas S φ hv).Regular I)) (hyM : ((0 : VFC.Rn r), y) ∈ M)
        (ψ : C(M, (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) I)) (_hψ : Topology.IsOpenEmbedding ψ)
        (_h0 : ∀ m : M, m.val.1 = 0 → ψ m = cylPoint S φ hv I m.val.2)
        (_hbase : ∀ m : M, (ψ m).1.1 ∈ e₀.baseSet ∧
          (ψ m).1.1 ∈ (chartAt (VFC.Rn n) x.val.1).source)
        (_heq : ∀ m : M, (e₀ (TotalSpace.mk' (VFC.Rn r) (ψ m).1.1
          (famEq S φ I (ψ m).1 (ψ m).2))).2 = m.val.1)
        (ιM : C(M, VFC.Rn r × (boundaryAtlas S φ hv).Regular I)) (_hιM : ∀ m : M, ιM m = m.val)
        (χ : C(M, (VFC.Rn n × VFC.Rn 1) × GA.E (boundaryAtlas S φ hv).lab I))
        (_hχ : ∀ m : M, χ m =
          ((chartAt (VFC.Rn n) x.val.1 (ψ m).1.1 - chartAt (VFC.Rn n) x.val.1 x.val.1,
              EuclideanSpace.single (0 : Fin 1) (((ψ m).1.2 : ℝ) - (x.val.2 : ℝ))), (ψ m).2))
        (hincl : Set.MapsTo ιM {(⟨(0, y), hyM⟩ : M)}ᶜ {((0 : VFC.Rn r), y)}ᶜ)
        (hchart : Set.MapsTo χ {(⟨(0, y), hyM⟩ : M)}ᶜ
          {(((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : GA.E (boundaryAtlas S φ hv).lab I))}ᶜ)
        (k : ℕ) (h1 : r + GA.regDim (boundaryAtlas S φ hv) I = k)
        (h2 : n + 1 + GA.dimE (boundaryAtlas S φ hv).lab I = k)
        (f : GA.ObsLine (boundaryAtlas S φ hv).lab I R →ₗ[R]
          GA.chartLine (boundaryAtlas S φ hv) I y R)
        (w : GA.ObsLine (boundaryAtlas S φ hv).lab I R)
        (ε : vectorOrientation R r (E x.val.1))
        (a : HA.pointH R (⟨(0, y), hyM⟩ : M) k),
        HA.pointMap R (⟨(0, y), hyM⟩ : M) ((0 : VFC.Rn r), y) k ιM hincl a =
          HA.relCast R (congrArg (HA.pointH R ((0 : VFC.Rn r), y)) h1)
            (HA.pointCross R l (0 : VFC.Rn r) y r (GA.regDim (boundaryAtlas S φ hv) I)
              (HA.relCast R (vectorOrientation_eq R r (VFC.Rn r))
                  (orientationMap R r (e₀.continuousLinearEquivAt ℝ x.val.1 hx) ε) ⊗ₜ[R]
                (eqToHom (GA.chartLine_of_not_bd (boundaryAtlas S φ hv) I y hy R)).hom (f w))) →
        HA.pointMap R (⟨(0, y), hyM⟩ : M)
            (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : GA.E (boundaryAtlas S φ hv).lab I))
            k χ hchart a =
          HA.relCast R
            (congrArg (HA.pointH R
              (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : GA.E (boundaryAtlas S φ hv).lab I))) h2)
            (HA.pointCross R l ((0 : VFC.Rn n), (0 : VFC.Rn 1))
              (0 : GA.E (boundaryAtlas S φ hv).lab I) (n + 1)
              (GA.dimE (boundaryAtlas S φ hv).lab I)
              (HA.pointCross R l (0 : VFC.Rn n) (0 : VFC.Rn 1) n 1
                  (HA.relCast R (vectorOrientation_eq R n (VFC.Rn n))
                      (orientationMap R n
                        ((trivializationAt (VFC.Rn n) (TangentFibre n B)
                            x.val.1).continuousLinearEquivAt ℝ x.val.1
                          (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B)
                            x.val.1))
                        (KK f ε)) ⊗ₜ[R]
                    HA.relCast R (vectorOrientation_eq R 1 (VFC.Rn 1)) (standardGenerator R 1)) ⊗ₜ[R]
                w))

set_option maxHeartbeats 4000000 in
-- elaborating against the unfolded statement over the atlas types is expensive
set_option synthInstance.maxHeartbeats 1000000 in
theorem proved : ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] [T2Space B]
    [MetrizableSpace B] (n r : ℕ)
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    (ι : Type) [DecidableEq ι]
    (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    [CompactSpace ↥(famZeros S)]
    (hv : (famPre S φ).Valid
      ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r))
    (l : HA.RelativeShuffleLeibniz R),
    ∀ (I : Finset ι) (x : ↥(famZeros S)) (y : (boundaryAtlas S φ hv).Regular I)
      (p : GA.Foot (boundaryAtlas S φ hv).transitions ∅ I y.val ((boundaryAtlas S φ hv).base x))
      (hy : y.val ∉ (boundaryAtlas S φ hv).charts.bd I),
    FrameProp R B n r E S ι φ hv l I x y p hy := by
  intro R _ B _ _ _ n r _ _ E _ _ _ _ _ _ _ S ι _ φ _ hv l I x y p hy
  haveI : VectorBundle ℝ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) :=
    VectorBundle.pullback ℝ (cylProj 𝓘(ℝ, VFC.Rn n))
  haveI : ContMDiffVectorBundle ∞ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))
      (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) :=
    ContMDiffVectorBundle.pullback (VFC.Rn r) E (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
      (cylProj 𝓘(ℝ, VFC.Rn n))
  obtain ⟨_, hz, hx⟩ :=
    (Atlas.foot_iff S φ ∅ I y.val ((boundaryAtlas S φ hv).base x)).1 p
  have hx1 : x.val = y.val.val.1 := congrArg Prod.fst hx
  have hxy : x.val.1 = y.val.val.1.1 := congrArg Prod.fst hx1
  have ht : (y.val.val.1.2 : ℝ) = (x.val.2 : ℝ) := by rw [hx1]
  have hy2 : y.val.val.2 = 0 := by
    funext a
    exact hz a (Finset.not_mem_empty _)
  have hbd : y.val.val.1 ∉ baseBoundary (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
      (B × Set.Icc (0 : ℝ) 1) := hy
  rw [Atlas.Ends.boundary_cyl 𝓘(ℝ, VFC.Rn n) (by simp)] at hbd
  have hne : (y.val.val.1.2 : ℝ) ≠ 0 ∧ (y.val.val.1.2 : ℝ) ≠ 1 := not_or.1 hbd
  have ht0 : 0 < (y.val.val.1.2 : ℝ) := lt_of_le_of_ne y.val.val.1.2.2.1 (Ne.symm hne.1)
  have ht1 : (y.val.val.1.2 : ℝ) < 1 := lt_of_le_of_ne y.val.val.1.2.2.2 hne.2
  have hopen : IsOpen (famRegular S φ I) := (boundaryAtlas S φ hv).reg_open I
  have hd : GA.dimE (boundaryAtlas S φ hv).lab I = ∑ a ∈ I, (φ a).dim := by
    have h := GA.Trivial.dim_eq (famChartData S φ) I
    exact_mod_cast h
  obtain ⟨m, hm, κ, hκ, M₀, hyM₀, ψ₀, hψ₀, h00, hbase₀, heq₀⟩ :=
    exists_product S φ I hopen y y.val.val.1 rfl x.val.1 hxy.symm ht0 ht1
  have hq : GA.regDim (boundaryAtlas S φ hv) I + r = n + 1 + ∑ a ∈ I, (φ a).dim := by
    show (((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r) +
      (GA.dimE (boundaryAtlas S φ hv).lab I : ℤ)).toNat + r = _
    rw [hd, Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    omega
  obtain rfl : m = GA.regDim (boundaryAtlas S φ hv) I := by omega
  have hk : n + 1 + GA.dimE (boundaryAtlas S φ hv).lab I =
      r + GA.regDim (boundaryAtlas S φ hv) I := by omega
  have hE : Module.finrank ℝ (GA.E (boundaryAtlas S φ hv).lab I) =
      GA.dimE (boundaryAtlas S φ hv).lab I := by
    rw [hd]
    show Module.finrank ℝ (Obs (famDim φ) I) = ∑ a ∈ I, (φ a).dim
    rw [Module.finrank_pi_fintype ℝ]
    simp only [finrank_euclideanSpace_fin]
    exact Finset.sum_coe_sort I fun a => (φ a).dim
  let τ := (trivializationAt (VFC.Rn n) (TangentFibre n B) x.val.1).continuousLinearEquivAt ℝ
    x.val.1 (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B) x.val.1)
  obtain ⟨gV⟩ := rankOne_model R r
  obtain ⟨eO⟩ : RankOne R (GA.ObsLine (boundaryAtlas S φ hv).lab I R) :=
    rankOne_normed R (GA.E (boundaryAtlas S φ hv).lab I) _ hE 0
  -- the standard generator of the normal direction
  let e1 : R ≃ₗ[R] HA.pointH R (0 : VFC.Rn 1) 1 :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ (standardGenerator R 1))
        (standardGenerator_bijective R 1) ≪≫ₗ
      (eqToIso (vectorOrientation_eq R 1 (VFC.Rn 1))).toLinearEquiv
  have he1 : e1 1 =
      HA.relCast R (vectorOrientation_eq R 1 (VFC.Rn 1)) (standardGenerator R 1) := by
    show HA.relCast R (vectorOrientation_eq R 1 (VFC.Rn 1)) ((1 : R) • standardGenerator R 1) = _
    rw [one_smul]
  have cross1 : Function.Bijective (HA.pointCross R l (0 : VFC.Rn n) (0 : VFC.Rn 1) n 1) :=
    pointCrossLocalIso R l _ _ _ _ (PartialHomeomorph.refl (VFC.Rn n))
      (PartialHomeomorph.refl (VFC.Rn 1)) trivial trivial
  obtain ⟨oB, hoB⟩ : ∃ oB : vectorOrientation R n (TangentFibre n B x.val.1) ≃ₗ[R]
        HA.pointH R (0 : VFC.Rn n × VFC.Rn 1) (n + 1),
      ∀ m, oB m = HA.pointCross R l (0 : VFC.Rn n) (0 : VFC.Rn 1) n 1
        (orientPoint R n τ m ⊗ₜ[R]
          HA.relCast R (vectorOrientation_eq R 1 (VFC.Rn 1)) (standardGenerator R 1)) := by
    refine ⟨orientPoint R n τ ≪≫ₗ (TensorProduct.rid R _).symm ≪≫ₗ
      TensorProduct.congr (LinearEquiv.refl R _) e1 ≪≫ₗ LinearEquiv.ofBijective _ cross1,
      fun m => ?_⟩
    rw [← he1]
    rfl
  let β : C((B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) I, B) :=
    ⟨fun q => q.1.1, continuous_fst.comp continuous_fst⟩
  let pt : C(↥(famRegular S φ I), (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) I) :=
    ⟨fun z => z.val.val, continuous_subtype_val.comp continuous_subtype_val⟩
  let LE : Obs (famDim φ) I ≃L[ℝ] VFC.Rn (GA.dimE (boundaryAtlas S φ hv).lab I) :=
    ContinuousLinearEquiv.ofFinrankEq (hE.trans finrank_euclideanSpace_fin.symm)
  have hzero : ∀ (e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
      [MemTrivializationAtlas e₀] (z : ↥(famRegular S φ I)), z.val.val.1.1 ∈ e₀.baseSet →
      cylFibreEq S φ e₀ I z.val.val = 0 :=
    fun e₀ _ z hz => cylFibreEq_eq_zero S φ I e₀ z.val.val hz z.val.property.2
  have hTy : shiftChart (Obs (famDim φ) I) (chartAt (VFC.Rn n) x.val.1) x.val.1 (x.val.2 : ℝ)
      y.val.val = 0 :=
    shiftChart_eq_zero _ _ _ _ hxy.symm ht hy2
  have hT₀ : ∀ z, ψ₀ z ∈
      (shiftChart (Obs (famDim φ) I) (chartAt (VFC.Rn n) x.val.1) x.val.1 (x.val.2 : ℝ)).source :=
    fun z => mem_shiftChart_source _ _ _ _ (hbase₀ z).2.1 (hbase₀ z).2.2.1 (hbase₀ z).2.2.2
  have key := exists_unique_frame_gen R l (B := B) (Y := ↥(famRegular S φ I))
    (Q := (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) I) (Z := Obs (famDim φ) I) (n := n) (r := r)
    (E := E) β pt (Subtype.val_injective.comp Subtype.val_injective)
    (fun e q => cylFibreEq S φ e I q) (fun q => q.1.1 ∈ (chartAt (VFC.Rn n) x.val.1).source)
    (cylFibreEq_coordChange S φ I) hzero y x.val.1 hxy.symm
    (shiftChart (Obs (famDim φ) I) (chartAt (VFC.Rn n) x.val.1) x.val.1 (x.val.2 : ℝ)) hTy
    κ hκ M₀ hyM₀ ψ₀ hψ₀ h00 (fun z => (hbase₀ z).1) (fun z => (hbase₀ z).2.1) heq₀ hT₀ LE hk
    (C := GA.chartLine (boundaryAtlas S φ hv) I y R)
    (W := vectorOrientation R n (TangentFibre n B x.val.1))
    (V := vectorOrientation R r (E x.val.1))
    (O := GA.ObsLine (boundaryAtlas S φ hv).lab I R)
    (eqToIso (GA.chartLine_of_not_bd (boundaryAtlas S φ hv) I y hy R)).toLinearEquiv
    oB
    (gV ≪≫ₗ (orientPoint R r ((trivializationAt (VFC.Rn r) E x.val.1).continuousLinearEquivAt ℝ
      x.val.1 (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x.val.1))).symm)
    (fun e₀ _ hx => orientPoint R r (e₀.continuousLinearEquivAt ℝ x.val.1 hx))
    (fun e₀ e₁ _ _ h₀ h₁ L hL mL ε => orientPoint_comp R r
      (e₁.continuousLinearEquivAt ℝ x.val.1 h₁) (e₀.continuousLinearEquivAt ℝ x.val.1 h₀)
      L hL mL ε)
    eO (LinearEquiv.refl R _)
  unfold FrameProp
  refine key.elim fun K hK hKu => ⟨K, fun e₀ _ hx M hyM ψ hψ h0 hbase heq ιM hιM χ hχ hincl
    hchart kk h1 h2 f w ε a ha => ?_, fun K' hK' => hKu K' fun e₀ _ hx M hyM ψ hψ h0 hbase heq ιM
    hιM χ hχ hincl hchart kk h1 h2 f w ε a ha => ?_⟩
  · have h := hK e₀ hx M hyM ψ hψ h0 hbase heq ιM hιM χ
      (fun m => (hχ m).trans (shiftChart_apply _ _ _ _).symm) hincl hchart kk h1 h2 f w ε a
      (by rw [orientPoint_apply]; exact ha)
    rw [hoB, orientPoint_apply] at h
    exact h
  · have h := hK' e₀ hx M hyM ψ hψ h0 hbase heq ιM hιM χ
      (fun m => (hχ m).trans (shiftChart_apply _ _ _ _)) hincl hchart kk h1 h2 f w ε a
      (by rw [orientPoint_apply] at ha; exact ha)
    rw [hoB, orientPoint_apply]
    exact h

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderChart
end
