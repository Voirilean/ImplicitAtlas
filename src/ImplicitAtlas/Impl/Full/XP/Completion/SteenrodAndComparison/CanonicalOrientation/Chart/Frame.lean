import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart.Transport

/-! The canonical orientation frame at a regular point `(x, 0)` of a thickened section equation,
with the orientation lines of the fibre, of the tangent space, of the obstruction space and of the
regular locus given abstractly together with their identifications with point homology. -/

noncomputable section
open CategoryTheory TopologicalSpace Bundle
open scoped Manifold ContDiff Topology TensorProduct

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.HA.Impl.LocalCross

/-- The degree change of point homology, as an equivalence. -/
def castH (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (x : X) {a b : ℕ} (h : a = b) :
    HA.pointH R x a ≃ₗ[R] HA.pointH R x b :=
  (eqToIso (congrArg (HA.pointH R x) h)).toLinearEquiv

theorem castH_apply (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (x : X) {a b : ℕ}
    (h : a = b) (v : HA.pointH R x a) :
    castH R x h v = HA.relCast R (congrArg (HA.pointH R x) h) v :=
  rfl

set_option maxHeartbeats 1000000 in
theorem exists_unique_frame (R : Type) [CommRing R] (l : HA.RelativeShuffleLeibniz R)
    {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    {ι : Type} {k : ι → ℕ} (s : VFC.Sec n r E) (D : Thickening n r E k) (I : Finset ι)
    (hopen : IsOpen (thickRegular s D I)) (y : thickRegular s D I) (x : B)
    (hyx : x = y.val.val.1) (hy2 : y.val.val.2 = 0)
    (q d : ℕ) (hq : q + r = n + ∑ a ∈ I, k a) (hd : d = ∑ a ∈ I, k a)
    {C W V O : Type} [AddCommGroup C] [Module R C] [AddCommGroup W] [Module R W]
    [AddCommGroup V] [Module R V] [AddCommGroup O] [Module R O]
    (le : C ≃ₗ[R] HA.pointH R y q) (oB : W ≃ₗ[R] HA.pointH R (0 : VFC.Rn n) n) (gV : R ≃ₗ[R] V)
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
    (eO : R ≃ₗ[R] O) (oO : O ≃ₗ[R] HA.pointH R (0 : Obs k I) d) :
    ∃! KK : (O →ₗ[R] C) ≃ₗ[R] (V →ₗ[R] W),
      ∀ (e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
        [MemTrivializationAtlas e₀] (hx : x ∈ e₀.baseSet)
        (M : Opens (VFC.Rn r × thickRegular s D I)) (hyM : ((0 : VFC.Rn r), y) ∈ M)
        (ψ : C(M, B × Obs k I)) (_hψ : Topology.IsOpenEmbedding ψ)
        (_h0 : ∀ m : M, m.val.1 = 0 → ψ m = m.val.2.val.val)
        (_hbase : ∀ m : M, (ψ m).1 ∈ e₀.baseSet ∧ (ψ m).1 ∈ (chartAt (VFC.Rn n) x).source)
        (_heq : ∀ m : M, (e₀ (TotalSpace.mk' (VFC.Rn r) (ψ m).1
          (thickEq s D I (ψ m).1 (ψ m).2))).2 = m.val.1)
        (ιM : C(M, VFC.Rn r × thickRegular s D I)) (_hιM : ∀ m : M, ιM m = m.val)
        (χ : C(M, VFC.Rn n × Obs k I))
        (_hχ : ∀ m : M, χ m =
          (chartAt (VFC.Rn n) x (ψ m).1 - chartAt (VFC.Rn n) x x, (ψ m).2))
        (hincl : Set.MapsTo ιM {(⟨(0, y), hyM⟩ : M)}ᶜ {((0 : VFC.Rn r), y)}ᶜ)
        (hchart : Set.MapsTo χ {(⟨(0, y), hyM⟩ : M)}ᶜ {((0 : VFC.Rn n), (0 : Obs k I))}ᶜ)
        (kk : ℕ) (h1 : r + q = kk) (h2 : n + d = kk) (f : O →ₗ[R] C) (w : O) (ε : V)
        (a : HA.pointH R (⟨(0, y), hyM⟩ : M) kk),
        HA.pointMap R (⟨(0, y), hyM⟩ : M) ((0 : VFC.Rn r), y) kk ιM hincl a =
          HA.relCast R (congrArg (HA.pointH R ((0 : VFC.Rn r), y)) h1)
            (HA.pointCross R l (0 : VFC.Rn r) y r q (oR e₀ hx ε ⊗ₜ[R] le (f w))) →
        HA.pointMap R (⟨(0, y), hyM⟩ : M) ((0 : VFC.Rn n), (0 : Obs k I)) kk χ hchart a =
          HA.relCast R (congrArg (HA.pointH R ((0 : VFC.Rn n), (0 : Obs k I))) h2)
            (HA.pointCross R l (0 : VFC.Rn n) (0 : Obs k I) n d (oB (KK f ε) ⊗ₜ[R] oO w)) := by
  obtain ⟨m, hm, κ, hκ, M₀, hyM₀, ψ₀, hψ₀, h00, hbase₀, heq₀⟩ :=
    exists_product s D I hopen y x hyx
  obtain rfl : m = q := by omega
  have hk : n + d = r + m := by omega
  have hE : Module.finrank ℝ (Obs k I) = d := by
    rw [hd, Module.finrank_pi_fintype ℝ]
    simp only [finrank_euclideanSpace_fin]
    exact Finset.sum_coe_sort I k
  let LE : Obs k I ≃L[ℝ] VFC.Rn d := ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
  have crossR : Function.Bijective (HA.pointCross R l (0 : VFC.Rn r) y r m) :=
    pointCrossLocalIso R l _ _ _ _ (PartialHomeomorph.refl (VFC.Rn r)) κ trivial hκ
  have crossB : Function.Bijective (HA.pointCross R l (0 : VFC.Rn n) (0 : Obs k I) n d) :=
    pointCrossLocalIso R l _ _ _ _ (PartialHomeomorph.refl (VFC.Rn n))
      LE.toHomeomorph.toPartialHomeomorph trivial trivial
  -- the canonical product structure and its two maps of pairs
  let e₀ := trivializationAt (VFC.Rn r) E x
  have hx₀ : x ∈ e₀.baseSet := FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x
  let c := chartAt (VFC.Rn n) x
  let z₀ : M₀ := ⟨(0, y), hyM₀⟩
  let ι₀ : C(M₀, VFC.Rn r × thickRegular s D I) := ⟨Subtype.val, continuous_subtype_val⟩
  have hχc : Continuous fun z : M₀ => (c (ψ₀ z).1 - c x, (ψ₀ z).2) := by
    refine Continuous.prod_mk (Continuous.sub ?_ continuous_const)
      (continuous_snd.comp ψ₀.continuous)
    exact c.continuousOn.comp_continuous (continuous_fst.comp ψ₀.continuous)
      fun z => (hbase₀ z).2
  obtain ⟨χ₀, hχ₀def⟩ : ∃ χ₀ : C(M₀, VFC.Rn n × Obs k I),
      ∀ z, χ₀ z = (c (ψ₀ z).1 - c x, (ψ₀ z).2) := ⟨⟨_, hχc⟩, fun _ => rfl⟩
  have hχ₀ : Topology.IsOpenEmbedding χ₀ := by
    let T : PartialHomeomorph (B × Obs k I) (VFC.Rn n × Obs k I) :=
      (c.prod (PartialHomeomorph.refl _)).trans
        (Homeomorph.addRight (-(c x), 0)).toPartialHomeomorph
    have hT : ∀ z, ψ₀ z ∈ T.source := fun z => ⟨⟨(hbase₀ z).2, trivial⟩, trivial⟩
    let ψ' : M₀ → T.source := fun z => ⟨ψ₀ z, hT z⟩
    have hψ' : Topology.IsOpenEmbedding ψ' :=
      (T.open_source.isOpenEmbedding_subtypeVal.of_comp_iff ψ').1 hψ₀
    have e : ⇑χ₀ = T.source.restrict T ∘ ψ' := by
      funext z
      rw [hχ₀def]
      refine Prod.ext ?_ ?_
      · show c (ψ₀ z).1 - c x = c (ψ₀ z).1 + -(c x)
        rw [sub_eq_add_neg]
      · show (ψ₀ z).2 = (ψ₀ z).2 + 0
        rw [add_zero]
    rw [e]
    exact T.isOpenEmbedding_restrict.comp hψ'
  have hι₀ : Topology.IsOpenEmbedding ι₀ := M₀.2.isOpenEmbedding_subtypeVal
  have mι : Set.MapsTo ι₀ {z₀}ᶜ {((0 : VFC.Rn r), y)}ᶜ :=
    mapsTo_punctured ι₀ hι₀.injective z₀ _ rfl
  have hχz : χ₀ z₀ = (0, 0) := by
    have h : ψ₀ z₀ = y.val.val := h00 z₀ rfl
    rw [hχ₀def, h, ← hyx, sub_self, hy2]
  have mχ : Set.MapsTo χ₀ {z₀}ᶜ {((0 : VFC.Rn n), (0 : Obs k I))}ᶜ :=
    mapsTo_punctured χ₀ hχ₀.injective z₀ _ hχz
  have bι : ∀ j, Function.Bijective (HA.pointMap R z₀ ((0 : VFC.Rn r), y) j ι₀ mι) :=
    fun j => pointMap_bijective R ι₀ hι₀ z₀ _ rfl j mι
  have bχ : ∀ j, Function.Bijective
      (HA.pointMap R z₀ ((0 : VFC.Rn n), (0 : Obs k I)) j χ₀ mχ) :=
    fun j => pointMap_bijective R χ₀ hχ₀ z₀ _ hχz j mχ
  obtain ⟨cR, hcR⟩ : ∃ cR : (HA.pointH R (0 : VFC.Rn r) r ⊗[R] HA.pointH R y m) ≃ₗ[R]
        HA.pointH R ((0 : VFC.Rn r), y) (r + m),
      ∀ t, cR t = HA.pointCross R l (0 : VFC.Rn r) y r m t :=
    ⟨LinearEquiv.ofBijective _ crossR, fun _ => rfl⟩
  obtain ⟨cB, hcB⟩ : ∃ cB : (HA.pointH R (0 : VFC.Rn n) n ⊗[R] O) ≃ₗ[R]
        HA.pointH R ((0 : VFC.Rn n), (0 : Obs k I)) (n + d),
      ∀ a w, cB (a ⊗ₜ[R] w) =
        HA.pointCross R l (0 : VFC.Rn n) (0 : Obs k I) n d (a ⊗ₜ[R] oO w) :=
    ⟨TensorProduct.congr (LinearEquiv.refl R _) oO ≪≫ₗ LinearEquiv.ofBijective _ crossB,
      fun _ _ => rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : HA.pointH R ((0 : VFC.Rn r), y) (r + m) ≃ₗ[R]
        HA.pointH R ((0 : VFC.Rn n), (0 : Obs k I)) (n + d),
      ∀ v, HA.pointMap R z₀ ((0 : VFC.Rn n), (0 : Obs k I)) (r + m) χ₀ mχ v =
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
      exists_transport s D R I y e₀ e₁ (hyx ▸ hx₀) (hyx ▸ hx₁) M₀ M₁
        hyM₀ hyM₁ ψ₀ ψ₁ hψ₀ h00 h01 (fun z => (hbase₀ z).1) (fun z => (hbase₁ z).1) heq₀ heq₁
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
    obtain ⟨PL, hPL⟩ : ∃ PL : C(VFC.Rn r × thickRegular s D I, VFC.Rn r × thickRegular s D I),
        ∀ v, PL v = (L v.1, v.2) :=
      ⟨(⟨L, L.continuous⟩ : C(VFC.Rn r, VFC.Rn r)).prodMap (ContinuousMap.id _), fun _ => rfl⟩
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
      ((0 : VFC.Rn n), (0 : Obs k I)) (r + m) j θ ιM ι₀ χ χ₀ PL mj mθ
      hincl mι hchart mχ mPL (pointMap_bijective R j hj z z₁ hjz _ mj).2 hχj
      (fun f g hf hg mf mg b => hhom f g (fun v =>
        (hf v).trans ((congrArg PL ((hιM _).trans (hjv v))).trans
          ((hPL v.val).trans (Prod.ext (hLb _ hyx _ _ _).symm rfl)))) hg mf mg _ b) a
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
    have h := hK' e₀ hx₀ M₀ hyM₀ ψ₀ hψ₀ h00 hbase₀ heq₀ ι₀ (fun _ => rfl) χ₀ hχ₀def mι mχ
      (r + m) rfl hk f (eO 1) ε a ha'
    apply (castH R ((0 : VFC.Rn n), (0 : Obs k I)) hk).injective
    rw [← ha, ← hΦ, castH_apply, hcB]
    exact h

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart
end
