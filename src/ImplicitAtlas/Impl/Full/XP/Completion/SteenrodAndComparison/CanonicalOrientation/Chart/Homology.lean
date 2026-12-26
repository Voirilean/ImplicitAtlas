import ImplicitAtlas.Specs.Full.SA.ThomEuler
import ImplicitAtlas.Impl.Full.SA.SectionEuler.Coefficients
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.PairStalks.Prism

/-! Point-homology facts for the canonical orientation chart comparison: homotopy invariance for
punctured pairs, the point form of `orientationMap`, rank one at points with a Euclidean chart, and
the rank-one linear algebra producing the isomorphism of Hom modules. -/

noncomputable section
open CategoryTheory
open scoped TensorProduct

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA ImplicitAtlas.Full.HA.Impl.LocalCross

variable (R : Type) [CommRing R]

/-- Homotopic maps of punctured pairs agree on point homology. -/
theorem pointMap_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) (n : ℕ) (f g : C(X, Y)) (hf : Set.MapsTo f {x}ᶜ {y}ᶜ)
    (hg : Set.MapsTo g {x}ᶜ {y}ᶜ) (H : C(X × unitInterval, Y)) (h0 : ∀ z, f z = H (z, 0))
    (h1 : ∀ z, g z = H (z, 1)) (hH : ∀ z, z ≠ x → ∀ t, H (z, t) ≠ y) (a : HA.pointH R x n) :
    HA.pointMap R x y n f hf a = HA.pointMap R x y n g hg a :=
  congrArg (fun m => m.hom a) (PairStalks.pairMap_homotopy R {x}ᶜ {y}ᶜ n H f g h0 h1
    (fun z hz t => hH z hz t) hf hg)

/-- The identity induces the identity. -/
theorem pointMap_id {X : Type} [TopologicalSpace X] (x : X) (n : ℕ)
    (h : Set.MapsTo (ContinuousMap.id X) {x}ᶜ {x}ᶜ) (a : HA.pointH R x n) :
    HA.pointMap R x x n (ContinuousMap.id X) h a = a := by
  unfold HA.pointMap
  rw [HA.pairMap_id, HomologicalComplex.homologyMap_id]
  rfl

/-- Equal maps give equal point maps. -/
theorem pointMap_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) (n : ℕ) (f g : C(X, Y)) (h : ∀ z, f z = g z) (hf : Set.MapsTo f {x}ᶜ {y}ᶜ)
    (hg : Set.MapsTo g {x}ᶜ {y}ᶜ) (a : HA.pointH R x n) :
    HA.pointMap R x y n f hf a = HA.pointMap R x y n g hg a := by
  obtain rfl : f = g := ContinuousMap.ext h
  rfl

unseal vectorOrientation in
/-- `orientationMap` read on point homology. -/
theorem relCast_orientationMap (r : ℕ) {V W : Type} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] (L : V ≃L[ℝ] W)
    (hL : Set.MapsTo (⟨L, L.continuous⟩ : C(V, W)) {(0 : V)}ᶜ {(0 : W)}ᶜ)
    (ε : vectorOrientation R r V) :
    HA.relCast R (vectorOrientation_eq R r W) (orientationMap R r L ε) =
      HA.pointMap R (0 : V) (0 : W) r ⟨L, L.continuous⟩ hL
        (HA.relCast R (vectorOrientation_eq R r V) ε) :=
  rfl

/-- A linear homeomorphism preserves the puncture at the origin. -/
theorem linear_punctured {V W : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] (L : V ≃L[ℝ] W) :
    Set.MapsTo (⟨L, L.continuous⟩ : C(V, W)) {(0 : V)}ᶜ {(0 : W)}ᶜ :=
  mapsTo_punctured _ L.injective _ _ (map_zero L)

/-- The orientation line of `V`, identified with the local homology of the model at the origin. -/
def orientPoint (r : ℕ) {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (L : V ≃L[ℝ] VFC.Rn r) : vectorOrientation R r V ≃ₗ[R] HA.pointH R (0 : VFC.Rn r) r :=
  (eqToIso (vectorOrientation_eq R r V)).toLinearEquiv ≪≫ₗ
    LinearEquiv.ofBijective (HA.pointMap R (0 : V) (0 : VFC.Rn r) r ⟨L, L.continuous⟩
      (linear_punctured L))
      (pointMap_bijective R _ L.toHomeomorph.isOpenEmbedding _ _ (map_zero L) _ _)

theorem orientPoint_apply (r : ℕ) {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (L : V ≃L[ℝ] VFC.Rn r) (ε : vectorOrientation R r V) :
    orientPoint R r L ε =
      HA.relCast R (vectorOrientation_eq R r (VFC.Rn r)) (orientationMap R r L ε) :=
  (relCast_orientationMap R r L (linear_punctured L) ε).symm

/-- Changing the linear identification with the model changes the point class by the induced
map. -/
theorem orientPoint_comp (r : ℕ) {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (L₁ L₀ : V ≃L[ℝ] VFC.Rn r) (L : VFC.Rn r ≃L[ℝ] VFC.Rn r) (h : ∀ v, L (L₁ v) = L₀ v)
    (mL : Set.MapsTo (⟨L, L.continuous⟩ : C(VFC.Rn r, VFC.Rn r)) {(0 : VFC.Rn r)}ᶜ
      {(0 : VFC.Rn r)}ᶜ) (ε : vectorOrientation R r V) :
    HA.pointMap R (0 : VFC.Rn r) (0 : VFC.Rn r) r ⟨L, L.continuous⟩ mL (orientPoint R r L₁ ε) =
      orientPoint R r L₀ ε := by
  have e : ∀ L' : V ≃L[ℝ] VFC.Rn r, orientPoint R r L' ε =
      HA.pointMap R (0 : V) (0 : VFC.Rn r) r ⟨L', L'.continuous⟩ (linear_punctured L')
        (HA.relCast R (vectorOrientation_eq R r V) ε) := fun _ => rfl
  rw [e L₁, e L₀, ← pointMap_comp R (0 : V) (0 : VFC.Rn r) (0 : VFC.Rn r) r _ _
    (linear_punctured L₁) mL]
  exact pointMap_congr R _ _ _ _ _ h _ _ _

/-- A free module of rank one with a chosen basis exists. -/
abbrev RankOne (M : Type) [AddCommGroup M] [Module R M] : Prop := Nonempty (R ≃ₗ[R] M)

theorem rankOne_model (m : ℕ) : RankOne R (HA.pointH R (0 : VFC.Rn m) m) := by
  obtain ⟨e⟩ := modelOrientation_free R m
  exact ⟨(e.symm ≪≫ eqToIso (vectorOrientation_eq R m (VFC.Rn m))).toLinearEquiv⟩

/-- Top local homology at a point with a Euclidean chart is free of rank one. -/
theorem rankOne_pointH {X : Type} [TopologicalSpace X] [T2Space X] (x : X) (m : ℕ)
    (e : PartialHomeomorph X (VFC.Rn m)) (hx : x ∈ e.source) : RankOne R (HA.pointH R x m) := by
  let x0 : e.source := ⟨x, hx⟩
  let iX : C(e.source, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hiX : Topology.IsOpenEmbedding iX := e.open_source.isOpenEmbedding_subtypeVal
  have hj : Topology.IsOpenEmbedding (fun u : e.source => e u.1 + -(e x)) :=
    (Homeomorph.addRight (-(e x))).isOpenEmbedding.comp e.isOpenEmbedding_restrict
  let j : C(e.source, VFC.Rn m) := ⟨_, hj.continuous⟩
  have mi := mapsTo_punctured iX hiX.injective x0 x rfl
  have hj0 : j x0 = 0 := add_neg_cancel _
  have mj := mapsTo_punctured j hj.injective x0 0 hj0
  obtain ⟨g⟩ := rankOne_model R m
  exact ⟨(g ≪≫ₗ (LinearEquiv.ofBijective _ (pointMap_bijective R j hj x0 0 hj0 m mj)).symm)
    ≪≫ₗ LinearEquiv.ofBijective _ (pointMap_bijective R iX hiX x0 x rfl m mi)⟩

theorem rankOne_normed (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (m : ℕ) (hm : Module.finrank ℝ V = m) (v : V) : RankOne R (HA.pointH R v m) := by
  have L : V ≃L[ℝ] VFC.Rn m := ContinuousLinearEquiv.ofFinrankEq (by simp [hm])
  exact rankOne_pointH R v m L.toHomeomorph.toPartialHomeomorph trivial

/-- With `V` and `O` of rank one, an isomorphism `V ⊗ C ≃ W ⊗ O` is the same as an isomorphism
`K : Hom(O, C) ≃ Hom(V, W)` with `α (ε ⊗ f w) = K f ε ⊗ w`. -/
theorem exists_hom_equiv {V W O C : Type} [AddCommGroup V] [Module R V] [AddCommGroup W]
    [Module R W] [AddCommGroup O] [Module R O] [AddCommGroup C] [Module R C]
    (eV : R ≃ₗ[R] V) (eO : R ≃ₗ[R] O) (α : V ⊗[R] C ≃ₗ[R] W ⊗[R] O) :
    ∃ K : (O →ₗ[R] C) ≃ₗ[R] (V →ₗ[R] W),
      (∀ f w ε, α (ε ⊗ₜ[R] f w) = K f ε ⊗ₜ[R] w) ∧
      (∀ f ε (m : W), α (ε ⊗ₜ[R] f (eO 1)) = m ⊗ₜ[R] eO 1 → K f ε = m) := by
  let ρ : W ⊗[R] O ≃ₗ[R] W :=
    TensorProduct.congr (LinearEquiv.refl R W) eO.symm ≪≫ₗ TensorProduct.rid R W
  have hρm : ∀ m : W, ρ (m ⊗ₜ[R] eO 1) = m := by
    intro m
    show eO.symm (eO 1) • m = m
    rw [eO.symm_apply_apply, one_smul]
  have hρ : ∀ u : W ⊗[R] O, u = ρ u ⊗ₜ[R] eO 1 := fun u => ρ.injective (hρm (ρ u)).symm
  let κ₁ : (O →ₗ[R] C) ≃ₗ[R] C :=
    LinearEquiv.arrowCongr eO.symm (LinearEquiv.refl R C) ≪≫ₗ LinearMap.ringLmapEquivSelf R R C
  let κ₂ : C ≃ₗ[R] V ⊗[R] C :=
    (TensorProduct.lid R C).symm ≪≫ₗ TensorProduct.congr eV (LinearEquiv.refl R C)
  let κ₃ : W ≃ₗ[R] (V →ₗ[R] W) :=
    (LinearMap.ringLmapEquivSelf R R W).symm ≪≫ₗ
      LinearEquiv.arrowCongr eV (LinearEquiv.refl R W)
  let K := κ₁ ≪≫ₗ κ₂ ≪≫ₗ α ≪≫ₗ ρ ≪≫ₗ κ₃
  have hK : ∀ f ε, K f ε = ρ (α (ε ⊗ₜ[R] f (eO 1))) := by
    intro f ε
    have h1 : K f ε = eV.symm ε • ρ (α (eV 1 ⊗ₜ[R] f (eO 1))) := rfl
    have h2 : eV.symm ε • eV 1 = ε := by
      rw [← map_smul, smul_eq_mul, mul_one, eV.apply_symm_apply]
    rw [h1, ← map_smul, ← map_smul, TensorProduct.smul_tmul', h2]
  have hgen : ∀ f ε, α (ε ⊗ₜ[R] f (eO 1)) = K f ε ⊗ₜ[R] eO 1 := by
    intro f ε
    rw [hK]
    exact hρ _
  refine ⟨K, fun f w ε => ?_, fun f ε m h => ?_⟩
  · have hw : eO.symm w • eO 1 = w := by
      rw [← map_smul, smul_eq_mul, mul_one, eO.apply_symm_apply]
    rw [← hw, map_smul, TensorProduct.tmul_smul, map_smul, TensorProduct.tmul_smul, hgen]
  · rw [hK, h, hρm]

/-- The abstract form of the frame: with the orientation transports `oR`, `oB`, the cross
products `cR`, `cB` and the comparison `Φ` given, `K` is determined by
`Φ (cR (oR ε ⊗ le (f w))) = cB (oB (K f ε) ⊗ w)`. -/
theorem exists_frame {V W O C Hr Hq Hn X Y : Type} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [AddCommGroup O] [Module R O] [AddCommGroup C] [Module R C]
    [AddCommGroup Hr] [Module R Hr] [AddCommGroup Hq] [Module R Hq] [AddCommGroup Hn]
    [Module R Hn] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (eV : R ≃ₗ[R] V) (eO : R ≃ₗ[R] O) (oR : V ≃ₗ[R] Hr) (le : C ≃ₗ[R] Hq) (oB : W ≃ₗ[R] Hn)
    (cR : Hr ⊗[R] Hq ≃ₗ[R] X) (cB : Hn ⊗[R] O ≃ₗ[R] Y) (Φ : X ≃ₗ[R] Y) :
    ∃ K : (O →ₗ[R] C) ≃ₗ[R] (V →ₗ[R] W),
      (∀ f w ε, Φ (cR (oR ε ⊗ₜ[R] le (f w))) = cB (oB (K f ε) ⊗ₜ[R] w)) ∧
      (∀ f ε (m : W), Φ (cR (oR ε ⊗ₜ[R] le (f (eO 1)))) = cB (oB m ⊗ₜ[R] eO 1) → K f ε = m) := by
  let L1 : V ⊗[R] C ≃ₗ[R] Y := TensorProduct.congr oR le ≪≫ₗ cR ≪≫ₗ Φ
  let R1 : W ⊗[R] O ≃ₗ[R] Y := TensorProduct.congr oB (LinearEquiv.refl R O) ≪≫ₗ cB
  have hL : ∀ ε c, L1 (ε ⊗ₜ[R] c) = Φ (cR (oR ε ⊗ₜ[R] le c)) := fun _ _ => rfl
  have hR : ∀ m w, R1 (m ⊗ₜ[R] w) = cB (oB m ⊗ₜ[R] w) := fun _ _ => rfl
  obtain ⟨K, hK, hKu⟩ := exists_hom_equiv R eV eO (L1 ≪≫ₗ R1.symm)
  refine ⟨K, fun f w ε => ?_, fun f ε m h => hKu f ε m ?_⟩
  · rw [← hL, ← hR]
    exact R1.symm_apply_eq.1 (hK f w ε)
  · exact R1.symm_apply_eq.2 ((hL _ _).trans (h.trans (hR _ _).symm))

/-- Functoriality bookkeeping for two product structures related by `θ`. -/
theorem transport_classes {Z Z₁ Z₀ P Q : Type} [TopologicalSpace Z] [TopologicalSpace Z₁]
    [TopologicalSpace Z₀] [TopologicalSpace P] [TopologicalSpace Q] (z : Z) (z₁ : Z₁) (z₀ : Z₀)
    (p : P) (q : Q) (k : ℕ) (j : C(Z, Z₁)) (θ : C(Z, Z₀)) (ι₁ : C(Z₁, P)) (ι₀ : C(Z₀, P))
    (χ₁ : C(Z₁, Q)) (χ₀ : C(Z₀, Q)) (T : C(P, P)) (mj : Set.MapsTo j {z}ᶜ {z₁}ᶜ)
    (mθ : Set.MapsTo θ {z}ᶜ {z₀}ᶜ) (mι₁ : Set.MapsTo ι₁ {z₁}ᶜ {p}ᶜ)
    (mι₀ : Set.MapsTo ι₀ {z₀}ᶜ {p}ᶜ) (mχ₁ : Set.MapsTo χ₁ {z₁}ᶜ {q}ᶜ)
    (mχ₀ : Set.MapsTo χ₀ {z₀}ᶜ {q}ᶜ) (mT : Set.MapsTo T {p}ᶜ {p}ᶜ)
    (hj : Function.Surjective (HA.pointMap R z z₁ k j mj)) (hχ : ∀ v, χ₁ (j v) = χ₀ (θ v))
    (hom : ∀ (f g : C(Z, P)), (∀ v, f v = T (ι₁ (j v))) → (∀ v, g v = ι₀ (θ v)) →
      ∀ (mf : Set.MapsTo f {z}ᶜ {p}ᶜ) (mg : Set.MapsTo g {z}ᶜ {p}ᶜ) (a : HA.pointH R z k),
        HA.pointMap R z p k f mf a = HA.pointMap R z p k g mg a)
    (a : HA.pointH R z₁ k) :
    ∃ a₀ : HA.pointH R z₀ k,
      HA.pointMap R z₀ p k ι₀ mι₀ a₀ = HA.pointMap R p p k T mT (HA.pointMap R z₁ p k ι₁ mι₁ a) ∧
      HA.pointMap R z₀ q k χ₀ mχ₀ a₀ = HA.pointMap R z₁ q k χ₁ mχ₁ a := by
  obtain ⟨a', rfl⟩ := hj a
  refine ⟨HA.pointMap R z z₀ k θ mθ a', ?_, ?_⟩
  · rw [← pointMap_comp R z z₀ p k θ ι₀ mθ mι₀, ← pointMap_comp R z z₁ p k j ι₁ mj mι₁,
      ← pointMap_comp R z p p k (ι₁.comp j) T (mι₁.comp mj) mT]
    exact (hom (T.comp (ι₁.comp j)) (ι₀.comp θ) (fun _ => rfl) (fun _ => rfl) _ _ a').symm
  · rw [← pointMap_comp R z z₀ q k θ χ₀ mθ mχ₀, ← pointMap_comp R z z₁ q k j χ₁ mj mχ₁]
    exact pointMap_congr R z q k _ _ (fun v => (hχ v).symm) _ _ a'

/-- Naturality of the point cross product under a linear automorphism of the first factor. -/
theorem cross_linear (l : HA.RelativeShuffleLeibniz R) {Y : Type} [TopologicalSpace Y] (y : Y)
    (r q : ℕ) (L : VFC.Rn r ≃L[ℝ] VFC.Rn r) (T : C(VFC.Rn r × Y, VFC.Rn r × Y))
    (hT : ∀ v, T v = (L v.1, v.2))
    (mT : Set.MapsTo T {((0 : VFC.Rn r), y)}ᶜ {((0 : VFC.Rn r), y)}ᶜ)
    (mL : Set.MapsTo (⟨L, L.continuous⟩ : C(VFC.Rn r, VFC.Rn r)) {(0 : VFC.Rn r)}ᶜ
      {(0 : VFC.Rn r)}ᶜ) (a : HA.pointH R (0 : VFC.Rn r) r) (b : HA.pointH R y q) :
    HA.pointMap R ((0 : VFC.Rn r), y) ((0 : VFC.Rn r), y) (r + q) T mT
        (HA.pointCross R l (0 : VFC.Rn r) y r q (a ⊗ₜ[R] b)) =
      HA.pointCross R l (0 : VFC.Rn r) y r q
        (HA.pointMap R (0 : VFC.Rn r) (0 : VFC.Rn r) r ⟨L, L.continuous⟩ mL a ⊗ₜ[R] b) := by
  obtain rfl : T = ContinuousMap.prodMap ⟨L, L.continuous⟩ (ContinuousMap.id Y) :=
    ContinuousMap.ext hT
  have mid : Set.MapsTo (ContinuousMap.id Y) {y}ᶜ {y}ᶜ := fun _ h => h
  refine (pointCross_natural R l (0 : VFC.Rn r) y (0 : VFC.Rn r) y _ _ mL mid mT r q a b).trans ?_
  rw [pointMap_id]

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart
end
