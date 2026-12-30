import ImplicitAtlas.Impl.Full.EQ.MFChainOps.CanonicalProduct
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.ExternalNatural
import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Composite.Basic
import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Enumeration.Basic
import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.ExternalProduct.Basic
import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace.Naturality

/-!
Composition laws of the canonical step formula (Pardon §6.2, §7.3): renaming the new indices,
composing two face steps, and commuting a face step on one factor with the external product.
-/

open CategoryTheory Set
open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace

open Classical
open ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Enumeration (xfer)

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

/-! ### Renaming of the new indices -/

/-- Two step data that differ only by a renaming `σ` of the new indices. -/
def Matching (R : Type) [CommRing R] {I I' : Type} {Y : MFSet I} {Y' : MFSet I'}
    {A A' X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {T : Set X} {T' : Set X'}
    {F F' : ObsSpace} {N N' : Type} [Fintype N] [Fintype N']
    (κ : StepData R Y Y' A A' X X' T T' F F' N)
    (κ' : StepData R Y Y' A A' X X' T T' F F' N') (σ : N ≃ N') : Prop :=
  κ'.φ = κ.φ ∧ κ'.e = κ.e ∧ (∀ c, κ'.seed (σ c) = κ.seed c) ∧
    (∀ (x : X) (v : (c : N) → (κ.seed c).obs.V) (v' : (c : N') → (κ'.seed c).obs.V),
      (∀ c, HEq (v' (σ c)) (v c)) → κ'.g (x, v') = κ.g (x, v)) ∧
    (∀ (x : F.V) (v : (c : N) → (κ.seed c).obs.V) (v' : (c : N') → (κ'.seed c).obs.V),
      (∀ c, HEq (v' (σ c)) (v c)) → κ'.obsEquiv (x, v') = κ.obsEquiv (x, v))

/-! ### Lifting a step on one factor to the product -/

/-- `((u, v), w) ↦ (u, (v, w))`. -/
def assocRight (U V W : Type) [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [Module ℝ U]
    [Module ℝ V] [Module ℝ W] [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W] :
    ((U × V) × W) ≃L[ℝ] U × (V × W) where
  toFun p := (p.1.1, (p.1.2, p.2))
  invFun q := ((q.1, q.2.1), q.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp continuous_fst).prod_mk
    ((continuous_snd.comp continuous_fst).prod_mk continuous_snd)
  continuous_invFun := (continuous_fst.prod_mk (continuous_fst.comp continuous_snd)).prod_mk
    (continuous_snd.comp continuous_snd)

section LiftFirst

variable {R : Type} [CommRing R] {I1 I1' K K' : Type} {Y1 : MFSet I1} {Y1' : MFSet I1'}
  {A1 A1' A2 X1 X1' X2 : Type} [TopologicalSpace X1] [TopologicalSpace X1'] [TopologicalSpace X2]
  {T1 : Set X1} {T1' : Set X1'} {F1 F1' : ObsSpace} {N : Type} [Fintype N]

/-- A step on the first factor, as a step on the product. -/
def timesRight (κ : StepData R Y1 Y1' A1 A1' X1 X1' T1 T1' F1 F1' N) (T2 : Set X2)
    (F2 : ObsSpace) (Z : MFSet K) (Z' : MFSet K') (ψ : Z.toFaceIndex.Hom Z'.toFaceIndex)
    (hψ : ψ.Valid) :
    StepData R Z Z' (A1 ⊕ₗ A2) (A1' ⊕ₗ A2) (X1 × X2) (X1' × X2) (prodSub T1 T2)
      (prodSub T1' T2) (F1.prod F2) (F1'.prod F2) N where
  φ := ψ
  valid := hψ
  e := ⟨fun a => toLex (Sum.map κ.e id (ofLex a)), fun _ _ h =>
    ofLex.injective (Sum.map_injective.2 ⟨κ.e.injective, Function.injective_id⟩ (toLex.injective h))⟩
  seed c := ⟨toLex (Sum.inl (κ.seed c).idx), (κ.seed c).obs, (κ.seed c).val⟩
  g := ⟨fun p => (κ.g (p.1.1, p.2), p.1.2),
    (κ.g.continuous.comp ((continuous_fst.comp continuous_fst).prod_mk continuous_snd)).prod_mk
      (continuous_snd.comp continuous_fst)⟩
  mapsTo x v h := by
    have key : x.1 ∈ T1 ∨ v ≠ 0 → κ.g (x.1, v) ∈ T1' := κ.mapsTo x.1 v
    rcases h with (h | h) | h
    · exact Or.inl ⟨key (Or.inl h.1), Set.mem_univ _⟩
    · exact Or.inr ⟨Set.mem_univ _, h.2⟩
    · exact Or.inl ⟨key (Or.inr h), Set.mem_univ _⟩
  obsEquiv := (swapRight F1.V F2.V _).trans (κ.obsEquiv.prod (ContinuousLinearEquiv.refl ℝ F2.V))

end LiftFirst

section LiftSecond

variable {R : Type} [CommRing R] {I2 I2' K K' : Type} {Y2 : MFSet I2} {Y2' : MFSet I2'}
  {A1 A2 A2' X1 X2 X2' : Type} [TopologicalSpace X1] [TopologicalSpace X2] [TopologicalSpace X2']
  {T2 : Set X2} {T2' : Set X2'} {F2 F2' : ObsSpace} {N : Type} [Fintype N]

/-- A step on the second factor, as a step on the product. -/
def timesLeft (κ : StepData R Y2 Y2' A2 A2' X2 X2' T2 T2' F2 F2' N) (T1 : Set X1)
    (F1 : ObsSpace) (Z : MFSet K) (Z' : MFSet K') (ψ : Z.toFaceIndex.Hom Z'.toFaceIndex)
    (hψ : ψ.Valid) :
    StepData R Z Z' (A1 ⊕ₗ A2) (A1 ⊕ₗ A2') (X1 × X2) (X1 × X2') (prodSub T1 T2)
      (prodSub T1 T2') (F1.prod F2) (F1.prod F2') N where
  φ := ψ
  valid := hψ
  e := ⟨fun a => toLex (Sum.map id κ.e (ofLex a)), fun _ _ h =>
    ofLex.injective (Sum.map_injective.2 ⟨Function.injective_id, κ.e.injective⟩ (toLex.injective h))⟩
  seed c := ⟨toLex (Sum.inr (κ.seed c).idx), (κ.seed c).obs, (κ.seed c).val⟩
  g := ⟨fun p => (p.1.1, κ.g (p.1.2, p.2)),
    (continuous_fst.comp continuous_fst).prod_mk
      (κ.g.continuous.comp ((continuous_snd.comp continuous_fst).prod_mk continuous_snd))⟩
  mapsTo x v h := by
    have key : x.2 ∈ T2 ∨ v ≠ 0 → κ.g (x.2, v) ∈ T2' := κ.mapsTo x.2 v
    rcases h with (h | h) | h
    · exact Or.inl ⟨h.1, Set.mem_univ _⟩
    · exact Or.inr ⟨Set.mem_univ _, key (Or.inl h.2)⟩
    · exact Or.inr ⟨Set.mem_univ _, key (Or.inr h)⟩
  obsEquiv := (assocRight F1.V F2.V _).trans
    ((ContinuousLinearEquiv.refl ℝ F1.V).prod κ.obsEquiv)

end LiftSecond

/-! ### Renaming the new indices does not change the formula -/

theorem reindex : ∀ (R : Type) [CommRing R] {I I' : Type} {Y : MFSet I} {Y' : MFSet I'}
    {A A' X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] [LinearOrder A] [LinearOrder A']
    {T : Set X} {T' : Set X'} {F F' : ObsSpace} {N N' : Type} [Fintype N] [Fintype N']
    (κ : StepData R Y Y' A A' X X' T T' F F' N)
    (κ' : StepData R Y Y' A A' X X' T T' F F' N') (σ : N ≃ N'), Matching R κ κ' σ →
    ∀ {k k' : ℕ} (en : Fin k ≃ N) (en' : Fin k' ≃ N') (n : ℕ)
      (h : n + κ.degree = n + κ'.degree),
      TensorProduct.map (pairCast R h).toLinearMap LinearMap.id ∘ₗ κ.canonical en n =
        κ'.canonical en' n := by
  intro R _ I I' Y Y' A A' X X' _ _ _ _ T T' F F' N N' _ _ κ κ' σ hm k k' en en' n h
  obtain ⟨hφ, he, hs, hg, hΨ⟩ := hm
  have hk : k = k' := by
    simpa using Fintype.card_congr ((en.trans σ).trans en'.symm)
  subst hk
  rw [ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Enumeration.proved R Y Y' A A' X X' T T' F F' N'
    κ' k en' (en.trans σ) n]
  have hu : κ'.seeds (en.trans σ) = κ.seeds en := funext fun i => hs (en i)
  have hv : ∀ (v : (i : Fin k) → (κ.seeds en i).obs.V) (v' : (c : N') → (κ'.seed c).obs.V),
      (∀ i, HEq (v i) (v' (σ (en i)))) → ∀ c, HEq (v' (σ c)) (κ.piEnum en v c) := by
    intro v v' hh c
    obtain ⟨i, rfl⟩ := en.surjective c
    rw [ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Enumeration.piEnum_apply]
    exact (hh i).symm
  have key := ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Composite.canonical_of_seeds κ'
    (en.trans σ) (κ.seeds en) hu (κ.enumMap en) (κ.enumMap_mapsTo en) (κ.obsEnum en)
    (fun p v hh => (hg _ _ v (hv _ v hh)).symm) (fun x v hh => (hΨ _ _ v (hv _ v hh)).symm) n
    ((κ.degAll_seeds en n).trans h)
  rw [key, ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Composite.canonical_eq_phi κ en n, hφ, he]
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply]
  exact ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Composite.cast_cast _ _ _

/-! ### Two face steps are one -/

theorem faceFace : ∀ (R : Type) [CommRing R] {I I' I'' : Type} {Y : MFSet I} {Y' : MFSet I'}
    {Y'' : MFSet I''} {A A' A'' X X' X'' : Type} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace X''] [LinearOrder A] [LinearOrder A'] [LinearOrder A''] {T : Set X}
    {T' : Set X'} {T'' : Set X''} {F F' F'' : ObsSpace} {N1 N2 N : Type} [Fintype N1]
    [Fintype N2] [Fintype N]
    (κ1 : StepData R Y Y' A A' X X' T T' F F' N1)
    (κ2 : StepData R Y' Y'' A' A'' X' X'' T' T'' F' F'' N2)
    (κ : StepData R Y Y'' A A'' X X'' T T'' F F'' N) (σ : N1 ⊕ N2 ≃ N),
    Matching R (κ1.comp κ2) κ σ →
    ∀ {k1 k2 k : ℕ} (en1 : Fin k1 ≃ N1) (en2 : Fin k2 ≃ N2) (en : Fin k ≃ N) (n : ℕ)
      (h : n + κ.degree = n + κ1.degree + κ2.degree),
      TensorProduct.map (pairCast R h).toLinearMap LinearMap.id ∘ₗ κ.canonical en n =
        κ2.canonical en2 (n + κ1.degree) ∘ₗ κ1.canonical en1 n := by
  intro R _ I I' I'' Y Y' Y'' A A' A'' X X' X'' _ _ _ _ _ _ T T' T'' F F' F'' N1 N2 N _ _ _
    κ1 κ2 κ σ hm k1 k2 k en1 en2 en n h
  have hd : (κ1.comp κ2).degree = κ1.degree + κ2.degree := by
    show ∑ c : N1 ⊕ N2, ((κ1.comp κ2).seed c).obs.dim = _
    rw [Fintype.sum_sum_type]
    rfl
  have h' : n + κ1.degree + κ2.degree = n + (κ1.comp κ2).degree := by omega
  have h'' : n + (κ1.comp κ2).degree = n + κ.degree := by omega
  rw [← reindex R (κ1.comp κ2) κ σ hm (finSumFinEquiv.symm.trans (Equiv.sumCongr en1 en2)) en n
      h'',
    ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Composite.canonical_comp κ1 κ2 en1 en2 n h']
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply]
  rw [ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Composite.cast_cast,
    ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Composite.cast_cast]
  exact LinearMap.congr_fun TensorProduct.map_id _

/-! ### The external product before the step -/

section Relabel

variable (R : Type) [CommRing R] {I1 I2 K : Type} {Y1 : MFSet I1} {Y2 : MFSet I2} {Z : MFSet K}
  {A1 A1' A2 A2' U X2 : Type} [TopologicalSpace U] [TopologicalSpace X2]
  [LinearOrder A1] [LinearOrder A1'] [LinearOrder A2] [LinearOrder A2']
  (μ : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Z.toFaceIndex) (hμ : μ.Valid)

theorem relabel_prodPre_left (e : A1 ↪ A1') (T1 : Set U) (T2 : Set X2) (F1 F2 : ObsSpace)
    (p q : ℕ) (x1 : PairChain R Y1 A1 U T1 p ⊗[R] Line R F1)
    (x2 : PairChain R Y2 A2 X2 T2 q ⊗[R] Line R F2) :
    TensorProduct.map (pairLift R (relabel (sumEmbL e A2) (p + q))
          (fun c hc => relabel_mem_subspace (sumEmbL e A2) (p + q) c hc)) LinearMap.id
        (prodPre R μ hμ T1 T2 p q F1 F2 (x1 ⊗ₜ[R] x2)) =
      prodPre R μ hμ T1 T2 p q F1 F2
        (TensorProduct.map (pairLift R (relabel e p)
          (fun c hc => relabel_mem_subspace e p c hc)) LinearMap.id x1 ⊗ₜ[R] x2) := by
  have key : TensorProduct.map (pairLift R (relabel (sumEmbL e A2) (p + q))
          (fun c hc => relabel_mem_subspace (sumEmbL e A2) (p + q) c hc))
          (LinearMap.id : Line R (F1.prod F2) →ₗ[R] _) ∘ₗ prodPre R μ hμ T1 T2 p q F1 F2 =
      prodPre R μ hμ T1 T2 p q F1 F2 ∘ₗ
        TensorProduct.map (TensorProduct.map (pairLift R (relabel e p)
          (fun c hc => relabel_mem_subspace e p c hc)) LinearMap.id) LinearMap.id := by
    refine TensorProduct.ext_fourfold' fun c1 l1 c2 l2 => ?_
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, prodPre_tmul, LinearMap.id_coe, id_eq]
    exact congrArg (fun z => z ⊗ₜ[R] lineMul R F1 F2 l1 l2)
      (relabel_extPair_left R μ hμ e T1 T2 p q _ _ c1 c2)
  exact LinearMap.congr_fun key (x1 ⊗ₜ[R] x2)

theorem relabel_prodPre_right (e : A2 ↪ A2') (T1 : Set U) (T2 : Set X2) (F1 F2 : ObsSpace)
    (p q : ℕ) (x1 : PairChain R Y1 A1 U T1 p ⊗[R] Line R F1)
    (x2 : PairChain R Y2 A2 X2 T2 q ⊗[R] Line R F2) :
    TensorProduct.map (pairLift R (relabel (sumEmbR A1 e) (p + q))
          (fun c hc => relabel_mem_subspace (sumEmbR A1 e) (p + q) c hc)) LinearMap.id
        (prodPre R μ hμ T1 T2 p q F1 F2 (x1 ⊗ₜ[R] x2)) =
      prodPre R μ hμ T1 T2 p q F1 F2
        (x1 ⊗ₜ[R] TensorProduct.map (pairLift R (relabel e q)
          (fun c hc => relabel_mem_subspace e q c hc)) LinearMap.id x2) := by
  have key : TensorProduct.map (pairLift R (relabel (sumEmbR A1 e) (p + q))
          (fun c hc => relabel_mem_subspace (sumEmbR A1 e) (p + q) c hc))
          (LinearMap.id : Line R (F1.prod F2) →ₗ[R] _) ∘ₗ prodPre R μ hμ T1 T2 p q F1 F2 =
      prodPre R μ hμ T1 T2 p q F1 F2 ∘ₗ
        TensorProduct.map LinearMap.id (TensorProduct.map (pairLift R (relabel e q)
          (fun c hc => relabel_mem_subspace e q c hc)) LinearMap.id) := by
    refine TensorProduct.ext_fourfold' fun c1 l1 c2 l2 => ?_
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, prodPre_tmul, LinearMap.id_coe, id_eq]
    exact congrArg (fun z => z ⊗ₜ[R] lineMul R F1 F2 l1 l2)
      (relabel_extPair_right R μ hμ e T1 T2 p q _ _ c1 c2)
  exact LinearMap.congr_fun key (x1 ⊗ₜ[R] x2)

end Relabel

/-! ### The external product after the crossings -/

section PushFirst

variable (R : Type) [CommRing R] {I1 I1' I2 K K' : Type} {Y1 : MFSet I1} {Y1' : MFSet I1'}
  {Y2 : MFSet I2} {Z : MFSet K} {Z' : MFSet K'} {A1 A2 U V W X2 : Type}
  [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace X2]
  [LinearOrder A1] [LinearOrder A2]
  (μ : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Z.toFaceIndex) (hμ : μ.Valid)
  (μ' : (Y1'.toFaceIndex.prod Y2.toFaceIndex).Hom Z'.toFaceIndex) (hμ' : μ'.Valid)
  (ψ : Z.toFaceIndex.Hom Z'.toFaceIndex) (hψ : ψ.Valid)

include hψ

theorem prodPre_push_left (φ : Y1.toFaceIndex.Hom Y1'.toFaceIndex) (hφ : φ.Valid)
    (hc : ψ.comp μ = μ'.comp (prodHom φ (FaceIndex.Hom.id Y2.toFaceIndex)))
    (Φ : C(U, V)) {S1 : Set U} {S1' : Set V} {T2 : Set X2} {S : Set W} (hΦ : MapsTo Φ S1 S1')
    (θ : C(U × X2, W)) (hθ : MapsTo θ (prodSub S1 T2) S) (e : C(W, V × X2))
    (he : MapsTo e S (prodSub S1' T2)) (heθ : ∀ w, e (θ w) = (Φ w.1, w.2))
    {F1 F1' F2 G : ObsSpace} (ρ : (F1.prod F2).V ≃L[ℝ] G.V) (E' : G.V ≃L[ℝ] (F1'.prod F2).V)
    (E : F1.V ≃L[ℝ] F1'.V) (hE : ρ.trans E' = E.prod (ContinuousLinearEquiv.refl ℝ F2.V))
    {m m' q n n2 : ℕ} (hm : m = m') (h' : m + q = n) (h1 : n = n2) (h : n2 = m' + q)
    (y : PairChain R Y1 A1 U S1 m ⊗[R] Line R F1)
    (x2 : PairChain R Y2 A2 X2 T2 q ⊗[R] Line R F2) :
    TensorProduct.map (pairCast R h).toLinearMap LinearMap.id
        (TensorProduct.map ((pairCast R h1).toLinearMap ∘ₗ
            pairLift R (augmentedPush Z Z' (A1 ⊕ₗ A2) W (V × X2) ψ e n)
              (fun c hc => augmentedPush_mem_subspace ψ _ he _ c hc))
          (lineCast R G (F1'.prod F2) E')
          (xfer R h' θ hθ ρ (prodPre R μ hμ S1 T2 m q F1 F2 (y ⊗ₜ[R] x2)))) =
      prodPre R μ' hμ' S1' T2 m' q F1' F2
        (TensorProduct.map ((pairCast R hm).toLinearMap ∘ₗ
            pairLift R (augmentedPush Y1 Y1' A1 U V φ Φ m)
              (fun c hc => augmentedPush_mem_subspace φ _ hΦ _ c hc))
          (lineCast R F1 F1' E) y ⊗ₜ[R] x2) := by
  subst hm h' h1
  have hg : MapsTo (Φ.prodMap (ContinuousMap.id X2)) (prodSub S1 T2) (prodSub S1' T2) := by
    rintro ⟨u, x⟩ (hu | hx)
    · exact Or.inl ⟨hΦ hu.1, Set.mem_univ _⟩
    · exact Or.inr ⟨Set.mem_univ _, hx.2⟩
  have key : TensorProduct.map (pairCast R h).toLinearMap LinearMap.id ∘ₗ
        TensorProduct.map ((pairCast R (rfl : m + q = m + q)).toLinearMap ∘ₗ
            pairLift R (augmentedPush Z Z' (A1 ⊕ₗ A2) W (V × X2) ψ e (m + q))
              (fun c hc => augmentedPush_mem_subspace ψ _ he _ c hc))
          (lineCast R G (F1'.prod F2) E') ∘ₗ
        xfer R (rfl : m + q = m + q) θ hθ ρ ∘ₗ prodPre R μ hμ S1 T2 m q F1 F2 =
      prodPre R μ' hμ' S1' T2 m q F1' F2 ∘ₗ
        TensorProduct.map (TensorProduct.map ((pairCast R (rfl : m = m)).toLinearMap ∘ₗ
            pairLift R (augmentedPush Y1 Y1' A1 U V φ Φ m)
              (fun c hc => augmentedPush_mem_subspace φ _ hΦ _ c hc))
          (lineCast R F1 F1' E)) LinearMap.id := by
    refine TensorProduct.ext_fourfold' fun c1 l1 c2 l2 => ?_
    have hpair : pairLift R (augmentedPush Z Z' (A1 ⊕ₗ A2) W (V × X2) ψ e (m + q))
          (fun c hc => augmentedPush_mem_subspace ψ _ he _ c hc)
          (pushSpace R θ hθ (m + q) (extPair R μ hμ S1 T2 m q c1 c2)) =
        extPair R μ' hμ' S1' T2 m q (pairLift R (augmentedPush Y1 Y1' A1 U V φ Φ m)
          (fun c hc => augmentedPush_mem_subspace φ _ hΦ _ c hc) c1) c2 :=
      (push_pushSpace R ψ hψ θ hθ e (Φ.prodMap (ContinuousMap.id X2)) heθ (m + q) _
        (fun c hc => augmentedPush_mem_subspace ψ _ hg _ c hc) _).trans
        (push_extPair_left R μ hμ ψ hψ μ' hμ' φ hφ hc Φ m q _ _ c1 c2)
    have hline : lineCast R G (F1'.prod F2) E'
          (lineCast R (F1.prod F2) G ρ (lineMul R F1 F2 l1 l2)) =
        lineMul R F1' F2 (lineCast R F1 F1' E l1) l2 := by
      rw [← ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Enumeration.lineCast_trans R (F1.prod F2) G
        (F1'.prod F2) ρ E', hE]
      refine (ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.ExternalProduct.lineCast_lineMul R F1 F2
        F1' F2 E (ContinuousLinearEquiv.refl ℝ F2.V) l1 l2).trans ?_
      rw [lineCast_refl]
      rfl
    exact congrArg₂ (fun a b => a ⊗ₜ[R] b) hpair hline
  exact LinearMap.congr_fun key (y ⊗ₜ[R] x2)

end PushFirst

section PushSecond

variable (R : Type) [CommRing R] {I1 I2 I2' K K' : Type} {Y1 : MFSet I1} {Y2 : MFSet I2}
  {Y2' : MFSet I2'} {Z : MFSet K} {Z' : MFSet K'} {A1 A2 U V W X1 : Type}
  [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace X1]
  [LinearOrder A1] [LinearOrder A2]
  (μ : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Z.toFaceIndex) (hμ : μ.Valid)
  (μ' : (Y1.toFaceIndex.prod Y2'.toFaceIndex).Hom Z'.toFaceIndex) (hμ' : μ'.Valid)
  (ψ : Z.toFaceIndex.Hom Z'.toFaceIndex) (hψ : ψ.Valid)

include hψ

theorem prodPre_push_right (φ : Y2.toFaceIndex.Hom Y2'.toFaceIndex) (hφ : φ.Valid)
    (hc : ψ.comp μ = μ'.comp (prodHom (FaceIndex.Hom.id Y1.toFaceIndex) φ))
    (Φ : C(U, V)) {T1 : Set X1} {S2 : Set U} {S2' : Set V} {S : Set W} (hΦ : MapsTo Φ S2 S2')
    (θ : C(X1 × U, W)) (hθ : MapsTo θ (prodSub T1 S2) S) (e : C(W, X1 × V))
    (he : MapsTo e S (prodSub T1 S2')) (heθ : ∀ w, e (θ w) = (w.1, Φ w.2))
    {F1 F2 F2' G : ObsSpace} (ρ : (F1.prod F2).V ≃L[ℝ] G.V) (E' : G.V ≃L[ℝ] (F1.prod F2').V)
    (E : F2.V ≃L[ℝ] F2'.V) (hE : ρ.trans E' = (ContinuousLinearEquiv.refl ℝ F1.V).prod E)
    {p m m' n n2 : ℕ} (hm : m = m') (h' : p + m = n) (h1 : n = n2) (h : n2 = p + m')
    (x1 : PairChain R Y1 A1 X1 T1 p ⊗[R] Line R F1)
    (y : PairChain R Y2 A2 U S2 m ⊗[R] Line R F2) :
    TensorProduct.map (pairCast R h).toLinearMap LinearMap.id
        (TensorProduct.map ((pairCast R h1).toLinearMap ∘ₗ
            pairLift R (augmentedPush Z Z' (A1 ⊕ₗ A2) W (X1 × V) ψ e n)
              (fun c hc => augmentedPush_mem_subspace ψ _ he _ c hc))
          (lineCast R G (F1.prod F2') E')
          (xfer R h' θ hθ ρ (prodPre R μ hμ T1 S2 p m F1 F2 (x1 ⊗ₜ[R] y)))) =
      prodPre R μ' hμ' T1 S2' p m' F1 F2'
        (x1 ⊗ₜ[R] TensorProduct.map ((pairCast R hm).toLinearMap ∘ₗ
            pairLift R (augmentedPush Y2 Y2' A2 U V φ Φ m)
              (fun c hc => augmentedPush_mem_subspace φ _ hΦ _ c hc))
          (lineCast R F2 F2' E) y) := by
  subst hm h' h1
  have hg : MapsTo ((ContinuousMap.id X1).prodMap Φ) (prodSub T1 S2) (prodSub T1 S2') := by
    rintro ⟨x, u⟩ (hx | hu)
    · exact Or.inl ⟨hx.1, Set.mem_univ _⟩
    · exact Or.inr ⟨Set.mem_univ _, hΦ hu.2⟩
  have key : TensorProduct.map (pairCast R h).toLinearMap LinearMap.id ∘ₗ
        TensorProduct.map ((pairCast R (rfl : p + m = p + m)).toLinearMap ∘ₗ
            pairLift R (augmentedPush Z Z' (A1 ⊕ₗ A2) W (X1 × V) ψ e (p + m))
              (fun c hc => augmentedPush_mem_subspace ψ _ he _ c hc))
          (lineCast R G (F1.prod F2') E') ∘ₗ
        xfer R (rfl : p + m = p + m) θ hθ ρ ∘ₗ prodPre R μ hμ T1 S2 p m F1 F2 =
      prodPre R μ' hμ' T1 S2' p m F1 F2' ∘ₗ
        TensorProduct.map LinearMap.id
          (TensorProduct.map ((pairCast R (rfl : m = m)).toLinearMap ∘ₗ
              pairLift R (augmentedPush Y2 Y2' A2 U V φ Φ m)
                (fun c hc => augmentedPush_mem_subspace φ _ hΦ _ c hc))
            (lineCast R F2 F2' E)) := by
    refine TensorProduct.ext_fourfold' fun c1 l1 c2 l2 => ?_
    have hpair : pairLift R (augmentedPush Z Z' (A1 ⊕ₗ A2) W (X1 × V) ψ e (p + m))
          (fun c hc => augmentedPush_mem_subspace ψ _ he _ c hc)
          (pushSpace R θ hθ (p + m) (extPair R μ hμ T1 S2 p m c1 c2)) =
        extPair R μ' hμ' T1 S2' p m c1 (pairLift R (augmentedPush Y2 Y2' A2 U V φ Φ m)
          (fun c hc => augmentedPush_mem_subspace φ _ hΦ _ c hc) c2) :=
      (push_pushSpace R ψ hψ θ hθ e ((ContinuousMap.id X1).prodMap Φ) heθ (p + m) _
        (fun c hc => augmentedPush_mem_subspace ψ _ hg _ c hc) _).trans
        (push_extPair_right R μ hμ ψ hψ μ' hμ' φ hφ hc Φ p m _ _ c1 c2)
    have hline : lineCast R G (F1.prod F2') E'
          (lineCast R (F1.prod F2) G ρ (lineMul R F1 F2 l1 l2)) =
        lineMul R F1 F2' l1 (lineCast R F2 F2' E l2) := by
      rw [← ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Enumeration.lineCast_trans R (F1.prod F2) G
        (F1.prod F2') ρ E', hE]
      refine (ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.ExternalProduct.lineCast_lineMul R F1 F2
        F1 F2' (ContinuousLinearEquiv.refl ℝ F1.V) E l1 l2).trans ?_
      rw [lineCast_refl]
      rfl
    exact congrArg₂ (fun a b => a ⊗ₜ[R] b) hpair hline
  exact LinearMap.congr_fun key (x1 ⊗ₜ[R] y)

end PushSecond

/-! ### A face step on one factor and the external product -/

theorem faceProdLeft : ∀ (R : Type) [CommRing R] {I1 I1' I2 K K' : Type} {Y1 : MFSet I1}
    {Y1' : MFSet I1'} {Y2 : MFSet I2} {Z : MFSet K} {Z' : MFSet K'} {A1 A1' A2 X1 X1' X2 : Type}
    [TopologicalSpace X1] [TopologicalSpace X1'] [TopologicalSpace X2] [LinearOrder A1]
    [LinearOrder A1'] [LinearOrder A2] {T1 : Set X1} {T1' : Set X1'} (T2 : Set X2)
    {F1 F1' : ObsSpace} (F2 : ObsSpace) {N : Type} [Fintype N]
    (κ : StepData R Y1 Y1' A1 A1' X1 X1' T1 T1' F1 F1' N)
    (μ : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Z.toFaceIndex) (hμ : μ.Valid)
    (μ' : (Y1'.toFaceIndex.prod Y2.toFaceIndex).Hom Z'.toFaceIndex) (hμ' : μ'.Valid)
    (ψ : Z.toFaceIndex.Hom Z'.toFaceIndex) (hψ : ψ.Valid),
    ψ.comp μ = μ'.comp (prodHom κ.φ (FaceIndex.Hom.id Y2.toFaceIndex)) →
    ∀ {k : ℕ} (en : Fin k ≃ N) (p q : ℕ) (h : p + q + κ.degree = p + κ.degree + q),
      prodPre R μ' hμ' T1' T2 (p + κ.degree) q F1' F2 ∘ₗ
          TensorProduct.map (κ.canonical en p) LinearMap.id =
        (-1 : R) ^ (κ.degree * (q + F2.dim)) •
          (TensorProduct.map (pairCast R h).toLinearMap LinearMap.id ∘ₗ
            (timesRight (A2 := A2) κ T2 F2 Z Z' ψ hψ).canonical en (p + q) ∘ₗ
              prodPre R μ hμ T1 T2 p q F1 F2) := by
  intro R _ I1 I1' I2 K K' Y1 Y1' Y2 Z Z' A1 A1' A2 X1 X1' X2 _ _ _ _ _ _ T1 T1' T2 F1 F1' F2 N _
    κ μ hμ μ' hμ' ψ hψ hc k en p q h
  refine TensorProduct.ext' fun x1 x2 => ?_
  obtain ⟨θ', hθ', ρ', h', hcol, ho, hm⟩ := crossAll_prodPre R μ hμ (A2 := A2) k (κ.seeds en)
    (TopCat.of X1) (TopCat.of (X1 × X2)) T1 T2 (prodSub T1 T2) (ContinuousMap.id (X1 × X2))
    (Set.mapsTo_id _) F1 F2 (F1.prod F2) (ContinuousLinearEquiv.refl ℝ (F1.prod F2).V) p q
    (p + q) rfl
  have hg : ∀ w : spaceAll R k (κ.seeds en) (TopCat.of X1) × X2,
      (timesRight (A2 := A2) κ T2 F2 Z Z' ψ hψ).enumMap en (θ' w) =
        (κ.enumMap en w.1, w.2) := by
    rintro ⟨w1, y2⟩
    exact (congrArg (fun z : (X1 × X2) × ((i : Fin k) → (κ.seeds en i).obs.V) =>
      (timesRight (A2 := A2) κ T2 F2 Z Z' ψ hψ).g (z.1, κ.piEnum en z.2)) (hcol w1 y2)).trans rfl
  have hE : ρ'.trans ((timesRight (A2 := A2) κ T2 F2 Z Z' ψ hψ).obsEnum en) =
      (κ.obsEnum en).prod (ContinuousLinearEquiv.refl ℝ F2.V) := by
    refine ContinuousLinearEquiv.ext (funext fun w => ?_)
    obtain ⟨u, v⟩ := w
    exact (congrArg (fun z : (F1.V × F2.V) × ((i : Fin k) → (κ.seeds en i).obs.V) =>
      (timesRight (A2 := A2) κ T2 F2 Z Z' ψ hψ).obsEquiv (z.1, κ.piEnum en z.2)) (ho u v)).trans rfl
  have hr : TensorProduct.map
        ((timesRight (A2 := A2) κ T2 F2 Z Z' ψ hψ).relabelPair (p + q)) LinearMap.id
        (prodPre R μ hμ T1 T2 p q F1 F2 (x1 ⊗ₜ[R] x2)) =
      prodPre R μ hμ T1 T2 p q F1 F2
        (TensorProduct.map (κ.relabelPair p) LinearMap.id x1 ⊗ₜ[R] x2) :=
    relabel_prodPre_left R μ hμ κ.e T1 T2 F1 F2 p q x1 x2
  have hx := hm (TensorProduct.map (κ.relabelPair p) LinearMap.id x1) x2
  have hid := ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Enumeration.xfer_refl R (Y := Z)
    (A := A1' ⊕ₗ A2) (W := X1 × X2) (T := prodSub T1 T2) (F := F1.prod F2) (rfl : p + q = p + q)
    (Set.mapsTo_id _) (prodPre R μ hμ T1 T2 p q F1 F2
      (TensorProduct.map (κ.relabelPair p) LinearMap.id x1 ⊗ₜ[R] x2))
  replace hx := (congrArg (crossAll R Z k (fun i => inlSeed R (A2 := A2) (κ.seeds en i))
    (TopCat.of (X1 × X2)) (prodSub T1 T2) (F1.prod F2) (p + q)) hid).symm.trans hx
  have hsum : ∑ i, (κ.seeds en i).obs.dim = κ.degree :=
    Equiv.sum_comp en (fun c => (κ.seed c).obs.dim)
  have hone : (-1 : R) ^ (κ.degree * (q + F2.dim)) *
      (-1) ^ ((∑ i, (κ.seeds en i).obs.dim) * (q + F2.dim)) = 1 := by
    rw [hsum, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, TensorProduct.map_tmul, LinearMap.id_coe,
    id_eq]
  show _ = (-1 : R) ^ (κ.degree * (q + F2.dim)) •
    TensorProduct.map (pairCast R h).toLinearMap LinearMap.id
      (TensorProduct.map
        ((pairCast R ((timesRight (A2 := A2) κ T2 F2 Z Z' ψ hψ).degAll_seeds en
          (p + q))).toLinearMap ∘ₗ (timesRight (A2 := A2) κ T2 F2 Z Z' ψ hψ).pushPair en (p + q))
        (lineCast R _ _ ((timesRight (A2 := A2) κ T2 F2 Z Z' ψ hψ).obsEnum en))
        (crossAll R Z k ((timesRight (A2 := A2) κ T2 F2 Z Z' ψ hψ).seeds en)
          (TopCat.of (X1 × X2)) (prodSub T1 T2) (F1.prod F2) (p + q)
          (TensorProduct.map
            ((timesRight (A2 := A2) κ T2 F2 Z Z' ψ hψ).relabelPair (p + q)) LinearMap.id
            (prodPre R μ hμ T1 T2 p q F1 F2 (x1 ⊗ₜ[R] x2)))))
  rw [hr]
  erw [hx]
  erw [map_smul, map_smul, smul_smul, hone, one_smul]
  exact (prodPre_push_left R μ hμ μ' hμ' ψ hψ κ.φ κ.valid hc (κ.enumMap en)
    (κ.enumMap_mapsTo en) θ' hθ' ((timesRight (A2 := A2) κ T2 F2 Z Z' ψ hψ).enumMap en)
    ((timesRight (A2 := A2) κ T2 F2 Z Z' ψ hψ).enumMap_mapsTo en) hg ρ'
    ((timesRight (A2 := A2) κ T2 F2 Z Z' ψ hψ).obsEnum en) (κ.obsEnum en) hE
    (κ.degAll_seeds en p) h'
    ((timesRight (A2 := A2) κ T2 F2 Z Z' ψ hψ).degAll_seeds en (p + q)) h
    (crossAll R Y1 k (κ.seeds en) (TopCat.of X1) T1 F1 p
      (TensorProduct.map (κ.relabelPair p) LinearMap.id x1)) x2).symm

theorem faceProdRight : ∀ (R : Type) [CommRing R] {I1 I2 I2' K K' : Type} {Y1 : MFSet I1}
    {Y2 : MFSet I2} {Y2' : MFSet I2'} {Z : MFSet K} {Z' : MFSet K'} {A1 A2 A2' X1 X2 X2' : Type}
    [TopologicalSpace X1] [TopologicalSpace X2] [TopologicalSpace X2'] [LinearOrder A1]
    [LinearOrder A2] [LinearOrder A2'] (T1 : Set X1) {T2 : Set X2} {T2' : Set X2'}
    (F1 : ObsSpace) {F2 F2' : ObsSpace} {N : Type} [Fintype N]
    (κ : StepData R Y2 Y2' A2 A2' X2 X2' T2 T2' F2 F2' N)
    (μ : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Z.toFaceIndex) (hμ : μ.Valid)
    (μ' : (Y1.toFaceIndex.prod Y2'.toFaceIndex).Hom Z'.toFaceIndex) (hμ' : μ'.Valid)
    (ψ : Z.toFaceIndex.Hom Z'.toFaceIndex) (hψ : ψ.Valid),
    ψ.comp μ = μ'.comp (prodHom (FaceIndex.Hom.id Y1.toFaceIndex) κ.φ) →
    ∀ {k : ℕ} (en : Fin k ≃ N) (p q : ℕ) (h : p + q + κ.degree = p + (q + κ.degree)),
      prodPre R μ' hμ' T1 T2' p (q + κ.degree) F1 F2' ∘ₗ
          TensorProduct.map LinearMap.id (κ.canonical en q) =
        TensorProduct.map (pairCast R h).toLinearMap LinearMap.id ∘ₗ
          (timesLeft (A1 := A1) κ T1 F1 Z Z' ψ hψ).canonical en (p + q) ∘ₗ
            prodPre R μ hμ T1 T2 p q F1 F2 := by
  intro R _ I1 I2 I2' K K' Y1 Y2 Y2' Z Z' A1 A2 A2' X1 X2 X2' _ _ _ _ _ _ T1 T2 T2' F1 F2 F2' N _
    κ μ hμ μ' hμ' ψ hψ hc k en p q h
  refine TensorProduct.ext' fun x1 x2 => ?_
  obtain ⟨θ', hθ', ρ', h', hcol, ho, hm⟩ := crossAll_prodPre_right R μ hμ (A1 := A1) k
    (κ.seeds en) (TopCat.of X2) (TopCat.of (X1 × X2)) T1 T2 (prodSub T1 T2)
    (ContinuousMap.id (X1 × X2)) (Set.mapsTo_id _) F1 F2 (F1.prod F2)
    (ContinuousLinearEquiv.refl ℝ (F1.prod F2).V) p q (p + q) rfl
  have hg : ∀ w : X1 × spaceAll R k (κ.seeds en) (TopCat.of X2),
      (timesLeft (A1 := A1) κ T1 F1 Z Z' ψ hψ).enumMap en (θ' w) =
        (w.1, κ.enumMap en w.2) := by
    rintro ⟨y1, w2⟩
    exact (congrArg (fun z : (X1 × X2) × ((i : Fin k) → (κ.seeds en i).obs.V) =>
      (timesLeft (A1 := A1) κ T1 F1 Z Z' ψ hψ).g (z.1, κ.piEnum en z.2)) (hcol y1 w2)).trans rfl
  have hE : ρ'.trans ((timesLeft (A1 := A1) κ T1 F1 Z Z' ψ hψ).obsEnum en) =
      (ContinuousLinearEquiv.refl ℝ F1.V).prod (κ.obsEnum en) := by
    refine ContinuousLinearEquiv.ext (funext fun w => ?_)
    obtain ⟨u, v⟩ := w
    exact (congrArg (fun z : (F1.V × F2.V) × ((i : Fin k) → (κ.seeds en i).obs.V) =>
      (timesLeft (A1 := A1) κ T1 F1 Z Z' ψ hψ).obsEquiv (z.1, κ.piEnum en z.2)) (ho u v)).trans rfl
  have hr : TensorProduct.map
        ((timesLeft (A1 := A1) κ T1 F1 Z Z' ψ hψ).relabelPair (p + q)) LinearMap.id
        (prodPre R μ hμ T1 T2 p q F1 F2 (x1 ⊗ₜ[R] x2)) =
      prodPre R μ hμ T1 T2 p q F1 F2
        (x1 ⊗ₜ[R] TensorProduct.map (κ.relabelPair q) LinearMap.id x2) :=
    relabel_prodPre_right R μ hμ κ.e T1 T2 F1 F2 p q x1 x2
  have hx := hm x1 (TensorProduct.map (κ.relabelPair q) LinearMap.id x2)
  have hid := ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Enumeration.xfer_refl R (Y := Z)
    (A := A1 ⊕ₗ A2') (W := X1 × X2) (T := prodSub T1 T2) (F := F1.prod F2) (rfl : p + q = p + q)
    (Set.mapsTo_id _) (prodPre R μ hμ T1 T2 p q F1 F2
      (x1 ⊗ₜ[R] TensorProduct.map (κ.relabelPair q) LinearMap.id x2))
  replace hx := (congrArg (crossAll R Z k (fun i => inrSeed R (A1 := A1) (κ.seeds en i))
    (TopCat.of (X1 × X2)) (prodSub T1 T2) (F1.prod F2) (p + q)) hid).symm.trans hx
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq]
  show _ = TensorProduct.map (pairCast R h).toLinearMap LinearMap.id
      (TensorProduct.map
        ((pairCast R ((timesLeft (A1 := A1) κ T1 F1 Z Z' ψ hψ).degAll_seeds en
          (p + q))).toLinearMap ∘ₗ (timesLeft (A1 := A1) κ T1 F1 Z Z' ψ hψ).pushPair en (p + q))
        (lineCast R _ _ ((timesLeft (A1 := A1) κ T1 F1 Z Z' ψ hψ).obsEnum en))
        (crossAll R Z k ((timesLeft (A1 := A1) κ T1 F1 Z Z' ψ hψ).seeds en)
          (TopCat.of (X1 × X2)) (prodSub T1 T2) (F1.prod F2) (p + q)
          (TensorProduct.map
            ((timesLeft (A1 := A1) κ T1 F1 Z Z' ψ hψ).relabelPair (p + q)) LinearMap.id
            (prodPre R μ hμ T1 T2 p q F1 F2 (x1 ⊗ₜ[R] x2)))))
  rw [hr]
  erw [hx]
  exact (prodPre_push_right R μ hμ μ' hμ' ψ hψ κ.φ κ.valid hc (κ.enumMap en)
    (κ.enumMap_mapsTo en) θ' hθ' ((timesLeft (A1 := A1) κ T1 F1 Z Z' ψ hψ).enumMap en)
    ((timesLeft (A1 := A1) κ T1 F1 Z Z' ψ hψ).enumMap_mapsTo en) hg ρ'
    ((timesLeft (A1 := A1) κ T1 F1 Z Z' ψ hψ).obsEnum en) (κ.obsEnum en) hE
    (κ.degAll_seeds en q) h'
    ((timesLeft (A1 := A1) κ T1 F1 Z Z' ψ hψ).degAll_seeds en (p + q)) h x1
    (crossAll R Y2 k (κ.seeds en) (TopCat.of X2) T2 F2 q
      (TensorProduct.map (κ.relabelPair q) LinearMap.id x2))).symm

/-! ### A face step on one factor, then a step on the product -/

theorem matching_refl (R : Type) [CommRing R] {I I' : Type} {Y : MFSet I} {Y' : MFSet I'}
    {A A' X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {T : Set X} {T' : Set X'}
    {F F' : ObsSpace} {N : Type} [Fintype N] (κ : StepData R Y Y' A A' X X' T T' F F' N) :
    Matching R κ κ (Equiv.refl N) := by
  refine ⟨rfl, rfl, fun _ => rfl, fun x v v' h => ?_, fun x v v' h => ?_⟩
  · rw [show v' = v from funext fun c => eq_of_heq (h c)]
  · rw [show v' = v from funext fun c => eq_of_heq (h c)]

theorem canonical_pairCast (R : Type) [CommRing R] {I I' : Type} {Y : MFSet I} {Y' : MFSet I'}
    {A A' X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] [LinearOrder A] [LinearOrder A']
    {T : Set X} {T' : Set X'} {F F' : ObsSpace} {N : Type} [Fintype N]
    (κ : StepData R Y Y' A A' X X' T T' F F' N) {k : ℕ} (en : Fin k ≃ N) {m m' : ℕ} (h : m = m')
    (x : PairChain R Y A X T m ⊗[R] Line R F) :
    κ.canonical en m' (TensorProduct.map (pairCast R h).toLinearMap LinearMap.id x) =
      TensorProduct.map (pairCast R (congrArg (· + κ.degree) h)).toLinearMap LinearMap.id
        (κ.canonical en m x) := by
  subst h
  exact (congrArg (κ.canonical en m) (LinearMap.congr_fun TensorProduct.map_id x)).trans
    (LinearMap.congr_fun TensorProduct.map_id (κ.canonical en m x)).symm

theorem faceProdLeftLaw : ∀ (R : Type) [CommRing R] {I1 I1' I2 K K' J J' : Type} {Y1 : MFSet I1}
    {Y1' : MFSet I1'} {Y2 : MFSet I2} {Z : MFSet K} {Z' : MFSet K'} {W : MFSet J} {W' : MFSet J'}
    {A1 A1' A2 B B' X1 X1' X2 V V' : Type} [TopologicalSpace X1] [TopologicalSpace X1']
    [TopologicalSpace X2] [TopologicalSpace V] [TopologicalSpace V'] [LinearOrder A1]
    [LinearOrder A1'] [LinearOrder A2] [LinearOrder B] [LinearOrder B'] {T1 : Set X1}
    {T1' : Set X1'} (T2 : Set X2) {U : Set V} {U' : Set V'} {F1 F1' G G' : ObsSpace}
    (F2 : ObsSpace) {N N' P P' : Type} [Fintype N] [Fintype N'] [Fintype P] [Fintype P']
    (κf : StepData R Y1 Y1' A1 A1' X1 X1' T1 T1' F1 F1' N)
    (μ : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Z.toFaceIndex) (hμ : μ.Valid)
    (μ' : (Y1'.toFaceIndex.prod Y2.toFaceIndex).Hom Z'.toFaceIndex) (hμ' : μ'.Valid)
    (ψ : Z.toFaceIndex.Hom Z'.toFaceIndex) (hψ : ψ.Valid)
    (κp : StepData R Z W (A1 ⊕ₗ A2) B (X1 × X2) V (prodSub T1 T2) U (F1.prod F2) G P)
    (κp' : StepData R Z' W' (A1' ⊕ₗ A2) B' (X1' × X2) V' (prodSub T1' T2) U' (F1'.prod F2) G' P')
    (κf' : StepData R W W' B B' V V' U U' G G' N') (σ : N ⊕ P' ≃ P ⊕ N'),
    ψ.comp μ = μ'.comp (prodHom κf.φ (FaceIndex.Hom.id Y2.toFaceIndex)) →
    Matching R ((timesRight κf T2 F2 Z Z' ψ hψ).comp κp') (κp.comp κf') σ →
    ∀ {a b c d : ℕ} (en : Fin a ≃ N) (en' : Fin b ≃ P') (em : Fin c ≃ P) (em' : Fin d ≃ N')
      (p q : ℕ)
      (h : p + q + κp.degree + κf'.degree = p + κf.degree + q + κp'.degree),
      canonicalProd R μ' hμ' κp' en' (p + κf.degree) q ∘ₗ
          TensorProduct.map (κf.canonical en p) LinearMap.id =
        (-1 : R) ^ (κf.degree * (q + F2.dim)) •
          (TensorProduct.map (pairCast R h).toLinearMap LinearMap.id ∘ₗ
            κf'.canonical em' (p + q + κp.degree) ∘ₗ canonicalProd R μ hμ κp em p q) := by
  intro R _ I1 I1' I2 K K' J J' Y1 Y1' Y2 Z Z' W W' A1 A1' A2 B B' X1 X1' X2 V V' _ _ _ _ _ _ _ _
    _ _ T1 T1' T2 U U' F1 F1' G G' F2 N N' P P' _ _ _ _ κf μ hμ μ' hμ' ψ hψ κp κp' κf' σ hc hmat
    a b c d en en' em em' p q h
  have h0 : p + q + κf.degree = p + κf.degree + q := by omega
  have hPd : (κp.comp κf').degree = κp.degree + κf'.degree := by
    show ∑ c : P ⊕ N', ((κp.comp κf').seed c).obs.dim = _
    rw [Fintype.sum_sum_type]
    rfl
  have h1 : p + q + (κp.comp κf').degree = p + q + κf.degree + κp'.degree := by omega
  have h2 : p + q + (κp.comp κf').degree = p + q + κp.degree + κf'.degree := by omega
  have hA := faceFace R (timesRight (A2 := A2) κf T2 F2 Z Z' ψ hψ) κp' (κp.comp κf') σ hmat en en'
    (finSumFinEquiv.symm.trans (Equiv.sumCongr em em')) (p + q) h1
  have hB := faceFace R κp κf' (κp.comp κf') (Equiv.refl _) (matching_refl R (κp.comp κf')) em em'
    (finSumFinEquiv.symm.trans (Equiv.sumCongr em em')) (p + q) h2
  refine LinearMap.ext fun x => ?_
  have hx := LinearMap.congr_fun (faceProdLeft R T2 F2 κf μ hμ μ' hμ' ψ hψ hc en p q h0) x
  have hAz : κp'.canonical en' (p + q + κf.degree)
        ((timesRight (A2 := A2) κf T2 F2 Z Z' ψ hψ).canonical en (p + q)
          (prodPre R μ hμ T1 T2 p q F1 F2 x)) =
      TensorProduct.map (pairCast R h1).toLinearMap LinearMap.id
        ((κp.comp κf').canonical (finSumFinEquiv.symm.trans (Equiv.sumCongr em em')) (p + q)
          (prodPre R μ hμ T1 T2 p q F1 F2 x)) :=
    (LinearMap.congr_fun hA (prodPre R μ hμ T1 T2 p q F1 F2 x)).symm
  have hBz : κf'.canonical em' (p + q + κp.degree)
        (κp.canonical em (p + q) (prodPre R μ hμ T1 T2 p q F1 F2 x)) =
      TensorProduct.map (pairCast R h2).toLinearMap LinearMap.id
        ((κp.comp κf').canonical (finSumFinEquiv.symm.trans (Equiv.sumCongr em em')) (p + q)
          (prodPre R μ hμ T1 T2 p q F1 F2 x)) :=
    (LinearMap.congr_fun hB (prodPre R μ hμ T1 T2 p q F1 F2 x)).symm
  refine (congrArg (κp'.canonical en' (p + κf.degree + q)) hx).trans ?_
  refine (map_smul (κp'.canonical en' (p + κf.degree + q)) _ _).trans ?_
  refine congrArg (fun z => (-1 : R) ^ (κf.degree * (q + F2.dim)) • z) ?_
  refine (canonical_pairCast R κp' en' h0 _).trans ?_
  refine (congrArg (TensorProduct.map (pairCast R (congrArg (· + κp'.degree) h0)).toLinearMap
    LinearMap.id) hAz).trans ?_
  refine (ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Composite.cast_cast h1
    (congrArg (· + κp'.degree) h0) _).trans ?_
  refine Eq.symm ((congrArg (TensorProduct.map (pairCast R h).toLinearMap LinearMap.id)
    hBz).trans ?_)
  exact ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Composite.cast_cast h2 h _

theorem faceProdRightLaw : ∀ (R : Type) [CommRing R] {I1 I2 I2' K K' J J' : Type} {Y1 : MFSet I1}
    {Y2 : MFSet I2} {Y2' : MFSet I2'} {Z : MFSet K} {Z' : MFSet K'} {W : MFSet J} {W' : MFSet J'}
    {A1 A2 A2' B B' X1 X2 X2' V V' : Type} [TopologicalSpace X1] [TopologicalSpace X2]
    [TopologicalSpace X2'] [TopologicalSpace V] [TopologicalSpace V'] [LinearOrder A1]
    [LinearOrder A2] [LinearOrder A2'] [LinearOrder B] [LinearOrder B'] (T1 : Set X1)
    {T2 : Set X2} {T2' : Set X2'} {U : Set V} {U' : Set V'} (F1 : ObsSpace)
    {F2 F2' G G' : ObsSpace} {N N' P P' : Type} [Fintype N] [Fintype N'] [Fintype P]
    [Fintype P'] (κf : StepData R Y2 Y2' A2 A2' X2 X2' T2 T2' F2 F2' N)
    (μ : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Z.toFaceIndex) (hμ : μ.Valid)
    (μ' : (Y1.toFaceIndex.prod Y2'.toFaceIndex).Hom Z'.toFaceIndex) (hμ' : μ'.Valid)
    (ψ : Z.toFaceIndex.Hom Z'.toFaceIndex) (hψ : ψ.Valid)
    (κp : StepData R Z W (A1 ⊕ₗ A2) B (X1 × X2) V (prodSub T1 T2) U (F1.prod F2) G P)
    (κp' : StepData R Z' W' (A1 ⊕ₗ A2') B' (X1 × X2') V' (prodSub T1 T2') U' (F1.prod F2') G' P')
    (κf' : StepData R W W' B B' V V' U U' G G' N') (σ : N ⊕ P' ≃ P ⊕ N'),
    ψ.comp μ = μ'.comp (prodHom (FaceIndex.Hom.id Y1.toFaceIndex) κf.φ) →
    Matching R ((timesLeft κf T1 F1 Z Z' ψ hψ).comp κp') (κp.comp κf') σ →
    ∀ {a b c d : ℕ} (en : Fin a ≃ N) (en' : Fin b ≃ P') (em : Fin c ≃ P) (em' : Fin d ≃ N')
      (p q : ℕ)
      (h : p + q + κp.degree + κf'.degree = p + (q + κf.degree) + κp'.degree),
      canonicalProd R μ' hμ' κp' en' p (q + κf.degree) ∘ₗ
          TensorProduct.map LinearMap.id (κf.canonical en q) =
        TensorProduct.map (pairCast R h).toLinearMap LinearMap.id ∘ₗ
          κf'.canonical em' (p + q + κp.degree) ∘ₗ canonicalProd R μ hμ κp em p q := by
  intro R _ I1 I2 I2' K K' J J' Y1 Y2 Y2' Z Z' W W' A1 A2 A2' B B' X1 X2 X2' V V' _ _ _ _ _ _ _ _
    _ _ T1 T2 T2' U U' F1 F2 F2' G G' N N' P P' _ _ _ _ κf μ hμ μ' hμ' ψ hψ κp κp' κf' σ hc hmat
    a b c d en en' em em' p q h
  have h0 : p + q + κf.degree = p + (q + κf.degree) := by omega
  have hPd : (κp.comp κf').degree = κp.degree + κf'.degree := by
    show ∑ c : P ⊕ N', ((κp.comp κf').seed c).obs.dim = _
    rw [Fintype.sum_sum_type]
    rfl
  have h1 : p + q + (κp.comp κf').degree = p + q + κf.degree + κp'.degree := by omega
  have h2 : p + q + (κp.comp κf').degree = p + q + κp.degree + κf'.degree := by omega
  have hA := faceFace R (timesLeft (A1 := A1) κf T1 F1 Z Z' ψ hψ) κp' (κp.comp κf') σ hmat en en'
    (finSumFinEquiv.symm.trans (Equiv.sumCongr em em')) (p + q) h1
  have hB := faceFace R κp κf' (κp.comp κf') (Equiv.refl _) (matching_refl R (κp.comp κf')) em em'
    (finSumFinEquiv.symm.trans (Equiv.sumCongr em em')) (p + q) h2
  refine LinearMap.ext fun x => ?_
  have hx := LinearMap.congr_fun (faceProdRight R T1 F1 κf μ hμ μ' hμ' ψ hψ hc en p q h0) x
  have hAz : κp'.canonical en' (p + q + κf.degree)
        ((timesLeft (A1 := A1) κf T1 F1 Z Z' ψ hψ).canonical en (p + q)
          (prodPre R μ hμ T1 T2 p q F1 F2 x)) =
      TensorProduct.map (pairCast R h1).toLinearMap LinearMap.id
        ((κp.comp κf').canonical (finSumFinEquiv.symm.trans (Equiv.sumCongr em em')) (p + q)
          (prodPre R μ hμ T1 T2 p q F1 F2 x)) :=
    (LinearMap.congr_fun hA (prodPre R μ hμ T1 T2 p q F1 F2 x)).symm
  have hBz : κf'.canonical em' (p + q + κp.degree)
        (κp.canonical em (p + q) (prodPre R μ hμ T1 T2 p q F1 F2 x)) =
      TensorProduct.map (pairCast R h2).toLinearMap LinearMap.id
        ((κp.comp κf').canonical (finSumFinEquiv.symm.trans (Equiv.sumCongr em em')) (p + q)
          (prodPre R μ hμ T1 T2 p q F1 F2 x)) :=
    (LinearMap.congr_fun hB (prodPre R μ hμ T1 T2 p q F1 F2 x)).symm
  refine (congrArg (κp'.canonical en' (p + (q + κf.degree))) hx).trans ?_
  refine (canonical_pairCast R κp' en' h0 _).trans ?_
  refine (congrArg (TensorProduct.map (pairCast R (congrArg (· + κp'.degree) h0)).toLinearMap
    LinearMap.id) hAz).trans ?_
  refine (ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Composite.cast_cast h1
    (congrArg (· + κp'.degree) h0) _).trans ?_
  refine Eq.symm ((congrArg (TensorProduct.map (pairCast R h).toLinearMap LinearMap.id)
    hBz).trans ?_)
  exact ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Composite.cast_cast h2 h _

end ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace

end
