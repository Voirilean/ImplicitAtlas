import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace.Basic

open CategoryTheory Set
open scoped TensorProduct
open Classical
open ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

theorem verify_EQ_MF_STEP_LAW_FACE_matching :
    ∀ (R : Type) [CommRing R] {I I' : Type} {Y : MFSet I} {Y' : MFSet I'} {A A' X X' : Type}
      [TopologicalSpace X] [TopologicalSpace X'] {T : Set X} {T' : Set X'} {F F' : ObsSpace}
      {N N' : Type} [Fintype N] [Fintype N'] (κ : StepData R Y Y' A A' X X' T T' F F' N)
      (κ' : StepData R Y Y' A A' X X' T T' F F' N') (σ : N ≃ N'),
      Matching R κ κ' σ ↔ (κ'.φ = κ.φ ∧ κ'.e = κ.e ∧ (∀ c, κ'.seed (σ c) = κ.seed c) ∧
        (∀ (x : X) (v : (c : N) → (κ.seed c).obs.V) (v' : (c : N') → (κ'.seed c).obs.V),
          (∀ c, HEq (v' (σ c)) (v c)) → κ'.g (x, v') = κ.g (x, v)) ∧
        (∀ (x : F.V) (v : (c : N) → (κ.seed c).obs.V) (v' : (c : N') → (κ'.seed c).obs.V),
          (∀ c, HEq (v' (σ c)) (v c)) → κ'.obsEquiv (x, v') = κ.obsEquiv (x, v))) := by
  intros
  exact Iff.rfl

theorem verify_EQ_MF_STEP_LAW_FACE_timesRight :
    ∀ (R : Type) [CommRing R] {I1 I1' K K' : Type} {Y1 : MFSet I1} {Y1' : MFSet I1'}
      {A1 A1' A2 X1 X1' X2 : Type} [TopologicalSpace X1] [TopologicalSpace X1']
      [TopologicalSpace X2] {T1 : Set X1} {T1' : Set X1'} {F1 F1' : ObsSpace} {N : Type}
      [Fintype N] (κ : StepData R Y1 Y1' A1 A1' X1 X1' T1 T1' F1 F1' N) (T2 : Set X2)
      (F2 : ObsSpace) (Z : MFSet K) (Z' : MFSet K') (ψ : Z.toFaceIndex.Hom Z'.toFaceIndex)
      (hψ : ψ.Valid),
      (timesRight (A2 := A2) κ T2 F2 Z Z' ψ hψ).φ = ψ ∧
      (∀ a, (timesRight (A2 := A2) κ T2 F2 Z Z' ψ hψ).e a =
        toLex (Sum.map κ.e id (ofLex a))) ∧
      (∀ c, (timesRight (A2 := A2) κ T2 F2 Z Z' ψ hψ).seed c =
        ⟨toLex (Sum.inl (κ.seed c).idx), (κ.seed c).obs, (κ.seed c).val⟩) ∧
      (∀ x1 x2 v, (timesRight (A2 := A2) κ T2 F2 Z Z' ψ hψ).g ((x1, x2), v) =
        (κ.g (x1, v), x2)) ∧
      (∀ a b v, (timesRight (A2 := A2) κ T2 F2 Z Z' ψ hψ).obsEquiv ((a, b), v) =
        (κ.obsEquiv (a, v), b)) := by
  intros
  exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem verify_EQ_MF_STEP_LAW_FACE_timesLeft :
    ∀ (R : Type) [CommRing R] {I2 I2' K K' : Type} {Y2 : MFSet I2} {Y2' : MFSet I2'}
      {A1 A2 A2' X1 X2 X2' : Type} [TopologicalSpace X1] [TopologicalSpace X2]
      [TopologicalSpace X2'] {T2 : Set X2} {T2' : Set X2'} {F2 F2' : ObsSpace} {N : Type}
      [Fintype N] (κ : StepData R Y2 Y2' A2 A2' X2 X2' T2 T2' F2 F2' N) (T1 : Set X1)
      (F1 : ObsSpace) (Z : MFSet K) (Z' : MFSet K') (ψ : Z.toFaceIndex.Hom Z'.toFaceIndex)
      (hψ : ψ.Valid),
      (timesLeft (A1 := A1) κ T1 F1 Z Z' ψ hψ).φ = ψ ∧
      (∀ a, (timesLeft (A1 := A1) κ T1 F1 Z Z' ψ hψ).e a =
        toLex (Sum.map id κ.e (ofLex a))) ∧
      (∀ c, (timesLeft (A1 := A1) κ T1 F1 Z Z' ψ hψ).seed c =
        ⟨toLex (Sum.inr (κ.seed c).idx), (κ.seed c).obs, (κ.seed c).val⟩) ∧
      (∀ x1 x2 v, (timesLeft (A1 := A1) κ T1 F1 Z Z' ψ hψ).g ((x1, x2), v) =
        (x1, κ.g (x2, v))) ∧
      (∀ a b v, (timesLeft (A1 := A1) κ T1 F1 Z Z' ψ hψ).obsEquiv ((a, b), v) =
        (a, κ.obsEquiv (b, v))) := by
  intros
  exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem verify_EQ_MF_STEP_LAW_FACE_reindex :
  ∀ (R : Type) [CommRing R] {I I' : Type} {Y : MFSet I} {Y' : MFSet I'} {A A' X X' : Type}
    [TopologicalSpace X] [TopologicalSpace X'] [LinearOrder A] [LinearOrder A'] {T : Set X}
    {T' : Set X'} {F F' : ObsSpace} {N N' : Type} [Fintype N] [Fintype N']
    (κ : StepData R Y Y' A A' X X' T T' F F' N)
    (κ' : StepData R Y Y' A A' X X' T T' F F' N') (σ : N ≃ N'), Matching R κ κ' σ →
    ∀ {k k' : ℕ} (en : Fin k ≃ N) (en' : Fin k' ≃ N') (n : ℕ)
      (h : n + κ.degree = n + κ'.degree),
      TensorProduct.map (pairCast R h).toLinearMap LinearMap.id ∘ₗ κ.canonical en n =
        κ'.canonical en' n :=
  ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace.reindex

theorem verify_EQ_MF_STEP_LAW_FACE_faceFace :
  ∀ (R : Type) [CommRing R] {I I' I'' : Type} {Y : MFSet I} {Y' : MFSet I'} {Y'' : MFSet I''}
    {A A' A'' X X' X'' : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X'']
    [LinearOrder A] [LinearOrder A'] [LinearOrder A''] {T : Set X} {T' : Set X'} {T'' : Set X''}
    {F F' F'' : ObsSpace} {N1 N2 N : Type} [Fintype N1] [Fintype N2] [Fintype N]
    (κ1 : StepData R Y Y' A A' X X' T T' F F' N1)
    (κ2 : StepData R Y' Y'' A' A'' X' X'' T' T'' F' F'' N2)
    (κ : StepData R Y Y'' A A'' X X'' T T'' F F'' N) (σ : N1 ⊕ N2 ≃ N),
    Matching R (κ1.comp κ2) κ σ →
    ∀ {k1 k2 k : ℕ} (en1 : Fin k1 ≃ N1) (en2 : Fin k2 ≃ N2) (en : Fin k ≃ N) (n : ℕ)
      (h : n + κ.degree = n + κ1.degree + κ2.degree),
      TensorProduct.map (pairCast R h).toLinearMap LinearMap.id ∘ₗ κ.canonical en n =
        κ2.canonical en2 (n + κ1.degree) ∘ₗ κ1.canonical en1 n :=
  ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace.faceFace

theorem verify_EQ_MF_STEP_LAW_FACE_faceProdLeft :
  ∀ (R : Type) [CommRing R] {I1 I1' I2 K K' : Type} {Y1 : MFSet I1} {Y1' : MFSet I1'}
    {Y2 : MFSet I2} {Z : MFSet K} {Z' : MFSet K'} {A1 A1' A2 X1 X1' X2 : Type}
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
              prodPre R μ hμ T1 T2 p q F1 F2) :=
  ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace.faceProdLeft

theorem verify_EQ_MF_STEP_LAW_FACE_faceProdRight :
  ∀ (R : Type) [CommRing R] {I1 I2 I2' K K' : Type} {Y1 : MFSet I1} {Y2 : MFSet I2}
    {Y2' : MFSet I2'} {Z : MFSet K} {Z' : MFSet K'} {A1 A2 A2' X1 X2 X2' : Type}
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
            prodPre R μ hμ T1 T2 p q F1 F2 :=
  ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace.faceProdRight

theorem verify_EQ_MF_STEP_LAW_FACE_faceProdLeftLaw :
  ∀ (R : Type) [CommRing R] {I1 I1' I2 K K' J J' : Type} {Y1 : MFSet I1} {Y1' : MFSet I1'}
    {Y2 : MFSet I2} {Z : MFSet K} {Z' : MFSet K'} {W : MFSet J} {W' : MFSet J'}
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
            κf'.canonical em' (p + q + κp.degree) ∘ₗ canonicalProd R μ hμ κp em p q) :=
  ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace.faceProdLeftLaw

theorem verify_EQ_MF_STEP_LAW_FACE_faceProdRightLaw :
  ∀ (R : Type) [CommRing R] {I1 I2 I2' K K' J J' : Type} {Y1 : MFSet I1} {Y2 : MFSet I2}
    {Y2' : MFSet I2'} {Z : MFSet K} {Z' : MFSet K'} {W : MFSet J} {W' : MFSet J'}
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
          κf'.canonical em' (p + q + κp.degree) ∘ₗ canonicalProd R μ hμ κp em p q :=
  ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace.faceProdRightLaw
