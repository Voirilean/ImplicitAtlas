import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Homotopy.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

/-- §5.3 相对 Čech 上同调的同伦不变性（局部常值定向系数） -/
theorem verify_XT3_STEENROD_SMOOTH_EULER_HOMOTOPY :
  ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] (r : ℕ) (E : B → Type)
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E],
    ∀ (X : Type) [TopologicalSpace X] [MetrizableSpace X] (g : C(X, B)) (A : Opens X)
      (A' : Opens (X × ℝ)) (hA : ∀ x ∈ A, ∀ t ∈ Set.Icc (0 : ℝ) 1, (x, t) ∈ A') (p : ℕ)
      (τ : RelCechH (orientationAlong R r (E := E) (g.comp (⟨Prod.fst, continuous_fst⟩ : C(X × ℝ, X)))) A' p),
      relPull (⟨fun x => (x, (0 : ℝ)), continuous_id.prod_mk continuous_const⟩ : C(X, X × ℝ))
        (A := A) (A' := A') (F := orientationAlong R r (E := E) g)
        (G := orientationAlong R r (E := E) (g.comp (⟨Prod.fst, continuous_fst⟩ : C(X × ℝ, X))))
        (fun x hx => hA x hx 0 ⟨le_rfl, zero_le_one⟩)
        (orientationPull R r (E := E) (g.comp (⟨Prod.fst, continuous_fst⟩ : C(X × ℝ, X)))
          (⟨fun x => (x, (0 : ℝ)), continuous_id.prod_mk continuous_const⟩ : C(X, X × ℝ))) p τ =
      relPull (⟨fun x => (x, (1 : ℝ)), continuous_id.prod_mk continuous_const⟩ : C(X, X × ℝ))
        (A := A) (A' := A') (F := orientationAlong R r (E := E) g)
        (G := orientationAlong R r (E := E) (g.comp (⟨Prod.fst, continuous_fst⟩ : C(X × ℝ, X))))
        (fun x hx => hA x hx 1 ⟨zero_le_one, le_rfl⟩)
        (orientationPull R r (E := E) (g.comp (⟨Prod.fst, continuous_fst⟩ : C(X × ℝ, X)))
          (⟨fun x => (x, (1 : ℝ)), continuous_id.prod_mk continuous_const⟩ : C(X, X × ℝ))) p τ :=
  @ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Homotopy.proved
