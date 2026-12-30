import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace.Second

/-!
Exchanging all the crossings on one factor with the external product (Pardon §6.2, §7.3), by
induction on the number of seeds.
-/

open CategoryTheory Set
open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace

open Classical
open ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Enumeration (xfer assocE)

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R] {I1 I2 K : Type} {Y1 : MFSet I1} {Y2 : MFSet I2} {Z : MFSet K}
  {A1 A2 X1 X2 : Type} [TopologicalSpace X1] [TopologicalSpace X2]
  [LinearOrder A1] [LinearOrder A2]
  (μ : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Z.toFaceIndex) (hμ : μ.Valid)

/-- A seed on the first factor, seen on the sum of the chain index sets. -/
abbrev inlSeed (s : Seed R A1) : Seed R (A1 ⊕ₗ A2) :=
  ⟨toLex (Sum.inl s.idx), s.obs, s.val⟩

/-- A seed on the second factor, seen on the sum of the chain index sets. -/
abbrev inrSeed (s : Seed R A2) : Seed R (A1 ⊕ₗ A2) :=
  ⟨toLex (Sum.inr s.idx), s.obs, s.val⟩

theorem crossAll_prodPre : ∀ (k : ℕ) (s : Fin k → Seed R A1) (W1 W : TopCat.{0}) (T1 : Set W1)
    (T2 : Set X2) (T : Set W) (θ : C(W1 × X2, W)) (hθ : MapsTo θ (prodSub T1 T2) T)
    (F1 F2 G : ObsSpace) (ρ : (F1.prod F2).V ≃L[ℝ] G.V) (p q n : ℕ) (h : p + q = n),
    ∃ (θ' : C(spaceAll R k s W1 × X2, spaceAll R k (fun i => inlSeed R (A2 := A2) (s i)) W))
      (hθ' : MapsTo θ' (prodSub (subAll R k s W1 T1) T2)
        (subAll R k (fun i => inlSeed R (A2 := A2) (s i)) W T))
      (ρ' : ((obsAll R k s F1).prod F2).V ≃L[ℝ]
        (obsAll R k (fun i => inlSeed R (A2 := A2) (s i)) G).V)
      (h' : degAll R k s p + q = degAll R k (fun i => inlSeed R (A2 := A2) (s i)) n),
      (∀ w1 x2, collect R k (fun i => inlSeed R (A2 := A2) (s i)) W (θ' (w1, x2)) =
        (θ ((collect R k s W1 w1).1, x2), (collect R k s W1 w1).2)) ∧
      (∀ u v, obsCollect R k (fun i => inlSeed R (A2 := A2) (s i)) G (ρ' (u, v)) =
        (ρ ((obsCollect R k s F1 u).1, v), (obsCollect R k s F1 u).2)) ∧
      ∀ (x1 : PairChain R Y1 A1 W1 T1 p ⊗[R] Line R F1)
        (x2 : PairChain R Y2 A2 X2 T2 q ⊗[R] Line R F2),
        crossAll R Z k (fun i => inlSeed R (A2 := A2) (s i)) W T G n
            (xfer R h θ hθ ρ (prodPre R μ hμ T1 T2 p q F1 F2 (x1 ⊗ₜ[R] x2))) =
          (-1 : R) ^ ((∑ i, (s i).obs.dim) * (q + F2.dim)) •
            xfer R h' θ' hθ' ρ' (prodPre R μ hμ (subAll R k s W1 T1) T2 (degAll R k s p) q
              (obsAll R k s F1) F2 (crossAll R Y1 k s W1 T1 F1 p x1 ⊗ₜ[R] x2))
  | 0, s, W1, W, T1, T2, T, θ, hθ, F1, F2, G, ρ, p, q, n, h => by
    refine ⟨θ, hθ, ρ, h, fun _ _ => rfl, fun _ _ => rfl, fun x1 x2 => ?_⟩
    rw [Fin.sum_univ_zero, zero_mul, pow_zero, one_smul]
    rfl
  | k + 1, s, W1, W, T1, T2, T, θ, hθ, F1, F2, G, ρ, p, q, n, h => by
    obtain ⟨θ', hθ', ρ', h', hc, ho, hm⟩ := crossAll_prodPre k (Fin.tail s)
      (TopCat.of (W1 × (s 0).obs.V)) (TopCat.of (W × (s 0).obs.V)) (crossSub T1 (s 0).obs) T2
      (crossSub T (s 0).obs) (liftMap θ (s 0).obs) (mapsTo_liftMap T1 T2 T θ hθ (s 0).obs)
      (F1.prod (s 0).obs) F2 (G.prod (s 0).obs)
      ((swapRight F1.V (s 0).obs.V F2.V).trans
        (ρ.prod (ContinuousLinearEquiv.refl ℝ (s 0).obs.V)))
      (p + (s 0).obs.dim) q (n + (s 0).obs.dim) (by omega)
    refine ⟨θ', hθ', ρ', h', fun w1 x2 => ?_, fun u v => ?_, fun x1 x2 => ?_⟩
    · exact (congrArg (fun z => (z.1.1,
        (Fin.cons (α := fun i => (s i).obs.V) z.1.2 z.2 : (i : Fin (k + 1)) → (s i).obs.V)))
        (hc w1 x2)).trans rfl
    · exact (congrArg (consEquiv R (fun i => inlSeed R (A2 := A2) (s i)) G) (ho u v)).trans rfl
    · have hstep := step_xfer_prodPre R μ hμ (Z := Z) (s 0).idx (s 0).obs T1 T2 T θ hθ F1 F2 G ρ
        p q n h (by omega) (s 0).val x1 x2
      refine (congrArg (crossAll R Z k (Fin.tail fun i => inlSeed R (A2 := A2) (s i))
        (TopCat.of (W × (s 0).obs.V)) (crossSub T (s 0).obs) (G.prod (s 0).obs)
        (n + (s 0).obs.dim)) hstep).trans ?_
      rw [map_smul]
      refine (congrArg (fun z => (-1 : R) ^ ((s 0).obs.dim * (q + F2.dim)) • z)
        (hm (step R (Y := Y1) (s 0).idx (s 0).obs T1 p F1 (s 0).val x1) x2)).trans ?_
      rw [smul_smul, ← pow_add, Fin.sum_univ_succ, add_mul]
      rfl

theorem crossAll_prodPre_right : ∀ (k : ℕ) (s : Fin k → Seed R A2) (W2 W : TopCat.{0})
    (T1 : Set X1) (T2 : Set W2) (T : Set W) (θ : C(X1 × W2, W))
    (hθ : MapsTo θ (prodSub T1 T2) T)
    (F1 F2 G : ObsSpace) (ρ : (F1.prod F2).V ≃L[ℝ] G.V) (p q n : ℕ) (h : p + q = n),
    ∃ (θ' : C(X1 × spaceAll R k s W2, spaceAll R k (fun i => inrSeed R (A1 := A1) (s i)) W))
      (hθ' : MapsTo θ' (prodSub T1 (subAll R k s W2 T2))
        (subAll R k (fun i => inrSeed R (A1 := A1) (s i)) W T))
      (ρ' : (F1.prod (obsAll R k s F2)).V ≃L[ℝ]
        (obsAll R k (fun i => inrSeed R (A1 := A1) (s i)) G).V)
      (h' : p + degAll R k s q = degAll R k (fun i => inrSeed R (A1 := A1) (s i)) n),
      (∀ x1 w2, collect R k (fun i => inrSeed R (A1 := A1) (s i)) W (θ' (x1, w2)) =
        (θ (x1, (collect R k s W2 w2).1), (collect R k s W2 w2).2)) ∧
      (∀ u v, obsCollect R k (fun i => inrSeed R (A1 := A1) (s i)) G (ρ' (u, v)) =
        (ρ (u, (obsCollect R k s F2 v).1), (obsCollect R k s F2 v).2)) ∧
      ∀ (x1 : PairChain R Y1 A1 X1 T1 p ⊗[R] Line R F1)
        (x2 : PairChain R Y2 A2 W2 T2 q ⊗[R] Line R F2),
        crossAll R Z k (fun i => inrSeed R (A1 := A1) (s i)) W T G n
            (xfer R h θ hθ ρ (prodPre R μ hμ T1 T2 p q F1 F2 (x1 ⊗ₜ[R] x2))) =
          xfer R h' θ' hθ' ρ' (prodPre R μ hμ T1 (subAll R k s W2 T2) p (degAll R k s q)
              F1 (obsAll R k s F2) (x1 ⊗ₜ[R] crossAll R Y2 k s W2 T2 F2 q x2))
  | 0, s, W2, W, T1, T2, T, θ, hθ, F1, F2, G, ρ, p, q, n, h =>
    ⟨θ, hθ, ρ, h, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | k + 1, s, W2, W, T1, T2, T, θ, hθ, F1, F2, G, ρ, p, q, n, h => by
    obtain ⟨θ', hθ', ρ', h', hc, ho, hm⟩ := crossAll_prodPre_right k (Fin.tail s)
      (TopCat.of (W2 × (s 0).obs.V)) (TopCat.of (W × (s 0).obs.V)) T1 (crossSub T2 (s 0).obs)
      (crossSub T (s 0).obs) (liftMapR θ (s 0).obs) (mapsTo_liftMapR T1 T2 T θ hθ (s 0).obs)
      F1 (F2.prod (s 0).obs) (G.prod (s 0).obs)
      ((assocE F1.V F2.V (s 0).obs.V).trans
        (ρ.prod (ContinuousLinearEquiv.refl ℝ (s 0).obs.V)))
      p (q + (s 0).obs.dim) (n + (s 0).obs.dim) (by omega)
    refine ⟨θ', hθ', ρ', h', fun x1 w2 => ?_, fun u v => ?_, fun x1 x2 => ?_⟩
    · exact (congrArg (fun z => (z.1.1,
        (Fin.cons (α := fun i => (s i).obs.V) z.1.2 z.2 : (i : Fin (k + 1)) → (s i).obs.V)))
        (hc x1 w2)).trans rfl
    · exact (congrArg (consEquiv R (fun i => inrSeed R (A1 := A1) (s i)) G) (ho u v)).trans rfl
    · have hstep := step_xfer_prodPre_right R μ hμ (Z := Z) (s 0).idx (s 0).obs T1 T2 T θ hθ
        F1 F2 G ρ p q n h (by omega) (s 0).val x1 x2
      refine (congrArg (crossAll R Z k (Fin.tail fun i => inrSeed R (A1 := A1) (s i))
        (TopCat.of (W × (s 0).obs.V)) (crossSub T (s 0).obs) (G.prod (s 0).obs)
        (n + (s 0).obs.dim)) hstep).trans ?_
      exact hm x1 (step R (Y := Y2) (s 0).idx (s 0).obs T2 q F2 (s 0).val x2)

end ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace

end
