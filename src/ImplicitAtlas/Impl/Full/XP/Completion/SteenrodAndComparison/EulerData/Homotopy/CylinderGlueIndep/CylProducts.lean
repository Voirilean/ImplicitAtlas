import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep.Product

/-! Compatible local product structures of the cylinder equation over `I ⊆ J`. -/

noncomputable section
open CategoryTheory TopologicalSpace Bundle Set Filter
open scoped Manifold ContDiff Topology TensorProduct

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Glue
  (resO nrmO glueO resO_glueO nrmO_glueO glueO_res_nrm)

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} [DecidableEq ι]
  (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))

attribute [local irreducible] cylEq cylChart

/-- The cylinder equation on the parameters extended by zero. -/
theorem cylEq_glueO (I J : Finset ι) (h : I ⊆ J) (x : B × Set.Icc (0 : ℝ) 1)
    (u : VFC.Rn n × VFC.Rn 1) (a : Obs (famDim φ) I) :
    cylEq S φ J x (u, glueO I J (a, 0)) = cylEq S φ I x (u, a) := by
  unfold cylEq
  dsimp only
  rw [famEq_glueO S φ h]

/-- A local product structure at the regular points over `x`. -/
abbrev LocProd (H : Finset ι) (x : B × Set.Icc (0 : ℝ) 1)
    (M : Opens (VFC.Rn r × ↥(famRegular S φ H)))
    (ψ : C(M, (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) H)) : Prop :=
  Topology.IsOpenEmbedding ψ ∧ (∀ w : M, w.val.1 = 0 → ψ w = w.val.2.val.val) ∧
    (∀ w : M, (ψ w).1.1 ∈ (trivializationAt (VFC.Rn r) E x.1).baseSet ∧
      (ψ w).1 ∈ (cylChart (n := n) x).source) ∧
    (∀ w : M, cylEq S φ H x (cylChart (n := n) x (ψ w).1, (ψ w).2) = w.val.1)

set_option maxHeartbeats 3000000 in
/-- The product structure over `J` cut out of the straightening. -/
theorem cyl_product_J (I J : Finset ι) (h : I ⊆ J) (x : B × Set.Icc (0 : ℝ) 1)
    (ht0 : 0 < (x.2 : ℝ)) (ht1 : (x.2 : ℝ) < 1) (z : ↥(famRegular S φ J))
    (zv : z.val.val = (x, 0)) (hoJ : IsOpen (famRegular S φ J)) {m : ℕ}
    (Q : ((VFC.Rn n × VFC.Rn 1) × Obs (famDim φ) I) →L[ℝ] VFC.Rn m)
    (T : PartialHomeomorph
      ((VFC.Rn n × VFC.Rn 1) × (Obs (famDim φ) I × Obs (famDim φ) (J \ I)))
      (VFC.Rn r × (VFC.Rn m × Obs (famDim φ) (J \ I))))
    (hdomT : ∀ p ∈ T.source, (p.1, glueO I J p.2) ∈ cylDom (E := E) φ J x)
    (hTf : ∀ p, T p = (cylEq S φ J x (p.1, glueO I J p.2), (Q (p.1, p.2.1), p.2.2)))
    (h0T : ((0 : VFC.Rn n × VFC.Rn 1), (0 : Obs (famDim φ) I × Obs (famDim φ) (J \ I)))
      ∈ T.source)
    (jJ : Obs (famDim φ) J →L[ℝ] Obs (famDim φ) I × Obs (famDim φ) (J \ I))
    (hjJ : ∀ a, jJ a = (resO h a, nrmO I J a)) :
    ∃ (M : Opens (VFC.Rn r × ↥(famRegular S φ J))) (_ : ((0 : VFC.Rn r), z) ∈ M)
      (ψ : C(M, (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) J)), Topology.IsOpenEmbedding ψ ∧
      (∀ w : M, w.val.1 = 0 → ψ w = w.val.2.val.val) ∧
      (∀ w : M, (ψ w).1.1 ∈ (trivializationAt (VFC.Rn r) E x.1).baseSet ∧
        (ψ w).1 ∈ (cylChart (n := n) x).source) ∧
      (∀ w : M, cylEq S φ J x (cylChart (n := n) x (ψ w).1, (ψ w).2) = w.val.1) ∧
      (∀ w : M, w.val.2.val.val.1 ∈ (cylChart (n := n) x).source ∧
        (cylChart (n := n) x w.val.2.val.val.1, jJ w.val.2.val.val.2) ∈ T.source ∧
        (cylChart (n := n) x (ψ w).1, jJ (ψ w).2) ∈ T.source ∧
        T (cylChart (n := n) x (ψ w).1, jJ (ψ w).2) =
          (w.val.1, (T (cylChart (n := n) x w.val.2.val.val.1, jJ w.val.2.val.val.2)).2)) := by
  have hjg : ∀ v, jJ (glueO I J v) = v := fun v => by
    rw [hjJ]
    exact Prod.ext (resO_glueO h v) (nrmO_glueO I J v)
  have hgj : ∀ a, glueO I J (jJ a) = a := fun a => by
    rw [hjJ]
    exact glueO_res_nrm h a
  have hdom : ∀ p ∈ T.source, p.1 ∈ (cylChart (n := n) x).target ∧
      ((cylChart (n := n) x).symm p.1).1 ∈ (trivializationAt (VFC.Rn r) E x.1).baseSet ∧
      ∀ a ∈ J, (cylChart (n := n) x).symm p.1 ∈ (φ a).V := by
    intro p hp
    exact ⟨(hdomT p hp).1, (hdomT p hp).2.1, (hdomT p hp).2.2⟩
  have hT : ∀ u a, (u, jJ a) ∈ T.source → (T (u, jJ a)).1 = cylEq S φ J x (u, a) := by
    intro u a _
    rw [hTf]
    exact congrArg (fun b => cylEq S φ J x (u, b)) (hgj a)
  have hsat : ∀ q ∈ T.source, ∀ t ∈ T.source, (T t).2 = (T q).2 → jJ (glueO I J q.2) = q.2 →
      jJ (glueO I J t.2) = t.2 := fun _ _ t _ _ _ => hjg t.2
  exact product_of_straightening (P := Obs (famDim φ) I × Obs (famDim φ) (J \ I))
    (N := VFC.Rn m × Obs (famDim φ) (J \ I)) S φ x J T jJ (glueO I J) hgj hdom hT hsat hoJ z zv
    ht0 ht1 h0T

set_option maxHeartbeats 3000000 in
/-- The product structure over `I` cut out of the straightening. -/
theorem cyl_product_I (I J : Finset ι) (h : I ⊆ J) (x : B × Set.Icc (0 : ℝ) 1)
    (ht0 : 0 < (x.2 : ℝ)) (ht1 : (x.2 : ℝ) < 1) (y : ↥(famRegular S φ I))
    (yv : y.val.val = (x, 0)) (hoI : IsOpen (famRegular S φ I)) {m : ℕ}
    (Q : ((VFC.Rn n × VFC.Rn 1) × Obs (famDim φ) I) →L[ℝ] VFC.Rn m)
    (T : PartialHomeomorph
      ((VFC.Rn n × VFC.Rn 1) × (Obs (famDim φ) I × Obs (famDim φ) (J \ I)))
      (VFC.Rn r × (VFC.Rn m × Obs (famDim φ) (J \ I))))
    (hdomT : ∀ p ∈ T.source, (p.1, glueO I J p.2) ∈ cylDom (E := E) φ J x)
    (hTf : ∀ p, T p = (cylEq S φ J x (p.1, glueO I J p.2), (Q (p.1, p.2.1), p.2.2)))
    (h0T : ((0 : VFC.Rn n × VFC.Rn 1), (0 : Obs (famDim φ) I × Obs (famDim φ) (J \ I)))
      ∈ T.source)
    (jI : Obs (famDim φ) I →L[ℝ] Obs (famDim φ) I × Obs (famDim φ) (J \ I))
    (hjI : ∀ a, jI a = (a, 0)) :
    ∃ (M : Opens (VFC.Rn r × ↥(famRegular S φ I))) (_ : ((0 : VFC.Rn r), y) ∈ M)
      (ψ : C(M, (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) I)), Topology.IsOpenEmbedding ψ ∧
      (∀ w : M, w.val.1 = 0 → ψ w = w.val.2.val.val) ∧
      (∀ w : M, (ψ w).1.1 ∈ (trivializationAt (VFC.Rn r) E x.1).baseSet ∧
        (ψ w).1 ∈ (cylChart (n := n) x).source) ∧
      (∀ w : M, cylEq S φ I x (cylChart (n := n) x (ψ w).1, (ψ w).2) = w.val.1) ∧
      (∀ w : M, w.val.2.val.val.1 ∈ (cylChart (n := n) x).source ∧
        (cylChart (n := n) x w.val.2.val.val.1, jI w.val.2.val.val.2) ∈ T.source ∧
        (cylChart (n := n) x (ψ w).1, jI (ψ w).2) ∈ T.source ∧
        T (cylChart (n := n) x (ψ w).1, jI (ψ w).2) =
          (w.val.1, (T (cylChart (n := n) x w.val.2.val.val.1, jI w.val.2.val.val.2)).2)) := by
  have hpj : ∀ a, ContinuousLinearMap.fst ℝ (Obs (famDim φ) I) (Obs (famDim φ) (J \ I)) (jI a)
      = a := fun a => by
    rw [hjI]
    rfl
  have hdom : ∀ p ∈ T.source, p.1 ∈ (cylChart (n := n) x).target ∧
      ((cylChart (n := n) x).symm p.1).1 ∈ (trivializationAt (VFC.Rn r) E x.1).baseSet ∧
      ∀ a ∈ I, (cylChart (n := n) x).symm p.1 ∈ (φ a).V := by
    intro p hp
    exact ⟨(hdomT p hp).1, (hdomT p hp).2.1, fun a ha => (hdomT p hp).2.2 a (h ha)⟩
  have hT : ∀ u a, (u, jI a) ∈ T.source → (T (u, jI a)).1 = cylEq S φ I x (u, a) := by
    intro u a _
    rw [hTf, hjI]
    exact cylEq_glueO S φ I J h x u a
  have hsat : ∀ q ∈ T.source, ∀ t ∈ T.source, (T t).2 = (T q).2 →
      jI (ContinuousLinearMap.fst ℝ (Obs (famDim φ) I) (Obs (famDim φ) (J \ I)) q.2) = q.2 →
      jI (ContinuousLinearMap.fst ℝ (Obs (famDim φ) I) (Obs (famDim φ) (J \ I)) t.2) = t.2 := by
    intro q _ t _ ht hq
    rw [hjI] at hq ⊢
    have h1 : q.2.2 = 0 := (congrArg Prod.snd hq).symm
    rw [hTf, hTf] at ht
    have h2 : t.2.2 = q.2.2 := (Prod.ext_iff.1 ht).2
    exact Prod.ext rfl (h2.trans h1).symm
  exact product_of_straightening (P := Obs (famDim φ) I × Obs (famDim φ) (J \ I))
    (N := VFC.Rn m × Obs (famDim φ) (J \ I)) S φ x I T jI
    (ContinuousLinearMap.fst ℝ (Obs (famDim φ) I) (Obs (famDim φ) (J \ I))) hpj hdom hT hsat
    hoI y yv ht0 ht1 h0T

set_option maxHeartbeats 3000000 in
/-- Compatible local product structures over `I ⊆ J` at the regular points `y`, `z`. -/
structure CylData (I J : Finset ι) (h : I ⊆ J) (x : B × Set.Icc (0 : ℝ) 1)
    (y : ↥(famRegular S φ I)) (z : ↥(famRegular S φ J)) where
  MI : Opens (VFC.Rn r × ↥(famRegular S φ I))
  memI : ((0 : VFC.Rn r), y) ∈ MI
  ψI : C(MI, (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) I)
  MJ : Opens (VFC.Rn r × ↥(famRegular S φ J))
  memJ : ((0 : VFC.Rn r), z) ∈ MJ
  ψJ : C(MJ, (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) J)
  prodI : LocProd S φ I x MI ψI
  prodJ : LocProd S φ J x MJ ψJ
  normal : ∀ w : MJ, nrmO I J (ψJ w).2 = nrmO I J w.val.2.val.val.2
  compat : ∀ (w : MI) (w' : MJ), w'.val.1 = w.val.1 → w.val.2.val.val.1 = w'.val.2.val.val.1 →
    resO h w'.val.2.val.val.2 = w.val.2.val.val.2 → nrmO I J w'.val.2.val.val.2 = 0 →
    (ψJ w').1 = (ψI w).1 ∧ (ψJ w').2 = glueO I J ((ψI w).2, 0)

set_option maxHeartbeats 3000000 in
/-- Compatible local product structures over `I ⊆ J` exist at the regular points over `x`. -/
theorem cyl_products (I J : Finset ι) (h : I ⊆ J) (x : B × Set.Icc (0 : ℝ) 1)
    (ht0 : 0 < (x.2 : ℝ)) (ht1 : (x.2 : ℝ) < 1)
    (y : ↥(famRegular S φ I)) (z : ↥(famRegular S φ J)) (yv : y.val.val = (x, 0))
    (zv : z.val.val = (x, 0)) (hoI : IsOpen (famRegular S φ I))
    (hoJ : IsOpen (famRegular S φ J)) : Nonempty (CylData S φ I J h x y z) := by
  obtain ⟨m, Q, T, hdomT, hTf, h0T, -⟩ := exists_straightening S φ h x ht0 ht1 y z yv zv
  obtain ⟨jJ, hjJ⟩ : ∃ j : Obs (famDim φ) J →L[ℝ]
      Obs (famDim φ) I × Obs (famDim φ) (J \ I),
      ∀ a, j a = (resO h a, nrmO I J a) := ⟨(resO h).prod (nrmO I J), fun _ => rfl⟩
  have hgj : ∀ a, glueO I J (jJ a) = a := fun a =>
    (congrArg (glueO I J) (hjJ a)).trans (glueO_res_nrm h a)
  obtain ⟨MJ, hzM, ψJ, hψJ, h0J, hbJ, heqJ, hfJ⟩ :=
    cyl_product_J S φ I J h x ht0 ht1 z zv hoJ Q T hdomT hTf h0T jJ hjJ
  obtain ⟨jI, hjI⟩ : ∃ j : Obs (famDim φ) I →L[ℝ]
      Obs (famDim φ) I × Obs (famDim φ) (J \ I),
      ∀ a, j a = (a, 0) := ⟨ContinuousLinearMap.inl ℝ _ _, fun _ => rfl⟩
  obtain ⟨MI, hyM, ψI, hψI, h0I, hbI, heqI, hfI⟩ :=
    cyl_product_I S φ I J h x ht0 ht1 y yv hoI Q T hdomT hTf h0T jI hjI
  refine ⟨⟨MI, hyM, ψI, MJ, hzM, ψJ, ⟨hψI, h0I, hbI, heqI⟩, ⟨hψJ, h0J, hbJ, heqJ⟩,
    fun w => ?_, fun w w' hv' h1 hres hz => ?_⟩⟩
  · have h4 := (Prod.ext_iff.1 (hfJ w).2.2.2).2
    have h5 : (jJ (ψJ w).2).2 = (jJ w.val.2.val.val.2).2 :=
      (congrArg (fun p => p.2.2) (hTf (cylChart (n := n) x (ψJ w).1, jJ (ψJ w).2))).symm.trans
        ((congrArg Prod.snd h4).trans
          (congrArg (fun p => p.2.2)
            (hTf (cylChart (n := n) x w.val.2.val.val.1, jJ w.val.2.val.val.2))))
    exact (congrArg Prod.snd (hjJ (ψJ w).2)).symm.trans
      (h5.trans (congrArg Prod.snd (hjJ w.val.2.val.val.2)))
  · have h2 : jJ w'.val.2.val.val.2 = jI w.val.2.val.val.2 :=
      (hjJ _).trans ((Prod.ext hres hz).trans (hjI _).symm)
    have h3 : T (cylChart (n := n) x (ψJ w').1, jJ (ψJ w').2) =
        T (cylChart (n := n) x (ψI w).1, jI (ψI w).2) :=
      (hfJ w').2.2.2.trans ((congrArg₂ Prod.mk hv' (congrArg (fun q => (T q).2)
        (congrArg₂ Prod.mk (congrArg (cylChart (n := n) x) h1.symm) h2))).trans
          (hfI w).2.2.2.symm)
    have h4 := T.injOn (hfJ w').2.2.1 (hfI w).2.2.1 h3
    have h5 : cylChart (n := n) x (ψJ w').1 = cylChart (n := n) x (ψI w).1 :=
      (Prod.ext_iff.1 h4).1
    have h6 : jJ (ψJ w').2 = jI (ψI w).2 := (Prod.ext_iff.1 h4).2
    exact ⟨(cylChart (n := n) x).injOn (hbJ w').2 (hbI w).2 h5,
      (hgj (ψJ w').2).symm.trans (congrArg (glueO I J) (h6.trans (hjI (ψI w).2)))⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep
end
