import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.SStar.ExteriorPushPartial

/-!
Compatibility of `VA.virtualPush` (4.2.12) with the relative exterior product `ext.rel` (6.3.1):
`s_* (x · y) = (-1)^{d · |y|} (s_* x) · (s_* y)` with `|y| = e + j` the cochain degree of `y`.
-/

open CategoryTheory
open scoped TensorProduct DirectSum

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdSStar

open ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Induced
  (weight_product)

set_option maxHeartbeats 250000

section ExteriorPush

variable {X₁ X₂ : Type} [TopologicalSpace X₁] [CompactSpace X₁] [T2Space X₁]
  [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂]
  {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
  {d e : ℤ} {R : Type} [CommRing R]

private theorem eqToHom_rfl_apply {C : HA.ComplexOf R} (h : C = C) (m : ℤ) (x : C.X m) :
    ((eqToHom h).f m).hom x = x := by
  cases h; simp

private theorem eqToHom_virtualRel_flagSumIn
    (P : GA.Atlas (X₁ × X₂) (ι ⊕ κ) (d + e)) (hP : GA.UnitsAt P.lab R)
    {K₁ K₂ : KSet (X₁ × X₂)} (hK : K₁ = K₂) (m : ℤ) (r : ℕ)
    (w : HA.flagColumn (relDiagram P R hP K₁) r (m + (r : ℤ))) :
    ∃ w' : HA.flagColumn (relDiagram P R hP K₂) r (m + (r : ℤ)),
      ((eqToHom (congrArg (virtualRel P R hP).obj hK)).f m).hom
        (HA.flagSumIn (relDiagram P R hP K₁) r m w) =
      HA.flagSumIn (relDiagram P R hP K₂) r m w' := by
  subst hK
  exact ⟨w, eqToHom_rfl_apply _ m _⟩

private theorem eqToHom_virtualRel_vertexIncl
    (P : GA.Atlas (X₁ × X₂) (ι ⊕ κ) (d + e)) (hP : GA.UnitsAt P.lab R)
    {K₁ K₂ : KSet (X₁ × X₂)} (hK : K₁ = K₂) (I : Finset (ι ⊕ κ)) (m : ℤ)
    (v : ((partialRel P R I I).obj K₁).X m) :
    ((eqToHom (congrArg (virtualRel P R hP).obj hK)).f m).hom
      (((HA.vertexIncl (relDiagram P R hP K₁) I).f m).hom v) =
    ((HA.vertexIncl (relDiagram P R hP K₂) I).f m).hom
      (((eqToHom (congrArg (partialRel P R I I).obj hK)).f m).hom v) := by
  subst hK
  rw [eqToHom_rfl_apply, eqToHom_rfl_apply]

private theorem flagIn_vertex_eq {P : Type} [PartialOrder P] [Fintype P] (D : HA.Diagram R P)
    (m : ℤ) (σ₁ σ₂ : HA.BarFlag P 0) (h : σ₁ = σ₂)
    (v : (HA.flagValue D σ₁).X m) (w : (HA.flagValue D σ₂).X m) (hvw : HEq v w) :
    HA.flagIn D 0 m σ₁ v = HA.flagIn D 0 m σ₂ w := by
  subst h; cases hvw; rfl

private theorem virtualPush_ext_rel_zero
    (A : GA.Atlas X₁ ι d) (B : GA.Atlas X₂ κ e) (P : GA.Atlas (X₁ × X₂) (ι ⊕ κ) (d + e))
    (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R) (hP : GA.UnitsAt P.lab R)
    (ext : RelativeExteriorProduct A B P hA hB hP) (hlab : P.lab = productLabels A.lab B.lab)
    (gV : (virtualRel P R hP).obj (productSupport (fullSupport X₁) (fullSupport X₂)) ⟶
      (virtualRel P R hP).obj (fullSupport (X₁ × X₂)))
    (hgV_vp : ∀ (I₁ : Finset ι) (I₂ : Finset κ) (n i j : ℤ) (hij : i + j = n)
      (x : ((partialRel A R I₁ I₁).obj (fullSupport X₁)).X (d + i))
      (y : ((partialRel B R I₂ I₂).obj (fullSupport X₂)).X (e + j)),
      ∃ v' : ((partialRel P R (productIndex I₁ I₂) (productIndex I₁ I₂)).obj
          (fullSupport (X₁ × X₂))).X (d + e + n),
        (gV.f (d + e + n)).hom
          (((HA.vertexIncl (relDiagram P R hP (productSupport (fullSupport X₁) (fullSupport X₂)))
            (productIndex I₁ I₂)).f (d + e + n)).hom
            (((ext.partialProduct I₁ I₁ I₂ I₂ (fullSupport X₁) (fullSupport X₂)).f (d + e + n)).hom
              (HA.tensorIn ((partialRel A R I₁ I₁).obj (fullSupport X₁))
                ((partialRel B R I₂ I₂).obj (fullSupport X₂))
                (d + e + n) (d + i) (e + j) (by omega) (x ⊗ₜ[R] y)))) =
        ((HA.vertexIncl (relDiagram P R hP (fullSupport (X₁ × X₂)))
          (productIndex I₁ I₂)).f (d + e + n)).hom v' ∧
        ((VA.partialPush P R (productIndex I₁ I₂) (productIndex I₁ I₂)).f n).hom v' =
          HA.shiftSign R (d * (e + j)) •
            ((HA.tensorMap (vectorTransport (inlFinIso A B P hlab) R)
                (vectorTransport (inrFinIso A B P hlab) R) ≫
              vectorProduct R P.lab (Set.range Sum.inl)).f n).hom
              (HA.tensorIn (vectorMinus R A.lab Finset.univ) (vectorMinus R B.lab Finset.univ)
                n i j hij
                (((VA.partialPush A R I₁ I₁).f i).hom x ⊗ₜ[R]
                  ((VA.partialPush B R I₂ I₂).f j).hom y)))
    (u : HA.DiagramHom
      ((relDiagram A R hA (fullSupport X₁)).tensor (relDiagram B R hB (fullSupport X₂)))
      (comapDiagram (fun s : Finset ι × Finset κ => productIndex s.1 s.2) productIndex_strictMono
        (relDiagram P R hP (productSupport (fullSupport X₁) (fullSupport X₂)))))
    (hu_app : ∀ (a b : Finset ι × Finset κ) (hab : a ≤ b),
      u.app a b hab = ext.partialProduct a.1 b.1 a.2 b.2 (fullSupport X₁) (fullSupport X₂))
    (n i j : ℤ) (hij : i + j = n)
    (σ : HA.BarFlag (Finset ι) 0) (τ : HA.BarFlag (Finset κ) 0)
    (z₁ : (HA.flagValue (relDiagram A R hA (fullSupport X₁)) σ).X (d + i + ((0 : ℕ) : ℤ)))
    (z₂ : (HA.flagValue (relDiagram B R hB (fullSupport X₂)) τ).X (e + j + ((0 : ℕ) : ℤ))) :
    ((VA.virtualPush P R hP).f n).hom
      ((gV.f (d + e + n)).hom
        (HA.flagSumIn (relDiagram P R hP (productSupport (fullSupport X₁) (fullSupport X₂)))
          (0 + 0) (d + e + n)
          (reindexColumn (fun s : Finset ι × Finset κ => productIndex s.1 s.2)
            productIndex_strictMono
            (relDiagram P R hP (productSupport (fullSupport X₁) (fullSupport X₂)))
            (0 + 0) (d + e + n + ((0 + 0 : ℕ) : ℤ))
            (HA.flagColumnMap u (0 + 0) (d + e + n + ((0 + 0 : ℕ) : ℤ))
              (HA.ezTerm (relDiagram A R hA (fullSupport X₁)) (relDiagram B R hB (fullSupport X₂))
                (d + e + n) (d + i) (e + j) (by omega) σ τ (z₁ ⊗ₜ[R] z₂)))))) =
    HA.shiftSign R (d * (e + j)) •
      ((HA.tensorMap (vectorTransport (inlFinIso A B P hlab) R)
          (vectorTransport (inrFinIso A B P hlab) R) ≫
        vectorProduct R P.lab (Set.range Sum.inl)).f n).hom
        (HA.tensorIn (vectorMinus R A.lab Finset.univ) (vectorMinus R B.lab Finset.univ)
          n i j hij
          (((VA.virtualPush A R hA).f i).hom
              (HA.flagSumIn (relDiagram A R hA (fullSupport X₁)) 0 (d + i)
                (HA.flagIn (relDiagram A R hA (fullSupport X₁)) 0 (d + i + ((0 : ℕ) : ℤ)) σ z₁))
            ⊗ₜ[R]
            ((VA.virtualPush B R hB).f j).hom
              (HA.flagSumIn (relDiagram B R hB (fullSupport X₂)) 0 (e + j)
                (HA.flagIn (relDiagram B R hB (fullSupport X₂)) 0 (e + j + ((0 : ℕ) : ℤ)) τ
                  z₂)))) := by
  obtain ⟨I₁, rfl⟩ : ∃ I₁, σ = HA.vertexFlag I₁ :=
    ⟨σ 0, RelEmbedding.ext fun k => by rw [Fin.eq_zero k]; rfl⟩
  obtain ⟨I₂, rfl⟩ : ∃ I₂, τ = HA.vertexFlag I₂ :=
    ⟨τ 0, RelEmbedding.ext fun k => by rw [Fin.eq_zero k]; rfl⟩
  have hez0 : HA.ezTerm (relDiagram A R hA (fullSupport X₁)) (relDiagram B R hB (fullSupport X₂))
        (d + e + n) (d + i) (e + j) (by omega) (HA.vertexFlag I₁) (HA.vertexFlag I₂)
        (z₁ ⊗ₜ[R] z₂) =
      HA.flagIn ((relDiagram A R hA (fullSupport X₁)).tensor (relDiagram B R hB (fullSupport X₂)))
        0 (d + e + n + ((0 : ℕ) : ℤ)) (HA.vertexFlag (I₁, I₂))
        (HA.tensorIn ((partialRel A R I₁ I₁).obj (fullSupport X₁))
          ((partialRel B R I₂ I₂).obj (fullSupport X₂))
          (d + e + n + ((0 : ℕ) : ℤ)) (d + i + ((0 : ℕ) : ℤ)) (e + j + ((0 : ℕ) : ℤ))
          (by omega) (z₁ ⊗ₜ[R] z₂)) := by
    unfold HA.ezTerm
    simp only [LinearMap.coeFn_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    have hU : (Finset.univ : Finset (HA.LatticePath 0 0)) = {latticePathZero} := by
      ext π
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact latticePath_zero_subsingleton.allEq π latticePathZero
    rw [hU, Finset.sum_singleton]
    change (HA.exchangeSign R (HA.parityOf (d + i)) (HA.parityOf ((0 : ℕ) : ℤ)) *
        (-1 : R) ^ latticePathZero.invCount) • _ = _
    have hs1 : HA.exchangeSign R (HA.parityOf (d + i)) (HA.parityOf ((0 : ℕ) : ℤ)) = 1 := by
      unfold HA.exchangeSign HA.parityOf
      simp
    rw [hs1, latticePathZero_invCount, pow_zero, mul_one, one_smul]
    have hembed : latticePathZero.embed (relDiagram A R hA (fullSupport X₁))
        (relDiagram B R hB (fullSupport X₂)) (HA.vertexFlag I₁) (HA.vertexFlag I₂) = 𝟙 _ := by
      unfold HA.LatticePath.embed
      exact ((relDiagram A R hA (fullSupport X₁)).tensor
        (relDiagram B R hB (fullSupport X₂))).map_id (a := (I₁, I₂)) (b := (I₁, I₂)) le_rfl
    rw [hembed]
    rfl
  rw [hez0, HA.flagColumnMap_in, reindexColumn_in]
  have hpush_flag : pushFlag (fun s : Finset ι × Finset κ => productIndex s.1 s.2)
      productIndex_strictMono (HA.vertexFlag (I₁, I₂)) =
      HA.vertexFlag (productIndex I₁ I₂) := by
    ext k
    have hk : k = 0 := Fin.eq_zero k
    subst hk
    rfl
  have h0n : d + e + n + ((0 : ℕ) : ℤ) = d + e + n := by simp
  have h0i : d + i + ((0 : ℕ) : ℤ) = d + i := by simp
  have h0j : e + j + ((0 : ℕ) : ℤ) = e + j := by simp
  set w₁ := HA.castX ((partialRel A R I₁ I₁).obj (fullSupport X₁)) h0i z₁
  set w₂ := HA.castX ((partialRel B R I₂ I₂).obj (fullSupport X₂)) h0j z₂
  obtain ⟨v', hcomm_vert, hv'_push⟩ := hgV_vp I₁ I₂ n i j hij w₁ w₂
  have hLHS_vert :
      ((VA.virtualPush P R hP).f n).hom
        ((gV.f (d + e + n)).hom
          (HA.flagSumIn (relDiagram P R hP (productSupport (fullSupport X₁) (fullSupport X₂)))
            0 (d + e + n)
            (HA.flagIn (relDiagram P R hP (productSupport (fullSupport X₁) (fullSupport X₂)))
              0 (d + e + n + ((0 : ℕ) : ℤ))
              (pushFlag (fun s : Finset ι × Finset κ => productIndex s.1 s.2)
                productIndex_strictMono (HA.vertexFlag (I₁, I₂)))
              (((u.app (I₁, I₂) (I₁, I₂) le_rfl).f (d + e + n + ((0 : ℕ) : ℤ))).hom
                (HA.tensorIn ((partialRel A R I₁ I₁).obj (fullSupport X₁))
                  ((partialRel B R I₂ I₂).obj (fullSupport X₂))
                  (d + e + n + ((0 : ℕ) : ℤ)) (d + i + ((0 : ℕ) : ℤ)) (e + j + ((0 : ℕ) : ℤ))
                  (by omega) (z₁ ⊗ₜ[R] z₂)))))) =
      transitionWeight P.lab R hP (productIndex I₁ I₂) ∅ •
        ((VA.partialPush P R (productIndex I₁ I₂) (productIndex I₁ I₂)).f n).hom v' := by
    have hu_eq := hu_app (I₁, I₂) (I₁, I₂) le_rfl
    dsimp only at hu_eq
    have hcast_in :
        HA.castX ((partialRel P R (productIndex I₁ I₂) (productIndex I₁ I₂)).obj
            (productSupport (fullSupport X₁) (fullSupport X₂))) h0n
          (((u.app (I₁, I₂) (I₁, I₂) le_rfl).f (d + e + n + ((0 : ℕ) : ℤ))).hom
            (HA.tensorIn ((partialRel A R I₁ I₁).obj (fullSupport X₁))
              ((partialRel B R I₂ I₂).obj (fullSupport X₂))
              (d + e + n + ((0 : ℕ) : ℤ)) (d + i + ((0 : ℕ) : ℤ)) (e + j + ((0 : ℕ) : ℤ))
              (by omega) (z₁ ⊗ₜ[R] z₂))) =
        ((ext.partialProduct I₁ I₁ I₂ I₂ (fullSupport X₁) (fullSupport X₂)).f (d + e + n)).hom
          (HA.tensorIn ((partialRel A R I₁ I₁).obj (fullSupport X₁))
            ((partialRel B R I₂ I₂).obj (fullSupport X₂))
            (d + e + n) (d + i) (e + j) (by omega) (w₁ ⊗ₜ[R] w₂)) := by
      rw [hu_eq]
      have hstep : ∀ (q : ℤ) (hq : q = d + e + n)
          (v : (HA.tensorCx ((partialRel A R I₁ I₁).obj (fullSupport X₁))
            ((partialRel B R I₂ I₂).obj (fullSupport X₂))).X q),
          HA.castX ((partialRel P R (productIndex I₁ I₂) (productIndex I₁ I₂)).obj
              (productSupport (fullSupport X₁) (fullSupport X₂))) hq
            (((ext.partialProduct I₁ I₁ I₂ I₂ (fullSupport X₁) (fullSupport X₂)).f q).hom v) =
          ((ext.partialProduct I₁ I₁ I₂ I₂ (fullSupport X₁) (fullSupport X₂)).f (d + e + n)).hom
            (HA.castX (HA.tensorCx ((partialRel A R I₁ I₁).obj (fullSupport X₁))
                ((partialRel B R I₂ I₂).obj (fullSupport X₂))) hq v) := by
        rintro _ rfl v
        simp only [castX_rfl_eq]
      refine (hstep (d + e + n + ((0 : ℕ) : ℤ)) h0n _).trans ?_
      apply congrArg (((ext.partialProduct I₁ I₁ I₂ I₂ (fullSupport X₁) (fullSupport X₂)).f
        (d + e + n)).hom)
      have htc : ∀ (qn qi qj : ℤ) (hqn : qn = d + e + n) (hqi : qi = d + i) (hqj : qj = e + j)
          (h1 : qi + qj = qn) (h2 : (d + i) + (e + j) = d + e + n)
          (a : ((partialRel A R I₁ I₁).obj (fullSupport X₁)).X qi)
          (b : ((partialRel B R I₂ I₂).obj (fullSupport X₂)).X qj),
          HA.castX (HA.tensorCx ((partialRel A R I₁ I₁).obj (fullSupport X₁))
              ((partialRel B R I₂ I₂).obj (fullSupport X₂))) hqn
            (HA.tensorIn _ _ qn qi qj h1 (a ⊗ₜ[R] b)) =
          HA.tensorIn _ _ (d + e + n) (d + i) (e + j) h2
            (HA.castX _ hqi a ⊗ₜ[R] HA.castX _ hqj b) := by
        rintro _ _ _ rfl rfl rfl _ _ a b
        simp only [castX_rfl_eq]
      exact htc _ _ _ h0n h0i h0j _ _ z₁ z₂
    have hfv := flag_vertex'
      (relDiagram P R hP (productSupport (fullSupport X₁) (fullSupport X₂)))
      (productIndex I₁ I₂) (d + e + n)
      (((u.app (I₁, I₂) (I₁, I₂) le_rfl).f (d + e + n + ((0 : ℕ) : ℤ))).hom
        (HA.tensorIn ((partialRel A R I₁ I₁).obj (fullSupport X₁))
          ((partialRel B R I₂ I₂).obj (fullSupport X₂))
          (d + e + n + ((0 : ℕ) : ℤ)) (d + i + ((0 : ℕ) : ℤ)) (e + j + ((0 : ℕ) : ℤ))
          (by omega) (z₁ ⊗ₜ[R] z₂))) h0n
    have h1 :
        HA.flagSumIn (relDiagram P R hP (productSupport (fullSupport X₁) (fullSupport X₂)))
          0 (d + e + n)
          (HA.flagIn (relDiagram P R hP (productSupport (fullSupport X₁) (fullSupport X₂)))
            0 (d + e + n + ((0 : ℕ) : ℤ))
            (pushFlag (fun s : Finset ι × Finset κ => productIndex s.1 s.2)
              productIndex_strictMono (HA.vertexFlag (I₁, I₂)))
            (((u.app (I₁, I₂) (I₁, I₂) le_rfl).f (d + e + n + ((0 : ℕ) : ℤ))).hom
              (HA.tensorIn ((partialRel A R I₁ I₁).obj (fullSupport X₁))
                ((partialRel B R I₂ I₂).obj (fullSupport X₂))
                (d + e + n + ((0 : ℕ) : ℤ)) (d + i + ((0 : ℕ) : ℤ)) (e + j + ((0 : ℕ) : ℤ))
                (by omega) (z₁ ⊗ₜ[R] z₂)))) =
        ((HA.vertexIncl (relDiagram P R hP (productSupport (fullSupport X₁) (fullSupport X₂)))
            (productIndex I₁ I₂)).f (d + e + n)).hom
          (((ext.partialProduct I₁ I₁ I₂ I₂ (fullSupport X₁) (fullSupport X₂)).f
              (d + e + n)).hom
            (HA.tensorIn ((partialRel A R I₁ I₁).obj (fullSupport X₁))
              ((partialRel B R I₂ I₂).obj (fullSupport X₂))
              (d + e + n) (d + i) (e + j) (by omega) (w₁ ⊗ₜ[R] w₂))) :=
      (congrArg (HA.flagSumIn (relDiagram P R hP (productSupport (fullSupport X₁) (fullSupport X₂)))
          0 (d + e + n))
        (flagIn_vertex_eq (relDiagram P R hP (productSupport (fullSupport X₁) (fullSupport X₂)))
          (d + e + n + ((0 : ℕ) : ℤ))
          (pushFlag (fun s : Finset ι × Finset κ => productIndex s.1 s.2)
            productIndex_strictMono (HA.vertexFlag (I₁, I₂)))
          (HA.vertexFlag (productIndex I₁ I₂)) hpush_flag _ _ HEq.rfl)).trans
        (hfv.trans (congrArg (((HA.vertexIncl
            (relDiagram P R hP (productSupport (fullSupport X₁) (fullSupport X₂)))
            (productIndex I₁ I₂)).f (d + e + n)).hom) hcast_in))
    have hvP := congrArg (fun f => (f.f n).hom v')
      (VA.virtualPush_vertex P R hP (productIndex I₁ I₂))
    dsimp only at hvP
    exact (congrArg (((VA.virtualPush P R hP).f n).hom)
      ((congrArg (gV.f (d + e + n)).hom h1).trans hcomm_vert)).trans hvP
  refine hLHS_vert.trans ?_
  have eA := flag_vertex' (relDiagram A R hA (fullSupport X₁)) I₁ (d + i) z₁ h0i
  have eB := flag_vertex' (relDiagram B R hB (fullSupport X₂)) I₂ (e + j) z₂ h0j
  have vA := congrArg (fun f => (f.f i).hom w₁) (VA.virtualPush_vertex A R hA I₁)
  have vB := congrArg (fun f => (f.f j).hom w₂) (VA.virtualPush_vertex B R hB I₂)
  dsimp only at vA vB
  rw [eA, eB]
  change _ = HA.shiftSign R (d * (e + j)) •
    ((HA.tensorMap (vectorTransport (inlFinIso A B P hlab) R)
        (vectorTransport (inrFinIso A B P hlab) R) ≫
      vectorProduct R P.lab (Set.range Sum.inl)).f n).hom
      (HA.tensorIn (vectorMinus R A.lab Finset.univ) (vectorMinus R B.lab Finset.univ)
        n i j hij
        (((Offset.translateMap d (HA.vertexIncl (relDiagram A R hA (fullSupport X₁)) I₁) ≫
            VA.virtualPush A R hA).f i).hom w₁ ⊗ₜ[R]
          ((Offset.translateMap e (HA.vertexIncl (relDiagram B R hB (fullSupport X₂)) I₂) ≫
            VA.virtualPush B R hB).f j).hom w₂))
  rw [vA, vB]
  change transitionWeight P.lab R hP (productIndex I₁ I₂) ∅ • _ =
    HA.shiftSign R (d * (e + j)) •
      ((HA.tensorMap (vectorTransport (inlFinIso A B P hlab) R)
          (vectorTransport (inrFinIso A B P hlab) R) ≫
        vectorProduct R P.lab (Set.range Sum.inl)).f n).hom
        (HA.tensorIn (vectorMinus R A.lab Finset.univ) (vectorMinus R B.lab Finset.univ)
          n i j hij
          ((transitionWeight A.lab R hA I₁ ∅ • ((VA.partialPush A R I₁ I₁).f i).hom w₁) ⊗ₜ[R]
            (transitionWeight B.lab R hB I₂ ∅ • ((VA.partialPush B R I₂ I₂).f j).hom w₂)))
  rw [hv'_push]
  have hwt : transitionWeight P.lab R hP (productIndex I₁ I₂) ∅ =
      transitionWeight A.lab R hA I₁ ∅ * transitionWeight B.lab R hB I₂ ∅ := by
    have hw := weight_product A B R hA hB P hP hlab I₁ ∅ I₂ ∅
    simpa [productIndex_empty] using hw
  rw [hwt]
  set F := ((HA.tensorMap (vectorTransport (inlFinIso A B P hlab) R)
      (vectorTransport (inrFinIso A B P hlab) R) ≫
    vectorProduct R P.lab (Set.range Sum.inl)).f n).hom
  set TI := HA.tensorIn (vectorMinus R A.lab Finset.univ) (vectorMinus R B.lab Finset.univ)
    n i j hij
  set a := ((VA.partialPush A R I₁ I₁).f i).hom w₁
  set b := ((VA.partialPush B R I₂ I₂).f j).hom w₂
  set c₁ := transitionWeight A.lab R hA I₁ ∅
  set c₂ := transitionWeight B.lab R hB I₂ ∅
  set s := HA.shiftSign R (d * (e + j))
  change (c₁ * c₂) • (s • F (TI (a ⊗ₜ[R] b))) = s • F (TI ((c₁ • a) ⊗ₜ[R] (c₂ • b)))
  rw [TensorProduct.smul_tmul_smul, map_smul, map_smul, smul_comm]

theorem virtualPush_ext_rel_gen
    (A : GA.Atlas X₁ ι d) (B : GA.Atlas X₂ κ e) (P : GA.Atlas (X₁ × X₂) (ι ⊕ κ) (d + e))
    (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R) (hP : GA.UnitsAt P.lab R)
    (ext : RelativeExteriorProduct A B P hA hB hP) (hlab : P.lab = productLabels A.lab B.lab)
    (gV : (virtualRel P R hP).obj (productSupport (fullSupport X₁) (fullSupport X₂)) ⟶
      (virtualRel P R hP).obj (fullSupport (X₁ × X₂)))
    (hgV_in : ∀ (m : ℤ) (r : ℕ)
      (w : HA.flagColumn (relDiagram P R hP (productSupport (fullSupport X₁) (fullSupport X₂)))
        r (m + (r : ℤ))),
      ∃ w' : HA.flagColumn (relDiagram P R hP (fullSupport (X₁ × X₂))) r (m + (r : ℤ)),
        (gV.f m).hom
          (HA.flagSumIn (relDiagram P R hP (productSupport (fullSupport X₁) (fullSupport X₂)))
            r m w) =
        HA.flagSumIn (relDiagram P R hP (fullSupport (X₁ × X₂))) r m w')
    (hgV_vp : ∀ (I₁ : Finset ι) (I₂ : Finset κ) (n i j : ℤ) (hij : i + j = n)
      (x : ((partialRel A R I₁ I₁).obj (fullSupport X₁)).X (d + i))
      (y : ((partialRel B R I₂ I₂).obj (fullSupport X₂)).X (e + j)),
      ∃ v' : ((partialRel P R (productIndex I₁ I₂) (productIndex I₁ I₂)).obj
          (fullSupport (X₁ × X₂))).X (d + e + n),
        (gV.f (d + e + n)).hom
          (((HA.vertexIncl (relDiagram P R hP (productSupport (fullSupport X₁) (fullSupport X₂)))
            (productIndex I₁ I₂)).f (d + e + n)).hom
            (((ext.partialProduct I₁ I₁ I₂ I₂ (fullSupport X₁) (fullSupport X₂)).f (d + e + n)).hom
              (HA.tensorIn ((partialRel A R I₁ I₁).obj (fullSupport X₁))
                ((partialRel B R I₂ I₂).obj (fullSupport X₂))
                (d + e + n) (d + i) (e + j) (by omega) (x ⊗ₜ[R] y)))) =
        ((HA.vertexIncl (relDiagram P R hP (fullSupport (X₁ × X₂)))
          (productIndex I₁ I₂)).f (d + e + n)).hom v' ∧
        ((VA.partialPush P R (productIndex I₁ I₂) (productIndex I₁ I₂)).f n).hom v' =
          HA.shiftSign R (d * (e + j)) •
            ((HA.tensorMap (vectorTransport (inlFinIso A B P hlab) R)
                (vectorTransport (inrFinIso A B P hlab) R) ≫
              vectorProduct R P.lab (Set.range Sum.inl)).f n).hom
              (HA.tensorIn (vectorMinus R A.lab Finset.univ) (vectorMinus R B.lab Finset.univ)
                n i j hij
                (((VA.partialPush A R I₁ I₁).f i).hom x ⊗ₜ[R]
                  ((VA.partialPush B R I₂ I₂).f j).hom y)))
    (n i j : ℤ) (hij : i + j = n)
    (x : ((virtualRel A R hA).obj (fullSupport X₁)).X (d + i))
    (y : ((virtualRel B R hB).obj (fullSupport X₂)).X (e + j)) :
    ((VA.virtualPush P R hP).f n).hom
        ((gV.f (d + e + n)).hom
          (((ext.rel (fullSupport X₁) (fullSupport X₂)).f (d + e + n)).hom
            (HA.tensorIn ((virtualRel A R hA).obj (fullSupport X₁))
              ((virtualRel B R hB).obj (fullSupport X₂))
              (d + e + n) (d + i) (e + j) (by omega) (x ⊗ₜ[R] y)))) =
      HA.shiftSign R (d * (e + j)) •
        ((HA.tensorMap (vectorTransport (inlFinIso A B P hlab) R)
            (vectorTransport (inrFinIso A B P hlab) R) ≫
          vectorProduct R P.lab (Set.range Sum.inl)).f n).hom
          (HA.tensorIn (vectorMinus R A.lab Finset.univ) (vectorMinus R B.lab Finset.univ)
            n i j hij
            (((VA.virtualPush A R hA).f i).hom x ⊗ₜ[R]
              ((VA.virtualPush B R hB).f j).hom y)) := by
  obtain ⟨hez, u, hu_app, hrel⟩ := ext.rel_induced (fullSupport X₁) (fullSupport X₂)
  refine flagSum_induction (relDiagram A R hA (fullSupport X₁)) (d + i)
    (P := fun x =>
      ((VA.virtualPush P R hP).f n).hom
          ((gV.f (d + e + n)).hom
            (((ext.rel (fullSupport X₁) (fullSupport X₂)).f (d + e + n)).hom
              (HA.tensorIn ((virtualRel A R hA).obj (fullSupport X₁))
                ((virtualRel B R hB).obj (fullSupport X₂))
                (d + e + n) (d + i) (e + j) (by omega) (x ⊗ₜ[R] y)))) =
        HA.shiftSign R (d * (e + j)) •
          ((HA.tensorMap (vectorTransport (inlFinIso A B P hlab) R)
              (vectorTransport (inrFinIso A B P hlab) R) ≫
            vectorProduct R P.lab (Set.range Sum.inl)).f n).hom
            (HA.tensorIn (vectorMinus R A.lab Finset.univ) (vectorMinus R B.lab Finset.univ)
              n i j hij
              (((VA.virtualPush A R hA).f i).hom x ⊗ₜ[R]
                ((VA.virtualPush B R hB).f j).hom y))) ?_ ?_ ?_ x
  · beta_reduce; simp only [TensorProduct.zero_tmul, map_zero, smul_zero]
  · intro a b ha hb
    beta_reduce at ha hb ⊢
    simp only [TensorProduct.add_tmul, map_add, smul_add]
    exact congrArg₂ (· + ·) ha hb
  intro p σ z₁
  beta_reduce
  refine flagSum_induction (relDiagram B R hB (fullSupport X₂)) (e + j)
    (P := fun y =>
      ((VA.virtualPush P R hP).f n).hom
          ((gV.f (d + e + n)).hom
            (((ext.rel (fullSupport X₁) (fullSupport X₂)).f (d + e + n)).hom
              (HA.tensorIn ((virtualRel A R hA).obj (fullSupport X₁))
                ((virtualRel B R hB).obj (fullSupport X₂))
                (d + e + n) (d + i) (e + j) (by omega)
                (HA.flagSumIn (relDiagram A R hA (fullSupport X₁)) p (d + i)
                  (HA.flagIn (relDiagram A R hA (fullSupport X₁)) p (d + i + (p : ℤ)) σ z₁)
                  ⊗ₜ[R] y)))) =
        HA.shiftSign R (d * (e + j)) •
          ((HA.tensorMap (vectorTransport (inlFinIso A B P hlab) R)
              (vectorTransport (inrFinIso A B P hlab) R) ≫
            vectorProduct R P.lab (Set.range Sum.inl)).f n).hom
            (HA.tensorIn (vectorMinus R A.lab Finset.univ) (vectorMinus R B.lab Finset.univ)
              n i j hij
              (((VA.virtualPush A R hA).f i).hom
                  (HA.flagSumIn (relDiagram A R hA (fullSupport X₁)) p (d + i)
                    (HA.flagIn (relDiagram A R hA (fullSupport X₁)) p (d + i + (p : ℤ)) σ z₁))
                ⊗ₜ[R] ((VA.virtualPush B R hB).f j).hom y))) ?_ ?_ ?_ y
  · beta_reduce; simp only [TensorProduct.tmul_zero, map_zero, smul_zero]
  · intro a b ha hb
    beta_reduce at ha hb ⊢
    simp only [TensorProduct.tmul_add, map_add, smul_add]
    exact congrArg₂ (· + ·) ha hb
  intro q τ z₂
  beta_reduce
  have hrel_eval :
      ((ext.rel (fullSupport X₁) (fullSupport X₂)).f (d + e + n)).hom
        (HA.tensorIn ((virtualRel A R hA).obj (fullSupport X₁))
          ((virtualRel B R hB).obj (fullSupport X₂))
          (d + e + n) (d + i) (e + j) (by omega)
          (HA.flagSumIn (relDiagram A R hA (fullSupport X₁)) p (d + i)
              (HA.flagIn (relDiagram A R hA (fullSupport X₁)) p (d + i + (p : ℤ)) σ z₁) ⊗ₜ[R]
            HA.flagSumIn (relDiagram B R hB (fullSupport X₂)) q (e + j)
              (HA.flagIn (relDiagram B R hB (fullSupport X₂)) q (e + j + (q : ℤ)) τ z₂))) =
      reindexSum (fun s : Finset ι × Finset κ => productIndex s.1 s.2) productIndex_strictMono
        (relDiagram P R hP (productSupport (fullSupport X₁) (fullSupport X₂))) (d + e + n)
        (HA.flagSumMap u (d + e + n)
          (HA.flagSumIn ((relDiagram A R hA (fullSupport X₁)).tensor
              (relDiagram B R hB (fullSupport X₂))) (p + q) (d + e + n)
            (HA.ezTerm (relDiagram A R hA (fullSupport X₁)) (relDiagram B R hB (fullSupport X₂))
              (d + e + n) (d + i) (e + j) (by omega) σ τ (z₁ ⊗ₜ[R] z₂)))) := by
    have h1 := congrArg (fun f => (f.f (d + e + n)).hom
      (HA.tensorIn ((virtualRel A R hA).obj (fullSupport X₁))
        ((virtualRel B R hB).obj (fullSupport X₂))
        (d + e + n) (d + i) (e + j) (by omega)
        (HA.flagSumIn (relDiagram A R hA (fullSupport X₁)) p (d + i)
            (HA.flagIn (relDiagram A R hA (fullSupport X₁)) p (d + i + (p : ℤ)) σ z₁) ⊗ₜ[R]
          HA.flagSumIn (relDiagram B R hB (fullSupport X₂)) q (e + j)
            (HA.flagIn (relDiagram B R hB (fullSupport X₂)) q (e + j + (q : ℤ)) τ z₂)))) hrel
    have heqA : eqToHom (virtualRel_obj A R hA (fullSupport X₁)) = 𝟙 _ := rfl
    have heqB : eqToHom (virtualRel_obj B R hB (fullSupport X₂)) = 𝟙 _ := rfl
    have heqP : eqToHom (virtualRel_obj P R hP (productSupport (fullSupport X₁) (fullSupport X₂))).symm =
        𝟙 _ := rfl
    rw [heqA, heqB, heqP, HA.tensorMap_id, Category.id_comp, Category.comp_id] at h1
    dsimp only at h1
    rw [h1]
    change reindexSum _ _ _ _ (HA.flagSumMap u (d + e + n)
      (HA.ezMap _ _ (d + e + n)
        (HA.tensorIn (HA.totalDiagram (relDiagram A R hA (fullSupport X₁)))
          (HA.totalDiagram (relDiagram B R hB (fullSupport X₂)))
          (d + e + n) (d + i) (e + j) (by omega) _))) = _
    rw [ImplicitAtlas.Full.XP.EZ.ez_bil, ImplicitAtlas.Full.XP.EZ.ez_gen]
  rw [hrel_eval, HA.flagSumMap_in, reindexSum_in]
  have hpush_pos : ∀ (r : ℕ) (_hr : 0 < r)
      (w : HA.flagColumn (relDiagram P R hP (fullSupport (X₁ × X₂))) r (d + e + n + (r : ℤ))),
      ((VA.virtualPush P R hP).f n).hom
        (HA.flagSumIn (relDiagram P R hP (fullSupport (X₁ × X₂))) r (d + e + n) w) = 0 := by
    intro r hr w
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
    exact VA.virtualPush_positive P R hP n k w
  cases p with
  | succ p =>
    obtain ⟨w', hw'⟩ := hgV_in (d + e + n) (p + 1 + q) _
    rw [hw']
    have hL := hpush_pos (p + 1 + q) (by omega) w'
    have hA0 := VA.virtualPush_positive A R hA i p
      (HA.flagIn (relDiagram A R hA (fullSupport X₁)) (p + 1) (d + i + ((p + 1 : ℕ) : ℤ)) σ z₁)
    rw [hL, hA0]
    simp only [TensorProduct.zero_tmul, map_zero, smul_zero]
  | zero =>
    cases q with
    | succ q =>
      obtain ⟨w', hw'⟩ := hgV_in (d + e + n) (0 + (q + 1)) _
      rw [hw']
      have hL := hpush_pos (0 + (q + 1)) (by omega) w'
      have hB0 := VA.virtualPush_positive B R hB j q
        (HA.flagIn (relDiagram B R hB (fullSupport X₂)) (q + 1) (e + j + ((q + 1 : ℕ) : ℤ)) τ z₂)
      rw [hL, hB0]
      simp only [TensorProduct.tmul_zero, map_zero, smul_zero]
    | zero =>
      exact virtualPush_ext_rel_zero A B P hA hB hP ext hlab gV hgV_vp u hu_app
        n i j hij σ τ z₁ z₂

theorem virtualPush_ext_rel_h1
    (P : GA.Atlas (X₁ × X₂) (ι ⊕ κ) (d + e)) (hP : GA.UnitsAt P.lab R) :
    ∀ (m : ℤ) (r : ℕ)
      (w : HA.flagColumn (relDiagram P R hP (productSupport (fullSupport X₁) (fullSupport X₂)))
        r (m + (r : ℤ))),
      ∃ w' : HA.flagColumn (relDiagram P R hP (fullSupport (X₁ × X₂))) r (m + (r : ℤ)),
        ((eqToHom (congrArg (virtualRel P R hP).obj productSupport_fullSupport)).f m).hom
          (HA.flagSumIn (relDiagram P R hP (productSupport (fullSupport X₁) (fullSupport X₂)))
            r m w) =
        HA.flagSumIn (relDiagram P R hP (fullSupport (X₁ × X₂))) r m w' :=
  eqToHom_virtualRel_flagSumIn P hP productSupport_fullSupport

theorem virtualPush_ext_rel_h2
    (P : GA.Atlas (X₁ × X₂) (ι ⊕ κ) (d + e)) (hP : GA.UnitsAt P.lab R) :
    ∀ (I : Finset (ι ⊕ κ)) (m : ℤ)
      (v : ((partialRel P R I I).obj (productSupport (fullSupport X₁) (fullSupport X₂))).X m),
      ((eqToHom (congrArg (virtualRel P R hP).obj productSupport_fullSupport)).f m).hom
        (((HA.vertexIncl (relDiagram P R hP (productSupport (fullSupport X₁) (fullSupport X₂)))
          I).f m).hom v) =
      ((HA.vertexIncl (relDiagram P R hP (fullSupport (X₁ × X₂))) I).f m).hom
        (((eqToHom (congrArg (partialRel P R I I).obj productSupport_fullSupport)).f m).hom v) :=
  eqToHom_virtualRel_vertexIncl P hP productSupport_fullSupport

theorem virtualPush_ext_rel_h3
    (A : GA.Atlas X₁ ι d) (B : GA.Atlas X₂ κ e) (P : GA.Atlas (X₁ × X₂) (ι ⊕ κ) (d + e))
    (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R) (hP : GA.UnitsAt P.lab R)
    (ext : RelativeExteriorProduct A B P hA hB hP) (hlab : P.lab = productLabels A.lab B.lab) :
    ∀ (I₁ : Finset ι) (I₂ : Finset κ) (n i j : ℤ) (hij : i + j = n)
      (x : ((partialRel A R I₁ I₁).obj (fullSupport X₁)).X (d + i))
      (y : ((partialRel B R I₂ I₂).obj (fullSupport X₂)).X (e + j)),
      ((VA.partialPush P R (productIndex I₁ I₂) (productIndex I₁ I₂)).f n).hom
          (((eqToHom (congrArg (partialRel P R (productIndex I₁ I₂) (productIndex I₁ I₂)).obj
              productSupport_fullSupport)).f (d + e + n)).hom
            (((ext.partialProduct I₁ I₁ I₂ I₂ (fullSupport X₁) (fullSupport X₂)).f (d + e + n)).hom
              (HA.tensorIn ((partialRel A R I₁ I₁).obj (fullSupport X₁))
                ((partialRel B R I₂ I₂).obj (fullSupport X₂))
                (d + e + n) (d + i) (e + j) (by omega) (x ⊗ₜ[R] y)))) =
        HA.shiftSign R (d * (e + j)) •
          ((HA.tensorMap (vectorTransport (inlFinIso A B P hlab) R)
              (vectorTransport (inrFinIso A B P hlab) R) ≫
            vectorProduct R P.lab (Set.range Sum.inl)).f n).hom
            (HA.tensorIn (vectorMinus R A.lab Finset.univ) (vectorMinus R B.lab Finset.univ)
              n i j hij
              (((VA.partialPush A R I₁ I₁).f i).hom x ⊗ₜ[R]
                ((VA.partialPush B R I₂ I₂).f j).hom y)) :=
  partialPush_partialProduct A B P hA hB hP ext hlab

end ExteriorPush

end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdSStar
end
