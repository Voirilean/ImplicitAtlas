import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.SStar.ExteriorPush

/-!
Helper lemmas for `sStarProd`: sign matching, `obsProd` congruence, `virtualPush` on
`prodComponent`, and `ezMap` evaluation.
-/

open CategoryTheory
open scoped TensorProduct DirectSum

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdSStar

open ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedFlow

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 200000

section Helpers

variable {R : Type} [CommRing R]

theorem shiftSign_eq_negOnePow (k : ℤ) :
    HA.shiftSign R k = ((k.negOnePow : ℤ) : R) := by
  unfold HA.shiftSign HA.parityOf
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : ((m + m : ℤ) : ZMod 2) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨m, by ring⟩
    have h2 : (m + m).negOnePow = 1 := by
      rw [Int.negOnePow_eq_one_iff]; exact ⟨m, rfl⟩
    simp [h1, h2]
  · have h2m : ((2 * m : ℤ) : ZMod 2) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨m, rfl⟩
    have h1 : ((2 * m + 1 : ℤ) : ZMod 2) = 1 := by
      rw [Int.cast_add, h2m, zero_add, Int.cast_one]
    have h2 : (2 * m + 1).negOnePow = -1 := by
      rw [Int.negOnePow_add, show (2 * m).negOnePow = 1 by
        rw [Int.negOnePow_eq_one_iff]; exact ⟨m, by ring⟩, one_mul]
      rfl
    simp [h1, h2]

theorem exchangeSign_eq_negOnePow (a b : ℤ) :
    HA.exchangeSign R (HA.parityOf a) (HA.parityOf b) = (((a * b).negOnePow : ℤ) : R) := by
  unfold HA.exchangeSign HA.parityOf
  rcases Int.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
    rcases Int.even_or_odd b with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · have h1 : ((m + m : ℤ) : ZMod 2) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨m, by ring⟩
    have h2 : ((m + m) * (n + n)).negOnePow = 1 := by
      rw [Int.negOnePow_eq_one_iff]; exact ⟨2 * m * n, by ring⟩
    simp [h1, h2]
  · have h1 : ((m + m : ℤ) : ZMod 2) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨m, by ring⟩
    have h2 : ((m + m) * (2 * n + 1)).negOnePow = 1 := by
      rw [Int.negOnePow_eq_one_iff]; exact ⟨m * (2 * n + 1), by ring⟩
    simp [h1, h2]
  · have h1 : ((n + n : ℤ) : ZMod 2) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨n, by ring⟩
    have h2 : ((2 * m + 1) * (n + n)).negOnePow = 1 := by
      rw [Int.negOnePow_eq_one_iff]; exact ⟨(2 * m + 1) * n, by ring⟩
    simp [h1, h2]
  · have ha1 : ((2 * m + 1 : ℤ) : ZMod 2) = 1 := by
      have hm : ((2 * m : ℤ) : ZMod 2) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨m, rfl⟩
      rw [Int.cast_add, hm, zero_add, Int.cast_one]
    have hb1 : ((2 * n + 1 : ℤ) : ZMod 2) = 1 := by
      have hn : ((2 * n : ℤ) : ZMod 2) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨n, rfl⟩
      rw [Int.cast_add, hn, zero_add, Int.cast_one]
    have h2 : ((2 * m + 1) * (2 * n + 1)).negOnePow = -1 := by
      rw [show (2 * m + 1) * (2 * n + 1) = 2 * (2 * m * n + m + n) + 1 by ring,
        Int.negOnePow_add, show (2 * (2 * m * n + m + n)).negOnePow = 1 by
          rw [Int.negOnePow_eq_one_iff]; exact ⟨2 * m * n + m + n, by ring⟩, one_mul]
      rfl
    simp [ha1, hb1, h2]

theorem sign_sStar_match (V i c j q c' : ℤ) :
    HA.exchangeSign R (HA.parityOf i) (HA.parityOf q) =
      HA.shiftSign R ((-V) * j) *
        HA.exchangeSign R (HA.parityOf (i - -V)) (HA.parityOf q) *
        HA.shiftSign R (c * (j + q - c')) *
        ((prodSignValue V c' : ℤ) : R) *
        HA.shiftSign R ((V - c) * (j + q - c')) := by
  rw [exchangeSign_eq_negOnePow, exchangeSign_eq_negOnePow,
    shiftSign_eq_negOnePow, shiftSign_eq_negOnePow, shiftSign_eq_negOnePow]
  have h1 : (((-V) * j).negOnePow : ℤ) = ((V * j).negOnePow : ℤ) := by
    congr 1
    rw [Int.negOnePow_eq_iff]
    exact ⟨-V * j, by ring⟩
  have h2 : (((i - -V) - V) * q).negOnePow = (i * q).negOnePow := by
    congr 1; ring
  have hsq : (((V - c) * (j + q - c')).negOnePow : ℤ) *
      (((V - c) * (j + q - c')).negOnePow : ℤ) = 1 := by
    have h : ((V - c) * (j + q - c')).negOnePow * ((V - c) * (j + q - c')).negOnePow = 1 := by
      rw [← Int.negOnePow_add, Int.negOnePow_eq_one_iff]
      exact ⟨(V - c) * (j + q - c'), by ring⟩
    have h' := congrArg Units.val h
    simp only [Units.val_mul, Units.val_one] at h'
    exact h'
  have hmain := prodTermSign_sStar V (i - -V) c j q c'
  unfold prodTermSign obsProdSignValue at hmain
  rw [mul_one, h2] at hmain
  have hz : ((i * q).negOnePow : ℤ) =
      (((-V) * j).negOnePow : ℤ) * (((i - -V) * q).negOnePow : ℤ) *
      ((c * (j + q - c')).negOnePow : ℤ) * (prodSignValue V c' : ℤ) *
      (((V - c) * (j + q - c')).negOnePow : ℤ) := by
    rw [h1]
    have hm : ((i * q).negOnePow : ℤ) * (((V - c) * (j + q - c')).negOnePow : ℤ) =
        ((V * j).negOnePow : ℤ) * (((i - -V) * q).negOnePow : ℤ) *
        ((c * (j + q - c')).negOnePow : ℤ) * (prodSignValue V c' : ℤ) := by
      exact_mod_cast congrArg Units.val hmain
    calc ((i * q).negOnePow : ℤ)
        = ((i * q).negOnePow : ℤ) *
            ((((V - c) * (j + q - c')).negOnePow : ℤ) *
              (((V - c) * (j + q - c')).negOnePow : ℤ)) := by rw [hsq, mul_one]
      _ = (((i * q).negOnePow : ℤ) * (((V - c) * (j + q - c')).negOnePow : ℤ)) *
            (((V - c) * (j + q - c')).negOnePow : ℤ) := by ring
      _ = _ := by rw [hm]
  have hr : (((i * q).negOnePow : ℤ) : R) =
      (((((-V) * j).negOnePow : ℤ) * (((i - -V) * q).negOnePow : ℤ) *
      ((c * (j + q - c')).negOnePow : ℤ) * (prodSignValue V c' : ℤ) *
      (((V - c) * (j + q - c')).negOnePow : ℤ) : ℤ) : R) := congrArg (Int.cast : ℤ → R) hz
  simpa [Int.cast_mul] using hr

theorem obsProd_chain_congr
    {ι κ μ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    [DecidableEq μ] [Fintype μ]
    {LA : GA.Labels.{0, 0} ι} {LB : GA.Labels.{0, 0} κ}
    {L₁ L₂ : GA.Labels.{0, 0} (ι ⊕ κ)} {M : GA.Labels.{0, 0} μ}
    (hL : L₁ = L₂)
    (h1 : L₁ = productLabels LA LB) (h2 : L₂ = productLabels LA LB)
    {S : Set μ} [Fintype ↥S]
    (φ₁ : FinIso L₁ Finset.univ (M.restrict S) Finset.univ)
    (φ₂ : FinIso L₂ Finset.univ (M.restrict S) Finset.univ)
    (hidx : ∀ a, φ₁.idx a = φ₂.idx a)
    (hobs : ∀ (a : (Finset.univ : Finset (ι ⊕ κ))) (v₁ : L₁.E a.val) (v₂ : L₂.E a.val),
      HEq v₁ v₂ → HEq (φ₁.obs a v₁) (φ₂.obs a v₂)) :
    HA.tensorMap
        (vectorTransport (finIsoOfLabels (M := L₁.restrict (Set.range Sum.inl))
          (univInlEquiv ι κ) (fun _ => by rw [h1]; rfl)) R)
        (vectorTransport (finIsoOfLabels (M := L₁) (univInrEquiv ι κ)
          (fun _ => by rw [h1]; rfl)) R) ≫
      vectorProduct R L₁ (Set.range Sum.inl) ≫
      vectorTransport φ₁ R =
    HA.tensorMap
        (vectorTransport (finIsoOfLabels (M := L₂.restrict (Set.range Sum.inl))
          (univInlEquiv ι κ) (fun _ => by rw [h2]; rfl)) R)
        (vectorTransport (finIsoOfLabels (M := L₂) (univInrEquiv ι κ)
          (fun _ => by rw [h2]; rfl)) R) ≫
      vectorProduct R L₂ (Set.range Sum.inl) ≫
      vectorTransport φ₂ R := by
  subst hL
  rw [vectorTransport_congr φ₁ φ₂ hidx (fun a v => hobs a v v HEq.rfl)]

theorem virtualPush_faceComponent_eq
    {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    {d e : ℤ} (hde : d = e)
    (P : GA.Atlas X ι d) (Q : GA.Atlas Y κ e)
    (hP : GA.UnitsAt P.lab R) (hQ : GA.UnitsAt Q.lab R)
    (S : Set κ) [Fintype ↥S] (hS : GA.RestrictionValid Q S)
    (hQS : GA.UnitsAt (Q.restrict S hS).lab R) (φ : AtlasMap P (Q.restrict S hS))
    (z : (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)).X 0)
    (hz : ((vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)).d 0 1).hom
      z = 0)
    (n : ℤ) (v : ((virtualRel P R hP).obj (fullSupport X)).X (d + n)) :
    ((VA.virtualPush Q R hQ).f n).hom
        ((((virtualRel Q R hQ).obj (fullSupport Y)).XIsoOfEq (show d + n = e + n by omega)).hom.hom
          (((faceComponent P Q hP hQ S hS hQS φ z hz).f (d + n)).hom v)) =
      ((vectorTransport (φ.fin _ _ φ.mem_univ) R ≫
        tensorCycle _ _ z hz ≫ vectorProduct R Q.lab S).f n).hom
          (((VA.virtualPush P R hP).f n).hom v) := by
  subst hde
  exact congrArg (fun f => (f.f n).hom v)
    (virtualPush_faceComponent P Q hP hQ S hS hQS φ z hz)

theorem virtualPush_prodComponent_gen
    {X₁ X₂ Y : Type} [TopologicalSpace X₁] [CompactSpace X₁] [T2Space X₁]
    [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {ι κ μ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    [DecidableEq μ] [Fintype μ]
    {d e f : ℤ} (hf : d + e = f)
    (PA : GA.Atlas X₁ ι d) (PB : GA.Atlas X₂ κ e)
    (P : GA.Atlas (X₁ × X₂) (ι ⊕ κ) (d + e))
    (hA : GA.UnitsAt PA.lab R) (hB : GA.UnitsAt PB.lab R) (hP : GA.UnitsAt P.lab R)
    (ext : RelativeExteriorProduct PA PB P hA hB hP)
    (hlab : P.lab = productLabels PA.lab PB.lab)
    (Q : GA.Atlas Y μ f) (hQ : GA.UnitsAt Q.lab R)
    (S : Set μ) [Fintype ↥S] (hS : GA.RestrictionValid Q S)
    (hQS : GA.UnitsAt (Q.restrict S hS).lab R) (φ : AtlasMap P (Q.restrict S hS))
    (z : (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset μ)).X 0)
    (hz : ((vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset μ)).d 0 1).hom
      z = 0)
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
      (x : ((partialRel PA R I₁ I₁).obj (fullSupport X₁)).X (d + i))
      (y : ((partialRel PB R I₂ I₂).obj (fullSupport X₂)).X (e + j)),
      ∃ v' : ((partialRel P R (productIndex I₁ I₂) (productIndex I₁ I₂)).obj
          (fullSupport (X₁ × X₂))).X (d + e + n),
        (gV.f (d + e + n)).hom
          (((HA.vertexIncl (relDiagram P R hP (productSupport (fullSupport X₁) (fullSupport X₂)))
            (productIndex I₁ I₂)).f (d + e + n)).hom
            (((ext.partialProduct I₁ I₁ I₂ I₂ (fullSupport X₁) (fullSupport X₂)).f (d + e + n)).hom
              (HA.tensorIn ((partialRel PA R I₁ I₁).obj (fullSupport X₁))
                ((partialRel PB R I₂ I₂).obj (fullSupport X₂))
                (d + e + n) (d + i) (e + j) (by omega) (x ⊗ₜ[R] y)))) =
        ((HA.vertexIncl (relDiagram P R hP (fullSupport (X₁ × X₂)))
          (productIndex I₁ I₂)).f (d + e + n)).hom v' ∧
        ((VA.partialPush P R (productIndex I₁ I₂) (productIndex I₁ I₂)).f n).hom v' =
          HA.shiftSign R (d * (e + j)) •
            ((HA.tensorMap (vectorTransport (inlFinIso PA PB P hlab) R)
                (vectorTransport (inrFinIso PA PB P hlab) R) ≫
              vectorProduct R P.lab (Set.range Sum.inl)).f n).hom
              (HA.tensorIn (vectorMinus R PA.lab Finset.univ) (vectorMinus R PB.lab Finset.univ)
                n i j hij
                (((VA.partialPush PA R I₁ I₁).f i).hom x ⊗ₜ[R]
                  ((VA.partialPush PB R I₂ I₂).f j).hom y)))
    (n i j : ℤ) (hij : i + j = n)
    (x : ((virtualRel PA R hA).obj (fullSupport X₁)).X (d + i))
    (y : ((virtualRel PB R hB).obj (fullSupport X₂)).X (e + j)) :
    ((VA.virtualPush Q R hQ).f n).hom
        ((((virtualRel Q R hQ).obj (fullSupport Y)).XIsoOfEq (show d + e + n = f + n by omega)).hom.hom
          (((faceComponent P Q hP hQ S hS hQS φ z hz).f (d + e + n)).hom
            ((gV.f (d + e + n)).hom
              (((ext.rel (fullSupport X₁) (fullSupport X₂)).f (d + e + n)).hom
                (HA.tensorIn ((virtualRel PA R hA).obj (fullSupport X₁))
                  ((virtualRel PB R hB).obj (fullSupport X₂)) (d + e + n) (d + i) (e + j)
                  (by omega) (x ⊗ₜ[R] y)))))) =
      HA.shiftSign R (d * (e + j)) •
        ((HA.tensorMap (vectorTransport (inlFinIso PA PB P hlab) R)
            (vectorTransport (inrFinIso PA PB P hlab) R) ≫
          vectorProduct R P.lab (Set.range Sum.inl) ≫
          vectorTransport (φ.fin _ _ φ.mem_univ) R ≫
          tensorCycle _ _ z hz ≫
          vectorProduct R Q.lab S).f n).hom
          (HA.tensorIn (vectorMinus R PA.lab Finset.univ) (vectorMinus R PB.lab Finset.univ)
            n i j hij
            (((VA.virtualPush PA R hA).f i).hom x ⊗ₜ[R]
              ((VA.virtualPush PB R hB).f j).hom y)) := by
  have h1 := virtualPush_faceComponent_eq hf P Q hP hQ S hS hQS φ z hz n
    ((gV.f (d + e + n)).hom
      (((ext.rel (fullSupport X₁) (fullSupport X₂)).f (d + e + n)).hom
        (HA.tensorIn ((virtualRel PA R hA).obj (fullSupport X₁))
          ((virtualRel PB R hB).obj (fullSupport X₂)) (d + e + n) (d + i) (e + j)
          (by omega) (x ⊗ₜ[R] y))))
  rw [h1, virtualPush_ext_rel_gen PA PB P hA hB hP ext hlab gV hgV_in hgV_vp
    n i j hij x y, map_smul]
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, Category.assoc]

theorem tensorIn_castX {C D : HA.ComplexOf R} {n n' i i' j j' : ℤ}
    (hn : n = n') (hi : i = i') (hj : j = j') (h : i + j = n) (h' : i' + j' = n')
    (x : C.X i) (y : D.X j) :
    ((HA.tensorCx C D).XIsoOfEq hn).hom.hom (HA.tensorIn C D n i j h (x ⊗ₜ[R] y)) =
      HA.tensorIn C D n' i' j' h' ((C.XIsoOfEq hi).hom.hom x ⊗ₜ[R] (D.XIsoOfEq hj).hom.hom y) := by
  subst hn hi hj
  rfl

theorem XIsoOfEq_comp_hom {C : HA.ComplexOf R} {a b c : ℤ} (h1 : a = b) (h2 : b = c)
    (x : C.X a) :
    (C.XIsoOfEq h2).hom.hom ((C.XIsoOfEq h1).hom.hom x) = (C.XIsoOfEq (h1.trans h2)).hom.hom x := by
  subst h1 h2
  rfl

theorem hom_XIsoOfEq_nat {C D : HA.ComplexOf R} (f : C ⟶ D) {a b : ℤ} (h : a = b)
    (x : C.X a) :
    (D.XIsoOfEq h).hom.hom ((f.f a).hom x) = (f.f b).hom ((C.XIsoOfEq h).hom.hom x) := by
  subst h
  rfl

theorem latticePath_embed_eq {S T : Type} [PartialOrder S] [Fintype S]
    [PartialOrder T] [Fintype T]
    (F : HA.Diagram R S) (G : HA.Diagram R T) {p q : ℕ} (π : HA.LatticePath p q)
    (σ : HA.BarFlag S p) (τ : HA.BarFlag T q) :
    π.embed F G σ τ =
      eqToHom (by
        have h0 : (π.flag σ τ) 0 = (σ 0, τ 0) := by
          change (σ (π.pos 0).1, τ (π.pos 0).2) = (σ 0, τ 0)
          rw [π.start]
        have hl : (π.flag σ τ) (Fin.last (p + q)) = (σ (Fin.last p), τ (Fin.last q)) := by
          change (σ (π.pos (Fin.last (p + q))).1, τ (π.pos (Fin.last (p + q))).2) =
            (σ (Fin.last p), τ (Fin.last q))
          rw [π.stop]
        unfold HA.flagValue
        congr 1
        · exact h0.symm
        · exact hl.symm) := by
  have h0 : (π.flag σ τ) 0 = (σ 0, τ 0) := by
    change (σ (π.pos 0).1, τ (π.pos 0).2) = (σ 0, τ 0)
    rw [π.start]
  have hl : (π.flag σ τ) (Fin.last (p + q)) = (σ (Fin.last p), τ (Fin.last q)) := by
    change (σ (π.pos (Fin.last (p + q))).1, τ (π.pos (Fin.last (p + q))).2) =
      (σ (Fin.last p), τ (Fin.last q))
    rw [π.stop]
  unfold HA.LatticePath.embed HA.flagValue
  have haux : ∀ (s₁ s₂ t₁ t₂ : S × T) (hs : s₁ = s₂) (ht : t₁ = t₂)
      (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂) (hs' : s₁ ≤ s₂) (ht' : t₂ ≤ t₁),
      (F.tensor G).map h₁ h₂ hs' ht' = eqToHom (by subst hs ht; rfl) := by
    intro s₁ s₂ t₁ t₂ hs ht h₁ h₂ hs' ht'
    subst hs ht
    exact (F.tensor G).map_id h₁
  exact haux _ _ _ _ h0.symm hl.symm _ _ _ _

theorem ezMap_in {S T : Type} [PartialOrder S] [Fintype S]
    [PartialOrder T] [Fintype T]
    (F : HA.Diagram R S) (G : HA.Diagram R T) (n i j : ℤ) (hij : i + j = n)
    (p q : ℕ) (σ : HA.BarFlag S p) (τ : HA.BarFlag T q)
    (x : (HA.flagValue F σ).X (i + (p : ℤ))) (y : (HA.flagValue G τ).X (j + (q : ℤ))) :
    HA.ezMap F G n
        (HA.tensorIn (HA.totalDiagram F) (HA.totalDiagram G) n i j hij
          (HA.flagSumIn F p i (HA.flagIn F p (i + (p : ℤ)) σ x) ⊗ₜ[R]
            HA.flagSumIn G q j (HA.flagIn G q (j + (q : ℤ)) τ y))) =
      ∑ π : HA.LatticePath p q,
        (HA.exchangeSign R (HA.parityOf i) (HA.parityOf (q : ℤ)) * (-1 : R) ^ π.invCount) •
          HA.flagSumIn (F.tensor G) (p + q) n
            (HA.flagIn (F.tensor G) (p + q) (n + ((p + q : ℕ) : ℤ)) (π.flag σ τ)
              (((π.embed F G σ τ).f (n + ((p + q : ℕ) : ℤ))).hom
                (HA.tensorIn (HA.flagValue F σ) (HA.flagValue G τ) (n + ((p + q : ℕ) : ℤ))
                  (i + (p : ℤ)) (j + (q : ℤ)) (by omega) (x ⊗ₜ[R] y)))) := by
  rw [ImplicitAtlas.Full.XP.EZ.ez_bil, ImplicitAtlas.Full.XP.EZ.ez_gen]
  unfold HA.ezTerm
  simp only [LinearMap.coeFn_sum, Finset.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    LinearMap.comp_apply]
  rfl

end Helpers

end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdSStar
end
