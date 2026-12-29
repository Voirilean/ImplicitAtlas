import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.QuotLeft
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.QuotSheet
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.DiagQiso
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.AugEnlarge.GoodConvex
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.AugEnlarge.GoodMax

/-!
# Stratified vertex quasi-isomorphism for `StepCorner`

Combines `QuotLeft.leftGrow_quasiIso_strata`, `QuotSheet.exists_sheet_strata`,
`rightShrink_quasiIso_strata`, and `DiagQiso.vertexIncl_quasiIso_of_convex_top` to prove
`strata_vertexIncl_quasiIso`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Set
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.PartialPurity ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.HA.PureGluingProof
open ImplicitAtlas.Impl.Full.VA.PartialPurity
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off
open ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.StrataFaces
open ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.QuotLeft
open ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.QuotSheet
open ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.DiagQiso
open scoped Classical TensorProduct

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.QuotQiso

variable {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [PartialOrder S] [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ}
  (SA : StratifiedAtlas X S ι d) (hv : ClosedStratumValid SA) (s1 : S)
  (R : Type) [CommRing R]

/-- Stratified analogue of `Off.slice_core`, valid in ALL degrees `n : ℕ`. -/
private theorem slice_core_strata (D : Set S)
    (hU : GA.UnitsAt (closedAtlas SA hv s1).lab R)
    (I J : Finset ι) (hIJ : I ⊆ J)
    (x1 : ↥(closedStratum SA.baseStrata s1))
    (hxI : x1 ∈ (closedAtlas SA hv s1).regularImage I)
    (hxJ : x1 ∈ (closedAtlas SA hv s1).regularImage J) (n : ℕ)
    (hpi : Set.MapsTo (stratPiS SA hv s1 D I J hIJ)
      (stratZset SA hv s1 D I J x1)ᶜ (stratZset SA hv s1 D I I x1)ᶜ)
    (htau : ∀ g, Set.MapsTo (stratTauS SA hv s1 D I J g)
      (stratZset SA hv s1 D I J x1)ᶜ (stratZset SA hv s1 D I J x1)ᶜ)
    (heps : ∀ g, Set.MapsTo (stratEpsS SA hv s1 D I J J g)
      (stratZset SA hv s1 D I J x1)ᶜ (stratZset SA hv s1 D I J x1)ᶜ) :
    Function.Surjective (Hm R (stratZset SA hv s1 D I J x1)ᶜ (stratZset SA hv s1 D I I x1)ᶜ
      (stratPiS SA hv s1 D I J hIJ) hpi n) ∧
    (∀ g, Acts R (stratZset SA hv s1 D I J x1)ᶜ (stratEpsS SA hv s1 D I J J g) (heps g) n
      (obsC R (closedAtlas SA hv s1).lab (J \ I) g)) ∧
    (∀ u : (singularPair R (stratZset SA hv s1 D I J x1)ᶜ).homology n,
      (∀ g, Hm R (stratZset SA hv s1 D I J x1)ᶜ (stratZset SA hv s1 D I J x1)ᶜ
        (stratTauS SA hv s1 D I J g) (htau g) n u = u) →
      Hm R (stratZset SA hv s1 D I J x1)ᶜ (stratZset SA hv s1 D I I x1)ᶜ
        (stratPiS SA hv s1 D I J hIJ) hpi n u = 0 → u = 0) := by
  let A1 := closedAtlas SA hv s1
  obtain ⟨W, hWo, lam, hzW, hpl, heq, hact⟩ :=
    exists_sheet_strata SA hv s1 R D I J hIJ x1 hxI hxJ
  let O : Set ↥(strataSlice SA hv s1 D I I) := {w | stratSlicePoint SA hv s1 D I I w ∈ W}
  have hOo : IsOpen O := hWo.preimage (continuous_stratSlicePoint SA hv s1 D I I)
  have hZO : stratZset SA hv s1 D I I x1 ⊆ O := hzW
  have htop : ∀ (g : GA.Gamma A1.lab (J \ I)) (w : O),
      stratPiS SA hv s1 D I J hIJ (stratTauS SA hv s1 D I J g (lam w)) = w.val := fun g w => by
    have h1 := piS_tau A1 I J hIJ g ⟨(lam w).val.val, (lam w).property⟩
    have h2 : stratPiS SA hv s1 D I J hIJ (stratTauS SA hv s1 D I J g (lam w)) =
        stratPiS SA hv s1 D I J hIJ (lam w) :=
      Subtype.ext (Subtype.ext (congrArg (fun x : Slice A1 I I => x.val) h1))
    exact h2.trans (hpl w)
  let Y : Set ↥(strataSlice SA hv s1 D I J) := stratPiS SA hv s1 D I J hIJ ⁻¹' O
  have hYo : IsOpen Y := hOo.preimage (stratPiS SA hv s1 D I J hIJ).continuous
  have hZY : stratZset SA hv s1 D I J x1 ⊆ Y := fun w hw =>
    hZO ((piS_mem_zset A1 I J hIJ x1 ⟨w.val.val, w.property⟩).2 hw)
  have hmkY : ∀ (g : GA.Gamma A1.lab (J \ I)) (w : O),
      stratTauS SA hv s1 D I J g (lam w) ∈ Y := fun g w => by
    show stratPiS SA hv s1 D I J hIJ (stratTauS SA hv s1 D I J g (lam w)) ∈ O
    rw [htop]; exact w.property
  let jm : GA.Gamma A1.lab (J \ I) → C(O, Y) := fun g =>
    ⟨fun w => ⟨_, hmkY g w⟩,
      ((stratTauS SA hv s1 D I J g).continuous.comp lam.continuous).subtype_mk _⟩
  let piY : C(Y, O) := ⟨fun v => ⟨stratPiS SA hv s1 D I J hIJ v.val, v.property⟩,
    ((stratPiS SA hv s1 D I J hIJ).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hpj : ∀ g w, piY (jm g w) = w := fun g w => Subtype.ext (htop g w)
  have hrange : ∀ g (v : Y), v ∈ range (jm g) ↔ jm g (piY v) = v := fun g v =>
    ⟨by rintro ⟨w, rfl⟩; rw [hpj], fun h => ⟨_, h⟩⟩
  have hcov : ∀ v : Y, ∃ g, v ∈ range (jm g) := by
    intro v
    have h1 : piS A1 I J hIJ ⟨(lam (piY v)).val.val, (lam (piY v)).property⟩ =
        piS A1 I J hIJ ⟨v.val.val.val, v.val.property⟩ :=
      Subtype.ext (congrArg (fun u : ↥(strataSlice SA hv s1 D I I) => u.val.val) (hpl (piY v)))
    obtain ⟨g, hg⟩ := piS_fibre A1 I J hIJ _ _ h1
    exact ⟨g, piY v, Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun x : Slice A1 I J => x.val) hg)))⟩
  have hdisj : ∀ (s t : GA.Gamma A1.lab (J \ I)) (v : Y),
      v ∈ range (jm s) → v ∈ range (jm t) → s = t := by
    rintro s t v ⟨w, rfl⟩ ⟨w', h⟩
    have hw : w' = w := by have := congrArg piY h; rwa [hpj, hpj] at this
    subst w'
    exact tauS_free A1 I J hIJ s t ⟨(lam w).val.val, (lam w).property⟩
      (Subtype.ext (congrArg (fun u : Y => u.val.val.val) h.symm))
  haveI : T2Space Y := by haveI := A1.charts.hausdorff J; infer_instance
  let P : Pieces Y (GA.Gamma A1.lab (J \ I)) (fun _ => O) :=
    { j := jm
      q := fun g => ⟨fun v => piY v.val, piY.continuous.comp continuous_subtype_val⟩
      jq := fun g v => (hrange g v.val).1 v.property
      qj := fun g w => hpj g w
      closed := fun g => by
        have e : range (jm g) = {v : Y | jm g (piY v) = v} := Set.ext fun v => hrange g v
        rw [e]; exact isClosed_eq ((jm g).continuous.comp piY.continuous) continuous_id
      disj := hdisj
      cover := hcov }
  have hincO : Set.MapsTo (incl O) (Subtype.val ⁻¹' (stratZset SA hv s1 D I I x1)ᶜ : Set O)
      (stratZset SA hv s1 D I I x1)ᶜ := fun _ h => h
  have hincY : Set.MapsTo (incl Y) (Subtype.val ⁻¹' (stratZset SA hv s1 D I J x1)ᶜ : Set Y)
      (stratZset SA hv s1 D I J x1)ᶜ := fun _ h => h
  have hbO := closedExcision R O (stratZset SA hv s1 D I I x1) hOo
    (isClosed_stratZset SA hv s1 D I I x1) hZO n hincO
  have hbY := closedExcision R Y (stratZset SA hv s1 D I J x1) hYo
    (isClosed_stratZset SA hv s1 D I J x1) hZY n hincY
  have hmemj : ∀ g (w : O), (jm g w).val ∈ stratZset SA hv s1 D I J x1 ↔
      w.val ∈ stratZset SA hv s1 D I I x1 := by
    intro g w
    have h1 := tau_mem_zset A1 I J x1 g ⟨(lam w).val.val, (lam w).property⟩
    have h2 := piS_mem_zset A1 I J hIJ x1 ⟨(lam w).val.val, (lam w).property⟩
    have h3 : piS A1 I J hIJ ⟨(lam w).val.val, (lam w).property⟩ = ⟨w.val.val.val, w.val.property⟩ :=
      Subtype.ext (congrArg (fun u : ↥(strataSlice SA hv s1 D I I) => u.val.val) (hpl w))
    rw [h3] at h2
    exact h1.trans h2.symm
  have hjA : ∀ g, Set.MapsTo (jm g) (Subtype.val ⁻¹' (stratZset SA hv s1 D I I x1)ᶜ)
      (Subtype.val ⁻¹' (stratZset SA hv s1 D I J x1)ᶜ) := fun g w hw h => hw ((hmemj g w).1 h)
  have hpiY : Set.MapsTo piY (Subtype.val ⁻¹' (stratZset SA hv s1 D I J x1)ᶜ)
      (Subtype.val ⁻¹' (stratZset SA hv s1 D I I x1)ᶜ) := fun v hv h =>
    hv ((piS_mem_zset A1 I J hIJ x1 ⟨v.val.val.val, v.val.property⟩).1 h)
  refine ⟨?_, ?_, ?_⟩
  · intro z
    obtain ⟨z0, rfl⟩ := hbO.2 z
    refine ⟨Hm R _ _ (incl Y) hincY n (Hm R _ _ (jm 1) (hjA 1) n z0), ?_⟩
    rw [Hm_comp, Hm_comp]
    exact Hm_congr _ _ _ _ _ _ (fun w => htop 1 w) n z0
  · intro g
    let eO := stratEpsOn SA hv s1 D I J I g W
    have heO := mapsTo_stratEpsOn SA hv s1 D I J I g W x1
    have hAO := hact g n
    let eY : C(Y, Y) := ⟨fun v => ⟨stratEpsS SA hv s1 D I J J g v.val, v.property⟩,
      ((stratEpsS SA hv s1 D I J J g).continuous.comp continuous_subtype_val).subtype_mk _⟩
    have heY : Set.MapsTo eY (Subtype.val ⁻¹' (stratZset SA hv s1 D I J x1)ᶜ)
        (Subtype.val ⁻¹' (stratZset SA hv s1 D I J x1)ᶜ) := fun v hv h =>
      hv ((eps_mem_zset A1 I J J x1 g ⟨v.val.val.val, v.val.property⟩).1 h)
    have hAY : Acts R (Subtype.val ⁻¹' (stratZset SA hv s1 D I J x1)ᶜ : Set Y) eY heY n
        (obsC R A1.lab (J \ I) g) := by
      refine P.acts _ eY heY (fun _ => eO) (fun h w hw c => hw ?_) (fun h w => ?_) n _ (fun h => ?_)
      · exact (hmemj h w).2 ((eps_mem_zset A1 I J I x1 g ⟨w.val.val.val, w.val.property⟩).1
          ((hmemj h (eO w)).1 c))
      · refine Subtype.ext ?_
        show stratTauS SA hv s1 D I J h (lam (eO w)) =
          stratEpsS SA hv s1 D I J J g (stratTauS SA hv s1 D I J h (lam w))
        rw [heq g w]; rfl
      · have hset : P.j h ⁻¹' (Subtype.val ⁻¹' (stratZset SA hv s1 D I J x1)ᶜ) =
            Subtype.val ⁻¹' (stratZset SA hv s1 D I I x1)ᶜ := Set.ext fun w => not_congr (hmemj h w)
        exact acts_congr_set hset (hB := heO) hAO
    exact acts_push _ _ eY (stratEpsS SA hv s1 D I J J g) (incl Y) heY (heps g) hincY
      (fun _ => rfl) n _ hbY.2 hAY
  · intro u hinv hz
    obtain ⟨y, rfl⟩ := hbY.2 u
    have htY_mem : ∀ (g : GA.Gamma A1.lab (J \ I)) (v : Y),
        stratTauS SA hv s1 D I J g v.val ∈ Y := fun g v => by
      have h1 := piS_tau A1 I J hIJ g ⟨v.val.val.val, v.val.property⟩
      have h2 : stratPiS SA hv s1 D I J hIJ (stratTauS SA hv s1 D I J g v.val) =
          stratPiS SA hv s1 D I J hIJ v.val :=
        Subtype.ext (Subtype.ext (congrArg (fun x : Slice A1 I I => x.val) h1))
      show stratPiS SA hv s1 D I J hIJ (stratTauS SA hv s1 D I J g v.val) ∈ O
      rw [h2]; exact v.property
    let tY : GA.Gamma A1.lab (J \ I) → C(Y, Y) := fun g =>
      ⟨fun v => ⟨_, htY_mem g v⟩,
        ((stratTauS SA hv s1 D I J g).continuous.comp continuous_subtype_val).subtype_mk _⟩
    have htYm : ∀ g, Set.MapsTo (tY g) (Subtype.val ⁻¹' (stratZset SA hv s1 D I J x1)ᶜ)
        (Subtype.val ⁻¹' (stratZset SA hv s1 D I J x1)ᶜ) := fun g v hv h =>
      hv ((tau_mem_zset A1 I J x1 g ⟨v.val.val.val, v.val.property⟩).1 h)
    have hy : ∀ g, Hm R _ _ (tY g) (htYm g) n y = y := fun g => by
      apply hbY.1; refine Eq.trans ?_ (hinv g)
      change Hm R _ _ (incl Y) hincY n (Hm R _ _ (tY g) (htYm g) n y) =
        Hm R _ _ (stratTauS SA hv s1 D I J g) (htau g) n (Hm R _ _ (incl Y) hincY n y)
      rw [Hm_comp, Hm_comp]; exact Hm_congr _ _ _ _ _ _ (fun _ => rfl) n y
    have hpy : Hm R _ _ piY hpiY n y = 0 := by
      apply hbO.1; rw [map_zero]; refine Eq.trans ?_ hz
      change Hm R _ _ (incl O) hincO n (Hm R _ _ piY hpiY n y) =
        Hm R _ _ (stratPiS SA hv s1 D I J hIJ) hpi n (Hm R _ _ (incl Y) hincY n y)
      rw [Hm_comp, Hm_comp]; exact Hm_congr _ _ _ _ _ _ (fun _ => rfl) n y
    obtain ⟨z, hzc, rfl⟩ := cls_surj _ n y
    rw [Hm_cls, cls_zero_iff] at hpy
    obtain ⟨w0, hw0⟩ := hpy
    have hw : ∀ g, ∃ w : singularChain R Y (n + 1),
        SmallChains.push R n (tY g) z - z - bd R n w ∈
          Impl.LocalExcision.supp R (Subtype.val ⁻¹' (stratZset SA hv s1 D I J x1)ᶜ : Set Y) n := by
      intro g; have h := hy g; rw [Hm_cls, cls_eq_iff] at h; exact h
    choose w hw using hw
    have htj : ∀ g k (c : singularChain R O n),
        SmallChains.push R n (tY g) (SmallChains.push R n (jm k) c) =
          SmallChains.push R n (jm (g * k)) c := by
      intro g k c
      rw [← push_comp]
      have e : (tY g).comp (jm k) = jm (g * k) := ContinuousMap.ext fun v =>
        Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun x : Slice A1 I J => x.val)
          (tauS_mul A1 I J g k ⟨(lam v).val.val, (lam v).property⟩))))
      rw [e]
    have hsum : ∑ k, SmallChains.push R n (jm k) (P.chain k n z) = z := P.sum_chain n z
    have hshift : ∀ g, P.chain 1 n (SmallChains.push R n (tY g) z) = P.chain g⁻¹ n z := by
      intro g
      conv_lhs => rw [← hsum]
      rw [map_sum, map_sum, Finset.sum_eq_single g⁻¹]
      · rw [htj, mul_inv_cancel]; exact P.chain_push_same 1 n _
      · intro k _ hk; rw [htj]; exact P.chain_push_diff (fun e => hk (eq_inv_of_mul_eq_one_right e)) n _
      · exact fun h => absurd (Finset.mem_univ _) h
    have h1 : ∀ g, P.chain g⁻¹ n z - P.chain 1 n z - bd R n (P.chain 1 (n + 1) (w g)) ∈
        Impl.LocalExcision.supp R (Subtype.val ⁻¹' (stratZset SA hv s1 D I I x1)ᶜ : Set O) n := by
      intro g
      have h := P.chain_supp 1 n (Subtype.val ⁻¹' (stratZset SA hv s1 D I J x1)ᶜ : Set Y) (hw g)
      rw [map_sub, map_sub, hshift, ← P.chain_bd] at h
      exact supp_mono' (A := P.j 1 ⁻¹' (Subtype.val ⁻¹' (stratZset SA hv s1 D I J x1)ᶜ : Set Y))
        (B := (Subtype.val ⁻¹' (stratZset SA hv s1 D I I x1)ᶜ : Set O))
        (fun v hv' c => hv' ((hmemj 1 v).2 c)) n h
    have hpz : SmallChains.push R n piY z = ∑ k, P.chain k n z := by
      conv_lhs => rw [← hsum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← push_comp]
      have e : piY.comp (jm k) = ContinuousMap.id O := ContinuousMap.ext fun v => hpj k v
      rw [e, push_id]
    have hcard : IsUnit (Fintype.card (GA.Gamma A1.lab (J \ I)) : R) := by
      rw [Fintype.card_pi, Nat.cast_prod]
      exact IsUnit.prod_iff.2 (fun a _ => hU a.val)
    let W1 : singularChain R O (n + 1) := ∑ k : GA.Gamma A1.lab (J \ I), P.chain 1 (n + 1) (w k⁻¹)
    let V0 : singularChain R O (n + 1) := (↑hcard.unit⁻¹ : R) • (w0 - W1)
    have h2 : P.chain 1 n z - bd R n V0 ∈
        Impl.LocalExcision.supp R (Subtype.val ⁻¹' (stratZset SA hv s1 D I I x1)ᶜ : Set O) n := by
      have hs : ∑ k : GA.Gamma A1.lab (J \ I), (P.chain k n z - P.chain 1 n z -
          bd R n (P.chain 1 (n + 1) (w k⁻¹))) ∈
          Impl.LocalExcision.supp R (Subtype.val ⁻¹' (stratZset SA hv s1 D I I x1)ᶜ : Set O) n := by
        refine Submodule.sum_mem _ fun k _ => ?_
        have := h1 k⁻¹; rwa [inv_inv] at this
      have hs' := sub_mem hw0 hs
      have e : SmallChains.push R n piY z - bd R n w0 - ∑ k : GA.Gamma A1.lab (J \ I),
          (P.chain k n z - P.chain 1 n z - bd R n (P.chain 1 (n + 1) (w k⁻¹))) =
          (Fintype.card (GA.Gamma A1.lab (J \ I)) : R) • P.chain 1 n z - bd R n (w0 - W1) := by
        rw [hpz, Finset.sum_sub_distrib, Finset.sum_sub_distrib, map_sub, map_sum,
          Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R]
        abel
      rw [e] at hs'
      have h3 := Submodule.smul_mem _ (↑hcard.unit⁻¹ : R) hs'
      rwa [smul_sub, smul_smul, IsUnit.val_inv_mul, one_smul, ← map_smul] at h3
    rw [show cls (Subtype.val ⁻¹' (stratZset SA hv s1 D I J x1)ᶜ : Set Y) n z hzc = 0 from ?_, map_zero]
    rw [cls_zero_iff]
    refine ⟨∑ k, SmallChains.push R (n + 1) (jm k) (V0 + P.chain 1 (n + 1) (w k⁻¹)), ?_⟩
    have e : z - bd R n (∑ k, SmallChains.push R (n + 1) (jm k) (V0 + P.chain 1 (n + 1) (w k⁻¹))) =
        ∑ k, SmallChains.push R n (jm k) (P.chain k n z - bd R n (V0 + P.chain 1 (n + 1) (w k⁻¹))) := by
      conv_lhs => arg 1; rw [← hsum]
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_sub, SmallChains.push_bd]
    rw [e]
    refine Submodule.sum_mem _ fun k _ => push_supp (jm k) (hjA k) ?_
    have h4 := h1 k⁻¹; rw [inv_inv] at h4
    have h5 := add_mem h4 h2
    have e2 : P.chain k n z - bd R n (V0 + P.chain 1 (n + 1) (w k⁻¹)) =
        P.chain k n z - P.chain 1 n z - bd R n (P.chain 1 (n + 1) (w k⁻¹)) +
          (P.chain 1 n z - bd R n V0) := by rw [map_add]; abel
    rw [e2]; exact h5

/-- Right-shrink transfer `(I, J) → (I, I)` in `strataDiagram` is a quasi-isomorphism in all degrees. -/
theorem rightShrink_quasiIso_strata (D : Set S)
    (hU : GA.UnitsAt (closedAtlas SA hv s1).lab R)
    (I J : Finset ι) (hIJ : I ⊆ J)
    (x1 : ↥(closedStratum SA.baseStrata s1))
    (hxI : x1 ∈ (closedAtlas SA hv s1).regularImage I)
    (hxJ : x1 ∈ (closedAtlas SA hv s1).regularImage J) :
    HA.isQuasiIso ((strataDiagram SA hv s1 R D hU (ptK x1)).map
      hIJ (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ) := by
  let A1 := closedAtlas SA hv s1
  let m0 : ℤ := SA.baseStrata.dim s1 + (GA.dimE SA.atlas.lab Finset.univ : ℤ)
  refine isQuasiIso_smul_regrade_of_bijective R m0
    (VA.transitionWeight A1.lab R hU J I) (VA.transitionWeight_unit A1.lab R hU J I)
    (strataChainTransfer SA hv s1 R D I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ (ptK x1))
    (fun n => ?_)
  obtain ⟨e⟩ := obsLine_free A1.lab Finset.univ R
  let θ : Module.Dual R (GA.ObsLine A1.lab Finset.univ R) ≃ₗ[R] R :=
    e.symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R)
  have hu := unit_card A1 R hU
  let raw := strataRawTransfer SA hv s1 R D I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ (ptK x1)
  let tw := strataChainTransfer SA hv s1 R D I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ (ptK x1)
  let inJ := fixedIncl R A1.lab Finset.univ _ (strataChainAct SA hv s1 R D I J (ptK x1)) θ
  let inI := fixedIncl R A1.lab Finset.univ _ (strataChainAct SA hv s1 R D I I (ptK x1)) θ
  let avJ := fixedAvg R A1.lab Finset.univ _ (strataChainAct SA hv s1 R D I J (ptK x1)) θ
    (strataChainAct_mul SA hv s1 R D I J (ptK x1)) hu
  let avI := fixedAvg R A1.lab Finset.univ _ (strataChainAct SA hv s1 R D I I (ptK x1)) θ
    (strataChainAct_mul SA hv s1 R D I I (ptK x1)) hu
  have hn1 : tw ≫ inI = inJ ≫ raw :=
    fixedIncl_naturality R A1.lab Finset.univ _ _ _ _ raw θ
      (strataChain_natural SA hv s1 R D I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ (ptK x1))
  have hn2 : avJ ≫ tw = raw ≫ avI :=
    fixedAvg_naturality R A1.lab Finset.univ _ _ _ _ raw θ
      (strataChainAct_mul SA hv s1 R D I J (ptK x1)) hu
      (strataChain_natural SA hv s1 R D I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ (ptK x1))
      (strataChainAct_mul SA hv s1 R D I I (ptK x1))
  have hiaJ : inJ ≫ avJ = 𝟙 _ := fixedIncl_avg R A1.lab Finset.univ _ _ θ
    (strataChainAct_mul SA hv s1 R D I J (ptK x1)) hu
  have hiaI : inI ≫ avI = 𝟙 _ := fixedIncl_avg R A1.lab Finset.univ _ _ θ
    (strataChainAct_mul SA hv s1 R D I I (ptK x1)) hu
  have happ : ∀ {P Q S' : ChainComplex (ModuleCat.{0} R) ℕ} (f : P ⟶ Q) (g : Q ⟶ S')
      (v : P.homology n), HomologicalComplex.homologyMap g n
        (HomologicalComplex.homologyMap f n v) = HomologicalComplex.homologyMap (f ≫ g) n v := by
    intro P Q S' f g v; rw [HomologicalComplex.homologyMap_comp]; rfl
  have hid : ∀ {P : ChainComplex (ModuleCat.{0} R) ℕ} (v : P.homology n),
      HomologicalComplex.homologyMap (𝟙 P) n v = v := by
    intro P v; rw [HomologicalComplex.homologyMap_id]; rfl
  have hmJ : Set.MapsTo (iotaStrata SA hv s1 D I J) (stratZset SA hv s1 D I J x1)ᶜ
      (strataSupport SA hv s1 D I J (ptK x1))ᶜ := fun _ h => h
  have hmI : Set.MapsTo (iotaStrata SA hv s1 D I I) (stratZset SA hv s1 D I I x1)ᶜ
      (strataSupport SA hv s1 D I I (ptK x1))ᶜ := fun _ h => h
  have hbJ := iota_bij_strata SA hv s1 R D I J hIJ x1 n hmJ
  have hbI := iota_bij_strata SA hv s1 R D I I (Finset.Subset.refl I) x1 n hmI
  have hpi : Set.MapsTo (stratPiS SA hv s1 D I J hIJ) (stratZset SA hv s1 D I J x1)ᶜ
      (stratZset SA hv s1 D I I x1)ᶜ := fun w hw h =>
    hw ((piS_mem_zset A1 I J hIJ x1 ⟨w.val.val, w.property⟩).1 h)
  have htau : ∀ g, Set.MapsTo (stratTauS SA hv s1 D I J g) (stratZset SA hv s1 D I J x1)ᶜ
      (stratZset SA hv s1 D I J x1)ᶜ := fun g w hw h =>
    hw ((tau_mem_zset A1 I J x1 g ⟨w.val.val, w.property⟩).1 h)
  have heps : ∀ g, Set.MapsTo (stratEpsS SA hv s1 D I J J g) (stratZset SA hv s1 D I J x1)ᶜ
      (stratZset SA hv s1 D I J x1)ᶜ := fun g w hw h =>
    hw ((eps_mem_zset A1 I J J x1 g ⟨w.val.val, w.property⟩).1 h)
  obtain ⟨hsurj, heact, hker⟩ :=
    slice_core_strata SA hv s1 R D hU I J hIJ x1 hxI hxJ n hpi htau heps
  have hraw_eq : ∀ y, HomologicalComplex.homologyMap raw n
      (Hm R (stratZset SA hv s1 D I J x1)ᶜ _ (iotaStrata SA hv s1 D I J) hmJ n y) =
      Hm R (stratZset SA hv s1 D I I x1)ᶜ _ (iotaStrata SA hv s1 D I I) hmI n
        (Hm R _ _ (stratPiS SA hv s1 D I J hIJ) hpi n y) := by
    intro y
    have hdm : Set.MapsTo (strataDeformMap SA hv s1 D I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ)
        (strataSupport SA hv s1 D I J (ptK x1))ᶜ (strataSupport SA hv s1 D I I (ptK x1))ᶜ :=
      fun p hp h => hp ((VA.deformMap_mem_supp_iff A1 I J _ _ hIJ _ p.val).1 h)
    change Hm R _ _ (strataDeformMap SA hv s1 D I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ)
      hdm n (Hm R _ _ (iotaStrata SA hv s1 D I J) hmJ n y) = _
    rw [Hm_comp, Hm_comp]
    exact Hm_congr _ _ _ _ _ _ (fun _ => rfl) n y
  have hrs : Function.Surjective (HomologicalComplex.homologyMap raw n) := by
    intro y
    obtain ⟨y0, hy0⟩ := hbI.2 y
    obtain ⟨y1, hy1⟩ := hsurj y0
    exact ⟨Hm R _ _ (iotaStrata SA hv s1 D I J) hmJ n y1, by rw [hraw_eq, hy1]; exact hy0⟩
  refine ⟨?_, fun z => ?_⟩
  swap
  · obtain ⟨w, hw⟩ := hrs (HomologicalComplex.homologyMap inI n z)
    refine ⟨HomologicalComplex.homologyMap avJ n w, ?_⟩
    change HomologicalComplex.homologyMap tw n (HomologicalComplex.homologyMap avJ n w) = z
    refine (happ avJ tw w).trans ?_
    rw [hn2]
    refine (happ raw avI w).symm.trans ?_
    rw [hw]
    refine (happ inI avI z).trans ?_
    rw [hiaI]; exact hid z
  refine (injective_iff_map_eq_zero (HomologicalComplex.homologyMap tw n).hom).2 fun v hv0 => ?_
  change HomologicalComplex.homologyMap tw n v = 0 at hv0
  let u := HomologicalComplex.homologyMap inJ n v
  have hru : HomologicalComplex.homologyMap raw n u = 0 := by
    refine (happ inJ raw v).trans ?_
    rw [← hn1]
    refine (happ tw inI v).symm.trans ?_
    rw [hv0, map_zero]
  obtain ⟨u', hu'⟩ := hbJ.2 u
  have hinv : ∀ g, Hm R (stratZset SA hv s1 D I J x1)ᶜ (stratZset SA hv s1 D I J x1)ᶜ
      (stratTauS SA hv s1 D I J g) (htau g) n u' = u' := by
    intro g
    let gh := gext A1.lab (J \ I) g
    let χ := obsC R A1.lab (J \ I) g⁻¹
    have hdual : ∀ l, VA.dualObs R A1.lab Finset.univ gh l = χ • l := by
      intro l; apply LinearMap.ext; intro o
      have hinvg : gh⁻¹ = gext A1.lab (J \ I) g⁻¹ :=
        inv_eq_of_mul_eq_one_right (by dsimp [gh]; rw [← gext_mul, mul_inv_cancel, gext_one])
      have ho : (GA.obsLineAction (R := R) A1.lab Finset.univ gh⁻¹).hom o = χ • o := by
        rw [hinvg]; exact obs_univ (R := R) A1.lab (J \ I) g⁻¹ o
      change l ((GA.obsLineAction (R := R) A1.lab Finset.univ gh⁻¹).hom o) = χ • l o
      rw [ho, map_smul]
    have hchain : ∀ (k : ℕ) (y : (strataChains SA hv s1 R D I J (ptK x1)).X k),
        inJ.f k y = χ • (inJ ≫ strataChainAct SA hv s1 R D I J (ptK x1) gh).f k y := by
      intro k y
      have hfix := VA.fixedVal_invariant R A1.lab Finset.univ _
        (strataChainAct SA hv s1 R D I J (ptK x1)) k y gh
      have hmap : VA.diagonal R A1.lab Finset.univ _
          (strataChainAct SA hv s1 R D I J (ptK x1)) k gh =
          χ • TensorProduct.map ((strataChainAct SA hv s1 R D I J (ptK x1) gh).f k).hom
            LinearMap.id := by
        rw [← TensorProduct.map_smul_right]; unfold VA.diagonal; congr 1; exact LinearMap.ext hdual
      rw [hmap] at hfix
      have h2 := congrArg (untwist R θ ((singularPair R (strataSupport SA hv s1 D I J (ptK x1))ᶜ).X k)) hfix
      rw [LinearMap.smul_apply, map_smul, untwist_map] at h2
      exact h2.symm
    have hHm : HomologicalComplex.homologyMap inJ n v =
        χ • HomologicalComplex.homologyMap (inJ ≫ strataChainAct SA hv s1 R D I J (ptK x1) gh) n v :=
      homologyMap_of_smul _ inJ χ hchain n v
    have hdm : Set.MapsTo (strataAct SA hv s1 D I J gh)
        (strataSupport SA hv s1 D I J (ptK x1))ᶜ (strataSupport SA hv s1 D I J (ptK x1))ᶜ :=
      fun p hp h => hp ((VA.deformAct_mem_supp_iff A1 I J gh _ p.val).1 h)
    have hAct : ∀ a, HomologicalComplex.homologyMap (strataChainAct SA hv s1 R D I J (ptK x1) gh) n a =
        Hm R _ _ (strataAct SA hv s1 D I J gh) hdm n a := fun _ => rfl
    have hsl : Hm R _ _ (strataAct SA hv s1 D I J gh) hdm n
          (Hm R (stratZset SA hv s1 D I J x1)ᶜ _ (iotaStrata SA hv s1 D I J) hmJ n u') =
        Hm R (stratZset SA hv s1 D I J x1)ᶜ _ (iotaStrata SA hv s1 D I J) hmJ n
          (Hm R _ _ (stratTauS SA hv s1 D I J g) (htau g) n
            (Hm R _ _ (stratEpsS SA hv s1 D I J J g) (heps g) n u')) := by
      rw [Hm_comp, Hm_comp, Hm_comp]
      exact Hm_congr _ _ _ _ _ _ (fun _ => rfl) n u'
    have hc1 : χ * obsC R A1.lab (J \ I) g = 1 := by
      have := obsC_inv (R := R) A1.lab (J \ I) g⁻¹
      rwa [inv_inv] at this
    apply hbJ.1
    change Hm R (stratZset SA hv s1 D I J x1)ᶜ _ (iotaStrata SA hv s1 D I J) hmJ n
        (Hm R _ _ (stratTauS SA hv s1 D I J g) (htau g) n u') =
      Hm R (stratZset SA hv s1 D I J x1)ᶜ _ (iotaStrata SA hv s1 D I J) hmJ n u'
    have h3 : u = χ • HomologicalComplex.homologyMap (strataChainAct SA hv s1 R D I J (ptK x1) gh) n u :=
      hHm.trans (congrArg (χ • ·) (happ inJ _ v).symm)
    rw [hAct, ← hu'] at h3
    change Hm R (stratZset SA hv s1 D I J x1)ᶜ _ (iotaStrata SA hv s1 D I J) hmJ n u' =
      χ • Hm R _ _ (strataAct SA hv s1 D I J gh) hdm n
        (Hm R (stratZset SA hv s1 D I J x1)ᶜ _ (iotaStrata SA hv s1 D I J) hmJ n u') at h3
    rw [hsl, heact g u', map_smul, map_smul, smul_smul, hc1, one_smul] at h3
    exact h3.symm
  have hpu : Hm R _ _ (stratPiS SA hv s1 D I J hIJ) hpi n u' = 0 := by
    apply hbI.1
    change Hm R (stratZset SA hv s1 D I I x1)ᶜ _ (iotaStrata SA hv s1 D I I) hmI n
      (Hm R _ _ (stratPiS SA hv s1 D I J hIJ) hpi n u') =
      Hm R (stratZset SA hv s1 D I I x1)ᶜ _ (iotaStrata SA hv s1 D I I) hmI n 0
    rw [map_zero, ← hraw_eq]
    have hu'' : Hm R (stratZset SA hv s1 D I J x1)ᶜ _ (iotaStrata SA hv s1 D I J) hmJ n u' = u := hu'
    rw [hu'', hru]
  have hu0 : u = 0 := by rw [← hu', hker u' hinv hpu, map_zero]
  have : HomologicalComplex.homologyMap avJ n u = v := by
    refine (happ inJ avJ v).trans ?_; rw [hiaJ]; exact hid v
  rw [← this, hu0, map_zero]

/-- For any subset `D : Set S`, any `x1 : ↥(closedStratum SA.baseStrata s1)`, and any
`I` with `x1 ∈ (closedAtlas SA hv s1).regularImage I`, the vertex inclusion
`HA.vertexIncl (strataDiagram SA hv s1 R D hU (ptK x1)) I` is a quasi-isomorphism. -/
theorem strata_vertexIncl_quasiIso (D : Set S)
    (hU : GA.UnitsAt (closedAtlas SA hv s1).lab R)
    (x1 : ↥(closedStratum SA.baseStrata s1))
    (I : Finset ι) (hI : x1 ∈ (closedAtlas SA hv s1).regularImage I) :
    HA.isQuasiIso (HA.vertexIncl (strataDiagram SA hv s1 R D hU (ptK x1)) I) := by
  let A1 := closedAtlas SA hv s1
  let Diag := strataDiagram SA hv s1 R D hU (ptK x1)
  let T : Set (Finset ι) := {K | x1 ∈ A1.regularImage K}
  obtain ⟨J_max, hJ_good, hJ_max⟩ :=
    ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.GoodMax.exists_largest A1 x1
  have hJ_mem : J_max ∈ T :=
    ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.GoodMax.regularImage_of_good A1 hJ_good
  have hJ_top : ∀ a ∈ T, a ≤ J_max := fun a ha =>
    hJ_max a (ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.GoodMax.good_of_regularImage A1 ha)
  have hT_conv : ∀ a b c : Finset ι, a ∈ T → c ∈ T → a ≤ b → b ≤ c → b ∈ T := fun a b c ha hc hab hbc =>
    ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.GoodMax.regularImage_of_good A1
      (ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.GoodConvex.good_convex A1 hab hbc
        (ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.GoodMax.good_of_regularImage A1 ha)
        (ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.GoodMax.good_of_regularImage A1 hc))
  have hOff : ∀ (a b : Finset ι) (hab : a ≤ b), (a ∉ T ∨ b ∉ T) →
      ∀ q : ℤ, Subsingleton ((Diag.obj a b hab).homology q) := by
    intro a b hab hoff q
    refine strataDiagram_off_subsingleton SA hv s1 R D hU a b hab x1 ?_ q
    intro hmem
    rcases hoff with ha | hb
    · exact ha hmem.1
    · exact hb hmem.2
  have hOn : ∀ (a b c e : Finset ι) (hab : a ≤ b) (hce : c ≤ e) (l : a ≤ c) (r : e ≤ b),
      a ∈ T → b ∈ T → c ∈ T → e ∈ T → HA.isQuasiIso (Diag.map hab hce l r) := by
    intro a b c e hab hce l r ha hb hc he
    have hfac : Diag.map hab hce l r =
        Diag.map hab (hce.trans r) l le_rfl ≫ Diag.map (hce.trans r) hce le_rfl r :=
      (Diag.map_comp hab (hce.trans r) hce l le_rfl le_rfl r).symm
    have hLG : HA.isQuasiIso (Diag.map hab (hce.trans r) l le_rfl) := by
      have h1 := leftGrow_quasiIso_strata SA hv s1 R D hU a b hab x1 ha
      have h2 := leftGrow_quasiIso_strata SA hv s1 R D hU c b (hce.trans r) x1 hc
      have hcomp := Diag.map_comp hab (hce.trans r) le_rfl l le_rfl (hce.trans r) le_rfl
      intro q
      have hbij : Function.Bijective
          ((HomologicalComplex.homologyMap (Diag.map (hce.trans r) le_rfl (hce.trans r) le_rfl) q).hom ∘
            (HomologicalComplex.homologyMap (Diag.map hab (hce.trans r) l le_rfl) q).hom) := by
        have hcompH : HomologicalComplex.homologyMap (Diag.map hab (hce.trans r) l le_rfl) q ≫
            HomologicalComplex.homologyMap (Diag.map (hce.trans r) le_rfl (hce.trans r) le_rfl) q =
            HomologicalComplex.homologyMap (Diag.map hab le_rfl hab le_rfl) q := by
          rw [← HomologicalComplex.homologyMap_comp, hcomp]
        have hfn :
            (HomologicalComplex.homologyMap (Diag.map (hce.trans r) le_rfl (hce.trans r) le_rfl) q).hom ∘
            (HomologicalComplex.homologyMap (Diag.map hab (hce.trans r) l le_rfl) q).hom =
            (HomologicalComplex.homologyMap (Diag.map hab le_rfl hab le_rfl) q).hom := by
          funext z; exact congrArg (fun m => m.hom z) hcompH
        rw [hfn]; exact h1 q
      exact (Function.Bijective.of_comp_iff' (h2 q) _).mp hbij
    have hRS : HA.isQuasiIso (Diag.map (hce.trans r) hce le_rfl r) := by
      have h1 := rightShrink_quasiIso_strata SA hv s1 R D hU c b (hce.trans r) x1 hc hb
      have h2 := rightShrink_quasiIso_strata SA hv s1 R D hU c e hce x1 hc he
      have hcomp := Diag.map_comp (hce.trans r) hce le_rfl le_rfl r le_rfl hce
      intro q
      have hbij : Function.Bijective
          ((HomologicalComplex.homologyMap (Diag.map hce le_rfl le_rfl hce) q).hom ∘
            (HomologicalComplex.homologyMap (Diag.map (hce.trans r) hce le_rfl r) q).hom) := by
        have hcompH : HomologicalComplex.homologyMap (Diag.map (hce.trans r) hce le_rfl r) q ≫
            HomologicalComplex.homologyMap (Diag.map hce le_rfl le_rfl hce) q =
            HomologicalComplex.homologyMap (Diag.map (hce.trans r) le_rfl le_rfl (hce.trans r)) q := by
          rw [← HomologicalComplex.homologyMap_comp, hcomp]
        have hfn :
            (HomologicalComplex.homologyMap (Diag.map hce le_rfl le_rfl hce) q).hom ∘
            (HomologicalComplex.homologyMap (Diag.map (hce.trans r) hce le_rfl r) q).hom =
            (HomologicalComplex.homologyMap (Diag.map (hce.trans r) le_rfl le_rfl (hce.trans r)) q).hom := by
          funext z; exact congrArg (fun m => m.hom z) hcompH
        rw [hfn]; exact h1 q
      exact (Function.Bijective.of_comp_iff' (h2 q) _).mp hbij
    intro q
    rw [hfac, HomologicalComplex.homologyMap_comp]
    exact (hRS q).comp (hLG q)
  exact DiagQiso.vertexIncl_quasiIso_of_convex_top Diag T J_max hJ_mem hJ_top hT_conv hOff hOn I hI

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.QuotQiso

end
