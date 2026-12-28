import ImplicitAtlas.Specs.Full.SA.CylinderTopComparison
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry.Homotopy
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry.Transfer

/-!
# Slice chart and inward-time comparison at an end of the cylinder

At a boundary point `y` of `X_I^reg` over a zero `(b₀, t₀)` of the collared section, a slice solver
for the section equation yields a boundary collar, an interior chart near `y`, and an explicit
homotopy relating the boundary and interior charts. Combining this with `BoundaryValues` and
`CompareFrames` gives `endFrame`: the boundary frame at `t₀` is the canonical frame of `s₀` with
sign `(if t₀ = 0 then 1 else -1) * (-1)^(n + r)`.
-/

open CategoryTheory TopologicalSpace Opposite Bundle Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.SA
open ImplicitAtlas.Specs.Full.SA.CylinderTopComparison
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.GA.Impl.ReliefStalk ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Compare
open scoped Manifold ContDiff TensorProduct
noncomputable section

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry

/-- Congruence for dependent orientation maps along a definitional base-point equality, avoiding
kernel unfolding of `orientationMap` and `ShortComplex.homologyData`. -/
private lemma orient_eq_base {B α : Type} {P : B → Type}
    (f : ∀ b : B, P b → α) {b₁ b₂ : B} (hb : b₁ = b₂)
    {p₁ : P b₁} {p₂ : P b₂} (hp : HEq p₁ p₂) : f b₁ p₁ = f b₂ p₂ := by
  subst hb
  cases hp
  rfl

/-- Abstract wrapper for surjectivity of the open-inclusion `pointMap`, preventing the Lean 4
kernel from unfolding the concrete atlas product space during `pointMap_bijective` reduction. -/
private theorem pointMap_surj_open (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    [T2Space X] (U : Opens X) (x : X) (hx : x ∈ U) (k : ℕ)
    (hincl : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X)) {⟨x, hx⟩}ᶜ {x}ᶜ) :
    Function.Surjective (HA.pointMap R (⟨x, hx⟩ : ↥U) x k
      ⟨Subtype.val, continuous_subtype_val⟩ hincl) :=
  (HA.Impl.LocalCross.pointMap_bijective R ⟨Subtype.val, continuous_subtype_val⟩
    U.isOpen.isOpenEmbedding_subtypeVal ⟨x, hx⟩ x rfl k hincl).2

/-- At either end `t₀ ∈ {0, 1}` of the collared cylinder, the boundary frame equals the canonical
frame of the collar section `s₀` multiplied by `(if t₀ = 0 then 1 else -1) * (-1)^(n + r)`. -/
theorem endFrame (R : Type) [CommRing R]
    {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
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
    [CompactSpace ↥(famZeros S)]
    (hv : (famPre S φ).Valid
      ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r))
    (boundary : BoundaryValues) (compare : CompareFrames)
    (l : HA.RelativeShuffleLeibniz R)
    (O : GA.OrientationSystem ↥(famZeros S) R) (θ : CylFibreComparison R S O)
    (e : GA.OrientationIdentification (boundaryAtlas S φ hv) R O)
    (hStalk : IsCylStalkComparison R S O θ) (hInt : IsCylInteriorFrame R S φ hv l O θ e)
    (hCompat : GA.CompatibleIdentification (boundaryAtlas S φ hv) R O e)
    (t₀ : Set.Icc (0:ℝ) 1) (ht₀ : t₀.val = 0 ∨ t₀.val = 1) (s₀ : VFC.Sec n r E)
    (hcol : ∀ (b : B) (x : ℝ), 0 ≤ x → x ≤ 1/4 → S (b, endTau t₀ x) = s₀ b) :
    IsCylEndFrame R S φ hv l t₀ ((if t₀.val = 0 then 1 else -1) * (-1)^(n+r)) O θ e := by
  classical
  intro I x hx0 y p e₀ _ hx M hyM _ ψ _ h0 hbase heq ιM hιM χ hχ hincl hchart k h1 h2 t w ε a ha
  have hpt : cylPoint S φ hv I y.val = ((x.val.1, t₀), 0) :=
    end_point_eq S φ hv I x t₀ hx0 y.val p
  refine (end_data S φ hv I x t₀ hx0 y.val p e₀ hx ht₀ s₀ hcol).elim fun d => ?_
  let δ : ℝ := d.δ
  have hδ : 0 < δ := d.hδ
  have hτ : (0:ℝ) < δ/2 := half_pos hδ
  have hn0δ : ‖(0 : VFC.Rn r)‖ < δ := d.hn0δ
  let V : Set (GA.BoundaryRegular (boundaryAtlas S φ hv) I) := endBd S φ hv d
  have hVo : IsOpen V := isOpen_endBd S φ hv d
  let GC : C(↥V × unitInterval, (boundaryAtlas S φ hv).Regular I) := endG S φ hv d
  have hG0 : ∀ w : ↥V, GC (w, 0) = w.1.val := endG_zero S φ hv d
  let σ : C((boundaryAtlas S φ hv).Regular I, ℝ) := endSigma S φ hv
  have hσG : ∀ (w : ↥V) (s : unitInterval), σ (GC (w, s)) = δ/2 * s.1 := endSigma_G S φ hv d
  have hσB : ∀ z ∈ bdSet (boundaryAtlas S φ hv) I, σ z = 0 := endSigma_bd S φ hv
  have hGinj : Function.Injective GC := endG_injective S φ hv d
  have hcy : endCz S φ hv x t₀ y.val = endBase φ I x.val.1 := by
    show endCoords φ I x.val.1 t₀ (cylPoint S φ hv I y.val) = _
    rw [hpt]
    refine Prod.ext rfl ?_
    show endSig t₀ t₀ = 0
    unfold endSig
    rw [sub_self, abs_zero]
  have hyV : y ∈ V := by
    refine ⟨?_, ?_⟩
    · show (cylPoint S φ hv I y.val).1.1 ∈ (chartAt (VFC.Rn n) x.val.1).source
      rw [hpt]
      exact mem_chart_source _ _
    · show dist (endCz S φ hv x t₀ y.val) (endBase φ I x.val.1) < d.δ
      rw [hcy, dist_self]
      exact d.hδ
  let yV : ↥V := ⟨y, hyV⟩
  refine (end_germ R S O θ hStalk x t).elim fun W h => h.elim fun hbW h =>
    h.elim fun a' hW => ?_
  refine (boundary R (boundaryAtlas S φ hv) O e hCompat I (preOpen (cylZeroBase S) W) a' x
    hbW y p w V hVo yV rfl GC hG0 σ (δ/2) hτ hσG hσB hGinj).elim fun m h => h.elim fun hm h =>
    h.elim fun W' h => h.elim fun hyW' h => h.elim fun α h => ?_
  have hX := h.1
  have hint := h.2
  refine (endG_time S φ hv d W' yV hyW').elim fun μ hμ => ?_
  have hμ0 : μ ≠ 0 := hμ.1
  have hμ1 : μ ≠ 1 := hμ.2.1
  have hμpos : 0 < (μ:ℝ) := hμ.2.2.1
  have hμU : GC (yV, μ) ∈ W' := hμ.2.2.2.2
  have hτμ0 : 0 ≤ δ/2 * (μ:ℝ) := (d.hτs μ).1
  have hτμpos : 0 < δ/2 * (μ:ℝ) := mul_pos hτ hμpos
  have hτμ : δ/2 * (μ:ℝ) ≤ 1/16 := (d.hτs μ).2.trans (by
    show d.δ/2 ≤ 1/16
    linarith [d.hδ8])
  have hS0 : S (x.val.1, endTau t₀ (δ/2 * (μ:ℝ))) = 0 :=
    (d.hcol x.val.1 _ hτμ0 (by linarith)).trans d.h00
  let xμ : ↥(famZeros S) := ⟨(x.val.1, endTau t₀ (δ/2 * (μ:ℝ))), hS0⟩
  have hGy : ∀ s : unitInterval, cylPoint S φ hv I (GC (yV, s)) =
      ((x.val.1, endTau t₀ (δ/2 * (s:ℝ))), 0) := endG_base S φ hv d yV hcy
  have p' : GA.Foot (boundaryAtlas S φ hv).transitions ∅ I (GC (yV, μ)).val
      ((boundaryAtlas S φ hv).base xμ) := mk_foot S φ hv I xμ (GC (yV, μ)) (hGy μ)
  have hnb : (GC (yV, μ)).val ∉ (boundaryAtlas S φ hv).charts.bd I := by
    rw [mem_bd_iff S φ hv I, hGy μ]
    show ¬((endTau t₀ (δ/2 * (μ:ℝ))).val = 0 ∨ (endTau t₀ (δ/2*(μ:ℝ))).val = 1)
    have hv' : (endTau t₀ (δ/2 * (μ:ℝ))).val = t₀.val + endEps t₀ * (δ/2 * (μ:ℝ)) :=
      endTau_collar S φ d μ
    rw [hv']
    unfold endEps
    rcases d.ht₀ with h | h
    · rw [if_pos h, h]
      rintro (h' | h') <;> linarith
    · rw [if_neg (by rw [h]; exact one_ne_zero), h]
      rintro (h' | h') <;> linarith
  let t' : O.fiber xμ := HA.openGerm O.openModule (preOpen (cylZeroBase S) W) xμ hbW a'
  have hθ : θ xμ t' = θ x t := hW.2 _ hS0
  let M' : Opens (VFC.Rn r × (boundaryAtlas S φ hv).Regular I) := endDom S φ hv d
  let ψ' : C(↥M', (B × Set.Icc (0:ℝ) 1) × Obs (famDim φ) I) := endPsi S φ hv d
  have hψ'o : Topology.IsOpenEmbedding ψ' := endPsi_isOpenEmbedding S φ hv d
  have hm₀' : ((0 : VFC.Rn r), GC (yV, μ)) ∈ M' := endG_mem_dom S φ hv d yV hcy μ
  have h0' : ∀ m : ↥M', m.val.1 = 0 → ψ' m = cylPoint S φ hv I m.val.2 := endPsi_zero S φ hv d
  let χ' : C(↥M', (VFC.Rn n × VFC.Rn 1) × GA.E (boundaryAtlas S φ hv).lab I) :=
    endChi S φ hv d (xμ.val.2 : ℝ)
  have hincl' : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ :
      C(↥M', VFC.Rn r × (boundaryAtlas S φ hv).Regular I))
      {(⟨(0, GC (yV, μ)), hm₀'⟩ : ↥M')}ᶜ
      {((0 : VFC.Rn r), GC (yV, μ))}ᶜ := fun m hm h => hm (Subtype.ext h)
  have hchart' : Set.MapsTo χ' {(⟨(0, GC (yV, μ)), hm₀'⟩ : ↥M')}ᶜ
      {(((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : GA.E (boundaryAtlas S φ hv).lab I))}ᶜ :=
    endChi_mapsTo S φ hv d _ hm₀' xμ.val.2 (hGy μ)
  have hk' : n + 1 + GA.dimE (boundaryAtlas S φ hv).lab I = r + (m+1) := by
    have hd' : (Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) = n + 1 := by
      simp
    have := hm
    unfold GA.regDim at this
    omega
  have h1' : r + GA.regDim (boundaryAtlas S φ hv) I = r + (m+1) := by rw [hm]
  have hsurj := pointMap_surj_open R M' ((0 : VFC.Rn r), GC (yV, μ)) hm₀' (r + (m + 1)) hincl'
  have hxμ : xμ.val.1 ∈ e₀.baseSet := hx
  refine (hsurj (HA.relCast R (congrArg (HA.pointH R ((0 : VFC.Rn r), GC (yV, μ))) h1')
    (HA.pointCross R l (0 : VFC.Rn r) (GC (yV, μ)) r (GA.regDim (boundaryAtlas S φ hv) I)
      (HA.relCast R (vectorOrientation_eq R r (VFC.Rn r))
          (orientationMap R r (e₀.continuousLinearEquivAt ℝ xμ.val.1 hxμ) ε) ⊗ₜ[R]
        (eqToHom (GA.chartLine_of_not_bd (boundaryAtlas S φ hv) I (GC (yV, μ)) hnb R)).hom
          (e I xμ (GC (yV, μ)) p' t' w))))).elim fun aI haI0 => ?_
  have hint0 := hInt I xμ (GC (yV, μ)) p' hnb e₀ hxμ M' hm₀' ψ' hψ'o h0'
    (endPsi_base S φ hv d) (endQm_eq S φ hv d) ⟨Subtype.val, continuous_subtype_val⟩ (fun _ => rfl)
    χ' (fun _ => rfl) hincl' hchart' (r + (m+1)) h1' hk' t' w ε aI haI0
  have hε_eq : HA.relCast R (vectorOrientation_eq R r (VFC.Rn r))
        (orientationMap R r (e₀.continuousLinearEquivAt ℝ xμ.val.1 hxμ) ε) =
      HA.relCast R (vectorOrientation_eq R r (VFC.Rn r))
        (orientationMap R r (e₀.continuousLinearEquivAt ℝ x.val.1 hx) ε) :=
    orient_eq_base (P := fun b => PLift (b ∈ e₀.baseSet) × vectorOrientation R r (E b))
      (fun b q => HA.relCast R (vectorOrientation_eq R r (VFC.Rn r))
        (orientationMap R r (e₀.continuousLinearEquivAt ℝ b q.1.down) q.2))
      (rfl : xμ.val.1 = x.val.1) (p₁ := (⟨hxμ⟩, ε)) (p₂ := (⟨hx⟩, ε)) HEq.rfl
  have haI := haI0.trans (congrArg (fun z =>
    HA.relCast R (congrArg (HA.pointH R ((0 : VFC.Rn r), GC (yV, μ))) h1')
      (HA.pointCross R l (0 : VFC.Rn r) (GC (yV, μ)) r (GA.regDim (boundaryAtlas S φ hv) I)
        (z ⊗ₜ[R]
          (eqToHom (GA.chartLine_of_not_bd (boundaryAtlas S φ hv) I (GC (yV, μ)) hnb R)).hom
            (e I xμ (GC (yV, μ)) p' t' w)))) hε_eq)
  have ho_eq : HA.relCast R (vectorOrientation_eq R n (VFC.Rn n))
        (orientationMap R n
          ((trivializationAt (VFC.Rn n) (TangentFibre n B) xμ.val.1).continuousLinearEquivAt
            ℝ xμ.val.1 (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n)
              (TangentFibre n B) xμ.val.1))
          (θ xμ t' ε)) =
      HA.relCast R (vectorOrientation_eq R n (VFC.Rn n))
        (orientationMap R n
          ((trivializationAt (VFC.Rn n) (TangentFibre n B) x.val.1).continuousLinearEquivAt
            ℝ x.val.1 (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n)
              (TangentFibre n B) x.val.1))
          (θ x t ε)) :=
    orient_eq_base (P := fun b => vectorOrientation R n (TangentFibre n B b))
      (fun b q => HA.relCast R (vectorOrientation_eq R n (VFC.Rn n))
        (orientationMap R n
          ((trivializationAt (VFC.Rn n) (TangentFibre n B) b).continuousLinearEquivAt ℝ b
            (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B) b))
          q))
      (rfl : xμ.val.1 = x.val.1) (heq_of_eq (congrArg (fun g => g ε) hθ))
  have hgen1 : HA.relCast R (vectorOrientation_eq R 1 (VFC.Rn 1)) (standardGenerator R 1) =
      gen1 R := rfl
  have hint' := (hint0.trans (congrArg (fun z =>
    HA.relCast R (congrArg (HA.pointH R
      (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : GA.E (boundaryAtlas S φ hv).lab I))) hk')
      (HA.pointCross R l ((0 : VFC.Rn n), (0 : VFC.Rn 1)) (0 : GA.E (boundaryAtlas S φ hv).lab I)
        (n + 1) (GA.dimE (boundaryAtlas S φ hv).lab I)
        (HA.pointCross R l (0 : VFC.Rn n) (0 : VFC.Rn 1) n 1
          (z ⊗ₜ[R] HA.relCast R (vectorOrientation_eq R 1 (VFC.Rn 1)) (standardGenerator R 1)) ⊗ₜ[R]
          w))) ho_eq)).trans (congrArg (fun g =>
    HA.relCast R (congrArg (HA.pointH R
      (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : GA.E (boundaryAtlas S φ hv).lab I))) hk')
      (HA.pointCross R l ((0 : VFC.Rn n), (0 : VFC.Rn 1)) (0 : GA.E (boundaryAtlas S φ hv).lab I)
        (n + 1) (GA.dimE (boundaryAtlas S φ hv).lab I)
        (HA.pointCross R l (0 : VFC.Rn n) (0 : VFC.Rn 1) n 1
          (HA.relCast R (vectorOrientation_eq R n (VFC.Rn n))
            (orientationMap R n
              ((trivializationAt (VFC.Rn n) (TangentFibre n B) x.val.1).continuousLinearEquivAt
                ℝ x.val.1 (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n)
                  (TangentFibre n B) x.val.1))
              (θ x t ε)) ⊗ₜ[R] g) ⊗ₜ[R] w))) hgen1)
  let εo : HA.pointH R (0 : VFC.Rn r) r :=
    HA.relCast R (vectorOrientation_eq R r (VFC.Rn r))
      (orientationMap R r (e₀.continuousLinearEquivAt ℝ x.val.1 hx) ε)
  let o : HA.pointH R (0 : VFC.Rn n) n :=
    HA.relCast R (vectorOrientation_eq R n (VFC.Rn n))
      (orientationMap R n
        ((trivializationAt (VFC.Rn n) (TangentFibre n B) x.val.1).continuousLinearEquivAt ℝ x.val.1
          (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B) x.val.1))
        (θ x t ε))
  let jV : C(↥V, GA.BoundaryRegular (boundaryAtlas S φ hv) I) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  have hψsrc : ∀ q : ↥M, (ψ q).1 ∈ (chartAt (VFC.Rn n) x.val.1).source := fun q => (hbase q).2
  have hκc : Continuous fun q : ↥M =>
      (((chartAt (VFC.Rn n) x.val.1 (ψ q).1, (ψ q).2), (0:ℝ)) :
        (VFC.Rn n × Obs (famDim φ) I) × ℝ) :=
    (((chartAt (VFC.Rn n) x.val.1).continuousOn.comp_continuous
      (continuous_fst.comp ψ.continuous) hψsrc).prod_mk
        (continuous_snd.comp ψ.continuous)).prod_mk continuous_const
  let Mδ : Set ↥M := {q | dist (((chartAt (VFC.Rn n) x.val.1 (ψ q).1, (ψ q).2), (0:ℝ)) :
      (VFC.Rn n × Obs (famDim φ) I) × ℝ) (endBase φ I x.val.1) < δ}
  have hMδ : IsOpen Mδ := isOpen_lt (hκc.dist continuous_const) continuous_const
  have hMbdo : IsOpen {q : VFC.Rn r × ↥V | ‖q.1‖ < δ ∧
      (q.1, jV q.2) ∈ Subtype.val '' Mδ} :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((M.isOpen.isOpenMap_subtype_val _ hMδ).preimage
        (continuous_fst.prod_mk (jV.continuous.comp continuous_snd)))
  let Mbd : Opens (VFC.Rn r × ↥V) := ⟨_, hMbdo⟩
  have hκmem : ∀ q : ↥Mbd, (q.1.1, jV q.1.2) ∈ M := by
    intro q
    exact Exists.elim q.2.2 fun m' hm' => hm'.2 ▸ m'.2
  let κ : C(↥Mbd, ↥M) := ⟨fun q => ⟨(q.1.1, jV q.1.2), hκmem q⟩,
    Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prod_mk
      (jV.continuous.comp (continuous_snd.comp continuous_subtype_val))) _⟩
  have hκδ : ∀ q : ↥Mbd, κ q ∈ Mδ := by
    intro q
    exact Exists.elim q.2.2 fun m' hm' => by
      have : κ q = m' := Subtype.ext hm'.2.symm
      rw [this]
      exact hm'.1
  have hψ0 : ψ ⟨(0, y), hyM⟩ = (x.val.1, 0) := by
    rw [h0 ⟨(0, y), hyM⟩ rfl]
    show ((cylPoint S φ hv I y.val).1.1, (cylPoint S φ hv I y.val).2) = (x.val.1, 0)
    rw [hpt]
  have hm₀ : ((0 : VFC.Rn r), yV) ∈ Mbd := by
    refine ⟨hn0δ, ⟨⟨(0, y), hyM⟩, ?_, rfl⟩⟩
    show dist (((chartAt (VFC.Rn n) x.val.1 (ψ ⟨(0, y), hyM⟩).1, (ψ ⟨(0, y), hyM⟩).2), (0:ℝ)) :
      (VFC.Rn n × Obs (famDim φ) I) × ℝ) (endBase φ I x.val.1) < δ
    rw [hψ0]
    show dist (endBase φ I x.val.1) (endBase φ I x.val.1) < δ
    rw [dist_self]
    exact hδ
  have hκ0 : κ ⟨(0, yV), hm₀⟩ = ⟨(0, y), hyM⟩ := rfl
  have hκinj : Function.Injective κ := by
    intro q q' h
    have h' := congrArg Subtype.val h
    have a1 : q.1.1 = q'.1.1 := (Prod.ext_iff.1 h').1
    have a2 : jV q.1.2 = jV q'.1.2 := (Prod.ext_iff.1 h').2
    exact Subtype.ext (Prod.ext a1 (Subtype.ext a2))
  have hκm : Set.MapsTo κ {(⟨(0, yV), hm₀⟩ : ↥Mbd)}ᶜ {(⟨(0, y), hyM⟩ : ↥M)}ᶜ :=
    fun q hq h => hq (hκinj (h.trans hκ0.symm))
  let χb : C(↥Mbd, VFC.Rn n × GA.E (boundaryAtlas S φ hv).lab I) := χ.comp κ
  let kc : ↥Mbd → VFC.Rn n × Obs (famDim φ) I := fun q =>
    (chartAt (VFC.Rn n) x.val.1 (ψ (κ q)).1, (ψ (κ q)).2)
  have hkc : Continuous kc := (continuous_fst.comp hκc).comp κ.continuous
  have hkcd : ∀ q : ↥Mbd, dist ((kc q, (0:ℝ)) : (VFC.Rn n × Obs (famDim φ) I) × ℝ)
      (endBase φ I x.val.1) < d.δ := fun q => hκδ q
  have hbE : ∀ q : ↥Mbd, endEq S φ I x.val.1 t₀ e₀ (kc q, (0:ℝ)) = q.1.1 := by
    intro q
    have hP : endPoint φ I x.val.1 t₀ (kc q, (0:ℝ)) = (((ψ (κ q)).1, t₀), (ψ (κ q)).2) :=
      Prod.ext (Prod.ext ((chartAt (VFC.Rn n) x.val.1).left_inv (hψsrc (κ q))) (endTau_zero t₀)) rfl
    unfold endEq
    rw [hP]
    exact heq (κ q)
  have hkw : ∀ q : ↥Mbd, q.1.1 = 0 → kc q = (endCz S φ hv x t₀ q.1.2.1.val).1 := by
    intro q hv0
    have hψk := h0 (κ q) hv0
    show (chartAt (VFC.Rn n) x.val.1 (ψ (κ q)).1, (ψ (κ q)).2) = (endCz S φ hv x t₀ q.1.2.1.val).1
    rw [hψk]
    rfl
  have hd₀ : ((⟨(0, yV), hm₀⟩ : ↥Mbd), μ) ∈ endD S φ hv d Mbd := hm₀'
  let ct : ℝ := endEps t₀ * (δ/2)
  have hHom := end_homotopy S φ hv d Mbd (fun q => q.2.1) kc hkc hkcd hbE hkw yV hcy hm₀ μ hd₀
    χb (fun q => hχ (κ q)) (xμ.val.2 : ℝ) rfl ct rfl
  refine hHom.elim fun H hH => ?_
  have hjV : Set.MapsTo jV {yV}ᶜ {y}ᶜ := fun q hq h => hq (Subtype.ext h)
  have ha' : HA.pointMap R (⟨(0, y), hyM⟩ : ↥M) ((0 : VFC.Rn r), y) k ιM hincl a =
      rc R ((0 : VFC.Rn r), y) h1
        (HA.pointCross R l (0 : VFC.Rn r) y r (GA.regDim (boundaryAtlas S φ hv) I - 1)
          (εo ⊗ₜ[R]
            rc R y (show m = GA.regDim (boundaryAtlas S φ hv) I - 1 by omega)
              (HA.pointMap R yV y m jV hjV α))) :=
    ha.trans (congrArg (fun z => rc R ((0 : VFC.Rn r), y) h1
      (HA.pointCross R l (0 : VFC.Rn r) y r (GA.regDim (boundaryAtlas S φ hv) I - 1)
        (εo ⊗ₜ[R] z)))
      ((congrArg (fun z => (eqToHom (GA.chartLine_of_bd (boundaryAtlas S φ hv) I y.val y.property R)).hom
        (e I x y.val p z w)) hW.1.symm).trans (hX hjV)))
  have hHint := hint μ hμ0 hμ1 hμU xμ hbW p' hnb
  refine hHint.elim fun hGμ hY' => ?_
  have haI' : HA.pointMap R (⟨(0, GC (yV, μ)), hm₀'⟩ : ↥M') ((0 : VFC.Rn r), GC (yV, μ))
      (r + (m + 1)) ⟨Subtype.val, continuous_subtype_val⟩ hincl' aI =
      rc R ((0 : VFC.Rn r), GC (yV, μ)) h1'
        (HA.pointCross R l (0 : VFC.Rn r) (GC (yV, μ)) r (GA.regDim (boundaryAtlas S φ hv) I)
          (εo ⊗ₜ[R]
            rc R (GC (yV, μ)) (show m + 1 = GA.regDim (boundaryAtlas S φ hv) I by omega)
              ((-1 : R)^m • HA.pointMap R (yV, μ) (GC (yV, μ)) (m + 1) GC hGμ
                (HA.pointCross R l yV μ m 1 (α ⊗ₜ[R]
                  cl R ({μ}ᶜ : Set unitInterval) 1 (gamma R)))))) :=
    haI.trans (congrArg (fun z => rc R ((0 : VFC.Rn r), GC (yV, μ)) h1'
      (HA.pointCross R l (0 : VFC.Rn r) (GC (yV, μ)) r (GA.regDim (boundaryAtlas S φ hv) I)
        (εo ⊗ₜ[R] z)))
      hY')
  have hdim : Module.finrank ℝ (GA.E (boundaryAtlas S φ hv).lab I) =
      GA.dimE (boundaryAtlas S φ hv).lab I := by
    show Module.finrank ℝ ((a : ↥I) → (boundaryAtlas S φ hv).lab.E a.val) =
      ∑ a ∈ I, Module.finrank ℝ ((boundaryAtlas S φ hv).lab.E a)
    rw [Module.finrank_pi_fintype]
    exact Finset.sum_coe_sort I fun a => Module.finrank ℝ ((boundaryAtlas S φ hv).lab.E a)
  exact frame_transfer_end R l compare
    (V := ↥V) (Bd := GA.BoundaryRegular (boundaryAtlas S φ hv) I)
    (N := (boundaryAtlas S φ hv).Regular I) (E := GA.E (boundaryAtlas S φ hv).lab I)
    r m n (GA.dimE (boundaryAtlas S φ hv).lab I) k
    (GA.regDim (boundaryAtlas S φ hv) I) hm h1 h2 hk' hdim t₀ ht₀ (δ/2) hτ
    yV y jV rfl hjV μ hμ0 hμ1 GC hGinj εo α o w
    M hyM ιM hιM hincl χ hchart Mbd hm₀ κ (fun _ => rfl) hκ0 hκm M' hm₀' χ' hchart'
    (endD S φ hv d Mbd) hd₀ (endg S φ hv d Mbd) (fun _ => rfl) H hH.1 hH.2.1 hH.2.2
    a ha' hGμ hincl' aI haI' hint'

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry
end
