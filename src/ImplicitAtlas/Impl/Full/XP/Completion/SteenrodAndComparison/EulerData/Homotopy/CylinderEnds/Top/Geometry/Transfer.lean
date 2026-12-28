import ImplicitAtlas.Specs.Full.SA.CylinderTopComparison
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Compare.Aux

/-!
# Abstract frame transfer and sign computation for an end of the cylinder

Separates the purely topological homology transfer and sign simplification from the geometric
bundle/atlas context so that Lean elaboration stays fast and modular.
-/

open CategoryTheory TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.GA.Impl.ReliefStalk ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Specs.Full.SA.CylinderTopComparison
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Compare
open scoped TensorProduct
noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry

/-- Purely topological transfer of the interior frame relation to the boundary chart,
using `CompareFrames`. -/
theorem frame_transfer (R : Type) [CommRing R] (l : HA.RelativeShuffleLeibniz R)
    (compare : CompareFrames)
    {V Bd N E : Type} [TopologicalSpace V] [T2Space V] [TopologicalSpace Bd] [T2Space Bd]
    [TopologicalSpace N] [T2Space N] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (r m n dE k regDim : ℕ) (hm : regDim = m + 1) (h1 : r + (regDim - 1) = k)
    (h2 : n + dE = k) (hk' : n + 1 + dE = r + (m + 1)) (hdim : Module.finrank ℝ E = dE)
    (yV : V) (y : Bd) (jV : C(V, Bd)) (hjV0 : jV yV = y) (hjV : Set.MapsTo jV {yV}ᶜ {y}ᶜ)
    (μ : unitInterval) (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1)
    (GC : C(V × unitInterval, N)) (hGinj : Function.Injective GC)
    (εo : HA.pointH R (0 : VFC.Rn r) r) (α : HA.pointH R yV m)
    (o : HA.pointH R (0 : VFC.Rn n) n) (w : HA.pointH R (0 : E) dE)
    (M : Opens (VFC.Rn r × Bd)) (hyM : ((0 : VFC.Rn r), y) ∈ M)
    (ιM : C(↥M, VFC.Rn r × Bd)) (hιM : ∀ q : ↥M, ιM q = q.val)
    (hincl : Set.MapsTo ιM {⟨(0, y), hyM⟩}ᶜ {((0 : VFC.Rn r), y)}ᶜ)
    (χ : C(↥M, VFC.Rn n × E)) (hchart : Set.MapsTo χ {⟨(0, y), hyM⟩}ᶜ {((0 : VFC.Rn n), (0 : E))}ᶜ)
    (Mbd : Opens (VFC.Rn r × V)) (hm₀ : ((0 : VFC.Rn r), yV) ∈ Mbd)
    (κ : C(↥Mbd, ↥M)) (hκval : ∀ q : ↥Mbd, (κ q).val = (q.val.1, jV q.val.2))
    (hκ0 : κ ⟨(0, yV), hm₀⟩ = ⟨(0, y), hyM⟩)
    (hκm : Set.MapsTo κ {⟨(0, yV), hm₀⟩}ᶜ {⟨(0, y), hyM⟩}ᶜ)
    (M' : Opens (VFC.Rn r × N)) (hm₀' : ((0 : VFC.Rn r), GC (yV, μ)) ∈ M')
    (χ' : C(↥M', (VFC.Rn n × VFC.Rn 1) × E))
    (hchart' : Set.MapsTo χ' {⟨(0, GC (yV, μ)), hm₀'⟩}ᶜ {(((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : E))}ᶜ)
    (D : Opens (↥Mbd × unitInterval)) (hd₀ : ((⟨(0, yV), hm₀⟩ : ↥Mbd), μ) ∈ D)
    (g : C(↥D, ↥M')) (hg : ∀ p : ↥D, (g p).val = (p.val.1.val.1, GC (p.val.1.val.2, p.val.2)))
    (ct : ℝ) (hct : ct ≠ 0)
    (H : C(↥D × unitInterval, (VFC.Rn n × VFC.Rn 1) × E))
    (H0 : ∀ p : ↥D, H (p, 0) = (((χ (κ p.val.1)).1, ts ct μ p.val.2), (χ (κ p.val.1)).2))
    (H1 : ∀ p : ↥D, H (p, 1) = χ' (g p))
    (Hne : ∀ (p : ↥D) s, p ≠ ⟨_, hd₀⟩ → H (p, s) ≠ ((0, 0), 0))
    (a : HA.pointH R (⟨(0, y), hyM⟩ : ↥M) k)
    (ha : HA.pointMap R (⟨(0, y), hyM⟩ : ↥M) ((0 : VFC.Rn r), y) k ιM hincl a =
      rc R ((0 : VFC.Rn r), y) h1
        (HA.pointCross R l (0 : VFC.Rn r) y r (regDim - 1)
          (εo ⊗ₜ[R] rc R y (show m = regDim - 1 by omega) (HA.pointMap R yV y m jV hjV α))))
    (hGμ : Set.MapsTo GC {(yV, μ)}ᶜ {GC (yV, μ)}ᶜ)
    (hincl' : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥M', VFC.Rn r × N))
      {⟨(0, GC (yV, μ)), hm₀'⟩}ᶜ {((0 : VFC.Rn r), GC (yV, μ))}ᶜ)
    (aI : HA.pointH R (⟨(0, GC (yV, μ)), hm₀'⟩ : ↥M') (r + (m + 1)))
    (haI : HA.pointMap R (⟨(0, GC (yV, μ)), hm₀'⟩ : ↥M') ((0 : VFC.Rn r), GC (yV, μ))
        (r + (m + 1)) ⟨Subtype.val, continuous_subtype_val⟩ hincl' aI =
      rc R ((0 : VFC.Rn r), GC (yV, μ)) (by rw [hm])
        (HA.pointCross R l (0 : VFC.Rn r) (GC (yV, μ)) r regDim
          (εo ⊗ₜ[R] rc R (GC (yV, μ)) (show m + 1 = regDim by omega)
            ((-1 : R)^m • HA.pointMap R (yV, μ) (GC (yV, μ)) (m + 1) GC hGμ
              (HA.pointCross R l yV μ m 1 (α ⊗ₜ[R]
                cl R ({μ}ᶜ : Set unitInterval) 1 (gamma R)))))))
    (hint' : HA.pointMap R (⟨(0, GC (yV, μ)), hm₀'⟩ : ↥M')
        (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : E)) (r + (m + 1)) χ' hchart' aI =
      rc R _ hk' (HA.pointCross R l ((0 : VFC.Rn n), (0 : VFC.Rn 1)) (0 : E) (n + 1) dE
        (HA.pointCross R l (0 : VFC.Rn n) (0 : VFC.Rn 1) n 1 (o ⊗ₜ[R] gen1 R) ⊗ₜ[R] w))) :
    HA.pointMap R (⟨(0, y), hyM⟩ : ↥M) ((0 : VFC.Rn n), (0 : E)) k χ hchart a =
      rc R ((0 : VFC.Rn n), (0 : E)) h2
        (((-1 : R)^(m + dE) *
          ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class.sgn
            R ct) •
          HA.pointCross R l (0 : VFC.Rn n) (0 : E) n dE (o ⊗ₜ[R] w)) := by
  have hk : r + m = k := by omega
  have hdeg : r + m = n + dE := by omega
  let ιb : C(↥Mbd, VFC.Rn r × V) := ⟨Subtype.val, continuous_subtype_val⟩
  have hιb : Set.MapsTo ιb {(⟨(0, yV), hm₀⟩ : ↥Mbd)}ᶜ {((0 : VFC.Rn r), yV)}ᶜ :=
    fun q hq h => hq (Subtype.ext h)
  have hbij2 := HA.Impl.LocalCross.pointMap_bijective R ιb Mbd.isOpen.isOpenEmbedding_subtypeVal
    ⟨(0, yV), hm₀⟩ ((0 : VFC.Rn r), yV) rfl (r + m) hιb
  refine (hbij2.2 (HA.pointCross R l (0 : VFC.Rn r) yV r m (εo ⊗ₜ[R] α))).elim fun β hβ => ?_
  have hιMinj := (HA.Impl.LocalCross.pointMap_bijective R ιM
    (by rw [show (ιM : ↥M → _) = Subtype.val from funext hιM]
        exact M.isOpen.isOpenEmbedding_subtypeVal)
    ⟨(0, y), hyM⟩ ((0 : VFC.Rn r), y) (hιM _) k hincl).1
  have haκ : a = rc R (⟨(0, y), hyM⟩ : ↥M) hk
      (HA.pointMap R (⟨(0, yV), hm₀⟩ : ↥Mbd) (⟨(0, y), hyM⟩ : ↥M) (r + m) κ hκm β) := by
    apply hιMinj
    rw [ha, pointMap_rc]
    have hpm : Set.MapsTo (ContinuousMap.prodMap (ContinuousMap.id (VFC.Rn r)) jV)
        {((0 : VFC.Rn r), yV)}ᶜ {((0 : VFC.Rn r), y)}ᶜ := by
      intro q hq h
      have h1' : q.1 = 0 := (Prod.ext_iff.1 h).1
      have h2' : jV q.2 = y := (Prod.ext_iff.1 h).2
      exact hjV (fun hq2 => hq (Prod.ext h1' hq2)) h2'
    have hcomp : ιM.comp κ =
        (ContinuousMap.prodMap (ContinuousMap.id (VFC.Rn r)) jV).comp ιb :=
      ContinuousMap.ext fun q => (hιM (κ q)).trans (hκval q)
    have hstep : HA.pointMap R (⟨(0, y), hyM⟩ : ↥M) ((0 : VFC.Rn r), y) (r + m) ιM hincl
        (HA.pointMap R (⟨(0, yV), hm₀⟩ : ↥Mbd) (⟨(0, y), hyM⟩ : ↥M) (r + m) κ hκm β) =
        HA.pointCross R l (0 : VFC.Rn r) y r m (εo ⊗ₜ[R] HA.pointMap R yV y m jV hjV α) := by
      rw [← HA.Impl.LocalCross.pointMap_comp]
      rw [pointMap_congr R _ _ _ hcomp (hincl.comp hκm) (hpm.comp hιb),
        HA.Impl.LocalCross.pointMap_comp R _ ((0 : VFC.Rn r), yV) _ _ _ _ hιb hpm, hβ]
      have hid : Set.MapsTo (ContinuousMap.id (VFC.Rn r)) {0}ᶜ {0}ᶜ := fun _ h => h
      refine (HA.Impl.LocalCross.pointCross_natural R l (0 : VFC.Rn r) yV (0 : VFC.Rn r) y
        (ContinuousMap.id (VFC.Rn r)) jV hid hjV hpm r m εo α).trans ?_
      rw [pointMap_idm]
    rw [hstep, cross_rc_right, rc_rc]
  let χb : C(↥Mbd, VFC.Rn n × E) := χ.comp κ
  have hχb : Set.MapsTo χb {(⟨(0, yV), hm₀⟩ : ↥Mbd)}ᶜ {((0 : VFC.Rn n), (0 : E))}ᶜ :=
    hchart.comp hκm
  have hχa : HA.pointMap R (⟨(0, y), hyM⟩ : ↥M) ((0 : VFC.Rn n), (0 : E)) k χ hchart a =
      rc R _ hk (HA.pointMap R (⟨(0, yV), hm₀⟩ : ↥Mbd) ((0 : VFC.Rn n), (0 : E)) (r + m)
        χb hχb β) := by
    rw [haκ, pointMap_rc]
    exact congrArg _ (HA.Impl.LocalCross.pointMap_comp R _ _ _ _ κ χ hκm hchart β).symm
  have haint : HA.pointMap R (⟨(0, GC (yV, μ)), hm₀'⟩ : ↥M') ((0 : VFC.Rn r), GC (yV, μ))
      (r + (m + 1)) ⟨Subtype.val, continuous_subtype_val⟩ hincl' aI =
      HA.pointCross R l (0 : VFC.Rn r) (GC (yV, μ)) r (m + 1) (εo ⊗ₜ[R]
        ((-1 : R)^m • HA.pointMap R (yV, μ) (GC (yV, μ)) (m + 1) GC hGμ
          (HA.pointCross R l yV μ m 1 (α ⊗ₜ[R]
            cl R ({μ}ᶜ : Set unitInterval) 1 (gamma R))))) := by
    refine haI.trans ?_
    refine (congrArg _ (cross_rc_right R l (0 : VFC.Rn r) (GC (yV, μ)) r _ _ _)).trans ?_
    rw [rc_rc]
    exact rc_self R _ _ _
  have hfc := compare R l r m n dE hdeg hdim yV μ hμ0 hμ1 GC hGμ εo α o w
    Mbd hm₀ χb hχb M' hm₀' χ' hchart' D hd₀ g hg ct hct H H0 H1 Hne β aI
    hιb hβ hincl' haint hk' hint'
  rw [hχa, hfc, map_smul, rc_rc, map_smul]

/-- Sign simplification matching `(-1)^(m + dE) * sgn(ct)` with the end sign `±(-1)^(n+r)`. -/
theorem end_sign_eq (R : Type) [CommRing R] (n r m dE : ℕ) (hdeg : r + m = n + dE)
    (t₀ : Set.Icc (0:ℝ) 1) (ht₀ : t₀.val = 0 ∨ t₀.val = 1) (τ : ℝ) (hτ : 0 < τ) :
    ((-1 : R)^(m + dE) *
      ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class.sgn
        R (endEps t₀ * τ)) =
      ((((if t₀.val = 0 then 1 else -1 : ℤˣ) * (-1)^(n + r) : ℤˣ) : ℤ) : R) := by
  have hpar : (-1 : R)^(m + dE) = (-1)^(n + r) := by
    have h3 : m + dE + 2 * r = n + r + 2 * dE := by omega
    calc (-1 : R)^(m + dE)
        = (-1)^(m + dE + 2 * r) := by
          rw [pow_add _ (m + dE), pow_mul, neg_one_sq, one_pow, mul_one]
      _ = (-1)^(n + r + 2 * dE) := by rw [h3]
      _ = (-1)^(n + r) := by
          rw [pow_add _ (n + r), pow_mul, neg_one_sq, one_pow, mul_one]
  have hsg : ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class.sgn
      R (endEps t₀ * τ) = ((((if t₀.val = 0 then 1 else -1 : ℤˣ)) : ℤ) : R) := by
    unfold ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class.sgn
    rcases ht₀ with h | h
    · have hc : 0 < endEps t₀ * τ := by
        unfold endEps
        rw [if_pos h, one_mul]
        exact hτ
      rw [if_pos hc, if_pos h]
      simp
    · have h' : ¬ t₀.val = 0 := by rw [h]; exact one_ne_zero
      have hc : ¬ 0 < endEps t₀ * τ := by
        unfold endEps
        rw [if_neg h']
        linarith
      rw [if_neg hc, if_neg h']
      simp
  rw [hpar, hsg]
  push_cast
  ring

/-- Combined frame transfer and end-sign simplification returning the exact `IsCylEndFrame` RHS. -/
theorem frame_transfer_end (R : Type) [CommRing R] (l : HA.RelativeShuffleLeibniz R)
    (compare : CompareFrames)
    {V Bd N E : Type} [TopologicalSpace V] [T2Space V] [TopologicalSpace Bd] [T2Space Bd]
    [TopologicalSpace N] [T2Space N] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (r m n dE k regDim : ℕ) (hm : regDim = m + 1) (h1 : r + (regDim - 1) = k)
    (h2 : n + dE = k) (hk' : n + 1 + dE = r + (m + 1)) (hdim : Module.finrank ℝ E = dE)
    (t₀ : Set.Icc (0:ℝ) 1) (ht₀ : t₀.val = 0 ∨ t₀.val = 1) (τ : ℝ) (hτ : 0 < τ)
    (yV : V) (y : Bd) (jV : C(V, Bd)) (hjV0 : jV yV = y) (hjV : Set.MapsTo jV {yV}ᶜ {y}ᶜ)
    (μ : unitInterval) (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1)
    (GC : C(V × unitInterval, N)) (hGinj : Function.Injective GC)
    (εo : HA.pointH R (0 : VFC.Rn r) r) (α : HA.pointH R yV m)
    (o : HA.pointH R (0 : VFC.Rn n) n) (w : HA.pointH R (0 : E) dE)
    (M : Opens (VFC.Rn r × Bd)) (hyM : ((0 : VFC.Rn r), y) ∈ M)
    (ιM : C(↥M, VFC.Rn r × Bd)) (hιM : ∀ q : ↥M, ιM q = q.val)
    (hincl : Set.MapsTo ιM {⟨(0, y), hyM⟩}ᶜ {((0 : VFC.Rn r), y)}ᶜ)
    (χ : C(↥M, VFC.Rn n × E)) (hchart : Set.MapsTo χ {⟨(0, y), hyM⟩}ᶜ {((0 : VFC.Rn n), (0 : E))}ᶜ)
    (Mbd : Opens (VFC.Rn r × V)) (hm₀ : ((0 : VFC.Rn r), yV) ∈ Mbd)
    (κ : C(↥Mbd, ↥M)) (hκval : ∀ q : ↥Mbd, (κ q).val = (q.val.1, jV q.val.2))
    (hκ0 : κ ⟨(0, yV), hm₀⟩ = ⟨(0, y), hyM⟩)
    (hκm : Set.MapsTo κ {⟨(0, yV), hm₀⟩}ᶜ {⟨(0, y), hyM⟩}ᶜ)
    (M' : Opens (VFC.Rn r × N)) (hm₀' : ((0 : VFC.Rn r), GC (yV, μ)) ∈ M')
    (χ' : C(↥M', (VFC.Rn n × VFC.Rn 1) × E))
    (hchart' : Set.MapsTo χ' {⟨(0, GC (yV, μ)), hm₀'⟩}ᶜ {(((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : E))}ᶜ)
    (D : Opens (↥Mbd × unitInterval)) (hd₀ : ((⟨(0, yV), hm₀⟩ : ↥Mbd), μ) ∈ D)
    (g : C(↥D, ↥M')) (hg : ∀ p : ↥D, (g p).val = (p.val.1.val.1, GC (p.val.1.val.2, p.val.2)))
    (H : C(↥D × unitInterval, (VFC.Rn n × VFC.Rn 1) × E))
    (H0 : ∀ p : ↥D, H (p, 0) = (((χ (κ p.val.1)).1, ts (endEps t₀ * τ) μ p.val.2), (χ (κ p.val.1)).2))
    (H1 : ∀ p : ↥D, H (p, 1) = χ' (g p))
    (Hne : ∀ (p : ↥D) s, p ≠ ⟨_, hd₀⟩ → H (p, s) ≠ ((0, 0), 0))
    (a : HA.pointH R (⟨(0, y), hyM⟩ : ↥M) k)
    (ha : HA.pointMap R (⟨(0, y), hyM⟩ : ↥M) ((0 : VFC.Rn r), y) k ιM hincl a =
      rc R ((0 : VFC.Rn r), y) h1
        (HA.pointCross R l (0 : VFC.Rn r) y r (regDim - 1)
          (εo ⊗ₜ[R] rc R y (show m = regDim - 1 by omega) (HA.pointMap R yV y m jV hjV α))))
    (hGμ : Set.MapsTo GC {(yV, μ)}ᶜ {GC (yV, μ)}ᶜ)
    (hincl' : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥M', VFC.Rn r × N))
      {⟨(0, GC (yV, μ)), hm₀'⟩}ᶜ {((0 : VFC.Rn r), GC (yV, μ))}ᶜ)
    (aI : HA.pointH R (⟨(0, GC (yV, μ)), hm₀'⟩ : ↥M') (r + (m + 1)))
    (haI : HA.pointMap R (⟨(0, GC (yV, μ)), hm₀'⟩ : ↥M') ((0 : VFC.Rn r), GC (yV, μ))
        (r + (m + 1)) ⟨Subtype.val, continuous_subtype_val⟩ hincl' aI =
      rc R ((0 : VFC.Rn r), GC (yV, μ)) (by rw [hm])
        (HA.pointCross R l (0 : VFC.Rn r) (GC (yV, μ)) r regDim
          (εo ⊗ₜ[R] rc R (GC (yV, μ)) (show m + 1 = regDim by omega)
            ((-1 : R)^m • HA.pointMap R (yV, μ) (GC (yV, μ)) (m + 1) GC hGμ
              (HA.pointCross R l yV μ m 1 (α ⊗ₜ[R]
                cl R ({μ}ᶜ : Set unitInterval) 1 (gamma R)))))))
    (hint' : HA.pointMap R (⟨(0, GC (yV, μ)), hm₀'⟩ : ↥M')
        (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : E)) (r + (m + 1)) χ' hchart' aI =
      rc R _ hk' (HA.pointCross R l ((0 : VFC.Rn n), (0 : VFC.Rn 1)) (0 : E) (n + 1) dE
        (HA.pointCross R l (0 : VFC.Rn n) (0 : VFC.Rn 1) n 1 (o ⊗ₜ[R] gen1 R) ⊗ₜ[R] w))) :
    HA.pointMap R (⟨(0, y), hyM⟩ : ↥M) ((0 : VFC.Rn n), (0 : E)) k χ hchart a =
      HA.relCast R (congrArg (HA.pointH R ((0 : VFC.Rn n), (0 : E))) h2)
        (HA.pointCross R l (0 : VFC.Rn n) (0 : E) n dE
          (o ⊗ₜ[R] ((((if t₀.val = 0 then (1 : ℤˣ) else -1) * (-1)^(n + r) : ℤˣ) : ℤ) • w))) := by
  have hct : endEps t₀ * τ ≠ 0 := by
    refine mul_ne_zero ?_ hτ.ne'
    unfold endEps
    split_ifs <;> norm_num
  have htr := frame_transfer R l compare r m n dE k regDim hm h1 h2 hk' hdim yV y jV hjV0 hjV
    μ hμ0 hμ1 GC hGinj εo α o w M hyM ιM hιM hincl χ hchart Mbd hm₀ κ hκval hκ0 hκm
    M' hm₀' χ' hchart' D hd₀ g hg (endEps t₀ * τ) hct H H0 H1 Hne a ha hGμ hincl' aI haI hint'
  have hdeg : r + m = n + dE := by omega
  have hsc := end_sign_eq R n r m dE hdeg t₀ ht₀ τ hτ
  rw [htr, hsc]
  show rc R ((0 : VFC.Rn n), (0 : E)) h2 _ = rc R ((0 : VFC.Rn n), (0 : E)) h2 _
  rw [map_smul, TensorProduct.tmul_smul, map_zsmul, map_zsmul, Int.cast_smul_eq_zsmul]

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry
end
