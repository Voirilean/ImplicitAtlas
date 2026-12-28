import ImplicitAtlas.Specs.Full.SA.CylinderOrientation
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Bottom.BoundaryData
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Bottom.Homotopy
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Bottom.Cycle

/-!
# Pardon (5.3.3): the canonical frame at the bottom end of the cylinder

At a boundary point `y` of `X_I^reg` over a zero `(b₀, t₀)` of the collared section, the value of
the orientation identification is the class of the boundary part of a relative cycle. The interior
part of the same cycle computes the value at the interior points near `y`, where the interior
canonical frame is known. A slice solver for the section equation gives interior and boundary
charts, related by an explicit homotopy, and the comparison of the two frames follows.
-/

open CategoryTheory TopologicalSpace Opposite Bundle Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.GA.Impl.ReliefStalk ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.HA.PointHomology
open scoped Manifold ContDiff TensorProduct
noncomputable section

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 600000
set_option linter.unusedSectionVars false

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Bottom

variable (R : Type) [CommRing R]

private theorem pointMap_subtype_surj {X : Type} [TopologicalSpace X] [T2Space X] (U : Opens X)
    (p : ↥U) (k : ℕ)
    (hU : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X)) {p}ᶜ {p.val}ᶜ)
    (c : HA.pointH R p.val k) :
    ∃ a : HA.pointH R p k,
      HA.pointMap R p p.val k ⟨Subtype.val, continuous_subtype_val⟩ hU a = c :=
  (HA.Impl.LocalCross.pointMap_bijective R ⟨Subtype.val, continuous_subtype_val⟩
    U.isOpen.isOpenEmbedding_subtypeVal p p.val rfl k hU).2 c

private theorem end_interior_class {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (l : HA.RelativeShuffleLeibniz R) (x : X) (y : Y) {p q q' : ℕ}
    (hq : q = q') (h1 : p + q' = p + q)
    (εo : HA.pointH R x p) (c : HA.pointH R y q) (c' : HA.pointH R y q')
    (hc : c' = rc R y hq c)
    (a : HA.pointH R (x, y) (p + q))
    (ha : a = rc R (x, y) h1 (HA.pointCross R l x y p q' (εo ⊗ₜ[R] c'))) :
    a = HA.pointCross R l x y p q (εo ⊗ₜ[R] c) := by
  rw [ha, hc, cross_rc_right, rc_rc, rc_self]

private theorem pointCross_l_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (l₁ l₂ : HA.RelativeShuffleLeibniz R) (x : X) (y : Y) (p q : ℕ)
    (z : HA.pointH R x p ⊗[R] HA.pointH R y q) :
    HA.pointCross R l₁ x y p q z = HA.pointCross R l₂ x y p q z := rfl

private theorem finrank_E_eq_dimE {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d) (I : Finset ι) :
    Module.finrank ℝ (GA.E A.lab I) = GA.dimE A.lab I := by
  show Module.finrank ℝ ((a : ↥I) → A.lab.E a.val) = ∑ a ∈ I, Module.finrank ℝ (A.lab.E a)
  rw [Module.finrank_pi_fintype]
  exact Finset.sum_coe_sort I fun a => Module.finrank ℝ (A.lab.E a)

private theorem end_boundary_class (l : HA.RelativeShuffleLeibniz R)
    {X Z : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Z] {r : ℕ}
    (y : X) (z₀ : Z) (V : Set X) (yV : ↥V) (hyV : yV.val = y)
    (M : Opens (VFC.Rn r × X)) (hyM : ((0 : VFC.Rn r), y) ∈ M)
    (Mbd : Opens (VFC.Rn r × ↥V)) (hm₀ : ((0 : VFC.Rn r), yV) ∈ Mbd)
    (κ : C(↥Mbd, ↥M)) (hκval : ∀ q : ↥Mbd, (κ q).val = (q.1.1, q.1.2.val))
    (hκm : Set.MapsTo κ {(⟨(0, yV), hm₀⟩ : ↥Mbd)}ᶜ {(⟨(0, y), hyM⟩ : ↥M)}ᶜ)
    (ιM : C(↥M, VFC.Rn r × X)) (hιM : ∀ q : ↥M, ιM q = q.val)
    (hincl : Set.MapsTo ιM {(⟨(0, y), hyM⟩ : ↥M)}ᶜ {((0 : VFC.Rn r), y)}ᶜ)
    (χ : C(↥M, Z)) (hchart : Set.MapsTo χ {(⟨(0, y), hyM⟩ : ↥M)}ᶜ {z₀}ᶜ)
    (k m d : ℕ) (hk : r + m = k) (h1 : r + d = k) (hmd : m = d)
    (εo : HA.pointH R (0 : VFC.Rn r) r) (α : HA.pointH R yV m) (e_val : HA.pointH R y d)
    (hX : ∀ hjV : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, X)) {yV}ᶜ {y}ᶜ,
      e_val = rc R y hmd (HA.pointMap R yV y m ⟨Subtype.val, continuous_subtype_val⟩ hjV α))
    (a : HA.pointH R (⟨(0, y), hyM⟩ : ↥M) k)
    (ha : HA.pointMap R (⟨(0, y), hyM⟩ : ↥M) ((0 : VFC.Rn r), y) k ιM hincl a =
      rc R ((0 : VFC.Rn r), y) h1 (HA.pointCross R l (0 : VFC.Rn r) y r d (εo ⊗ₜ[R] e_val))) :
    ∃ (β : HA.pointH R (⟨(0, yV), hm₀⟩ : ↥Mbd) (r + m)),
      HA.pointMap R (⟨(0, yV), hm₀⟩ : ↥Mbd) ((0 : VFC.Rn r), yV) (r + m)
        ⟨Subtype.val, continuous_subtype_val⟩ (fun _ hq h => hq (Subtype.ext h)) β =
        HA.pointCross R l (0 : VFC.Rn r) yV r m (εo ⊗ₜ[R] α) ∧
      HA.pointMap R (⟨(0, y), hyM⟩ : ↥M) z₀ k χ hchart a =
        rc R z₀ hk (HA.pointMap R (⟨(0, yV), hm₀⟩ : ↥Mbd) z₀ (r + m)
          (χ.comp κ) (hchart.comp hκm) β) := by
  let jV : C(↥V, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let ιb : C(↥Mbd, VFC.Rn r × ↥V) := ⟨Subtype.val, continuous_subtype_val⟩
  have hιb : Set.MapsTo ιb {(⟨(0, yV), hm₀⟩ : ↥Mbd)}ᶜ {((0 : VFC.Rn r), yV)}ᶜ :=
    fun _ hq h => hq (Subtype.ext h)
  have hbij2 := HA.Impl.LocalCross.pointMap_bijective R ιb Mbd.isOpen.isOpenEmbedding_subtypeVal
    ⟨(0, yV), hm₀⟩ ((0 : VFC.Rn r), yV) rfl (r + m) hιb
  refine (hbij2.2 (HA.pointCross R l (0 : VFC.Rn r) yV r m (εo ⊗ₜ[R] α))).elim fun β hβ => ?_
  have hjV : Set.MapsTo jV {yV}ᶜ {y}ᶜ := fun _ hq h => hq (Subtype.ext (h.trans hyV.symm))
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
      refine hq (Prod.ext ?_ (Subtype.ext ?_))
      · exact (Prod.ext_iff.1 h).1
      · exact ((Prod.ext_iff.1 h).2).trans hyV.symm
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
    rw [hstep, hX hjV, cross_rc_right, rc_rc]
  refine ⟨β, hβ, ?_⟩
  rw [haκ, pointMap_rc]
  exact congrArg _ (HA.Impl.LocalCross.pointMap_comp R _ _ _ _ κ χ hκm hchart β).symm

private theorem end_compare_frames (l : HA.RelativeShuffleLeibniz R)
    {V N E : Type} [TopologicalSpace V] [T2Space V] [TopologicalSpace N] [T2Space N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (r m n dE k : ℕ) (hdim : Module.finrank ℝ E = dE)
    (t₀ : Set.Icc (0:ℝ) 1) (ht₀ : t₀.val = 0 ∨ t₀.val = 1) (δ : ℝ) (hδ : 0 < δ)
    (yV : V) (μ : unitInterval) (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1)
    (G : C(V × unitInterval, N)) (hGμ : Set.MapsTo G {(yV, μ)}ᶜ {G (yV, μ)}ᶜ)
    (hk : r + m = k) (h2 : n + dE = k) (hk' : n + 1 + dE = r + (m + 1))
    (εo : HA.pointH R (0 : VFC.Rn r) r) (α : HA.pointH R yV m)
    (o : HA.pointH R (0 : VFC.Rn n) n) (w : HA.pointH R (0 : E) dE)
    (Mbd : Opens (VFC.Rn r × V)) (hm₀ : ((0 : VFC.Rn r), yV) ∈ Mbd)
    (χb : C(↥Mbd, VFC.Rn n × E))
    (hχb : Set.MapsTo χb {(⟨(0, yV), hm₀⟩ : ↥Mbd)}ᶜ {((0 : VFC.Rn n), (0 : E))}ᶜ)
    (Mint : Opens (VFC.Rn r × N)) (hm₀' : ((0 : VFC.Rn r), G (yV, μ)) ∈ Mint)
    (χ' : C(↥Mint, (VFC.Rn n × VFC.Rn 1) × E))
    (hchart' : Set.MapsTo χ' {(⟨(0, G (yV, μ)), hm₀'⟩ : ↥Mint)}ᶜ
      {(((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : E))}ᶜ)
    (D : Opens (↥Mbd × unitInterval)) (hd₀ : ((⟨(0, yV), hm₀⟩ : ↥Mbd), μ) ∈ D)
    (g : C(↥D, ↥Mint)) (hg : ∀ p : ↥D, (g p).val = (p.val.1.val.1, G (p.val.1.val.2, p.val.2)))
    (H : C(↥D × unitInterval, (VFC.Rn n × VFC.Rn 1) × E))
    (H0 : ∀ p : ↥D,
      H (p, 0) = (((χb p.val.1).1, ts (endEps t₀ * (δ / 2)) μ p.val.2), (χb p.val.1).2))
    (H1 : ∀ p : ↥D, H (p, 1) = χ' (g p))
    (Hne : ∀ (p : ↥D) s, p ≠ ⟨_, hd₀⟩ → H (p, s) ≠ ((0, 0), 0))
    (β : HA.pointH R (⟨(0, yV), hm₀⟩ : ↥Mbd) (r + m))
    (hβ : HA.pointMap R (⟨(0, yV), hm₀⟩ : ↥Mbd) ((0 : VFC.Rn r), yV) (r + m)
        ⟨Subtype.val, continuous_subtype_val⟩ (fun _ hq h => hq (Subtype.ext h)) β =
      HA.pointCross R l (0 : VFC.Rn r) yV r m (εo ⊗ₜ[R] α))
    (aI : HA.pointH R (⟨(0, G (yV, μ)), hm₀'⟩ : ↥Mint) (r + (m + 1)))
    (haint : HA.pointMap R (⟨(0, G (yV, μ)), hm₀'⟩ : ↥Mint)
        ((0 : VFC.Rn r), G (yV, μ)) (r + (m + 1))
        ⟨Subtype.val, continuous_subtype_val⟩ (fun _ hm h => hm (Subtype.ext h)) aI =
      HA.pointCross R l (0 : VFC.Rn r) (G (yV, μ)) r (m + 1) (εo ⊗ₜ[R]
        ((-1 : R)^m • HA.pointMap R (yV, μ) (G (yV, μ)) (m + 1) G hGμ
          (HA.pointCross R l yV μ m 1 (α ⊗ₜ[R] cl R ({μ}ᶜ : Set unitInterval) 1 (gamma R))))))
    (hint' : HA.pointMap R (⟨(0, G (yV, μ)), hm₀'⟩ : ↥Mint)
        (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : E)) (r + (m + 1)) χ' hchart' aI =
      rc R (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : E)) hk'
        (HA.pointCross R l ((0 : VFC.Rn n), (0 : VFC.Rn 1)) (0 : E) (n + 1) dE
          (HA.pointCross R l (0 : VFC.Rn n) (0 : VFC.Rn 1) n 1 (o ⊗ₜ[R] gen1 R) ⊗ₜ[R] w))) :
    rc R ((0 : VFC.Rn n), (0 : E)) hk
        (HA.pointMap R (⟨(0, yV), hm₀⟩ : ↥Mbd) ((0 : VFC.Rn n), (0 : E)) (r + m) χb hχb β) =
      rc R ((0 : VFC.Rn n), (0 : E)) h2
        (HA.pointCross R l (0 : VFC.Rn n) (0 : E) n dE
          (o ⊗ₜ[R] ((((if t₀.val = 0 then 1 else -1 : ℤˣ) * (-1)^(n + r) : ℤˣ) : ℤ) • w))) := by
  have hdeg : r + m = n + dE := by omega
  let ct : ℝ := endEps t₀ * (δ / 2)
  have hτ : (0 : ℝ) < δ / 2 := half_pos hδ
  have hct : ct ≠ 0 := mul_ne_zero (endEps_ne_zero t₀) hτ.ne'
  have hfc := frame_compare R l (V := V) (N := N) (E := E) r m n dE hdeg
    hdim yV μ hμ0 hμ1 G hGμ εo α o w Mbd hm₀ χb hχb Mint hm₀'
    χ' hchart' D hd₀ g hg ct hct H H0 H1 Hne
    β aI (fun _ hq h => hq (Subtype.ext h)) hβ (fun _ hm h => hm (Subtype.ext h)) haint hk' hint'
  rw [hfc]
  have hpar : (-1 : R)^(m + dE) = (-1)^(n + r) := by
    have h3 : m + dE + 2 * r = n + r + 2 * dE := by omega
    calc (-1 : R)^(m + dE)
        = (-1)^(m + dE + 2 * r) := by
          rw [pow_add _ (m + _), pow_mul, neg_one_sq, one_pow, mul_one]
      _ = (-1)^(n + r + 2 * dE) := by rw [h3]
      _ = (-1)^(n + r) := by rw [pow_add _ (n + r), pow_mul, neg_one_sq, one_pow, mul_one]
  have hsg : ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class.sgn
      R ct = ((((if t₀.val = 0 then 1 else -1 : ℤˣ)) : ℤ) : R) := by
    unfold ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class.sgn
    rcases ht₀ with h | h
    · have hc : 0 < ct := by
        show 0 < endEps t₀ * (δ / 2)
        unfold endEps
        rw [if_pos h, one_mul]
        exact hτ
      rw [if_pos hc, if_pos h]
      simp
    · have h' : ¬ t₀.val = 0 := by rw [h]; exact one_ne_zero
      have hc : ¬ 0 < ct := by
        show ¬ 0 < endEps t₀ * (δ / 2)
        unfold endEps
        rw [if_neg h']
        linarith
      rw [if_neg hc, if_neg h']
      simp
  have hsc : ((-1 : R)^(m + dE) *
      ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class.sgn
        R ct) =
      ((((if t₀.val = 0 then 1 else -1 : ℤˣ) * (-1)^(n + r) : ℤˣ) : ℤ) : R) := by
    rw [hpar, hsg]
    push_cast
    ring
  rw [hsc, map_smul, TensorProduct.tmul_smul, map_zsmul, map_zsmul, Int.cast_smul_eq_zsmul,
    rc_rc]

section Main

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
  [CompactSpace ↥(famZeros S)]
  (hv : (famPre S φ).Valid
    ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r))

private inductive EndIntGoal (l : HA.RelativeShuffleLeibniz R)
    (O : GA.OrientationSystem ↥(famZeros S) R) (θ : CylFibreComparison R S O)
    (I : Finset ι) (x : ↥(famZeros S)) (t₀ : Set.Icc (0:ℝ) 1)
    (e₀ : Trivialization (VFC.Rn r) (Bundle.TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e₀]
    (hx : x.val.1 ∈ e₀.baseSet) (d : EndData S φ I x t₀ e₀)
    (yV : ↥(endBd S φ hv d))
    (t : O.fiber x) (w : HA.pointH R (0 : GA.E (boundaryAtlas S φ hv).lab I)
      (GA.dimE (boundaryAtlas S φ hv).lab I))
    (ε : vectorOrientation R r (E x.val.1))
    (m : ℕ) (α : HA.pointH R yV m) : Prop where
  | mk (μ : unitInterval) (_ : μ ≠ 0) (_ : μ ≠ 1) (tμ : ℝ)
      (_ : tμ = (endTau t₀ (d.δ / 2 * (μ : ℝ))).val)
      (hm₀' : ((0 : VFC.Rn r), endG S φ hv d (yV, μ)) ∈ endDom S φ hv d)
      (hchart' : Set.MapsTo (endChi S φ hv d tμ)
        {(⟨(0, endG S φ hv d (yV, μ)), hm₀'⟩ : ↥(endDom S φ hv d))}ᶜ
        {(((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : GA.E (boundaryAtlas S φ hv).lab I))}ᶜ)
      (hk' : n + 1 + GA.dimE (boundaryAtlas S φ hv).lab I = r + (m + 1))
      (aI : HA.pointH R (⟨(0, endG S φ hv d (yV, μ)), hm₀'⟩ : ↥(endDom S φ hv d)) (r + (m + 1)))
      (_ : HA.pointMap R (⟨(0, endG S φ hv d (yV, μ)), hm₀'⟩ : ↥(endDom S φ hv d))
          ((0 : VFC.Rn r), endG S φ hv d (yV, μ)) (r + (m + 1))
          ⟨Subtype.val, continuous_subtype_val⟩ (fun _ hm h => hm (Subtype.ext h)) aI =
        HA.pointCross R l (0 : VFC.Rn r) (endG S φ hv d (yV, μ)) r (m + 1)
          (HA.relCast R (vectorOrientation_eq R r (VFC.Rn r))
            (orientationMap R r (e₀.continuousLinearEquivAt ℝ x.val.1 hx) ε) ⊗ₜ[R]
            ((-1 : R)^m • HA.pointMap R (yV, μ) (endG S φ hv d (yV, μ)) (m + 1)
              (endG S φ hv d) (fun _ hq h => hq (endG_injective S φ hv d h))
              (HA.pointCross R l yV μ m 1 (α ⊗ₜ[R] cl R ({μ}ᶜ : Set unitInterval) 1 (gamma R))))))
      (_ : HA.pointMap R (⟨(0, endG S φ hv d (yV, μ)), hm₀'⟩ : ↥(endDom S φ hv d))
          (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : GA.E (boundaryAtlas S φ hv).lab I))
          (r + (m + 1)) (endChi S φ hv d tμ) hchart' aI =
        rc R (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : GA.E (boundaryAtlas S φ hv).lab I)) hk'
          (HA.pointCross R l ((0 : VFC.Rn n), (0 : VFC.Rn 1))
            (0 : GA.E (boundaryAtlas S φ hv).lab I) (n + 1) (GA.dimE (boundaryAtlas S φ hv).lab I)
            (HA.pointCross R l (0 : VFC.Rn n) (0 : VFC.Rn 1) n 1
              (HA.relCast R (vectorOrientation_eq R n (VFC.Rn n))
                (orientationMap R n
                  ((trivializationAt (VFC.Rn n) (TangentFibre n B) x.val.1).continuousLinearEquivAt
                    ℝ x.val.1 (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n)
                      (TangentFibre n B) x.val.1))
                  (θ x t ε)) ⊗ₜ[R] gen1 R) ⊗ₜ[R] w)))

private theorem eq_of_eq_arg {α β : Type} {a b : α} (hab : a = b) (F : α → β) {lhs : β}
    (h : lhs = F a) : lhs = F b := by
  subst hab
  exact h

private theorem end_int_apply_hInt (l : HA.RelativeShuffleLeibniz R)
    (O : GA.OrientationSystem ↥(famZeros S) R) (θ : CylFibreComparison R S O)
    (e : GA.OrientationIdentification (boundaryAtlas S φ hv) R O)
    (hInt : IsCylInteriorFrame R S φ hv l O θ e)
    (I : Finset ι) (x : ↥(famZeros S)) (t₀ : Set.Icc (0:ℝ) 1)
    (e₀ : Trivialization (VFC.Rn r) (Bundle.TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e₀]
    (hx : x.val.1 ∈ e₀.baseSet) (d : EndData S φ I x t₀ e₀)
    (tμ : Set.Icc (0:ℝ) 1) (hS0 : S (x.val.1, tμ) = 0)
    (z : (boundaryAtlas S φ hv).Regular I)
    (p' : GA.Foot (boundaryAtlas S φ hv).transitions ∅ I z.val
      ((boundaryAtlas S φ hv).base ⟨(x.val.1, tμ), hS0⟩))
    (hnb : z.val ∉ (boundaryAtlas S φ hv).charts.bd I)
    (hm₀' : ((0 : VFC.Rn r), z) ∈ endDom S φ hv d)
    (hincl' : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(endDom S φ hv d), VFC.Rn r × (boundaryAtlas S φ hv).Regular I))
      {(⟨(0, z), hm₀'⟩ : ↥(endDom S φ hv d))}ᶜ {((0 : VFC.Rn r), z)}ᶜ)
    (hchart' : Set.MapsTo (endChi S φ hv d (tμ : ℝ))
      {(⟨(0, z), hm₀'⟩ : ↥(endDom S φ hv d))}ᶜ
      {(((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : GA.E (boundaryAtlas S φ hv).lab I))}ᶜ)
    (k : ℕ) (h1' : r + GA.regDim (boundaryAtlas S φ hv) I = k)
    (hk' : n + 1 + GA.dimE (boundaryAtlas S φ hv).lab I = k)
    (t : O.fiber x) (t' : O.fiber ⟨(x.val.1, tμ), hS0⟩)
    (hθ : θ ⟨(x.val.1, tμ), hS0⟩ t' = θ x t)
    (w : HA.pointH R (0 : GA.E (boundaryAtlas S φ hv).lab I)
      (GA.dimE (boundaryAtlas S φ hv).lab I))
    (ε : vectorOrientation R r (E x.val.1))
    (aI : HA.pointH R (⟨(0, z), hm₀'⟩ : ↥(endDom S φ hv d)) k)
    (haI : HA.pointMap R (⟨(0, z), hm₀'⟩ : ↥(endDom S φ hv d)) ((0 : VFC.Rn r), z) k
        ⟨Subtype.val, continuous_subtype_val⟩ hincl' aI =
      rc R ((0 : VFC.Rn r), z) h1'
        (HA.pointCross R l (0 : VFC.Rn r) z r (GA.regDim (boundaryAtlas S φ hv) I)
          (HA.relCast R (vectorOrientation_eq R r (VFC.Rn r))
            (orientationMap R r (e₀.continuousLinearEquivAt ℝ x.val.1 hx) ε) ⊗ₜ[R]
            (eqToHom (GA.chartLine_of_not_bd (boundaryAtlas S φ hv) I z hnb R)).hom
              (e I ⟨(x.val.1, tμ), hS0⟩ z p' t' w)))) :
    HA.pointMap R (⟨(0, z), hm₀'⟩ : ↥(endDom S φ hv d))
        (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : GA.E (boundaryAtlas S φ hv).lab I))
        k (endChi S φ hv d (tμ : ℝ)) hchart' aI =
      rc R (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : GA.E (boundaryAtlas S φ hv).lab I)) hk'
        (HA.pointCross R l ((0 : VFC.Rn n), (0 : VFC.Rn 1))
          (0 : GA.E (boundaryAtlas S φ hv).lab I) (n + 1) (GA.dimE (boundaryAtlas S φ hv).lab I)
          (HA.pointCross R l (0 : VFC.Rn n) (0 : VFC.Rn 1) n 1
            (HA.relCast R (vectorOrientation_eq R n (VFC.Rn n))
              (orientationMap R n
                ((trivializationAt (VFC.Rn n) (TangentFibre n B) x.val.1).continuousLinearEquivAt
                  ℝ x.val.1 (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n)
                    (TangentFibre n B) x.val.1))
                (θ x t ε)) ⊗ₜ[R] gen1 R) ⊗ₜ[R] w)) := by
  have hint' := hInt I ⟨(x.val.1, tμ), hS0⟩ z p' hnb e₀ hx (endDom S φ hv d) hm₀'
    (endPsi S φ hv d) (endPsi_isOpenEmbedding S φ hv d) (endPsi_zero S φ hv d)
    (endPsi_base S φ hv d) (endQm_eq S φ hv d) ⟨Subtype.val, continuous_subtype_val⟩
    (fun _ => rfl) (endChi S φ hv d (tμ : ℝ)) (fun _ => rfl) hincl' hchart'
    k h1' hk' t' w ε aI haI
  exact eq_of_eq_arg hθ
    (fun f => rc R (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : GA.E (boundaryAtlas S φ hv).lab I)) hk'
      (HA.pointCross R l ((0 : VFC.Rn n), (0 : VFC.Rn 1))
        (0 : GA.E (boundaryAtlas S φ hv).lab I) (n + 1) (GA.dimE (boundaryAtlas S φ hv).lab I)
        (HA.pointCross R l (0 : VFC.Rn n) (0 : VFC.Rn 1) n 1
          (HA.relCast R (vectorOrientation_eq R n (VFC.Rn n))
            (orientationMap R n
              ((trivializationAt (VFC.Rn n) (TangentFibre n B) x.val.1).continuousLinearEquivAt
                ℝ x.val.1 (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n)
                  (TangentFibre n B) x.val.1))
              (f ε)) ⊗ₜ[R] gen1 R) ⊗ₜ[R] w)))
    hint'

private theorem end_int_data (l : HA.RelativeShuffleLeibniz R)
    (O : GA.OrientationSystem ↥(famZeros S) R) (θ : CylFibreComparison R S O)
    (e : GA.OrientationIdentification (boundaryAtlas S φ hv) R O)
    (hInt : IsCylInteriorFrame R S φ hv l O θ e)
    (I : Finset ι) (x : ↥(famZeros S)) (t₀ : Set.Icc (0:ℝ) 1)
    (e₀ : Trivialization (VFC.Rn r) (Bundle.TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e₀]
    (hx : x.val.1 ∈ e₀.baseSet) (d : EndData S φ I x t₀ e₀)
    (yV : ↥(endBd S φ hv d))
    (hcy : endCz S φ hv x t₀ yV.1.val = endBase φ I x.val.1)
    (t : O.fiber x) (w : HA.pointH R (0 : GA.E (boundaryAtlas S φ hv).lab I)
      (GA.dimE (boundaryAtlas S φ hv).lab I))
    (ε : vectorOrientation R r (E x.val.1))
    (W : Opens B) (hbW : x ∈ preOpen (cylZeroBase S) W)
    (a' : O.openModule.obj (preOpen (cylZeroBase S) W))
    (hW2 : ∀ (t₁ : Set.Icc (0:ℝ) 1) (hS : S (x.val.1, t₁) = 0),
      θ ⟨(x.val.1, t₁), hS⟩
        (HA.openGerm O.openModule (preOpen (cylZeroBase S) W) ⟨(x.val.1, t₁), hS⟩ hbW a') =
      θ x t)
    (m : ℕ) (hm : GA.regDim (boundaryAtlas S φ hv) I = m + 1)
    (W' : Opens ((boundaryAtlas S φ hv).Regular I)) (hyW' : yV.1.val ∈ W')
    (α : HA.pointH R yV m)
    (hint : ∀ (μ : unitInterval), μ ≠ 0 → μ ≠ 1 → endG S φ hv d (yV, μ) ∈ W' →
      ∀ (x' : ↥(famZeros S)) (hx' : x' ∈ preOpen (cylZeroBase S) W)
        (p' : GA.Foot (boundaryAtlas S φ hv).transitions ∅ I (endG S φ hv d (yV, μ)).val
          ((boundaryAtlas S φ hv).base x'))
        (hnb : (endG S φ hv d (yV, μ)).val ∉ (boundaryAtlas S φ hv).charts.bd I),
        ∃ hG : Set.MapsTo (endG S φ hv d) {(yV, μ)}ᶜ {endG S φ hv d (yV, μ)}ᶜ,
          (eqToHom (GA.chartLine_of_not_bd (boundaryAtlas S φ hv) I (endG S φ hv d (yV, μ)) hnb R)).hom
              (e I x' (endG S φ hv d (yV, μ)) p'
                (HA.openGerm O.openModule (preOpen (cylZeroBase S) W) x' hx' a') w) =
            rc R (endG S φ hv d (yV, μ)) (show m+1 = GA.regDim (boundaryAtlas S φ hv) I by omega)
              ((-1 : R)^m • HA.pointMap R (yV, μ) (endG S φ hv d (yV, μ)) (m+1) (endG S φ hv d) hG
                (HA.pointCross R (HA.Impl.ShuffleLeibniz.relativeShuffleLeibniz R) yV μ m 1
                  (α ⊗ₜ[R] (show HA.pointH R μ 1 from
                    cl R ({μ}ᶜ : Set unitInterval) 1 (gamma R)))))) :
    EndIntGoal R S φ hv l O θ I x t₀ e₀ hx d yV t w ε m α := by
  have hτ : (0:ℝ) < d.δ / 2 := half_pos d.hδ
  refine (endG_time S φ hv d W' yV hyW').elim fun μ hμ => ?_
  have hμ0 : μ ≠ 0 := hμ.1
  have hμ1 : μ ≠ 1 := hμ.2.1
  have hμpos : 0 < (μ:ℝ) := hμ.2.2.1
  have hμU : endG S φ hv d (yV, μ) ∈ W' := hμ.2.2.2.2
  have hτμ0 : 0 ≤ d.δ / 2 * (μ:ℝ) := (d.hτs μ).1
  have hτμpos : 0 < d.δ / 2 * (μ:ℝ) := mul_pos hτ hμpos
  have hτμ : d.δ / 2 * (μ:ℝ) ≤ 1/16 := (d.hτs μ).2.trans (by linarith only [d.hδ8])
  have hS0 : S (x.val.1, endTau t₀ (d.δ / 2 * (μ:ℝ))) = 0 :=
    (d.hcol x.val.1 (d.δ / 2 * (μ:ℝ)) hτμ0 (by linarith only [hτμ])).trans d.h00
  let xμ : ↥(famZeros S) := ⟨(x.val.1, endTau t₀ (d.δ / 2 * (μ:ℝ))), hS0⟩
  have hGy : ∀ s : unitInterval, cylPoint S φ hv I (endG S φ hv d (yV, s)) =
      ((x.val.1, endTau t₀ (d.δ / 2 * (s:ℝ))), 0) := endG_base S φ hv d yV hcy
  have p' : GA.Foot (boundaryAtlas S φ hv).transitions ∅ I (endG S φ hv d (yV, μ)).val
      ((boundaryAtlas S φ hv).base xμ) :=
    mk_foot S φ hv I xμ (endG S φ hv d (yV, μ)) (hGy μ)
  have hnb : (endG S φ hv d (yV, μ)).val ∉ (boundaryAtlas S φ hv).charts.bd I := by
    rw [mem_bd_iff S φ hv I, hGy μ]
    show ¬((endTau t₀ (d.δ / 2 * (μ:ℝ))).val = 0 ∨ (endTau t₀ (d.δ / 2 * (μ:ℝ))).val = 1)
    have hv' : (endTau t₀ (d.δ / 2 * (μ:ℝ))).val = t₀.val + endEps t₀ * (d.δ / 2 * (μ:ℝ)) :=
      endTau_collar S φ d μ
    rw [hv']
    unfold endEps
    rcases d.ht₀ with h | h
    · rw [if_pos h, h]
      rintro (h' | h') <;> linarith only [hτμpos, hτμ, h']
    · rw [if_neg (by rw [h]; exact one_ne_zero), h]
      rintro (h' | h') <;> linarith only [hτμpos, hτμ, h']
  let t' : O.fiber xμ := HA.openGerm O.openModule (preOpen (cylZeroBase S) W) xμ hbW a'
  have hθ : θ xμ t' = θ x t := hW2 _ hS0
  have hm₀' : ((0 : VFC.Rn r), endG S φ hv d (yV, μ)) ∈ endDom S φ hv d :=
    endG_mem_dom S φ hv d yV hcy μ
  have hincl' : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ :
      C(↥(endDom S φ hv d), VFC.Rn r × (boundaryAtlas S φ hv).Regular I))
      {(⟨(0, endG S φ hv d (yV, μ)), hm₀'⟩ : ↥(endDom S φ hv d))}ᶜ
      {((0 : VFC.Rn r), endG S φ hv d (yV, μ))}ᶜ := fun _ hm h => hm (Subtype.ext h)
  have hchart' : Set.MapsTo (endChi S φ hv d (xμ.val.2 : ℝ))
      {(⟨(0, endG S φ hv d (yV, μ)), hm₀'⟩ : ↥(endDom S φ hv d))}ᶜ
      {(((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : GA.E (boundaryAtlas S φ hv).lab I))}ᶜ :=
    endChi_mapsTo S φ hv d (endG S φ hv d (yV, μ)) hm₀' xμ.val.2 (hGy μ)
  have hk' : n + 1 + GA.dimE (boundaryAtlas S φ hv).lab I = r + (m + 1) := by
    have hd' : (Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) = n + 1 := by simp
    have := hm
    unfold GA.regDim at this
    omega
  have h1' : r + GA.regDim (boundaryAtlas S φ hv) I = r + (m + 1) := by rw [hm]
  let εo : HA.pointH R (0 : VFC.Rn r) r := HA.relCast R (vectorOrientation_eq R r (VFC.Rn r))
    (orientationMap R r (e₀.continuousLinearEquivAt ℝ x.val.1 hx) ε)
  let c' : HA.pointH R (endG S φ hv d (yV, μ)) (GA.regDim (boundaryAtlas S φ hv) I) :=
    (eqToHom (GA.chartLine_of_not_bd (boundaryAtlas S φ hv) I
      (endG S φ hv d (yV, μ)) hnb R)).hom
      (e I xμ (endG S φ hv d (yV, μ)) p' t' w)
  refine (pointMap_subtype_surj R (endDom S φ hv d)
    ⟨(0, endG S φ hv d (yV, μ)), hm₀'⟩ (r + (m + 1)) hincl'
    (rc R ((0 : VFC.Rn r), endG S φ hv d (yV, μ)) h1'
      (HA.pointCross R l (0 : VFC.Rn r) (endG S φ hv d (yV, μ)) r
        (GA.regDim (boundaryAtlas S φ hv) I) (εo ⊗ₜ[R] c')))).elim fun aI haI => ?_
  have hint'' := end_int_apply_hInt R S φ hv l O θ e hInt I x t₀ e₀ hx d
    (endTau t₀ (d.δ / 2 * (μ:ℝ))) hS0 (endG S φ hv d (yV, μ)) p' hnb hm₀' hincl' hchart'
    (r + (m + 1)) h1' hk' t t' hθ w ε aI haI
  refine (hint μ hμ0 hμ1 hμU xμ hbW p' hnb).elim fun hG hGeq => ?_
  let c : HA.pointH R (endG S φ hv d (yV, μ)) (m + 1) :=
    (-1 : R)^m • HA.pointMap R (yV, μ) (endG S φ hv d (yV, μ)) (m + 1)
      (endG S φ hv d) (fun _ hq h => hq (endG_injective S φ hv d h))
      (HA.pointCross R l yV μ m 1 (α ⊗ₜ[R] cl R ({μ}ᶜ : Set unitInterval) 1 (gamma R)))
  have hGeq' : c' = rc R (endG S φ hv d (yV, μ))
      (show m + 1 = GA.regDim (boundaryAtlas S φ hv) I by omega) c :=
    hGeq.trans (congrArg
      (fun z => rc R (endG S φ hv d (yV, μ))
        (show m + 1 = GA.regDim (boundaryAtlas S φ hv) I by omega)
        ((-1 : R)^m • HA.pointMap R (yV, μ) (endG S φ hv d (yV, μ)) (m + 1) (endG S φ hv d) hG z))
      (pointCross_l_eq R (HA.Impl.ShuffleLeibniz.relativeShuffleLeibniz R) l yV μ m 1
        (α ⊗ₜ[R] cl R ({μ}ᶜ : Set unitInterval) 1 (gamma R))))
  have haint := end_interior_class R l (0 : VFC.Rn r) (endG S φ hv d (yV, μ))
    (show m + 1 = GA.regDim (boundaryAtlas S φ hv) I by omega) h1' εo c c'
    hGeq'
    (HA.pointMap R (⟨(0, endG S φ hv d (yV, μ)), hm₀'⟩ : ↥(endDom S φ hv d))
      ((0 : VFC.Rn r), endG S φ hv d (yV, μ)) (r + (m + 1))
      ⟨Subtype.val, continuous_subtype_val⟩ hincl' aI)
    haI
  exact .mk μ hμ0 hμ1 (xμ.val.2 : ℝ) rfl hm₀' hchart' hk' aI haint hint''

private inductive EndBdChartGoal
    (I : Finset ι) (x : ↥(famZeros S)) (t₀ : Set.Icc (0:ℝ) 1)
    (y : GA.BoundaryRegular (boundaryAtlas S φ hv) I)
    (e₀ : Trivialization (VFC.Rn r) (Bundle.TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e₀]
    (d : EndData S φ I x t₀ e₀)
    (yV : ↥(endBd S φ hv d))
    (M : Opens (VFC.Rn r × GA.BoundaryRegular (boundaryAtlas S φ hv) I))
    (hyM : ((0 : VFC.Rn r), y) ∈ M)
    (χ : C(↥M, VFC.Rn n × GA.E (boundaryAtlas S φ hv).lab I))
    (μ : unitInterval) (tμ : ℝ) : Prop where
  | mk (Mbd : Opens (VFC.Rn r × ↥(endBd S φ hv d)))
      (hm₀ : ((0 : VFC.Rn r), yV) ∈ Mbd)
      (κ : C(↥Mbd, ↥M))
      (_ : ∀ q : ↥Mbd, (κ q).val = (q.1.1, q.1.2.val))
      (_ : Set.MapsTo κ {(⟨(0, yV), hm₀⟩ : ↥Mbd)}ᶜ {(⟨(0, y), hyM⟩ : ↥M)}ᶜ)
      (hd₀ : ((⟨(0, yV), hm₀⟩ : ↥Mbd), μ) ∈ endD S φ hv d Mbd)
      (H : C(↥(endD S φ hv d Mbd) × unitInterval,
        (VFC.Rn n × VFC.Rn 1) × GA.E (boundaryAtlas S φ hv).lab I))
      (_ : ∀ p : ↥(endD S φ hv d Mbd),
        H (p, 0) = ((((χ.comp κ) p.val.1).1, ts (endEps t₀ * (d.δ / 2)) μ p.val.2),
          ((χ.comp κ) p.val.1).2))
      (_ : ∀ p : ↥(endD S φ hv d Mbd), H (p, 1) = endChi S φ hv d tμ (endg S φ hv d Mbd p))
      (_ : ∀ (p : ↥(endD S φ hv d Mbd)) s, p ≠ ⟨_, hd₀⟩ → H (p, s) ≠ ((0, 0), 0))

private theorem end_bd_chart
    (I : Finset ι) (x : ↥(famZeros S)) (t₀ : Set.Icc (0:ℝ) 1)
    (y : GA.BoundaryRegular (boundaryAtlas S φ hv) I)
    (e₀ : Trivialization (VFC.Rn r) (Bundle.TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e₀]
    (hpt : cylPoint S φ hv I y.val = ((x.val.1, t₀), 0))
    (d : EndData S φ I x t₀ e₀)
    (yV : ↥(endBd S φ hv d)) (hyV : yV.val = y)
    (hcy : endCz S φ hv x t₀ yV.1.val = endBase φ I x.val.1)
    (M : Opens (VFC.Rn r × GA.BoundaryRegular (boundaryAtlas S φ hv) I))
    (hyM : ((0 : VFC.Rn r), y) ∈ M)
    (ψ : C(↥M, B × Obs (famDim φ) I))
    (h0 : ∀ m : ↥M, m.val.1 = 0 →
      ψ m = ((cylPoint S φ hv I m.val.2.val).1.1, (cylPoint S φ hv I m.val.2.val).2))
    (hψsrc : ∀ m : ↥M, (ψ m).1 ∈ (chartAt (VFC.Rn n) x.val.1).source)
    (heq' : ∀ m : ↥M,
      endEq S φ I x.val.1 t₀ e₀ ((chartAt (VFC.Rn n) x.val.1 (ψ m).1, (ψ m).2), (0:ℝ)) = m.val.1)
    (χ : C(↥M, VFC.Rn n × GA.E (boundaryAtlas S φ hv).lab I))
    (hχ : ∀ m : ↥M,
      χ m = (chartAt (VFC.Rn n) x.val.1 (ψ m).1 - chartAt (VFC.Rn n) x.val.1 x.val.1, (ψ m).2))
    (μ : unitInterval) (tμ : ℝ) (htμ : tμ = (endTau t₀ (d.δ / 2 * (μ : ℝ))).val)
    (hm₀' : ((0 : VFC.Rn r), endG S φ hv d (yV, μ)) ∈ endDom S φ hv d) :
    EndBdChartGoal S φ hv I x t₀ y e₀ d yV M hyM χ μ tμ := by
  subst hyV
  let jV : C(↥(endBd S φ hv d), GA.BoundaryRegular (boundaryAtlas S φ hv) I) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  have hκc : Continuous fun q : ↥M =>
      (((chartAt (VFC.Rn n) x.val.1 (ψ q).1, (ψ q).2), (0:ℝ)) :
        (VFC.Rn n × Obs (famDim φ) I) × ℝ) :=
    (((chartAt (VFC.Rn n) x.val.1).continuousOn.comp_continuous
      (continuous_fst.comp ψ.continuous) hψsrc).prod_mk
        (continuous_snd.comp ψ.continuous)).prod_mk continuous_const
  let Mδ : Set ↥M := {q | dist (((chartAt (VFC.Rn n) x.val.1 (ψ q).1, (ψ q).2), (0:ℝ)) :
      (VFC.Rn n × Obs (famDim φ) I) × ℝ) (endBase φ I x.val.1) < d.δ}
  have hMδ : IsOpen Mδ := isOpen_lt (hκc.dist continuous_const) continuous_const
  have hMbdo : IsOpen {q : VFC.Rn r × ↥(endBd S φ hv d) | ‖q.1‖ < d.δ ∧
      (q.1, jV q.2) ∈ Subtype.val '' Mδ} :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((M.isOpen.isOpenMap_subtype_val _ hMδ).preimage
        (continuous_fst.prod_mk (jV.continuous.comp continuous_snd)))
  let Mbd : Opens (VFC.Rn r × ↥(endBd S φ hv d)) := ⟨_, hMbdo⟩
  have hκmem : ∀ q : ↥Mbd, (q.1.1, jV q.1.2) ∈ M := by
    intro q
    exact q.2.2.elim fun m' hm' => by rw [← hm'.2]; exact m'.2
  let κ : C(↥Mbd, ↥M) := ⟨fun q => ⟨(q.1.1, jV q.1.2), hκmem q⟩,
    Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prod_mk
      (jV.continuous.comp (continuous_snd.comp continuous_subtype_val))) _⟩
  have hκδ : ∀ q : ↥Mbd, κ q ∈ Mδ := by
    intro q
    exact q.2.2.elim fun m' hm' => by
      have : κ q = m' := Subtype.ext hm'.2.symm
      rw [this]
      exact hm'.1
  have hψ0 : ψ ⟨(0, yV.val), hyM⟩ = (x.val.1, 0) := by
    rw [h0 ⟨(0, yV.val), hyM⟩ rfl]
    show ((cylPoint S φ hv I yV.val.val).1.1, (cylPoint S φ hv I yV.val.val).2) = (x.val.1, 0)
    rw [hpt]
  have hm₀ : ((0 : VFC.Rn r), yV) ∈ Mbd := by
    refine ⟨d.hn0δ, ⟨⟨(0, yV.val), hyM⟩, ?_, rfl⟩⟩
    show dist (((chartAt (VFC.Rn n) x.val.1 (ψ ⟨(0, yV.val), hyM⟩).1,
      (ψ ⟨(0, yV.val), hyM⟩).2), (0:ℝ)) :
      (VFC.Rn n × Obs (famDim φ) I) × ℝ) (endBase φ I x.val.1) < d.δ
    rw [hψ0]
    show dist (endBase φ I x.val.1) (endBase φ I x.val.1) < d.δ
    rw [dist_self]
    exact d.hδ
  have hκinj : Function.Injective κ := by
    intro q q' h
    have h' := congrArg Subtype.val h
    exact Subtype.ext (Prod.ext (Prod.ext_iff.1 h').1 (Subtype.ext (Prod.ext_iff.1 h').2))
  have hκm : Set.MapsTo κ {(⟨(0, yV), hm₀⟩ : ↥Mbd)}ᶜ {(⟨(0, yV.val), hyM⟩ : ↥M)}ᶜ :=
    fun _ hq h => hq (hκinj h)
  let kc : ↥Mbd → VFC.Rn n × Obs (famDim φ) I := fun q =>
    (chartAt (VFC.Rn n) x.val.1 (ψ (κ q)).1, (ψ (κ q)).2)
  have hkc : Continuous kc := (continuous_fst.comp hκc).comp κ.continuous
  have hkw : ∀ q : ↥Mbd, q.1.1 = 0 → kc q = (endCz S φ hv x t₀ q.1.2.1.val).1 := by
    intro q hv0
    have hψk := h0 (κ q) hv0
    show (chartAt (VFC.Rn n) x.val.1 (ψ (κ q)).1, (ψ (κ q)).2) = (endCz S φ hv x t₀ q.1.2.1.val).1
    rw [hψk]
    rfl
  have hd₀ : ((⟨(0, yV), hm₀⟩ : ↥Mbd), μ) ∈ endD S φ hv d Mbd := hm₀'
  refine (end_homotopy S φ hv d Mbd (fun q => q.2.1) kc hkc hκδ (fun q => heq' (κ q)) hkw yV hcy
    hm₀ μ hd₀ (χ.comp κ) (fun q => hχ (κ q)) tμ htμ (endEps t₀ * (d.δ / 2)) rfl).elim
      fun H hH => ?_
  exact .mk Mbd hm₀ κ (fun _ => rfl) hκm hd₀ H hH.1 hH.2.1 hH.2.2

private theorem end_frame_finish (l : HA.RelativeShuffleLeibniz R)
    (O : GA.OrientationSystem ↥(famZeros S) R) (θ : CylFibreComparison R S O)
    (e : GA.OrientationIdentification (boundaryAtlas S φ hv) R O)
    (I : Finset ι) (x : ↥(famZeros S)) (t₀ : Set.Icc (0:ℝ) 1) (ht₀ : t₀.val = 0 ∨ t₀.val = 1)
    (y : GA.BoundaryRegular (boundaryAtlas S φ hv) I)
    (p : GA.Foot (boundaryAtlas S φ hv).transitions ∅ I y.val.val ((boundaryAtlas S φ hv).base x))
    (e₀ : Trivialization (VFC.Rn r) (Bundle.TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e₀] (hx : x.val.1 ∈ e₀.baseSet)
    (d : EndData S φ I x t₀ e₀) (yV : ↥(endBd S φ hv d)) (hyV : yV.val = y)
    (M : Opens (VFC.Rn r × GA.BoundaryRegular (boundaryAtlas S φ hv) I))
    (hyM : ((0 : VFC.Rn r), y) ∈ M)
    (ιM : C(↥M, VFC.Rn r × GA.BoundaryRegular (boundaryAtlas S φ hv) I))
    (hιM : ∀ m : ↥M, ιM m = m.val)
    (hincl : Set.MapsTo ιM {(⟨(0, y), hyM⟩ : ↥M)}ᶜ {((0 : VFC.Rn r), y)}ᶜ)
    (χ : C(↥M, VFC.Rn n × GA.E (boundaryAtlas S φ hv).lab I))
    (hchart : Set.MapsTo χ {(⟨(0, y), hyM⟩ : ↥M)}ᶜ
      {((0 : VFC.Rn n), (0 : GA.E (boundaryAtlas S φ hv).lab I))}ᶜ)
    (k : ℕ) (h1 : r + (GA.regDim (boundaryAtlas S φ hv) I - 1) = k)
    (h2 : n + GA.dimE (boundaryAtlas S φ hv).lab I = k)
    (t : O.fiber x) (w : GA.ObsLine (boundaryAtlas S φ hv).lab I R)
    (ε : vectorOrientation R r (E x.val.1))
    (a : HA.pointH R (⟨(0, y), hyM⟩ : ↥M) k)
    (ha : HA.pointMap R (⟨(0, y), hyM⟩ : ↥M) ((0 : VFC.Rn r), y) k ιM hincl a =
      HA.relCast R (congrArg (HA.pointH R ((0 : VFC.Rn r), y)) h1)
        (HA.pointCross R l (0 : VFC.Rn r) y r (GA.regDim (boundaryAtlas S φ hv) I - 1)
          (HA.relCast R (vectorOrientation_eq R r (VFC.Rn r))
              (orientationMap R r (e₀.continuousLinearEquivAt ℝ x.val.1 hx) ε) ⊗ₜ[R]
            (eqToHom (GA.chartLine_of_bd (boundaryAtlas S φ hv) I y.val y.property R)).hom
              (e I x y.val p t w))))
    (m : ℕ) (hm : GA.regDim (boundaryAtlas S φ hv) I = m + 1) (α : HA.pointH R yV m)
    (hmd : m = GA.regDim (boundaryAtlas S φ hv) I - 1)
    (hX : ∀ hjV : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(endBd S φ hv d), GA.BoundaryRegular (boundaryAtlas S φ hv) I)) {yV}ᶜ {y}ᶜ,
      (eqToHom (GA.chartLine_of_bd (boundaryAtlas S φ hv) I y.val y.property R)).hom
        (e I x y.val p t w) =
      rc R y hmd (HA.pointMap R yV y m ⟨Subtype.val, continuous_subtype_val⟩ hjV α))
    (μ : unitInterval) (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1) (tμ : ℝ)
    (hm₀' : ((0 : VFC.Rn r), endG S φ hv d (yV, μ)) ∈ endDom S φ hv d)
    (hchart' : Set.MapsTo (endChi S φ hv d tμ)
      {(⟨(0, endG S φ hv d (yV, μ)), hm₀'⟩ : ↥(endDom S φ hv d))}ᶜ
      {(((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : GA.E (boundaryAtlas S φ hv).lab I))}ᶜ)
    (hk' : n + 1 + GA.dimE (boundaryAtlas S φ hv).lab I = r + (m + 1))
    (aI : HA.pointH R (⟨(0, endG S φ hv d (yV, μ)), hm₀'⟩ : ↥(endDom S φ hv d)) (r + (m + 1)))
    (haint : HA.pointMap R (⟨(0, endG S φ hv d (yV, μ)), hm₀'⟩ : ↥(endDom S φ hv d))
        ((0 : VFC.Rn r), endG S φ hv d (yV, μ)) (r + (m + 1))
        ⟨Subtype.val, continuous_subtype_val⟩ (fun _ hm h => hm (Subtype.ext h)) aI =
      HA.pointCross R l (0 : VFC.Rn r) (endG S φ hv d (yV, μ)) r (m + 1)
        (HA.relCast R (vectorOrientation_eq R r (VFC.Rn r))
          (orientationMap R r (e₀.continuousLinearEquivAt ℝ x.val.1 hx) ε) ⊗ₜ[R]
          ((-1 : R)^m • HA.pointMap R (yV, μ) (endG S φ hv d (yV, μ)) (m + 1)
            (endG S φ hv d) (fun _ hq h => hq (endG_injective S φ hv d h))
            (HA.pointCross R l yV μ m 1 (α ⊗ₜ[R] cl R ({μ}ᶜ : Set unitInterval) 1 (gamma R))))))
    (hint'' : HA.pointMap R (⟨(0, endG S φ hv d (yV, μ)), hm₀'⟩ : ↥(endDom S φ hv d))
        (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : GA.E (boundaryAtlas S φ hv).lab I))
        (r + (m + 1)) (endChi S φ hv d tμ) hchart' aI =
      rc R (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : GA.E (boundaryAtlas S φ hv).lab I)) hk'
        (HA.pointCross R l ((0 : VFC.Rn n), (0 : VFC.Rn 1))
          (0 : GA.E (boundaryAtlas S φ hv).lab I) (n + 1) (GA.dimE (boundaryAtlas S φ hv).lab I)
          (HA.pointCross R l (0 : VFC.Rn n) (0 : VFC.Rn 1) n 1
            (HA.relCast R (vectorOrientation_eq R n (VFC.Rn n))
              (orientationMap R n
                ((trivializationAt (VFC.Rn n) (TangentFibre n B) x.val.1).continuousLinearEquivAt
                  ℝ x.val.1 (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n)
                    (TangentFibre n B) x.val.1))
                (θ x t ε)) ⊗ₜ[R] gen1 R) ⊗ₜ[R] w)))
    (hbd : EndBdChartGoal S φ hv I x t₀ y e₀ d yV M hyM χ μ tμ) :
    HA.pointMap R (⟨(0, y), hyM⟩ : ↥M)
        ((0 : VFC.Rn n), (0 : GA.E (boundaryAtlas S φ hv).lab I)) k χ hchart a =
      HA.relCast R
        (congrArg (HA.pointH R ((0 : VFC.Rn n), (0 : GA.E (boundaryAtlas S φ hv).lab I))) h2)
        (HA.pointCross R l (0 : VFC.Rn n) (0 : GA.E (boundaryAtlas S φ hv).lab I) n
          (GA.dimE (boundaryAtlas S φ hv).lab I)
          (HA.relCast R (vectorOrientation_eq R n (VFC.Rn n))
              (orientationMap R n
                ((trivializationAt (VFC.Rn n) (TangentFibre n B)
                    x.val.1).continuousLinearEquivAt ℝ x.val.1
                  (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B)
                    x.val.1))
                (θ x t ε)) ⊗ₜ[R]
            ((((if t₀.val = 0 then (1 : ℤˣ) else -1) * (-1)^(n+r) : ℤˣ) : ℤ) • w))) := by
  cases hbd with
  | mk Mbd hm₀ κ hκval hκm hd₀ H hH0 hH1 hHne =>
    have hk : r + m = k := by omega
    refine (end_boundary_class R l y
      ((0 : VFC.Rn n), (0 : GA.E (boundaryAtlas S φ hv).lab I))
      (endBd S φ hv d) yV hyV M hyM Mbd hm₀ κ hκval hκm ιM hιM hincl χ hchart
      k m (GA.regDim (boundaryAtlas S φ hv) I - 1) hk h1 hmd
      (HA.relCast R (vectorOrientation_eq R r (VFC.Rn r))
        (orientationMap R r (e₀.continuousLinearEquivAt ℝ x.val.1 hx) ε)) α
      ((eqToHom (GA.chartLine_of_bd (boundaryAtlas S φ hv) I y.val y.property R)).hom
        (e I x y.val p t w)) hX a ha).elim fun β hβpair => ?_
    exact hβpair.2.trans (end_compare_frames R l r m n (GA.dimE (boundaryAtlas S φ hv).lab I) k
      (finrank_E_eq_dimE (boundaryAtlas S φ hv) I) t₀ ht₀ d.δ d.hδ yV μ hμ0 hμ1
      (endG S φ hv d) (fun _ hq h => hq (endG_injective S φ hv d h)) hk h2 hk'
      (HA.relCast R (vectorOrientation_eq R r (VFC.Rn r))
        (orientationMap R r (e₀.continuousLinearEquivAt ℝ x.val.1 hx) ε)) α
      (HA.relCast R (vectorOrientation_eq R n (VFC.Rn n))
        (orientationMap R n
          ((trivializationAt (VFC.Rn n) (TangentFibre n B) x.val.1).continuousLinearEquivAt ℝ x.val.1
            (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B) x.val.1))
          (θ x t ε)))
      w Mbd hm₀ (χ.comp κ) (hchart.comp hκm) (endDom S φ hv d) hm₀' (endChi S φ hv d tμ) hchart'
      (endD S φ hv d Mbd) hd₀ (endg S φ hv d Mbd) (fun _ => rfl) H hH0 hH1 hHne
      β hβpair.1 aI haint hint'')

theorem end_frame (l : HA.RelativeShuffleLeibniz R)
    (O : GA.OrientationSystem ↥(famZeros S) R) (θ : CylFibreComparison R S O)
    (e : GA.OrientationIdentification (boundaryAtlas S φ hv) R O)
    (hStalk : IsCylStalkComparison R S O θ) (hInt : IsCylInteriorFrame R S φ hv l O θ e)
    (hCompat : GA.CompatibleIdentification (boundaryAtlas S φ hv) R O e)
    (t₀ : Set.Icc (0:ℝ) 1) (ht₀ : t₀.val = 0 ∨ t₀.val = 1) (s₀ : VFC.Sec n r E)
    (hcol : ∀ (b : B) (x : ℝ), 0 ≤ x → x ≤ 1/4 → S (b, endTau t₀ x) = s₀ b) :
    IsCylEndFrame R S φ hv l t₀ ((if t₀.val = 0 then 1 else -1) * (-1)^(n+r)) O θ e := by
  intro I x hx0 y p e₀ _ hx M hyM _ ψ _ h0 hbase heq ιM hιM χ hχ hincl hchart k h1 h2 t w ε a ha
  classical
  let A := boundaryAtlas S φ hv
  have hpt : cylPoint S φ hv I y.val = ((x.val.1, t₀), 0) :=
    end_point_eq S φ hv I x t₀ hx0 y.val p
  refine (end_data S φ hv I x t₀ hx0 y.val p e₀ hx ht₀ s₀ hcol).elim fun d => ?_
  have hcy : endCz S φ hv x t₀ y.val = endBase φ I x.val.1 := by
    show endCoords φ I x.val.1 t₀ (cylPoint S φ hv I y.val) = _
    rw [hpt]
    refine Prod.ext rfl ?_
    show endSig t₀ t₀ = 0
    unfold endSig
    rw [sub_self, abs_zero]
  have hyV : y ∈ endBd S φ hv d := by
    refine ⟨?_, ?_⟩
    · show (cylPoint S φ hv I y.val).1.1 ∈ (chartAt (VFC.Rn n) x.val.1).source
      rw [hpt]
      exact mem_chart_source _ _
    · show dist (endCz S φ hv x t₀ y.val) (endBase φ I x.val.1) < d.δ
      rw [hcy, dist_self]
      exact d.hδ
  let yV : ↥(endBd S φ hv d) := ⟨y, hyV⟩
  refine (end_germ R S O θ hStalk x t).elim fun W h => h.elim fun hbW h =>
    h.elim fun a' hW => ?_
  refine (boundary_data R A O e hCompat I (preOpen (cylZeroBase S) W) a' x
    hbW y p w (endBd S φ hv d) (isOpen_endBd S φ hv d) yV rfl
    (endG S φ hv d) (endG_zero S φ hv d) (endSigma S φ hv) (d.δ / 2) (half_pos d.hδ)
    (endSigma_G S φ hv d) (endSigma_bd S φ hv) (endG_injective S φ hv d)).elim fun m h =>
      h.elim fun hm h => h.elim fun W' h => h.elim fun hyW' h => h.elim fun α h => ?_
  have hX := fun hjV => (congrArg (fun u =>
    (eqToHom (GA.chartLine_of_bd A I y.val y.property R)).hom
      (e I x y.val p u w)) hW.1).symm.trans (h.1 hjV)
  cases end_int_data R S φ hv l O θ e hInt I x t₀ e₀ hx d yV hcy t w ε W hbW a' hW.2
    m hm W' hyW' α h.2 with
  | mk μ hμ0 hμ1 tμ htμ hm₀' hchart' hk' aI haint hint'' =>
    have heq' : ∀ m : ↥M,
        endEq S φ I x.val.1 t₀ e₀ ((chartAt (VFC.Rn n) x.val.1 (ψ m).1, (ψ m).2), (0:ℝ)) =
          m.val.1 := by
      intro q
      have hP : endPoint φ I x.val.1 t₀ ((chartAt (VFC.Rn n) x.val.1 (ψ q).1, (ψ q).2), (0:ℝ)) =
          (((ψ q).1, t₀), (ψ q).2) :=
        Prod.ext (Prod.ext ((chartAt (VFC.Rn n) x.val.1).left_inv (hbase q).2) (endTau_zero t₀)) rfl
      unfold endEq
      rw [hP]
      exact heq q
    exact end_frame_finish R S φ hv l O θ e I x t₀ ht₀ y p e₀ hx d yV rfl M hyM ιM hιM hincl
      χ hchart k h1 h2 t w ε a ha m hm α (by omega) hX μ hμ0 hμ1 tμ hm₀' hchart' hk' aI haint hint''
      (end_bd_chart S φ hv I x t₀ y e₀ hpt d yV rfl hcy M hyM ψ h0 (fun q => (hbase q).2)
        heq' χ hχ μ tμ htμ hm₀')

end Main

/-- **Pardon (5.3.3)**: the local homology frame at the bottom end `t₀ = 0` is canonical with sign
`(-1)^(n + r)`. -/
theorem canonicalBottom : ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] [T2Space B]
    [TopologicalSpace.MetrizableSpace B] (n r : ℕ) [ChartedSpace (VFC.Rn n) B]
    [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (s s' : VFC.Sec n r E)
    (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))),
    IsCylCollar S s s' →
  ∀ (ι : Type) [DecidableEq ι]
    (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    [CompactSpace ↥(famZeros S)]
    (hv : (famPre S φ).Valid ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r)),
    ∀ (l : HA.RelativeShuffleLeibniz R) (O : GA.OrientationSystem ↥(famZeros S) R)
    (θ : CylFibreComparison R S O)
    (e : GA.OrientationIdentification (boundaryAtlas S φ hv) R O),
    IsCylStalkComparison R S O θ → IsCylInteriorFrame R S φ hv l O θ e →
    GA.CompatibleIdentification (boundaryAtlas S φ hv) R O e →
    IsCylEndFrame R S φ hv l cylBot ((-1 : ℤˣ) ^ (n + r)) O θ e := by
  intro R _ B _ _ _ n r _ _ E _ _ _ _ _ _ _ s s' S hS ι _ φ _ hv l O θ e hStalk hInt hCompat
  have hcol : ∀ (b : B) (x : ℝ), 0 ≤ x → x ≤ 1/4 → S (b, endTau cylBot x) = s b := by
    intro b x hx0 hx1
    refine hS.1 b _ ?_
    rw [endTau_val (Or.inl rfl) hx0 (by linarith only [hx1])]
    unfold endEps
    rw [if_pos (show (cylBot.val : ℝ) = 0 from rfl), one_mul]
    show (0:ℝ) + x ≤ 1/3
    linarith only [hx1]
  have hsig : ((if cylBot.val = 0 then 1 else -1 : ℤˣ) * (-1 : ℤˣ) ^ (n + r)) =
      (-1 : ℤˣ) ^ (n + r) := by
    rw [if_pos (show (cylBot.val : ℝ) = 0 from rfl), one_mul]
  exact (congrArg (fun σ => IsCylEndFrame R S φ hv l cylBot σ O θ e) hsig).mp
    (end_frame R S φ hv l O θ e hStalk hInt hCompat cylBot (Or.inl rfl) s hcol)

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Bottom
end
