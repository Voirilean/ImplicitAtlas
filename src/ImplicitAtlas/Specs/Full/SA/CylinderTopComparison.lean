import ImplicitAtlas.Specs.Full.SA.CylinderOrientation
import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Basic
import ImplicitAtlas.Impl.Full.HA.StandardShuffleRegression
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class.Det
open CategoryTheory TopologicalSpace Opposite Bundle Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.GA.Impl.ReliefStalk ImplicitAtlas.Full.HA.Impl.LocalExcision
open scoped Manifold ContDiff Topology TensorProduct
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

open ImplicitAtlas.Full.HA.StandardShuffleRegression
namespace ImplicitAtlas.Specs.Full.SA.CylinderTopComparison
abbrev rc (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (x : X) {m n : ℕ} (h : m = n) :
    HA.pointH R x m →ₗ[R] HA.pointH R x n :=
  HA.relCast R (congrArg (fun k => HA.pointH R x k) h)


private theorem intervalMap_le (u : Pt 1) : ((u.val (1 : Fin 2) : NNReal) : ℝ) ≤ 1 := by
  have h : ((u.val (0 : Fin 2) : NNReal) : ℝ) + ((u.val (1 : Fin 2) : NNReal) : ℝ) = 1 := by
    have h' : ∑ k : Fin 2, u.val k = 1 := u.2
    rw [Fin.sum_univ_two] at h'
    exact_mod_cast h'
  exact (le_add_of_nonneg_left (NNReal.coe_nonneg _)).trans (by rw [h])

/-- The identity parametrisation of the unit interval. -/
def intervalMap : C(Pt 1, unitInterval) :=
  ⟨fun u => ⟨((u.val (1 : Fin 2) : NNReal) : ℝ), NNReal.coe_nonneg _, intervalMap_le u⟩,
    Continuous.subtype_mk (NNReal.continuous_coe.comp
      ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val)) _⟩

/-- The `1`-chain of the interval. -/
def gamma (R : Type) [CommRing R] : singularChain R unitInterval 1 := single R intervalMap 1


def ts (c : ℝ) (μ : unitInterval) : C(unitInterval, VFC.Rn 1) :=
  ⟨fun l => (c * ((l:ℝ) - μ)) • EuclideanSpace.single (0 : Fin 1) (1:ℝ),
    (continuous_const.mul (continuous_subtype_val.sub continuous_const)).smul continuous_const⟩

/-- The standard generator of `H_1(ℝ, ℝ ∖ 0)` as a point class. -/
def gen1 (R : Type) [CommRing R] : HA.pointH R (0 : VFC.Rn 1) 1 :=
  HA.relCast R (SA.vectorOrientation_eq R 1 (VFC.Rn 1)) (SA.standardGenerator R 1)


/-- The inward direction at the end `t₀`. -/
def endEps (t₀ : Set.Icc (0:ℝ) 1) : ℝ := if t₀.val = 0 then 1 else -1

/-- The point at distance `x` from the end `t₀`. -/
def endTau (t₀ : Set.Icc (0:ℝ) 1) (x : ℝ) : Set.Icc (0:ℝ) 1 :=
  Set.projIcc (0:ℝ) 1 zero_le_one (t₀.val + endEps t₀ * x)

/-- The distance from the end `t₀`. -/
def endSig (t₀ t : Set.Icc (0:ℝ) 1) : ℝ := |t.val - t₀.val|

theorem endTau_val {t₀ : Set.Icc (0:ℝ) 1} (ht₀ : t₀.val = 0 ∨ t₀.val = 1) {x : ℝ} (h0 : 0 ≤ x)
    (h1 : x ≤ 1) : (endTau t₀ x).val = t₀.val + endEps t₀ * x := by
  have h : t₀.val + endEps t₀ * x ∈ Set.Icc (0:ℝ) 1 := by
    unfold endEps
    rcases ht₀ with h | h
    · rw [if_pos h, h, zero_add, one_mul]
      exact ⟨h0, h1⟩
    · rw [if_neg (by rw [h]; exact one_ne_zero), h]
      exact ⟨by linarith, by linarith⟩
  unfold endTau
  rw [Set.projIcc_of_mem zero_le_one h]


def BoundaryValues : Prop :=
  ∀ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {ι : Type} [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d)
    (O : GA.OrientationSystem X R) (e : GA.OrientationIdentification A R O)
    (hCompat : GA.CompatibleIdentification A R O e) (I : Finset ι) (U : Opens X)
    (a : O.openModule.obj U) (x : X) (hx : x ∈ U) (y : GA.BoundaryRegular A I)
    (p : GA.Foot A.transitions ∅ I y.val.val (A.base x)) (w : GA.ObsLine A.lab I R)
    (V : Set (GA.BoundaryRegular A I)) (hVo : IsOpen V) (yV : ↥V) (hyV : yV.1 = y)
    (GC : C(↥V × unitInterval, A.Regular I)) (hG0 : ∀ w : ↥V, GC (w, 0) = w.1.1)
    (σ : C(A.Regular I, ℝ)) (τ₁ : ℝ) (hτ : 0 < τ₁)
    (hσG : ∀ (w : ↥V) (s : unitInterval), σ (GC (w, s)) = τ₁ * s.1)
    (hσB : ∀ z ∈ bdSet A I, σ z = 0) (hinj : Function.Injective GC) ,
    ∃ (m : ℕ) (hm : GA.regDim A I = m + 1) (W' : Opens (A.Regular I)), y.val ∈ W' ∧
      ∃ (α : HA.pointH R yV m),
        (∀ hjV : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ :
            C(↥V, GA.BoundaryRegular A I)) {yV}ᶜ {y}ᶜ,
          (eqToHom (GA.chartLine_of_bd A I y.val y.property R)).hom
              (e I x y.val p (HA.openGerm O.openModule U x hx a) w) =
            rc R y (show m = GA.regDim A I - 1 by omega)
              (HA.pointMap R yV y m ⟨Subtype.val, continuous_subtype_val⟩ hjV α)) ∧
        (∀ (μ : unitInterval), μ ≠ 0 → μ ≠ 1 → GC (yV, μ) ∈ W' →
          ∀ (x' : X) (hx' : x' ∈ U)
            (p' : GA.Foot A.transitions ∅ I (GC (yV, μ)).val (A.base x'))
            (hnb : (GC (yV, μ)).val ∉ A.charts.bd I),
            ∃ hG : Set.MapsTo GC {(yV, μ)}ᶜ {GC (yV, μ)}ᶜ,
              (eqToHom (GA.chartLine_of_not_bd A I (GC (yV, μ)) hnb R)).hom
                  (e I x' (GC (yV, μ)) p' (HA.openGerm O.openModule U x' hx' a) w) =
                rc R (GC (yV, μ)) (show m+1 = GA.regDim A I by omega)
                  ((-1 : R)^m • HA.pointMap R (yV, μ) (GC (yV, μ)) (m+1) GC hG
                    (HA.pointCross R (HA.Impl.ShuffleLeibniz.relativeShuffleLeibniz R) yV μ m 1
                      (α ⊗ₜ[R] (show HA.pointH R μ 1 from
                        cl R ({μ}ᶜ : Set unitInterval) 1 (gamma R))))))

def CompareFrames : Prop :=
  ∀ (R : Type) [CommRing R] (l : HA.RelativeShuffleLeibniz R) {V N E : Type} [TopologicalSpace V]
    [T2Space V] [TopologicalSpace N] [T2Space N] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (r m n d : ℕ) (hdeg : r + m = n + d)
    (hdim : Module.finrank ℝ E = d)
    (v₀ : V) (μ : unitInterval) (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1)
    (G : C(V × unitInterval, N)) (hG : Set.MapsTo G {(v₀,μ)}ᶜ {G (v₀,μ)}ᶜ)
    (εo : HA.pointH R (0 : VFC.Rn r) r) (α : HA.pointH R v₀ m)
    (o : HA.pointH R (0 : VFC.Rn n) n) (w : HA.pointH R (0 : E) d)
    (Mbd : Opens (VFC.Rn r × V)) (hm₀ : ((0 : VFC.Rn r), v₀) ∈ Mbd)
    (χ' : C(Mbd, VFC.Rn n × E)) (hχ' : Set.MapsTo χ' {⟨_,hm₀⟩}ᶜ {((0 : VFC.Rn n), (0 : E))}ᶜ)
    (Mint : Opens (VFC.Rn r × N)) (hz : ((0 : VFC.Rn r), G (v₀,μ)) ∈ Mint)
    (χint : C(Mint, (VFC.Rn n × VFC.Rn 1) × E))
    (hχint : Set.MapsTo χint {⟨_,hz⟩}ᶜ {(((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : E))}ᶜ)
    (D : Opens (Mbd × unitInterval)) (hd₀ : ((⟨_,hm₀⟩ : Mbd), μ) ∈ D)
    (g : C(D, Mint)) (hg : ∀ p : D, (g p).val = (p.val.1.val.1, G (p.val.1.val.2, p.val.2)))
    (ct : ℝ) (hct : ct ≠ 0)
    (H : C(D × unitInterval, (VFC.Rn n × VFC.Rn 1) × E))
    (H0 : ∀ p : D, H (p, 0) = (((χ' p.val.1).1, ts ct μ p.val.2), (χ' p.val.1).2))
    (H1 : ∀ p : D, H (p, 1) = χint (g p))
    (Hne : ∀ (p : D) s, p ≠ ⟨_, hd₀⟩ → H (p, s) ≠ ((0, 0), 0))
    (β : HA.pointH R (⟨_,hm₀⟩ : Mbd) (r+m)) (aint : HA.pointH R (⟨_,hz⟩ : Mint) (r+(m+1)))
    (hι : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(Mbd, VFC.Rn r × V))
      {⟨_,hm₀⟩}ᶜ {((0 : VFC.Rn r), v₀)}ᶜ)
    (hβ : HA.pointMap R (⟨_,hm₀⟩ : Mbd) ((0 : VFC.Rn r), v₀) (r+m)
        ⟨Subtype.val, continuous_subtype_val⟩ hι β =
      HA.pointCross R l (0 : VFC.Rn r) v₀ r m (εo ⊗ₜ[R] α))
    (hιi : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(Mint, VFC.Rn r × N))
      {⟨_,hz⟩}ᶜ {((0 : VFC.Rn r), G (v₀,μ))}ᶜ)
    (haint : HA.pointMap R (⟨_,hz⟩ : Mint) ((0 : VFC.Rn r), G (v₀,μ)) (r+(m+1))
        ⟨Subtype.val, continuous_subtype_val⟩ hιi aint =
      HA.pointCross R l (0 : VFC.Rn r) (G (v₀,μ)) r (m+1) (εo ⊗ₜ[R]
        ((-1 : R)^m • HA.pointMap R (v₀,μ) (G (v₀,μ)) (m+1) G hG
          (HA.pointCross R l v₀ μ m 1 (α ⊗ₜ[R] cl R ({μ}ᶜ : Set unitInterval) 1 (gamma R))))))
    (hk : n+1+d = r+(m+1))
    (hint : HA.pointMap R (⟨_,hz⟩ : Mint) (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : E)) (r+(m+1))
        χint hχint aint =
      rc R _ hk (HA.pointCross R l ((0 : VFC.Rn n), (0 : VFC.Rn 1)) (0 : E) (n+1) d
        (HA.pointCross R l (0 : VFC.Rn n) (0 : VFC.Rn 1) n 1 (o ⊗ₜ[R] gen1 R) ⊗ₜ[R] w))) ,
    HA.pointMap R (⟨_,hm₀⟩ : Mbd) ((0 : VFC.Rn n), (0 : E)) (r+m) χ' hχ' β =
      ((-1 : R)^(m+d) *
        ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class.sgn
          R ct) •
        rc R _ hdeg.symm (HA.pointCross R l (0 : VFC.Rn n) (0 : E) n d (o ⊗ₜ[R] w))
end ImplicitAtlas.Specs.Full.SA.CylinderTopComparison
