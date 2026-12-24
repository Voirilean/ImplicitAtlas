import ImplicitAtlas.Specs.Full.GA.NormalModel
import ImplicitAtlas.Specs.Full.HA.LocalHomologyProduct

/-! Pardon 3.1.1(ix), 3.2.1, 4.1.1–3, 4.2.2 and A.6.2.
The same normal factor occurs on the right of both decompositions. -/
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace ImplicitAtlas.Full.GA
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000
variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X]
  [CompactSpace X] [T2Space X] {d : ℤ}

namespace NormalProduct
variable (L : Labels.{0,0} ι) {I J : Finset ι}

/-- Separate the old coordinates and the normal ones, with inverse by cases. -/
def coordinates (h : I ⊆ J) : E L J ≃ₜ (E L I × E L (J \ I)) where
  toFun e := (eRes L h e, eCompl L h e)
  invFun v a := if ha : a.val ∈ I then v.1 ⟨a.val,ha⟩ else
    v.2 ⟨a.val,Finset.mem_sdiff.mpr ⟨a.property,ha⟩⟩
  left_inv e := by
    funext a
    dsimp
    split <;> rfl
  right_inv v := by
    apply Prod.ext
    · funext a
      change (if ha : a.val ∈ I then v.1 ⟨a.val,ha⟩ else
        v.2 ⟨a.val,Finset.mem_sdiff.mpr ⟨h a.property,ha⟩⟩) = v.1 a
      rw [dif_pos a.property]
    · funext a
      have ha := Finset.mem_sdiff.mp a.property
      change (if hb : a.val ∈ I then v.1 ⟨a.val,hb⟩ else
        v.2 ⟨a.val,Finset.mem_sdiff.mpr ⟨ha.1,hb⟩⟩) = v.2 a
      rw [dif_neg ha.2]
  continuous_toFun := by
    apply continuous_prod_mk.mpr
    refine ⟨(eRes L h).continuous, ?_⟩
    unfold eCompl
    fun_prop
  continuous_invFun := by
    apply continuous_pi
    intro a
    by_cases ha : a.val ∈ I
    · simp only [dif_pos ha]
      exact (continuous_apply _).comp continuous_fst
    · simp only [dif_neg ha]
      exact (continuous_apply _).comp continuous_snd

theorem coordinates_zero (h : I ⊆ J) :
    coordinates L h 0 = ((0 : E L I), (0 : E L (J \ I))) := by
  apply Prod.ext <;> funext a <;> rfl

theorem sum_dim (h : I ⊆ J) : dimE L J = dimE L I + dimE L (J \ I) := by
  unfold dimE
  rw [add_comm, Finset.sum_sdiff h]

/-- The only change of indices is transport by equalities of points and degrees. -/
def inverseCross (R : Type) [CommRing R] (l : HA.RelativeShuffleLeibniz R)
    {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    (w : U × V) (x : U) (v : V) (hw : w = (x,v))
    (r m n : ℕ) (hr : r = m+n) (hb : Function.Bijective (HA.pointCross R l x v m n)) :
    HA.pointH R w r ≃ₗ[R] (HA.pointH R x m ⊗[R] HA.pointH R v n) := by
  subst w
  subst r
  exact (LinearEquiv.ofBijective _ hb).symm
end NormalProduct

variable (A : Atlas X ι d) (R : Type) [CommRing R]

/-- Obligations on the concrete point products. In the chart cases we only
ask for the product at an actual regular footprint with a normal model. -/
structure NormalProductLaws : Prop where
  excision : HA.PointExcision R
  leibniz : HA.RelativeShuffleLeibniz R
  obs : ∀ (I J : Finset ι), I ⊆ J →
    Function.Bijective (HA.pointCross R leibniz (0 : E A.lab I) (0 : E A.lab (J \ I))
      (dimE A.lab I) (dimE A.lab (J \ I)))
  interior : ∀ (I J : Finset ι), I ⊆ J → ∀ (y : A.Regular I) (z : A.Regular J),
    Foot A.transitions I J z.val y.val → NormalModel A I J y z → y.val ∉ A.charts.bd I →
    Function.Bijective (HA.pointCross R leibniz y (0 : E A.lab (J \ I))
      (regDim A I) (dimE A.lab (J \ I)))
  boundary : ∀ (I J : Finset ι), I ⊆ J → ∀ (y : A.Regular I) (z : A.Regular J),
    Foot A.transitions I J z.val y.val → NormalModel A I J y z → ∀ hy : y.val ∈ A.charts.bd I,
    Function.Bijective (HA.pointCross R leibniz (⟨y,hy⟩ : BoundaryRegular A I)
      (0 : E A.lab (J \ I)) (regDim A I - 1) (dimE A.lab (J \ I)))

open NormalProduct

/-- Transport at zero followed by the inverse of the signed point product. -/
def obsDecomposition (u : NormalProductLaws A R) (I J : Finset ι) (h : I ⊆ J) :
    ObsLine A.lab J R ≃ₗ[R] (ObsLine A.lab I R ⊗[R] ObsLine A.lab (J \ I) R) :=
  (HA.pointHomeomorph R (coordinates A.lab h) 0 (dimE A.lab J)).trans
    (inverseCross R u.leibniz (coordinates A.lab h 0) (0 : E A.lab I)
      (0 : E A.lab (J \ I)) (coordinates_zero A.lab h) (dimE A.lab J) (dimE A.lab I)
      (dimE A.lab (J \ I)) (sum_dim A.lab h) (u.obs I J h))

/-- At a boundary point restrict to the boundary before applying excision.
Both branches put the extra obstruction space last. -/
def chartDecomposition (u : NormalProductLaws A R) (I J : Finset ι) (h : I ⊆ J)
    (y : A.Regular I) (z : A.Regular J) (p : Foot A.transitions I J z.val y.val)
    (c : NormalModel A I J y z) :
    chartLine A J z R ≃ₗ[R] (chartLine A I y R ⊗[R] ObsLine A.lab (J \ I) R) := by
  have b := c.boundary z c.atSource
  rw [c.atPoint] at b
  change z.val ∈ A.charts.bd J ↔ y.val ∈ A.charts.bd I at b
  have hd := A.regular_dimension I y.val y.property
  have hs := sum_dim A.lab h
  by_cases hy : y.val ∈ A.charts.bd I
  · have hz := b.mpr hy
    have hp := hd.2 hy
    have hn : regDim A J - 1 = (regDim A I - 1) + dimE A.lab (J \ I) := by
      unfold regDim
      omega
    let z' : BoundaryRegular A J := ⟨z,hz⟩
    let y' : BoundaryRegular A I := ⟨y,hy⟩
    have he : z' ∈ (c.edgeAt hz).source := (c.edgeAtSource hz z').mpr c.atSource
    have heq : (c.edgeAt hz) z' = (y',0) := by
      have eq := (c.edgeAtEq hz z' he).trans c.atPoint
      obtain ⟨he₁,he₂⟩ := Prod.mk.inj eq
      exact Prod.ext (Subtype.ext he₁) he₂
    rw [chartLine_of_bd A J z hz R, chartLine_of_bd A I y hy R]
    exact (HA.pointTransport R u.excision (c.edgeAt hz) z' he (regDim A J - 1)).trans
      (inverseCross R u.leibniz _ y' 0 heq _ _ _ hn (u.boundary I J h y z p c hy))
  · have hz := mt b.mp hy
    have hn : regDim A J = regDim A I + dimE A.lab (J \ I) := by
      unfold regDim
      omega
    rw [chartLine_of_not_bd A J z hz R, chartLine_of_not_bd A I y hy R]
    exact (HA.pointTransport R u.excision c.chart z c.atSource (regDim A J)).trans
      (inverseCross R u.leibniz _ y 0 c.atPoint _ _ _ hn (u.interior I J h y z p c hy))

end ImplicitAtlas.Full.GA
end
