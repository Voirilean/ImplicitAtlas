import Mathlib
import ImplicitAtlas.Specs.Full.GA.OrientationExistence
import ImplicitAtlas.Specs.Full.GA.RelativeExtension
import ImplicitAtlas.Specs.Full.GA.BoundaryRestriction
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeOrbit
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeModel
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeExcision
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgePointCross

open CategoryTheory TopologicalSpace
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.GA
namespace Impl.BoundaryExact
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 2000000

section Abstract
variable (R : Type) [CommRing R]

theorem edgeProductSquare
    {U U' V₁ V₁' N : Type} [TopologicalSpace U] [TopologicalSpace U'] [TopologicalSpace V₁]
    [TopologicalSpace V₁'] [TopologicalSpace N]
    (l : HA.RelativeShuffleLeibniz R)
    (a : U ≃ₜ U') (e : V₁ ≃ₜ V₁') (z : U) (y : V₁) (y₂ : V₁') (n₀ : N) (hy₂ : e y = y₂)
    {p₀ : V₁ × N} {q₀ : V₁' × N}
    (hw : p₀ = (y, n₀)) (hw' : q₀ = (y₂, n₀))
    (hq : q₀ = (e.prodCongr (Homeomorph.refl N)) p₀)
    {k k' m m' n : ℕ} (hk : k = m + n) (hk' : k' = m' + n) (hkk : k = k') (hmm : m = m')
    (hb : Function.Bijective (HA.pointCross R l y n₀ m n))
    (hb' : Function.Bijective (HA.pointCross R l y₂ n₀ m' n))
    (TA : HA.pointH R z k ≃ₗ[R] HA.pointH R p₀ k)
    (TB : HA.pointH R (a z) k' ≃ₗ[R] HA.pointH R q₀ k')
    (sq : ∀ x : HA.pointH R z k,
      cast (congrArg (fun v : V₁' × N => ↥(HA.pointH R v k')) hq)
        (TB (castPt R (a z) hkk (HA.pointHomeomorph R a z k x))) =
      HA.pointHomeomorph R (e.prodCongr (Homeomorph.refl N)) p₀ k' (castPt R p₀ hkk (TA x)))
    (x : HA.pointH R y m) (nn : HA.pointH R n₀ n) :
    castPt R (a z) hkk (HA.pointHomeomorph R a z k
        (TA.symm ((NormalProduct.inverseCross R l p₀ y n₀ hw k m n hk hb).symm
          (x ⊗ₜ[R] nn)))) =
      TB.symm ((NormalProduct.inverseCross R l q₀ y₂ n₀ hw' k' m' n hk' hb').symm
        ((castPt R y₂ hmm (cast (congrArg (fun v : V₁' => ↥(HA.pointH R v m)) hy₂)
          (HA.pointHomeomorph R e y m x))) ⊗ₜ[R] nn)) := by
  subst hkk hmm hy₂
  subst hw
  subst hq
  subst hk
  refine ((LinearEquiv.eq_symm_apply TB).mpr ?_)
  have h1 := sq (TA.symm ((NormalProduct.inverseCross R l _ y n₀ rfl (m + n) m n rfl hb).symm
    (x ⊗ₜ[R] nn)))
  simp only [LinearEquiv.apply_symm_apply, cast_eq] at h1
  refine h1.trans ?_
  exact crossLeftHomeomorph R l e y n₀ m n x nn

end Abstract


section Formulas

theorem mpr2_symm_apply {S : Type} [CommRing S] {M M' P P' N Q : ModuleCat.{0} S}
    (h1 : M = M') (h2 : P = P') (T : ↥M' ≃ₗ[S] ↥Q) (IC : ↥Q ≃ₗ[S] ↥P' ⊗[S] ↥N)
    (a : ↥P) (nn : ↥N) :
    (Eq.mpr (congrArg (fun t : ModuleCat.{0} S => ↥t ≃ₗ[S] ↥P ⊗[S] ↥N) h1)
      (Eq.mpr (congrArg (fun t : ModuleCat.{0} S => ↥M' ≃ₗ[S] ↥t ⊗[S] ↥N) h2)
        (T.trans IC))).symm (a ⊗ₜ[S] nn) =
      (eqToHom h1.symm).hom (T.symm (IC.symm ((eqToHom h2).hom a ⊗ₜ[S] nn))) := by
  subst h1 h2
  rfl

theorem eqToHom_cancel {S : Type} [CommRing S] {L L' : ModuleCat.{0} S} (h : L = L')
    (v : ↥L') : (eqToHom h).hom ((eqToHom h.symm).hom v) = v := by
  subst h
  rfl

variable {X : Type} [TopologicalSpace X] {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X]
  {d : ℤ}

theorem regDim_split (B : Atlas X ι d) (I J : Finset ι) (h : I ⊆ J) (y : B.Regular I) :
    regDim B J = regDim B I + dimE B.lab (J \ I) := by
  have hd := B.regular_dimension I y.val y.property
  have hs := NormalProduct.sum_dim B.lab h
  unfold regDim
  omega

theorem regDim_split_boundary (B : Atlas X ι d) (I J : Finset ι) (h : I ⊆ J) (y : B.Regular I)
    (hy : y.val ∈ B.charts.bd I) :
    regDim B J - 1 = (regDim B I - 1) + dimE B.lab (J \ I) := by
  have hd := B.regular_dimension I y.val y.property
  have hp := hd.2 hy
  have hs := NormalProduct.sum_dim B.lab h
  unfold regDim
  omega

theorem chartDecomposition_symm_boundary (A : Atlas X ι d) (R : Type) [CommRing R]
    (u : NormalProductLaws A R) (I J : Finset ι) (h : I ⊆ J)
    (y : A.Regular I) (z : A.Regular J) (p : Foot A.transitions I J z.val y.val)
    (c : NormalModel A I J y z) (hy : y.val ∈ A.charts.bd I) (hz : z.val ∈ A.charts.bd J)
    (he : (⟨z, hz⟩ : BoundaryRegular A J) ∈ (c.edgeAt hz).source)
    (heq : (c.edgeAt hz) ⟨z, hz⟩ = ((⟨y, hy⟩ : BoundaryRegular A I), (0 : E A.lab (J \ I))))
    (hn : regDim A J - 1 = (regDim A I - 1) + dimE A.lab (J \ I))
    (a : chartLine A I y R) (nn : ObsLine A.lab (J \ I) R) :
    (chartDecomposition A R u I J h y z p c).symm (a ⊗ₜ[R] nn) =
      (eqToHom (chartLine_of_bd A J z hz R).symm).hom
        ((HA.pointTransport R u.excision (c.edgeAt hz) ⟨z, hz⟩ he (regDim A J - 1)).symm
          ((NormalProduct.inverseCross R u.leibniz ((c.edgeAt hz) ⟨z, hz⟩) (⟨y, hy⟩ : BoundaryRegular A I)
            (0 : E A.lab (J \ I)) heq (regDim A J - 1) (regDim A I - 1) (dimE A.lab (J \ I)) hn
            (u.boundary I J h y z p c hy)).symm
            (((eqToHom (chartLine_of_bd A I y hy R)).hom a) ⊗ₜ[R] nn))) := by
  unfold chartDecomposition
  dsimp only [id_eq]
  rw [dif_pos hy]
  exact mpr2_symm_apply (chartLine_of_bd A J z hz R) (chartLine_of_bd A I y hy R) _ _ a nn

theorem chartDecomposition_symm_interior (A : Atlas X ι d) (R : Type) [CommRing R]
    (u : NormalProductLaws A R) (I J : Finset ι) (h : I ⊆ J)
    (y : A.Regular I) (z : A.Regular J) (p : Foot A.transitions I J z.val y.val)
    (c : NormalModel A I J y z) (hy : y.val ∉ A.charts.bd I) (hz : z.val ∉ A.charts.bd J)
    (hn : regDim A J = regDim A I + dimE A.lab (J \ I))
    (a : chartLine A I y R) (nn : ObsLine A.lab (J \ I) R) :
    (chartDecomposition A R u I J h y z p c).symm (a ⊗ₜ[R] nn) =
      (eqToHom (chartLine_of_not_bd A J z hz R).symm).hom
        ((HA.pointTransport R u.excision c.chart z c.atSource (regDim A J)).symm
          ((NormalProduct.inverseCross R u.leibniz (c.chart z) y (0 : E A.lab (J \ I)) c.atPoint
            (regDim A J) (regDim A I) (dimE A.lab (J \ I)) hn
            (u.interior I J h y z p c hy)).symm
            (((eqToHom (chartLine_of_not_bd A I y hy R)).hom a) ⊗ₜ[R] nn))) := by
  unfold chartDecomposition
  dsimp only [id_eq]
  rw [dif_neg hy]
  exact mpr2_symm_apply (chartLine_of_not_bd A J z hz R) (chartLine_of_not_bd A I y hy R) _ _ a nn

end Formulas


section Assembly

theorem pointHomeomorph_castPt {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (S : Type) [CommRing S] (e : Y ≃ₜ Z) (w : Y) {k k' : ℕ} (hk : k = k')
    (x : ↥(HA.pointH S w k)) :
    HA.pointHomeomorph S e w k' (castPt S w hk x) =
      castPt S (e w) hk (HA.pointHomeomorph S e w k x) := by
  subst hk
  rfl

theorem pointTransport_castPt {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Y] [T2Space Z] (S : Type) [CommRing S] (u : HA.PointExcision S)
    (e : PartialHomeomorph Y Z) (w : Y) (hw : w ∈ e.source) {k k' : ℕ} (hk : k = k')
    (x : ↥(HA.pointH S w k)) :
    HA.pointTransport S u e w hw k' (castPt S w hk x) =
      castPt S (e w) hk (HA.pointTransport S u e w hw k x) := by
  subst hk
  rfl

variable {X : Type} [TopologicalSpace X] {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X]
  {d : ℤ}

theorem edgeLine_eq (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (R : Type) [CommRing R]
    (I : Finset ι) (y : (boundaryAtlas A h).Regular I)
    (a : ↥(chartLine A I ⟨y.val.val, y.property⟩ R)) :
    edgeLine A h R I y a =
      (eqToHom (chartLine_of_not_bd (boundaryAtlas A h) I y (fun h0 => h0) R).symm).hom
        (castPt R y (Eq.symm (regDim_boundaryAtlas A h I))
          (edgeMapPt A h R I y
            ((eqToHom (chartLine_of_bd A I ⟨y.val.val, y.property⟩ y.val.property R)).hom a))) := by
  rw [edgeLine_apply, eqToHom_symm_mpr (chartLine_of_not_bd (boundaryAtlas A h) I y (fun h0 => h0) R),
    eqToHom_eq_cast (chartLine_of_bd A I ⟨y.val.val, y.property⟩ y.val.property R) a]

theorem edgeLine_decomposition (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (R : Type)
    [CommRing R] (I J : Finset ι) (hIJ : I ⊆ J)
    (y : (boundaryAtlas A h).Regular I) (z : (boundaryAtlas A h).Regular J)
    (r : Foot (boundaryAtlas A h).transitions I J z.val y.val)
    (c : NormalModel A I J ⟨y.val.val, y.property⟩ ⟨z.val.val, z.property⟩)
    (u : NormalProductLaws A R) (ub : NormalProductLaws (boundaryAtlas A h) R)
    (rA : Foot A.transitions I J z.val.val y.val.val)
    (cb : NormalModel (boundaryAtlas A h) I J y z)
    (hs : ∀ w, w ∈ (c.edgeAt z.val.property).source ↔ edgeSwap A h J w ∈ cb.chart.source)
    (ht : ∀ w ∈ (c.edgeAt z.val.property).source,
      cb.chart (edgeSwap A h J w) = (edgeSwap A h I ((c.edgeAt z.val.property) w).1, ((c.edgeAt z.val.property) w).2))
    (a : chartLine A I ⟨y.val.val, y.property⟩ R) (nn : ObsLine A.lab (J \ I) R) :
    edgeLine A h R J z
      ((chartDecomposition A R u I J hIJ ⟨y.val.val, y.property⟩ ⟨z.val.val, z.property⟩ rA c).symm
        (a ⊗ₜ[R] nn)) =
      (chartDecomposition (boundaryAtlas A h) R ub I J hIJ y z r cb).symm
        (edgeLine A h R I y a ⊗ₜ[R] nn) := by
  have hy : (⟨y.val.val, y.property⟩ : A.Regular I).val ∈ A.charts.bd I := y.val.property
  have hz : (⟨z.val.val, z.property⟩ : A.Regular J).val ∈ A.charts.bd J := z.val.property
  have hz' : (⟨⟨z.val.val, z.property⟩, hz⟩ : BoundaryRegular A J) ∈ (c.edgeAt z.val.property).source :=
    (c.edgeAtSource z.val.property _).2 c.atSource
  have heq : (c.edgeAt z.val.property) ⟨⟨z.val.val, z.property⟩, hz⟩ =
      ((⟨⟨y.val.val, y.property⟩, hy⟩ : BoundaryRegular A I), (0 : E A.lab (J \ I))) := by
    have eq := (c.edgeAtEq z.val.property _ hz').trans c.atPoint
    obtain ⟨he₁, he₂⟩ := Prod.mk.inj eq
    exact Prod.ext (Subtype.ext he₁) he₂
  have hq : cb.chart z = ((edgeSwap A h I).prodCongr (Homeomorph.refl (E A.lab (J \ I))))
      ((c.edgeAt z.val.property) ⟨⟨z.val.val, z.property⟩, hz⟩) := ht _ hz'
  rw [chartDecomposition_symm_boundary A R u I J hIJ _ _ rA c hy hz hz' heq
    (regDim_split_boundary A I J hIJ _ hy) a nn]
  rw [chartDecomposition_symm_interior (boundaryAtlas A h) R ub I J hIJ y z r cb
    (fun h0 => h0) (fun h0 => h0) (regDim_split (boundaryAtlas A h) I J hIJ y)
    (edgeLine A h R I y a) nn]
  rw [edgeLine_eq A h R J z, eqToHom_cancel, edgeLine_eq A h R I y a, eqToHom_cancel]
  refine congrArg (⇑(eqToHom (chartLine_of_not_bd (boundaryAtlas A h) J z (fun h0 => h0) R).symm).hom) ?_
  refine edgeProductSquare R u.leibniz (edgeSwap A h J) (edgeSwap A h I)
    ⟨⟨z.val.val, z.property⟩, hz⟩ ⟨⟨y.val.val, y.property⟩, hy⟩ y (0 : E A.lab (J \ I)) rfl
    heq cb.atPoint hq (regDim_split_boundary A I J hIJ _ hy)
    (regDim_split (boundaryAtlas A h) I J hIJ y)
    (regDim_boundaryAtlas A h J).symm (regDim_boundaryAtlas A h I).symm
    (u.boundary I J hIJ _ _ rA c hy) (ub.interior I J hIJ y z r cb (fun h0 => h0))
    (HA.pointTransport R u.excision (c.edgeAt z.val.property) ⟨⟨z.val.val, z.property⟩, hz⟩ hz' (regDim A J - 1))
    (HA.pointTransport R ub.excision cb.chart z cb.atSource (regDim (boundaryAtlas A h) J))
    ?_ _ nn
  intro x
  rw [← pointHomeomorph_castPt, ← pointTransport_castPt]
  exact transportSquare R u.excision (edgeSwap A h J) ((edgeSwap A h I).prodCongr
    (Homeomorph.refl (E A.lab (J \ I)))) (c.edgeAt z.val.property) cb.chart hs ht ⟨⟨z.val.val, z.property⟩, hz⟩ hz'
    (regDim (boundaryAtlas A h) J) _

/-- **Pardon Def. 4.1.3, Remark 4.4.1**: the normal extension commutes with the edge
identification of chart lines.  Restricting a normal model `c` of `A` to the boundary gives a normal
model `cb` of the boundary atlas, and extending `f : o_{E_I} → o_{X_I^reg, y}` by the identity on the
normal factor and then applying the edge line at `J` equals applying the edge line at `I` to `f` and
then extending in the boundary atlas. -/
theorem extensionSquare {R : Type} [CommRing R] (A : Atlas X ι d) (h : BoundaryRestrictionValid A)
    (I J : Finset ι) (hIJ : I ⊆ J)
    (y : (boundaryAtlas A h).Regular I) (z : (boundaryAtlas A h).Regular J)
    (r : Foot (boundaryAtlas A h).transitions I J z.val y.val)
    (c : NormalModel A I J ⟨y.val.val, y.property⟩ ⟨z.val.val, z.property⟩)
    (u : NormalProductLaws A R) (ub : NormalProductLaws (boundaryAtlas A h) R)
    (rA : Foot A.transitions I J z.val.val y.val.val) :
    ∃ cb : NormalModel (boundaryAtlas A h) I J y z,
      ∀ f : ObsLine A.lab I R →ₗ[R] chartLine A I ⟨y.val.val, y.property⟩ R,
      (edgeLine A h R J z).toLinearMap ∘ₗ
          normalExtension A R u I J hIJ ⟨y.val.val, y.property⟩ ⟨z.val.val, z.property⟩ rA c f =
        normalExtension (boundaryAtlas A h) R ub I J hIJ y z r cb
          ((edgeLine A h R I y).toLinearMap ∘ₗ f) := by
  obtain ⟨cb, hs, ht⟩ := restrictEdgeModel A h I J hIJ y z r c
  refine ⟨cb, fun f => ?_⟩
  refine LinearMap.ext fun o => ?_
  have hobs : obsDecomposition (boundaryAtlas A h) R ub I J hIJ = obsDecomposition A R u I J hIJ :=
    rfl
  show (edgeLine A h R J z)
      ((chartDecomposition A R u I J hIJ ⟨y.val.val, y.property⟩ ⟨z.val.val, z.property⟩ rA c).symm
        (TensorProduct.map f (LinearMap.id : ObsLine A.lab (J \ I) R →ₗ[R] ObsLine A.lab (J \ I) R)
          (obsDecomposition A R u I J hIJ o))) =
    (chartDecomposition (boundaryAtlas A h) R ub I J hIJ y z r cb).symm
      (TensorProduct.map ((edgeLine A h R I y).toLinearMap ∘ₗ f)
        (LinearMap.id : ObsLine A.lab (J \ I) R →ₗ[R] ObsLine A.lab (J \ I) R)
        (obsDecomposition (boundaryAtlas A h) R ub I J hIJ o))
  rw [hobs]
  generalize obsDecomposition A R u I J hIJ o = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a nn =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    exact edgeLine_decomposition A h R I J hIJ y z r c u ub rA cb hs ht (f a) nn
  | add t t' ih ih' =>
    simp only [map_add]
    rw [ih, ih']

end Assembly

end Impl.BoundaryExact
end ImplicitAtlas.Full.GA
end
