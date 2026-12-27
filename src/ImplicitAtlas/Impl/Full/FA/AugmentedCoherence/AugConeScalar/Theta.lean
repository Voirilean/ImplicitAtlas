import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugConeScalar.BaseChange
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.TransportAction
import ImplicitAtlas.Specs.Full.GA.OrientationDescent

/-!
The base change `θ_x : R ⊗ O_x ≃ O'_x` obtained from identifications of the integral and of the
`R`-orientation systems of an atlas, and its independence of the chart.
-/

open CategoryTheory TopologicalSpace
open scoped TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.GA
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence (obsLineAction_inv_comp')

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugConeScalar

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable {κ : Type} [DecidableEq κ] {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  {d : ℤ} (A : GA.Atlas Z κ d) (R : Type) [CommRing R]
  (O : GA.OrientationSystem Z ℤ) (e : GA.OrientationIdentification A ℤ O)
  (O' : GA.OrientationSystem Z R) (e' : GA.OrientationIdentification A R O')

/-- The integral identification as an additive equivalence. -/
def eAdd (x : Z) (I : Finset κ) (y : A.Regular I)
    (p : GA.Foot A.transitions ∅ I y.val (A.base x)) : O.fiber x ≃+ HomL ℤ A I y :=
  { Equiv.ofBijective (fun v => e I x y p v)
      ⟨EquivLike.injective (e I x y p), EquivLike.surjective (e I x y p)⟩ with
    map_add' := fun a b => map_add (e I x y p) a b }

/-- The base change at `x`, computed in the chart `(I, y)`. -/
def thetaAt (x : Z) (I : Finset κ) (y : A.Regular I)
    (p : GA.Foot A.transitions ∅ I y.val (A.base x)) : R ⊗[ℤ] O.fiber x ≃ₗ[R] O'.fiber x :=
  (LinearEquiv.ofBijective (bcLin R A I y (eAdd A O e x I y p))
    (bcLin_bijective R A I y (eAdd A O e x I y p))).trans (e' I x y p).symm

theorem e_thetaAt (x : Z) (I : Finset κ) (y : A.Regular I)
    (p : GA.Foot A.transitions ∅ I y.val (A.base x)) (t : R ⊗[ℤ] O.fiber x) :
    e' I x y p (thetaAt A R O e O' e' x I y p t) = bcLin R A I y (eAdd A O e x I y p) t :=
  (e' I x y p).apply_symm_apply _

variable (he : GA.CompatibleIdentification A ℤ O e) (he' : GA.CompatibleIdentification A R O' e')

include he he' in
theorem thetaAt_step (x : Z) (I J : Finset κ) (h : I ⊆ J) (y : A.Regular I) (z : A.Regular J)
    (p : GA.Foot A.transitions ∅ I y.val (A.base x))
    (q : GA.Foot A.transitions I J z.val y.val)
    (r : GA.Foot A.transitions ∅ J z.val (A.base x)) :
    thetaAt A R O e O' e' x I y p = thetaAt A R O e O' e' x J z r := by
  obtain ⟨u, hm, -, -, -, -, hu⟩ := he.2.2
  obtain ⟨u', -, -, -, -, -, hu'⟩ := he'.2.2
  obtain ⟨c⟩ := hm I J h y z q
  refine LinearEquiv.ext fun t => (e' I x y p).injective ?_
  have h1 : e' I x y p (thetaAt A R O e O' e' x J z r t) =
      GA.NormalComparison A R u' I J h y z q c
        (e' J x z r (thetaAt A R O e O' e' x J z r t)) :=
    hu' I J h y z x p q c _
  rw [e_thetaAt, h1, e_thetaAt]
  have hg : ∀ g : O.fiber x, e I x y p g =
      GA.NormalComparison A ℤ u I J h y z q c (e J x z r g) := fun g =>
    hu I J h y z x p q c g
  clear h1
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul s g =>
    rw [bcLin_tmul, bcLin_tmul, map_smul, comparison_bc ℤ R A u u' I J h y z q c]
    exact congrArg (fun f => s • bc ℤ R A I y f) (hg g)
  | add a b ha hb => simp only [map_add, ha, hb]

include he he' in
theorem thetaAt_act (x : Z) (I : Finset κ) (y : A.Regular I)
    (p : GA.Foot A.transitions ∅ I y.val (A.base x)) (g : GA.Gamma A.lab I)
    (p' : GA.Foot A.transitions ∅ I (A.regularAct I g y).val (A.base x)) :
    thetaAt A R O e O' e' x I y p = thetaAt A R O e O' e' x I (A.regularAct I g y) p' := by
  have hZ : ∀ v : O.fiber x, e I x (A.regularAct I g y) p' v =
      GA.homTransport A ℤ I y g (e I x y p v) := by
    intro v
    refine DFunLike.ext _ _ fun w => ?_
    have h1 := he.2.1.1 I x y p g p' v ((GA.obsLineAction (R := ℤ) A.lab I g⁻¹).hom w)
    have h2 : (GA.obsLineAction (R := ℤ) A.lab I g).hom
        ((GA.obsLineAction (R := ℤ) A.lab I g⁻¹).hom w) = w := by
      have := DFunLike.congr_fun
        (ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.obsLineAction_inv_comp
          A ℤ I g) w
      exact this
    rw [h2] at h1
    exact h1
  have hR : ∀ v : O'.fiber x, e' I x (A.regularAct I g y) p' v =
      GA.homTransport A R I y g (e' I x y p v) := by
    intro v
    refine DFunLike.ext _ _ fun w => ?_
    have h1 := he'.2.1.1 I x y p g p' v ((GA.obsLineAction (R := R) A.lab I g⁻¹).hom w)
    have h2 : (GA.obsLineAction (R := R) A.lab I g).hom
        ((GA.obsLineAction (R := R) A.lab I g⁻¹).hom w) = w := by
      have := DFunLike.congr_fun
        (ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.obsLineAction_inv_comp
          A R I g) w
      exact this
    rw [h2] at h1
    exact h1
  refine LinearEquiv.ext fun t => (e' I x (A.regularAct I g y) p').injective ?_
  rw [e_thetaAt, hR, e_thetaAt]
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, GA.homTransport, LinearMap.zero_comp, LinearMap.comp_zero]
  | tmul s v =>
    have h1 : bcLin R A I (A.regularAct I g y) (eAdd A O e x I (A.regularAct I g y) p')
        (s ⊗ₜ[ℤ] v) =
        s • GA.homTransport A R I y g (bc ℤ R A I y (e I x y p v)) := by
      rw [bcLin_tmul, transport_bc]
      exact congrArg (fun f => s • bc ℤ R A I (A.regularAct I g y) f) (hZ v)
    rw [h1, bcLin_tmul]
    change GA.homTransport A R I y g (s • bc ℤ R A I y (e I x y p v)) = _
    unfold GA.homTransport
    rw [LinearMap.smul_comp, LinearMap.comp_smul]
  | add a b ha hb =>
    simp only [map_add, GA.homTransport, LinearMap.add_comp, LinearMap.comp_add] at ha hb ⊢
    rw [ha, hb]

include he he' in
theorem thetaAt_indep (x : Z) (I J : Finset κ) (y : A.Regular I) (z : A.Regular J)
    (p : GA.Foot A.transitions ∅ I y.val (A.base x))
    (q : GA.Foot A.transitions ∅ J z.val (A.base x)) :
    thetaAt A R O e O' e' x I y p = thetaAt A R O e O' e' x J z q := by
  have hx1 : A.base x ∈ A.charts.foot ∅ I := by
    obtain ⟨h0, m, hz⟩ := p
    exact hz ▸ (A.transitions.psi ∅ I h0 ⟨y.val, m⟩).property
  have hx2 : A.base x ∈ A.charts.foot ∅ J := by
    obtain ⟨h0, m, hz⟩ := q
    exact hz ▸ (A.transitions.psi ∅ J h0 ⟨z.val, m⟩).property
  have hx : A.base x ∈ A.charts.foot ∅ (I ∪ J) := by
    rw [← A.compatible.2.2.2.2.1 ∅ I J (Finset.empty_subset _) (Finset.empty_subset _)]
    exact ⟨hx1, hx2⟩
  obtain ⟨w, hw⟩ := A.transitions.surj ∅ (I ∪ J) (Finset.empty_subset _) ⟨A.base x, hx⟩
  have r : GA.Foot A.transitions ∅ (I ∪ J) w.val (A.base x) :=
    ⟨Finset.empty_subset _, w.property, congrArg Subtype.val hw⟩
  have main : ∀ (K : Finset κ) (hK : K ⊆ I ∪ J) (a : A.Regular K)
      (pa : GA.Foot A.transitions ∅ K a.val (A.base x)),
      ∃ (hreg : w.val ∈ A.charts.reg (I ∪ J)),
        thetaAt A R O e O' e' x K a pa =
          thetaAt A R O e O' e' x (I ∪ J) ⟨w.val, hreg⟩ r := by
    intro K hK a pa
    obtain ⟨y1, q1, p1⟩ :=
      (A.compatible.2.1 ∅ K (I ∪ J) (Finset.empty_subset _) hK w.val (A.base x)).mp r
    obtain ⟨g, hg⟩ : ∃ g : GA.Gamma A.lab K, A.charts.act K g a.val = y1 := by
      obtain ⟨h1, m1, e1⟩ := pa
      obtain ⟨h2, m2, e2⟩ := p1
      obtain ⟨g, -, hg⟩ := (A.transitions.orbit ∅ K h1 ⟨a.val, m1⟩ ⟨y1, m2⟩).mp
        (Subtype.ext (e1.trans e2.symm))
      exact ⟨g, hg⟩
    have hv : (A.regularAct K g a).val = y1 := hg
    have p1' : GA.Foot A.transitions ∅ K (A.regularAct K g a).val (A.base x) := hv ▸ p1
    have q1' : GA.Foot A.transitions K (I ∪ J) w.val (A.regularAct K g a).val := hv ▸ q1
    have hreg : w.val ∈ A.charts.reg (I ∪ J) :=
      (A.lifts K (I ∪ J) hK w.val _ q1' (A.regularAct K g a).property).1
    refine ⟨hreg, ?_⟩
    rw [thetaAt_act A R O e O' e' he he' x K a pa g p1']
    exact thetaAt_step A R O e O' e' he he' x K (I ∪ J) hK _ ⟨w.val, hreg⟩ p1' q1' r
  obtain ⟨_, h1⟩ := main I Finset.subset_union_left y p
  obtain ⟨_, h2⟩ := main J Finset.subset_union_right z q
  exact h1.trans h2.symm

/-- The base change at `x`. -/
def thetaX (x : Z) : R ⊗[ℤ] O.fiber x ≃ₗ[R] O'.fiber x :=
  thetaAt A R O e O' e' x (A.covering x).choose
    ⟨(A.covering x).choose_spec.choose, (A.covering x).choose_spec.choose_spec.1⟩
    (A.covering x).choose_spec.choose_spec.2

include he he' in
theorem e_thetaX (x : Z) (I : Finset κ) (y : A.Regular I)
    (p : GA.Foot A.transitions ∅ I y.val (A.base x)) (t : R ⊗[ℤ] O.fiber x) :
    e' I x y p (thetaX A R O e O' e' x t) = bcLin R A I y (eAdd A O e x I y p) t := by
  have h : thetaX A R O e O' e' x = thetaAt A R O e O' e' x I y p :=
    thetaAt_indep A R O e O' e' he he' x _ I _ y _ p
  rw [h, e_thetaAt]

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugConeScalar
