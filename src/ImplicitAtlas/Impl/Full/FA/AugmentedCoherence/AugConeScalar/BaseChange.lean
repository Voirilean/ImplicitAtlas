import ImplicitAtlas.Impl.Full.GA.ScalarOrient.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Enlarge.Coeff
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeExtension
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.Alg
import ImplicitAtlas.Specs.Full.GA.NormalComparison

/-!
Change of coefficients `K → R` on the orientation lines of an atlas: the lines of rank one, the
induced map `bc` on `Hom(o_E, o_reg)`, its compatibility with the normal comparison and with the
group action.
-/

open CategoryTheory TopologicalSpace
open scoped TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.GA
open ImplicitAtlas.Full.GA.Impl.ScalarOrient
  (Chg chg_exists chg_unique chg_smul chg_hom chg_homeo chg_transport chg_symm good_obs good_chart)
open ImplicitAtlas.Full.GA.Impl.BoundaryExact
  (eqToHom_cancel chartDecomposition_symm_boundary chartDecomposition_symm_interior
    regDim_split regDim_split_boundary)
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh
  (degCast inverseCross_symm_tmul)

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugConeScalar

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable (K : Type) [CommRing K] (R : Type) [CommRing R] [Algebra K R]

/-! ### Change of coefficients of point classes -/

section Point

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

theorem chg_add (B : Set Y) (n : ℕ) (a a' : (HA.singularPair K B).homology n)
    (b b' : (HA.singularPair R B).homology n) (h : Chg K R B n a b)
    (h' : Chg K R B n a' b') : Chg K R B n (a + a') (b + b') := by
  obtain ⟨z, w, hz, hw, he⟩ := h
  obtain ⟨z', w', hz', hw', he'⟩ := h'
  refine ⟨z + z', w + w', ?_, ?_, ?_⟩
  · rw [map_add, hz, hz']
  · rw [map_add, hw, hw']
  · rw [map_add, map_add, he, he', map_add]

theorem chg_pointMap (x : Y) (y : Z) (n : ℕ) (f : C(Y, Z)) (hf : Set.MapsTo f {x}ᶜ {y}ᶜ)
    (a : HA.pointH K x n) (b : HA.pointH R x n) (h : Chg K R _ n a b) :
    Chg K R _ n (HA.pointMap K x y n f hf a) (HA.pointMap R x y n f hf b) :=
  chg_hom K R _ _ f hf n a b h

theorem chg_degCast (y : Y) {r s : ℕ} (h : r = s) (a : HA.pointH K y r) (b : HA.pointH R y r)
    (hab : Chg K R _ r a b) : Chg K R _ s (degCast K y h a) (degCast R y h b) := by
  subst h
  exact hab

theorem chg_relCast_set {S T : Set Y} (h : S = T) (n : ℕ) (a : (HA.singularPair K S).homology n)
    (b : (HA.singularPair R S).homology n) (hab : Chg K R S n a b) :
    Chg K R T n (HA.relCast K (congrArg (fun S => (HA.singularPair K S).homology n) h) a)
      (HA.relCast R (congrArg (fun S => (HA.singularPair R S).homology n) h) b) := by
  subst h
  exact hab

theorem chg_cross (x : Y) (y : Z) (p q : ℕ) (l : HA.RelativeShuffleLeibniz K)
    (l' : HA.RelativeShuffleLeibniz R) (a : HA.pointH K x p) (a' : HA.pointH R x p)
    (b : HA.pointH K y q) (b' : HA.pointH R y q) (ha : Chg K R _ p a a')
    (hb : Chg K R _ q b b') :
    Chg K R _ (p + q) (HA.pointCross K l x y p q (a ⊗ₜ[K] b))
      (HA.pointCross R l' x y p q (a' ⊗ₜ[R] b')) := by
  obtain ⟨z1, w1, hz1, hw1, he1⟩ := ha
  obtain ⟨z2, w2, hz2, hw2, he2⟩ := hb
  have ea : a = ((HA.singularPair K ({x}ᶜ : Set Y)).homologyπ p).hom z1 := hz1.symm
  have ea' : a' = ((HA.singularPair R ({x}ᶜ : Set Y)).homologyπ p).hom w1 := hw1.symm
  have eb : b = ((HA.singularPair K ({y}ᶜ : Set Z)).homologyπ q).hom z2 := hz2.symm
  have eb' : b' = ((HA.singularPair R ({y}ᶜ : Set Z)).homologyπ q).hom w2 := hw2.symm
  rw [ea, ea', eb, eb']
  erw [HA.pointCross_rep K l x y p q z1 z2, HA.pointCross_rep R l' x y p q w1 w2]
  refine chg_relCast_set K R (HA.pointShuffleSet x y) (p + q) _ _ ?_
  refine ⟨HA.LocalProduct.shuffleCycle K ({x}ᶜ : Set Y) ({y}ᶜ : Set Z) p q l z1 z2,
    HA.LocalProduct.shuffleCycle R ({x}ᶜ : Set Y) ({y}ᶜ : Set Z) p q l' w1 w2, rfl, rfl, ?_⟩
  have e1 := HA.LocalProduct.shuffleCycle_rep K ({x}ᶜ : Set Y) ({y}ᶜ : Set Z) p q l z1 z2
  have e2 := HA.LocalProduct.shuffleCycle_rep R ({x}ᶜ : Set Y) ({y}ᶜ : Set Z) p q l' w1 w2
  refine e2.trans (Eq.trans ?_ (congrArg _ e1.symm))
  refine Eq.trans ?_ (ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Enlarge.relCoeff_shuffle
    K R ({x}ᶜ : Set Y) ({y}ᶜ : Set Z) p q _ _).symm
  exact congrArg₂ (fun s t => HA.relativeShuffle R ({x}ᶜ : Set Y) ({y}ᶜ : Set Z) p q s t) he1 he2

theorem chg_invCross {U V : Type} [TopologicalSpace U] [TopologicalSpace V] (w : U × V) (x : U)
    (v : V) (hw : w = (x, v)) (r m n : ℕ) (hr : r = m + n) (l : HA.RelativeShuffleLeibniz K)
    (l' : HA.RelativeShuffleLeibniz R)
    (hb : Function.Bijective (HA.pointCross K l x v m n))
    (hb' : Function.Bijective (HA.pointCross R l' x v m n)) (a : HA.pointH K x m)
    (a' : HA.pointH R x m) (b : HA.pointH K v n) (b' : HA.pointH R v n)
    (ha : Chg K R _ m a a') (hbb : Chg K R _ n b b') :
    Chg K R _ r ((NormalProduct.inverseCross K l w x v hw r m n hr hb).symm (a ⊗ₜ[K] b))
      ((NormalProduct.inverseCross R l' w x v hw r m n hr hb').symm (a' ⊗ₜ[R] b')) := by
  subst hw
  rw [inverseCross_symm_tmul K l x v r m n hr hb a b,
    inverseCross_symm_tmul R l' x v r m n hr hb' a' b']
  exact chg_degCast K R _ _ _ _ (chg_cross K R x v m n l l' a a' b b' ha hbb)

theorem chg_pointTransport_symm [T2Space Y] [T2Space Z] (e : PartialHomeomorph Y Z)
    (l : HA.PointExcision K) (l' : HA.PointExcision R) (x : Y) (hx : x ∈ e.source) (n : ℕ)
    (a : HA.pointH K (e x) n) (b : HA.pointH R (e x) n) (h : Chg K R _ n a b) :
    Chg K R _ n ((HA.pointTransport K l e x hx n).symm a)
      ((HA.pointTransport R l' e x hx n).symm b) :=
  chg_symm K R x (e x) n (HA.pointTransport K l e x hx n) (HA.pointTransport R l' e x hx n)
    (fun a b h => chg_transport K R e x hx n a b h) a b h

end Point

/-! ### The lines of an atlas -/

section Lines

variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ} (A : GA.Atlas X ι d)

/-- `b` is obtained from `a` by change of coefficients, on the chart line. -/
def ChgL (I : Finset ι) (y : A.Regular I) (a : GA.chartLine A I y K)
    (b : GA.chartLine A I y R) : Prop :=
  (∀ hy : y.val ∈ A.charts.bd I,
    Chg K R ({⟨y, hy⟩}ᶜ : Set (GA.BoundaryRegular A I)) (GA.regDim A I - 1)
      ((eqToHom (GA.chartLine_of_bd A I y hy K)).hom a)
      ((eqToHom (GA.chartLine_of_bd A I y hy R)).hom b)) ∧
  (∀ hy : y.val ∉ A.charts.bd I,
    Chg K R ({y}ᶜ : Set (A.Regular I)) (GA.regDim A I)
      ((eqToHom (GA.chartLine_of_not_bd A I y hy K)).hom a)
      ((eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom b))

theorem chgL_bd {I : Finset ι} {y : A.Regular I} (hy : y.val ∈ A.charts.bd I)
    {a : GA.boundaryLine A I y hy K} {b : GA.boundaryLine A I y hy R}
    (h : Chg K R ({⟨y, hy⟩}ᶜ : Set (GA.BoundaryRegular A I)) (GA.regDim A I - 1) a b) :
    ChgL K R A I y ((eqToHom (GA.chartLine_of_bd A I y hy K).symm).hom a)
      ((eqToHom (GA.chartLine_of_bd A I y hy R).symm).hom b) := by
  refine ⟨fun hy' => ?_, fun hy' => absurd hy hy'⟩
  rw [eqToHom_cancel, eqToHom_cancel]
  exact h

theorem chgL_int {I : Finset ι} {y : A.Regular I} (hy : y.val ∉ A.charts.bd I)
    {a : GA.interiorLine A I y K} {b : GA.interiorLine A I y R}
    (h : Chg K R ({y}ᶜ : Set (A.Regular I)) (GA.regDim A I) a b) :
    ChgL K R A I y ((eqToHom (GA.chartLine_of_not_bd A I y hy K).symm).hom a)
      ((eqToHom (GA.chartLine_of_not_bd A I y hy R).symm).hom b) := by
  refine ⟨fun hy' => absurd hy' hy, fun hy' => ?_⟩
  rw [eqToHom_cancel, eqToHom_cancel]
  exact h

theorem eqToHom_cancel' {S : Type} [CommRing S] {L L' : ModuleCat.{0} S} (h : L = L') (v : L) :
    (eqToHom h.symm).hom ((eqToHom h).hom v) = v := by
  subst h
  rfl

theorem chgL_exists (I : Finset ι) (y : A.Regular I) (a : GA.chartLine A I y K) :
    ∃ b, ChgL K R A I y a b := by
  by_cases hy : y.val ∈ A.charts.bd I
  · obtain ⟨b, hb⟩ := chg_exists K R _ _ ((eqToHom (GA.chartLine_of_bd A I y hy K)).hom a)
    have h := chgL_bd K R A hy hb
    rw [eqToHom_cancel'] at h
    exact ⟨_, h⟩
  · obtain ⟨b, hb⟩ := chg_exists K R _ _ ((eqToHom (GA.chartLine_of_not_bd A I y hy K)).hom a)
    have h := chgL_int K R A hy hb
    rw [eqToHom_cancel'] at h
    exact ⟨_, h⟩

theorem chgL_unique (I : Finset ι) (y : A.Regular I) (a : GA.chartLine A I y K)
    (b b' : GA.chartLine A I y R) (h : ChgL K R A I y a b) (h' : ChgL K R A I y a b') : b = b' := by
  by_cases hy : y.val ∈ A.charts.bd I
  · have e := chg_unique K R _ _ _ _ _ (h.1 hy) (h'.1 hy)
    have e' := congrArg (eqToHom (GA.chartLine_of_bd A I y hy R).symm).hom e
    rwa [eqToHom_cancel', eqToHom_cancel'] at e'
  · have e := chg_unique K R _ _ _ _ _ (h.2 hy) (h'.2 hy)
    have e' := congrArg (eqToHom (GA.chartLine_of_not_bd A I y hy R).symm).hom e
    rwa [eqToHom_cancel', eqToHom_cancel'] at e'

theorem chgL_smul (I : Finset ι) (y : A.Regular I) (a : GA.chartLine A I y K)
    (b : GA.chartLine A I y R) (h : ChgL K R A I y a b) (s : K) :
    ChgL K R A I y (s • a) (algebraMap K R s • b) := by
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · rw [map_smul, map_smul]
    exact chg_smul K R _ _ _ _ (h.1 hy) s
  · rw [map_smul, map_smul]
    exact chg_smul K R _ _ _ _ (h.2 hy) s

theorem chgL_add (I : Finset ι) (y : A.Regular I) (a a' : GA.chartLine A I y K)
    (b b' : GA.chartLine A I y R) (h : ChgL K R A I y a b) (h' : ChgL K R A I y a' b') :
    ChgL K R A I y (a + a') (b + b') := by
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · rw [map_add, map_add]
    exact chg_add K R _ _ _ _ _ _ (h.1 hy) (h'.1 hy)
  · rw [map_add, map_add]
    exact chg_add K R _ _ _ _ _ _ (h.2 hy) (h'.2 hy)

/-- Change of coefficients on obstruction lines. -/
def ChgO (L : GA.Labels.{0, 0} ι) (I : Finset ι) (w : GA.ObsLine L I K)
    (wR : GA.ObsLine L I R) : Prop :=
  Chg K R ({0}ᶜ : Set (GA.E L I)) (GA.dimE L I) w wR

theorem obs_gen (L : GA.Labels.{0, 0} ι) (I : Finset ι) :
    ∃ (u : GA.ObsLine L I K) (uR : GA.ObsLine L I R), ChgO K R L I u uR ∧
      Function.Bijective (fun s : K => s • u) ∧ Function.Bijective (fun r : R => r • uR) :=
  good_obs K R L I

theorem bij_eqToHom {S : Type} [CommRing S] {L L' : ModuleCat.{0} S} (h : L = L') (a : L)
    (ha : Function.Bijective (fun s : S => s • a)) :
    Function.Bijective (fun s : S => s • (eqToHom h).hom a) := by
  subst h
  exact ha

theorem chart_gen (I : Finset ι) (y : A.Regular I) :
    ∃ (c : GA.chartLine A I y K) (cR : GA.chartLine A I y R), ChgL K R A I y c cR ∧
      Function.Bijective (fun s : K => s • c) ∧ Function.Bijective (fun r : R => r • cR) := by
  by_cases hy : y.val ∈ A.charts.bd I
  · obtain ⟨e, he⟩ := ImplicitAtlas.Full.GA.Impl.LineRank.boundary_chart A I y hy
    obtain ⟨a, b, hab, ha, hb⟩ := good_chart K R (GA.regDim A I - 1) e ⟨y, hy⟩ he
    exact ⟨_, _, chgL_bd K R A hy hab, bij_eqToHom _ a ha, bij_eqToHom _ b hb⟩
  · obtain ⟨e, he⟩ := ImplicitAtlas.Full.GA.Impl.LineRank.interior_chart A I y hy
    haveI : T2Space (A.Regular I) := inferInstanceAs (T2Space {p // p ∈ A.charts.reg I})
    obtain ⟨a, b, hab, ha, hb⟩ := good_chart K R (GA.regDim A I) e y he
    exact ⟨_, _, chgL_int K R A hy hab, bij_eqToHom _ a ha, bij_eqToHom _ b hb⟩

/-! ### Change of coefficients of homomorphisms -/

theorem exists_bc (I : Finset ι) (y : A.Regular I)
    (h : GA.ObsLine A.lab I K →ₗ[K] GA.chartLine A I y K) :
    ∃ hR : GA.ObsLine A.lab I R →ₗ[R] GA.chartLine A I y R,
      ∀ w wR, ChgO K R A.lab I w wR → ChgL K R A I y (h w) (hR wR) := by
  obtain ⟨u, uR, huu, hu, huR⟩ := obs_gen K R A.lab I
  obtain ⟨b, hb⟩ := chgL_exists K R A I y (h u)
  let e : R ≃ₗ[R] GA.ObsLine A.lab I R :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ uR) huR
  refine ⟨(LinearMap.toSpanSingleton R _ b) ∘ₗ e.symm.toLinearMap, fun w wR hw => ?_⟩
  obtain ⟨n, rfl⟩ := hu.surjective w
  have h1 : wR = algebraMap K R n • uR :=
    chg_unique K R _ _ _ _ _ hw (chg_smul K R _ _ _ _ huu n)
  have h2 : e.symm wR = algebraMap K R n := by
    rw [h1, LinearEquiv.symm_apply_eq]
    rfl
  change ChgL K R A I y (h (n • u)) (LinearMap.toSpanSingleton R _ b (e.symm wR))
  rw [h2, map_smul, LinearMap.toSpanSingleton_apply]
  exact chgL_smul K R A I y _ _ hb n

/-- The homomorphism `o_E → o_reg` over `R` obtained from one over `K`. -/
def bc (I : Finset ι) (y : A.Regular I)
    (h : GA.ObsLine A.lab I K →ₗ[K] GA.chartLine A I y K) :
    GA.ObsLine A.lab I R →ₗ[R] GA.chartLine A I y R :=
  Classical.choose (exists_bc K R A I y h)

theorem bc_spec (I : Finset ι) (y : A.Regular I)
    (h : GA.ObsLine A.lab I K →ₗ[K] GA.chartLine A I y K) (w : GA.ObsLine A.lab I K)
    (wR : GA.ObsLine A.lab I R) (hw : ChgO K R A.lab I w wR) :
    ChgL K R A I y (h w) (bc K R A I y h wR) :=
  Classical.choose_spec (exists_bc K R A I y h) w wR hw

theorem bc_unique (I : Finset ι) (y : A.Regular I)
    (h : GA.ObsLine A.lab I K →ₗ[K] GA.chartLine A I y K)
    (T : GA.ObsLine A.lab I R →ₗ[R] GA.chartLine A I y R)
    (hT : ∀ w wR, ChgO K R A.lab I w wR → ChgL K R A I y (h w) (T wR)) : T = bc K R A I y h := by
  obtain ⟨u, uR, huu, _, huR⟩ := obs_gen K R A.lab I
  apply LinearMap.ext
  intro v
  obtain ⟨r, rfl⟩ := huR.surjective v
  change T (r • uR) = bc K R A I y h (r • uR)
  rw [map_smul, map_smul]
  congr 1
  exact chgL_unique K R A I y _ _ _ (hT u uR huu) (bc_spec K R A I y h u uR huu)

def bcHom (I : Finset ι) (y : A.Regular I) :
    (GA.ObsLine A.lab I K →ₗ[K] GA.chartLine A I y K) →+
      (GA.ObsLine A.lab I R →ₗ[R] GA.chartLine A I y R) :=
  AddMonoidHom.mk' (bc K R A I y) fun h h' =>
    (bc_unique K R A I y (h + h') (bc K R A I y h + bc K R A I y h') fun w wR hw => by
      rw [LinearMap.add_apply, LinearMap.add_apply]
      exact chgL_add K R A I y _ _ _ _ (bc_spec K R A I y h w wR hw)
        (bc_spec K R A I y h' w wR hw)).symm

/-- Homomorphisms from the obstruction line to the chart line. -/
abbrev HomL (I : Finset ι) (y : A.Regular I) : Type :=
  GA.ObsLine A.lab I K →ₗ[K] GA.chartLine A I y K

theorem hom_gen (I : Finset ι) (y : A.Regular I) :
    ∃ (h0 : HomL K A I y) (uR : GA.ObsLine A.lab I R) (cR : GA.chartLine A I y R),
      Function.Bijective (fun s : K => s • h0) ∧ Function.Bijective (fun r : R => r • uR) ∧
      Function.Bijective (fun r : R => r • cR) ∧ bc K R A I y h0 uR = cR := by
  obtain ⟨u, uR, huu, hu, huR⟩ := obs_gen K R A.lab I
  obtain ⟨c, cR, hcc, hc, hcR⟩ := chart_gen K R A I y
  let eu : K ≃ₗ[K] GA.ObsLine A.lab I K :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton K _ u) hu
  let h0 : HomL K A I y := (LinearMap.toSpanSingleton K _ c) ∘ₗ eu.symm.toLinearMap
  have h0u : h0 u = c := by
    have : eu.symm u = 1 := by
      rw [LinearEquiv.symm_apply_eq]
      exact (one_smul K u).symm
    change LinearMap.toSpanSingleton K _ c (eu.symm u) = c
    rw [this, LinearMap.toSpanSingleton_apply, one_smul]
  have hbc : bc K R A I y h0 uR = cR := by
    have h1 := bc_spec K R A I y h0 u uR huu
    rw [h0u] at h1
    exact chgL_unique K R A I y _ _ _ h1 hcc
  refine ⟨h0, uR, cR, ⟨fun s t hst => ?_, fun T => ?_⟩, huR, hcR, hbc⟩
  · have := LinearMap.congr_fun hst u
    change s • h0 u = t • h0 u at this
    rw [h0u] at this
    exact hc.injective this
  · obtain ⟨n, hn⟩ := hc.surjective (T u)
    refine ⟨n, LinearMap.ext fun v => ?_⟩
    obtain ⟨m, rfl⟩ := hu.surjective v
    change n • h0 (m • u) = T (m • u)
    rw [map_smul, map_smul, h0u, smul_comm]
    exact congrArg (m • ·) hn

/-- `R ⊗ F ≃ Hom_R`, for a group `F` identified with `Hom_ℤ(o_E, o_reg)`. -/
def bcLin (I : Finset ι) (y : A.Regular I) {F : Type} [AddCommGroup F] {mF : Module ℤ F}
    (φ : F ≃+ HomL ℤ A I y) : R ⊗[ℤ] F →ₗ[R] HomL R A I y :=
  let g : F →ₗ[ℤ] HomL R A I y :=
    { toFun := fun f => bc ℤ R A I y (φ f)
      map_add' := fun a b => by
        change bc ℤ R A I y (φ (a + b)) = bc ℤ R A I y (φ a) + bc ℤ R A I y (φ b)
        rw [map_add]
        exact (bcHom ℤ R A I y).map_add _ _
      map_smul' := fun n a => by
        have e : bc ℤ R A I y (φ (n • a : F)) = n • bc ℤ R A I y (φ a) := by
          rw [map_zsmul φ]
          exact map_zsmul (bcHom ℤ R A I y) n (φ a)
        refine Eq.trans ?_ e
        exact congrArg (fun z => bc ℤ R A I y (φ z)) (int_smul_eq_zsmul mF n a) }
  TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton R _ g)

theorem bcLin_tmul (I : Finset ι) (y : A.Regular I) {F : Type} [AddCommGroup F]
    {mF : Module ℤ F} (φ : F ≃+ HomL ℤ A I y) (r : R) (g : F) :
    bcLin R A I y φ (r ⊗ₜ[ℤ] g) = r • bc ℤ R A I y (φ g) := rfl

theorem bcLin_bijective (I : Finset ι) (y : A.Regular I) {F : Type} [AddCommGroup F]
    {mF : Module ℤ F} (φ : F ≃+ HomL ℤ A I y) :
    Function.Bijective (bcLin (mF := mF) R A I y φ) := by
  obtain ⟨h0, uR, cR, h0gen, huR, hcR, hbc⟩ := hom_gen ℤ R A I y
  let g0 : F := φ.symm h0
  have hgen : ∀ g : F, ∃ n : ℤ, g = n • g0 := by
    intro g
    obtain ⟨n, hn⟩ := h0gen.surjective (φ g)
    refine ⟨n, φ.injective ?_⟩
    rw [map_zsmul, AddEquiv.apply_symm_apply, ← hn]
    refine DFunLike.ext _ _ fun v => ?_
    exact int_smul_eq_zsmul (GA.chartLine A I y ℤ).isModule n (h0 v)
  have hall : ∀ t : R ⊗[ℤ] F, ∃ r : R, t = r ⊗ₜ[ℤ] g0 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, (TensorProduct.zero_tmul _ _).symm⟩
    | tmul r g =>
      obtain ⟨n, rfl⟩ := hgen g
      refine ⟨n • r, ?_⟩
      rw [← int_smul_eq_zsmul mF]
      exact (TensorProduct.smul_tmul n r g0).symm
    | add a b ha hb =>
      obtain ⟨r, rfl⟩ := ha
      obtain ⟨s, rfl⟩ := hb
      exact ⟨r + s, (TensorProduct.add_tmul _ _ _).symm⟩
  have hval : ∀ r : R, bcLin R A I y φ (r ⊗ₜ[ℤ] g0) uR = r • cR := by
    intro r
    change (r • bc ℤ R A I y (φ (φ.symm h0))) uR = r • cR
    rw [AddEquiv.apply_symm_apply, LinearMap.smul_apply, hbc]
  refine ⟨?_, ?_⟩
  · intro a b hab
    obtain ⟨r, rfl⟩ := hall a
    obtain ⟨s, rfl⟩ := hall b
    have := LinearMap.congr_fun hab uR
    rw [hval, hval] at this
    rw [hcR.injective this]
  · intro T
    obtain ⟨r, hr⟩ := hcR.surjective (T uR)
    refine ⟨r ⊗ₜ[ℤ] g0, LinearMap.ext fun v => ?_⟩
    obtain ⟨s, rfl⟩ := huR.surjective v
    change bcLin R A I y φ (r ⊗ₜ[ℤ] g0) (s • uR) = T (s • uR)
    rw [map_smul, map_smul, hval]
    exact congrArg (s • ·) hr

/-! ### The normal comparison -/

section Normal

variable (uZ : GA.NormalProductLaws A K) (uR : GA.NormalProductLaws A R)

theorem chg_obsDec (I J : Finset ι) (h : I ⊆ J) (a : GA.ObsLine A.lab I K)
    (a' : GA.ObsLine A.lab I R) (b : GA.ObsLine A.lab (J \ I) K)
    (b' : GA.ObsLine A.lab (J \ I) R) (ha : ChgO K R A.lab I a a')
    (hb : ChgO K R A.lab (J \ I) b b') :
    ChgO K R A.lab J ((GA.obsDecomposition A K uZ I J h).symm (a ⊗ₜ[K] b))
      ((GA.obsDecomposition A R uR I J h).symm (a' ⊗ₜ[R] b')) := by
  unfold ChgO
  change Chg K R _ _
    ((HA.pointHomeomorph K (NormalProduct.coordinates A.lab h) 0 (GA.dimE A.lab J)).symm
      ((NormalProduct.inverseCross K uZ.leibniz (NormalProduct.coordinates A.lab h 0) 0 0
        (NormalProduct.coordinates_zero A.lab h) (GA.dimE A.lab J) (GA.dimE A.lab I)
        (GA.dimE A.lab (J \ I)) (NormalProduct.sum_dim A.lab h) (uZ.obs I J h)).symm
          (a ⊗ₜ[K] b)))
    ((HA.pointHomeomorph R (NormalProduct.coordinates A.lab h) 0 (GA.dimE A.lab J)).symm
      ((NormalProduct.inverseCross R uR.leibniz (NormalProduct.coordinates A.lab h 0) 0 0
        (NormalProduct.coordinates_zero A.lab h) (GA.dimE A.lab J) (GA.dimE A.lab I)
        (GA.dimE A.lab (J \ I)) (NormalProduct.sum_dim A.lab h) (uR.obs I J h)).symm
          (a' ⊗ₜ[R] b')))
  refine chg_symm K R (0 : GA.E A.lab J) (NormalProduct.coordinates A.lab h 0) (GA.dimE A.lab J)
    _ _ (fun s t hst => chg_homeo K R (NormalProduct.coordinates A.lab h) 0 _ s t hst) _ _ ?_
  exact chg_invCross K R _ _ _ (NormalProduct.coordinates_zero A.lab h) _ _ _
    (NormalProduct.sum_dim A.lab h) _ _ _ _ _ _ _ _ ha hb

theorem chg_chartDec (I J : Finset ι) (h : I ⊆ J) (y : A.Regular I) (z : A.Regular J)
    (p : GA.Foot A.transitions I J z.val y.val) (c : GA.NormalModel A I J y z)
    (a : GA.chartLine A I y K) (a' : GA.chartLine A I y R)
    (b : GA.ObsLine A.lab (J \ I) K) (b' : GA.ObsLine A.lab (J \ I) R)
    (ha : ChgL K R A I y a a') (hb : ChgO K R A.lab (J \ I) b b') :
    ChgL K R A J z ((GA.chartDecomposition A K uZ I J h y z p c).symm (a ⊗ₜ[K] b))
      ((GA.chartDecomposition A R uR I J h y z p c).symm (a' ⊗ₜ[R] b')) := by
  have bb := c.boundary z c.atSource
  rw [c.atPoint] at bb
  change z.val ∈ A.charts.bd J ↔ y.val ∈ A.charts.bd I at bb
  by_cases hy : y.val ∈ A.charts.bd I
  · have hz := bb.mpr hy
    have he : (⟨z, hz⟩ : GA.BoundaryRegular A J) ∈ (c.edgeAt hz).source :=
      (c.edgeAtSource hz ⟨z, hz⟩).mpr c.atSource
    have heq : (c.edgeAt hz) ⟨z, hz⟩ =
        ((⟨y, hy⟩ : GA.BoundaryRegular A I), (0 : GA.E A.lab (J \ I))) := by
      have eq := (c.edgeAtEq hz ⟨z, hz⟩ he).trans c.atPoint
      obtain ⟨he₁, he₂⟩ := Prod.mk.inj eq
      exact Prod.ext (Subtype.ext he₁) he₂
    have hn := regDim_split_boundary A I J h y hy
    rw [chartDecomposition_symm_boundary A K uZ I J h y z p c hy hz he heq hn a b,
      chartDecomposition_symm_boundary A R uR I J h y z p c hy hz he heq hn a' b']
    refine chgL_bd K R A hz ?_
    haveI : T2Space (A.Regular J) := inferInstanceAs (T2Space {p // p ∈ A.charts.reg J})
    haveI : T2Space (A.Regular I) := inferInstanceAs (T2Space {p // p ∈ A.charts.reg I})
    refine chg_pointTransport_symm K R _ _ _ _ _ _ _ _ ?_
    exact chg_invCross K R _ _ _ heq _ _ _ hn _ _ _ _ _ _ _ _ (ha.1 hy) hb
  · have hz := mt bb.mp hy
    have hn := regDim_split A I J h y
    rw [chartDecomposition_symm_interior A K uZ I J h y z p c hy hz hn a b,
      chartDecomposition_symm_interior A R uR I J h y z p c hy hz hn a' b']
    refine chgL_int K R A hz ?_
    haveI : T2Space (A.Regular J) := inferInstanceAs (T2Space {p // p ∈ A.charts.reg J})
    haveI : T2Space (A.Regular I) := inferInstanceAs (T2Space {p // p ∈ A.charts.reg I})
    refine chg_pointTransport_symm K R _ _ _ _ _ _ _ _ ?_
    exact chg_invCross K R _ _ _ c.atPoint _ _ _ hn _ _ _ _ _ _ _ _ (ha.2 hy) hb

end Normal

section Comparison

variable (uZ : GA.NormalComparisonLaws A K) (uR : GA.NormalComparisonLaws A R)

theorem ext_bc (I J : Finset ι) (h : I ⊆ J) (y : A.Regular I) (z : A.Regular J)
    (p : GA.Foot A.transitions I J z.val y.val) (c : GA.NormalModel A I J y z)
    (f : GA.ObsLine A.lab I K →ₗ[K] GA.chartLine A I y K) :
    GA.normalExtension A R uR.toNormalProductLaws I J h y z p c (bc K R A I y f) =
      bc K R A J z (GA.normalExtension A K uZ.toNormalProductLaws I J h y z p c f) := by
  obtain ⟨uI, uIR, huI, _, hbI⟩ := obs_gen K R A.lab I
  obtain ⟨uN, uNR, huN, _, hbN⟩ := obs_gen K R A.lab (J \ I)
  obtain ⟨v, vR, hv, _, hbv⟩ := obs_gen K R A.lab J
  set w0 := (GA.obsDecomposition A K uZ.toNormalProductLaws I J h).symm (uI ⊗ₜ[K] uN) with hw0
  set wR0 := (GA.obsDecomposition A R uR.toNormalProductLaws I J h).symm (uIR ⊗ₜ[R] uNR)
    with hwR0
  have hw : ChgO K R A.lab J w0 wR0 :=
    chg_obsDec K R A uZ.toNormalProductLaws uR.toNormalProductLaws I J h _ _ _ _ huI huN
  have key : ChgL K R A J z (GA.normalExtension A K uZ.toNormalProductLaws I J h y z p c f w0)
      (GA.normalExtension A R uR.toNormalProductLaws I J h y z p c (bc K R A I y f) wR0) := by
    have e1 : GA.normalExtension A K uZ.toNormalProductLaws I J h y z p c f w0 =
        (GA.chartDecomposition A K uZ.toNormalProductLaws I J h y z p c).symm
          (f uI ⊗ₜ[K] uN) := by
      change (GA.chartDecomposition A K uZ.toNormalProductLaws I J h y z p c).symm
        (TensorProduct.map f LinearMap.id
          ((GA.obsDecomposition A K uZ.toNormalProductLaws I J h) w0)) = _
      rw [hw0, LinearEquiv.apply_symm_apply, TensorProduct.map_tmul, LinearMap.id_apply]
    have e2 : GA.normalExtension A R uR.toNormalProductLaws I J h y z p c (bc K R A I y f) wR0 =
        (GA.chartDecomposition A R uR.toNormalProductLaws I J h y z p c).symm
          (bc K R A I y f uIR ⊗ₜ[R] uNR) := by
      change (GA.chartDecomposition A R uR.toNormalProductLaws I J h y z p c).symm
        (TensorProduct.map (bc K R A I y f) LinearMap.id
          ((GA.obsDecomposition A R uR.toNormalProductLaws I J h) wR0)) = _
      rw [hwR0, LinearEquiv.apply_symm_apply, TensorProduct.map_tmul, LinearMap.id_apply]
    rw [e1, e2]
    exact chg_chartDec K R A uZ.toNormalProductLaws uR.toNormalProductLaws I J h y z p c _ _ _ _
      (bc_spec K R A I y f uI uIR huI) huN
  have key2 := bc_spec K R A J z
    (GA.normalExtension A K uZ.toNormalProductLaws I J h y z p c f) w0 wR0 hw
  have heq := chgL_unique K R A J z _ _ _ key key2
  -- `wR0` generates the obstruction line
  have hgen : ∀ t : GA.ObsLine A.lab J R, ∃ r : R, t = r • wR0 := by
    intro t
    obtain ⟨s, rfl⟩ : ∃ s : R, s • wR0 = t := by
      have hsur : ∀ q : GA.ObsLine A.lab I R ⊗[R] GA.ObsLine A.lab (J \ I) R,
          ∃ s : R, q = s • (uIR ⊗ₜ[R] uNR) := by
        intro q
        induction q using TensorProduct.induction_on with
        | zero => exact ⟨0, (zero_smul _ _).symm⟩
        | tmul a b =>
          obtain ⟨r, rfl⟩ := hbI.surjective a
          obtain ⟨s, rfl⟩ := hbN.surjective b
          refine ⟨r * s, ?_⟩
          change (r • uIR) ⊗ₜ[R] (s • uNR) = (r * s) • (uIR ⊗ₜ[R] uNR)
          rw [TensorProduct.smul_tmul_smul]
        | add a b ha hb =>
          obtain ⟨r, rfl⟩ := ha
          obtain ⟨s, rfl⟩ := hb
          exact ⟨r + s, (add_smul _ _ _).symm⟩
      obtain ⟨s, hs⟩ := hsur ((GA.obsDecomposition A R uR.toNormalProductLaws I J h) t)
      refine ⟨s, (GA.obsDecomposition A R uR.toNormalProductLaws I J h).injective ?_⟩
      rw [hs, map_smul, hwR0, LinearEquiv.apply_symm_apply]
    exact ⟨s, rfl⟩
  apply LinearMap.ext
  intro t
  obtain ⟨r, rfl⟩ := hgen t
  rw [map_smul, map_smul, heq]

theorem comparison_bc (I J : Finset ι) (h : I ⊆ J) (y : A.Regular I) (z : A.Regular J)
    (p : GA.Foot A.transitions I J z.val y.val) (c : GA.NormalModel A I J y z)
    (g : GA.ObsLine A.lab J K →ₗ[K] GA.chartLine A J z K) :
    GA.NormalComparison A R uR I J h y z p c (bc K R A J z g) =
      bc K R A I y (GA.NormalComparison A K uZ I J h y z p c g) := by
  apply (GA.NormalComparison A R uR I J h y z p c).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change bc K R A J z g = GA.normalExtension A R uR.toNormalProductLaws I J h y z p c
    (bc K R A I y (GA.NormalComparison A K uZ I J h y z p c g))
  rw [ext_bc K R A uZ uR]
  congr 1
  exact ((LinearEquiv.ofBijective _
    (uZ.extension_bijective I J h y z p c)).apply_symm_apply g).symm

end Comparison

/-! ### The group action -/

theorem chgO_action (L : GA.Labels.{0, 0} ι) (I : Finset ι) (g : GA.Gamma L I)
    (w : GA.ObsLine L I K) (wR : GA.ObsLine L I R) (h : ChgO K R L I w wR) :
    ChgO K R L I ((GA.obsLineAction L I g).hom w) ((GA.obsLineAction L I g).hom wR) :=
  chg_hom K R _ _ (GA.rhoMap L I g) (GA.rhoMap_mapsTo L I g) _ _ _ h

theorem chgL_transport (I : Finset ι) (y : A.Regular I) (g : GA.Gamma A.lab I)
    (a : GA.chartLine A I y K) (b : GA.chartLine A I y R) (h : ChgL K R A I y a b) :
    ChgL K R A I (A.regularAct I g y) (GA.chartTransport A K I y g a)
      (GA.chartTransport A R I y g b) := by
  by_cases hy : y.val ∈ A.charts.bd I
  · rw [GA.chartTransport_of_bd A K I y hy g, GA.chartTransport_of_bd A R I y hy g]
    exact chgL_bd K R A (A.charts.bd_act I g y.val hy)
      (chg_pointMap K R _ _ _ _ _ _ _ (h.1 hy))
  · rw [GA.chartTransport_of_not_bd A K I y hy g, GA.chartTransport_of_not_bd A R I y hy g]
    exact chgL_int K R A ((GA.regularAct_mem_bd_iff A I y g).not.mpr hy)
      (chg_pointMap K R _ _ _ _ _ _ _ (h.2 hy))

theorem transport_bc (I : Finset ι) (y : A.Regular I) (g : GA.Gamma A.lab I)
    (f : GA.ObsLine A.lab I K →ₗ[K] GA.chartLine A I y K) :
    GA.homTransport A R I y g (bc K R A I y f) =
      bc K R A I (A.regularAct I g y) (GA.homTransport A K I y g f) := by
  refine bc_unique K R A I _ _ _ fun w wR hw => ?_
  exact chgL_transport K R A I y g _ _
    (bc_spec K R A I y f _ _ (chgO_action K R A.lab I g⁻¹ w wR hw))

end Lines

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugConeScalar
