import ImplicitAtlas.Specs.Full.GA.OrientationExistenceParts
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.TransportAction
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.FootLift

/-!
# Fibres of the virtual orientation

Pardon, Definitions 4.1.2 and 4.1.3.  Over a point `x` the regular chart points form one orbit in
each chart, stabilizers act trivially on the lines, and the chart indices are directed by unions.
Hence the lines `Hom(o_{E_I}, o_{X_I})` are canonically identified.
-/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence

open ImplicitAtlas.Full ImplicitAtlas.Full.GA

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 400000

variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ} (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R]

/-- The line `Hom(o_{E_I}, o_{X_I^reg, y})`. -/
abbrev HomLine (I : Finset ι) (y : A.Regular I) : Type :=
  ObsLine A.lab I R →ₗ[R] chartLine A I y R

/-- `y` is a regular point of the chart `I` over `x`. -/
def OverPt (x : X) (I : Finset ι) (y : A.Regular I) : Prop :=
  ImplicitAtlas.Full.GA.Foot A.transitions ∅ I y.val (A.base x)

theorem mem_foot_of_over {x : X} {I : Finset ι} {y : A.charts.space I}
    (p : ImplicitAtlas.Full.GA.Foot A.transitions ∅ I y (A.base x)) :
    A.base x ∈ A.charts.foot ∅ I := by
  obtain ⟨h, z, hz⟩ := p
  rw [← hz]
  exact (A.transitions.psi ∅ I h ⟨y, z⟩).property

theorem act_of_over {x : X} {I : Finset ι} {y y' : A.charts.space I}
    (p : ImplicitAtlas.Full.GA.Foot A.transitions ∅ I y (A.base x))
    (p' : ImplicitAtlas.Full.GA.Foot A.transitions ∅ I y' (A.base x)) :
    ∃ g : Gamma A.lab I, A.charts.act I g y = y' := by
  obtain ⟨h, z, hz⟩ := p
  obtain ⟨h', z', hz'⟩ := p'
  obtain ⟨g, _, hg⟩ := (A.transitions.orbit ∅ I h ⟨y, z⟩ ⟨y', z'⟩).1
    (Subtype.ext (hz.trans hz'.symm))
  exact ⟨g, hg⟩

theorem exists_act {x : X} {I : Finset ι} {y y' : A.Regular I} (p : OverPt A x I y)
    (p' : OverPt A x I y') : ∃ g : Gamma A.lab I, A.regularAct I g y = y' := by
  obtain ⟨g, hg⟩ := act_of_over A p p'
  exact ⟨g, Subtype.ext hg⟩

theorem foot_functional {I J : Finset ι} {z : A.charts.space J} {y y' : A.charts.space I}
    (h : ImplicitAtlas.Full.GA.Foot A.transitions I J z y)
    (h' : ImplicitAtlas.Full.GA.Foot A.transitions I J z y') : y = y' := by
  obtain ⟨_, _, e⟩ := h
  obtain ⟨_, _, e'⟩ := h'
  exact e.symm.trans e'

/-! ### Transport inside one chart -/

section Conj

variable {O C C' C'' : Type} [AddCommGroup O] [Module R O] [AddCommGroup C] [Module R C]
  [AddCommGroup C'] [Module R C'] [AddCommGroup C''] [Module R C'']

/-- Conjugation of homomorphisms. -/
def conjHom (c : C →ₗ[R] C') (o : O →ₗ[R] O) : (O →ₗ[R] C) →ₗ[R] (O →ₗ[R] C') where
  toFun f := c ∘ₗ f ∘ₗ o
  map_add' f f' := by
    ext w
    simp
  map_smul' r f := by
    ext w
    simp

theorem conjHom_apply (c : C →ₗ[R] C') (o : O →ₗ[R] O) (f : O →ₗ[R] C) :
    conjHom R c o f = c ∘ₗ f ∘ₗ o := rfl

theorem conjHom_conjHom (c : C →ₗ[R] C') (o : O →ₗ[R] O) (c' : C' →ₗ[R] C'') (o' : O →ₗ[R] O)
    (f : O →ₗ[R] C) :
    conjHom R c' o' (conjHom R c o f) = conjHom R (c' ∘ₗ c) (o ∘ₗ o') f := rfl

end Conj

/-- Transport of a homomorphism by `g`, from `y` to `y' = g · y`. -/
def tauAux (I : Finset ι) (g : Gamma A.lab I) (y y' : A.Regular I)
    (hz : A.regularAct I g y = y') : HomLine A R I y →ₗ[R] HomLine A R I y' :=
  conjHom R (chartMap A R I g y y' hz).hom (obsLineAction (R := R) A.lab I g⁻¹).hom

theorem tauAux_eq_homTransport (I : Finset ι) (g : Gamma A.lab I) (y : A.Regular I)
    (f : HomLine A R I y) :
    tauAux A R I g y (A.regularAct I g y) rfl f = homTransport A R I y g f := by
  unfold tauAux homTransport
  rw [conjHom_apply, chartTransport_eq_chartMap]

theorem tauAux_congr (I : Finset ι) (g g' : Gamma A.lab I) (e : g = g') (y y' : A.Regular I)
    (hz : A.regularAct I g y = y') (hz' : A.regularAct I g' y = y') (f : HomLine A R I y) :
    tauAux A R I g y y' hz f = tauAux A R I g' y y' hz' f := by
  subst e
  rfl

theorem tauAux_comp (I : Finset ι) (g g' : Gamma A.lab I) (y y' y'' : A.Regular I)
    (hz : A.regularAct I g y = y') (hz' : A.regularAct I g' y' = y'')
    (h : A.regularAct I (g' * g) y = y'') (f : HomLine A R I y) :
    tauAux A R I g' y' y'' hz' (tauAux A R I g y y' hz f) =
      tauAux A R I (g' * g) y y'' h f := by
  have hc : (chartMap A R I (g' * g) y y'' h).hom =
      (chartMap A R I g' y' y'' hz').hom ∘ₗ (chartMap A R I g y y' hz).hom := by
    rw [← ModuleCat.hom_comp]
    exact congrArg ModuleCat.Hom.hom (chartMap_mul A R I g' g y y' y'' hz hz' h)
  have ho : (obsLineAction (R := R) A.lab I (g' * g)⁻¹).hom =
      (obsLineAction (R := R) A.lab I g⁻¹).hom ∘ₗ (obsLineAction (R := R) A.lab I g'⁻¹).hom := by
    have e : (obsLineAction (R := R) A.lab I (g' * g)⁻¹ : ObsLine A.lab I R ⟶ ObsLine A.lab I R) =
        obsLineAction A.lab I g'⁻¹ ≫ obsLineAction A.lab I g⁻¹ := by
      rw [mul_inv_rev, obsLineAction_mul]
    rw [← ModuleCat.hom_comp]
    exact congrArg ModuleCat.Hom.hom e
  unfold tauAux
  rw [conjHom_conjHom, hc, ho]

theorem tauAux_stab (hO : LocallyOrientableOver A R) {x : X} (I : Finset ι)
    (g : Gamma A.lab I) (y : A.Regular I) (p : OverPt A x I y)
    (hg : A.regularAct I g y = y) (f : HomLine A R I y) : tauAux A R I g y y hg f = f := by
  have h : A.charts.act I g y.val = y.val := congrArg Subtype.val hg
  have hmem : y.val ∈ ImplicitAtlas.Full.GA.extraZero A.charts ∅ I :=
    ImplicitAtlas.Full.GA.Foot.mem_extraZero A.transitions p
  have hf := homTransport_fixed A R I y g h hmem hO f
  unfold homTransport at hf
  have hc : (chartMap A R I g y y hg).hom =
      (eqToHom (chartLine_congr A I (regularAct_fixed A I y g h))).hom ∘ₗ
        chartTransport A R I y g := by
    rw [chartTransport_eq_chartMap, ← ModuleCat.hom_comp]
    exact congrArg ModuleCat.Hom.hom
      (chartMap_cast A R I g y _ y rfl (regularAct_fixed A I y g h)).symm
  unfold tauAux
  rw [conjHom_apply, hc, LinearMap.comp_assoc]
  exact hf

/-- Canonical transport between two points of one chart over `x`. -/
def tau {x : X} (I : Finset ι) (y y' : A.Regular I) (p : OverPt A x I y)
    (p' : OverPt A x I y') : HomLine A R I y →ₗ[R] HomLine A R I y' :=
  tauAux A R I (exists_act A p p').choose y y' (exists_act A p p').choose_spec

theorem tau_eq (hO : LocallyOrientableOver A R) {x : X} (I : Finset ι) (y y' : A.Regular I)
    (p : OverPt A x I y) (p' : OverPt A x I y') (g : Gamma A.lab I)
    (hg : A.regularAct I g y = y') (f : HomLine A R I y) :
    tau A R I y y' p p' f = tauAux A R I g y y' hg f := by
  obtain ⟨g₀, h₀, e₀⟩ : ∃ (g₀ : Gamma A.lab I) (h₀ : A.regularAct I g₀ y = y'),
      tau A R I y y' p p' f = tauAux A R I g₀ y y' h₀ f := ⟨_, _, rfl⟩
  have hstab : A.regularAct I (g⁻¹ * g₀) y = y := by
    rw [← regularAct_mul, h₀, ← hg, regularAct_mul, inv_mul_cancel, regularAct_one]
  have hmul : g * (g⁻¹ * g₀) = g₀ := mul_inv_cancel_left g g₀
  have h₁ : A.regularAct I (g * (g⁻¹ * g₀)) y = y' := by rw [hmul]; exact h₀
  have hcomp := tauAux_comp A R I (g⁻¹ * g₀) g y y y' hstab hg h₁ f
  rw [tauAux_stab A R hO I _ y p hstab] at hcomp
  rw [e₀, hcomp]
  exact tauAux_congr A R I _ _ hmul.symm y y' h₀ h₁ f

theorem tau_self (hO : LocallyOrientableOver A R) {x : X} (I : Finset ι) (y : A.Regular I)
    (p : OverPt A x I y) (f : HomLine A R I y) : tau A R I y y p p f = f := by
  rw [tau_eq A R hO I y y p p 1 (regularAct_one A I y)]
  exact tauAux_stab A R hO I 1 y p _ f

theorem tau_comp (hO : LocallyOrientableOver A R) {x : X} (I : Finset ι)
    (y y' y'' : A.Regular I) (p : OverPt A x I y) (p' : OverPt A x I y')
    (p'' : OverPt A x I y'') (f : HomLine A R I y) :
    tau A R I y' y'' p' p'' (tau A R I y y' p p' f) = tau A R I y y'' p p'' f := by
  obtain ⟨g, hg⟩ := exists_act A p p'
  obtain ⟨g', hg'⟩ := exists_act A p' p''
  have h : A.regularAct I (g' * g) y = y'' := by rw [← regularAct_mul, hg, hg']
  rw [tau_eq A R hO I y y' p p' g hg, tau_eq A R hO I y' y'' p' p'' g' hg',
    tau_eq A R hO I y y'' p p'' _ h]
  exact tauAux_comp A R I g g' y y' y'' hg hg' h f

/-- Canonical transport as an equivalence. -/
def tauE (hO : LocallyOrientableOver A R) {x : X} (I : Finset ι) (y y' : A.Regular I)
    (p : OverPt A x I y) (p' : OverPt A x I y') : HomLine A R I y ≃ₗ[R] HomLine A R I y' :=
  LinearEquiv.ofLinear (tau A R I y y' p p') (tau A R I y' y p' p)
    (LinearMap.ext fun f => by
      rw [LinearMap.comp_apply, tau_comp A R hO, tau_self A R hO, LinearMap.id_apply])
    (LinearMap.ext fun f => by
      rw [LinearMap.comp_apply, tau_comp A R hO, tau_self A R hO, LinearMap.id_apply])

/-! ### Points over `x` in larger charts -/

/-- The chart `I` has a regular point over `x`. -/
def Good (x : X) (I : Finset ι) : Prop := ∃ y : A.Regular I, OverPt A x I y

/-- A chosen regular point over `x`. -/
def pt {x : X} {I : Finset ι} (h : Good A x I) : A.Regular I := h.choose

theorem pt_over {x : X} {I : Finset ι} (h : Good A x I) : OverPt A x I (pt A h) := h.choose_spec

theorem lift_over {x : X} {I J : Finset ι} (h : I ⊆ J) (y : A.Regular I) (p : OverPt A x I y)
    (hx : A.base x ∈ A.charts.foot ∅ J) :
    ∃ w : A.Regular J, ImplicitAtlas.Full.GA.Foot A.transitions I J w.val y.val := by
  have hy : y.val ∈ A.charts.foot I J :=
    (A.compatible.2.2.2.2.2.1 ∅ I J h y.val (A.base x) p).1 hx
  exact footprintLiftingLaws ι X d A I J h y hy

theorem over_of_foot {x : X} {I J : Finset ι} (h : I ⊆ J) {y : A.charts.space I}
    {w : A.charts.space J} (hw : ImplicitAtlas.Full.GA.Foot A.transitions I J w y)
    (p : ImplicitAtlas.Full.GA.Foot A.transitions ∅ I y (A.base x)) :
    ImplicitAtlas.Full.GA.Foot A.transitions ∅ J w (A.base x) :=
  (A.compatible.2.1 ∅ I J (Finset.empty_subset I) h w (A.base x)).2 ⟨y, hw, p⟩

theorem good_union {x : X} {I J : Finset ι} (hI : Good A x I) (hJ : Good A x J) :
    Good A x (I ∪ J) := by
  obtain ⟨y, p⟩ := hI
  obtain ⟨z, q⟩ := hJ
  have hx : A.base x ∈ A.charts.foot ∅ (I ∪ J) := by
    rw [← A.compatible.2.2.2.2.1 ∅ I J (Finset.empty_subset I) (Finset.empty_subset J)]
    exact ⟨mem_foot_of_over A p, mem_foot_of_over A q⟩
  obtain ⟨w, hw⟩ := lift_over A Finset.subset_union_left y p hx
  exact ⟨w, over_of_foot A Finset.subset_union_left hw p⟩

theorem regular_of_over {x : X} {J : Finset ι} (h : Good A x J) {z : A.charts.space J}
    (q : ImplicitAtlas.Full.GA.Foot A.transitions ∅ J z (A.base x)) : z ∈ A.charts.reg J := by
  obtain ⟨g, hg⟩ := act_of_over A (pt_over A h) q
  rw [← hg]
  exact A.charts.reg_act J g _ (pt A h).property

/-! ### Comparison between charts -/

section Compare

variable (u : NormalComparisonLaws A R) (hF : OrientationNormalFacts A R)
  (hm : NormalModelExistence A) (hO : LocallyOrientableOver A R)

/-- The comparison for one compatible pair of points. -/
def ncomp {I J : Finset ι} (h : I ⊆ J) (y : A.Regular I) (z : A.Regular J)
    (p : ImplicitAtlas.Full.GA.Foot A.transitions I J z.val y.val) :
    HomLine A R J z ≃ₗ[R] HomLine A R I y :=
  NormalComparison A R u I J h y z p (Classical.choice (hm I J h y z p))

/-- The comparison between the chosen points of two charts, through any compatible pair. -/
def viaPair {x : X} {I J : Finset ι} (hI : Good A x I) (hJ : Good A x J) (h : I ⊆ J)
    (y : A.Regular I) (z : A.Regular J) (py : OverPt A x I y) (pz : OverPt A x J z)
    (p : ImplicitAtlas.Full.GA.Foot A.transitions I J z.val y.val) :
    HomLine A R J (pt A hJ) ≃ₗ[R] HomLine A R I (pt A hI) :=
  (tauE A R hO J (pt A hJ) z (pt_over A hJ) pz).trans
    ((ncomp A R u hm h y z p).trans (tauE A R hO I y (pt A hI) py (pt_over A hI)))

theorem viaPair_apply {x : X} {I J : Finset ι} (hI : Good A x I) (hJ : Good A x J) (h : I ⊆ J)
    (y : A.Regular I) (z : A.Regular J) (py : OverPt A x I y) (pz : OverPt A x J z)
    (p : ImplicitAtlas.Full.GA.Foot A.transitions I J z.val y.val) (f) :
    viaPair A R u hm hO hI hJ h y z py pz p f =
      tau A R I y (pt A hI) py (pt_over A hI) (ncomp A R u hm h y z p
        (tau A R J (pt A hJ) z (pt_over A hJ) pz f)) := rfl

include hF in
theorem viaPair_eq {x : X} {I J : Finset ι} (hI : Good A x I) (hJ : Good A x J) (h : I ⊆ J)
    (y y' : A.Regular I) (z z' : A.Regular J) (py : OverPt A x I y) (pz : OverPt A x J z)
    (py' : OverPt A x I y') (pz' : OverPt A x J z')
    (p : ImplicitAtlas.Full.GA.Foot A.transitions I J z.val y.val)
    (p' : ImplicitAtlas.Full.GA.Foot A.transitions I J z'.val y'.val) (f) :
    viaPair A R u hm hO hI hJ h y' z' py' pz' p' f =
      viaPair A R u hm hO hI hJ h y z py pz p f := by
  obtain ⟨g, hg⟩ := exists_act A pz pz'
  subst hg
  have hp₁ := ImplicitAtlas.Full.GA.Foot.act A.transitions h p g
  have hy : y' = A.regularAct I (gammaRes A.lab h g) y :=
    Subtype.ext (foot_functional A p' hp₁)
  subst hy
  have e := hF.2.1 u h y z p (Classical.choice (hm I J h y z p)) g p'
    (Classical.choice (hm I J h _ _ p')) (tau A R J (pt A hJ) z (pt_over A hJ) pz f)
  have eJ : homTransport A R J z g (tau A R J (pt A hJ) z (pt_over A hJ) pz f) =
      tau A R J (pt A hJ) (A.regularAct J g z) (pt_over A hJ) pz' f := by
    rw [← tau_comp A R hO J (pt A hJ) z (A.regularAct J g z) (pt_over A hJ) pz pz' f,
      tau_eq A R hO J z (A.regularAct J g z) pz pz' g rfl, tauAux_eq_homTransport]
  have eI : ∀ k : HomLine A R I y, homTransport A R I y (gammaRes A.lab h g) k =
      tau A R I y (A.regularAct I (gammaRes A.lab h g) y) py py' k := by
    intro k
    rw [tau_eq A R hO I y _ py py' (gammaRes A.lab h g) rfl, tauAux_eq_homTransport]
  rw [eJ, eI] at e
  rw [viaPair_apply, viaPair_apply]
  unfold ncomp
  rw [e, tau_comp A R hO I y _ (pt A hI) py py' (pt_over A hI)]

theorem exists_pair {x : X} {I J : Finset ι} (hI : Good A x I) (hJ : Good A x J) (h : I ⊆ J) :
    ∃ z : A.Regular J, OverPt A x J z ∧
      ImplicitAtlas.Full.GA.Foot A.transitions I J z.val (pt A hI).val := by
  obtain ⟨w, hw⟩ := lift_over A h (pt A hI) (pt_over A hI) (mem_foot_of_over A (pt_over A hJ))
  exact ⟨w, over_of_foot A h hw (pt_over A hI), hw⟩

/-- The canonical comparison from the chart `J` to the chart `I ⊆ J`. -/
def phi {x : X} {I J : Finset ι} (hI : Good A x I) (hJ : Good A x J) (h : I ⊆ J) :
    HomLine A R J (pt A hJ) ≃ₗ[R] HomLine A R I (pt A hI) :=
  viaPair A R u hm hO hI hJ h (pt A hI) (exists_pair A hI hJ h).choose (pt_over A hI)
    (exists_pair A hI hJ h).choose_spec.1 (exists_pair A hI hJ h).choose_spec.2

include hF in
theorem phi_eq {x : X} {I J : Finset ι} (hI : Good A x I) (hJ : Good A x J) (h : I ⊆ J)
    (y : A.Regular I) (z : A.Regular J) (py : OverPt A x I y) (pz : OverPt A x J z)
    (p : ImplicitAtlas.Full.GA.Foot A.transitions I J z.val y.val) (f) :
    phi A R u hm hO hI hJ h f = viaPair A R u hm hO hI hJ h y z py pz p f :=
  viaPair_eq A R u hF hm hO hI hJ h _ _ _ _ _ _ _ _ _ _ f

include hF in
theorem phi_comp {x : X} {I J K : Finset ι} (hI : Good A x I) (hJ : Good A x J)
    (hK : Good A x K) (hIJ : I ⊆ J) (hJK : J ⊆ K) (f) :
    phi A R u hm hO hI hK (hIJ.trans hJK) f =
      phi A R u hm hO hI hJ hIJ (phi A R u hm hO hJ hK hJK f) := by
  obtain ⟨w, pw, hw⟩ := exists_pair A hI hK (hIJ.trans hJK)
  obtain ⟨z₀, hz₁, hz₂⟩ := (A.compatible.2.1 I J K hIJ hJK w.val (pt A hI).val).1 hw
  have pz₀ : ImplicitAtlas.Full.GA.Foot A.transitions ∅ J z₀ (A.base x) :=
    over_of_foot A hIJ hz₂ (pt_over A hI)
  let z : A.Regular J := ⟨z₀, regular_of_over A hJ pz₀⟩
  have pz : OverPt A x J z := pz₀
  rw [phi_eq A R u hF hm hO hI hK (hIJ.trans hJK) (pt A hI) w (pt_over A hI) pw hw,
    phi_eq A R u hF hm hO hJ hK hJK z w pz pw hz₁,
    phi_eq A R u hF hm hO hI hJ hIJ (pt A hI) z (pt_over A hI) pz hz₂]
  rw [viaPair_apply, viaPair_apply, viaPair_apply,
    tau_comp A R hO J z (pt A hJ) z pz (pt_over A hJ) pz, tau_self A R hO J z pz]
  have hc := hF.2.2.1 u hIJ hJK (pt A hI) z w hz₁ hz₂ hw
    (Classical.choice (hm J K hJK z w hz₁)) (Classical.choice (hm I J hIJ (pt A hI) z hz₂))
    (Classical.choice (hm I K (hIJ.trans hJK) (pt A hI) w hw))
  unfold ncomp
  rw [hc, LinearEquiv.trans_apply]

/-! ### The fibres -/

theorem good_cover (x : X) : ∃ I : Finset ι, Good A x I := by
  obtain ⟨I, y, hy, p⟩ := A.covering x
  exact ⟨I, ⟨y, hy⟩, p⟩

/-- The base chart at `x`. -/
def baseIndex (x : X) : Finset ι := (good_cover A x).choose

theorem base_good (x : X) : Good A x (baseIndex A x) := (good_cover A x).choose_spec

/-- The identification of the base line with the line of the chart `I`. -/
def theta (x : X) (I : Finset ι) (hI : Good A x I) :
    HomLine A R (baseIndex A x) (pt A (base_good A x)) ≃ₗ[R] HomLine A R I (pt A hI) :=
  (phi A R u hm hO (base_good A x) (good_union A hI (base_good A x))
    Finset.subset_union_right).symm.trans
  (phi A R u hm hO hI (good_union A hI (base_good A x)) Finset.subset_union_left)

include hF in
theorem theta_square (x : X) {I J : Finset ι} (hI : Good A x I) (hJ : Good A x J) (h : I ⊆ J)
    (v) : theta A R u hm hO x I hI v =
      phi A R u hm hO hI hJ h (theta A R u hm hO x J hJ v) := by
  have hL := good_union A hI (base_good A x)
  have hK := good_union A hJ (base_good A x)
  have hLK : I ∪ baseIndex A x ⊆ J ∪ baseIndex A x := Finset.union_subset_union_left h
  set k := (phi A R u hm hO (base_good A x) hK Finset.subset_union_right).symm v with hk
  have hJv : theta A R u hm hO x J hJ v = phi A R u hm hO hJ hK Finset.subset_union_left k := rfl
  have hv : phi A R u hm hO (base_good A x) hL Finset.subset_union_right
      (phi A R u hm hO hL hK hLK k) = v := by
    rw [← phi_comp A R u hF hm hO (base_good A x) hL hK Finset.subset_union_right hLK k, hk]
    exact LinearEquiv.apply_symm_apply _ v
  have hsymm : (phi A R u hm hO (base_good A x) hL Finset.subset_union_right).symm v =
      phi A R u hm hO hL hK hLK k := by
    rw [LinearEquiv.symm_apply_eq, hv]
  change phi A R u hm hO hI hL Finset.subset_union_left
      ((phi A R u hm hO (base_good A x) hL Finset.subset_union_right).symm v) = _
  rw [hsymm, hJv,
    ← phi_comp A R u hF hm hO hI hL hK Finset.subset_union_left hLK k,
    ← phi_comp A R u hF hm hO hI hJ hK h Finset.subset_union_left k]

/-- The identification of the fibre with the line at any point over `x`. -/
def identifyMap (x : X) (I : Finset ι) (y : A.Regular I) (p : OverPt A x I y) :
    HomLine A R (baseIndex A x) (pt A (base_good A x)) ≃ₗ[R] HomLine A R I y :=
  (theta A R u hm hO x I ⟨y, p⟩).trans
    (tauE A R hO I (pt A ⟨y, p⟩) y (pt_over A ⟨y, p⟩) p)

theorem identifyMap_apply (x : X) (I : Finset ι) (y : A.Regular I) (p : OverPt A x I y) (v)
    (hI : Good A x I) :
    identifyMap A R u hm hO x I y p v =
      tau A R I (pt A hI) y (pt_over A hI) p (theta A R u hm hO x I hI v) := rfl

theorem identify_transport (x : X) (I : Finset ι) (y : A.Regular I) (p : OverPt A x I y)
    (g : Gamma A.lab I) (p' : OverPt A x I (A.regularAct I g y)) (v) :
    identifyMap A R u hm hO x I (A.regularAct I g y) p' v =
      homTransport A R I y g (identifyMap A R u hm hO x I y p v) := by
  have hI : Good A x I := ⟨y, p⟩
  rw [identifyMap_apply A R u hm hO x I _ p' v hI, identifyMap_apply A R u hm hO x I y p v hI,
    ← tauAux_eq_homTransport, ← tau_eq A R hO I y (A.regularAct I g y) p p' g rfl,
    tau_comp A R hO I (pt A hI) y _ (pt_over A hI) p p']

include hF in
/-- The fibre data. -/
def fibreData : OrientationFibreData A R u where
  fibre x := ModuleCat.of R (HomLine A R (baseIndex A x) (pt A (base_good A x)))
  identify I x y p := identifyMap A R u hm hO x I y p
  transport I x y p g p' v w := by
    show identifyMap A R u hm hO x I (A.regularAct I g y) p' v
        ((obsLineAction (R := R) A.lab I g).hom w) =
      chartTransport A R I y g (identifyMap A R u hm hO x I y p v w)
    rw [identify_transport A R u hm hO x I y p g p' v]
    have hinv := LinearMap.congr_fun (obsLineAction_inv_comp' A R I g) w
    rw [LinearMap.comp_apply, LinearMap.id_apply] at hinv
    unfold homTransport
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hinv]
  stabilizer I x y p g h v w := by
    show identifyMap A R u hm hO x I y p v ((obsLineAction (R := R) A.lab I g).hom w) =
      (chartLineAction (R := R) A I y g h).hom (identifyMap A R u hm hO x I y p v w)
    have hg : A.regularAct I g y = y := regularAct_fixed A I y g h
    have e := LinearMap.congr_fun (tauAux_stab A R hO I g y p hg
      (identifyMap A R u hm hO x I y p v)) ((obsLineAction (R := R) A.lab I g).hom w)
    have hinv := LinearMap.congr_fun (obsLineAction_inv_comp' A R I g) w
    rw [LinearMap.comp_apply, LinearMap.id_apply] at hinv
    unfold tauAux at e
    rw [conjHom_apply, LinearMap.comp_apply, LinearMap.comp_apply, hinv] at e
    rw [chartLineAction_eq_chartMap A R I g y h]
    exact e.symm
  square I J h y z x pI pJI c v := by
    have pJ : OverPt A x J z := over_of_foot A h pJI pI
    have hI : Good A x I := ⟨y, pI⟩
    have hJ : Good A x J := ⟨z, pJ⟩
    show identifyMap A R u hm hO x I y pI v =
      NormalComparison A R u I J h y z pJI c (identifyMap A R u hm hO x J z pJ v)
    rw [identifyMap_apply A R u hm hO x I y pI v hI, identifyMap_apply A R u hm hO x J z pJ v hJ,
      theta_square A R u hF hm hO x hI hJ h v,
      phi_eq A R u hF hm hO hI hJ h y z pI pJ pJI, viaPair_apply,
      tau_comp A R hO I y (pt A hI) y pI (pt_over A hI) pI, tau_self A R hO I y pI]
    unfold ncomp
    rw [hF.1 u I J h y z pJI (Classical.choice (hm I J h y z pJI)) c]

end Compare

/-- **Definitions 4.1.2 and 4.1.3, algebraic part.** -/
theorem allOrientationFibres : AllOrientationFibres := by
  intro ι _ X _ _ _ d A R _ _ _ hm hlines u hF
  exact ⟨fibreData A R u hF hm hlines.2.2.1⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence
