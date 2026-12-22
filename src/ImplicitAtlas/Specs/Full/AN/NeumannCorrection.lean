import ImplicitAtlas.Specs.Full.AN.BasedSection

/-! Pardon, B.6–7 and C.6–7. The estimates below are goals for the specific geometric
families, not assertions for arbitrary sections or arbitrary bounded linear maps. -/
noncomputable section
namespace ImplicitAtlas.Full.AN
open Filter
open scoped Topology

variable {W Y Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Raw pointwise expression only. See correctedOperator for the convergent construction. -/
def correctedValue (D : W →L[ℝ] Y) (T : Y →L[ℝ] W) (y : Y) : W :=
  T (∑' n : ℕ, (fun z : Y => z - D (T z))^[n] y)

def normalizedInverse [Zero Z] (D : W →L[ℝ] Y) (Q : Y →L[ℝ] W) (L : W → Z) : Prop :=
  (∀ y, D (Q y) = y) ∧ ∀ y, L (Q y) = 0

section Correction

variable (D : W →L[ℝ] Y) (T : Y →L[ℝ] W)

def neumannDefect : Y →L[ℝ] Y := 1 - D.comp T

def OperatorConvergence : Prop := Summable fun n : ℕ => neumannDefect D T ^ n

/-- (B.7.34), (C.7.30). Norm convergence is required even to build this operator. -/
def correctedOperator (_h : OperatorConvergence D T) : Y →L[ℝ] W :=
  T.comp (∑' n : ℕ, neumannDefect D T ^ n)

theorem correctedOperator_apply (h : OperatorConvergence D T) (y : Y) :
    correctedOperator D T h y = correctedValue D T y := by
  let ev := ContinuousLinearMap.apply ℝ Y y
  change T (ev (∑' n : ℕ, neumannDefect D T ^ n)) = _
  unfold correctedValue
  rw [ev.map_tsum h]
  congr 1
  apply tsum_congr
  intro n
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ', Function.iterate_succ_apply']
    change neumannDefect D T (ev (neumannDefect D T ^ n)) = _
    rw [ih]
    rfl

variable [CompleteSpace Y]

theorem operatorConvergence_of_small (h : ‖neumannDefect D T‖ < 1) :
    OperatorConvergence D T := summable_geometric_of_norm_lt_one h

theorem correctedOperator_normalized [Zero Z] (L : W → Z) (hL : ∀ y, L (T y) = 0)
    (h : ‖neumannDefect D T‖ < 1) :
    normalizedInverse D (correctedOperator D T (operatorConvergence_of_small D T h)) L := by
  have he := mul_neg_geom_series (neumannDefect D T) h
  have hd : 1 - neumannDefect D T = D.comp T := sub_sub_cancel _ _
  rw [hd] at he
  refine ⟨fun y => ?_, fun y => hL _⟩
  exact DFunLike.congr_fun he y

end Correction

section Base
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable (F : W → Y) (L : W →L[ℝ] Z)

/-- (B.7.3), (C.7.3). The restriction is the actual evaluation. -/
def KernelEvaluationIso : Prop :=
  Function.Bijective (fun k : basedKernel F => L k)

theorem augmented_bijective (hd : Function.Surjective (fderiv ℝ F 0))
    (hl : KernelEvaluationIso F L) :
    Function.Bijective ((fderiv ℝ F 0).prod L) := by
  constructor
  · intro a b hab
    have hdab : fderiv ℝ F 0 a = fderiv ℝ F 0 b := congrArg Prod.fst hab
    have hlab : L a = L b := congrArg Prod.snd hab
    have hv : a - b ∈ basedKernel F := mem_basedKernel.mpr (by rw [map_sub, hdab, sub_self])
    have hz : (0 : W) ∈ basedKernel F := mem_basedKernel.mpr (map_zero _)
    apply sub_eq_zero.mp
    exact congrArg Subtype.val (@hl.1 ⟨a - b, hv⟩ ⟨0, hz⟩ (by
      change L (a - b) = L 0
      rw [map_sub, hlab, sub_self, map_zero]))
  · rintro ⟨y,z⟩
    obtain ⟨a, ha⟩ := hd y
    obtain ⟨k, hk⟩ := hl.2 (z - L a)
    refine ⟨(k : W) + a, Prod.ext ?_ ?_⟩
    · change fderiv ℝ F 0 (k.val + a) = y
      rw [map_add, mem_basedKernel.mp k.property, zero_add, ha]
    · change L (k.val + a) = z
      change L k.val = z - L a at hk
      rw [map_add, hk, sub_add_cancel]

variable [CompleteSpace W] [CompleteSpace Y] [CompleteSpace Z]

def augmentedEquiv (hd : Function.Surjective (fderiv ℝ F 0)) (hl : KernelEvaluationIso F L) :
    W ≃L[ℝ] Y × Z :=
  ContinuousLinearEquiv.ofBijective ((fderiv ℝ F 0).prod L)
    (LinearMap.ker_eq_bot.mpr (augmented_bijective F L hd hl).1)
    (LinearMap.range_eq_top.mpr (augmented_bijective F L hd hl).2)

/-- The bounded inverse on ker L, using the Banach inverse theorem only at the base point. -/
def initialInverse (hd : Function.Surjective (fderiv ℝ F 0)) (hl : KernelEvaluationIso F L) :
    Y →L[ℝ] W :=
  (augmentedEquiv F L hd hl).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ Y Z)

theorem initialInverse_spec (hd : Function.Surjective (fderiv ℝ F 0)) (hl : KernelEvaluationIso F L) :
    normalizedInverse (fderiv ℝ F 0) (initialInverse F L hd hl) L ∧
      Set.range (initialInverse F L hd hl) = {x | L x = 0} := by
  have h (y : Y) := (augmentedEquiv F L hd hl).apply_symm_apply (y,0)
  refine ⟨⟨fun y => congrArg Prod.fst (h y), fun y => congrArg Prod.snd (h y)⟩, ?_⟩
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact congrArg Prod.snd (h y)
  · intro hx
    change L x = 0 at hx
    refine ⟨fderiv ℝ F 0 x, ?_⟩
    change (augmentedEquiv F L hd hl).symm (fderiv ℝ F 0 x, 0) = x
    rw [← hx]
    exact (augmentedEquiv F L hd hl).symm_apply_apply x
end Base


/- The choice problem is finite. The evaluation function is provided on the
smooth core of the curve, in frames at the image points. -/
section Evaluation
variable {E V C : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

structure EvaluationSites (core : Set C) (E' : Submodule ℝ E) (V : Type) [NormedAddCommGroup V]
    [NormedSpace ℝ V] where
  h : ℕ
  q : Fin h → core
  sub : Fin h → Submodule ℝ V
  small : Submodule ℝ E
  le : small ≤ E'

variable {core : Set C} {E' : Submodule ℝ E}

def perturbationProjection (coef : W →L[ℝ] E) (P : Submodule ℝ E) : W →L[ℝ] E ⧸ P :=
  (LinearMap.toContinuousLinearMap P.mkQ).comp coef

/-- (B.7.4)/(C.7.4) on either the original or deformed space, with the same sites. -/
def siteEvaluation (s : EvaluationSites core E' V) (ev : core → W →L[ℝ] V)
    (coef : W →L[ℝ] E) :
    W →L[ℝ] ((i : Fin s.h) → V ⧸ s.sub i) × (E ⧸ s.small) :=
  (ContinuousLinearMap.pi (fun i =>
    (LinearMap.toContinuousLinearMap (s.sub i).mkQ).comp (ev (s.q i)))).prod
    (perturbationProjection coef s.small)

theorem coefficient_mem_of_site_zero (s : EvaluationSites core E' V) (ev : core → W →L[ℝ] V)
    (coef : W →L[ℝ] E) (x : W) (hx : siteEvaluation s ev coef x = 0) : coef x ∈ E' :=
  s.le ((Submodule.Quotient.mk_eq_zero s.small).mp (congrArg Prod.snd hx))

/-- Goal for the regular based problem with the geometric evaluation maps, using
unique continuation in B and allowing a shrinking of the ends in C. -/
def EvaluationChoice (F : W → Y) (ev : core → W →L[ℝ] V) (coef : W →L[ℝ] E)
    (P : Submodule ℝ E) : Prop :=
  letI : IsClosed (P : Set E) := P.closed_of_finiteDimensional
  jointRegular (Z := E ⧸ P) F (perturbationProjection coef P) →
    ∃ s : EvaluationSites core P V,
      Function.Bijective (fun k : basedKernel F => siteEvaluation s ev coef k)


/-- When the regular base admits the chosen sites, the inverse with the
prescribed image exists, is unique and uses only coefficients in E'. -/
theorem initialInverse_at_sites [CompleteSpace W] [CompleteSpace Y]
    (F : W → Y) (ev : core → W →L[ℝ] V) (coef : W →L[ℝ] E)
    (P : Submodule ℝ E) (s : EvaluationSites core P V)
    (hd : Function.Surjective (fderiv ℝ F 0))
    (he : Function.Bijective (fun k : basedKernel F => siteEvaluation s ev coef k)) :
    ∃! Q : Y →L[ℝ] W, normalizedInverse (fderiv ℝ F 0) Q (siteEvaluation s ev coef) ∧
      Set.range Q = {x | siteEvaluation s ev coef x = 0} ∧ ∀ y, coef (Q y) ∈ P := by
  letI : IsClosed (s.small : Set E) := s.small.closed_of_finiteDimensional
  letI : ∀ i, IsClosed (s.sub i : Set V) := fun i => (s.sub i).closed_of_finiteDimensional
  let L := siteEvaluation s ev coef
  have hl : KernelEvaluationIso F L := he
  let Q := initialInverse F L hd hl
  obtain ⟨hn, hr⟩ := initialInverse_spec F L hd hl
  refine ⟨Q, ⟨hn, hr, fun y => coefficient_mem_of_site_zero s ev coef _ (hn.2 y)⟩, ?_⟩
  intro Q' h'
  apply ContinuousLinearMap.ext
  intro y
  apply (augmented_bijective F L hd hl).1
  exact Prod.ext ((h'.1.1 y).trans (hn.1 y).symm) ((h'.1.2 y).trans (hn.2 y).symm)

end Evaluation

section Norm
variable [CompleteSpace Y]

theorem correctedOperator_bound (D : W →L[ℝ] Y) (T : Y →L[ℝ] W)
    (h : ‖neumannDefect D T‖ ≤ 1 / 2) (hc : OperatorConvergence D T) :
    ‖correctedOperator D T hc‖ ≤ ‖T‖ * 2 := by
  let R := neumannDefect D T
  let S := ∑' n : ℕ, R ^ n
  apply (T.opNorm_comp_le S).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  by_cases hY : Nontrivial Y
  · have hR : ‖R‖ < 1 := lt_of_le_of_lt h (by norm_num)
    have he : (1 - R) * S = 1 := mul_neg_geom_series R hR
    rw [sub_mul, one_mul, sub_eq_iff_eq_add] at he
    have hi : ‖S‖ ≤ 1 + ‖R‖ * ‖S‖ := calc
      ‖S‖ = ‖1 + R * S‖ := congrArg norm he
      _ ≤ ‖(1 : Y →L[ℝ] Y)‖ + ‖R * S‖ := norm_add_le _ _
      _ ≤ 1 + ‖R‖ * ‖S‖ := by rw [norm_one]; gcongr; exact norm_mul_le _ _
    have hhalf : ‖R‖ ≤ 1 / 2 := h
    nlinarith [mul_le_mul_of_nonneg_right hhalf (norm_nonneg S)]
  · haveI := not_nontrivial_iff_subsingleton.mp hY
    have hs : S = 0 := by ext; exact Subsingleton.elim _ _
    change ‖S‖ ≤ 2
    rw [hs, norm_zero]
    norm_num
end Norm


/- (B.7.7–12) and (C.7.8–13) in the fixed local frames. -/
structure BreakCutoff where
  b : ℝ → ℝ
  smooth : ContDiff ℝ ⊤ b
  range : ∀ x, b x ∈ Set.Icc (0 : ℝ) 1
  left : ∀ x, x ≤ -1 → b x = 1
  right : ∀ x, 1 ≤ x → b x = 0
  partition : ∀ x, b x + b (-x) = 1

section Fiber
variable {V U A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Use outward length, hence -s on a negative main end. A retained end
has no cutoff. In C the form argument is already converted to the old type. -/
def breakForm {M : Type} [AddCommGroup M] [Module ℝ M] (χ : BreakCutoff) (endCoord : Option (ℝ × ℝ)) (η : M) : M :=
  match endCoord with
  | none => η
  | some (S,s) => χ.b (s - 3 * S) • η

/-- (1,0)-part of the identity between two complex structures in one frame. -/
def complexIdentity (J K : V →ₗ[ℝ] V) : V →ₗ[ℝ] V :=
  (1 / 2 : ℝ) • (LinearMap.id - K.comp J)

def inverseTypeMap (J K : V →ₗ[ℝ] V) (h : Function.Bijective (complexIdentity J K)) :
    V →ₗ[ℝ] V := (LinearEquiv.ofBijective _ h).symm.toLinearMap

/-- C.7.13 includes a target type change even away from open necks. -/
def floerBreak (χ : BreakCutoff) (c : Option (ℝ × ℝ)) (Jflat Jnew : V →ₗ[ℝ] V)
    (h : Function.Bijective (complexIdentity Jflat Jnew)) (η : U →ₗ[ℝ] V) : U →ₗ[ℝ] V :=
  breakForm χ c ((inverseTypeMap Jflat Jnew h).comp η)

/-- Inverse tensor type change followed by PT, C.7.8. -/
def floerReturn (j₀ jy : U →ₗ[ℝ] U) (J₀ Jy : V →ₗ[ℝ] V)
    (h : Function.Bijective (complexIdentity J₀ Jy)) (pt : V →ₗ[ℝ] V)
    (η : U →ₗ[ℝ] V) : U →ₗ[ℝ] V :=
  pt.comp ((inverseTypeMap J₀ Jy h).comp (η.comp (complexIdentity j₀ jy)))

/-- PT followed by pullback along the domain identification, B.7.7. -/
def gwReturn (I_y : U →ₗ[ℝ] U) (pt : V →ₗ[ℝ] V) (η : U →ₗ[ℝ] V) : U →ₗ[ℝ] V :=
  (pt.comp η).comp I_y

def glueValues (χ : PregluingCutoff) (S s : ℝ) (a b node : V) : V :=
  if s ≤ 2*S then a
  else if 4*S ≤ s then b
  else node + χ.χ (4*S-s) • (a-node) + χ.χ (4*S-(6*S-s)) • (b-node)

def glueBubble [AddCommGroup A] (χ : PregluingCutoff) (S : ℝ) (θ : A)
    (a b : ℝ × A → V) (node : V) (p : ℝ × A) : V :=
  glueValues χ S p.1 (a p) (b (bubbleSeamPoint S θ p)) node

def glueMain (χ : PregluingCutoff) (S : ℝ) (a b : ℝ × A → V) (p : ℝ × A) : V :=
  glueValues χ S p.1 (a p) (b (mainSeamPoint S p)) 0

end Fiber

section Diagrams
variable {U V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- In local frames, read the input at the corresponding point of the glued
curve. Outside the supported part of an end the value is irrelevant. -/
inductive ReturnFrame (U V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U] where
  | gw (I_y : U →ₗ[ℝ] U) (pt : V →ₗ[ℝ] V)
  | floer (j₀ jy : U →ₗ[ℝ] U) (J₀ Jy Jnew : V →ₗ[ℝ] V)
    (h₁ : Function.Bijective (complexIdentity Jy Jnew))
    (h₂ : Function.Bijective (complexIdentity J₀ Jy)) (pt : V →ₗ[ℝ] V)

def ReturnFrame.pull (frame : ReturnFrame U V) (χ : BreakCutoff) (c : Option (ℝ × ℝ))
    (η : U →ₗ[ℝ] V) : U →ₗ[ℝ] V :=
  match frame with
  | .gw I_y pt => gwReturn I_y pt (breakForm χ c η)
  | .floer j₀ jy J₀ Jy Jnew h₁ h₂ pt =>
    floerReturn j₀ jy J₀ Jy h₂ pt (floerBreak χ c Jy Jnew h₁ η)

/-- The evaluation and PT in the old and flattened frames. -/
structure TransportSample (W V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  value : W → V
  pt : V →ₗ[ℝ] V

def TransportSample.atVector (r : TransportSample W V) (w : W) := r.pt (r.value w)

inductive GlueFrame (W V A : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  | core (r : TransportSample W V)
  | bubble (S : ℝ) (θ : A) (r r' : ℝ × A → TransportSample W V)
      (node : TransportSample W V) (p : ℝ × A)
  | main (S : ℝ) (r r' : ℝ × A → TransportSample W V) (p : ℝ × A)

variable {A : Type} [AddCommGroup A]

def GlueFrame.push (frame : GlueFrame W V A) (χ : PregluingCutoff) (w : W) : V :=
  match frame with
  | .core r => r.atVector w
  | .bubble S θ a b node p =>
      glueBubble χ S θ (fun q => (a q).atVector w) (fun q => (b q).atVector w)
        (node.atVector w) p
  | .main S a b p => glueMain χ S (fun q => (a q).atVector w) (fun q => (b q).atVector w) p

variable {X H E B G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Analytic realization at a single parameter of the two vertical paths.
W,Y denote the based domain and codomain. X,H are the moving ones.
B,G are observation indices, using continuous representatives on smooth loci.
No bound uniform in parameters and no inverse identity is requested here. -/
structure GluingRealization (W Y X H E U V A B G : Type)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup A] where
  cut : BreakCutoff
  blend : PregluingCutoff
  coordinates : B → Option (ℝ × ℝ)
  formFrame : B → ReturnFrame U V
  fieldFrame : G → GlueFrame W V A
  movingForm : H → B → U →ₗ[ℝ] V
  basedForm : Y → B → U →ₗ[ℝ] V
  basedFaithful : Function.Injective basedForm
  movingField : X → G → V
  movingCoeff : X → E
  basedCoeff : W → E
  movingFaithful : Function.Injective (fun x => (movingField x, movingCoeff x))
  back : H →L[ℝ] Y
  forward : W →L[ℝ] X
  back_trace : ∀ η i, basedForm (back η) i =
    (formFrame i).pull cut (coordinates i) (movingForm η i)
  forward_trace : ∀ w i, movingField (forward w) i = (fieldFrame i).push blend w
  coeff_trace : ∀ w, movingCoeff (forward w) = basedCoeff w

def approximateInverse (r : GluingRealization W Y X H E U V A B G)
    (Q₀ : Y →L[ℝ] W) : H →L[ℝ] X := r.forward.comp (Q₀.comp r.back)

theorem approximateInverse_image [Zero Z] (r : GluingRealization W Y X H E U V A B G)
    (D₀ : W →L[ℝ] Y) (Q₀ : Y →L[ℝ] W) (L₀ : W → Z) (L : X → Z)
    (h₀ : normalizedInverse D₀ Q₀ L₀) (hcore : ∀ w, L (r.forward w) = L₀ w) :
    ∀ η, L (approximateInverse r Q₀ η) = 0 := by
  intro η
  exact (hcore (Q₀ (r.back η))).trans (h₀.2 _)
end Diagrams

/-- A single moving fiber. Source includes the perturbation coefficients and
tangency constraints. Target is the geometric (0,1)-space. -/
structure GluingFiber where
  X : Type
  H : Type
  [normX : NormedAddCommGroup X]
  [spaceX : NormedSpace ℝ X]
  [normH : NormedAddCommGroup H]
  [spaceH : NormedSpace ℝ H]
  [completeH : CompleteSpace H]
  F : X → H

attribute [instance] GluingFiber.normX GluingFiber.spaceX GluingFiber.normH
  GluingFiber.spaceH GluingFiber.completeH

def GluingFiber.D (f : GluingFiber) : f.X →L[ℝ] f.H := fderiv ℝ f.F 0

/-- AN04 interface. Use a parametrization of the constrained domain in the
ambient space, and inclusion of (0,1)-forms into all forms. -/
def GluingFiber.Represents (f : GluingFiber) {ι : Type} [Fintype ι] [DecidableEq ι]
    (m : LocalSectionMap ι) (k : ℕ) (δb δm c : ℝ)
    (R : WeightedBanachRealization m.X k δb δm) (ℓ : ℕ∞)
    (Fw : R.Xs × m.P → R.Xt) (src : f.X →ₗᵢ[ℝ] R.Xs × m.P)
    (tgt : f.H →ₗᵢ[ℝ] R.Xt) : Prop :=
  m.WeightedExtension k δb δm c R ℓ Fw ∧ 0 < c ∧
  (∀ x, ‖x‖ ≤ c → tgt (f.F x) = Fw (src x)) ∧
  (∀ x, tgt (f.D x) = linearizedOperator m k δb δm R Fw (src x))

section Families
variable {P : Type} (l : Filter P) (f : P → GluingFiber)

abbrev BasedDirections (F₀ : W → Y) := LinearMap.ker (fderiv ℝ F₀ 0).toLinearMap

/-- Uniformly for all kernel vectors, with the radius and constant chosen
before the parameter and vector. pre is the AN02/AN04 pregluing of κ. -/
def PregluingBounds (F₀ : W → Y) (pre : ∀ p, BasedDirections F₀ → (f p).X)
    (rate : P → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in l,
    ‖(f p).F 0‖ ≤ C * rate p ∧
    ∀ κ, ‖(f p).D (pre p κ)‖ ≤ C * rate p * ‖κ‖

/-- Zero gluing coordinate means a retained node, hence zero contribution. -/
def gwErrorRate {d : ℕ} (δ : ℝ) (α : Fin d → ℂ) (yNorm : ℝ) : ℝ :=
  yNorm + ∑ i, if α i = 0 then 0 else
    Real.exp (-(1 - δ) * (FloerMorse.glueLength ‖α i‖ / 6))

/-- B.6.1 and B.6.3 with l the filter of allowed parameters near zero. -/
def GWPregluingBounds {d : ℕ} {M : Type} [NormedAddCommGroup M]
    (F₀ : W → Y) (pre : ∀ p, BasedDirections F₀ → (f p).X)
    (δ : ℝ) (α : P → Fin d → ℂ) (y : P → M) : Prop :=
  PregluingBounds l f F₀ pre (fun p => gwErrorRate δ (α p) ‖y p‖)

/-- C.6.5 and C.6.7. The w coordinates are the local charts on the H_i
fixed in C.6. The exponent can be decreased to a common positive one near 0. -/
def FloerPregluingBounds {A M N : Type} [NormedAddCommGroup A] [NormedAddCommGroup M]
    [NormedAddCommGroup N] (F₀ : W → Y) (pre : ∀ p, BasedDirections F₀ → (f p).X)
    (α : P → A) (w : P → M) (y : P → N) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ PregluingBounds l f F₀ pre
    (fun p => ‖α p‖ ^ ε + ‖w p‖ + ‖y p‖)

variable [Zero Z] (L : ∀ p, (f p).X → Z) (T : ∀ p, (f p).H →L[ℝ] (f p).X)

/-- B.7.7, C.7.5 (propositions). Norm of I − DT equals norm of DT − I. -/
def ApproximateEstimates : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ p in l, ‖T p‖ ≤ C) ∧
  Tendsto (fun p => ‖neumannDefect (f p).D (T p)‖) l (𝓝 0) ∧
  ∀ᶠ p in l, ∀ y, L p (T p y) = 0

/-- B.7.9 and C.7.7. The corrected operators are only needed eventually. -/
def CorrectedEstimates : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in l, ∃ h : OperatorConvergence (f p).D (T p),
    ‖correctedOperator (f p).D (T p) h‖ ≤ C ∧
    normalizedInverse (f p).D (correctedOperator (f p).D (T p) h) (L p)

/-- The geometric obligations on a permitted parameter set around zero,
specialized to the actual two paths and the based inverse, not a free
choice of an approximate inverse on each fiber. Use gwErrorRate for B;
in C existentially quantify the positive exponent outside this predicate. -/
def GluingEstimatesAtZero [TopologicalSpace P] [Zero P]
    {E U V A : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [AddCommGroup A]
    {B G : P → Type} (allowed : Set P)
    (F₀ : W → Y) (L₀ : W → Z) (Q₀ : Y →L[ℝ] W)
    (r : ∀ p, GluingRealization W Y (f p).X (f p).H E U V A (B p) (G p))
    (pre : ∀ p, BasedDirections F₀ → (f p).X) (rate : P → ℝ) : Prop :=
  PregluingBounds (𝓝[allowed] 0) f F₀ pre rate ∧
    (normalizedInverse (fderiv ℝ F₀ 0) Q₀ L₀ →
      (∀ᶠ p in 𝓝[allowed] 0, ∀ w, L p ((r p).forward w) = L₀ w) ∧
      ApproximateEstimates (𝓝[allowed] 0) f L (fun p => approximateInverse (r p) Q₀))

end Families
end ImplicitAtlas.Full.AN
end
