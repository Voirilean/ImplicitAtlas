import ImplicitAtlas.Specs.Full.EL.StabilizationCharts
import ImplicitAtlas.Specs.Full.EL.IntegralOrientation

/-! Local kernel transport in Pardon C.13, (C.13.19)–(C.13.22).
The inverse of A Q is used only on its invertibility locus. -/
noncomputable section
namespace ImplicitAtlas.Full.EL
namespace FamilyDet

variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ}

abbrev Aux (n : ℕ) := Fin n → ℝ
abbrev Interval := Set.Icc (0 : ℝ) 1

def augmented (D : W →L[ℝ] Y) (L : Aux n →ₗ[ℝ] Y) : Aux n × W →L[ℝ] Y :=
  (LinearMap.toContinuousLinearMap L).coprod D

theorem augmented_apply (D : W →L[ℝ] Y) (L : Aux n →ₗ[ℝ] Y) (z : Aux n × W) :
    augmented D L z = stabilizedValue D L z := rfl

def SplitBy (A : W →L[ℝ] Y) (Q : Y →L[ℝ] W) : Prop := ∀ y, A (Q y) = y

theorem SplitBy.onto {A : W →L[ℝ] Y} {Q : Y →L[ℝ] W} (h : SplitBy A Q) :
    Function.Surjective A := fun y => ⟨Q y, h y⟩

/-- An approximate right inverse can be corrected if its right residual is invertible. -/
def CanCorrect (A : W →L[ℝ] Y) (Q : Y →L[ℝ] W) : Prop :=
  ∃ e : Y ≃L[ℝ] Y, A.comp Q = e.toContinuousLinearMap

def correct (A : W →L[ℝ] Y) (Q : Y →L[ℝ] W) : Y →L[ℝ] W :=
  Q.comp (A.comp Q).inverse

variable {A B : W →L[ℝ] Y} {Q : Y →L[ℝ] W}

theorem SplitBy.canCorrect (h : SplitBy A Q) : CanCorrect A Q :=
  ⟨ContinuousLinearEquiv.refl ℝ Y, ContinuousLinearMap.ext h⟩

theorem CanCorrect.split (h : CanCorrect A Q) : SplitBy A (correct A Q) := by
  obtain ⟨e, he⟩ := h
  intro y
  change A.comp Q ((A.comp Q).inverse y) = y
  rw [he, ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply y

theorem CanCorrect.recover (h : CanCorrect A Q) (y : Y) :
    correct A Q (A (Q y)) = Q y := by
  obtain ⟨e, he⟩ := h
  change Q ((A.comp Q).inverse (A.comp Q y)) = Q y
  rw [he, ContinuousLinearMap.inverse_equiv]
  exact congrArg Q (e.symm_apply_apply y)

theorem SplitBy.correct_eq (h : SplitBy A Q) : correct A Q = Q := by
  ext y
  simpa only [h y] using h.canCorrect.recover y

theorem CanCorrect.range_eq (h : CanCorrect A Q) :
    Set.range (correct A Q) = Set.range Q := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y, rfl⟩
    exact ⟨(A.comp Q).inverse y, rfl⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨A (Q y), h.recover y⟩

def project (A : W →L[ℝ] Y) (Q : Y →L[ℝ] W) : W →L[ℝ] W :=
  ContinuousLinearMap.id ℝ W - Q.comp A

theorem project_apply (x : W) : project A Q x = x - Q (A x) := rfl

theorem SplitBy.project_mem (h : SplitBy A Q) (x : W) : A (project A Q x) = 0 := by
  rw [project_apply, map_sub, h, sub_self]

theorem project_fix {x : W} (hx : A x = 0) : project A Q x = x := by
  rw [project_apply, hx, map_zero, sub_zero]

theorem SplitBy.idempotent (h : SplitBy A Q) (x : W) :
    project A Q (project A Q x) = project A Q x := project_fix (h.project_mem x)

/-- Restrict the corrected projection for B to the source kernel. -/
def compare (A B : W →L[ℝ] Y) (Q : Y →L[ℝ] W) (h : CanCorrect B Q) :
    operatorKernel A →ₗ[ℝ] operatorKernel B :=
  ((project B (correct B Q)).toLinearMap.comp (LinearMap.ker A.toLinearMap).subtype).codRestrict
    (LinearMap.ker B.toLinearMap) (fun x => h.split.project_mem x.val)

theorem compare_back (ha : CanCorrect A Q) (hb : CanCorrect B Q) (x : operatorKernel A) :
    compare B A Q ha (compare A B Q hb x) = x := by
  apply Subtype.ext
  change project A (correct A Q) (project B (correct B Q) x.val) = x.val
  have hx : A x.val = 0 := x.property
  have hz : ∀ y, project A (correct A Q) (Q y) = 0 :=
    fun y => by rw [project_apply, ha.recover, sub_self]
  rw [project_apply (A := B), map_sub, project_fix hx]
  change x.val - project A (correct A Q) (Q _) = x.val
  rw [hz, sub_zero]

def kernelChange (ha : CanCorrect A Q) (hb : CanCorrect B Q) :
    operatorKernel A ≃ₗ[ℝ] operatorKernel B :=
  { compare A B Q hb with
    invFun := compare B A Q ha
    left_inv := compare_back ha hb
    right_inv := compare_back hb ha }

theorem kernelChange_self (ha : CanCorrect A Q) (x : operatorKernel A) :
    kernelChange ha ha x = x := by
  apply Subtype.ext
  exact project_fix (A := A) (Q := correct A Q) (x := x.val) x.property

/-- 0 ⊕ Q splits every augmentation only under the original splitting hypothesis. -/
theorem SplitBy.extend (h : SplitBy A Q) (L : Aux n →ₗ[ℝ] Y) :
    SplitBy (augmented A L) ((ContinuousLinearMap.inr ℝ (Aux n) W).comp Q) := by
  intro y
  change L 0 + A (Q y) = y
  rw [map_zero, zero_add, h]

/-- A centre, its finite stabilization, and an actual right inverse.
No existence, continuity or orientability is built into the data. -/
structure Centre (D : W →L[ℝ] Y) where
  dim : ℕ
  aux : Aux dim →ₗ[ℝ] Y
  right : Y →L[ℝ] Aux dim × W
  split : SplitBy (augmented D aux) right
  basisK : DetFrame.Frame (stabilizedKernel D aux)
  basisF : DetFrame.Frame (Aux dim)

def Centre.domain (c : Centre A) : Set (W →L[ℝ] Y) :=
  {D | CanCorrect (augmented D c.aux) c.right}

theorem Centre.mem (c : Centre A) : A ∈ c.domain := c.split.canCorrect

def Centre.move (c : Centre A) (h : B ∈ c.domain) :
    stabilizedKernel A c.aux ≃ₗ[ℝ] stabilizedKernel B c.aux :=
  kernelChange c.split.canCorrect h

def Centre.scale (c : Centre A) (h : B ∈ c.domain) (hf : fredholmCondition B) :
    determinantModel B ≃ₗ[ℝ] ℝ :=
  (stabilizationChart B c.aux hf (CanCorrect.split h).onto).trans
    (DetFrame.coord (DetFrame.push c.basisK (c.move h)) c.basisF)

def Centre.integer (c : Centre A) (h : B ∈ c.domain) (hf : fredholmCondition B) :
    fredholmOrientation B ≃ₗ[ℤ] ℤ :=
  (orientationTransport (c.scale h hf)).trans
    (orientationEvalEquiv (Module.finrank_self ℝ) 1 one_ne_zero)


/-- Family parameter and the two total spaces. We use the whole Fredholm locus:
a norm-continuous family induces a map into that locus by restriction of codomain. -/
abbrev Locus (W Y : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :=
  {D : W →L[ℝ] Y // fredholmCondition D}

abbrev RealTotal (W Y : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :=
  Σ D : Locus W Y, determinantModel D.val

abbrev IntegralTotal (W Y : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :=
  Σ D : Locus W Y, fredholmOrientation D.val

def Centre.patch (c : Centre A) : Set (Locus W Y) := {D | D.val ∈ c.domain}

/-- Determinant and lattice coordinates on the same patch. -/
def Centre.realPoint (c : Centre A) (z : c.patch × ℝ) : RealTotal W Y :=
  ⟨z.1.val, (c.scale z.1.property z.1.val.property).symm z.2⟩

def Centre.integralPoint (c : Centre A) (z : c.patch × ℤ) : IntegralTotal W Y :=
  ⟨z.1.val, (c.integer z.1.property z.1.val.property).symm z.2⟩

/-- Final topology for the explicit patch maps, prior to any continuity theorem. -/
def realTopology (W Y : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : TopologicalSpace (RealTotal W Y) :=
  ⨆ (a : Locus W Y) (c : Centre a.val), TopologicalSpace.coinduced c.realPoint inferInstance

def integralTopology (W Y : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : TopologicalSpace (IntegralTotal W Y) :=
  ⨆ (a : Locus W Y) (c : Centre a.val), TopologicalSpace.coinduced c.integralPoint inferInstance

/-- The comparison is at matching base points, including the zero section. -/
def Centre.scalarChange (c : Centre A) (d : Centre B) (z : ↥(c.patch ∩ d.patch)) :
    ℝ ≃ₗ[ℝ] ℝ :=
  (c.scale z.property.1 z.val.property).symm.trans (d.scale z.property.2 z.val.property)

def Centre.integralChange (c : Centre A) (d : Centre B) (z : ↥(c.patch ∩ d.patch)) :
    ℤ ≃ₗ[ℤ] ℤ :=
  (c.integer z.property.1 z.val.property).symm.trans (d.integer z.property.2 z.val.property)

private theorem same_fibre {T : Type} {V : T → Type} {x y : Sigma V} (h : x = y) :
    HEq x.snd y.snd := by cases h; rfl

theorem Centre.realPoint_injective (c : Centre A) : Function.Injective c.realPoint := by
  rintro ⟨⟨x, hx⟩, t⟩ ⟨⟨y, hy⟩, s⟩ h
  have hxy : x = y := congrArg Sigma.fst h
  subst y
  have hts : (c.scale hx x.property).symm t = (c.scale hx x.property).symm s :=
    eq_of_heq (same_fibre h)
  rw [(c.scale hx x.property).symm.injective hts]

theorem Centre.integralPoint_injective (c : Centre A) : Function.Injective c.integralPoint := by
  rintro ⟨⟨x, hx⟩, t⟩ ⟨⟨y, hy⟩, s⟩ h
  have hxy : x = y := congrArg Sigma.fst h
  subst y
  have hts : (c.integer hx x.property).symm t = (c.integer hx x.property).symm s :=
    eq_of_heq (same_fibre h)
  rw [(c.integer hx x.property).symm.injective hts]

theorem Centre.realPoint_range (c : Centre A) :
    Set.range c.realPoint = {s : RealTotal W Y | s.1 ∈ c.patch} := by
  ext s
  constructor
  · rintro ⟨⟨x,t⟩,rfl⟩
    exact x.property
  · rcases s with ⟨x,v⟩
    intro hx
    refine ⟨(⟨x,hx⟩,c.scale hx x.property v), ?_⟩
    simp only [realPoint, LinearEquiv.symm_apply_apply]

theorem Centre.integralPoint_range (c : Centre A) :
    Set.range c.integralPoint = {s : IntegralTotal W Y | s.1 ∈ c.patch} := by
  ext s
  constructor
  · rintro ⟨⟨x,t⟩,rfl⟩
    exact x.property
  · rcases s with ⟨x,v⟩
    intro hx
    refine ⟨(⟨x,hx⟩,c.integer hx x.property v), ?_⟩
    simp only [integralPoint, LinearEquiv.symm_apply_apply]

theorem Centre.index_eq (c : Centre A) (ha : fredholmCondition A)
    (hb : fredholmCondition B) (h : B ∈ c.domain) : operatorIndex B = operatorIndex A := by
  have e := congrArg (fun n : ℕ => (n : ℤ)) (c.move h).finrank_eq
  dsimp only at e
  rw [stabilized_dimension A c.aux ha c.split.onto,
    stabilized_dimension B c.aux hb (CanCorrect.split h).onto] at e
  exact (add_right_cancel e).symm

theorem Centre.parity_eq (c : Centre A) (ha : fredholmCondition A)
    (hb : fredholmCondition B) (h : B ∈ c.domain) :
    determinantParity B = determinantParity A := by
  unfold determinantParity
  rw [c.index_eq ha hb h]

/-- A single stabilization on the whole interval, with any prescribed dense
linear subspace of allowed auxiliary vectors, e.g. vectors away from the ends. -/
def uniformAuxiliary (D : Interval → W →L[ℝ] Y) (S : Submodule ℝ Y) : Prop :=
  ∃ (n : ℕ) (L : Aux n →ₗ[ℝ] Y), LinearMap.range L ≤ S ∧
    ∀ t, Function.Surjective (stabilizedValue (D t) L)

/-- Prescription at t = 1 is made only for a matching splitting. -/
def extendEndpoint (D : Interval → W →L[ℝ] Y) (L : Aux n →ₗ[ℝ] Y) : Prop :=
  ∀ q : Y →L[ℝ] Aux n × W, SplitBy (augmented (D 1) L) q →
    ∃ R : Interval → Y →L[ℝ] Aux n × W, Continuous R ∧ R 1 = q ∧
      ∀ t, SplitBy (augmented (D t) L) (R t)

/-- Linear contraction of the auxiliary map when the underlying operator
already has a right inverse. No such hypothesis is imposed on the whole path. -/
theorem contraction_endpoint (h : SplitBy A Q) (L : Aux n →ₗ[ℝ] Y) (t : ℝ) :
    SplitBy (augmented A (t • L)) ((ContinuousLinearMap.inr ℝ (Aux n) W).comp Q) :=
  h.extend _

def IntervalAnalysis : Prop :=
  ∀ {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace W] [CompleteSpace Y]
    (D : Interval → W →L[ℝ] Y), Continuous D → (∀ t, fredholmCondition (D t)) →
    (∀ S : Submodule ℝ Y, Dense (S : Set Y) → uniformAuxiliary D S) ∧
    (∀ (n : ℕ) (L : Aux n →ₗ[ℝ] Y), (∀ t, Function.Surjective (stabilizedValue (D t) L)) →
      extendEndpoint D L)

/-- Open correction locus in both variables, with the small-error criterion. -/
def CorrectionAnalysis : Prop :=
  ∀ (W Y : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace W] [CompleteSpace Y],
    let U := {z : (W →L[ℝ] Y) × (Y →L[ℝ] W) | CanCorrect z.1 z.2}
    IsOpen U ∧
    ContinuousOn (fun z => correct z.1 z.2) U ∧
    ContinuousOn (fun z => project z.1 (correct z.1 z.2)) U ∧
    (∀ (A : W →L[ℝ] Y) (Q : Y →L[ℝ] W),
      ‖ContinuousLinearMap.id ℝ Y - A.comp Q‖ < 1 → CanCorrect A Q) ∧
    (∀ (D : W →L[ℝ] Y), fredholmCondition D →
      ∀ (n : ℕ) (L : Aux n →ₗ[ℝ] Y), Function.Surjective (stabilizedValue D L) →
        ∃ Q, SplitBy (augmented D L) Q)

/-- The open embedding assertions are for actual charts from the product to
the total space. The transition multiplier is measured at 1. -/
def ChartAnalysis : Prop :=
  ∀ (W Y : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace W] [CompleteSpace Y],
    letI := realTopology W Y
    letI := integralTopology W Y
    (∀ a : Locus W Y, Nonempty (Centre a.val)) ∧
    (∀ (a : Locus W Y) (c : Centre a.val),
      IsOpen c.domain ∧ IsOpen c.patch ∧
      Topology.IsOpenEmbedding c.realPoint ∧ Topology.IsOpenEmbedding c.integralPoint ∧
      (∀ z : c.patch, determinantParity z.val.val = determinantParity a.val) ∧
      Continuous (fun z : c.patch × stabilizedKernel a.val c.aux =>
        (c.move z.1.property z.2).val)) ∧
    (∀ (a b : Locus W Y) (c : Centre a.val) (d : Centre b.val),
      Continuous (fun z : ↥(c.patch ∩ d.patch) => c.scalarChange d z 1) ∧
      Continuous (fun z : ↥(c.patch ∩ d.patch) => c.integralChange d z 1) ∧
      ∀ z : ↥(c.patch ∩ d.patch), c.integralChange d z 1 =
        if c.scalarChange d z 1 > 0 then (1 : ℤ) else -1)

variable {a b e : Locus W Y}

/-- Specify the endpoint through continuous lifts into the actual integral total
space, not by an unconstrained equivalence of abstract rank one modules. -/
def Lifted (p : Path a b) (v : fredholmOrientation a.val) (w : fredholmOrientation b.val) : Prop :=
  letI := integralTopology W Y
  ∃ u : Interval → IntegralTotal W Y, Continuous u ∧ (∀ t, (u t).1 = p t) ∧
    u 0 = ⟨a, v⟩ ∧ u 1 = ⟨b, w⟩

def Carries (p : Path a b) (T : fredholmOrientation a.val ≃ₗ[ℤ] fredholmOrientation b.val) : Prop :=
  ∀ v w, Lifted p v w ↔ T v = w

theorem carries_unique {p : Path a b}
    {T U : fredholmOrientation a.val ≃ₗ[ℤ] fredholmOrientation b.val}
    (ht : Carries p T) (hu : Carries p U) : T = U := by
  apply LinearEquiv.ext
  intro v
  exact (ht v (U v)).mp ((hu v (U v)).mpr rfl)

def PathLifting : Prop :=
  ∀ {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace W] [CompleteSpace Y]
    {a b : Locus W Y} (p : Path a b),
    (∃ T, Carries p T) ∧ determinantParity a.val = determinantParity b.val ∧
    (letI := integralTopology W Y
     ∀ v : fredholmOrientation a.val, ∃! u : Interval → IntegralTotal W Y,
       Continuous u ∧ (∀ t, (u t).1 = p t) ∧ u 0 = ⟨a,v⟩)

section Transport
variable [CompleteSpace W] [CompleteSpace Y]

def pathTransport (h : PathLifting) (p : Path a b) :
    fredholmOrientation a.val ≃ₗ[ℤ] fredholmOrientation b.val :=
  Classical.choose (h p).1

theorem pathTransport_spec (h : PathLifting) (p : Path a b) :
    Carries p (pathTransport h p) := Classical.choose_spec (h p).1

theorem transport_constant (h : PathLifting) (a : Locus W Y) :
    pathTransport h (Path.refl a) = LinearEquiv.refl ℤ _ := by
  apply LinearEquiv.ext
  intro v
  apply (pathTransport_spec h (Path.refl a) v v).mp
  letI := integralTopology W Y
  exact ⟨fun _ => ⟨a, v⟩, continuous_const, fun _ => rfl, rfl, rfl⟩

end Transport

/-- The straight-line comparison in (C.13.10)–(C.13.11). -/
def straight (A B : W →L[ℝ] Y) (t : Interval) : W →L[ℝ] Y :=
  A + t.val • (B - A)

theorem straight_zero (A B : W →L[ℝ] Y) : straight A B 0 = A := by
  change A + (0 : ℝ) • (B - A) = A
  rw [zero_smul, add_zero]

theorem straight_one (A B : W →L[ℝ] Y) : straight A B 1 = B := by
  change A + (1 : ℝ) • (B - A) = B
  rw [one_smul, add_comm, sub_add_cancel]

theorem straight_continuous (A B : W →L[ℝ] Y) : Continuous (straight A B) :=
  continuous_const.add (continuous_subtype_val.smul continuous_const)

def CompactAnalysis : Prop :=
  ∀ {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace W] [CompleteSpace Y]
    (A B : W →L[ℝ] Y), fredholmCondition A → IsCompactOperator (B - A) →
      ∀ t : Interval, fredholmCondition (straight A B t)

def straightPath [CompleteSpace W] [CompleteSpace Y] (h : CompactAnalysis)
    (a b : Locus W Y) (k : IsCompactOperator (b.val - a.val)) : Path a b where
  toFun t := ⟨straight a.val b.val t, h a.val b.val a.property k t⟩
  continuous_toFun := (straight_continuous _ _).subtype_mk _
  source' := Subtype.ext (straight_zero _ _)
  target' := Subtype.ext (straight_one _ _)

def compactComparison [CompleteSpace W] [CompleteSpace Y] (h : PathLifting) (g : CompactAnalysis)
    (a b : Locus W Y) (k : IsCompactOperator (b.val - a.val)) :
    fredholmOrientation a.val ≃ₗ[ℤ] fredholmOrientation b.val :=
  pathTransport h (straightPath g a b k)

def TransportLaws (h : PathLifting) (g : CompactAnalysis) : Prop :=
  ∀ {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace W] [CompleteSpace Y]
    (a b : Locus W Y) (p : Path a b),
    (∀ (e : Locus W Y) (q : Path b e), pathTransport h (p.trans q) =
        (pathTransport h p).trans (pathTransport h q)) ∧
    (∀ q : Path a b, p.Homotopic q → pathTransport h p = pathTransport h q) ∧
    (∀ (z : Locus W Y) (c : Centre z.val) (_hp : ∀ t, p t ∈ c.patch)
       (ha : a ∈ c.patch) (hb : b ∈ c.patch),
        pathTransport h p = (c.integer ha a.property).trans (c.integer hb b.property).symm) ∧
    (∀ k : IsCompactOperator (b.val - a.val), (∀ t, IsCompactOperator ((p t).val - a.val)) →
      pathTransport h p = compactComparison h g a b k)

end FamilyDet

open FamilyDet

/-- Separate existence from use of the resulting uniquely characterized maps. -/
def DeterminantFamilyAnalysis : Prop :=
  IntervalAnalysis ∧ CorrectionAnalysis ∧ ChartAnalysis ∧
    ∃ (h : PathLifting) (g : CompactAnalysis), TransportLaws h g

theorem intervalStabilization_of_analysis (h : DeterminantFamilyAnalysis)
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace W] [CompleteSpace Y]
    (D : Interval → W →L[ℝ] Y) (hc : Continuous D) (hf : ∀ t, fredholmCondition (D t)) :
    ∃ (n : ℕ) (L : Aux n →ₗ[ℝ] Y), ∀ t, Function.Surjective (stabilizedValue (D t) L) := by
  obtain ⟨n,L,_,hs⟩ := (h.1 D hc hf).1 ⊤ (by rw [Submodule.top_coe]; exact dense_univ)
  exact ⟨n,L,hs⟩

/-- The prescribed right inverse 0 ⊕ Q need not be selected arbitrarily. -/
theorem intervalEndpoint_of_analysis (h : DeterminantFamilyAnalysis)
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace W] [CompleteSpace Y]
    (D : Interval → W →L[ℝ] Y) (hc : Continuous D) (hf : ∀ t, fredholmCondition (D t))
    {n : ℕ} (L : Aux n →ₗ[ℝ] Y)
    (hs : ∀ t, Function.Surjective (stabilizedValue (D t) L))
    (Q : Y →L[ℝ] W) (hQ : SplitBy (D 1) Q) :
    ∃ R : Interval → Y →L[ℝ] Aux n × W, Continuous R ∧
      R 1 = (ContinuousLinearMap.inr ℝ (Aux n) W).comp Q ∧
      ∀ t, SplitBy (augmented (D t) L) (R t) :=
  (h.1 D hc hf).2 n L hs _ (hQ.extend L)

end ImplicitAtlas.Full.EL
end
