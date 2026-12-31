import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Coordinate

noncomputable section
open scoped Manifold ContDiff ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibresSpaces ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open Set Topology Filter MeasureTheory AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 200000

variable {ι : Type} [Fintype ι] {U V : Set PlaneCoord} {k : ℕ} {f : Raw ι} {J : Jets ι}

/-- The two slots in the Hilbert sum, mode and weighted jet. -/
def pairSlot (A B : Type) : Bool → Type
  | false => A
  | true => B

section Pair
variable {A B : Type} [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedSpace ℝ A] [NormedSpace ℝ B]

instance pairGroup : ∀ b : Bool, NormedAddCommGroup (pairSlot A B b)
  | false => ‹NormedAddCommGroup A›
  | true => ‹NormedAddCommGroup B›

instance pairSpace : ∀ b : Bool, NormedSpace ℝ (pairSlot A B b)
  | false => ‹NormedSpace ℝ A›
  | true => ‹NormedSpace ℝ B›

instance pairComplete [CompleteSpace A] [CompleteSpace B] :
    ∀ b : Bool, CompleteSpace (pairSlot A B b)
  | false => ‹CompleteSpace A›
  | true => ‹CompleteSpace B›

abbrev PairH (A B : Type) := PiLp 2 (pairSlot A B)

def packPair (a : A) (b : B) : PairH A B :=
  (WithLp.equiv 2 _).symm (fun t => match t with
    | false => a
    | true => b)

def projectPair (A B : Type) [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedSpace ℝ A] [NormedSpace ℝ B] (t : Bool) : PairH A B →L[ℝ] pairSlot A B t :=
  LinearMap.mkContinuous
    { toFun := fun v => v t
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun v => by rw [one_mul]; exact projectionBound v t)

lemma pairSq (v : PairH A B) : ‖v‖ ^ 2 = ‖(v false : A)‖ ^ 2 + ‖(v true : B)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_bool, add_comm]

def pairStructure (A B : Type) [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedSpace ℝ A] [NormedSpace ℝ B] : NormedSpace ℝ (PairH A B) := inferInstance

def pairCompleteSpace (A B : Type) [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedSpace ℝ A] [NormedSpace ℝ B] [CompleteSpace A] [CompleteSpace B] :
    CompleteSpace (PairH A B) := by
  haveI : ∀ t : Bool, CompleteSpace (pairSlot A B t) := pairComplete
  first
  | exact inferInstance
  | apply Metric.complete_of_cauchySeq_tendsto
    intro u hu
    have he : ∀ t : Bool, ∃ z : pairSlot A B t, Tendsto (fun n => u n t) atTop (𝓝 z) := by
      intro t
      exact cauchySeq_tendsto_of_complete ((projectPair A B t).lipschitz.cauchySeq_comp hu)
    choose g hg using he
    exact ⟨_,((PiLp.continuous_equiv_symm 2 (pairSlot A B)).tendsto g).comp
      (tendsto_pi_nhds.mpr hg)⟩

def firstPair (A B : Type) [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedSpace ℝ A] [NormedSpace ℝ B] : PairH A B →L[ℝ] A := projectPair A B false

def secondPair (A B : Type) [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedSpace ℝ A] [NormedSpace ℝ B] : PairH A B →L[ℝ] B := projectPair A B true

end Pair

def modeMap (A : Submodule ℝ (EuclideanSpace ℝ ι)) :
    A →L[ℝ] (ι → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun a i => a.val i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun v => by
      rw [one_mul]
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr (fun i => projectionBound v.val i))

lemma modeSq (A : Submodule ℝ (EuclideanSpace ℝ ι)) (a : A) :
    ‖a‖ ^ 2 = frameNormSq (modeMap A a) := by
  change ‖a.val‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2,frameNormSq]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs,sq_abs]; rfl

lemma modeInj (A : Submodule ℝ (EuclideanSpace ℝ ι)) :
    Function.Injective (modeMap A) :=
  fun _ _ h => Subtype.ext (PiLp.ext (fun i => congrFun h i))

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
