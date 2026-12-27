import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Metrizable
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Euler.Basic

/-!
Pardon §5.3, Definition 5.3.2: existence and uniqueness of the Thom class over a metrizable base.
The total space is metrizable, the charts `E|_U` of all local trivializations cover it, the local
classes agree on overlaps by injectivity along the chart, and the sheaf property of the lowest
relative Čech group glues them.
-/

noncomputable section
open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

section

variable (R : Type) [CommRing R] (r : ℕ)
variable {B : Type} [TopologicalSpace B] {E : B → Type} [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]

/-- A local trivialization together with an open set of its base. -/
structure Chart (B : Type) [TopologicalSpace B] (E : B → Type) (r : ℕ)
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle (VFC.Rn r) E] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [VectorBundle ℝ (VFC.Rn r) E] where
  e : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B)
  mem : MemTrivializationAtlas e
  U : Opens B
  hU : (U : Set B) ⊆ e.baseSet

/-- Pulling back along the chart after restricting to `E|_U` is pulling back along the chart into
the total space. -/
theorem chartPull_restrict
    (e : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e] (U : Opens B) (hU : (U : Set B) ⊆ e.baseSet)
    (τ : ThomGroup R r E) :
    chartPull R r (E := E) e U hU
        (orientedRestrict R r (E := E) (bundleProj r) (zeroComplement r) r
          (bundleOpen r (E := E) U) τ) =
      relPull (trivialChart r e U hU) (trivialChart_maps r e U hU)
        (trivializationCoeff R r e (bundleProj r) (trivialChart r e U hU)
          (fun y => hU y.1.2)) r τ :=
  Euler.relPull_relPull (opensVal (bundleOpen r (E := E) U))
    (A := preOpen (opensVal (bundleOpen r (E := E) U)) (zeroComplement r))
    (A' := zeroComplement r) (fun _ h => h)
    (orientationPull R r (bundleProj r) (opensVal (bundleOpen r (E := E) U)))
    (chartIn r e U hU) (A0 := chartPunctured r U)
    (fun y hy => trivialChart_maps r e U hU y hy)
    (trivializationCoeff R r e ((bundleProj r).comp (opensVal (bundleOpen r (E := E) U)))
      (chartIn r e U hU) (fun y => hU y.1.2))
    (trivialChart_maps r e U hU)
    (trivializationCoeff R r e (bundleProj r) (trivialChart r e U hU) (fun y => hU y.1.2))
    (fun _ _ => rfl) τ

/-- Restriction from an open set to itself is the identity. -/
theorem orientedRes_self {Y : Type} [TopologicalSpace Y] (g : C(Y, B)) (A : Opens Y) (p : ℕ)
    (W : Opens Y) (h : W ≤ W) (x : OrientedH R r (E := E) g A p W) :
    orientedRes R r (E := E) g A p h x = x :=
  Sheaf.Assembly.relPull_id_eq _ (resCoeff R r (E := E) g h) rfl p x

end

theorem proved : ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] (r : ℕ) (E : B → Type)
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [MetrizableSpace B], ThomClassStatement R r E := by
  intro R _ B _ r E _ _ _ _ _ _ _
  haveI : MetrizableSpace (TotalSpace (VFC.Rn r) E) :=
    metrizableSpace_totalSpace (VFC.Rn r) B E
  have loc : ∀ κ : Chart B E r, _ := fun κ =>
    haveI := κ.mem
    Local.proved R B r E κ.e κ.U κ.hU
  choose σ hσ using fun κ => (loc κ).2.2
  have inj : ∀ κ : Chart B E r,
      haveI := κ.mem
      Function.Injective (chartPull R r (E := E) κ.e κ.U κ.hU) := fun κ => (loc κ).2.1
  -- the class of each chart restricts to the tautological class
  have self : ∀ κ : Chart B E r,
      haveI := κ.mem
      chartPull R r (E := E) κ.e κ.U κ.hU (σ κ) = chartTautological R r κ.U := by
    intro κ
    haveI := κ.mem
    have h := hσ κ κ.e κ.U κ.hU le_rfl
    rwa [orientedRes_self] at h
  have cover : ∀ y : TotalSpace (VFC.Rn r) E, ∃ κ : Chart B E r,
      y ∈ bundleOpen r (E := E) κ.U := fun y =>
    ⟨⟨trivializationAt (VFC.Rn r) E y.proj, inferInstance,
      ⟨(trivializationAt (VFC.Rn r) E y.proj).baseSet,
        (trivializationAt (VFC.Rn r) E y.proj).open_baseSet⟩, Set.Subset.rfl⟩,
      FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E y.proj⟩
  have compat : ∀ i j : Chart B E r,
      orientedRes R r (E := E) (bundleProj r) (zeroComplement r) r
          (inf_le_left : bundleOpen r (E := E) i.U ⊓ bundleOpen r (E := E) j.U ≤
            bundleOpen r (E := E) i.U) (σ i) =
        orientedRes R r (E := E) (bundleProj r) (zeroComplement r) r
          (inf_le_right : bundleOpen r (E := E) i.U ⊓ bundleOpen r (E := E) j.U ≤
            bundleOpen r (E := E) j.U) (σ j) := by
    intro i j
    haveI := i.mem
    have hW : ((i.U ⊓ j.U : Opens B) : Set B) ⊆ i.e.baseSet := fun x hx => i.hU hx.1
    refine inj ⟨i.e, i.mem, i.U ⊓ j.U, hW⟩ ?_
    exact (hσ i i.e (i.U ⊓ j.U) hW inf_le_left).trans
      (hσ j i.e (i.U ⊓ j.U) hW inf_le_right).symm
  obtain ⟨τ, hτ, huniq⟩ := Sheaf.proved R B r E (TotalSpace (VFC.Rn r) E) (bundleProj r)
    (zeroComplement r) r (Chart B E r) (fun κ => bundleOpen r (E := E) κ.U) cover
    (fun W κ hW q hq => by
      haveI := κ.mem
      exact (loc κ).1 W hW q hq) σ compat
  refine ⟨τ, ?_, fun τ' hτ' => huniq τ' fun κ => ?_⟩
  · intro e _ U hU
    let κ : Chart B E r := ⟨e, inferInstance, U, hU⟩
    rw [← chartPull_restrict]
    have h1 := hτ κ
    change chartPull R r (E := E) e U hU (orientedRestrict R r (E := E) (bundleProj r)
      (zeroComplement r) r (bundleOpen r (E := E) U) τ) = chartTautological R r U
    rw [show orientedRestrict R r (E := E) (bundleProj r) (zeroComplement r) r
      (bundleOpen r (E := E) U) τ = σ κ from h1]
    exact self κ
  · haveI := κ.mem
    refine inj κ ?_
    rw [self κ, chartPull_restrict]
    exact hτ' κ.e κ.U κ.hU

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass
