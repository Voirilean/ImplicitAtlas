import ImplicitAtlas.Impl.Full.VA.VirtualCycleStatement.Projections

/-! Refutations of the conjuncts "coboundaries anticommute", "product orientation data" and
"product stratified atlas" of `VA.VirtualCycle`. -/

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Refute

open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.VA

/-! ### An atlas on the empty space with a one point thickening away from the zero set -/

def lab : GA.Labels.{0,0} Unit where
  Γ := fun _ => Unit
  group := fun _ => inferInstanceAs (Group Unit)
  finiteGroup := fun _ => inferInstanceAs (Fintype Unit)
  E := fun _ => ℝ
  normed := fun _ => inferInstanceAs (NormedAddCommGroup ℝ)
  normedSpace := fun _ => inferInstanceAs (NormedSpace ℝ ℝ)
  finiteDimensional := fun _ => inferInstanceAs (FiniteDimensional ℝ ℝ)
  ρ := fun _ => 1

abbrev Pt (I : Finset Unit) : Type := {_u : Unit // I ≠ ∅}

def ch : GA.Charts.{0,0,0} lab where
  space I := Pt I
  topology _ := inferInstance
  hausdorff _ := inferInstance
  act _ _ := id
  act_continuous _ _ := continuous_id
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  coord _ _ _ := (1 : ℝ)
  continuous_coord _ _ := continuous_const
  coord_act _ _ _ _ := rfl
  foot I J := {_x | J = I}
  foot_open I J _ := by
    by_cases h : J = I <;> simp [h]
  foot_act _ _ _ _ _ h := h
  reg _ := ∅
  reg_act _ _ _ h := h
  bd _ := ∅
  bd_closed _ := isClosed_empty
  bd_act _ _ _ h := h

instance (I : Finset Unit) : Subsingleton (ch.space I) := inferInstanceAs (Subsingleton (Pt I))
instance (I : Finset Unit) : DiscreteTopology (ch.space I) :=
  inferInstanceAs (DiscreteTopology (Pt I))
instance : IsEmpty (ch.space ∅) := ⟨fun y => y.2 rfl⟩
instance (I : Finset Unit) : Subsingleton (GA.Gamma lab I) :=
  inferInstanceAs (Subsingleton ((_ : ↥I) → Unit))

theorem extra_sub {I J : Finset Unit} {y : ch.space J} (hy : y ∈ GA.extraZero ch I J) :
    J ⊆ I := by
  intro a ha
  by_contra h
  exact one_ne_zero (α := ℝ) (hy ⟨a, ha⟩ h)

def tr : GA.Footprints ch where
  psi I J h y :=
    ⟨(⟨(), by
        have e : J = I := Finset.Subset.antisymm (extra_sub y.2) h
        have z : J ≠ ∅ := y.1.2
        rwa [e] at z⟩ : Pt I), Finset.Subset.antisymm (extra_sub y.2) h⟩
  cont _ _ _ := continuous_of_discreteTopology
  opn _ _ _ _ _ := isOpen_discrete _
  surj I J h x := by
    have e : J = I := x.2
    have z : I ≠ ∅ := x.1.2
    refine ⟨⟨(⟨(), by rw [e]; exact z⟩ : Pt J), fun a ha => ?_⟩,
      Subtype.ext (Subsingleton.elim (α := ch.space I) _ _)⟩
    exact absurd (show a.val ∈ I from e ▸ a.2) ha
  orbit _ J _ _ _ := by
    constructor
    · intro _
      exact ⟨1, Subsingleton.elim _ _, Subsingleton.elim (α := ch.space J) _ _⟩
    · intro _
      exact Subtype.ext (Subsingleton.elim (α := ch.space _) _ _)
  equivariant _ _ _ _ _ := Subsingleton.elim (α := ch.space _) _ _

theorem foot_iff (I J : Finset Unit) (y : ch.space J) (x : ch.space I) :
    GA.Foot tr I J y x ↔ J = I := by
  constructor
  · rintro ⟨h, z, _⟩
    exact Finset.Subset.antisymm (extra_sub z) h
  · intro e
    subst e
    exact ⟨Finset.Subset.refl _, fun a ha => absurd a.2 ha,
      Subsingleton.elim (α := ch.space _) _ _⟩

def atl : GA.Atlas Empty Unit 0 where
  lab := lab
  charts := ch
  transitions := tr
  base :=
    { toEquiv := Equiv.equivOfIsEmpty Empty (ch.space ∅)
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  compatible := by
    refine ⟨fun I x y => ?_, fun I J K hIJ hJK z x => ?_, fun _ _ _ _ _ _ _ => rfl,
      fun I => Set.eq_univ_of_forall fun _ => rfl, fun I J K hIJ hIK => ?_,
      fun I J K _ y x hf => ?_, fun _ _ _ _ _ => ?_⟩
    · exact ⟨fun _ => Subsingleton.elim _ _, fun _ => (foot_iff _ _ _ _).2 rfl⟩
    · rw [foot_iff]
      constructor
      · intro e
        have e1 : J = I := Finset.Subset.antisymm (by rw [← e]; exact hJK) hIJ
        have e2 : K = J := e.trans e1.symm
        have hz : K ≠ ∅ := z.2
        exact ⟨(⟨(), by rw [← e2]; exact hz⟩ : Pt J), (foot_iff _ _ _ _).2 e2,
          (foot_iff _ _ _ _).2 e1⟩
      · rintro ⟨y, h1, h2⟩
        rw [foot_iff] at h1 h2
        exact h1.trans h2
    · ext w
      show (J = I ∧ K = I) ↔ J ∪ K = I
      constructor
      · rintro ⟨h1, h2⟩
        rw [h1, h2, Finset.union_self]
      · intro e
        exact ⟨Finset.Subset.antisymm (by rw [← e]; exact Finset.subset_union_left) hIJ,
          Finset.Subset.antisymm (by rw [← e]; exact Finset.subset_union_right) hIK⟩
    · rw [foot_iff] at hf
      show (K = I) ↔ (K = J)
      rw [hf]
    · exact iff_of_false (Set.not_mem_empty _) (Set.not_mem_empty _)
  reg_open _ := isOpen_empty
  lifts _ _ _ _ _ _ hx := (Set.not_mem_empty _ hx).elim
  covering x := x.elim

/-! ### A stratified atlas carrying arbitrary orientation data -/

instance (I : Finset Unit) : IsEmpty (atl.Regular I) := ⟨fun y => Set.not_mem_empty _ y.2⟩

def zeroOrientation (Y : Type) [TopologicalSpace Y] [IsEmpty Y] : GA.OrientationSystem Y ℤ where
  openModule := HA.constantOpen (X := Y) (ModuleCat.of ℤ ℤ)
  sheaf := HA.openSheafCondition_constantOpen _
  rankOne x := isEmptyElim x

def SA (S : Type) [PartialOrder S] [Fintype S] (s₀ : S) (dim : S → ℤ)
    (O : StratumOrientationData S dim) : StratifiedAtlas Empty S Unit 0 where
  atlas := atl
  baseStrata :=
    { level := fun x => x.elim
      upper_open := fun _ => isOpen_discrete _
      boundary := ∅
      boundary_downward := fun _ _ _ h => h
      dim := dim }
  chartLevel _ _ := s₀
  chart_lsc _ s := by
    by_cases h : s ≤ s₀ <;> simp [h]
  chart_bd _ := rfl
  chart_inv _ _ _ := rfl
  agree := ⟨Set.ext fun x => x.elim, fun x => x.elim, fun _ _ _ _ _ => rfl⟩
  stratified_lifts _ _ _ _ _ _ hx := (Set.not_mem_empty _ hx).elim
  orientData := O
  normalCompat :=
    { regOrient := fun _ => zeroOrientation _
      stratumOrient := fun I s => by
        have : IsEmpty ↥(regClosedStratum atl (fun _ _ => s₀) I s) :=
          ⟨fun y => isEmptyElim y.1⟩
        exact zeroOrientation _
      boundaryIso := by
        intro I s t _ _ y
        exact isEmptyElim y.1
      footRegIso := by
        intro I J y
        exact isEmptyElim y
      footStratumIso := by
        intro I J s y
        exact isEmptyElim y.1
      normalIso := by
        intro I s y
        exact isEmptyElim y.1
      normalIso_sections := by
        intro I s K sec v _ x
        exact isEmptyElim x.1
      foot_compat := by
        intro I J s y
        exact isEmptyElim y.1
      diagram_611 := by
        intro I s t _ _ y
        exact isEmptyElim y.1 }

def line (n : ZMod 2) : GradedOrientationLine where
  carrier := ℤ
  addCommGroup := inferInstanceAs (AddCommGroup ℤ)
  parity := n
  rankOne := ⟨LinearEquiv.refl ℤ ℤ⟩

/-! ### Product orientation data do not exist in general -/

def dimA : Fin 2 → ℤ := ![0, 2]
def dimB : Fin 2 → ℤ := ![1, 0]

theorem noA (s t : Fin 2) (hst : s ≤ t) : ¬ dimA t = dimA s + 1 := by
  fin_cases s <;> fin_cases t <;> simp [dimA] at hst ⊢

theorem noB (s t : Fin 2) (hst : s ≤ t) : ¬ dimB t = dimB s + 1 := by
  fin_cases s <;> fin_cases t <;> simp [dimB] at hst ⊢

def flat (dim : Fin 2 → ℤ) (h : ∀ s t : Fin 2, s ≤ t → ¬ dim t = dim s + 1) :
    StratumOrientationData (Fin 2) dim where
  line _ := line 0
  coboundary s t hst hd := (h s t hst hd).elim
  coboundary_odd s t hst hd := (h s t hst hd).elim

theorem not_productOrientation :
    ¬ ProductOrientationStatement (flat dimA noA) (flat dimB noB) := by
  rintro ⟨cob, hpar, -⟩
  have h := hpar (p := (0, 0)) (q := (1, 1)) (Prod.le_def.2 ⟨by decide, by decide⟩)
    (by simp [dimA, dimB])
  change (0 : ZMod 2) + 0 = 0 + 0 + 1 at h
  exact absurd h (by decide)

theorem not_productStratifiedAtlas :
    ¬ ProductStratifiedAtlasStatement (SA (Fin 2) 0 dimA (flat dimA noA))
      (SA (Fin 2) 0 dimB (flat dimB noB)) := by
  rintro ⟨SP, _, _, h, _⟩
  exact not_productOrientation h

/-! ### The coboundaries need not anticommute -/

def dimD : Fin 2 × Fin 2 → ℤ := fun s => (s.1.val : ℤ) + (s.2.val : ℤ)

def orient : StratumOrientationData (Fin 2 × Fin 2) dimD where
  line s := line (dimD s : ZMod 2)
  coboundary _ _ _ _ := LinearEquiv.refl ℤ _
  coboundary_odd s t _ h := by
    show ((dimD t : ℤ) : ZMod 2) = (dimD s : ZMod 2) + 1
    rw [h]
    push_cast
    ring

theorem not_anticommute :
    ¬ CoboundaryAnticommute (SA (Fin 2 × Fin 2) (0, 0) dimD orient) := by
  intro h
  have h2 := h (0, 0) (1, 1) (by show dimD (1, 1) = dimD (0, 0) + 2; simp [dimD])
    ⟨{()}, (⟨(), Finset.singleton_ne_empty _⟩ : Pt {()}), le_rfl⟩ (1 : ℤ)
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, SA, orient, dimD, Prod.le_def] at h2
  change (1 : ℤ) + 1 = 0 at h2
  omega

theorem not_virtualCycle_anticommute : ¬ VirtualCycle := fun H =>
  not_anticommute (H.coboundaryAnticommute _)

theorem not_virtualCycle_orientation : ¬ VirtualCycle := fun H =>
  not_productOrientation (H.productOrientation _ _)

theorem not_virtualCycle_product : ¬ VirtualCycle := fun H =>
  not_productStratifiedAtlas (H.productStratifiedAtlas _ _)

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Refute
end

#print axioms ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Refute.not_virtualCycle_anticommute
#print axioms ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Refute.not_virtualCycle_orientation
#print axioms ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Refute.not_virtualCycle_product
