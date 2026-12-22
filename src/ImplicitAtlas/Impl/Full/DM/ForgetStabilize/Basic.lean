import ImplicitAtlas.Specs.Full.DM.UniversalChart

/-! Pardon §§9.1–2. The original labels are never permuted. -/
noncomputable section
namespace ImplicitAtlas.Full.DM
open GW

variable {g n r : ℕ} {C D : Type}

/-- Left relabelling of the auxiliary points, by precomposition with the inverse. -/
def reorderAux (l : Fin n ⊕ Fin r → C) (σ : Equiv.Perm (Fin r)) : Fin n ⊕ Fin r → C :=
  Sum.elim (fun i => l (.inl i)) (fun j => l (.inr (σ.symm j)))

def retained (l : Fin n ⊕ Fin r → C) (p : C → D) : Fin n → D :=
  fun i => p (l (.inl i))

theorem reorderAux_one (l : Fin n ⊕ Fin r → C) : reorderAux l 1 = l := by
  funext i
  cases i <;> rfl

theorem reorderAux_mul (l : Fin n ⊕ Fin r → C) (σ τ : Equiv.Perm (Fin r)) :
    reorderAux l (σ * τ) = reorderAux (reorderAux l τ) σ := by
  funext i
  cases i <;> rfl

/-- The same left action on GW02's single ordered list of length n+r. -/
def auxIndex (n : ℕ) (σ : Equiv.Perm (Fin r)) : Equiv.Perm (Fin (n+r)) :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (Equiv.refl (Fin n)) σ.symm).trans finSumFinEquiv)

@[simp] theorem auxIndex_apply (σ : Equiv.Perm (Fin r)) (z : Fin n ⊕ Fin r) :
    auxIndex n σ (finSumFinEquiv z) =
      finSumFinEquiv (Equiv.sumCongr (Equiv.refl (Fin n)) σ.symm z) := by
  simp [auxIndex]

def reindex (A : MarkedCurve g (n+r)) (σ : Equiv.Perm (Fin r)) :
    MarkedCurve g (n+r) where
  curve := A.curve
  mark := A.mark ∘ auxIndex n σ
  legal := ⟨A.legal.1.comp (auxIndex n σ).injective, fun _ => A.legal.2 _⟩
  genus_eq := A.genus_eq

theorem reindex_marks (A : MarkedCurve g (n+r)) (σ : Equiv.Perm (Fin r)) :
    (reindex A σ).mark ∘ finSumFinEquiv =
      reorderAux (n := n) (r := r) (A.mark ∘ finSumFinEquiv) σ := by
  funext i
  change A.mark (auxIndex n σ (finSumFinEquiv i)) = _
  rw [auxIndex_apply]
  cases i <;> rfl

theorem reindex_one (A : MarkedCurve g (n+r)) :
    reindex (n := n) A (1 : Equiv.Perm (Fin r)) = A := by
  have h : auxIndex n (1 : Equiv.Perm (Fin r)) = Equiv.refl _ := by
    ext i
    obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := r)).surjective i
    rw [auxIndex_apply]
    cases z <;> rfl
  unfold reindex
  simp only [h]
  rfl

theorem reindex_mul (A : MarkedCurve g (n+r)) (σ τ : Equiv.Perm (Fin r)) :
    reindex A (σ * τ) = reindex (reindex A τ) σ := by
  have h : auxIndex n (σ * τ) = (auxIndex n σ).trans (auxIndex n τ) := by
    ext i
    obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := r)).surjective i
    rw [auxIndex_apply, Equiv.trans_apply, auxIndex_apply, auxIndex_apply]
    cases z <;> rfl
  unfold reindex
  simp only [h]
  rfl

def reindexIso {A B : MarkedCurve g (n+r)} (σ : Equiv.Perm (Fin r))
    (e : MarkedCurve.Iso A B) : MarkedCurve.Iso (reindex A σ) (reindex B σ) where
  lift := e.lift
  hom := e.hom
  hom_ν := e.hom_ν
  hom_mark i := e.hom_mark (auxIndex n σ i)

theorem stable_reindex (A : MarkedCurve g (n+r)) (σ : Equiv.Perm (Fin r))
    (h : IsStable (markedRelation g (n+r)) A) :
    IsStable (markedRelation g (n+r)) (reindex A σ) := by
  let f : automorphismGroup (markedRelation g (n+r)) (reindex A σ) →
      automorphismGroup (markedRelation g (n+r)) A := fun e => by
    let u := (iso_mem_iff.mp e.property.1).choose
    have hu : u.hom = e.val := (iso_mem_iff.mp e.property.1).choose_spec
    have hm : ∀ i, e.val (A.mark i) = A.mark i := by
      intro i
      obtain ⟨j, rfl⟩ := (auxIndex n σ).surjective i
      exact e.property.2 j
    exact ⟨e.val, ⟨⟨⟨u.lift, e.val, by intro a; exact (congrArg (fun f : Equiv.Perm A.curve.C => f (A.curve.ν a)) hu).symm.trans (u.hom_ν a), hm⟩, rfl⟩, hm⟩⟩
  letI : Finite (automorphismGroup (markedRelation g (n+r)) A) := h
  exact Finite.of_injective f (fun a b hab => Subtype.ext (congrArg (fun w : automorphismGroup (markedRelation g (n+r)) A => w.val) hab))

abbrev StableMarked (g n : ℕ) := stableCurves (markedRelation g n)

def reindexStable (A : StableMarked g (n+r)) (σ : Equiv.Perm (Fin r)) :
    StableMarked g (n+r) := ⟨reindex A.val σ, stable_reindex A.val σ A.property⟩

abbrev StableClasses (g n : ℕ) := DMcoarseSpace (markedRelation g n)

def reorderClass (σ : Equiv.Perm (Fin r)) :
    StableClasses g (n+r) → StableClasses g (n+r) :=
  Quotient.lift (fun A : StableMarked g (n+r) =>
    DMcoarsePoint (markedRelation g (n+r)) (reindexStable A σ)) (by
      intro A B h
      apply (DMcoarsePoint_eq _ _ _).2
      obtain ⟨e⟩ := markedIso_iff_nonemptyIso.mp (show
          MarkedIso (markedRelation g (n+r)) A.val B.val from h)
      exact markedIso_iff_nonemptyIso.mpr ⟨reindexIso σ e⟩)

/-- Def. 9.2.1(iv), on isomorphism classes, leaving the actual chart fibres intact. -/
def auxAction (g n r : ℕ) : MulAction (Equiv.Perm (Fin r)) (StableClasses g (n+r)) where
  smul σ := reorderClass σ
  one_smul := by
    intro x
    induction x using Quotient.inductionOn with
    | _ A =>
      exact congrArg (DMcoarsePoint (markedRelation g (n+r)))
        (show reindexStable A (1 : Equiv.Perm (Fin r)) = A from
          Subtype.ext (reindex_one A.val))
  mul_smul := by
    intro σ τ x
    induction x using Quotient.inductionOn with
    | _ A =>
      exact congrArg (DMcoarsePoint (markedRelation g (n+r)))
        (show reindexStable A (σ * τ) = reindexStable (reindexStable A τ) σ from
          Subtype.ext (reindex_mul A.val σ τ))

def AuxiliaryQuotient (g n r : ℕ) : Type 1 :=
  letI := auxAction g n r
  Quotient (MulAction.orbitRel (Equiv.Perm (Fin r)) (StableClasses g (n+r)))

def auxiliaryClass (A : StableMarked g (n+r)) : AuxiliaryQuotient g n r :=
  letI := auxAction g n r
  Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin r)) (StableClasses g (n+r)))
    (DMcoarsePoint _ A)

theorem auxiliaryClass_reindex (A : StableMarked g (n+r)) (σ : Equiv.Perm (Fin r)) :
    auxiliaryClass (reindexStable A σ) = auxiliaryClass (r := r) A := by
  letI := auxAction g n r
  apply Quotient.sound
  exact ⟨σ, rfl⟩

/-- Simply drop labels. No stability condition is put on this domain. -/
def dropAux (A : MarkedCurve g (n+r)) : MarkedCurve g n where
  curve := A.curve
  mark := A.mark ∘ Fin.castAdd r
  legal := ⟨A.legal.1.comp (Fin.castAdd_injective n r), fun _ => A.legal.2 _⟩
  genus_eq := A.genus_eq

theorem dropAux_reindex (A : MarkedCurve g (n+r)) (σ : Equiv.Perm (Fin r)) :
    dropAux (n := n) (reindex A σ) = dropAux A := by
  have hh : (reindex A σ).mark ∘ Fin.castAdd r = A.mark ∘ Fin.castAdd r := by
    funext i
    exact congrFun (reindex_marks A σ) (Sum.inl i)
  unfold dropAux
  simp only [hh]
  rfl

end ImplicitAtlas.Full.DM
