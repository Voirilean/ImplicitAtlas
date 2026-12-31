import ImplicitAtlas.Impl.Full.HF.StableTrajectories.Gromov
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.AddMark

/-!
# Changing the presentation and the auxiliary marks of a Floer domain

Two presentations of the same nodal domain differ by a marked biholomorphism, so auxiliary marks
may be moved from one to the other without changing any universal point. On a fixed presentation
one smooth unmarked point may be added, and the added marks may be reordered. Adding marks and
reordering preserve rigidity.
-/

set_option linter.all false

noncomputable section

open scoped Classical Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SmoothPoint

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Marks

/-! ### Curves with added marks -/

/-- An isomorphism of curves extends to the curves with transported added marks. -/
def addMarksIso {g n r : ℕ} {Γ Γ' : MarkedCurve g n} (e : MarkedCurve.Iso Γ Γ')
    (y : Fin r → Γ.curve.C) (y' : Fin r → Γ'.curve.C) (h : ∀ j, e.hom (y j) = y' j)
    (hy : legalMarks Γ.curve.ν (Sum.elim Γ.mark y ∘ finSumFinEquiv.symm))
    (hy' : legalMarks Γ'.curve.ν (Sum.elim Γ'.mark y' ∘ finSumFinEquiv.symm)) :
    MarkedCurve.Iso (addMarks Γ r y hy) (addMarks Γ' r y' hy') where
  lift := e.lift
  hom := e.hom
  hom_ν := e.hom_ν
  hom_mark i := by
    obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := r)).surjective i
    change e.hom (Sum.elim Γ.mark y (finSumFinEquiv.symm (finSumFinEquiv z))) =
      Sum.elim Γ'.mark y' (finSumFinEquiv.symm (finSumFinEquiv z))
    rw [Equiv.symm_apply_apply]
    cases z with
    | inl a => exact e.hom_mark a
    | inr b => exact h b

/-- Enlarging the set of added marks preserves triviality of the automorphism group. -/
theorem rigid_addMarks_mono {g n r s : ℕ} (Γ : MarkedCurve g n)
    (y : Fin r → Γ.curve.C) (y' : Fin s → Γ.curve.C)
    (hy : legalMarks Γ.curve.ν (Sum.elim Γ.mark y ∘ finSumFinEquiv.symm))
    (hy' : legalMarks Γ.curve.ν (Sum.elim Γ.mark y' ∘ finSumFinEquiv.symm))
    (hsub : ∀ j, ∃ j', y' j' = y j)
    (h : Subsingleton (automorphismGroup (markedRelation g (n+r)) (addMarks Γ r y hy))) :
    Subsingleton (automorphismGroup (markedRelation g (n+s)) (addMarks Γ s y' hy')) := by
  have key : ∀ σ : automorphismGroup (markedRelation g (n+s)) (addMarks Γ s y' hy'),
      ∃ τ : automorphismGroup (markedRelation g (n+r)) (addMarks Γ r y hy),
        (τ.val : Equiv.Perm Γ.curve.C) = σ.val := by
    intro σ
    obtain ⟨φ, hφ⟩ := iso_mem_iff.mp σ.property.1
    let f : Equiv.Perm Γ.curve.C := σ.val
    have hfix : ∀ i, f ((addMarks Γ s y' hy').mark i) = (addMarks Γ s y' hy').mark i :=
      σ.property.2
    have hold : ∀ i : Fin n, f (Γ.mark i) = Γ.mark i := fun i => by
      have h1 := hfix (finSumFinEquiv (Sum.inl i))
      rw [addMarks_old] at h1
      exact h1
    have hnew : ∀ j : Fin r, f (y j) = y j := fun j => by
      obtain ⟨j', hj'⟩ := hsub j
      have h1 := hfix (finSumFinEquiv (Sum.inr j'))
      rw [addMarks_new] at h1
      rw [← hj']
      exact h1
    have hm : ∀ i, f ((addMarks Γ r y hy).mark i) = (addMarks Γ r y hy).mark i := by
      intro i
      obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := r)).surjective i
      cases z with
      | inl a =>
        rw [addMarks_old]
        exact hold a
      | inr b =>
        rw [addMarks_new]
        exact hnew b
    have hν : ∀ a, f (Γ.curve.ν a) = Γ.curve.ν (φ.lift a) := fun a => by
      have h1 := φ.hom_ν a
      rw [hφ] at h1
      exact h1
    exact ⟨⟨f, ⟨⟨⟨φ.lift, f, hν, hm⟩, rfl⟩, hm⟩⟩, rfl⟩
  refine ⟨fun σ₁ σ₂ => ?_⟩
  obtain ⟨τ₁, h1⟩ := key σ₁
  obtain ⟨τ₂, h2⟩ := key σ₂
  exact Subtype.ext (h1.symm.trans ((congrArg Subtype.val (Subsingleton.elim τ₁ τ₂)).trans h2))

/-- Appending one mark by `Fin.snoc` is `addMark`. -/
theorem addMarks_snoc {g n r : ℕ} {Γ : MarkedCurve g n} {y : Fin r → Γ.curve.C}
    {hy : legalMarks Γ.curve.ν (Sum.elim Γ.mark y ∘ finSumFinEquiv.symm)}
    (hs : IsStable (markedRelation g (n + r)) (addMarks Γ r y hy))
    (z : Γ.curve.C) (hz : z ∉ Γ.curve.nodes) (hzm : z ∉ Set.range (addMarks Γ r y hy).mark) :
    Sum.elim Γ.mark (Fin.snoc (α := fun _ => Γ.curve.C) y z) ∘ finSumFinEquiv.symm =
      (addMark ⟨addMarks Γ r y hy, hs⟩ z hz hzm).mark := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    change Sum.elim Γ.mark (Fin.snoc (α := fun _ => Γ.curve.C) y z)
        (finSumFinEquiv.symm (Fin.last (n + r))) =
      Fin.snoc (α := fun _ => Γ.curve.C) (addMarks Γ r y hy).mark z (Fin.last (n + r))
    rw [Fin.snoc_last]
    have hlast : Fin.last (n + r) = Fin.natAdd n (Fin.last r) := by
      ext; simp [Fin.last, Fin.natAdd]
    rw [hlast, finSumFinEquiv_symm_apply_natAdd]
    simp [Fin.snoc_last]
  | cast j =>
    change Sum.elim Γ.mark (Fin.snoc (α := fun _ => Γ.curve.C) y z)
        (finSumFinEquiv.symm j.castSucc) =
      Fin.snoc (α := fun _ => Γ.curve.C) (addMarks Γ r y hy).mark z j.castSucc
    rw [Fin.snoc_castSucc]
    obtain ⟨w, rfl⟩ := (finSumFinEquiv (m := n) (n := r)).surjective j
    cases w with
    | inl a =>
      have hcast : (finSumFinEquiv (Sum.inl a : Fin n ⊕ Fin r)).castSucc =
          Fin.castAdd (r + 1) a := by ext; simp
      rw [hcast, finSumFinEquiv_symm_apply_castAdd]
      simp [addMarks]
    | inr b =>
      have hcast : (finSumFinEquiv (Sum.inr b : Fin n ⊕ Fin r)).castSucc =
          Fin.natAdd n b.castSucc := by ext; simp
      rw [hcast, finSumFinEquiv_symm_apply_natAdd]
      simp [addMarks, Fin.snoc_castSucc]

/-- Injective families with the same range differ by a permutation of the index. -/
theorem exists_perm_of_range_eq {α : Type} {r s : ℕ} {y : Fin r → α} {z : Fin s → α}
    (hy : Function.Injective y) (hz : Function.Injective z) (h : Set.range y = Set.range z) :
    ∃ hrs : r = s, ∃ σ : Equiv.Perm (Fin r), ∀ i, z (Fin.cast hrs i) = y (σ.symm i) := by
  let e : Fin r ≃ Fin s := (Equiv.ofInjective y hy).trans
    ((Equiv.setCongr h).trans (Equiv.ofInjective z hz).symm)
  have he : ∀ i, z (e i) = y i := fun i => by
    have h1 := Equiv.apply_ofInjective_symm hz ((Equiv.setCongr h) ((Equiv.ofInjective y hy) i))
    exact h1
  have hrs : r = s := by simpa using Fintype.card_congr e
  subst hrs
  refine ⟨rfl, e, fun i => ?_⟩
  have h1 := he (e.symm i)
  rw [Equiv.apply_symm_apply] at h1
  exact h1

/-- The universal point only depends on the stable curve and the point. -/
theorem intoUniversal_congr {g n : ℕ} {A B : StableMarked g n} (h : A = B)
    (w : A.val.curve.C) (w' : B.val.curve.C) (hw : HEq w w') :
    intoUniversal A w = intoUniversal B w' := by
  subst h
  rw [eq_of_heq hw]

/-! ### Changing the presentation -/

variable {k r : ℕ} {T : AN.FloerCylinderTree k}

theorem presentation_lift_smooth (P1 P2 : FloerCurvePresentation T) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => P2.normal.symm (P1.normal x)) := by
  intro x
  have hopen : IsOpen {y : P1.marked.curve.N | (P1.normal y).1 = (P1.normal x).1} :=
    (isOpen_discrete {(P1.normal x).1}).preimage (continuous_fst.comp P1.normal.continuous)
  have h1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun y => P2.normal.symm ((P1.normal x).1, (P1.normal y).2))
      {y | (P1.normal y).1 = (P1.normal x).1} :=
    (P2.inverseHolomorphic (P1.normal x).1).comp_contMDiffOn
      (P1.forwardHolomorphic (P1.normal x).1)
  have h2 := h1.contMDiffAt (hopen.mem_nhds rfl)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds
    (show x ∈ {y : P1.marked.curve.N | (P1.normal y).1 = (P1.normal x).1} from rfl)] with y hy
  exact congrArg P2.normal.symm (Prod.ext hy rfl)

/-- The marked biholomorphism between two presentations of the same domain. -/
def presentationIso (P1 P2 : FloerCurvePresentation T) :
    MarkedCurve.Iso P1.marked P2.marked where
  lift :=
    { toEquiv := (P1.normal.trans P2.normal.symm).toEquiv
      contMDiff_toFun := presentation_lift_smooth P1 P2
      contMDiff_invFun := presentation_lift_smooth P2 P1 }
  hom := (P1.curve.trans P2.curve.symm).toEquiv
  hom_ν x := by
    change P2.curve.symm (P1.curve (P1.marked.curve.ν x)) =
      P2.marked.curve.ν (P2.normal.symm (P1.normal x))
    apply P2.curve.injective
    rw [P2.curve.apply_symm_apply, P1.commute, P2.commute, P2.normal.apply_symm_apply]
  hom_mark i := by
    change P2.curve.symm (P1.curve (P1.marked.mark i)) = P2.marked.mark i
    apply P2.curve.injective
    rw [P2.curve.apply_symm_apply]
    fin_cases i
    · exact P1.minus.trans P2.minus.symm
    · exact P1.plus.trans P2.plus.symm

theorem presentationIso_point (P1 P2 : FloerCurvePresentation T) (p : T.Curve) :
    (presentationIso P1 P2).hom (P1.curve.symm p) = P2.curve.symm p := by
  change P2.curve.symm (P1.curve (P1.curve.symm p)) = P2.curve.symm p
  rw [P1.curve.apply_symm_apply]

theorem injective_marks (L : FloerAuxMarks T r) : Function.Injective L.y := by
  intro a b h
  have h1 : finSumFinEquiv (Sum.inr a : Fin 2 ⊕ Fin r) = finSumFinEquiv (Sum.inr b) := by
    apply L.legal.1
    change Sum.elim _ L.y (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr a))) =
      Sum.elim _ L.y (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr b)))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact h
  exact Sum.inr.inj (finSumFinEquiv.injective h1)

theorem marks_not_node (L : FloerAuxMarks T r) (j : Fin r) :
    L.y j ∉ L.presentation.marked.curve.nodes := by
  have h := L.markedCurve.val.mark_not_mem_nodes (finSumFinEquiv (Sum.inr j))
  have he : L.markedCurve.val.mark (finSumFinEquiv (Sum.inr j)) = L.y j :=
    addMarks_new _ _ _ _ j
  rw [he] at h
  exact h

theorem marks_ne_end (L : FloerAuxMarks T r) (j : Fin r) (i : Fin 2) :
    L.y j ≠ L.presentation.marked.mark i := by
  intro h
  have h1 : finSumFinEquiv (Sum.inr j : Fin 2 ⊕ Fin r) = finSumFinEquiv (Sum.inl i) := by
    apply L.legal.1
    change Sum.elim _ L.y (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) =
      Sum.elim L.presentation.marked.mark L.y (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact h
  exact Sum.inr_ne_inl (finSumFinEquiv.injective h1)

theorem ext_marks {L K : FloerAuxMarks T r} (hp : L.presentation = K.presentation)
    (hy : HEq L.y K.y) : L = K := by
  obtain ⟨_, P, y, _, _⟩ := L
  obtain ⟨_, Q, z, _, _⟩ := K
  dsimp only at hp hy
  subst hp
  cases eq_of_heq hy
  rfl

/-! ### Transport to another presentation -/

theorem transport_legal (L : FloerAuxMarks T r) (P : FloerCurvePresentation T) :
    legalMarks P.marked.curve.ν
      (Sum.elim P.marked.mark (fun j => (presentationIso L.presentation P).hom (L.y j)) ∘
        finSumFinEquiv.symm) := by
  let e := presentationIso L.presentation P
  have h := legalMarks_map e.lift.toEquiv e.hom e.hom_ν L.legal
  have he : e.hom ∘ (Sum.elim L.presentation.marked.mark L.y ∘ finSumFinEquiv.symm) =
      Sum.elim P.marked.mark (fun j => e.hom (L.y j)) ∘ finSumFinEquiv.symm := by
    funext i
    obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := 2) (n := r)).surjective i
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    cases z with
    | inl a => exact e.hom_mark a
    | inr b => rfl
  rwa [he] at h

/-- The same auxiliary marks read in another presentation of the domain. -/
def transport (L : FloerAuxMarks T r) (P : FloerCurvePresentation T) : FloerAuxMarks T r where
  positive := L.positive
  presentation := P
  y := fun j => (presentationIso L.presentation P).hom (L.y j)
  legal := transport_legal L P
  stable := IsStable.congr (markedRelation 0 (2+r))
    (markedIso_iff_nonemptyIso.mpr
      ⟨addMarksIso (presentationIso L.presentation P) L.y _ (fun _ => rfl) L.legal
        (transport_legal L P)⟩) L.stable

theorem transport_rigid (L : FloerAuxMarks T r) (P : FloerCurvePresentation T) (hL : L.Rigid) :
    (transport L P).Rigid := by
  have h : MarkedIso (markedRelation 0 (2+r)) L.markedCurve.val (transport L P).markedCurve.val :=
    markedIso_iff_nonemptyIso.mpr
      ⟨addMarksIso (presentationIso L.presentation P) L.y _ (fun _ => rfl) L.legal
        (transport_legal L P)⟩
  haveI : Subsingleton (automorphismGroup (markedRelation 0 (2+r)) L.markedCurve.val) := hL
  exact (conjugate_surjective (markedRelation 0 (2+r)) h).subsingleton

theorem transport_point (L : FloerAuxMarks T r) (P : FloerCurvePresentation T) (q : T.Preimage) :
    (transport L P).point q = L.point q := by
  refine (FloerAuxMarks.point_eq_of_markedIso L (transport L P)
    (addMarksIso (presentationIso L.presentation P) L.y _ (fun _ => rfl) L.legal
      (transport_legal L P)) q q ?_).symm
  exact presentationIso_point L.presentation P (T.curveMk q)

/-! ### Adding one mark -/

theorem snoc_not_range (L : FloerAuxMarks T r) (z : L.presentation.marked.curve.C)
    (h0 : ∀ i : Fin 2, z ≠ L.presentation.marked.mark i) (h1 : ∀ j, z ≠ L.y j) :
    z ∉ Set.range L.markedCurve.val.mark := by
  rintro ⟨i, hi⟩
  obtain ⟨w, rfl⟩ := (finSumFinEquiv (m := 2) (n := r)).surjective i
  cases w with
  | inl a =>
    have he : L.markedCurve.val.mark (finSumFinEquiv (Sum.inl a)) =
        L.presentation.marked.mark a := addMarks_old _ _ _ _ a
    exact h0 a (hi.symm.trans he)
  | inr b =>
    have he : L.markedCurve.val.mark (finSumFinEquiv (Sum.inr b)) = L.y b :=
      addMarks_new _ _ _ _ b
    exact h1 b (hi.symm.trans he)

theorem snoc_legal (L : FloerAuxMarks T r) (z : L.presentation.marked.curve.C)
    (hz : z ∉ L.presentation.marked.curve.nodes) (hzm : z ∉ Set.range L.markedCurve.val.mark) :
    legalMarks L.presentation.marked.curve.ν
      (Sum.elim L.presentation.marked.mark
        (Fin.snoc (α := fun _ => L.presentation.marked.curve.C) L.y z) ∘ finSumFinEquiv.symm) := by
  have h := addMarks_snoc (Γ := L.presentation.marked) (y := L.y) (hy := L.legal) L.stable z hz hzm
  rw [h]
  exact (addMark L.markedCurve z hz hzm).legal

theorem snoc_curve (L : FloerAuxMarks T r) (z : L.presentation.marked.curve.C)
    (hz : z ∉ L.presentation.marked.curve.nodes) (hzm : z ∉ Set.range L.markedCurve.val.mark) :
    addMarks L.presentation.marked (r+1)
      (Fin.snoc (α := fun _ => L.presentation.marked.curve.C) L.y z) (snoc_legal L z hz hzm) =
      addMark L.markedCurve z hz hzm :=
  Impl.Full.GW.GromovBasisLaws.ChoiceForget.Remark.markedCurve_ext rfl
    (heq_of_eq (addMarks_snoc (Γ := L.presentation.marked) (y := L.y) (hy := L.legal)
      L.stable z hz hzm))

/-- One more smooth unmarked point as an auxiliary mark. -/
def addOne (L : FloerAuxMarks T r) (z : L.presentation.marked.curve.C)
    (hz : z ∉ L.presentation.marked.curve.nodes) (hzm : z ∉ Set.range L.markedCurve.val.mark) :
    FloerAuxMarks T (r+1) where
  positive := Nat.succ_pos _
  presentation := L.presentation
  y := Fin.snoc (α := fun _ => L.presentation.marked.curve.C) L.y z
  legal := snoc_legal L z hz hzm
  stable := by
    rw [snoc_curve L z hz hzm]
    exact stable_addMark L.markedCurve z hz hzm

theorem addOne_markedCurve (L : FloerAuxMarks T r) (z : L.presentation.marked.curve.C)
    (hz : z ∉ L.presentation.marked.curve.nodes) (hzm : z ∉ Set.range L.markedCurve.val.mark) :
    (addOne L z hz hzm).markedCurve =
      ⟨addMark L.markedCurve z hz hzm, stable_addMark L.markedCurve z hz hzm⟩ :=
  Subtype.ext (snoc_curve L z hz hzm)

theorem addOne_rigid (L : FloerAuxMarks T r) (z : L.presentation.marked.curve.C)
    (hz : z ∉ L.presentation.marked.curve.nodes) (hzm : z ∉ Set.range L.markedCurve.val.mark)
    (hL : L.Rigid) : (addOne L z hz hzm).Rigid := by
  refine rigid_addMarks_mono L.presentation.marked L.y
    (Fin.snoc (α := fun _ => L.presentation.marked.curve.C) L.y z) L.legal
    (snoc_legal L z hz hzm) (fun j => ⟨j.castSucc, ?_⟩) hL
  rw [Fin.snoc_castSucc]

/-- The point of the universal curve before adding the mark is recovered by forgetting it. -/
theorem forget_addOne_point (L : FloerAuxMarks T r) (z : L.presentation.marked.curve.C)
    (hz : z ∉ L.presentation.marked.curve.nodes) (hzm : z ∉ Set.range L.markedCurve.val.mark)
    (G : PointedClasses 0 (2+r+1) → PointedClasses 0 (2+r))
    (hG : ∀ (B : StableMarked 0 (2+r+1)) (s : Stabilization (n := 2+r) (r := 1) B.val)
      (w : B.val.curve.C), G (intoUniversal B w) = intoUniversal s.target (s.contract w))
    (q : T.Preimage) : G ((addOne L z hz hzm).point q) = L.point q := by
  have hm : stableRange 0 (2+r) := by
    unfold stableRange
    have := L.positive
    omega
  let w : L.presentation.marked.curve.C := L.presentation.curve.symm (T.curveMk q)
  have h1 : (addOne L z hz hzm).point q =
      intoUniversal (g := 0) (n := 2+r+1)
        ⟨addMark L.markedCurve z hz hzm, stable_addMark L.markedCurve z hz hzm⟩ w :=
    intoUniversal_congr (addOne_markedCurve L z hz hzm) w w HEq.rfl
  rw [h1]
  exact hG ⟨addMark L.markedCurve z hz hzm, stable_addMark L.markedCurve z hz hzm⟩
    (AddMark.addMarkStab hm L.markedCurve z hz hzm) w

/-! ### Reordering the added marks -/

theorem permute_marks (L : FloerAuxMarks T r) (σ : Equiv.Perm (Fin r)) :
    Sum.elim L.presentation.marked.mark (fun j => L.y (σ.symm j)) ∘ finSumFinEquiv.symm =
      (reindex L.markedCurve.val σ).mark := by
  funext i
  obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := 2) (n := r)).surjective i
  change Sum.elim L.presentation.marked.mark (fun j => L.y (σ.symm j))
      (finSumFinEquiv.symm (finSumFinEquiv z)) =
    Sum.elim L.presentation.marked.mark L.y
      (finSumFinEquiv.symm (auxIndex 2 σ (finSumFinEquiv z)))
  rw [auxIndex_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  cases z <;> rfl

theorem permute_legal (L : FloerAuxMarks T r) (σ : Equiv.Perm (Fin r)) :
    legalMarks L.presentation.marked.curve.ν
      (Sum.elim L.presentation.marked.mark (fun j => L.y (σ.symm j)) ∘ finSumFinEquiv.symm) := by
  rw [permute_marks L σ]
  exact (reindex L.markedCurve.val σ).legal

theorem permute_curve (L : FloerAuxMarks T r) (σ : Equiv.Perm (Fin r)) :
    addMarks L.presentation.marked r (fun j => L.y (σ.symm j)) (permute_legal L σ) =
      reindex L.markedCurve.val σ :=
  Impl.Full.GW.GromovBasisLaws.ChoiceForget.Remark.markedCurve_ext rfl
    (heq_of_eq (permute_marks L σ))

/-- The added marks in another order. -/
def permute (L : FloerAuxMarks T r) (σ : Equiv.Perm (Fin r)) : FloerAuxMarks T r where
  positive := L.positive
  presentation := L.presentation
  y := fun j => L.y (σ.symm j)
  legal := permute_legal L σ
  stable := by
    rw [permute_curve L σ]
    exact stable_reindex L.markedCurve.val σ L.stable

theorem permute_markedCurve (L : FloerAuxMarks T r) (σ : Equiv.Perm (Fin r)) :
    (permute L σ).markedCurve = reindexStable L.markedCurve σ :=
  Subtype.ext (permute_curve L σ)

theorem permute_point (L : FloerAuxMarks T r) (σ : Equiv.Perm (Fin r))
    (P : PointedClasses 0 (2+r) → PointedClasses 0 (2+r))
    (hP : ∀ (A : StableMarked 0 (2+r)) (w : A.val.curve.C),
      P (intoUniversal A w) = intoUniversal (reindexStable A σ) w)
    (q : T.Preimage) : (permute L σ).point q = P (L.point q) := by
  let w : L.presentation.marked.curve.C := L.presentation.curve.symm (T.curveMk q)
  have h1 : (permute L σ).point q = intoUniversal (reindexStable L.markedCurve σ) w :=
    intoUniversal_congr (permute_markedCurve L σ) w w HEq.rfl
  rw [h1]
  exact (hP L.markedCurve w).symm

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Marks

end
