import ImplicitAtlas.Impl.Full.GW.GromovSeparated.Forget
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceConstant
import ImplicitAtlas.Impl.Full.DM.TerminalAnalysis.RigidificationExistence
import ImplicitAtlas.Impl.Full.DM.GromovBasis.Basic
import ImplicitAtlas.Impl.Full.DM.StableComponents.Basic

/-!
# The Gromov neighbourhood bases separate stable maps

Pardon, arXiv:1309.2370, Definition 9.1.3, quotes this from the literature
(McDuff–Salamon, *J-holomorphic curves and symplectic topology*, Theorem 5.5.3 and its
consequences).  The argument here runs inside the compact universal curve: if all pairs of
Gromov balls of two stable maps meet, one finds a limit curve which contracts onto both
domains compatibly with the two maps, and stabilizations are unique.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.Collapse

namespace ImplicitAtlas.Impl.Full.GW.GromovSeparated

variable {g n : ℕ}

/-! ### Points which rigidify a marked curve -/

/-- The points of the normalization lying over nodes or marks. -/
def bad (Γ : MarkedCurve g n) : Set Γ.curve.N :=
  Γ.curve.branchPoints ∪ Γ.curve.ν ⁻¹' range Γ.mark

theorem finite_branchPoints (A : NodalCurve) : A.branchPoints.Finite := by
  have hsub : A.branchPoints ⊆ ⋃ c ∈ A.nodes, A.ν ⁻¹' {c} := by
    rintro x ⟨y, hne, he⟩
    exact mem_iUnion₂.mpr ⟨A.ν x, ⟨x, y, hne, rfl, he.symm⟩, rfl⟩
  exact (Set.Finite.biUnion A.nodes_finite fun c _ => A.fibre_finite c).subset hsub

theorem finite_bad (Γ : MarkedCurve g n) : (bad Γ).Finite := by
  refine (finite_branchPoints _).union ?_
  have e : Γ.curve.ν ⁻¹' range Γ.mark = ⋃ i, Γ.curve.ν ⁻¹' {Γ.mark i} := by
    ext x
    simp [eq_comm]
  rw [e]
  exact finite_iUnion fun i => Γ.curve.fibre_finite _

/-- A finite set of points away from nodes and marks which pins down all automorphisms. -/
structure Family (Γ : MarkedCurve g n) where
  pts : Finset Γ.curve.N
  away : ∀ x ∈ pts, x ∉ bad Γ
  rigid : ∀ φ : Γ.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ Γ.curve.N,
    (∀ x ∈ pts, φ x = x) → ∀ x, φ x = x
  three : 3 ≤ pts.card

theorem infinite_normalization (A : NodalCurve) : Infinite A.N := by
  haveI := A.connected
  obtain ⟨c⟩ : Nonempty A.C := ConnectedSpace.toNonempty
  obtain ⟨x, -⟩ := A.ν_surjective c
  exact infinite_univ_iff.mp ((infinite_connectedComponent A.N x).mono (subset_univ _))

theorem infinite_curve (A : NodalCurve) : Infinite A.C := by
  refine ⟨fun h => ?_⟩
  haveI := h
  haveI := infinite_normalization A
  have : (univ : Set A.N) ⊆ ⋃ c : A.C, A.ν ⁻¹' {c} := fun x _ => mem_iUnion.mpr ⟨A.ν x, rfl⟩
  exact infinite_univ ((finite_iUnion fun c => A.fibre_finite c).subset this)

theorem exists_family (Γ : MarkedCurve g n) (B : Finset Γ.curve.N) :
    ∃ F : Family Γ, Disjoint F.pts B := by
  classical
  obtain ⟨F, hF, hdisj, hrig⟩ := ImplicitAtlas.Full.DM.Impl.TerminalAnalysis.exists_finite_rigid
    (N := Γ.curve.N) (bad Γ ∪ (B : Set Γ.curve.N)) ((finite_bad Γ).union B.finite_toSet)
  haveI := infinite_normalization Γ.curve
  have hinf : (univ \ (bad Γ ∪ (B : Set Γ.curve.N) ∪ F)).Infinite :=
    infinite_univ.diff (((finite_bad Γ).union B.finite_toSet).union hF)
  obtain ⟨T, hT, hTc⟩ := hinf.exists_subset_card_eq 3
  have hT' : ∀ x ∈ T, x ∉ bad Γ ∧ x ∉ B ∧ x ∉ F := fun x hx => by
    have h := (hT hx).2
    simp only [mem_union, Finset.mem_coe, not_or] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  refine ⟨⟨hF.toFinset ∪ T, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact fun hb => disjoint_left.mp hdisj (hF.mem_toFinset.mp h) (Or.inl hb)
    · exact (hT' x h).1
  · intro φ h
    exact hrig φ fun x hx => h x (Finset.mem_union_left _ (hF.mem_toFinset.mpr hx))
  · exact hTc ▸ Finset.card_le_card Finset.subset_union_right
  · refine Finset.disjoint_left.mpr fun x hx hB => ?_
    rcases Finset.mem_union.mp hx with h | h
    · exact disjoint_left.mp hdisj (hF.mem_toFinset.mp h) (Or.inr hB)
    · exact (hT' x h).2.1 hB

/-- Arbitrarily many pairwise disjoint rigidifying families. -/
theorem exists_families (Γ : MarkedCurve g n) (T : ℕ) :
    ∃ fam : Fin T → Family Γ, ∀ s t x, x ∈ (fam s).pts → x ∈ (fam t).pts → s = t := by
  classical
  induction T with
  | zero => exact ⟨fun s => Fin.elim0 s, fun s => Fin.elim0 s⟩
  | succ T ih =>
    obtain ⟨fam, h⟩ := ih
    obtain ⟨F, hF⟩ := exists_family Γ (Finset.univ.biUnion fun t => (fam t).pts)
    have hnew : ∀ t x, x ∈ F.pts → x ∉ (fam t).pts := fun t x hx ht =>
      Finset.disjoint_left.mp hF hx (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, ht⟩)
    refine ⟨Fin.cons (α := fun _ => Family Γ) F fam, fun s t x hs ht => ?_⟩
    cases s using Fin.cases with
    | zero =>
      cases t using Fin.cases with
      | zero => rfl
      | succ t =>
        rw [Fin.cons_zero] at hs
        rw [Fin.cons_succ] at ht
        exact absurd ht (hnew t x hs)
    | succ s =>
      cases t using Fin.cases with
      | zero =>
        rw [Fin.cons_succ] at hs
        rw [Fin.cons_zero] at ht
        exact absurd hs (hnew s x ht)
      | succ t =>
        rw [Fin.cons_succ] at hs ht
        exact congrArg Fin.succ (h s t x hs ht)

theorem marks_legal {Γ : MarkedCurve g n} {l : ℕ} {y : Fin l → Γ.curve.C}
    (hy : legalMarks Γ.curve.ν (Sum.elim Γ.mark y ∘ finSumFinEquiv.symm)) :
    Function.Injective y ∧ (∀ i m, Γ.mark i ≠ y m) ∧
      ∀ m, ¬ ∃ a b : Γ.curve.N, a ≠ b ∧ Γ.curve.ν a = y m ∧ Γ.curve.ν b = y m := by
  have h : Function.Injective (Sum.elim Γ.mark y) := by
    intro a b hab
    have := @hy.1 (finSumFinEquiv a) (finSumFinEquiv b) (by simpa using hab)
    exact finSumFinEquiv.injective this
  refine ⟨fun a b hab => Sum.inr_injective (@h (Sum.inr a) (Sum.inr b) hab),
    fun i m hm => ?_, fun m => by simpa using hy.2 (finSumFinEquiv (Sum.inr m))⟩
  exact Sum.inl_ne_inr (@h (Sum.inl i) (Sum.inr m) hm)

theorem legal_of_points (Γ : MarkedCurve g n) {l : ℕ} (f : Fin l → Γ.curve.N)
    (hf : Function.Injective f) (haway : ∀ k, f k ∉ bad Γ) :
    legalMarks Γ.curve.ν (Sum.elim Γ.mark (fun k => Γ.curve.ν (f k)) ∘ finSumFinEquiv.symm) := by
  have hone : ∀ k x, Γ.curve.ν x = Γ.curve.ν (f k) → x = f k := by
    intro k x h
    by_contra hne
    exact haway k (Or.inl ⟨x, Ne.symm hne, h.symm⟩)
  have hy_inj : Function.Injective fun k => Γ.curve.ν (f k) :=
    fun k k' h => hf (hone k' (f k) h)
  have hy_mark : ∀ i k, Γ.mark i ≠ Γ.curve.ν (f k) := fun i k h => haway k (Or.inr ⟨i, h⟩)
  refine ⟨(Γ.legal.1.sum_elim hy_inj hy_mark).comp finSumFinEquiv.symm.injective, fun i => ?_⟩
  rintro ⟨u, v, huv, hu, hv⟩
  simp only [Function.comp_apply] at hu hv
  rcases h : finSumFinEquiv.symm i with i' | k
  · rw [h] at hu hv
    exact Γ.legal.2 i' ⟨u, v, huv, hu, hv⟩
  · rw [h] at hu hv
    exact huv ((hone k u hu).trans (hone k v hv).symm)

theorem rigid_of_points (Γ : MarkedCurve g n) {l : ℕ} (f : Fin l → Γ.curve.N)
    (hf : Function.Injective f) (haway : ∀ k, f k ∉ bad Γ) (F : Family Γ)
    (hsub : ∀ x ∈ F.pts, ∃ k, f k = x) :
    Subsingleton (automorphismGroup (markedRelation g (n + l))
      (addMarks Γ l (fun k => Γ.curve.ν (f k)) (legal_of_points Γ f hf haway))) := by
  refine ⟨fun σ τ => ?_⟩
  have key : ∀ σ : automorphismGroup (markedRelation g (n + l))
      (addMarks Γ l (fun k => Γ.curve.ν (f k)) (legal_of_points Γ f hf haway)),
      ∀ c : Γ.curve.C, σ.1 c = c := by
    intro σ c
    obtain ⟨e, he⟩ := iso_mem_iff.mp σ.2.1
    have hfix : ∀ x ∈ F.pts, e.lift x = x := by
      intro x hx
      obtain ⟨k, hk⟩ := hsub x hx
      have hm := σ.2.2 (finSumFinEquiv (Sum.inr k))
      have hmk : (addMarks Γ l (fun k => Γ.curve.ν (f k)) (legal_of_points Γ f hf haway)).mark
          (finSumFinEquiv (Sum.inr k)) = Γ.curve.ν (f k) := addMarks_new Γ l _ _ k
      change σ.1 ((addMarks Γ l (fun k => Γ.curve.ν (f k)) (legal_of_points Γ f hf haway)).mark
          (finSumFinEquiv (Sum.inr k))) =
        (addMarks Γ l (fun k => Γ.curve.ν (f k)) (legal_of_points Γ f hf haway)).mark
          (finSumFinEquiv (Sum.inr k)) at hm
      rw [hmk, ← he] at hm
      have h2 : Γ.curve.ν (e.lift (f k)) = Γ.curve.ν (f k) := (e.hom_ν (f k)).symm.trans hm
      rw [← hk]
      by_contra hne
      exact haway k (Or.inl ⟨e.lift (f k), Ne.symm hne, h2.symm⟩)
    have hid := F.rigid e.lift hfix
    obtain ⟨x, rfl⟩ := Γ.curve.ν_surjective c
    have h3 : e.hom (Γ.curve.ν x) = Γ.curve.ν x :=
      (e.hom_ν x).trans (congrArg Γ.curve.ν (hid x))
    rw [← he]
    exact h3
  exact Subtype.ext (Equiv.ext fun c => (key σ c).trans (key τ c).symm)

/-! ### Embeddings of auxiliary labels -/

/-- Act by `f` on the labels after the first `n`. -/
def sumEmb (n : ℕ) {k l : ℕ} (f : Fin k ↪ Fin l) : Fin (n+k) ↪ Fin (n+l) :=
  (finSumFinEquiv.symm.toEmbedding.trans ((Function.Embedding.refl (Fin n)).sumMap f)).trans
    finSumFinEquiv.toEmbedding

theorem mark_sumEmb {Γ : MarkedCurve g n} {k l : ℕ} (y : Fin l → Γ.curve.C) (f : Fin k ↪ Fin l)
    (i : Fin (n+k)) :
    (Sum.elim Γ.mark y ∘ finSumFinEquiv.symm) (sumEmb n f i) =
      (Sum.elim Γ.mark (fun j => y (f j)) ∘ finSumFinEquiv.symm) i := by
  obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective i
  rcases z with i | j <;> simp [sumEmb]

theorem sumEmb_castAdd {k l : ℕ} (f : Fin k ↪ Fin l) (i : Fin n) :
    sumEmb n f (Fin.castAdd k i) = Fin.castAdd l i := by
  simp [sumEmb]

theorem restrict_addMarks {Γ : MarkedCurve g n} {k l : ℕ} (y : Fin l → Γ.curve.C)
    (hy : legalMarks Γ.curve.ν (Sum.elim Γ.mark y ∘ finSumFinEquiv.symm)) (f : Fin k ↪ Fin l)
    (hy' : legalMarks Γ.curve.ν (Sum.elim Γ.mark (fun j => y (f j)) ∘ finSumFinEquiv.symm)) :
    restrictMarks (addMarks Γ l y hy) (sumEmb n f) = addMarks Γ k (fun j => y (f j)) hy' := by
  unfold restrictMarks addMarks
  congr 1
  funext i
  exact mark_sumEmb y f i

/-! ### Stable restrictions and forgetful maps -/

theorem isStable_of_restrict {m m' : ℕ} (X : MarkedCurve g m') (ι : Fin m ↪ Fin m')
    (h : IsStable (markedRelation g m) (restrictMarks X ι)) :
    IsStable (markedRelation g m') X := by
  let f : automorphismGroup (markedRelation g m') X →
      automorphismGroup (markedRelation g m) (restrictMarks X ι) := fun σ =>
    ⟨σ.val, by
      obtain ⟨e, he⟩ := iso_mem_iff.mp σ.property.1
      exact iso_mem_iff.mpr ⟨restrictIso e ι, he⟩, fun i => σ.property.2 (ι i)⟩
  haveI : Finite (automorphismGroup (markedRelation g m) (restrictMarks X ι)) := h
  refine Finite.of_injective f fun x y hxy => Subtype.ext ?_
  exact congrArg (fun w : automorphismGroup (markedRelation g m) (restrictMarks X ι) => w.val) hxy

theorem intoUniversal_iso {m : ℕ} (A B : StableMarked g m) (e : MarkedCurve.Iso A.val B.val)
    (z : A.val.curve.C) : intoUniversal A z = intoUniversal B (e.hom z) :=
  Quotient.sound (s := UniversalCurve.setoid (markedRelation g m)) (a := ⟨A, z⟩)
    (b := ⟨B, e.hom z⟩) ⟨e.hom, iso_mem_iff.mpr ⟨e, rfl⟩, e.hom_mark, rfl⟩

theorem intoUniversal_injective {m : ℕ} (S : StableMarked g m)
    (h : Subsingleton (automorphismGroup (markedRelation g m) S.val)) :
    Function.Injective (intoUniversal S) := by
  intro x y hxy
  obtain ⟨e, he, hm, hxy'⟩ := Quotient.exact hxy
  let τ : automorphismGroup (markedRelation g m) S.val := ⟨e, he, hm⟩
  have hτ : τ = 1 := h.elim _ _
  have hx := congrArg (fun f : automorphismGroup (markedRelation g m) S.val => f.val x) hτ
  exact (show e x = x from hx).symm.trans hxy'

theorem noConst_of_stable {m : ℕ} (S : StableMarked g m) {Y : Type} (w : S.val.curve.C → Y) :
    NoConst S.val w :=
  fun K hK => absurd hK (noUnstableRational_of_isStable g m S.val S.property K)

theorem realizes_of_iso {D : CurveMetrics} {m m' : ℕ} {ι : Fin m ↪ Fin m'}
    {F : PointedClasses g m' → PointedClasses g m} (hF : Realizes D ι F)
    (C : StableMarked g m') (S : StableMarked g m)
    (e : MarkedCurve.Iso (restrictMarks C.val ι) S.val) (z : C.val.curve.C) :
    F (intoUniversal C z) = intoUniversal S (e.hom z) := by
  obtain ⟨T, t, ht, hFt⟩ := hF.2 C
  obtain ⟨e', he'⟩ := iso_of_contractions ht (Contraction.iso e) (Y := PUnit)
    (fun _ => PUnit.unit) (fun _ => PUnit.unit) (noConst_of_stable T _) (noConst_of_stable S _)
    (fun _ => rfl)
  rw [hFt, intoUniversal_iso T S e' (t z), he']

theorem realizes_agree {D : CurveMetrics} {m m' m'' : ℕ} {ι : Fin m ↪ Fin m'}
    {ι' : Fin m ↪ Fin m''} {F : PointedClasses g m' → PointedClasses g m}
    {F' : PointedClasses g m'' → PointedClasses g m} (hF : Realizes D ι F)
    (hF' : Realizes D ι' F') (C : StableMarked g m') (C' : StableMarked g m'')
    (e : MarkedCurve.Iso (restrictMarks C.val ι) (restrictMarks C'.val ι')) (z : C.val.curve.C) :
    F (intoUniversal C z) = F' (intoUniversal C' (e.hom z)) := by
  obtain ⟨T, t, ht, hFt⟩ := hF.2 C
  obtain ⟨T', t', ht', hFt'⟩ := hF'.2 C'
  obtain ⟨e', he'⟩ := iso_of_contractions ht (contraction_comp_iso e ht') (Y := PUnit)
    (fun _ => PUnit.unit) (fun _ => PUnit.unit) (noConst_of_stable T _) (noConst_of_stable T' _)
    (fun _ => rfl)
  rw [hFt, hFt', intoUniversal_iso T T' e' (t z), he']
  rfl

/-! ### Agreement on generic points forces agreement everywhere -/

theorem infinite_of_isOpen {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N] {U : Set N}
    (hU : IsOpen U) (hne : U.Nonempty) : U.Infinite := by
  obtain ⟨x, hx⟩ := hne
  have hxs : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  have hV : IsOpen (chartAt ℂ x '' (U ∩ (chartAt ℂ x).source)) :=
    (chartAt ℂ x).isOpen_image_of_subset_source (hU.inter (chartAt ℂ x).open_source)
      inter_subset_right
  have : (chartAt ℂ x '' (U ∩ (chartAt ℂ x).source)).Infinite :=
    infinite_of_mem_nhds (chartAt ℂ x x) (hV.mem_nhds ⟨x, ⟨hx, hxs⟩, rfl⟩)
  exact (this.of_image _).mono inter_subset_left

theorem eq_of_generic {m : ℕ} (A : MarkedCurve g m) {B₁ B₂ : NodalCurve}
    {p₁ : A.curve.C → B₁.C} {p₂ : A.curve.C → B₂.C} (c₁ : Contr A.curve B₁ p₁)
    (c₂ : Contr A.curve B₂ p₂) {Y : Type} [TopologicalSpace Y] [T2Space Y] (u₁ : B₁.C → Y)
    (u₂ : B₂.C → Y) (hu₁ : Continuous u₁) (hu₂ : Continuous u₂)
    (h₁ : ∀ z, (∀ z', p₁ z' = p₁ z → z' = z) → u₁ (p₁ z) = u₂ (p₂ z))
    (h₂ : ∀ z, (∀ z', p₂ z' = p₂ z → z' = z) → u₁ (p₁ z) = u₂ (p₂ z)) :
    ∀ z, u₁ (p₁ z) = u₂ (p₂ z) := by
  haveI := locallyConnected A
  haveI := finite_connectedComponents A.curve.N
  haveI := A.curve.connected
  haveI := infinite_curve B₁
  have hν : Continuous A.curve.ν := A.curve.isQuotientMap.continuous
  have hf : Continuous fun z => u₁ (p₁ z) := hu₁.comp c₁.quot.continuous
  have hh : Continuous fun z => u₂ (p₂ z) := hu₂.comp c₂.quot.continuous
  let E : Set A.curve.N := {x | u₁ (p₁ (A.curve.ν x)) = u₂ (p₂ (A.curve.ν x))}
  have hE : IsClosed E := isClosed_eq (hf.comp hν) (hh.comp hν)
  have hdense : Dense (A.curve.branchPoints)ᶜ := by
    rw [dense_iff_inter_open]
    intro U hU hne
    obtain ⟨x, hx, hxb⟩ := ((infinite_of_isOpen hU hne).diff
      (finite_branchPoints A.curve)).nonempty
    exact ⟨x, hx, hxb⟩
  have hsect : ∀ {B : NodalCurve} {q : A.curve.C → B.C} (_ : Contr A.curve B q)
      (S : Set A.curve.N) (f : A.curve.N → B.N) (j : B.N → A.curve.N), IsClopen S →
      (∀ x ∈ Sᶜ, j (f x) = x ∧ B.ν (f x) = q (A.curve.ν x)) →
      (∀ z, (∀ z', q z' = q z → z' = z) → u₁ (p₁ z) = u₂ (p₂ z)) → Sᶜ ⊆ E := by
    intro B q c S f j hS hs h
    have hsub : Sᶜ ∩ (A.curve.branchPoints)ᶜ ⊆ E := by
      rintro x ⟨hx, hb⟩
      refine h _ fun z' hz' => ?_
      by_contra hne
      exact hb (branch_of_fibre c hS hs hx hne hz')
    intro x hx
    have h2 := hdense.open_subset_closure_inter hS.compl.isOpen hx
    exact hE.closure_subset (closure_mono hsub h2)
  obtain ⟨S₁, f₁, j₁, hS₁, hc₁, -, -, -, hs₁⟩ := c₁.sect
  obtain ⟨S₂, f₂, j₂, hS₂, hc₂, -, -, -, hs₂⟩ := c₂.sect
  have hE₁ : S₁ᶜ ⊆ E := hsect c₁ S₁ f₁ j₁ hS₁ hs₁ h₁
  have hE₂ : S₂ᶜ ⊆ E := hsect c₂ S₂ f₂ j₂ hS₂ hs₂ h₂
  have hbad : ∀ x, x ∉ E → ∀ x' ∈ connectedComponent x, x' ∉ E := by
    intro x hx x' hx' hmem
    have a₁ : x ∈ S₁ := by_contra fun h => hx (hE₁ h)
    have a₂ : x ∈ S₂ := by_contra fun h => hx (hE₂ h)
    apply hx
    show u₁ (p₁ (A.curve.ν x)) = u₂ (p₂ (A.curve.ν x))
    rw [← hc₁ x a₁ x' hx', ← hc₂ x a₂ x' hx']
    exact hmem
  have hBad : IsClosed Eᶜ := by
    have he : Eᶜ = ⋃ K ∈ ConnectedComponents.mk '' Eᶜ, ConnectedComponents.mk ⁻¹' {K} := by
      ext x
      simp only [mem_iUnion, mem_preimage, mem_singleton_iff, exists_prop]
      constructor
      · exact fun hx => ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨K, ⟨x0, hx0, rfl⟩, hx⟩
        have : x ∈ connectedComponent x0 := ConnectedComponents.coe_eq_coe'.mp hx
        exact hbad x0 hx0 x this
    rw [he]
    refine (Set.toFinite _).isClosed_biUnion fun K _ => ?_
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe K
    rw [connectedComponents_preimage_singleton]
    exact isClosed_connectedComponent
  let W : Set A.curve.C := {z | u₁ (p₁ z) = u₂ (p₂ z)}ᶜ
  have hWo : IsOpen W := (isClosed_eq hf hh).isOpen_compl
  have hWc : IsClosed W := by
    have he : W = A.curve.ν '' Eᶜ := by
      ext z
      obtain ⟨x, rfl⟩ := A.curve.ν_surjective z
      constructor
      · exact fun h => ⟨x, h, rfl⟩
      · rintro ⟨x', hx', h⟩
        show ¬ u₁ (p₁ (A.curve.ν x)) = u₂ (p₂ (A.curve.ν x))
        rw [← h]
        exact hx'
    rw [he]
    exact A.curve.isClosedMap_ν _ hBad
  have hex : ∃ x, x ∉ S₁ := by
    by_contra h
    push_neg at h
    let rep := Function.surjInv (ConnectedComponents.surjective_coe (α := A.curve.N))
    have hsub : (univ : Set B₁.C) ⊆ range (fun K => p₁ (A.curve.ν (rep K))) := by
      intro y _
      obtain ⟨z, rfl⟩ := c₁.quot.surjective y
      obtain ⟨x, rfl⟩ := A.curve.ν_surjective z
      refine ⟨ConnectedComponents.mk x, ?_⟩
      have h1 : ConnectedComponents.mk (rep (ConnectedComponents.mk x)) =
          ConnectedComponents.mk x :=
        Function.surjInv_eq ConnectedComponents.surjective_coe _
      exact hc₁ x (h x) _ (ConnectedComponents.coe_eq_coe'.mp h1)
    exact infinite_univ ((finite_range _).subset hsub)
  intro z
  rcases isClopen_iff.mp ⟨hWc, hWo⟩ with h | h
  · by_contra hne
    have : z ∈ W := hne
    rw [h] at this
    exact this
  · obtain ⟨x, hx⟩ := hex
    have : A.curve.ν x ∈ W := h ▸ mem_univ _
    exact absurd (hE₁ hx) this

/-! ### The limit argument -/

section Maps

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} {J : TameJ M} {β : H₂ X}

theorem noConst_map (a : StableMap J β g n) : NoConst a.domain a.u := by
  intro K hK hconst
  obtain ⟨x0, hx0⟩ := ConnectedComponents.surjective_coe K
  obtain ⟨U, -, hxU, hU⟩ :=
    ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceConstant.proved M J
      (a.u (a.domain.curve.ν x0))
  obtain ⟨z, hz, hzU⟩ := hU β g n a K hK
  rw [hconst z x0 hz hx0] at hzU
  exact hzU hxU

theorem exists_transport {c c' : StableMap J β g n} {l : ℕ} (h : c'.classOf = c.classOf)
    (M' : ExtraMarks c' l) : ∃ K : ExtraMarks c l, K.image = M'.image := by
  obtain ⟨e, he⟩ := (StableMap.classOf_eq c' c).mp h
  have hmarks : Sum.elim c.domain.mark (fun j => e.hom (M'.y j)) ∘ finSumFinEquiv.symm =
      e.hom ∘ (Sum.elim c'.domain.mark M'.y ∘ finSumFinEquiv.symm) := by
    funext i
    obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective i
    rcases z with i | j
    · simp [e.hom_mark]
    · simp
  have hlegal : legalMarks c.domain.curve.ν
      (Sum.elim c.domain.mark (fun j => e.hom (M'.y j)) ∘ finSumFinEquiv.symm) := by
    rw [hmarks]
    exact legalMarks_map e.lift.toEquiv e.hom e.hom_ν M'.legal
  let iso : MarkedCurve.Iso (addMarks c'.domain l M'.y M'.legal)
      (addMarks c.domain l (fun j => e.hom (M'.y j)) hlegal) :=
    { lift := e.lift
      hom := e.hom
      hom_ν := e.hom_ν
      hom_mark := fun i => (congrFun hmarks i).symm }
  have hst : IsStable (markedRelation g (n+l))
      (addMarks c.domain l (fun j => e.hom (M'.y j)) hlegal) :=
    IsStable.congr _ (markedIso_iff_nonemptyIso.mpr ⟨iso⟩) M'.stable
  refine ⟨⟨fun j => e.hom (M'.y j), hlegal, hst⟩, ?_⟩
  exact (M'.image_eq ⟨_, hlegal, hst⟩ iso he).symm

theorem tendsto_product (D : GraphMetrics X) {m : ℕ} (f : ℕ → X × PointedClasses g m)
    (p : X × PointedClasses g m) :
    (letI := D.curves.points g m; Tendsto f atTop (𝓝 p)) ↔
      Tendsto f atTop (@nhds _ (graphMetricTopology (D.product g m)) p) := by
  letI := D.curves.points g m
  have h : graphMetricTopology (D.product g m) =
      (inferInstance : TopologicalSpace (X × PointedClasses g m)) := D.compatible g m
  rw [h]

/-- From Gromov closeness with radii tending to zero, a subsequence of any choice of
graph points converges to a point of the central graph. -/
theorem exists_subseq_centre (D : GraphMetrics X) (hcf : ContinuousFibres D.curves)
    {d : StableMap J β g n} {l : ℕ} (K0 : ExtraMarks d l) {c : ℕ → StableMap J β g n}
    (K : ∀ i, ExtraMarks (c i) l) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ i, ExtraMarks.close D (K i) K0 (ε i)) (w : ∀ i, (c i).domain.curve.C) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∃ v : d.domain.curve.C,
      letI := D.curves.points g (n+l)
      Tendsto (fun i => ((c (χ i)).u (w (χ i)), intoUniversal (K (χ i)).curve (w (χ i)))) atTop
        (𝓝 (d.u v, intoUniversal K0.curve v)) := by
  letI := D.product g (n+l)
  have : ∀ i, ∃ q ∈ K0.image,
      dist ((c i).u (w i), intoUniversal (K i).curve (w i)) q < ε i := fun i =>
    (h i).1 _ ⟨w i, rfl⟩
  choose q hq hd using this
  obtain ⟨q0, hq0, χ, hχ, hlim⟩ := (K0.image_compact D hcf).tendsto_subseq hq
  obtain ⟨v, rfl⟩ := hq0
  refine ⟨χ, hχ, v, (tendsto_product D _ _).mpr ?_⟩
  refine hlim.congr_dist ?_
  refine squeeze_zero (fun i => dist_nonneg) (fun i => ?_) (hε.comp hχ.tendsto_atTop)
  rw [dist_comm]
  exact (hd (χ i)).le

theorem exists_approx (D : GraphMetrics X) {d : StableMap J β g n} {l : ℕ} (K0 : ExtraMarks d l)
    {c : ℕ → StableMap J β g n} (K : ∀ i, ExtraMarks (c i) l) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (h : ∀ i, ExtraMarks.close D (K i) K0 (ε i))
    (v : d.domain.curve.C) :
    ∃ w : ∀ i, (c i).domain.curve.C,
      letI := D.curves.points g (n+l)
      Tendsto (fun i => ((c i).u (w i), intoUniversal (K i).curve (w i))) atTop
        (𝓝 (d.u v, intoUniversal K0.curve v)) := by
  letI := D.product g (n+l)
  have : ∀ i, ∃ w, dist ((c i).u w, intoUniversal (K i).curve w)
      (d.u v, intoUniversal K0.curve v) < ε i := by
    intro i
    obtain ⟨q, ⟨w, rfl⟩, hq⟩ := (h i).2 (d.u v, intoUniversal K0.curve v) ⟨v, rfl⟩
    exact ⟨w, by rwa [dist_comm]⟩
  choose w hw using this
  refine ⟨w, (tendsto_product D _ _).mpr ?_⟩
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun i => dist_nonneg) (fun i => (hw i).le) hε)

/-- Two stable maps whose Gromov balls have common points at every radius are isomorphic,
after the auxiliary points have been arranged to be disjoint. -/
theorem classOf_eq_of_approx (D : GraphMetrics X) (hDM : D.DMCompatible)
    (hReord : ∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (reorderClass (g := g) (n := n) σ))
    (a b : StableMap J β g n) (ρ : Rigidification a.domain) (σ : Rigidification b.domain)
    {k : ℕ} (κ : Fin k ↪ Fin ρ.ℓ) (hk : stableRange g (n+k)) (hσ : stableRange g (n+σ.ℓ))
    (hρ : stableRange g (n+ρ.ℓ))
    (hrig : Subsingleton (automorphismGroup (markedRelation g (n+k))
      (restrictMarks (rigidCentre a ρ).curve.val (sumEmb n κ))))
    (c : ℕ → StableMap J β g n) (L : ∀ i, ExtraMarks (c i) ρ.ℓ)
    (Mk : ∀ i, ExtraMarks (c i) σ.ℓ) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hL : ∀ i, ExtraMarks.close D (L i) (rigidCentre a ρ) (ε i))
    (hM : ∀ i, ExtraMarks.close D (Mk i) (rigidCentre b σ) (ε i))
    (hdis : ∀ i (j : Fin k) (l : Fin σ.ℓ), (L i).y (κ j) ≠ (Mk i).y l) :
    a.classOf = b.classOf := by
  obtain ⟨⟨At, hAt⟩, hcf⟩ := hDM
  have hFR := ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.proved D.curves
    ⟨⟨At, fun g k h => ⟨(hAt g k h).2.1, (hAt g k h).2.2.1⟩⟩, hcf⟩ hReord
  have hlsc : ∀ g k, stableRange g k → lastSectionComparison D.curves g k :=
    fun g k h => (hAt g k h).2.2.1
  -- the curves carrying both sets of auxiliary points
  let y : ∀ i, Fin (k+σ.ℓ) → (c i).domain.curve.C := fun i =>
    Sum.elim (fun j => (L i).y (κ j)) (Mk i).y ∘ finSumFinEquiv.symm
  have hy : ∀ i, legalMarks (c i).domain.curve.ν
      (Sum.elim (c i).domain.mark (y i) ∘ finSumFinEquiv.symm) := by
    intro i
    obtain ⟨hLi, hLm, hLn⟩ := marks_legal (L i).legal
    obtain ⟨hMi, hMm, hMn⟩ := marks_legal (Mk i).legal
    have hyi : Function.Injective (y i) :=
      ((hLi.comp κ.injective).sum_elim hMi fun j l => hdis i j l).comp
        finSumFinEquiv.symm.injective
    have hym : ∀ m l, (c i).domain.mark m ≠ y i l := by
      intro m l
      obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective l
      rcases z with j | j
      · simpa [y] using hLm m (κ j)
      · simpa [y] using hMm m j
    refine ⟨((c i).domain.legal.1.sum_elim hyi hym).comp finSumFinEquiv.symm.injective,
      fun m => ?_⟩
    obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective m
    rcases z with m | l
    · simpa using (c i).domain.legal.2 m
    · obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective l
      rcases z with j | j
      · simpa [y] using hLn (κ j)
      · simpa [y] using hMn j
  let Cpre : ∀ i, MarkedCurve g (n+(k+σ.ℓ)) := fun i =>
    addMarks (c i).domain (k+σ.ℓ) (y i) (hy i)
  have hyM : ∀ i, (fun j => y i (Fin.natAddEmb k j)) = (Mk i).y := by
    intro i
    funext j
    show Sum.elim (fun j => (L i).y (κ j)) (Mk i).y (finSumFinEquiv.symm (Fin.natAdd k j)) = _
    rw [finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]
  have hyL : ∀ i, (fun j => y i (Fin.castAddEmb σ.ℓ j)) = fun j => (L i).y (κ j) := by
    intro i
    funext j
    show Sum.elim (fun j => (L i).y (κ j)) (Mk i).y (finSumFinEquiv.symm (Fin.castAdd σ.ℓ j)) = _
    rw [finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]
  have hMmarks : ∀ i m, (restrictMarks (Cpre i) (sumEmb n (Fin.natAddEmb k))).mark m =
      (Mk i).curve.val.mark m := by
    intro i m
    change (Sum.elim (c i).domain.mark (y i) ∘ finSumFinEquiv.symm)
      (sumEmb n (Fin.natAddEmb k) m) = _
    rw [mark_sumEmb, hyM]
    rfl
  let hMiso : ∀ i, MarkedCurve.Iso (restrictMarks (Cpre i) (sumEmb n (Fin.natAddEmb k)))
      (Mk i).curve.val := fun i =>
    identIso (X := restrictMarks (Cpre i) (sumEmb n (Fin.natAddEmb k))) (Mk i).curve.val.legal
      (hMmarks i)
  have hCst : ∀ i, IsStable (markedRelation g (n+(k+σ.ℓ))) (Cpre i) := fun i =>
    isStable_of_restrict (Cpre i) (sumEmb n (Fin.natAddEmb k))
      (IsStable.congr _ (markedIso_iff_nonemptyIso.mpr ⟨(hMiso i).symm⟩) (Mk i).stable)
  let Cst : ℕ → StableMarked g (n+(k+σ.ℓ)) := fun i => ⟨Cpre i, hCst i⟩
  have hmC : stableRange g (n+(k+σ.ℓ)) := by
    unfold stableRange at hk ⊢
    omega
  obtain ⟨FM, hFM⟩ := exists_forgetful (D := D.curves) hFR.1 hFR.2 hlsc hσ
    (sumEmb n (Fin.natAddEmb k))
  obtain ⟨FI, hFI⟩ := exists_forgetful (D := D.curves) hFR.1 hFR.2 hlsc hk
    (sumEmb n (Fin.castAddEmb (n := k) σ.ℓ))
  obtain ⟨Fρ, hFρ⟩ := exists_forgetful (D := D.curves) hFR.1 hFR.2 hlsc hk (sumEmb n κ)
  let B : StableMarked g (n+σ.ℓ) := (rigidCentre b σ).curve
  haveI := hrig
  let AI : StableMarked g (n+k) := ⟨restrictMarks (rigidCentre a ρ).curve.val (sumEmb n κ),
    show Finite (automorphismGroup (markedRelation g (n+k))
      (restrictMarks (rigidCentre a ρ).curve.val (sumEmb n κ))) from inferInstance⟩
  have E1 : ∀ i (z : (Cst i).val.curve.C),
      FM (intoUniversal (Cst i) z) = intoUniversal (Mk i).curve z := fun i z =>
    realizes_of_iso hFM (Cst i) (Mk i).curve (hMiso i) z
  have E2 : ∀ i (z : (Cst i).val.curve.C),
      FI (intoUniversal (Cst i) z) = Fρ (intoUniversal (L i).curve z) := by
    intro i z
    have hm : ∀ m, (restrictMarks (Cpre i) (sumEmb n (Fin.castAddEmb σ.ℓ))).mark m =
        (restrictMarks (L i).curve.val (sumEmb n κ)).mark m := by
      intro m
      change (Sum.elim (c i).domain.mark (y i) ∘ finSumFinEquiv.symm)
          (sumEmb n (Fin.castAddEmb σ.ℓ) m) =
        (Sum.elim (c i).domain.mark (L i).y ∘ finSumFinEquiv.symm) (sumEmb n κ m)
      rw [mark_sumEmb, mark_sumEmb, hyL]
    exact realizes_agree hFI hFρ (Cst i) (L i).curve
      (identIso (X := restrictMarks (Cpre i) (sumEmb n (Fin.castAddEmb σ.ℓ)))
        (restrictMarks (L i).curve.val (sumEmb n κ)).legal hm) z
  have E3 : ∀ v : a.domain.curve.C,
      Fρ (intoUniversal (rigidCentre a ρ).curve v) = intoUniversal AI v := fun v =>
    realizes_of_iso hFρ (rigidCentre a ρ).curve AI (MarkedCurve.Iso.refl AI.val) v
  -- compactness
  letI := D.curves.curves g (n+(k+σ.ℓ))
  letI := D.curves.points g (n+(k+σ.ℓ))
  obtain ⟨hcS, htS, hcP, htP, hco, -⟩ := (hAt g _ hmC).2.1
  haveI := hcS
  haveI := htS
  haveI := hcP
  haveI := htP
  obtain ⟨γ0, -, ψ, hψ, hγ⟩ := isCompact_univ.tendsto_subseq
    (fun i => mem_univ (DMcoarsePoint (markedRelation g (n+(k+σ.ℓ))) (Cst i)))
  obtain ⟨Cs, rfl⟩ := Quotient.exists_rep γ0
  have hlift : ∀ w : ∀ i, (Cst (ψ i)).val.curve.C, ∃ θ : ℕ → ℕ, StrictMono θ ∧
      ∃ z : Cs.val.curve.C, Tendsto (fun i => intoUniversal (Cst (ψ (θ i))) (w (θ i))) atTop
        (𝓝 (intoUniversal Cs z)) := by
    intro w
    obtain ⟨r, -, θ, hθ, hr⟩ := isCompact_univ.tendsto_subseq
      (fun i => mem_univ (intoUniversal (Cst (ψ i)) (w i)))
    have h1 : UniversalCurve.coarseProjQuot (markedRelation g (n+(k+σ.ℓ))) r =
        DMcoarsePoint (markedRelation g (n+(k+σ.ℓ))) Cs :=
      tendsto_nhds_unique ((hco.tendsto r).comp hr) (hγ.comp hθ.tendsto_atTop)
    obtain ⟨z, hz⟩ := (coarseFibre_orbits _ Cs).1 ⟨r, h1⟩
    have hz' : intoUniversal Cs z = r := congrArg Subtype.val hz
    exact ⟨θ, hθ, z, hz' ▸ hr⟩
  letI := D.curves.points g (n+σ.ℓ)
  letI := D.curves.points g (n+k)
  letI := D.curves.points g (n+ρ.ℓ)
  haveI : T2Space (PointedClasses g (n+σ.ℓ)) := by
    letI := D.curves.curves g (n+σ.ℓ)
    exact (hAt g _ hσ).2.1.2.2.2.1
  haveI : T2Space (PointedClasses g (n+k)) := by
    letI := D.curves.curves g (n+k)
    exact (hAt g _ hk).2.1.2.2.2.1
  have hident : ∀ {m' : ℕ} (ι : Fin m' ↪ Fin (n+(k+σ.ℓ)))
      (F : PointedClasses g (n+(k+σ.ℓ)) → PointedClasses g m')
      (_ : Realizes D.curves ι F) (_ : stableRange g m') (S : StableMarked g m')
      (v : S.val.curve.C) (w : ∀ i, (Cst (ψ i)).val.curve.C),
      (letI := D.curves.points g m';
        Tendsto (fun i => F (intoUniversal (Cst (ψ i)) (w i))) atTop (𝓝 (intoUniversal S v))) →
      ∃ p : Cs.val.curve.C → S.val.curve.C, Contraction (restrictMarks Cs.val ι) S.val p ∧
        ∀ z, F (intoUniversal Cs z) = intoUniversal S (p z) := by
    intro m' ι F hF hm' S v w hw
    letI := D.curves.points g m'
    haveI : T2Space (PointedClasses g m') := by
      letI := D.curves.curves g m'
      exact (hAt g _ hm').2.1.2.2.2.1
    obtain ⟨θ, hθ, z0, hz0⟩ := hlift w
    have h1 : F (intoUniversal Cs z0) = intoUniversal S v :=
      tendsto_nhds_unique ((hF.1.tendsto _).comp hz0) (hw.comp hθ.tendsto_atTop)
    obtain ⟨T, t, ht, hFt⟩ := hF.2 Cs
    rw [hFt] at h1
    have h2 : DMcoarsePoint (markedRelation g m') T = DMcoarsePoint (markedRelation g m') S :=
      congrArg (UniversalCurve.coarseProjQuot (markedRelation g m')) h1
    obtain ⟨e⟩ := markedIso_iff_nonemptyIso.mp ((DMcoarsePoint_eq _ T S).mp h2)
    refine ⟨fun z => e.hom (t z), contraction_trans ht (Contraction.iso e), fun z => ?_⟩
    rw [hFt, intoUniversal_iso T S e]
  haveI : T2Space X := by
    obtain ⟨c0⟩ : Nonempty a.domain.curve.C := by
      haveI := infinite_curve a.domain.curve
      infer_instance
    have hT : T2Space (X × PointedClasses g (n+ρ.ℓ)) := by
      have h : graphMetricTopology (D.product g (n+ρ.ℓ)) =
          (inferInstance : TopologicalSpace (X × PointedClasses g (n+ρ.ℓ))) :=
        D.compatible g (n+ρ.ℓ)
      have hm : @T2Space _ (graphMetricTopology (D.product g (n+ρ.ℓ))) := by
        letI := D.product g (n+ρ.ℓ)
        show @T2Space _ (D.product g (n+ρ.ℓ)).toUniformSpace.toTopologicalSpace
        infer_instance
      exact Eq.subst (motive := fun t => @T2Space _ t) h hm
    exact T2Space.of_injective_continuous
      (f := fun x : X => (x, intoUniversal (rigidCentre a ρ).curve c0))
      (fun x x' h => (Prod.mk.inj h).1) (continuous_id.prod_mk continuous_const)
  have hεψ : Tendsto (fun i => ε (ψ i)) atTop (𝓝 0) := hε.comp hψ.tendsto_atTop
  -- the two contractions of the limit curve
  obtain ⟨va⟩ : Nonempty a.domain.curve.C := by
    haveI := infinite_curve a.domain.curve
    infer_instance
  obtain ⟨vb⟩ : Nonempty b.domain.curve.C := by
    haveI := infinite_curve b.domain.curve
    infer_instance
  have hIlim : ∀ (v : a.domain.curve.C) (w : ∀ i, (c (ψ i)).domain.curve.C),
      Tendsto (fun i => intoUniversal (L (ψ i)).curve (w i)) atTop
        (𝓝 (intoUniversal (rigidCentre a ρ).curve v)) →
      Tendsto (fun i => FI (intoUniversal (Cst (ψ i)) (w i))) atTop (𝓝 (intoUniversal AI v)) := by
    intro v w hw
    rw [← E3 v]
    exact Tendsto.congr (fun i => (E2 (ψ i) (w i)).symm) ((hFρ.1.tendsto _).comp hw)
  obtain ⟨wa, hwa⟩ := exists_approx D (rigidCentre a ρ) (fun i => L (ψ i)) hεψ (fun i => hL (ψ i)) va
  obtain ⟨pa, hpa, hpa'⟩ := hident _ FI hFI hk AI va wa (hIlim va wa hwa.snd_nhds)
  obtain ⟨wb, hwb⟩ := exists_approx D (rigidCentre b σ) (fun i => Mk (ψ i)) hεψ
    (fun i => hM (ψ i)) vb
  obtain ⟨pb, hpb, hpb'⟩ := hident _ FM hFM hσ B vb wb
    (Tendsto.congr (fun i => (E1 (ψ i) (wb i)).symm) hwb.snd_nhds)
  have hga : ∀ z, (∀ z', pa z' = pa z → z' = z) → a.u (pa z) = b.u (pb z) := by
    intro z hz
    obtain ⟨w, hw⟩ := exists_approx D (rigidCentre a ρ) (fun i => L (ψ i)) hεψ
      (fun i => hL (ψ i)) (pa z)
    have h1 := hIlim (pa z) w hw.snd_nhds
    obtain ⟨θ, hθ, z', hz'⟩ := hlift w
    have h2 : FI (intoUniversal Cs z') = intoUniversal AI (pa z) :=
      tendsto_nhds_unique ((hFI.1.tendsto _).comp hz') (h1.comp hθ.tendsto_atTop)
    rw [hpa' z'] at h2
    have h3 : z' = z := hz z' (intoUniversal_injective AI hrig h2)
    rw [h3] at hz'
    have h4 : Tendsto (fun i => FM (intoUniversal (Cst (ψ (θ i))) (w (θ i)))) atTop
        (𝓝 (intoUniversal B (pb z))) := by
      rw [← hpb' z]
      exact (hFM.1.tendsto _).comp hz'
    obtain ⟨χ, hχ, s, hs⟩ := exists_subseq_centre D hcf (rigidCentre b σ) (fun i => Mk (ψ (θ i)))
      (hεψ.comp hθ.tendsto_atTop) (fun i => hM (ψ (θ i))) (fun i => w (θ i))
    have h5 : intoUniversal B s = intoUniversal B (pb z) :=
      tendsto_nhds_unique hs.snd_nhds
        (Tendsto.congr (fun i => E1 (ψ (θ (χ i))) (w (θ (χ i)))) (h4.comp hχ.tendsto_atTop))
    have h6 : s = pb z := intoUniversal_injective B σ.rigid h5
    have h7 : a.u (pa z) = b.u s :=
      tendsto_nhds_unique (hw.fst_nhds.comp ((hθ.comp hχ).tendsto_atTop)) hs.fst_nhds
    rw [h7, h6]
  have hgb : ∀ z, (∀ z', pb z' = pb z → z' = z) → a.u (pa z) = b.u (pb z) := by
    intro z hz
    obtain ⟨w, hw⟩ := exists_approx D (rigidCentre b σ) (fun i => Mk (ψ i)) hεψ
      (fun i => hM (ψ i)) (pb z)
    have h1 : Tendsto (fun i => FM (intoUniversal (Cst (ψ i)) (w i))) atTop
        (𝓝 (intoUniversal B (pb z))) :=
      Tendsto.congr (fun i => (E1 (ψ i) (w i)).symm) hw.snd_nhds
    obtain ⟨θ, hθ, z', hz'⟩ := hlift w
    have h2 : FM (intoUniversal Cs z') = intoUniversal B (pb z) :=
      tendsto_nhds_unique ((hFM.1.tendsto _).comp hz') (h1.comp hθ.tendsto_atTop)
    rw [hpb' z'] at h2
    have h3 : z' = z := hz z' (intoUniversal_injective B σ.rigid h2)
    rw [h3] at hz'
    have h4 : Tendsto (fun i => FI (intoUniversal (Cst (ψ (θ i))) (w (θ i)))) atTop
        (𝓝 (intoUniversal AI (pa z))) := by
      rw [← hpa' z]
      exact (hFI.1.tendsto _).comp hz'
    obtain ⟨χ, hχ, s, hs⟩ := exists_subseq_centre D hcf (rigidCentre a ρ) (fun i => L (ψ (θ i)))
      (hεψ.comp hθ.tendsto_atTop) (fun i => hL (ψ (θ i))) (fun i => w (θ i))
    have h5 : intoUniversal AI s = intoUniversal AI (pa z) :=
      tendsto_nhds_unique (hIlim s (fun i => w i) |> fun _ => by
        rw [← E3 s]
        exact (hFρ.1.tendsto _).comp hs.snd_nhds)
        (Tendsto.congr (fun i => E2 (ψ (θ (χ i))) (w (θ (χ i)))) (h4.comp hχ.tendsto_atTop))
    have h6 : s = pa z := intoUniversal_injective AI hrig h5
    have h7 : a.u s = b.u (pb z) :=
      tendsto_nhds_unique hs.fst_nhds (hw.fst_nhds.comp ((hθ.comp hχ).tendsto_atTop))
    rw [← h6, h7]
  have hagree : ∀ z : Cs.val.curve.C, a.u (pa z) = b.u (pb z) :=
    eq_of_generic Cs.val (B₁ := a.domain.curve) (B₂ := b.domain.curve)
      (contr_of_contraction hpa) (contr_of_contraction hpb) a.u b.u a.continuous b.continuous
      hga hgb
  -- restrict to the original marks
  have e1 : ∀ m, (restrictMarks Cs.val (Fin.castAddEmb (k+σ.ℓ))).mark m =
      (restrictMarks (restrictMarks Cs.val (sumEmb n (Fin.castAddEmb σ.ℓ)))
        (Fin.castAddEmb k)).mark m := by
    intro m
    change Cs.val.mark (Fin.castAdd (k+σ.ℓ) m) =
      Cs.val.mark (sumEmb n (Fin.castAddEmb σ.ℓ) (Fin.castAdd k m))
    rw [sumEmb_castAdd]
  have e1' : ∀ m, (restrictMarks Cs.val (Fin.castAddEmb (k+σ.ℓ))).mark m =
      (restrictMarks (restrictMarks Cs.val (sumEmb n (Fin.natAddEmb k)))
        (Fin.castAddEmb σ.ℓ)).mark m := by
    intro m
    change Cs.val.mark (Fin.castAdd (k+σ.ℓ) m) =
      Cs.val.mark (sumEmb n (Fin.natAddEmb k) (Fin.castAdd σ.ℓ m))
    rw [sumEmb_castAdd]
  have e2 : ∀ m, (restrictMarks AI.val (Fin.castAddEmb k)).mark m = a.domain.mark m := by
    intro m
    change (Sum.elim a.domain.mark ρ.y ∘ finSumFinEquiv.symm) (sumEmb n κ (Fin.castAdd k m)) = _
    rw [sumEmb_castAdd]
    simp
  have e2' : ∀ m, (restrictMarks B.val (Fin.castAddEmb σ.ℓ)).mark m = b.domain.mark m := by
    intro m
    change (Sum.elim b.domain.mark σ.y ∘ finSumFinEquiv.symm) (Fin.castAdd σ.ℓ m) = _
    simp
  have pa' : Contraction (restrictMarks Cs.val (Fin.castAddEmb (k+σ.ℓ))) a.domain pa :=
    contraction_trans (Contraction.iso (identIso
        (X := restrictMarks Cs.val (Fin.castAddEmb (k+σ.ℓ)))
        (restrictMarks (restrictMarks Cs.val (sumEmb n (Fin.castAddEmb σ.ℓ)))
          (Fin.castAddEmb k)).legal e1))
      (contraction_trans (contraction_restrict hpa (Fin.castAddEmb k))
        (Contraction.iso (identIso (X := restrictMarks AI.val (Fin.castAddEmb k))
          a.domain.legal e2)))
  have pb' : Contraction (restrictMarks Cs.val (Fin.castAddEmb (k+σ.ℓ))) b.domain pb :=
    contraction_trans (Contraction.iso (identIso
        (X := restrictMarks Cs.val (Fin.castAddEmb (k+σ.ℓ)))
        (restrictMarks (restrictMarks Cs.val (sumEmb n (Fin.natAddEmb k)))
          (Fin.castAddEmb σ.ℓ)).legal e1'))
      (contraction_trans (contraction_restrict hpb (Fin.castAddEmb σ.ℓ))
        (Contraction.iso (identIso (X := restrictMarks B.val (Fin.castAddEmb σ.ℓ))
          b.domain.legal e2')))
  obtain ⟨e, he⟩ := iso_of_contractions pa' pb' a.u b.u (noConst_map a) (noConst_map b) hagree
  refine (StableMap.classOf_eq a b).mpr ⟨e, fun x => ?_⟩
  obtain ⟨z, rfl⟩ := pa'.onto x
  rw [he z]
  exact hagree z

end Maps

namespace Basic

/-- The Gromov neighbourhood bases separate distinct stable map classes. -/
theorem proved :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    (M : ClosedSymplectic E X) (D : GraphMetrics X), D.DMCompatible →
    (∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ)) →
    ∀ (J : TameJ M) (β : H₂ X) (g n : ℕ),
      DM.basisSeparated (gromovBasis (J := J) (β := β) (g := g) (n := n) D) := by
  intro E X _ _ _ _ M D hDM hReord J β g n x y hxy
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  obtain ⟨b, rfl⟩ := Quotient.exists_rep y
  classical
  obtain ⟨Fb, -⟩ := exists_family b.domain ∅
  let fb : Fin Fb.pts.card → b.domain.curve.N := fun j => (Fb.pts.equivFin.symm j).1
  have hfb : Function.Injective fb := Subtype.val_injective.comp Fb.pts.equivFin.symm.injective
  have hfbaway : ∀ j, fb j ∉ bad b.domain := fun j => Fb.away _ (Fb.pts.equivFin.symm j).2
  let σ : Rigidification b.domain := ⟨Fb.pts.card, fun j => b.domain.curve.ν (fb j),
    legal_of_points b.domain fb hfb hfbaway,
    rigid_of_points b.domain fb hfb hfbaway Fb fun z hz =>
      ⟨Fb.pts.equivFin ⟨z, hz⟩, by simp [fb]⟩⟩
  obtain ⟨fam, hfam⟩ := exists_families a.domain (σ.ℓ+1)
  let Ea := Fintype.equivFin (Σ t : Fin (σ.ℓ+1), (fam t).pts)
  let fa : Fin (Fintype.card (Σ t : Fin (σ.ℓ+1), (fam t).pts)) → a.domain.curve.N :=
    fun j => (Ea.symm j).2.1
  have hsig : ∀ p q : Σ t : Fin (σ.ℓ+1), (fam t).pts, p.2.1 = q.2.1 → p = q := by
    rintro ⟨t, z, hz⟩ ⟨s, z', hz'⟩ (h : z = z')
    subst h
    obtain rfl := hfam t s z hz hz'
    rfl
  have hfa : Function.Injective fa := fun i j h => Ea.symm.injective (hsig _ _ h)
  have hfaaway : ∀ j, fa j ∉ bad a.domain := fun j => (fam _).away _ (Ea.symm j).2.2
  let κ : ∀ t : Fin (σ.ℓ+1), Fin (fam t).pts.card ↪
      Fin (Fintype.card (Σ t : Fin (σ.ℓ+1), (fam t).pts)) := fun t =>
    ⟨fun j => Ea ⟨t, (fam t).pts.equivFin.symm j⟩, fun i j h => by
      have h' := congrArg (fun p : Σ t : Fin (σ.ℓ+1), (fam t).pts => p.2.1) (Ea.injective h)
      exact (fam t).pts.equivFin.symm.injective (Subtype.ext h')⟩
  have hfaκ : ∀ t j, fa (κ t j) = ((fam t).pts.equivFin.symm j).1 := fun t j => by
    show (Ea.symm (Ea ⟨t, (fam t).pts.equivFin.symm j⟩)).2.1 = _
    rw [Equiv.symm_apply_apply]
  let ρ : Rigidification a.domain := ⟨Fintype.card (Σ t : Fin (σ.ℓ+1), (fam t).pts),
    fun j => a.domain.curve.ν (fa j), legal_of_points a.domain fa hfa hfaaway,
    rigid_of_points a.domain fa hfa hfaaway (fam 0) fun z hz =>
      ⟨κ 0 ((fam 0).pts.equivFin ⟨z, hz⟩), (hfaκ 0 _).trans (by simp)⟩⟩
  have h3σ : 3 ≤ σ.ℓ := Fb.three
  have h3ρ : 3 ≤ ρ.ℓ := by
    have h := Fintype.card_le_of_injective _ (κ 0).injective
    simp only [Fintype.card_fin] at h
    exact (fam 0).three.trans h
  have hsr : ∀ l, 3 ≤ l → stableRange g (n+l) := fun l h => by
    unfold stableRange
    omega
  by_contra hcon
  push_neg at hcon
  have hmeet : ∀ i : ℕ, ∃ z, z ∈ forgottenBall D a ρ (1/((i:ℝ)+1)) ∧
      z ∈ forgottenBall D b σ (1/((i:ℝ)+1)) := by
    intro i
    have h := hcon _ ⟨a, rfl, ρ, 1/((i:ℝ)+1), by positivity, rfl⟩ _
      ⟨b, rfl, σ, 1/((i:ℝ)+1), by positivity, rfl⟩
    exact Set.not_disjoint_iff.mp h
  have hdata : ∀ i : ℕ, ∃ (c : StableMap J β g n) (L : ExtraMarks c ρ.ℓ)
      (Mk : ExtraMarks c σ.ℓ), ExtraMarks.close D L (rigidCentre a ρ) (1/((i:ℝ)+1)) ∧
      ExtraMarks.close D Mk (rigidCentre b σ) (1/((i:ℝ)+1)) := by
    intro i
    obtain ⟨z, ⟨c, hc, L, hL⟩, ⟨c', hc', M', hM'⟩⟩ := hmeet i
    obtain ⟨Mk, hMk⟩ := exists_transport (hc'.trans hc.symm) M'
    refine ⟨c, L, Mk, hL, ?_⟩
    unfold ExtraMarks.close at hM' ⊢
    rw [hMk]
    exact hM'
  choose c L Mk hL hM using hdata
  have hfree : ∀ i, ∃ t : Fin (σ.ℓ+1), ∀ j l, (L i).y (κ t j) ≠ (Mk i).y l := by
    intro i
    by_contra h
    push_neg at h
    choose j l hjl using h
    have hinj : Function.Injective l := by
      intro s t hst
      have h1 : (L i).y (κ s (j s)) = (L i).y (κ t (j t)) := by rw [hjl s, hjl t, hst]
      have h2 := (marks_legal (L i).legal).1 h1
      exact congrArg Sigma.fst (Ea.injective h2)
    have := Fintype.card_le_of_injective l hinj
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨t, ht⟩ : ∃ t, ∃ᶠ i in atTop, ∀ j l, (L i).y (κ t j) ≠ (Mk i).y l := by
    by_contra h
    simp only [not_exists, not_frequently] at h
    obtain ⟨i, hi⟩ := (eventually_all.mpr h).exists
    obtain ⟨t, ht⟩ := hfree i
    exact hi t ht
  obtain ⟨φ, hφ, hφt⟩ := extraction_of_frequently_atTop ht
  apply hxy
  refine classOf_eq_of_approx D hDM hReord a b ρ σ (κ t) (hsr _ (fam t).three) (hsr _ h3σ)
    (hsr _ h3ρ) ?_ (fun i => c (φ i)) (fun i => L (φ i)) (fun i => Mk (φ i))
    (fun i => 1/((φ i : ℝ)+1)) ?_ (fun i => hL (φ i)) (fun i => hM (φ i)) (fun i j l => hφt i j l)
  · change Subsingleton (automorphismGroup (markedRelation g (n+(fam t).pts.card))
      (restrictMarks (addMarks a.domain ρ.ℓ ρ.y ρ.hy) (sumEmb n (κ t))))
    have h1 : Function.Injective fun j => fa (κ t j) := hfa.comp (κ t).injective
    have h2 : ∀ j, fa (κ t j) ∉ bad a.domain := fun j => hfaaway _
    rw [restrict_addMarks ρ.y ρ.hy (κ t) (legal_of_points a.domain (fun j => fa (κ t j)) h1 h2)]
    exact rigid_of_points a.domain (fun j => fa (κ t j)) h1 h2 (fam t) fun z hz =>
      ⟨(fam t).pts.equivFin ⟨z, hz⟩, (hfaκ t _).trans (by simp)⟩
  · exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop

end Basic

end ImplicitAtlas.Impl.Full.GW.GromovSeparated
