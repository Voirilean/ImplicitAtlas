import ImplicitAtlas.Specs.Full.SA.DerivedVirtualClass
import ImplicitAtlas.Impl.Full.DR.LocalDual.Laws
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.Filtration.Result

/-!
Pardon, proof of Lemma A.9.12, p. 135: the complex (A.9.17) is K-projective.

The partitions refining the base partition are well ordered.  `(A.9.17)_i` is spanned by the
chains all of whose vertices come before `i`.  At a successor the quotient is spanned by the
chains through the new partition `e`; their first vertex is coarser than `e`, so the quotient is
bounded above by the number of pieces of `e`, and it is free because the frames descend.  The
criterion of Spaltenstein is `DR.Filtration.freeFiltration_main`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped DirectSum

noncomputable section
namespace ImplicitAtlas.Full.DR.CompactDual.KProjective

open Classical

/-! ### Subcomplexes of a homotopy colimit spanned by chains -/

section Chains
variable {R : Type} [CommRing R] {I : Type} [Preorder I]
  (D : I ⥤ CochainComplex (ModuleCat.{0} R) ℤ)

/-- The summands of the homotopy colimit: a chain length together with a chain. -/
abbrev ChainIx (I : Type) [Preorder I] := Σ q : ℕ, Fin (q + 1) →o I

/-- The summand of degree `m` attached to a chain. -/
abbrev Term (m : ℤ) (c : ChainIx I) : Type := (D.obj (c.2 0)).X (m + (c.1 : ℤ))

/-- The inclusion of one summand. -/
def gen (m : ℤ) (c : ChainIx I) : Term D m c →ₗ[R] SA.Hocolim.Cochains D m :=
  SA.Hocolim.tinj D m c.1 ∘ₗ SA.Hocolim.inj D c.1 (m + (c.1 : ℤ)) c.2

/-- The homotopy colimit as a single direct sum over all chains. -/
def split (m : ℤ) : SA.Hocolim.Cochains D m →ₗ[R] ⨁ c : ChainIx I, Term D m c :=
  DirectSum.toModule R ℕ _ fun q => DirectSum.toModule R _ _ fun σ =>
    DirectSum.lof R (ChainIx I) (Term D m) ⟨q, σ⟩

def join (m : ℤ) : (⨁ c : ChainIx I, Term D m c) →ₗ[R] SA.Hocolim.Cochains D m :=
  DirectSum.toModule R _ _ fun c => gen D m c

theorem split_gen (m : ℤ) (c : ChainIx I) (x : Term D m c) :
    split D m (gen D m c x) = DirectSum.lof R (ChainIx I) (Term D m) c x := by
  obtain ⟨q, σ⟩ := c
  unfold split gen SA.Hocolim.tinj SA.Hocolim.inj
  simp only [LinearMap.comp_apply, DirectSum.toModule_lof]

theorem join_lof (m : ℤ) (c : ChainIx I) (x : Term D m c) :
    join D m (DirectSum.lof R (ChainIx I) (Term D m) c x) = gen D m c x := by
  unfold join
  rw [DirectSum.toModule_lof]

theorem join_split (m : ℤ) (z : SA.Hocolim.Cochains D m) : join D m (split D m z) = z := by
  have h : join D m ∘ₗ split D m = LinearMap.id := by
    refine DirectSum.linearMap_ext R fun q => ?_
    refine DirectSum.linearMap_ext R fun σ => LinearMap.ext fun x => ?_
    change join D m (split D m (gen D m ⟨q, σ⟩ x)) = gen D m ⟨q, σ⟩ x
    rw [split_gen, join_lof]
  exact LinearMap.congr_fun h z

/-- The cochains carried by the chains satisfying `P`. -/
def carried (P : ChainIx I → Prop) (m : ℤ) : Submodule R (SA.Hocolim.Cochains D m) where
  carrier := {z | ∀ c, ¬ P c → split D m z c = 0}
  zero_mem' c _ := by
    rw [map_zero]
    rfl
  add_mem' hz ht c hc := by
    rw [map_add, DirectSum.add_apply, hz c hc, ht c hc, add_zero]
  smul_mem' r z hz c hc := by
    rw [map_smul, DirectSum.smul_apply, hz c hc, smul_zero]

theorem eq_zero_of_split (m : ℤ) (z : SA.Hocolim.Cochains D m) (h : ∀ c, split D m z c = 0) :
    z = 0 := by
  have e : split D m z = 0 := DFinsupp.ext h
  rw [← join_split D m z, e, map_zero]

theorem gen_mem {P : ChainIx I → Prop} (m : ℤ) (c : ChainIx I) (hc : P c) (x : Term D m c) :
    gen D m c x ∈ carried D P m := by
  intro c' hc'
  rw [split_gen]
  have h : c ≠ c' := fun e => hc' (e ▸ hc)
  change DirectSum.component R (ChainIx I) (Term D m) c'
    (DirectSum.lof R (ChainIx I) (Term D m) c x) = 0
  rw [DirectSum.component.of, dif_neg h]

theorem carried_le_of_gen {P : ChainIx I → Prop} (m : ℤ)
    (N : Submodule R (SA.Hocolim.Cochains D m)) (h : ∀ c, P c → ∀ x, gen D m c x ∈ N) :
    carried D P m ≤ N := by
  intro z hz
  have e : join D m (∑ c ∈ (split D m z).support,
      DirectSum.of (Term D m) c (split D m z c)) = z := by
    rw [DirectSum.sum_support_of, join_split]
  rw [← e, map_sum]
  refine Submodule.sum_mem _ fun c hc => ?_
  have hP : P c := by
    by_contra hP
    exact (DFinsupp.mem_support_iff.mp hc) (hz c hP)
  change join D m (DirectSum.lof R (ChainIx I) (Term D m) c (split D m z c)) ∈ N
  rw [join_lof]
  exact h c hP _

theorem shift_inj (q : ℕ) {a b : ℤ} (e : a = b) (σ : Fin (q + 1) →o I)
    (y : (D.obj (σ 0)).X a) : ∃ y' : (D.obj (σ 0)).X b,
    SA.Hocolim.shift D q e (SA.Hocolim.inj D q a σ y) = SA.Hocolim.inj D q b σ y' := by
  subst e
  exact ⟨y, rfl⟩

/-- A set of chains closed under faces spans a subcomplex. -/
theorem carried_d (P : ChainIx I → Prop)
    (hP : ∀ (q : ℕ) (σ : Fin (q + 2) →o I) (j : Fin (q + 2)),
      P ⟨q + 1, σ⟩ → P ⟨q, SA.Hocolim.chainFace σ j⟩) (m : ℤ) :
    carried D P m ≤ (carried D P (m + 1)).comap (SA.Hocolim.hoD D m) := by
  refine carried_le_of_gen D m _ fun c hc x => ?_
  obtain ⟨q, σ⟩ := c
  change SA.Hocolim.hoD D m (SA.Hocolim.tinj D m q
    (SA.Hocolim.inj D q (m + (q : ℤ)) σ x)) ∈ carried D P (m + 1)
  rw [SA.Hocolim.hoD_tinj]
  cases q with
  | zero =>
    rw [SA.Hocolim.dOn_zero, SA.Hocolim.internal_inj, map_smul]
    exact Submodule.smul_mem _ _ (gen_mem D (m + 1) ⟨0, σ⟩ hc _)
  | succ q =>
    rw [SA.Hocolim.dOn_succ, SA.Hocolim.internal_inj, SA.Hocolim.face_inj, map_smul, map_sum,
      map_sum]
    refine add_mem (Submodule.smul_mem _ _ (gen_mem D (m + 1) ⟨q + 1, σ⟩ hc _))
      (Submodule.sum_mem _ fun j _ => ?_)
    rw [map_smul, map_smul]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨y, hy⟩ := shift_inj D q (SA.Hocolim.face_degree m q) (SA.Hocolim.chainFace σ j)
      ((D.map (homOfLE (SA.Hocolim.le_chainFace_zero σ j))).f _ x)
    rw [hy]
    exact gen_mem D (m + 1) ⟨q, SA.Hocolim.chainFace σ j⟩ (hP q σ j hc) y

/-- The sum map of the summands of a set of chains. -/
def joinOn (Q : ChainIx I → Prop) (m : ℤ) :
    (⨁ c : {c // Q c}, Term D m c.1) →ₗ[R] SA.Hocolim.Cochains D m :=
  DirectSum.toModule R {c // Q c} (SA.Hocolim.Cochains D m) fun c => gen D m c.1

theorem joinOn_lof (Q : ChainIx I → Prop) (m : ℤ) (c : {c // Q c}) (x : Term D m c.1) :
    joinOn D Q m (DirectSum.lof R {c // Q c} (fun c => Term D m c.1) c x) = gen D m c.1 x := by
  unfold joinOn
  rw [DirectSum.toModule_lof]

theorem split_joinOn (Q : ChainIx I → Prop) (m : ℤ) (y : ⨁ c : {c // Q c}, Term D m c.1)
    (c : ChainIx I) (hc : ¬ Q c) : split D m (joinOn D Q m y) c = 0 := by
  have h : (DirectSum.component R (ChainIx I) (Term D m) c).comp
      ((split D m).comp (joinOn D Q m)) = 0 := by
    refine DirectSum.linearMap_ext R fun c' => LinearMap.ext fun x => ?_
    change DirectSum.component R (ChainIx I) (Term D m) c
      (split D m (joinOn D Q m (DirectSum.lof R {c // Q c} (fun c => Term D m c.1) c' x))) = 0
    have h : c'.1 ≠ c := fun e => hc (e ▸ c'.2)
    rw [joinOn_lof, split_gen, DirectSum.component.of, dif_neg h]
  exact LinearMap.congr_fun h y

theorem split_joinOn_apply (Q : ChainIx I → Prop) (m : ℤ)
    (y : ⨁ c : {c // Q c}, Term D m c.1) (c : {c // Q c}) :
    split D m (joinOn D Q m y) c.1 = y c := by
  have h : (DirectSum.component R (ChainIx I) (Term D m) c.1).comp
      ((split D m).comp (joinOn D Q m)) =
      DirectSum.component R {c // Q c} (fun c => Term D m c.1) c := by
    refine DirectSum.linearMap_ext R fun c' => LinearMap.ext fun x => ?_
    change DirectSum.component R (ChainIx I) (Term D m) c.1
        (split D m (joinOn D Q m (DirectSum.lof R {c // Q c} (fun c => Term D m c.1) c' x))) =
      DirectSum.component R {c // Q c} (fun c => Term D m c.1) c
        (DirectSum.lof R {c // Q c} (fun c => Term D m c.1) c' x)
    rw [joinOn_lof, split_gen, DirectSum.component.of, DirectSum.component.of]
    by_cases e : c' = c
    · subst e
      rw [dif_pos rfl, dif_pos rfl]
    · rw [dif_neg e, dif_neg (fun h => e (Subtype.ext h))]
  exact LinearMap.congr_fun h y

/-- The direct sum of the summands of a set of chains is the subspace they carry. -/
def carriedEquiv (Q : ChainIx I → Prop) (m : ℤ) :
    (⨁ c : {c // Q c}, Term D m c.1) ≃ₗ[R] carried D Q m :=
  LinearEquiv.ofBijective
    ((joinOn D Q m).codRestrict (carried D Q m) (fun y c hc => split_joinOn D Q m y c hc))
    ⟨fun y t h => DFinsupp.ext fun c => by
      have e : joinOn D Q m y = joinOn D Q m t := congrArg Subtype.val h
      exact (split_joinOn_apply D Q m y c).symm.trans
        ((congrArg (fun z => split D m z c.1) e).trans (split_joinOn_apply D Q m t c)),
    fun ⟨z, hz⟩ => by
      have h : carried D Q m ≤ LinearMap.range (joinOn D Q m) := by
        refine carried_le_of_gen D m _ fun c hc x => ?_
        exact ⟨DirectSum.lof R {c // Q c} (fun c => Term D m c.1) ⟨c, hc⟩ x,
          joinOn_lof D Q m ⟨c, hc⟩ x⟩
      obtain ⟨y, hy⟩ := h hz
      exact ⟨y, Subtype.ext hy⟩⟩

end Chains

/-! ### The well-ordered filtration -/

/-- A copy of `α` carrying a well order (and no other structure of `α`). -/
def WO (α : Type) : Type := α

instance (α : Type) : LinearOrder (WO α) :=
  linearOrderOfSTO (WellOrderingRel : α → α → Prop)

instance (α : Type) : WellFoundedLT (WO α) :=
  ⟨(IsWellFounded.wf : WellFounded (WellOrderingRel : α → α → Prop))⟩

def toWO {α : Type} (a : α) : WO α := a
def ofWO {α : Type} (a : WO α) : α := a

/-- The least element of a nonempty well order. -/
instance (α : Type) [Nonempty α] : OrderBot (WO α) where
  bot := (wellFounded_lt : WellFounded ((· < ·) : WO α → WO α → Prop)).min Set.univ
    ⟨toWO (Classical.arbitrary α), trivial⟩
  bot_le a := not_lt.mp
    ((wellFounded_lt : WellFounded ((· < ·) : WO α → WO α → Prop)).not_lt_min _ _
      (Set.mem_univ a))

section Filtered
variable {R : Type} [CommRing R] {I : Type} [Preorder I]
  (D : I ⥤ CochainComplex (ModuleCat.{0} R) ℤ)

/-- All vertices of the chain come before `i`. -/
def Below (i : WithTop (WO I)) (c : ChainIx I) : Prop :=
  ∀ k, ((toWO (c.2 k) : WO I) : WithTop (WO I)) < i

theorem carried_mono {i j : WithTop (WO I)} (h : i ≤ j) (n : ℤ) :
    carried D (Below i) n ≤ carried D (Below j) n :=
  fun _ hz c hc => hz c (fun hi => hc fun k => (hi k).trans_le h)

/-- The filtration `(A.9.17)_i`. -/
def filtration [Nonempty I] :
    DR.WellOrderedFiltration (SA.Hocolim.hocolim D) (WithTop (WO I)) :=
  { sub := fun i n => carried D (Below i) n
    d_mem := fun i n x hx => by
      change (SA.Hocolim.hocolim D).d n (n + 1) x ∈ carried D (Below i) (n + 1)
      rw [SA.Hocolim.hocolim_d]
      exact carried_d D (Below i) (fun q σ j h k => h (j.succAbove k)) n hx
    mono := fun i j h n => carried_mono D h n
    bot_eq := fun n => by
      refine (Submodule.eq_bot_iff _).mpr fun z hz => ?_
      exact eq_zero_of_split D n z fun c => hz c fun h => not_lt_bot (h 0)
    limit_eq := fun i hi n => by
      refine le_antisymm ?_ (iSup₂_le fun j hj => carried_mono D (le_of_lt hj) n)
      refine carried_le_of_gen D n _ fun c hc x => ?_
      obtain ⟨k0, hk0⟩ : ∃ k0, ∀ k, (toWO (c.2 k) : WO I) ≤ toWO (c.2 k0) :=
        Finite.exists_max (fun k => (toWO (c.2 k) : WO I))
      have : ∃ j, ((toWO (c.2 k0) : WO I) : WithTop (WO I)) < j ∧ j < i := by
        by_contra h
        exact hi ⟨_, hc k0, fun j h1 h2 => h ⟨j, h1, h2⟩⟩
      obtain ⟨j, h1, h2⟩ := this
      refine Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem h2
        (gen_mem D n c (fun k => ?_) x))
      exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr (hk0 k)) h1
    exhaust := fun n => by
      refine eq_top_iff.mpr fun z _ => Submodule.mem_iSup_of_mem ⊤ (fun c hc => ?_)
      exact absurd (show Below ⊤ c from fun k => WithTop.coe_lt_top _) hc }

/-- The chains of stage `i` that are not of stage `j`. -/
def New (i j : WithTop (WO I)) (c : ChainIx I) : Prop := Below i c ∧ ¬ Below j c

theorem new_le (i j : WithTop (WO I)) (n : ℤ) :
    carried D (New i j) n ≤ carried D (Below i) n :=
  fun _ hz c hc => hz c fun h => hc h.1

theorem new_disjoint (i j : WithTop (WO I)) (n : ℤ) :
    Disjoint (carried D (Below j) n) (carried D (New i j) n) := by
  refine Submodule.disjoint_def.mpr fun z hz ht => eq_zero_of_split D n z fun c => ?_
  by_cases h : Below j c
  · exact ht c fun hh => hh.2 h
  · exact hz c h

theorem new_sup {i j : WithTop (WO I)} (h : j ≤ i) (n : ℤ) :
    carried D (Below j) n ⊔ carried D (New i j) n = carried D (Below i) n := by
  refine le_antisymm (sup_le (carried_mono D h n) (new_le D i j n)) ?_
  refine carried_le_of_gen D n _ fun c hc x => ?_
  by_cases hj : Below j c
  · exact Submodule.mem_sup_left (gen_mem D n c hj x)
  · exact Submodule.mem_sup_right (gen_mem D n c ⟨hc, hj⟩ x)

/-- The successive quotient is the sum of the summands of the new chains. -/
theorem quotient_equiv {i j : WithTop (WO I)} (h : j ≤ i) (n : ℤ) :
    ∀ (A B : Submodule R ((SA.Hocolim.hocolim D).X n)),
      A = carried D (Below i) n → B = carried D (Below j) n →
      Nonempty ((A ⧸ B.comap A.subtype) ≃ₗ[R] ⨁ c : {c // New i j c}, Term D n c.1) := by
  intro A B hA hB
  let C : Submodule R ((SA.Hocolim.hocolim D).X n) := carried D (New i j) n
  have hCA : C ≤ A := by
    rw [hA]
    exact new_le D i j n
  have hBA : B ≤ A := by
    rw [hA, hB]
    exact carried_mono D h n
  have hdis : Disjoint B C := by
    rw [hB]
    exact new_disjoint D i j n
  have hsup : B ⊔ C = A := by
    rw [hA, hB]
    exact new_sup D h n
  have hc : IsCompl (B.comap A.subtype) (C.comap A.subtype) := by
    constructor
    · refine Submodule.disjoint_def.mpr fun x hx hy => ?_
      exact Subtype.ext (Submodule.disjoint_def.mp hdis x.1 hx hy)
    · refine codisjoint_iff.mpr (eq_top_iff.mpr fun x _ => ?_)
      have hx : x.1 ∈ B ⊔ C := by
        rw [hsup]
        exact x.2
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
      exact Submodule.mem_sup.mpr ⟨⟨a, hBA ha⟩, ha, ⟨b, hCA hb⟩, hb, Subtype.ext hab⟩
  exact ⟨((Submodule.quotientEquivOfIsCompl _ _ hc).trans
    (Submodule.comapSubtypeEquivOfLe hCA)).trans (carriedEquiv D (New i j) n).symm⟩

/-- A homotopy colimit of free complexes is K-projective if the complexes indexed below any
given index are uniformly bounded above. -/
theorem hocolim_isKProjective [Nonempty I]
    (hfree : ∀ (P : I) (n : ℤ), Module.Free R ((D.obj P).X n))
    (hbdd : ∀ e : I, ∃ N : ℤ, ∀ P ≤ e, ∀ n > N, Subsingleton ((D.obj P).X n)) :
    DR.isKProjective (SA.Hocolim.hocolim D) := by
  refine DR.Filtration.freeFiltration_main R _ (WithTop (WO I)) (filtration D) ?_ ?_
  · intro i j hji n
    exact ⟨carried D (New i j) n, new_le D i j n, new_disjoint D i j n, new_sup D hji.le n⟩
  · intro i j hji
    obtain ⟨e, rfl⟩ : ∃ e : WO I, (e : WithTop (WO I)) = j :=
      WithTop.ne_top_iff_exists.mp (hji.lt.trans_le le_top).ne
    have iso := fun n => quotient_equiv D hji.lt.le n ((filtration D).sub i n)
      ((filtration D).sub (e : WithTop (WO I)) n) rfl rfl
    refine ⟨fun n => ?_, ?_⟩
    · obtain ⟨φ⟩ := iso n
      haveI : ∀ c : {c // New i (e : WithTop (WO I)) c}, Module.Free R (Term D n c.1) :=
        fun c => hfree _ _
      exact Module.Free.of_equiv φ.symm
    · obtain ⟨N, hN⟩ := hbdd (ofWO e)
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨φ⟩ := iso n
      have : ∀ c : {c // New i (e : WithTop (WO I)) c}, Subsingleton (Term D n c.1) := by
        rintro ⟨⟨q, σ⟩, hP, hnP⟩
        obtain ⟨k, hk⟩ := not_forall.mp hnP
        have hek : toWO (σ k) = e := by
          have h1 : (e : WithTop (WO I)) ≤ toWO (σ k) := not_lt.mp hk
          have h2 : ¬ (e : WithTop (WO I)) < toWO (σ k) := fun h => hji.2 h (hP k)
          exact WithTop.coe_injective (le_antisymm (not_lt.mp h2) h1)
        have hle : σ 0 ≤ ofWO e := by
          rw [← hek]
          exact σ.monotone (Fin.zero_le _)
        exact hN (σ 0) hle (n + q) (by omega)
      have : Subsingleton (⨁ c : {c // New i (e : WithTop (WO I)) c}, Term D n c.1) :=
        ⟨fun x y => DFinsupp.ext fun c => Subsingleton.elim _ _⟩
      exact φ.toEquiv.subsingleton

end Filtered

/-! ### The partition Čech complexes of the framed sections -/

theorem subsingleton_of_isZero {R : Type} [CommRing R] {M : ModuleCat.{0} R} (h : IsZero M) :
    Subsingleton M := by
  have e : 𝟙 M = 0 := h.eq_of_src _ _
  have hx : ∀ z : M, z = 0 := fun z => by
    simpa using ConcreteCategory.congr_hom e z
  exact ⟨fun x y => (hx x).trans (hx y).symm⟩

section Frames
variable {R X : Type} [CommRing R] [TopologicalSpace X] {F : HA.OnCompacts R X}

instance (P : SA.Pieces X) : Finite (SA.PieceLabel P) :=
  Finite.of_injective _ SA.PieceLabel.vertex_injective

/-- Sections constant in descending frames form a free module on any compact subset of a closed
piece. -/
theorem sections_free {Q : SA.Pieces X} (a : DR.Frames F Q) (ha : a.descends) (K : KSet X)
    (v : ↥Q.parts) (hK : K.1 ⊆ closure v.val) : Module.Free R (a.sections K) := by
  rcases K.1.eq_empty_or_nonempty with h | ⟨x0, hx0⟩
  · have : Subsingleton (LocallyConstant ↥K.1 (Fin (a v).rank → R)) :=
      ⟨fun f g => LocallyConstant.ext fun y => absurd y.2 (by simp [h])⟩
    have : Subsingleton (F.obj K) := ((a v).coord K hK).toEquiv.subsingleton
    have : Subsingleton (a.sections K) := ⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩
    exact Module.Free.of_subsingleton R _
  · let u : a.sections K →ₗ[R] (Fin (a v).rank → R) :=
      ((a v).fiber x0 (hK hx0)).toLinearMap ∘ₗ DR.sectionValue F K x0 hx0 ∘ₗ
        (a.sections K).subtype
    have val : ∀ (z : F.obj K) (x : X) (hx : x ∈ K.1),
        (a v).fiber x (hK hx) (DR.sectionValue F K x hx z) = (a v).coord K hK z ⟨x, hx⟩ :=
      fun z x hx => DR.Frame.fiber_section (a v) K hK z x hx
    have hu : Function.Bijective u := by
      constructor
      · intro z t h
        apply Subtype.ext
        apply ((a v).coord K hK).injective
        refine LocallyConstant.ext fun ⟨x, hx⟩ => ?_
        rw [← val z.1 x hx, ← val t.1 x hx, z.2 v x x0 hx hx0 (hK hx) (hK hx0),
          t.2 v x x0 hx hx0 (hK hx) (hK hx0)]
        exact h
      · intro c
        let z : F.obj K := ((a v).coord K hK).symm (LocallyConstant.const _ c)
        have hz : ∀ (x : X) (hx : x ∈ K.1),
            (a v).fiber x (hK hx) (DR.sectionValue F K x hx z) = c := fun x hx => by
          rw [val, LinearEquiv.apply_symm_apply]
          rfl
        have mem : z ∈ a.sections K := by
          intro w x y hx hy p r
          have e : ∀ (x : X) (hx : x ∈ K.1) (p : x ∈ closure w.val),
              (a w).fiber x p (DR.sectionValue F K x hx z) =
                (a v).change (a w) x (hK hx) p c := by
            intro x hx p
            change _ = (a w).fiber x p (((a v).fiber x (hK hx)).symm c)
            rw [← hz x hx, LinearEquiv.symm_apply_apply]
          rw [e x hx p, e y hy r, ha v w x y (hK hx) (hK hy) p r]
        exact ⟨⟨z, mem⟩, hz x0 hx0⟩
    exact Module.Free.of_equiv (LinearEquiv.ofBijective u hu).symm

variable [CompactSpace X] (B : SA.AdaptedPartition R X) (a : DR.Frames F B.base)

/-- Every face of a refinement of the base partition lies in a closed base piece. -/
theorem face_subset (P : B.Refines) {p : ℕ}
    (T : {T : Finset (SA.PieceLabel P.val) // T.card = p + 1}) :
    ∃ v : ↥B.base.parts, (SA.pieceFace P.val T.val).1 ⊆ closure v.val := by
  obtain ⟨w, hw⟩ : T.val.Nonempty := Finset.card_pos.mp (by rw [T.property]; omega)
  refine ⟨SA.Pieces.coarseOf P.property w.vertex, fun x hx => ?_⟩
  exact closure_mono (SA.Pieces.subset_coarseOf P.property w.vertex)
    ((SA.mem_pieceFace P.val T.val x).mp hx w hw)

theorem cech_free (ha : a.descends) (P : B.Refines) (n : ℤ) :
    Module.Free R (((SA.frameSystem B a).obj P).X n) := by
  have col : ∀ p : ℕ, Module.Free R
      ((SA.partSys (SA.RigidCech.singleK a.Fpre) P.val).Column p (n - (p : ℤ))) := by
    intro p
    have : ∀ T : {T : Finset (SA.PieceLabel P.val) // T.card = p + 1}, Module.Free R
        (((SA.partSys (SA.RigidCech.singleK a.Fpre) P.val).obj T.val).X (n - (p : ℤ))) := by
      intro T
      change Module.Free R (((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj
        (a.Fpre.obj (SA.pieceFace P.val T.val))).X (n - (p : ℤ)))
      by_cases h : n - (p : ℤ) = 0
      · obtain ⟨v, hv⟩ := face_subset B P T
        have : Module.Free R (a.Fpre.obj (SA.pieceFace P.val T.val)) :=
          sections_free a ha _ v hv
        exact Module.Free.of_equiv (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
          (a.Fpre.obj (SA.pieceFace P.val T.val)) _ h).toLinearEquiv.symm
      · have := subsingleton_of_isZero (HomologicalComplex.isZero_single_obj_X
          (ComplexShape.up ℤ) 0 (a.Fpre.obj (SA.pieceFace P.val T.val)) _ h)
        exact Module.Free.of_subsingleton R _
    letI := Fintype.ofFinite (SA.PieceLabel P.val)
    exact Module.Free.pi R _
  change Module.Free R (⨁ p : ℕ,
    (SA.partSys (SA.RigidCech.singleK a.Fpre) P.val).Column p (n - (p : ℤ)))
  exact Module.Free.directSum R _

theorem cech_bounded (e : B.Refines) :
    ∃ N : ℤ, ∀ P ≤ e, ∀ n > N, Subsingleton (((SA.frameSystem B a).obj P).X n) := by
  refine ⟨Nat.card (SA.PieceLabel e.val), fun P hP n hn => ?_⟩
  have hle : P.val ≤ e.val := hP
  have surj : Function.Surjective (SA.PieceLabel.coarse hle) := by
    intro v
    obtain ⟨x, hx⟩ := v.nonempty
    obtain ⟨E, hE, hxE⟩ := e.val.covers x
    let w : SA.PieceLabel e.val := ⟨⟨E, hE⟩, ⟨x, hxE⟩⟩
    exact ⟨w, SA.PieceLabel.eq_of_mem (SA.PieceLabel.subset_coarse hle w hxE) hx⟩
  have hcard : Nat.card (SA.PieceLabel P.val) ≤ Nat.card (SA.PieceLabel e.val) :=
    Nat.card_le_card_of_surjective _ surj
  have col : ∀ p : ℕ, Subsingleton
      ((SA.partSys (SA.RigidCech.singleK a.Fpre) P.val).Column p (n - (p : ℤ))) := by
    intro p
    by_cases h : n - (p : ℤ) = 0
    · letI := Fintype.ofFinite (SA.PieceLabel P.val)
      have : IsEmpty {T : Finset (SA.PieceLabel P.val) // T.card = p + 1} := by
        refine ⟨fun T => ?_⟩
        have h1 := T.val.card_le_univ
        rw [T.property, ← Nat.card_eq_fintype_card] at h1
        omega
      exact ⟨fun x y => funext fun T => isEmptyElim T⟩
    · have : ∀ T : {T : Finset (SA.PieceLabel P.val) // T.card = p + 1}, Subsingleton
          (((SA.partSys (SA.RigidCech.singleK a.Fpre) P.val).obj T.val).X (n - (p : ℤ))) :=
        fun T => subsingleton_of_isZero (HomologicalComplex.isZero_single_obj_X
          (ComplexShape.up ℤ) 0 (a.Fpre.obj (SA.pieceFace P.val T.val)) _ h)
      exact ⟨fun x y => funext fun T => Subsingleton.elim _ _⟩
  change Subsingleton (⨁ p : ℕ,
    (SA.partSys (SA.RigidCech.singleK a.Fpre) P.val).Column p (n - (p : ℤ)))
  exact ⟨fun x y => DFinsupp.ext fun p => Subsingleton.elim _ _⟩

/-- Lemma A.9.12, p. 135: the complex (A.9.17) of descending frames is K-projective. -/
theorem complex917_isKProjective (ha : a.descends) : DR.isKProjective (SA.complex917 B a) := by
  haveI : Nonempty B.Refines := ⟨⟨B.base, le_rfl⟩⟩
  exact hocolim_isKProjective (SA.frameSystem B a) (cech_free B a ha) (cech_bounded B a)

end Frames

/-- CD05: on a compact space, the complex (A.9.17) built from a partition with descending closed
frames is K-projective. -/
def Statement : Prop :=
  ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [CompactSpace X]
    (F : HA.CompactModule R X) (B : SA.AdaptedPartition R X) (a : DR.Frames F B.base),
    a.descends → DR.isKProjective (SA.complex917 B a)

theorem proved : Statement := fun _ _ _ _ _ _ B a ha => complex917_isKProjective B a ha

/-- The form used by Lemma A.9.12: every descent datum on `Hom(F,M)`. -/
theorem dualSetup_isKProjective {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X]
    {F : HA.CompactModule R X} {M : ModuleCat.{0} R} (S : SA.DualSetup F M) :
    DR.isKProjective (SA.complex917 S.B S.frames) :=
  complex917_isKProjective S.B S.frames S.descends

end ImplicitAtlas.Full.DR.CompactDual.KProjective
end
