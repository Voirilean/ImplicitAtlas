import ImplicitAtlas.Specs.Full.SA.ThomEuler
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberRefinement.PrismOnePoint

/-!
# Homotopy invariance of relative Čech cohomology with local coefficients (Pardon §5.3)

For a metrizable `X` and coefficients pulled back along the projection `X × ℝ → X`, the two
inclusions `x ↦ (x, 0)` and `x ↦ (x, 1)` induce the same map on relative Čech cohomology.

Over a neighbourhood `U_a` of each point the interval `[0, 1]` is cut into `n a` equal pieces,
each mapping into one member of the given cover.  Passing from one piece to the next, one index
and one moment at a time, gives a sequence of refinements to which the one-point prism applies.
The coefficients are constant in the `ℝ` direction, so consecutive steps telescope.
-/

open CategoryTheory TopologicalSpace Opposite Bundle
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.HA.FiniteFiberRefinement.PrismOnePoint
open scoped Topology
open Classical

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Homotopy

/-! ## Events and states -/

section Events

variable {ι : Type} [LinearOrder ι] (n : ι → ℕ)

/-- The moment at which the index `a` passes from its `(j-1)`-st to its `j`-th piece. -/
def evt (a : ι) (j : ℕ) : ℝ ×ₗ ι := toLex ((j : ℝ) / n a, a)

def events (a : ι) : Finset (ℝ ×ₗ ι) := (Finset.Ico 1 (n a)).image (evt n a)

/-- The piece of `a` just before the event `e`. -/
def before (e : ℝ ×ₗ ι) (a : ι) : ℕ := ((Finset.Ico 1 (n a)).filter fun j => evt n a j < e).card

/-- The piece of `a` just after the event `e`. -/
def upto (e : ℝ ×ₗ ι) (a : ι) : ℕ := ((Finset.Ico 1 (n a)).filter fun j => evt n a j ≤ e).card

/-- `k` is a piece of `a` containing the moment `s`. -/
def Adm (a : ι) (k : ℕ) (s : ℝ) : Prop :=
  k < n a ∧ (k : ℝ) / n a ≤ s ∧ s ≤ ((k : ℝ) + 1) / n a

theorem evt_mono (a : ι) {j j' : ℕ} (h : j ≤ j') : evt n a j ≤ evt n a j' := by
  have h' : (j : ℝ) / n a ≤ (j' : ℝ) / n a :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)
  rcases h'.lt_or_eq with h'' | h''
  · exact le_of_lt (Prod.Lex.left _ _ h'')
  · unfold evt
    rw [h'']

theorem count_iff {m j : ℕ} (P : ℕ → Prop) [DecidablePred P] (hP : ∀ i k, i ≤ k → P k → P i)
    (h1 : 1 ≤ j) (h2 : j < m) : P j ↔ j ≤ ((Finset.Ico 1 m).filter P).card := by
  constructor
  · intro hj
    have hs : Finset.Ico 1 (j + 1) ⊆ (Finset.Ico 1 m).filter P := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi.1, by omega⟩, hP i j (by omega) hj⟩
    have := Finset.card_le_card hs
    rw [Nat.card_Ico] at this
    omega
  · intro hj
    by_contra hn
    have hs : (Finset.Ico 1 m).filter P ⊆ Finset.Ico 1 j := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_Ico] at hi
      refine Finset.mem_Ico.mpr ⟨hi.1.1, ?_⟩
      by_contra hij
      exact hn (hP j i (by omega) hi.2)
    have := Finset.card_le_card hs
    rw [Nat.card_Ico] at this
    omega

theorem adm_filter (a : ι) (hn : 0 < n a) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ i k, i ≤ k → P k → P i) (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
    (hP1 : ∀ j, P j → (j : ℝ) / n a ≤ τ) (hP2 : ∀ j, ¬ P j → τ ≤ (j : ℝ) / n a) :
    Adm n a ((Finset.Ico 1 (n a)).filter P).card τ := by
  have hcard : ((Finset.Ico 1 (n a)).filter P).card ≤ n a - 1 :=
    (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ico])
  refine ⟨by omega, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos ((Finset.Ico 1 (n a)).filter P).card with h | h
    · rw [h, Nat.cast_zero, zero_div]
      exact h0
    · exact hP1 _ ((count_iff P hP h (by omega)).mpr le_rfl)
  · rcases lt_or_ge (((Finset.Ico 1 (n a)).filter P).card + 1) (n a) with h | h
    · have := hP2 (((Finset.Ico 1 (n a)).filter P).card + 1) (fun hp => by
        have := (count_iff P hP (by omega) h).mp hp
        omega)
      rwa [Nat.cast_add, Nat.cast_one] at this
    · have e : ((Finset.Ico 1 (n a)).filter P).card + 1 = n a := by omega
      have e' : (((Finset.Ico 1 (n a)).filter P).card : ℝ) + 1 = n a := by exact_mod_cast e
      have hn' : (n a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      rw [e', div_self hn']
      exact h1

theorem adm_before (a : ι) (hn : 0 < n a) (e : ℝ ×ₗ ι) (h0 : 0 ≤ (ofLex e).1)
    (h1 : (ofLex e).1 ≤ 1) : Adm n a (before n e a) (ofLex e).1 :=
  adm_filter n a hn _ (fun _ _ h hk => (evt_mono n a h).trans_lt hk) _ h0 h1
    (fun _ h => Prod.Lex.monotone_fst _ _ h.le)
    (fun _ h => Prod.Lex.monotone_fst _ _ (not_lt.mp h))

theorem adm_upto (a : ι) (hn : 0 < n a) (e : ℝ ×ₗ ι) (h0 : 0 ≤ (ofLex e).1)
    (h1 : (ofLex e).1 ≤ 1) : Adm n a (upto n e a) (ofLex e).1 :=
  adm_filter n a hn _ (fun _ _ h hk => (evt_mono n a h).trans hk) _ h0 h1
    (fun _ h => Prod.Lex.monotone_fst _ _ h)
    (fun _ h => Prod.Lex.monotone_fst _ _ (not_le.mp h).le)

theorem mem_events {a : ι} (hn : 0 < n a) {e : ℝ ×ₗ ι} (he : e ∈ events n a) :
    (ofLex e).2 = a ∧ 0 ≤ (ofLex e).1 ∧ (ofLex e).1 ≤ 1 := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
  rw [Finset.mem_Ico] at hj
  have hn' : (0 : ℝ) < n a := Nat.cast_pos.mpr hn
  refine ⟨rfl, div_nonneg (Nat.cast_nonneg _) hn'.le, ?_⟩
  show (j : ℝ) / n a ≤ 1
  rw [div_le_one hn']
  exact Nat.cast_le.mpr hj.2.le

theorem card_events (a : ι) (hn : 0 < n a) (P : ℝ ×ₗ ι → Prop) [DecidablePred P] :
    ((events n a).filter P).card = ((Finset.Ico 1 (n a)).filter fun j => P (evt n a j)).card := by
  rw [events, Finset.filter_image, Finset.card_image_of_injective]
  intro j j' h
  have h' : (j : ℝ) / n a = (j' : ℝ) / n a := congrArg (fun x : ℝ ×ₗ ι => (ofLex x).1) h
  have hn' : (n a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  exact_mod_cast (div_left_inj' hn').mp h'

theorem before_eq_upto (e : ℝ ×ₗ ι) (a : ι) (h : a ≠ (ofLex e).2) :
    before n e a = upto n e a := by
  unfold before upto
  refine congrArg _ (Finset.filter_congr fun j _ => ⟨le_of_lt, fun hle => ?_⟩)
  exact lt_of_le_of_ne hle fun he => h (congrArg (fun x : ℝ ×ₗ ι => (ofLex x).2) he)

/-- The last moment occurring in a set of events. -/
def time (S : Finset (ℝ ×ₗ ι)) : ℝ :=
  ((S.sup fun e => (ofLex e).1.toNNReal : NNReal) : ℝ)

theorem time_nonneg (S : Finset (ℝ ×ₗ ι)) : 0 ≤ time S := NNReal.coe_nonneg _

theorem time_le (S : Finset (ℝ ×ₗ ι)) (b : ℝ) (hb : 0 ≤ b) (h : ∀ x ∈ S, (ofLex x).1 ≤ b) :
    time S ≤ b := by
  have : (S.sup fun e => (ofLex e).1.toNNReal) ≤ b.toNNReal :=
    Finset.sup_le fun x hx => Real.toNNReal_le_toNNReal (h x hx)
  refine (NNReal.coe_le_coe.mpr this).trans (le_of_eq ?_)
  exact Real.coe_toNNReal b hb

theorem le_time (S : Finset (ℝ ×ₗ ι)) {x : ℝ ×ₗ ι} (hx : x ∈ S) : (ofLex x).1 ≤ time S :=
  (Real.le_coe_toNNReal _).trans
    (NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun e : ℝ ×ₗ ι => (ofLex e).1.toNNReal) hx))

theorem telescope {J M : Type*} [LinearOrder J] [AddCommGroup M] (Ψ : Finset J → M)
    (T : Finset J) :
    ∑ β ∈ T, (Ψ (T.filter (fun x => x ≤ β)) - Ψ (T.filter (fun x => x < β))) = Ψ T - Ψ ∅ := by
  induction T using Finset.induction_on_max with
  | h0 => simp
  | step a s hlt ih =>
    have has : a ∉ s := fun h => lt_irrefl _ (hlt a h)
    have h1 : (insert a s).filter (fun x => x ≤ a) = insert a s := by
      refine Finset.filter_true_of_mem fun x hx => ?_
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact le_rfl
      · exact (hlt x hx).le
    have h2 : (insert a s).filter (fun x => x < a) = s := by
      ext x
      rw [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, h⟩
        · exact absurd h (lt_irrefl _)
        · exact hx
      · exact fun hx => ⟨Or.inr hx, hlt x hx⟩
    have h3 : ∑ β ∈ s, (Ψ ((insert a s).filter (fun x => x ≤ β)) -
          Ψ ((insert a s).filter (fun x => x < β))) =
        ∑ β ∈ s, (Ψ (s.filter (fun x => x ≤ β)) - Ψ (s.filter (fun x => x < β))) := by
      refine Finset.sum_congr rfl fun β hβ => ?_
      have e1 : (insert a s).filter (fun x => x ≤ β) = s.filter (fun x => x ≤ β) := by
        rw [Finset.filter_insert, if_neg (not_le.mpr (hlt β hβ))]
      have e2 : (insert a s).filter (fun x => x < β) = s.filter (fun x => x < β) := by
        rw [Finset.filter_insert, if_neg (not_lt.mpr (hlt β hβ).le)]
      rw [e1, e2]
    rw [Finset.sum_insert has, h1, h2, h3, ih]
    abel

/-- All events of the entries of a tuple. -/
def tupleEvents {m : ℕ} (t : Fin m → ι) : Finset (ℝ ×ₗ ι) :=
  (Finset.univ.image t).biUnion (events n)

theorem events_subset_tupleEvents {m : ℕ} (t : Fin m → ι) (i : Fin m) :
    events n (t i) ⊆ tupleEvents n t := fun _ h =>
  Finset.mem_biUnion.mpr ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i), h⟩

theorem mem_tupleEvents {m : ℕ} {t : Fin m → ι} {e : ℝ ×ₗ ι} (h : e ∈ tupleEvents n t) :
    ∃ i, e ∈ events n (t i) := by
  obtain ⟨a, ha, h⟩ := Finset.mem_biUnion.mp h
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  exact ⟨i, h⟩

end Events

/-! ## Coefficients -/

section Coeff

variable (R : Type) [CommRing R] (r : ℕ) {B : Type} [TopologicalSpace B] {E : B → Type}
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]

unseal ImplicitAtlas.Full.SA.vectorOrientation in
theorem orientationMap_inj {V W : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] (L : V ≃L[ℝ] W) :
    Function.Injective (orientationMap R r L).hom := by
  have key : ∀ (f : C(V, V)) (hf : Set.MapsTo f ({0} : Set V)ᶜ ({0} : Set V)ᶜ),
      f = ContinuousMap.id V → HA.pairMap R _ _ f hf = 𝟙 _ := by
    rintro f hf rfl
    exact HA.pairMap_id R _ hf
  have h : orientationMap R r L ≫ orientationMap R r L.symm = 𝟙 _ := by
    unfold orientationMap
    rw [← HomologicalComplex.homologyMap_comp, HA.pairMap_comp,
      key _ _ (ContinuousMap.ext fun x => L.symm_apply_apply x), HomologicalComplex.homologyMap_id]
    rfl
  intro x y hxy
  have hx := congrArg (fun φ => φ.hom x) h
  have hy := congrArg (fun φ => φ.hom y) h
  exact hx.symm.trans ((congrArg (orientationMap R r L.symm).hom hxy).trans hy)

variable {X : Type} [TopologicalSpace X] (g : C(X, B))

abbrev proj₁ (X : Type) [TopologicalSpace X] : C(X × ℝ, X) := ⟨Prod.fst, continuous_fst⟩

abbrev inc (X : Type) [TopologicalSpace X] (s : ℝ) : C(X, X × ℝ) :=
  ⟨fun x => (x, s), continuous_id.prod_mk continuous_const⟩

abbrev coF : HA.OpenModule R X := orientationAlong R r (E := E) g

abbrev coG : HA.OpenModule R (X × ℝ) := orientationAlong R r (E := E) (g.comp (proj₁ X))

def coPhi (s : ℝ) : (coG R r (E := E) g).Hom (HA.directOpen (inc X s) (coF R r (E := E) g)) :=
  orientationPull R r (E := E) (g.comp (proj₁ X)) (inc X s)

/-- The value of a section at a point. -/
def evF (U : Opens X) (y : X) (hy : y ∈ U) :
    (coF R r (E := E) g).obj U →ₗ[R] vectorOrientation R r (E (g y)) where
  toFun σ := (show orientationFamilies R r (E := E) g U from σ).1 ⟨y, hy⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ext_evF {U : Opens X} {σ σ' : (coF R r (E := E) g).obj U}
    (h : ∀ y (hy : y ∈ U), evF R r g U y hy σ = evF R r g U y hy σ') : σ = σ' :=
  Subtype.ext (funext fun y => h y.1 y.2)

/-- Sections of the pulled back local system are constant along intervals. -/
theorem section_const (U : Opens (X × ℝ))
    (σ : orientationFamilies R r (E := E) (g.comp (proj₁ X)) U) (y : X) {s s' : ℝ}
    (h : ∀ u ∈ Set.uIcc s s', (y, u) ∈ U) (h1 : (y, s) ∈ U) (h2 : (y, s') ∈ U) :
    (σ.1 ⟨(y, s), h1⟩ : vectorOrientation R r (E (g y))) = σ.1 ⟨(y, s'), h2⟩ := by
  let e := trivializationAt (VFC.Rn r) E (g y)
  have hb : g y ∈ e.baseSet := mem_baseSet_trivializationAt (VFC.Rn r) E (g y)
  let φ : Set.uIcc s s' → modelOrientation R r := fun u =>
    (fibreTransport R r e (g y) hb).hom (σ.1 ⟨(y, u.1), h u.1 u.2⟩)
  have hφ : IsLocallyConstant φ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro u₀
    obtain ⟨v, hv⟩ := σ.2 e ⟨(y, u₀.1), h u₀.1 u₀.2⟩ hb
    have hc : Continuous fun u : Set.uIcc s s' => (⟨(y, u.1), h u.1 u.2⟩ : U) :=
      (continuous_const.prod_mk continuous_subtype_val).subtype_mk _
    filter_upwards [hc.continuousAt.eventually hv] with u hu
    exact (hu hb).trans (hv.self_of_nhds hb).symm
  haveI : PreconnectedSpace (Set.uIcc s s') := Subtype.preconnectedSpace isPreconnected_uIcc
  have := hφ.apply_eq_of_preconnectedSpace ⟨s, Set.left_mem_uIcc⟩ ⟨s', Set.right_mem_uIcc⟩
  exact orientationMap_inj R r _ this

/-- The value of a cochain of the product at the point `(y, s)`. -/
def val {V : HA.OpenCechCover (X × ℝ)} {p : ℕ} (c : HA.CechCochains (coG R r (E := E) g) V p)
    (u : Fin (p + 1) → V.ι) (y : X) (s : ℝ) : vectorOrientation R r (E (g y)) :=
  if h : (y, s) ∈ HA.cechPatch V u then
    (show orientationFamilies R r (E := E) (g.comp (proj₁ X)) (HA.cechPatch V u) from c u).1
      ⟨(y, s), h⟩
  else 0

theorem val_const {V : HA.OpenCechCover (X × ℝ)} {p : ℕ}
    (c : HA.CechCochains (coG R r (E := E) g) V p) (u : Fin (p + 1) → V.ι) (y : X) (s s' : ℝ)
    (h : ∀ w ∈ Set.uIcc s s', (y, w) ∈ HA.cechPatch V u) :
    val R r g c u y s = val R r g c u y s' := by
  have h1 := h s Set.left_mem_uIcc
  have h2 := h s' Set.right_mem_uIcc
  rw [val, val, dif_pos h1, dif_pos h2]
  exact section_const R r g _ (c u) y h h1 h2

/-- A cocycle of degree zero takes the same value on all members containing a point. -/
theorem val_cocycle_zero {V : HA.OpenCechCover (X × ℝ)}
    (c : HA.CechCochains (coG R r (E := E) g) V 0)
    (hc : HA.cechD (coG R r (E := E) g) V 0 c = 0) (a b : Fin 1 → V.ι) (y : X) (s : ℝ)
    (ha : (y, s) ∈ HA.cechPatch V a) (hb : (y, s) ∈ HA.cechPatch V b) :
    val R r g c a y s = val R r g c b y s := by
  set u : Fin 2 → V.ι := ![a 0, b 0] with hu
  have hz : (y, s) ∈ HA.cechPatch V u := by
    intro i
    fin_cases i
    · exact ha 0
    · exact hb 0
  have eb : u ∘ (0 : Fin 2).succAbove = b := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rfl
  have ea : u ∘ (1 : Fin 2).succAbove = a := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rfl
  have h0 : (∑ i : Fin 2, ((-1 : ℤ) ^ (i : ℕ)) •
      ((coG R r (E := E) g).res (HA.cechPatch V (u ∘ i.succAbove)) (HA.cechPatch V u)
        (HA.cechPatch_le_comp V u i.succAbove)).hom (c (u ∘ i.succAbove))) = 0 :=
    congrFun hc u
  rw [Fin.sum_univ_two] at h0
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul] at h0
  have h1 := congrArg (fun σ => (show orientationFamilies R r (E := E) (g.comp (proj₁ X))
    (HA.cechPatch V u) from σ).1 ⟨(y, s), hz⟩) (add_neg_eq_zero.mp h0)
  have key : ∀ w : Fin 1 → V.ι, u ∘ (0 : Fin 2).succAbove = w →
      (y, s) ∈ HA.cechPatch V w → val R r g c (u ∘ (0 : Fin 2).succAbove) y s =
        val R r g c w y s := fun w hw _ => by rw [hw]
  have h2 : val R r g c (u ∘ (0 : Fin 2).succAbove) y s =
      val R r g c (u ∘ (1 : Fin 2).succAbove) y s := by
    rw [val, val, dif_pos (show (y, s) ∈ HA.cechPatch V (u ∘ (0 : Fin 2).succAbove) from
      HA.cechPatch_le_comp V u _ hz), dif_pos (show (y, s) ∈ HA.cechPatch V
      (u ∘ (1 : Fin 2).succAbove) from HA.cechPatch_le_comp V u _ hz)]
    exact h1
  rw [eb, ea] at h2
  exact h2.symm

end Coeff

/-! ## Thin covers -/

theorem isOpen_forall_mem {X : Type} [TopologicalSpace X] {K : Set ℝ} (hK : IsCompact K)
    {O : Set (X × ℝ)} (hO : IsOpen O) : IsOpen {y : X | ∀ s ∈ K, (y, s) ∈ O} := by
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨u, v, hu, _, hyu, hKv, huv⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := y)) hK hO (fun z hz => by
      obtain ⟨a, b⟩ := z
      obtain ⟨h1, h2⟩ := hz
      obtain rfl : a = y := h1
      exact hy b h2)
  exact ⟨u, fun y' hy' s hs => huv ⟨hy', hKv hs⟩, hu, hyu rfl⟩

theorem exists_thin {X : Type} [TopologicalSpace X] [MetrizableSpace X] {I : Type}
    (c : I → Set (X × ℝ)) (hc : ∀ i, IsOpen (c i)) (x : X)
    (hx : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ i, (x, s) ∈ c i) :
    ∃ (n : ℕ) (U : Set X) (β : ℕ → I), 0 < n ∧ IsOpen U ∧ x ∈ U ∧
      ∀ k < n, ∀ y ∈ U, ∀ s ∈ Set.Icc ((k : ℝ) / n) (((k : ℝ) + 1) / n), (y, s) ∈ c (β k) := by
  letI := TopologicalSpace.metrizableSpaceMetric X
  have hK : IsCompact (({x} : Set X) ×ˢ Set.Icc (0 : ℝ) 1) := isCompact_singleton.prod isCompact_Icc
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric hK hc (fun z hz => by
    obtain ⟨a, b⟩ := z
    obtain ⟨h1, h2⟩ := hz
    obtain rfl : a = x := h1
    exact Set.mem_iUnion.mpr (hx b h2))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr n.succ_pos
  have hstep : ∀ k : ℕ, k < n + 1 →
      ∃ i, Metric.ball ((x, (k : ℝ) / ((n + 1 : ℕ) : ℝ)) : X × ℝ) δ ⊆ c i := by
    intro k hk
    refine h _ ⟨rfl, div_nonneg (Nat.cast_nonneg _) hN.le, ?_⟩
    rw [div_le_one hN]
    exact Nat.cast_le.mpr hk.le
  obtain ⟨i₀, _⟩ := hx 0 ⟨le_rfl, zero_le_one⟩
  refine ⟨n + 1, Metric.ball x δ, fun k => if hk : k < n + 1 then (hstep k hk).choose else i₀,
    n.succ_pos, Metric.isOpen_ball, Metric.mem_ball_self hδ, fun k hk y hy s hs => ?_⟩
  dsimp only
  rw [dif_pos hk]
  refine (hstep k hk).choose_spec ?_
  rw [← ball_prod_same]
  refine ⟨hy, ?_⟩
  rw [Metric.mem_ball, Real.dist_eq]
  have h1 : ((k : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) =
      (k : ℝ) / ((n + 1 : ℕ) : ℝ) + 1 / ((n + 1 : ℕ) : ℝ) := add_div _ _ _
  have h2 : 1 / ((n + 1 : ℕ) : ℝ) < δ := by
    rw [Nat.cast_add, Nat.cast_one]
    exact hn
  obtain ⟨hs1, hs2⟩ := hs
  rw [abs_of_nonneg (sub_nonneg.mpr hs1)]
  linarith

/-- A cover of `X` whose members carry a subdivision of `[0, 1]` subordinate to `V`. -/
structure Thin {X : Type} [TopologicalSpace X] (V : HA.OpenCechCover (X × ℝ)) (ι : Type) where
  n : ι → ℕ
  U : ι → Opens X
  β : ι → ℕ → V.ι
  covers : ∀ y, ∃ a, y ∈ U a
  pos : ∀ a, 0 < n a
  thin : ∀ a, ∀ k < n a, ∀ y ∈ U a, ∀ s ∈ Set.Icc ((k : ℝ) / n a) (((k : ℝ) + 1) / n a),
    (y, s) ∈ V.set (β a k)

def Thin.cover {X : Type} [TopologicalSpace X] {V : HA.OpenCechCover (X × ℝ)} {ι : Type}
    (D : Thin V ι) : HA.OpenCechCover X := ⟨ι, D.U, D.covers⟩

/-- The members of `V` containing a whole segment through the moment `τ`. -/
def momentCover {X : Type} [TopologicalSpace X] (V : HA.OpenCechCover (X × ℝ)) (τ : ℝ) :
    HA.OpenCechCover X where
  ι := {q : V.ι × ℝ × ℝ // q.2.1 ≤ τ ∧ τ ≤ q.2.2}
  set q := ⟨{y | ∀ s ∈ Set.Icc q.1.2.1 q.1.2.2, (y, s) ∈ V.set q.1.1},
    isOpen_forall_mem isCompact_Icc (V.set q.1.1).2⟩
  covers y := by
    obtain ⟨a, ha⟩ := V.covers (y, τ)
    refine ⟨⟨(a, τ, τ), le_rfl, le_rfl⟩, fun s hs => ?_⟩
    rw [le_antisymm hs.2 hs.1]
    exact ha

def refAt {X : Type} [TopologicalSpace X] {V : HA.OpenCechCover (X × ℝ)} {ι : Type}
    (D : Thin V ι) (τ : ℝ) (k : ι → ℕ) (hk : ∀ a, Adm D.n a (k a) τ) :
    HA.CoverRefinement (momentCover V τ) D.cover where
  toFun a := ⟨(D.β a (k a), (k a : ℝ) / D.n a, ((k a : ℝ) + 1) / D.n a), (hk a).2⟩
  le a _ hy s hs := D.thin a (k a) (hk a).1 _ hy s hs

/-- The member of `V` underlying a member of the moment cover. -/
def momentIdx {X : Type} [TopologicalSpace X] {V : HA.OpenCechCover (X × ℝ)} {τ : ℝ}
    (x : (momentCover V τ).ι) : V.ι :=
  (show {q : V.ι × ℝ × ℝ // q.2.1 ≤ τ ∧ τ ≤ q.2.2} from x).1.1

/-! ## The homotopy -/

section Homotopy

variable (R : Type) [CommRing R] (r : ℕ) {B : Type} [TopologicalSpace B] {E : B → Type}
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  {X : Type} [TopologicalSpace X] (g : C(X, B)) {V : HA.OpenCechCover (X × ℝ)}
  {ι : Type} [LinearOrder ι] (D : Thin V ι) {p : ℕ}
  (c : HA.CechCochains (coG R r (E := E) g) V p)

/-- The cochain `c` frozen at the moment `τ`. -/
def frozen (τ : ℝ) : HA.CechCochains (coF R r (E := E) g) (momentCover V τ) p :=
  pairPull (inc X τ) (coPhi R r g τ) V (momentCover V τ) (fun q => q.1.1)
    (fun q _ hy => hy τ ⟨q.2.1, q.2.2⟩) p c

def vt (t : Fin (p + 1) → ι) (k : ι → ℕ) (y : X) (s : ℝ) : vectorOrientation R r (E (g y)) :=
  val R r g c (fun i => D.β (t i) (k (t i))) y s

theorem vt_congr (t : Fin (p + 1) → ι) (k k' : ι → ℕ) (h : ∀ i, k (t i) = k' (t i)) (y : X)
    (s : ℝ) : vt R r g D c t k y s = vt R r g D c t k' y s := by
  have e : (fun i => D.β (t i) (k (t i))) = fun i => D.β (t i) (k' (t i)) :=
    funext fun i => by rw [h i]
  unfold vt
  rw [e]

theorem vt_const (t : Fin (p + 1) → ι) (k : ι → ℕ) (y : X) (hy : ∀ i, y ∈ D.U (t i)) (s s' : ℝ)
    (h : ∀ i, Adm D.n (t i) (k (t i)) s) (h' : ∀ i, Adm D.n (t i) (k (t i)) s') :
    vt R r g D c t k y s = vt R r g D c t k y s' := by
  refine val_const R r g c _ y s s' fun w hw i => ?_
  exact D.thin (t i) (k (t i)) (h i).1 y (hy i) w
    (Set.uIcc_subset_Icc ⟨(h i).2.1, (h i).2.2⟩ ⟨(h' i).2.1, (h' i).2.2⟩ hw)

theorem sum_events (t : Fin (p + 1) → ι) (y : X) (hy : ∀ i, y ∈ D.U (t i)) :
    ∑ e ∈ tupleEvents D.n t, (vt R r g D c t (upto D.n e) y (ofLex e).1 -
        vt R r g D c t (before D.n e) y (ofLex e).1) =
      vt R r g D c t (fun a => D.n a - 1) y 1 - vt R r g D c t (fun _ => 0) y 0 := by
  set T := tupleEvents D.n t with hT
  let kS : Finset (ℝ ×ₗ ι) → ι → ℕ := fun S a => ((events D.n a).filter fun x => x ∈ S).card
  set Ψ : Finset (ℝ ×ₗ ι) → vectorOrientation R r (E (g y)) :=
    fun S => vt R r g D c t (kS S) y (time S) with hΨ
  have hsub : ∀ i, events D.n (t i) ⊆ T := events_subset_tupleEvents D.n t
  have hrange : ∀ e ∈ T, 0 ≤ (ofLex e).1 ∧ (ofLex e).1 ≤ 1 := fun e he => by
    obtain ⟨i, hi⟩ := mem_tupleEvents D.n he
    exact (mem_events D.n (D.pos _) hi).2
  have h1 : ∀ e ∈ T, vt R r g D c t (upto D.n e) y (ofLex e).1 -
        vt R r g D c t (before D.n e) y (ofLex e).1 =
      Ψ (T.filter fun x => x ≤ e) - Ψ (T.filter fun x => x < e) := by
    intro e he
    obtain ⟨h0, h1⟩ := hrange e he
    have hle : ∀ i, kS (T.filter fun x => x ≤ e) (t i) = upto D.n e (t i) := by
      intro i
      have : (events D.n (t i)).filter (fun x => x ∈ T.filter fun x => x ≤ e) =
          (events D.n (t i)).filter fun x => x ≤ e :=
        Finset.filter_congr fun x hx => by
          rw [Finset.mem_filter]
          exact and_iff_right (hsub i hx)
      show ((events D.n (t i)).filter _).card = _
      rw [this, card_events D.n (t i) (D.pos _)]
      rfl
    have hlt : ∀ i, kS (T.filter fun x => x < e) (t i) = before D.n e (t i) := by
      intro i
      have : (events D.n (t i)).filter (fun x => x ∈ T.filter fun x => x < e) =
          (events D.n (t i)).filter fun x => x < e :=
        Finset.filter_congr fun x hx => by
          rw [Finset.mem_filter]
          exact and_iff_right (hsub i hx)
      show ((events D.n (t i)).filter _).card = _
      rw [this, card_events D.n (t i) (D.pos _)]
      rfl
    have htime : time (T.filter fun x => x ≤ e) = (ofLex e).1 := by
      refine le_antisymm (time_le _ _ h0 fun x hx => ?_) (le_time _ ?_)
      · exact Prod.Lex.monotone_fst _ _ (Finset.mem_filter.mp hx).2
      · exact Finset.mem_filter.mpr ⟨he, le_rfl⟩
    have ha1 : ∀ i, Adm D.n (t i) (before D.n e (t i)) (ofLex e).1 := fun i =>
      adm_before D.n (t i) (D.pos _) e h0 h1
    have ha2 : ∀ i, Adm D.n (t i) (before D.n e (t i)) (time (T.filter fun x => x < e)) := by
      intro i
      refine ⟨(ha1 i).1, ?_, (time_le _ _ h0 fun x hx => ?_).trans (ha1 i).2.2⟩
      · rcases Nat.eq_zero_or_pos (before D.n e (t i)) with h | h
        · rw [h, Nat.cast_zero, zero_div]
          exact time_nonneg _
        · have hm : evt D.n (t i) (before D.n e (t i)) < e :=
            (count_iff (fun j => evt D.n (t i) j < e)
              (fun _ _ h hk => (evt_mono D.n (t i) h).trans_lt hk) h (ha1 i).1).mpr le_rfl
          have hmem : evt D.n (t i) (before D.n e (t i)) ∈ events D.n (t i) :=
            Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨h, (ha1 i).1⟩)
          exact le_time (T.filter fun x => x < e)
            (Finset.mem_filter.mpr ⟨hsub i hmem, hm⟩)
      · exact Prod.Lex.monotone_fst _ _ (Finset.mem_filter.mp hx).2.le
    have A : Ψ (T.filter fun x => x ≤ e) = vt R r g D c t (upto D.n e) y (ofLex e).1 := by
      show vt R r g D c t _ y (time _) = _
      rw [htime]
      exact vt_congr R r g D c t _ _ hle y _
    have B' : Ψ (T.filter fun x => x < e) = vt R r g D c t (before D.n e) y (ofLex e).1 := by
      show vt R r g D c t _ y (time _) = _
      rw [vt_congr R r g D c t _ _ hlt y _]
      exact vt_const R r g D c t _ y hy _ _ ha2 ha1
    rw [A, B']
  rw [Finset.sum_congr rfl h1, telescope Ψ T]
  have hTop : Ψ T = vt R r g D c t (fun a => D.n a - 1) y 1 := by
    have hk : ∀ i, kS T (t i) = D.n (t i) - 1 := by
      intro i
      show ((events D.n (t i)).filter _).card = _
      rw [Finset.filter_true_of_mem fun x hx => hsub i hx]
      have h := card_events D.n (t i) (D.pos _) (fun _ => True)
      rw [Finset.filter_true_of_mem fun _ _ => trivial,
        Finset.filter_true_of_mem fun _ _ => trivial, Nat.card_Ico] at h
      exact h
    have hcast : ∀ i, ((D.n (t i) - 1 : ℕ) : ℝ) + 1 = D.n (t i) := fun i => by
      have : D.n (t i) - 1 + 1 = D.n (t i) := by
        have := D.pos (t i)
        omega
      exact_mod_cast this
    have hone : ∀ i, ((D.n (t i) - 1 : ℕ) : ℝ) / D.n (t i) ≤ 1 ∧
        (1 : ℝ) ≤ (((D.n (t i) - 1 : ℕ) : ℝ) + 1) / D.n (t i) := by
      intro i
      have hn : (0 : ℝ) < D.n (t i) := Nat.cast_pos.mpr (D.pos _)
      constructor
      · rw [div_le_one hn]
        linarith [hcast i]
      · rw [hcast i, div_self hn.ne']
    have hadm1 : ∀ i, Adm D.n (t i) (D.n (t i) - 1) 1 := fun i =>
      ⟨by have := D.pos (t i); omega, (hone i).1, (hone i).2⟩
    have hadm : ∀ i, Adm D.n (t i) (D.n (t i) - 1) (time T) := by
      intro i
      refine ⟨(hadm1 i).1, ?_, (time_le T 1 zero_le_one fun x hx => (hrange x hx).2).trans
        (hone i).2⟩
      rcases Nat.eq_zero_or_pos (D.n (t i) - 1) with h | h
      · rw [h, Nat.cast_zero, zero_div]
        exact time_nonneg _
      · have hmem : evt D.n (t i) (D.n (t i) - 1) ∈ events D.n (t i) :=
          Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨h, (hadm1 i).1⟩)
        exact le_time T (hsub i hmem)
    show vt R r g D c t _ y (time _) = _
    rw [vt_congr R r g D c t (kS T) (fun a => D.n a - 1) hk y _]
    exact vt_const R r g D c t _ y hy _ _ hadm hadm1
  have hBot : Ψ ∅ = vt R r g D c t (fun _ => 0) y 0 := by
    have hk : ∀ i, kS ∅ (t i) = 0 := fun i => by
      show ((events D.n (t i)).filter _).card = 0
      rw [Finset.filter_false_of_mem fun x _ => Finset.not_mem_empty x]
      rfl
    have ht : time (∅ : Finset (ℝ ×ₗ ι)) = 0 := by
      unfold time
      rw [Finset.sup_empty]
      rfl
    show vt R r g D c t _ y (time _) = _
    rw [ht]
    exact vt_congr R r g D c t _ _ hk y 0
  rw [hTop, hBot]

theorem evF_frozen (τ : ℝ) (k : ι → ℕ) (hk : ∀ a, Adm D.n a (k a) τ) (t : Fin (p + 1) → ι)
    (y : X) (hy : y ∈ HA.cechPatch D.cover t) :
    evF R r g (HA.cechPatch D.cover t) y hy
        (HA.cechMap (𝟙 (coF R r (E := E) g).diagram) (refAt D τ k hk) p (frozen R r g c τ) t) =
      vt R r g D c t k y τ := by
  have h : (y, τ) ∈ HA.cechPatch V (fun i => D.β (t i) (k (t i))) := fun i =>
    D.thin (t i) (k (t i)) (hk _).1 y (hy i) τ (hk _).2
  unfold vt val
  rw [dif_pos h]
  rfl

theorem frozen_alt (hc : c ∈ HA.cechAlt (coG R r (E := E) g) V p) (τ : ℝ) :
    frozen R r g c τ ∈ HA.cechAlt (coF R r (E := E) g) (momentCover V τ) p :=
  pairPull_alt _ _ _ _ _ _ p c hc

theorem frozen_d (hc : HA.cechD (coG R r (E := E) g) V p c = 0) (τ : ℝ) :
    HA.cechD (coF R r (E := E) g) (momentCover V τ) p (frozen R r g c τ) = 0 := by
  unfold frozen
  rw [pairPull_d, hc, map_zero]

end Homotopy

theorem prism_vanishing {R X : Type} [CommRing R] [TopologicalSpace X] (F : HA.OpenModule R X)
    {V W : HA.OpenCechCover X} (f g : HA.CoverRefinement V W) (b : W.ι) (p : ℕ)
    (z : HA.CechCochains F V (p + 1)) (S : Set V.ι)
    (hz : ∀ u : Fin (p + 2) → V.ι, (∀ i, u i ∈ S) → z u = 0) (s : Fin (p + 1) → W.ι)
    (hf : ∀ i, f.toFun (s i) ∈ S) (hg : ∀ i, g.toFun (s i) ∈ S) :
    prismOnePoint F f g b p z s = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs
  · have h0 : z (Fin.insertNth (α := fun _ => V.ι) j.succ (g.toFun (s j)) (f.toFun ∘ s)) = 0 := by
      refine hz _ fun m => ?_
      refine Fin.succAboveCases (α := fun m =>
        Fin.insertNth (α := fun _ => V.ι) j.succ (g.toFun (s j)) (f.toFun ∘ s) m ∈ S) j.succ ?_
        (fun q => ?_) m
      · dsimp only
        rw [Fin.insertNth_apply_same]
        exact hg j
      · dsimp only
        rw [Fin.insertNth_apply_succAbove]
        exact hf q
    have key : ∀ (h : HA.cechPatch W s ≤ HA.cechPatch V
          (Fin.insertNth (α := fun _ => V.ι) j.succ (g.toFun (s j)) (f.toFun ∘ s))),
        ((-1 : ℤ) ^ (j : ℕ)) • (F.res _ (HA.cechPatch W s) h).hom
          (z (Fin.insertNth (α := fun _ => V.ι) j.succ (g.toFun (s j)) (f.toFun ∘ s))) = 0 := by
      intro h
      rw [h0, map_zero, smul_zero]
    exact key _
  · rfl

/-! ## Comparison of the two ends -/

section Compare

variable (R : Type) [CommRing R] (r : ℕ) {B : Type} [TopologicalSpace B] {E : B → Type}
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  {X : Type} [TopologicalSpace X] (g : C(X, B)) {V : HA.OpenCechCover (X × ℝ)}
  {ι : Type} [LinearOrder ι] (D : Thin V ι)

/-- The prism of the single event `e`. -/
def stepH {q : ℕ} (c : HA.CechCochains (coG R r (E := E) g) V (q + 1)) (e : ℝ ×ₗ ι) :
    HA.CechCochains (coF R r (E := E) g) D.cover q :=
  if h : 0 ≤ (ofLex e).1 ∧ (ofLex e).1 ≤ 1 then
    prismOnePoint (coF R r (E := E) g)
      (refAt D (ofLex e).1 (before D.n e) fun a => adm_before D.n a (D.pos a) e h.1 h.2)
      (refAt D (ofLex e).1 (upto D.n e) fun a => adm_upto D.n a (D.pos a) e h.1 h.2)
      (ofLex e).2 q (frozen R r g c (ofLex e).1)
  else 0

theorem refAt_off (e : ℝ ×ₗ ι) (h0 : 0 ≤ (ofLex e).1) (h1 : (ofLex e).1 ≤ 1) (a : ι)
    (ha : a ≠ (ofLex e).2) :
    (refAt D (ofLex e).1 (before D.n e) fun a => adm_before D.n a (D.pos a) e h0 h1).toFun a =
      (refAt D (ofLex e).1 (upto D.n e) fun a => adm_upto D.n a (D.pos a) e h0 h1).toFun a := by
  refine Subtype.ext ?_
  show (D.β a (before D.n e a), (before D.n e a : ℝ) / D.n a,
      ((before D.n e a : ℝ) + 1) / D.n a) =
    (D.β a (upto D.n e a), (upto D.n e a : ℝ) / D.n a, ((upto D.n e a : ℝ) + 1) / D.n a)
  rw [before_eq_upto D.n e a ha]

theorem stepH_prop {q : ℕ} (c : HA.CechCochains (coG R r (E := E) g) V (q + 1))
    (hc : c ∈ HA.cechCocycles (coG R r (E := E) g) V (q + 1)) (e : ℝ ×ₗ ι)
    (h0 : 0 ≤ (ofLex e).1) (h1 : (ofLex e).1 ≤ 1) :
    stepH R r g D c e ∈ HA.cechAlt (coF R r (E := E) g) D.cover q ∧
    (∀ s : Fin (q + 1) → ι, (∀ j, s j ≠ (ofLex e).2) → stepH R r g D c e s = 0) ∧
    HA.cechD (coF R r (E := E) g) D.cover q (stepH R r g D c e) =
      HA.cechMap (𝟙 (coF R r (E := E) g).diagram)
          (refAt D (ofLex e).1 (upto D.n e) fun a => adm_upto D.n a (D.pos a) e h0 h1) (q + 1)
          (frozen R r g c (ofLex e).1) -
        HA.cechMap (𝟙 (coF R r (E := E) g).diagram)
          (refAt D (ofLex e).1 (before D.n e) fun a => adm_before D.n a (D.pos a) e h0 h1) (q + 1)
          (frozen R r g c (ofLex e).1) := by
  have halt := frozen_alt R r g c hc.1 (ofLex e).1
  have hz : frozen R r g c (ofLex e).1 ∈ HA.cechCocycles (coF R r (E := E) g)
      (momentCover V (ofLex e).1) (q + 1) :=
    ⟨halt, frozen_d R r g c hc.2 _⟩
  have h := onePoint_prism (coF R r (E := E) g)
    (refAt D (ofLex e).1 (before D.n e) fun a => adm_before D.n a (D.pos a) e h0 h1)
    (refAt D (ofLex e).1 (upto D.n e) fun a => adm_upto D.n a (D.pos a) e h0 h1)
    (ofLex e).2 (fun a ha => refAt_off D e h0 h1 a ha) q _ halt
  unfold stepH
  rw [dif_pos ⟨h0, h1⟩]
  exact ⟨h.1, h.2.1, h.2.2 hz⟩

/-- The total homotopy, on each tuple the sum over the events of its entries. -/
def totalH {q : ℕ} (c : HA.CechCochains (coG R r (E := E) g) V (q + 1)) :
    HA.CechCochains (coF R r (E := E) g) D.cover q :=
  fun s => ∑ e ∈ tupleEvents D.n s, stepH R r g D c e s

variable {q : ℕ} (c : HA.CechCochains (coG R r (E := E) g) V (q + 1))
  (hc : c ∈ HA.cechCocycles (coG R r (E := E) g) V (q + 1))

include hc

theorem totalH_alt : totalH R r g D c ∈ HA.cechAlt (coF R r (E := E) g) D.cover q := by
  have hstep : ∀ (s : Fin (q + 1) → ι), ∀ e ∈ tupleEvents D.n s,
      stepH R r g D c e ∈ HA.cechAlt (coF R r (E := E) g) D.cover q := by
    intro s e he
    obtain ⟨i, hi⟩ := mem_tupleEvents D.n he
    have h := (mem_events D.n (D.pos _) hi).2
    exact (stepH_prop R r g D c hc e h.1 h.2).1
  refine ⟨fun s hs => ?_, fun σ s => ?_⟩
  · exact Finset.sum_eq_zero fun e he => (hstep s e he).1 s hs
  · have hev : tupleEvents D.n (s ∘ σ) = tupleEvents D.n s := by
      unfold tupleEvents
      congr 1
      ext a
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨σ i, hi⟩
      · rintro ⟨i, hi⟩
        exact ⟨σ.symm i, by rw [σ.apply_symm_apply, hi]⟩
    change ((coF R r (E := E) g).res _ _ _).hom
        (∑ e ∈ tupleEvents D.n (s ∘ σ), stepH R r g D c e (s ∘ σ)) =
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • ∑ e ∈ tupleEvents D.n s, stepH R r g D c e s
    rw [hev, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun e he => (hstep s e he).2 σ s

theorem totalH_d (t : Fin (q + 2) → ι) (y : X) (hy : y ∈ HA.cechPatch D.cover t) :
    evF R r g (HA.cechPatch D.cover t) y hy
        (HA.cechD (coF R r (E := E) g) D.cover q (totalH R r g D c) t) =
      vt R r g D c t (fun a => D.n a - 1) y 1 - vt R r g D c t (fun _ => 0) y 0 := by
  have hrange : ∀ e ∈ tupleEvents D.n t, 0 ≤ (ofLex e).1 ∧ (ofLex e).1 ≤ 1 := fun e he => by
    obtain ⟨i, hi⟩ := mem_tupleEvents D.n he
    exact (mem_events D.n (D.pos _) hi).2
  set H' : HA.CechCochains (coF R r (E := E) g) D.cover q :=
    ∑ e ∈ tupleEvents D.n t, stepH R r g D c e with hH'
  have hface : ∀ i : Fin (q + 2),
      totalH R r g D c (t ∘ i.succAbove) = H' (t ∘ i.succAbove) := by
    intro i
    rw [hH', Finset.sum_apply]
    refine Finset.sum_subset (fun e he => ?_) (fun e he hne => ?_)
    · obtain ⟨j, hj⟩ := mem_tupleEvents D.n he
      exact events_subset_tupleEvents D.n t (i.succAbove j) hj
    · obtain ⟨h0, h1⟩ := hrange e he
      refine (stepH_prop R r g D c hc e h0 h1).2.1 _ fun j hj => hne ?_
      obtain ⟨k, hk⟩ := mem_tupleEvents D.n he
      have h2 := (mem_events D.n (D.pos _) hk).1
      refine events_subset_tupleEvents D.n (t ∘ i.succAbove) j ?_
      have h3 : (t ∘ i.succAbove) j = t k := hj.trans h2
      rw [h3]
      exact hk
  have hD : HA.cechD (coF R r (E := E) g) D.cover q (totalH R r g D c) t =
      HA.cechD (coF R r (E := E) g) D.cover q H' t := by
    have hL : ∀ z : HA.CechCochains (coF R r (E := E) g) D.cover q,
        HA.cechD (coF R r (E := E) g) D.cover q z t =
          ∑ i : Fin (q + 2), ((-1 : ℤ) ^ (i : ℕ)) •
            ((coF R r (E := E) g).res (HA.cechPatch D.cover (t ∘ i.succAbove))
              (HA.cechPatch D.cover t) (HA.cechPatch_le_comp D.cover t i.succAbove)).hom
              (z (t ∘ i.succAbove)) := fun _ => rfl
    rw [hL, hL]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hface i]
  rw [hD, hH', map_sum, Finset.sum_apply, map_sum, ← sum_events R r g D c t y hy]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨h0, h1⟩ := hrange e he
  rw [(stepH_prop R r g D c hc e h0 h1).2.2, Pi.sub_apply, map_sub, evF_frozen, evF_frozen]

omit hc in
theorem totalH_vanishing (Vsub : Set V.ι) (Wsub : Set ι)
    (hsub : ∀ a ∈ Wsub, ∀ k, D.β a k ∈ Vsub)
    (hv : c ∈ relVanishing (coG R r (E := E) g) V Vsub (q + 1)) :
    totalH R r g D c ∈ relVanishing (coF R r (E := E) g) D.cover Wsub q := by
  intro s hs
  refine Finset.sum_eq_zero fun e _ => ?_
  unfold stepH
  split_ifs with h
  · refine prism_vanishing _ _ _ _ q _ {x | momentIdx x ∈ Vsub} (fun u hu => ?_) s
      (fun i => hsub _ (hs i) _) (fun i => hsub _ (hs i) _)
    show ((coF R r (E := E) g).res _ _ _).hom (((coPhi R r g _).app _).hom
      (c (fun i => momentIdx (u i)))) = 0
    rw [hv (fun i => momentIdx (u i)) (fun i => hu i), map_zero, map_zero]
  · rfl

end Compare

/-- §5.3 homotopy invariance of relative Čech cohomology with local orientation coefficients. -/
theorem proved :
    ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] (r : ℕ) (E : B → Type)
      [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
      [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
      [∀ x, TopologicalSpace (E x)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E],
      ∀ (X : Type) [TopologicalSpace X] [MetrizableSpace X] (g : C(X, B)) (A : Opens X)
        (A' : Opens (X × ℝ)) (hA : ∀ x ∈ A, ∀ t ∈ Set.Icc (0 : ℝ) 1, (x, t) ∈ A') (p : ℕ)
        (τ : RelCechH (orientationAlong R r (E := E)
          (g.comp (⟨Prod.fst, continuous_fst⟩ : C(X × ℝ, X)))) A' p),
        relPull (⟨fun x => (x, (0 : ℝ)), continuous_id.prod_mk continuous_const⟩ : C(X, X × ℝ))
          (A := A) (A' := A') (F := orientationAlong R r (E := E) g)
          (G := orientationAlong R r (E := E)
            (g.comp (⟨Prod.fst, continuous_fst⟩ : C(X × ℝ, X))))
          (fun x hx => hA x hx 0 ⟨le_rfl, zero_le_one⟩)
          (orientationPull R r (E := E) (g.comp (⟨Prod.fst, continuous_fst⟩ : C(X × ℝ, X)))
            (⟨fun x => (x, (0 : ℝ)), continuous_id.prod_mk continuous_const⟩ : C(X, X × ℝ))) p τ =
        relPull (⟨fun x => (x, (1 : ℝ)), continuous_id.prod_mk continuous_const⟩ : C(X, X × ℝ))
          (A := A) (A' := A') (F := orientationAlong R r (E := E) g)
          (G := orientationAlong R r (E := E)
            (g.comp (⟨Prod.fst, continuous_fst⟩ : C(X × ℝ, X))))
          (fun x hx => hA x hx 1 ⟨zero_le_one, le_rfl⟩)
          (orientationPull R r (E := E) (g.comp (⟨Prod.fst, continuous_fst⟩ : C(X × ℝ, X)))
            (⟨fun x => (x, (1 : ℝ)), continuous_id.prod_mk continuous_const⟩ :
              C(X, X × ℝ))) p τ := by
  intro R _ B _ r E _ _ _ _ _ _ X _ _ g A A' hA p τ
  have h0A : ∀ x ∈ A, inc X 0 x ∈ A' := fun x hx => hA x hx 0 ⟨le_rfl, zero_le_one⟩
  have h1A : ∀ x ∈ A, inc X 1 x ∈ A' := fun x hx => hA x hx 1 ⟨zero_le_one, le_rfl⟩
  suffices H : ∀ z ∈ relZ (coG R r (E := E) g) A' p,
      relPullAmbient (inc X 0) h0A (coPhi R r g 0) p z -
        relPullAmbient (inc X 1) h1A (coPhi R r g 1) p z ∈ relB (coF R r (E := E) g) A p by
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ τ
    exact (Submodule.Quotient.eq _).mpr (H z hz)
  have key : relZ (coG R r (E := E) g) A' p ≤ (relB (coF R r (E := E) g) A p).comap
      (relPullAmbient (inc X 0) h0A (coPhi R r g 0) p -
        relPullAmbient (inc X 1) h1A (coPhi R r g 1) p) := by
    refine iSup_le fun V => ?_
    rintro _ ⟨c, hc, rfl⟩
    rw [Submodule.mem_comap, LinearMap.sub_apply, relPullAmbient_in, relPullAmbient_in]
    -- the thin pair cover
    have thin : ∀ a : X ⊕ ↥(A : Set X), ∃ (n : ℕ) (U : Set X) (β : ℕ → V.cover.ι),
        0 < n ∧ IsOpen U ∧ Sum.elim id Subtype.val a ∈ U ∧
        (∀ k < n, ∀ y ∈ U, ∀ s ∈ Set.Icc ((k : ℝ) / n) (((k : ℝ) + 1) / n),
          (y, s) ∈ V.cover.set (β k)) ∧
        (a ∈ Set.range (Sum.inr : ↥(A : Set X) → X ⊕ ↥(A : Set X)) →
          U ⊆ A ∧ ∀ k, β k ∈ V.sub) := by
      rintro (x | ⟨x, hx⟩)
      · obtain ⟨n, U, β, hn, hU, hx, h⟩ := exists_thin (fun i => (V.cover.set i : Set (X × ℝ)))
          (fun i => (V.cover.set i).2) x (fun s _ => V.cover.covers (x, s))
        refine ⟨n, U, β, hn, hU, hx, h, ?_⟩
        rintro ⟨a, ha⟩
        exact absurd ha Sum.inr_ne_inl
      · obtain ⟨n, U, β, hn, hU, hxU, h⟩ := exists_thin
          (fun i : V.sub => (V.cover.set i.1 : Set (X × ℝ))) (fun i => (V.cover.set i.1).2) x
          (fun s hs => by
            obtain ⟨a, ha, h⟩ := V.sub_covers (x, s) (hA x hx s hs)
            exact ⟨⟨a, ha⟩, h⟩)
        refine ⟨n, U ∩ A, fun k => (β k).1, hn, hU.inter A.2, ⟨hxU, hx⟩,
          fun k hk y hy s hs => h k hk y hy.1 s hs, fun _ => ⟨Set.inter_subset_right,
            fun k => (β k).2⟩⟩
    choose n U β hn hU hmem hthin hsub using thin
    let D : Thin V.cover (X ⊕ ↥(A : Set X)) :=
      { n := n
        U := fun a => ⟨U a, hU a⟩
        β := β
        covers := fun y => ⟨Sum.inl y, hmem (Sum.inl y)⟩
        pos := hn
        thin := hthin }
    letI : LinearOrder (X ⊕ ↥(A : Set X)) := linearOrderOfSTO WellOrderingRel
    let W : PairCover X A :=
      { cover := D.cover
        sub := Set.range (Sum.inr : ↥(A : Set X) → X ⊕ ↥(A : Set X))
        sub_le := by
          rintro a ha
          exact (hsub a ha).1
        sub_covers := fun x hx => ⟨Sum.inr ⟨x, hx⟩, ⟨_, rfl⟩, hmem (Sum.inr ⟨x, hx⟩)⟩ }
    have hsubV : ∀ a ∈ W.sub, ∀ k, D.β a k ∈ V.sub := fun a ha => (hsub a ha).2
    -- the maps to the two preimage covers
    have ends : ∀ (s : ℝ) (hsA : ∀ x ∈ A, inc X s x ∈ A') (k : X ⊕ ↥(A : Set X) → ℕ),
        (∀ a, Adm D.n a (k a) s) →
        ∃ m : PairCoverMap (ContinuousMap.id X) (PairCover.comap (inc X s) hsA V) W,
          ∀ a, (PairCover.comapMap (inc X s) hsA V).toFun (m.toFun a) = D.β a (k a) := by
      intro s hsA k hk
      have hin : ∀ (a) (y : X), y ∈ D.U a → inc X s y ∈ V.cover.set (D.β a (k a)) :=
        fun a y hy => D.thin a (k a) (hk a).1 y hy s (hk a).2
      let f : X ⊕ ↥(A : Set X) → (PairCover.comap (inc X s) hsA V).cover.ι := fun a =>
        if h : a ∈ W.sub then Sum.inr ⟨D.β a (k a), hsubV a h _⟩ else Sum.inl (D.β a (k a))
      have hle : ∀ a, W.cover.set a ≤
          preOpen (ContinuousMap.id X) ((PairCover.comap (inc X s) hsA V).cover.set (f a)) := by
        intro a y hy
        show y ∈ (PairCover.comap (inc X s) hsA V).cover.set (f a)
        by_cases h : a ∈ W.sub
        · have e : f a = Sum.inr ⟨D.β a (k a), hsubV a h _⟩ := dif_pos h
          rw [e]
          exact ⟨hin a y hy, W.sub_le a h hy⟩
        · have e : f a = Sum.inl (D.β a (k a)) := dif_neg h
          rw [e]
          exact hin a y hy
      have hmaps : ∀ a ∈ W.sub, f a ∈ (PairCover.comap (inc X s) hsA V).sub := by
        intro a h
        have e : f a = Sum.inr ⟨D.β a (k a), hsubV a h _⟩ := dif_pos h
        rw [e]
        exact ⟨_, rfl⟩
      refine ⟨⟨f, hle, hmaps⟩, fun a => ?_⟩
      show (PairCover.comapMap (inc X s) hsA V).toFun (f a) = _
      by_cases h : a ∈ W.sub
      · have e : f a = Sum.inr ⟨D.β a (k a), hsubV a h _⟩ := dif_pos h
        rw [e]
        rfl
      · have e : f a = Sum.inl (D.β a (k a)) := dif_neg h
        rw [e]
        rfl
    have adm0 : ∀ a, Adm D.n a 0 0 := fun a =>
      ⟨hn a, by rw [Nat.cast_zero, zero_div], by
        rw [Nat.cast_zero, zero_add]
        exact div_nonneg zero_le_one (Nat.cast_nonneg _)⟩
    have adm1 : ∀ a, Adm D.n a (D.n a - 1) 1 := by
      intro a
      have hpos : (0 : ℝ) < D.n a := Nat.cast_pos.mpr (hn a)
      have hcast : ((D.n a - 1 : ℕ) : ℝ) + 1 = D.n a := by
        have : D.n a - 1 + 1 = D.n a := by
          have := D.pos a
          omega
        exact_mod_cast this
      refine ⟨by have := D.pos a; omega, ?_, ?_⟩
      · rw [div_le_one hpos]
        linarith
      · rw [hcast, div_self hpos.ne']
    obtain ⟨m0, hm0⟩ := ends 0 h0A (fun _ => 0) adm0
    obtain ⟨m1, hm1⟩ := ends 1 h1A (fun a => D.n a - 1) adm1
    set z0 := (PairCover.comapMap (inc X 0) h0A V).pull (coPhi R r g 0) p c with hz0
    set z1 := (PairCover.comapMap (inc X 1) h1A V).pull (coPhi R r g 1) p c with hz1
    have hz0c : z0 ∈ relCocycles (coF R r (E := E) g) (PairCover.comap (inc X 0) h0A V) p :=
      PairCoverMap.pull_cocycles _ _ p c hc
    have hz1c : z1 ∈ relCocycles (coF R r (E := E) g) (PairCover.comap (inc X 1) h1A V) p :=
      PairCoverMap.pull_cocycles _ _ p c hc
    set u0 := m0.pull (idCoeff (coF R r (E := E) g)) p z0 with hu0
    set u1 := m1.pull (idCoeff (coF R r (E := E) g)) p z1 with hu1
    have hval : ∀ (s : ℝ) (hsA : ∀ x ∈ A, inc X s x ∈ A') (k : X ⊕ ↥(A : Set X) → ℕ)
        (hk : ∀ a, Adm D.n a (k a) s)
        (m : PairCoverMap (ContinuousMap.id X) (PairCover.comap (inc X s) hsA V) W)
        (hm : ∀ a, (PairCover.comapMap (inc X s) hsA V).toFun (m.toFun a) = D.β a (k a))
        (t : Fin (p + 1) → X ⊕ ↥(A : Set X)) (y : X) (hy : y ∈ HA.cechPatch W.cover t),
        evF R r g (HA.cechPatch W.cover t) y hy
            (m.pull (idCoeff (coF R r (E := E) g)) p
              ((PairCover.comapMap (inc X s) hsA V).pull (coPhi R r g s) p c) t) =
          vt R r g D c t k y s := by
      intro s hsA k hk m hm t y hy
      have e : (PairCover.comapMap (inc X s) hsA V).toFun ∘ (m.toFun ∘ t) =
          fun i => D.β (t i) (k (t i)) := funext fun i => hm (t i)
      have h : (y, s) ∈ HA.cechPatch V.cover
          ((PairCover.comapMap (inc X s) hsA V).toFun ∘ (m.toFun ∘ t)) := by
        rw [e]
        exact fun i => D.thin (t i) (k (t i)) (hk _).1 y (hy i) s (hk _).2
      have e' : vt R r g D c t k y s = val R r g c
          ((PairCover.comapMap (inc X s) hsA V).toFun ∘ (m.toFun ∘ t)) y s := by
        rw [e]
        rfl
      rw [e']
      unfold val
      rw [dif_pos h]
      rfl
    have hdiff : u0 - u1 ∈ relCoboundaries (coF R r (E := E) g) W p := by
      cases p with
      | zero =>
        refine (Submodule.mem_bot R).mpr (funext fun t => ?_)
        rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
        refine ext_evF R r g fun y hy => ?_
        rw [hu0, hu1, hz0, hz1, hval 0 h0A _ adm0 m0 hm0 t y hy,
          hval 1 h1A _ adm1 m1 hm1 t y hy]
        have hsum := sum_events R r g D c t y hy
        have hzero : ∑ e ∈ tupleEvents D.n t, (vt R r g D c t (upto D.n e) y (ofLex e).1 -
            vt R r g D c t (before D.n e) y (ofLex e).1) = 0 := by
          refine Finset.sum_eq_zero fun e he => ?_
          obtain ⟨i, hi⟩ := mem_tupleEvents D.n he
          have hr := (mem_events D.n (D.pos _) hi).2
          rw [sub_eq_zero]
          refine val_cocycle_zero R r g c hc.1.2 _ _ y _ (fun j => ?_) (fun j => ?_)
          · have ha := adm_upto D.n (t j) (D.pos _) e hr.1 hr.2
            exact D.thin (t j) _ ha.1 y (hy j) _ ha.2
          · have ha := adm_before D.n (t j) (D.pos _) e hr.1 hr.2
            exact D.thin (t j) _ ha.1 y (hy j) _ ha.2
        rw [hzero] at hsum
        exact (sub_eq_zero.mp hsum.symm).symm
      | succ q =>
        have hH : totalH R r g D c ∈ HA.cechAlt (coF R r (E := E) g) W.cover q ⊓
            relVanishing (coF R r (E := E) g) W.cover W.sub q :=
          ⟨totalH_alt R r g D c hc.1, totalH_vanishing R r g D c V.sub W.sub hsubV hc.2⟩
        have hd : HA.cechD (coF R r (E := E) g) W.cover q (totalH R r g D c) = u1 - u0 := by
          funext t
          refine ext_evF R r g fun y hy => ?_
          rw [Pi.sub_apply, map_sub, hu0, hu1, hz0, hz1, hval 0 h0A _ adm0 m0 hm0 t y hy,
            hval 1 h1A _ adm1 m1 hm1 t y hy]
          exact totalH_d R r g D c hc.1 t y hy
        refine Submodule.mem_map.mpr ⟨-totalH R r g D c, neg_mem hH, ?_⟩
        rw [map_neg, hd, neg_sub]
    -- assemble the relations
    have rel : ∀ (s : ℝ) (hsA : ∀ x ∈ A, inc X s x ∈ A')
        (m : PairCoverMap (ContinuousMap.id X) (PairCover.comap (inc X s) hsA V) W)
        (z : HA.CechCochains (coF R r (E := E) g) (PairCover.comap (inc X s) hsA V).cover p),
        z ∈ relCocycles (coF R r (E := E) g) (PairCover.comap (inc X s) hsA V) p →
        relIn (coF R r (E := E) g) A p W (m.pull (idCoeff (coF R r (E := E) g)) p z) -
          relIn (coF R r (E := E) g) A p (PairCover.comap (inc X s) hsA V) z ∈
            relB (coF R r (E := E) g) A p := fun s hsA m z hz =>
      Submodule.mem_sup_right (Submodule.subset_span ⟨_, _, m, z, hz, rfl⟩)
    have hW : relIn (coF R r (E := E) g) A p W (u0 - u1) ∈ relB (coF R r (E := E) g) A p :=
      Submodule.mem_sup_left (Submodule.mem_iSup_of_mem W ⟨_, hdiff, rfl⟩)
    have h0 := rel 0 h0A m0 z0 hz0c
    have h1 := rel 1 h1A m1 z1 hz1c
    have hsum := add_mem (sub_mem h1 h0) hW
    rw [map_sub, ← hu0, ← hu1] at *
    refine (congrArg (· ∈ relB (coF R r (E := E) g) A p) ?_).mp hsum
    abel
  intro z hz
  exact key hz

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Homotopy
