import ImplicitAtlas.Impl.Full.FA.CofibrantFlow.Replacement
import ImplicitAtlas.Impl.Full.FA.FModuleStrata.Precedence
import ImplicitAtlas.Specs.Full.FA.PosetOfStrata

/-!
# The factor order `≺_W` is well founded (Pardon, Definition 7.4.5, p. 61)

A factor of an element of `S_W(σ,p,q)` which differs from `(σ,p,q)` strictly precedes it in the
order of Definition 7.1.3 (`precedes_of_factorPrec`).  The order of Definition 7.1.3 is not well
founded on its own, since actions are real numbers, so finiteness of `S_W(σ,p,q)` is used: a
factor of the same dimension as `(σ,p,q)` occupies the whole simplex, and a choice for it can be
put back into the ambient choice by products with the two composites of the stationary factors
before and after it (`factor_trans`).  Hence the predecessors of the same dimension form a finite
set which strictly shrinks along `≺_W`.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA.CofibrantExists

open CategoryTheory MonoidalCategory Limits ImplicitAtlas.Full.FA

universe v u

variable {Z : SemiBase} {P : Generators Z} {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem precedes_irrefl (t : FlowTriple P) : ¬ precedes t t := by
  rintro (⟨h, -⟩ | ⟨-, -, -, h | h⟩)
  · exact lt_irrefl _ h
  · exact lt_irrefl _ h
  · exact lt_irrefl _ h

theorem precedes_dim {s t : FlowTriple P} (h : precedes s t) : s.n < t.n ∨ s.n = t.n := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · exact .inl h
  · exact .inr (congrArg Sigma.fst h)

theorem precedes_trans {s t u : FlowTriple P} (h₁ : precedes s t) (h₂ : precedes t u) :
    precedes s u := by
  rcases s with ⟨sn, sσ, sp, sq, sa⟩
  rcases t with ⟨tn, tσ, tp, tq, ta⟩
  rcases u with ⟨un, uσ, up, uq, ua⟩
  rcases h₁ with ⟨hn, f, hf, e⟩ | ⟨e, hp, hq, hs⟩
  · dsimp only at hn e
    rcases h₂ with ⟨hn', g, hg, e'⟩ | ⟨e', -⟩
    · dsimp only at hn' e'
      refine .inl ⟨lt_trans hn hn', g ∘ f, hg.comp hf, ?_⟩
      exact e.trans ((congrArg (fun x : Z.cell tn => Z.face x f hf) e').trans
        (Z.face_comp uσ g hg f hf))
    · obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp e'
      dsimp only at h1 h2
      subst h1
      obtain rfl := eq_of_heq h2
      exact .inl ⟨hn, f, hf, e⟩
  · obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp e
    dsimp only at h1 h2
    subst h1
    obtain rfl := eq_of_heq h2
    rcases h₂ with ⟨hn', g, hg, e'⟩ | ⟨e', hp', hq', -⟩
    · exact .inl ⟨hn', g, hg, e'⟩
    · refine .inr ⟨e', le_trans hp' hp, le_trans hq hq', ?_⟩
      rcases hs with h | h
      · exact .inl (lt_of_le_of_lt hp' h)
      · exact .inr (lt_of_lt_of_le h hq')

/-- A factor of an element of `S_W(t)` is `t` itself or strictly precedes `t`. -/
theorem factor_eq_or_precedes (W : FModule C P) {t : FlowTriple P} (s : FModule.Strata W t)
    (i : Fin s.1.m) : s.1.factor i = t ∨ precedes (s.1.factor i) t := by
  by_cases hm : 2 ≤ s.1.m
  · exact .inr (FModule.Strata.factor_precedes W s hm i)
  have hi := i.isLt
  have h0 : i.castSucc = 0 := Fin.ext (by rw [Fin.coe_castSucc, Fin.val_zero]; omega)
  have h1 : i.succ = Fin.last s.1.m := Fin.ext (by rw [Fin.val_succ, Fin.val_last]; omega)
  have hn : (s.1.factor i).n = s.1.ell := by
    show (s.1.a i.succ).val - (s.1.a i.castSucc).val = s.1.ell
    rw [h0, h1, s.1.a_first, s.1.a_last, Fin.val_last, Fin.val_zero, Nat.sub_zero]
  have hle : s.1.ell ≤ t.n := by
    have := Fintype.card_le_of_injective s.1.j s.1.j_mono.injective
    simpa using this
  rcases hle.eq_or_lt with h | h
  · left
    have hc : s.1.codim = 0 := by
      unfold FlowFactors.codim
      omega
    have key : ∀ w : FlowFactors t, w = FlowFactors.top t → ∀ j : Fin w.m, w.factor j = t := by
      rintro w rfl j
      exact FlowFactors.top_factor t j
    exact key s.1 ((FlowFactors.codim_eq_zero_iff s.1).mp hc) i
  · right
    exact .inl ⟨by rw [hn]; exact h, (s.1.pos i).emb, (s.1.pos i).strict, rfl⟩

theorem precedes_of_factorPrec (W : FModule C P) {s t : FlowTriple P} (h : W.factorPrec s t) :
    precedes s t := by
  obtain ⟨hne, d, ⟨a, rfl⟩, i, hi⟩ := h
  have e : a.1.factor i = s := hi
  subst e
  exact (factor_eq_or_precedes W a i).resolve_left hne

theorem exists_of_factorPrec (W : FModule C P) {s t : FlowTriple P} (h : W.factorPrec s t) :
    ∃ (a : FModule.Strata W t) (i : Fin a.1.m), a.1.factor i = s := by
  obtain ⟨-, d, ⟨a, rfl⟩, i, hi⟩ := h
  exact ⟨a, i, hi⟩

/-- The factors of the non-top strata differ from the triple itself. -/
theorem factor_ne_of_boundary (W : FModule C P) {u : FlowTriple P} (hu : W.Supp u)
    (s : FModule.Strata.Boundary W u hu) (j : Fin s.1.1.m) : s.1.1.factor j ≠ u := by
  intro e
  by_cases hm : 2 ≤ s.1.1.m
  · have h := FModule.Strata.factor_precedes W s.1 hm j
    rw [e] at h
    exact precedes_irrefl u h
  apply s.2
  apply (FModule.Strata.codim_eq_zero_iff W u hu s.1).mp
  show s.1.1.codim = 0
  have hj := j.isLt
  have h0 : j.castSucc = 0 := Fin.ext (by rw [Fin.coe_castSucc, Fin.val_zero]; omega)
  have h1 : j.succ = Fin.last s.1.1.m := Fin.ext (by rw [Fin.val_succ, Fin.val_last]; omega)
  have hn : (s.1.1.factor j).n = s.1.1.ell := by
    show (s.1.1.a j.succ).val - (s.1.1.a j.castSucc).val = s.1.1.ell
    rw [h0, h1, s.1.1.a_first, s.1.1.a_last, Fin.val_last, Fin.val_zero, Nat.sub_zero]
  rw [e] at hn
  unfold FlowFactors.codim
  omega

/-! ## Stationary composites -/

theorem vertex_point (w : Z.cell 0) : Z.vertex w = w := by
  show Z.face w (fun _ => 0) (strictMono_fin_one _) = w
  have e : (fun _ => 0 : Fin 1 → Fin 1) = id := funext fun _ => Subsingleton.elim _ _
  have key : ∀ (f : Fin 1 → Fin 1) (hf : StrictMono f), f = id → Z.face w f hf = w := by
    rintro f hf rfl
    exact Z.face_id w
  exact key _ _ e

theorem lastVertex_point (w : Z.cell 0) : Z.lastVertex w = w := vertex_point w

theorem sigma_face_zero {m n : ℕ} (σ : Z.cell n) (f : Fin (m + 1) → Fin (n + 1))
    (hf : StrictMono f) (w : Fin (n + 1)) (hm : m = 0) (h0 : f 0 = w) :
    (⟨m, Z.face σ f hf⟩ : Σ l, Z.cell l) = ⟨0, Z.vertexAt σ w⟩ := by
  subst hm
  have e : f = fun _ => w := funext fun i => by
    have hi : i = 0 := Fin.ext (by have := i.isLt; rw [Fin.val_zero]; omega)
    rw [hi, h0]
  subst e
  rfl

/-- The support is closed under composition of stationary triples at one vertex. -/
theorem supp_comp_zero (W : FModule C P) {T A B : FlowTriple P} (hT : T.n = 0)
    (hA : A.underlying = T.underlying) (hB : B.underlying = T.underlying)
    (hp : (⟨_, A.p⟩ : P.total) = ⟨_, T.p⟩) (hm : (⟨_, A.q⟩ : P.total) = ⟨_, B.p⟩)
    (hq : (⟨_, B.q⟩ : P.total) = ⟨_, T.q⟩) (sA : W.Supp A) (sB : W.Supp B) : W.Supp T := by
  have hAn : A.n = 0 := (congrArg Sigma.fst hA).trans hT
  have hBn : B.n = 0 := (congrArg Sigma.fst hB).trans hT
  have hv : Z.lastVertex A.σ = Z.vertexAt T.σ 0 := by
    refine (congrArg (fun y : Σ n, Z.cell n => Z.lastVertex y.2) hA).trans ?_
    have e : Fin.last T.n = (0 : Fin (T.n + 1)) :=
      Fin.ext (by simp only [Fin.val_last, Fin.val_zero]; exact hT)
    exact congrArg (Z.vertexAt T.σ) e
  obtain ⟨q0, hq0⟩ : ∃ q0 : P.gen (Z.vertexAt T.σ 0), (⟨_, q0⟩ : P.total) = ⟨_, A.q⟩ :=
    ⟨cast (congrArg P.gen hv) A.q, FlowFactors.total_cast hv A.q⟩
  have hl : 0 < (0 : Fin (T.n + 1)).val ∨ P.action _ T.p < P.action _ q0 := by
    refine .inr ?_
    rw [← total_action hp, total_action hq0]
    exact A.allowed.resolve_left (by omega)
  have hr : (0 : Fin (T.n + 1)).val < T.n ∨ P.action _ q0 < P.action _ T.q := by
    refine .inr ?_
    rw [total_action (hq0.trans hm), ← total_action hq]
    exact B.allowed.resolve_left (by omega)
  have eL : T.left 0 q0 hl = A := by
    refine FlowTriple.ext_total ?_ ((T.left_p_total 0 q0 hl).trans hp.symm)
      ((T.left_q_total 0 q0 hl).trans hq0)
    refine Eq.trans ?_ hA.symm
    exact face_sigma_of_full T.σ (leftPos 0).emb (leftPos 0).strict hT.symm (fun _ => rfl)
  have eR : T.right 0 q0 hr = B := by
    refine FlowTriple.ext_total ?_ ((T.right_p_total 0 q0 hr).trans (hq0.trans hm))
      ((T.right_q_total 0 q0 hr).trans hq.symm)
    refine Eq.trans ?_ hB.symm
    exact face_sigma_of_full T.σ (rightPos 0).emb (rightPos 0).strict (Nat.sub_zero _)
      (fun x => Nat.zero_add _)
  refine FModule.Supp.prod T 0 q0 hl hr ?_ ?_
  · rw [eL]; exact sA
  · rw [eR]; exact sB

/-- A factor whose two breakpoints coincide is a stationary triple at that vertex. -/
theorem stationary_factor {t : FlowTriple P} (w : FlowFactors t) (i : Fin w.m)
    (c : Fin (w.ell + 1)) (h₀ : w.a i.castSucc = c) (h₁ : w.a i.succ = c)
    (x : Fin (t.n + 1)) (hx : w.j c = x) :
    (w.factor i).underlying = ⟨0, Z.vertexAt t.σ x⟩ := by
  refine sigma_face_zero t.σ (w.pos i).emb (w.pos i).strict x ?_ ?_
  · show (w.a i.succ).val - (w.a i.castSucc).val = 0
    rw [h₀, h₁, Nat.sub_self]
  · rw [w.pos_first, h₀, hx]

/-- The composite of the stationary factors before a breakpoint which is still at vertex `0`. -/
theorem supp_prefix (W : FModule C P) {t : FlowTriple P} (a : FModule.Strata W t) :
    ∀ (l : ℕ) (hl : l < a.1.m), a.1.a ⟨l + 1, by omega⟩ = 0 →
      ∃ T : FlowTriple P, W.Supp T ∧ T.underlying = ⟨0, Z.vertexAt t.σ 0⟩ ∧
        (⟨_, T.p⟩ : P.total) = ⟨_, t.p⟩ ∧
        (⟨_, T.q⟩ : P.total) = ⟨_, a.1.label ⟨l + 1, by omega⟩⟩ := by
  intro l
  induction l with
  | zero =>
    intro hl h
    let i : Fin a.1.m := ⟨0, hl⟩
    have h₁ : a.1.a i.succ = 0 := h
    have h₀ : a.1.a i.castSucc = 0 := a.1.a_first
    refine ⟨a.1.factor i, a.2 i, stationary_factor a.1 i 0 h₀ h₁ 0 a.1.j_first, ?_, ?_⟩
    · exact (a.1.factor_p_total i).trans a.1.label_first
    · exact a.1.factor_q_total i
  | succ l ih =>
    intro hl h
    have h' : a.1.a ⟨l + 1, by omega⟩ = 0 := by
      have mono : a.1.a ⟨l + 1, by omega⟩ ≤ a.1.a ⟨l + 1 + 1, by omega⟩ :=
        a.1.a_mono (Fin.mk_le_mk.mpr (by omega))
      rw [h] at mono
      exact le_antisymm mono (Fin.zero_le _)
    obtain ⟨A, sA, uA, pA, qA⟩ := ih (by omega) h'
    let i : Fin a.1.m := ⟨l + 1, hl⟩
    have h₀ : a.1.a i.castSucc = 0 := h'
    have h₁ : a.1.a i.succ = 0 := h
    have uB := stationary_factor a.1 i 0 h₀ h₁ 0 a.1.j_first
    have pB : (⟨_, (a.1.factor i).p⟩ : P.total) = ⟨_, a.1.label ⟨l + 1, by omega⟩⟩ :=
      a.1.factor_p_total i
    have qB : (⟨_, (a.1.factor i).q⟩ : P.total) = ⟨_, a.1.label ⟨l + 1 + 1, by omega⟩⟩ :=
      a.1.factor_q_total i
    have hv : Z.vertexAt t.σ (a.1.j (a.1.a ⟨l + 1 + 1, by omega⟩)) =
        Z.lastVertex (Z.vertexAt t.σ 0) := by
      rw [h, a.1.j_first, lastVertex_point]
    have hAn : A.n = 0 := congrArg Sigma.fst uA
    have hBn : (a.1.factor i).n = 0 := congrArg Sigma.fst uB
    have lt : P.action _ t.p < P.action _ (a.1.label ⟨l + 1 + 1, by omega⟩) := by
      have h1 := A.allowed.resolve_left (by omega)
      have h2 := (a.1.factor i).allowed.resolve_left (by omega)
      exact lt_trans (lt_of_eq_of_lt (total_action pA).symm (h1.trans_eq (total_action qA)))
        (lt_of_eq_of_lt (total_action pB).symm (h2.trans_eq (total_action qB)))
    have hp : Z.vertex t.σ = Z.vertex (Z.vertexAt t.σ 0) :=
      (vertex_point (Z.vertexAt t.σ 0)).symm
    obtain ⟨T, uT, pT, qT⟩ : ∃ T : FlowTriple P, T.underlying = ⟨0, Z.vertexAt t.σ 0⟩ ∧
        (⟨_, T.p⟩ : P.total) = ⟨_, t.p⟩ ∧
        (⟨_, T.q⟩ : P.total) = ⟨_, a.1.label ⟨l + 1 + 1, by omega⟩⟩ :=
      ⟨FlowTriple.ofTotal (n := 0) (Z.vertexAt t.σ 0) ⟨Z.vertex t.σ, t.p⟩
        ⟨Z.vertexAt t.σ (a.1.j (a.1.a ⟨l + 1 + 1, by omega⟩)), a.1.label ⟨l + 1 + 1, by omega⟩⟩
        hp hv (.inr lt), rfl, FlowFactors.total_cast hp t.p,
        FlowFactors.total_cast hv (a.1.label ⟨l + 1 + 1, by omega⟩)⟩
    have hTn : T.n = 0 := congrArg Sigma.fst uT
    refine ⟨T, ?_, uT, pT, qT⟩
    exact supp_comp_zero W (A := A) (B := a.1.factor i) hTn (uA.trans uT.symm) (uB.trans uT.symm)
      (pA.trans pT.symm) (qA.trans pB.symm) (qB.trans qT.symm) sA (a.2 i)

/-- The composite of the stationary factors after a breakpoint already at the last vertex. -/
theorem supp_suffix (W : FModule C P) {t : FlowTriple P} (a : FModule.Strata W t) :
    ∀ (d l : ℕ) (hl : l + d + 1 = a.1.m), a.1.a ⟨l, by omega⟩ = Fin.last a.1.ell →
      ∃ T : FlowTriple P, W.Supp T ∧ T.underlying = ⟨0, Z.vertexAt t.σ (Fin.last t.n)⟩ ∧
        (⟨_, T.p⟩ : P.total) = ⟨_, a.1.label ⟨l, by omega⟩⟩ ∧
        (⟨_, T.q⟩ : P.total) = ⟨_, t.q⟩ := by
  intro d
  induction d with
  | zero =>
    intro l hl h
    let i : Fin a.1.m := ⟨l, by omega⟩
    have e : i.succ = Fin.last a.1.m := Fin.ext (by rw [Fin.val_succ, Fin.val_last]; exact hl)
    have h₀ : a.1.a i.castSucc = Fin.last a.1.ell := h
    have h₁ : a.1.a i.succ = Fin.last a.1.ell := by rw [e, a.1.a_last]
    refine ⟨a.1.factor i, a.2 i,
      stationary_factor a.1 i _ h₀ h₁ _ a.1.j_last, a.1.factor_p_total i, ?_⟩
    refine (a.1.factor_q_total i).trans ?_
    have hlast := a.1.label_last
    rw [← e] at hlast
    exact hlast
  | succ d ih =>
    intro l hl h
    have h' : a.1.a ⟨l + 1, by omega⟩ = Fin.last a.1.ell := by
      have mono : a.1.a ⟨l, by omega⟩ ≤ a.1.a ⟨l + 1, by omega⟩ :=
        a.1.a_mono (Fin.mk_le_mk.mpr (by omega))
      rw [h] at mono
      exact le_antisymm (Fin.le_last _) mono
    obtain ⟨B, sB, uB, pB, qB⟩ := ih (l + 1) (by omega) h'
    let i : Fin a.1.m := ⟨l, by omega⟩
    have h₀ : a.1.a i.castSucc = Fin.last a.1.ell := h
    have h₁ : a.1.a i.succ = Fin.last a.1.ell := h'
    have uA := stationary_factor a.1 i _ h₀ h₁ _ a.1.j_last
    have pA : (⟨_, (a.1.factor i).p⟩ : P.total) = ⟨_, a.1.label ⟨l, by omega⟩⟩ :=
      a.1.factor_p_total i
    have qA : (⟨_, (a.1.factor i).q⟩ : P.total) = ⟨_, a.1.label ⟨l + 1, by omega⟩⟩ :=
      a.1.factor_q_total i
    have hv : Z.vertexAt t.σ (a.1.j (a.1.a ⟨l, by omega⟩)) =
        Z.vertex (Z.vertexAt t.σ (Fin.last t.n)) := by
      rw [h, a.1.j_last, vertex_point]
    have hw : Z.lastVertex t.σ = Z.lastVertex (Z.vertexAt t.σ (Fin.last t.n)) :=
      (lastVertex_point (Z.vertexAt t.σ (Fin.last t.n))).symm
    have hAn : (a.1.factor i).n = 0 := congrArg Sigma.fst uA
    have hBn : B.n = 0 := congrArg Sigma.fst uB
    have lt : P.action _ (a.1.label ⟨l, by omega⟩) < P.action _ t.q := by
      have h1 := (a.1.factor i).allowed.resolve_left (by omega)
      have h2 := B.allowed.resolve_left (by omega)
      exact lt_trans (lt_of_eq_of_lt (total_action pA).symm (h1.trans_eq (total_action qA)))
        (lt_of_eq_of_lt (total_action pB).symm (h2.trans_eq (total_action qB)))
    obtain ⟨T, uT, pT, qT⟩ : ∃ T : FlowTriple P,
        T.underlying = ⟨0, Z.vertexAt t.σ (Fin.last t.n)⟩ ∧
        (⟨_, T.p⟩ : P.total) = ⟨_, a.1.label ⟨l, by omega⟩⟩ ∧
        (⟨_, T.q⟩ : P.total) = ⟨_, t.q⟩ :=
      ⟨FlowTriple.ofTotal (n := 0) (Z.vertexAt t.σ (Fin.last t.n))
        ⟨Z.vertexAt t.σ (a.1.j (a.1.a ⟨l, by omega⟩)), a.1.label ⟨l, by omega⟩⟩
        ⟨Z.lastVertex t.σ, t.q⟩ hv hw (.inr lt), rfl,
        FlowFactors.total_cast hv (a.1.label ⟨l, by omega⟩), FlowFactors.total_cast hw t.q⟩
    have hTn : T.n = 0 := congrArg Sigma.fst uT
    refine ⟨T, ?_, uT, pT, qT⟩
    exact supp_comp_zero W (A := a.1.factor i) (B := B) hTn (uA.trans uT.symm) (uB.trans uT.symm)
      (pA.trans pT.symm) (qA.trans pB.symm) (qB.trans qT.symm) (a.2 i) sB

/-! ## Putting a choice for a full factor back into the ambient choice -/

theorem factor_prepend (W : FModule C P) {u s T : FlowTriple P}
    (hus : s.underlying = u.underlying) (hq : (⟨_, s.q⟩ : P.total) = ⟨_, u.q⟩)
    (hT : T.underlying = ⟨0, Z.vertex u.σ⟩) (hTp : (⟨_, T.p⟩ : P.total) = ⟨_, u.p⟩)
    (hTq : (⟨_, T.q⟩ : P.total) = ⟨_, s.p⟩) (sT : W.Supp T)
    (b : FModule.Strata W s) (k : Fin b.1.m) :
    ∃ (c : FModule.Strata W u) (r : Fin c.1.m), c.1.factor r = b.1.factor k := by
  have hTn : T.n = 0 := congrArg Sigma.fst hT
  have hsn : s.n = u.n := congrArg Sigma.fst hus
  have hv : Z.vertex s.σ = Z.vertexAt u.σ 0 :=
    congrArg (fun y : Σ n, Z.cell n => Z.vertex y.2) hus
  obtain ⟨q0, hq0⟩ : ∃ q0 : P.gen (Z.vertexAt u.σ 0), (⟨_, q0⟩ : P.total) = ⟨_, s.p⟩ :=
    ⟨cast (congrArg P.gen hv) s.p, FlowFactors.total_cast hv s.p⟩
  have hl : 0 < (0 : Fin (u.n + 1)).val ∨ P.action _ u.p < P.action _ q0 := by
    refine .inr ?_
    rw [← total_action hTp, total_action (hq0.trans hTq.symm)]
    exact T.allowed.resolve_left (by omega)
  have hr : (0 : Fin (u.n + 1)).val < u.n ∨ P.action _ q0 < P.action _ u.q := by
    rcases s.allowed with h | h
    · left
      rw [Fin.val_zero]
      omega
    · right
      rw [total_action hq0, ← total_action hq]
      exact h
  have eL : u.left 0 q0 hl = T := by
    refine FlowTriple.ext_total ?_ ((u.left_p_total 0 q0 hl).trans hTp.symm)
      ((u.left_q_total 0 q0 hl).trans (hq0.trans hTq.symm))
    refine Eq.trans ?_ hT.symm
    exact sigma_face_zero u.σ (leftPos 0).emb (leftPos 0).strict 0 rfl rfl
  have eR : u.right 0 q0 hr = s := by
    refine FlowTriple.ext_total ?_ ((u.right_p_total 0 q0 hr).trans hq0)
      ((u.right_q_total 0 q0 hr).trans hq.symm)
    refine Eq.trans ?_ hus.symm
    exact face_sigma_of_full u.σ (rightPos 0).emb (rightPos 0).strict (Nat.sub_zero _)
      (fun x => Nat.zero_add _)
  have sL : W.Supp (u.left 0 q0 hl) := by rw [eL]; exact sT
  subst eR
  refine ⟨FModule.Strata.product W u 0 q0 hl hr (FModule.Strata.top W _ sL) b,
    ⟨1 + k.val, ?_⟩, ?_⟩
  · show 1 + k.val < 1 + b.1.m
    omega
  · exact FlowFactors.concat_factor_right u 0 q0 hl hr (FlowFactors.top _) b.1 _ k rfl

theorem factor_append (W : FModule C P) {u s T : FlowTriple P}
    (hus : s.underlying = u.underlying) (hp : (⟨_, s.p⟩ : P.total) = ⟨_, u.p⟩)
    (hT : T.underlying = ⟨0, Z.lastVertex u.σ⟩) (hTp : (⟨_, T.p⟩ : P.total) = ⟨_, s.q⟩)
    (hTq : (⟨_, T.q⟩ : P.total) = ⟨_, u.q⟩) (sT : W.Supp T)
    (b : FModule.Strata W s) (k : Fin b.1.m) :
    ∃ (c : FModule.Strata W u) (r : Fin c.1.m), c.1.factor r = b.1.factor k := by
  have hTn : T.n = 0 := congrArg Sigma.fst hT
  have hsn : s.n = u.n := congrArg Sigma.fst hus
  have hv : Z.lastVertex s.σ = Z.vertexAt u.σ (Fin.last u.n) :=
    congrArg (fun y : Σ n, Z.cell n => Z.lastVertex y.2) hus
  obtain ⟨q0, hq0⟩ : ∃ q0 : P.gen (Z.vertexAt u.σ (Fin.last u.n)),
      (⟨_, q0⟩ : P.total) = ⟨_, s.q⟩ :=
    ⟨cast (congrArg P.gen hv) s.q, FlowFactors.total_cast hv s.q⟩
  have hl : 0 < (Fin.last u.n).val ∨ P.action _ u.p < P.action _ q0 := by
    rcases s.allowed with h | h
    · left
      rw [Fin.val_last]
      omega
    · right
      rw [← total_action hp, total_action hq0]
      exact h
  have hr : (Fin.last u.n).val < u.n ∨ P.action _ q0 < P.action _ u.q := by
    refine .inr ?_
    rw [total_action (hq0.trans hTp.symm), ← total_action hTq]
    exact T.allowed.resolve_left (by omega)
  have eL : u.left (Fin.last u.n) q0 hl = s := by
    refine FlowTriple.ext_total ?_ ((u.left_p_total _ q0 hl).trans hp.symm)
      ((u.left_q_total _ q0 hl).trans hq0)
    refine Eq.trans ?_ hus.symm
    exact face_sigma_of_full u.σ (leftPos (Fin.last u.n)).emb (leftPos (Fin.last u.n)).strict
      (Fin.val_last _) (fun _ => rfl)
  have eR : u.right (Fin.last u.n) q0 hr = T := by
    refine FlowTriple.ext_total ?_ ((u.right_p_total _ q0 hr).trans (hq0.trans hTp.symm))
      ((u.right_q_total _ q0 hr).trans hTq.symm)
    refine Eq.trans ?_ hT.symm
    refine sigma_face_zero u.σ (rightPos (Fin.last u.n)).emb (rightPos (Fin.last u.n)).strict
      (Fin.last u.n) ?_ ?_
    · show u.n - (Fin.last u.n).val = 0
      rw [Fin.val_last, Nat.sub_self]
    · exact (rightPos_first_eq (Fin.last u.n)).symm
  have sR : W.Supp (u.right (Fin.last u.n) q0 hr) := by rw [eR]; exact sT
  subst eL
  refine ⟨FModule.Strata.product W u (Fin.last u.n) q0 hl hr b (FModule.Strata.top W _ sR),
    ⟨k.val, ?_⟩, ?_⟩
  · show k.val < b.1.m + 1
    have := k.isLt
    omega
  · exact FlowFactors.concat_factor_left u (Fin.last u.n) q0 hl hr b.1 (FlowFactors.top _) _ k rfl

theorem val_eq_of_strictMono {l n : ℕ} (f : Fin (l + 1) → Fin (n + 1)) (hf : StrictMono f)
    (h : l = n) (x : Fin (l + 1)) : (f x).val = x.val := by
  subst h
  have : f = id := le_antisymm hf.le_id hf.id_le
  rw [this]
  rfl

/-- Factors of factors are factors, for a factor of the same dimension as the triple. -/
theorem factor_trans (W : FModule C P) {t s : FlowTriple P} (a : FModule.Strata W t)
    (i : Fin a.1.m) (hs : a.1.factor i = s) (hn : s.n = t.n) (b : FModule.Strata W s)
    (k : Fin b.1.m) :
    ∃ (c : FModule.Strata W t) (r : Fin c.1.m), c.1.factor r = b.1.factor k := by
  have hi := i.isLt
  have hpm : (a.1.a i.succ).val - (a.1.a i.castSucc).val = t.n := by
    rw [← hn, ← hs]
    rfl
  have hle : a.1.ell ≤ t.n := by
    have := Fintype.card_le_of_injective a.1.j a.1.j_mono.injective
    simpa using this
  have h1 := (a.1.a i.succ).isLt
  have ha0 : a.1.a i.castSucc = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
  have hell : a.1.ell = t.n := by omega
  have ha1 : a.1.a i.succ = Fin.last a.1.ell := Fin.ext (by rw [Fin.val_last]; omega)
  have hsu : s.underlying = t.underlying := by
    subst hs
    show (⟨(a.1.pos i).m, (a.1.pos i).face t.σ⟩ : Σ n, Z.cell n) = ⟨t.n, t.σ⟩
    refine face_sigma_of_full t.σ _ _ (show (a.1.pos i).m = t.n from hpm) (fun x => ?_)
    show (a.1.j _).val = x.val
    rw [val_eq_of_strictMono a.1.j a.1.j_mono hell]
    show (a.1.a i.castSucc).val + x.val = x.val
    rw [ha0, Fin.val_zero, Nat.zero_add]
  have sp : (⟨_, s.p⟩ : P.total) = ⟨_, a.1.label i.castSucc⟩ := by
    subst hs
    exact a.1.factor_p_total i
  have sq : (⟨_, s.q⟩ : P.total) = ⟨_, a.1.label i.succ⟩ := by
    subst hs
    exact a.1.factor_q_total i
  have pref : (⟨_, s.p⟩ : P.total) = ⟨_, t.p⟩ ∨
      ∃ T : FlowTriple P, W.Supp T ∧ T.underlying = ⟨0, Z.vertexAt t.σ 0⟩ ∧
        (⟨_, T.p⟩ : P.total) = ⟨_, t.p⟩ ∧ (⟨_, T.q⟩ : P.total) = ⟨_, s.p⟩ := by
    rcases Nat.eq_zero_or_pos i.val with h | h
    · left
      have e : i.castSucc = 0 := Fin.ext (by rw [Fin.coe_castSucc, Fin.val_zero]; exact h)
      have hfirst := a.1.label_first
      rw [← e] at hfirst
      exact sp.trans hfirst
    · right
      have e : (⟨i.val - 1 + 1, by omega⟩ : Fin (a.1.m + 1)) = i.castSucc :=
        Fin.ext (by show i.val - 1 + 1 = i.val; omega)
      have h0 : a.1.a ⟨i.val - 1 + 1, by omega⟩ = 0 := by rw [e]; exact ha0
      obtain ⟨T, sT, uT, pT, qT⟩ := supp_prefix W a (i.val - 1) (by omega) h0
      rw [e] at qT
      exact ⟨T, sT, uT, pT, qT.trans sp.symm⟩
  have suff : (⟨_, s.q⟩ : P.total) = ⟨_, t.q⟩ ∨
      ∃ T : FlowTriple P, W.Supp T ∧ T.underlying = ⟨0, Z.vertexAt t.σ (Fin.last t.n)⟩ ∧
        (⟨_, T.p⟩ : P.total) = ⟨_, s.q⟩ ∧ (⟨_, T.q⟩ : P.total) = ⟨_, t.q⟩ := by
    rcases (show i.val + 1 ≤ a.1.m from hi).eq_or_lt with h | h
    · left
      have e : i.succ = Fin.last a.1.m := Fin.ext (by rw [Fin.val_succ, Fin.val_last]; exact h)
      have hlast := a.1.label_last
      rw [← e] at hlast
      exact sq.trans hlast
    · right
      have h0 : a.1.a ⟨i.val + 1, by omega⟩ = Fin.last a.1.ell := ha1
      obtain ⟨T, sT, uT, pT, qT⟩ :=
        supp_suffix W a (a.1.m - (i.val + 1) - 1) (i.val + 1) (by omega) h0
      exact ⟨T, sT, uT, pT.trans sq.symm, qT⟩
  have hap : P.action _ t.p ≤ P.action _ s.p := by
    rcases pref with h | ⟨T, -, uT, pT, qT⟩
    · exact le_of_eq (total_action h).symm
    · have hTn : T.n = 0 := congrArg Sigma.fst uT
      have h := T.allowed.resolve_left (by omega)
      rw [total_action pT, total_action qT] at h
      exact h.le
  have hv : Z.lastVertex s.σ = Z.vertexAt t.σ (Fin.last t.n) :=
    congrArg (fun y : Σ n, Z.cell n => Z.lastVertex y.2) hsu
  obtain ⟨q1, hq1⟩ : ∃ q1 : P.gen (Z.vertexAt t.σ (Fin.last t.n)),
      (⟨_, q1⟩ : P.total) = ⟨_, s.q⟩ :=
    ⟨cast (congrArg P.gen hv) s.q, FlowFactors.total_cast hv s.q⟩
  have hl1 : 0 < (Fin.last t.n).val ∨ P.action _ t.p < P.action _ q1 := by
    rcases s.allowed with h | h
    · left
      rw [Fin.val_last]
      omega
    · right
      rw [total_action hq1]
      exact lt_of_le_of_lt hap h
  have hu1 : (t.left (Fin.last t.n) q1 hl1).underlying = t.underlying :=
    face_sigma_of_full t.σ (leftPos (Fin.last t.n)).emb (leftPos (Fin.last t.n)).strict
      (Fin.val_last _) (fun _ => rfl)
  have u1p := t.left_p_total (Fin.last t.n) q1 hl1
  have u1q := (t.left_q_total (Fin.last t.n) q1 hl1).trans hq1
  generalize t.left (Fin.last t.n) q1 hl1 = u1 at hu1 u1p u1q
  have step1 : ∃ (c : FModule.Strata W u1) (r : Fin c.1.m), c.1.factor r = b.1.factor k := by
    rcases pref with h | ⟨T, sT, uT, pT, qT⟩
    · have e : s = u1 :=
        FlowTriple.ext_total (hsu.trans hu1.symm) (h.trans u1p.symm) u1q.symm
      subst e
      exact ⟨b, k, rfl⟩
    · have hT : T.underlying = ⟨0, Z.vertex u1.σ⟩ :=
        uT.trans (congrArg (fun y : Σ n, Z.cell n => (⟨0, Z.vertex y.2⟩ : Σ l, Z.cell l))
          hu1.symm)
      exact factor_prepend W (hsu.trans hu1.symm) u1q.symm hT (pT.trans u1p.symm) qT sT b k
  obtain ⟨c1, r1, e1⟩ := step1
  rcases suff with h | ⟨T, sT, uT, pT, qT⟩
  · have e : u1 = t := FlowTriple.ext_total hu1 u1p (u1q.trans h)
    subst e
    exact ⟨c1, r1, e1⟩
  · obtain ⟨c, r, e⟩ := factor_append W hu1 u1p uT (pT.trans u1q.symm) qT sT c1 r1
    exact ⟨c, r, e.trans e1⟩

/-! ## Well-foundedness -/

/-- Pardon Def. 7.4.5: the factor order is well founded since each `S_W(σ,p,q)` is finite. -/
theorem wellFounded_factorPrec (W : FModule C P) (hfin : ∀ u, Finite (FModule.Strata W u)) :
    WellFounded W.factorPrec := by
  let E : FlowTriple P → Set (FlowTriple P) := fun t => {x | W.factorPrec x t ∧ x.n = t.n}
  have hE : ∀ t, (E t).Finite := by
    intro t
    have := hfin t
    refine Set.Finite.subset (Set.finite_range
      (fun y : Σ a : FModule.Strata W t, Fin a.1.m => y.1.1.factor y.2)) ?_
    rintro x ⟨hx, -⟩
    obtain ⟨a, i, hi⟩ := exists_of_factorPrec W hx
    exact ⟨⟨a, i⟩, hi⟩
  have key : ∀ n N (t : FlowTriple P), t.n = n → (E t).ncard = N → Acc W.factorPrec t := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro N
      induction N using Nat.strong_induction_on with
      | _ N ihN =>
        intro t ht hN
        refine Acc.intro t fun s hs => ?_
        rcases precedes_dim (precedes_of_factorPrec W hs) with hlt | heq
        · exact ihn s.n (by omega) _ s rfl rfl
        · refine ihN _ ?_ s (heq.trans ht) rfl
          rw [← hN]
          refine Set.ncard_lt_ncard ?_ (hE t)
          have hsub : E s ⊆ E t := by
            rintro x ⟨hx, hxn⟩
            obtain ⟨a, i, hi⟩ := exists_of_factorPrec W hs
            obtain ⟨b, k, hk⟩ := exists_of_factorPrec W hx
            obtain ⟨c, r, hr⟩ := factor_trans W a i hi heq b k
            have hxt : x ≠ t := by
              rintro rfl
              exact precedes_irrefl x (precedes_trans (precedes_of_factorPrec W hx)
                (precedes_of_factorPrec W hs))
            exact ⟨⟨hxt, c.1.toDecomposition, ⟨c, rfl⟩, r, hr.trans hk⟩, hxn.trans heq⟩
          exact (Set.ssubset_iff_of_subset hsub).mpr ⟨s, ⟨hs, heq⟩, fun h => h.1.1 rfl⟩
  exact ⟨fun t => key t.n _ t rfl rfl⟩

/-- The factor relation is well founded and contains all recursive calls of the step
(Pardon, Definition 7.4.5). -/
theorem replacementOrder {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {R : Type} [CommRing R]
    (W : FModule (SuperComplex R) P) : W.replacementOrder_stmt := by
  intro hw
  refine ⟨wellFounded_factorPrec W hw.2, fun u hu s j => ?_⟩
  exact ⟨factor_ne_of_boundary W hu s j, s.1.1.toDecomposition, ⟨s.1, rfl⟩, j, rfl⟩

end ImplicitAtlas.Full.FA.CofibrantExists
end
