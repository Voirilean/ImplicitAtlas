import ImplicitAtlas.Specs.Full.FA.FlowIndex

/-! Strict precedence for the factors in Pardon (7.1.6), Definitions 7.1.3–4. -/

namespace ImplicitAtlas.Full.FA.Decomposition

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}

/-- A full-length increasing sequence visits every vertex in order. -/
private theorem classify (s : FlowTriple P) (u : FactorPos t.n)
    (h : s.underlying = ⟨u.m, u.face t.σ⟩) :
    IsPositiveCodimFacet s.σ t.σ ∨
    (s.underlying = t.underlying ∧ u.first = 0 ∧ u.last = Fin.last t.n) := by
  rcases s with ⟨n, σ, p, q, _⟩
  rcases u with ⟨m, e, he⟩
  obtain ⟨hn, hσ⟩ := Sigma.mk.inj_iff.mp h
  change n = m at hn
  subst m
  have hface : σ = Z.face t.σ e he := eq_of_heq hσ
  have hle : n ≤ t.n := by simpa using Fintype.card_le_of_injective e he.injective
  rcases hle.eq_or_lt with hdim | hdim
  · right
    rcases t with ⟨k, τ, a, b, _⟩
    change n = k at hdim
    subst k
    have eid : e = id := le_antisymm he.le_id he.id_le
    subst e
    exact ⟨h.trans (congrArg (fun x : Z.cell n => (⟨n, x⟩ : Σ l, Z.cell l))
      (Z.face_id τ)), rfl, rfl⟩
  · exact .inl ⟨hdim, e, he, hface⟩

variable (d : Decomposition t)

/-- Only stationary factors are required to increase the action. -/
private theorem stationary (i : Fin d.m) (h : (d.pos i).first = (d.pos i).last) :
    P.action _ (d.fac i).p < P.action _ (d.fac i).q := by
  have he := congrArg Fin.val ((d.pos i).strict.injective h)
  change 0 = (d.pos i).m at he
  have hn : (d.fac i).n = (d.pos i).m := congrArg Sigma.fst (d.face_eq i)
  exact (d.fac i).allowed.resolve_left (by omega)

private theorem chain_action (i : Fin d.m) (h : i.val + 1 < d.m) :
    P.action _ (d.fac i).q = P.action _ (d.fac ⟨i.val + 1, h⟩).p :=
  congrArg (fun x : P.total => P.action x.1 x.2) (d.gen_chain i h)

/-- Walk back along the initial string of zero-dimensional factors. -/
private theorem initial (i : Fin d.m) (h : (d.pos i).first = 0) :
    P.action _ t.p ≤ P.action _ (d.fac i).p ∧
    (0 < i.val → P.action _ t.p < P.action _ (d.fac i).p) := by
  let l := i.val
  have k : i.val = l := rfl
  clear_value l
  induction l generalizing i with
  | zero =>
    have hm : 0 < d.m := by omega
    have ei : i = ⟨0, hm⟩ := Fin.ext k
    rw [ei]
    have e := congrArg (fun x : P.total => P.action x.1 x.2) (d.gen_first hm)
    exact ⟨le_of_eq e.symm, fun h0 => False.elim (by omega)⟩
  | succ n ih =>
    let j : Fin d.m := ⟨n, by omega⟩
    have hj : j.val + 1 < d.m := by change n + 1 < d.m; omega
    have ei : (⟨j.val + 1, hj⟩ : Fin d.m) = i := Fin.ext k.symm
    have e := d.pos_chain j hj
    have g := chain_action d j hj
    rw [ei] at e g
    have hl : (d.pos j).last = 0 := e.trans h
    have hf : (d.pos j).first = 0 := le_antisymm
      (((d.pos j).strict.monotone (Fin.zero_le _)).trans_eq hl) (Fin.zero_le _)
    have lt := ((ih j hf rfl).1.trans_lt (stationary d j (hf.trans hl.symm))).trans_eq g
    exact ⟨lt.le, fun _ => lt⟩

/-- Walk forward along the terminal string of zero-dimensional factors. -/
private theorem terminal (i : Fin d.m) (h : (d.pos i).last = Fin.last t.n) :
    P.action _ (d.fac i).q ≤ P.action _ t.q ∧
    (i.val + 1 < d.m → P.action _ (d.fac i).q < P.action _ t.q) := by
  let l := d.m - 1 - i.val
  have k : d.m - 1 - i.val = l := rfl
  clear_value l
  induction l generalizing i with
  | zero =>
    have hm : 0 < d.m := by omega
    have ei : i = ⟨d.m - 1, by omega⟩ := Fin.ext (by change i.val = d.m - 1; omega)
    rw [ei]
    have e := congrArg (fun x : P.total => P.action x.1 x.2) (d.gen_last hm)
    exact ⟨le_of_eq e, fun h0 => False.elim (by omega)⟩
  | succ n ih =>
    have hi : i.val + 1 < d.m := by omega
    let j : Fin d.m := ⟨i.val + 1, hi⟩
    have hf : (d.pos j).first = Fin.last t.n := (d.pos_chain i hi).symm.trans h
    have hl : (d.pos j).last = Fin.last t.n := le_antisymm (Fin.le_last _)
      (hf.symm.trans_le ((d.pos j).strict.monotone (Fin.zero_le _)))
    have kj : d.m - 1 - j.val = n := by change d.m - 1 - (i.val + 1) = n; omega
    have lt := (chain_action d i hi).trans_lt
      ((stationary d j (hf.trans hl.symm)).trans_le (ih j hl kj).1)
    exact ⟨lt.le, fun _ => lt⟩

/-- Every factor in a decomposition of length at least two strictly precedes its target. -/
theorem factors_precede (Z : SemiBase) (P : Generators Z) :
    decomposition_factors_precede Z P := by
  intro t d hm i
  rcases classify (t := t) (d.fac i) (d.pos i) (d.face_eq i) with h | ⟨e, h0, hn⟩
  · exact .inl h
  · obtain ⟨hl, sl⟩ := initial d i h0
    obtain ⟨hr, sr⟩ := terminal d i hn
    refine .inr ⟨e, hl, hr, ?_⟩
    by_cases hi : 0 < i.val
    · exact .inl (sl hi)
    · exact .inr (sr (by omega))

end ImplicitAtlas.Full.FA.Decomposition
