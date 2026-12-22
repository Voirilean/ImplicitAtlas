import ImplicitAtlas.Specs.Full.FA.DecompositionOrder
import ImplicitAtlas.Impl.Full.FA.FModuleDef.IteratedRestrictions

/-! Pardon §7.1, (7.1.1), Definitions 7.1.6–7. Factorwise effect of a product. -/

noncomputable section
namespace ImplicitAtlas.Full.FA.FlowFactors.Coarsens

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {a b : FlowFactors t}

/-- Bound both sides of a retained breakpoint by counting positions before and after it. -/
private theorem range_bounds {m n : ℕ} {f : Fin (m + 1) → Fin (n + 1)}
    (hf : StrictMono f) (i : Fin (m + 1)) :
    i.val ≤ (f i).val ∧ (f i).val + m ≤ i.val + n := by
  constructor
  · induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have := Fin.lt_def.mp (hf (Fin.castSucc_lt_succ i))
      simp only [Fin.val_succ, Fin.coe_castSucc] at ih ⊢
      omega
  · induction i using Fin.reverseInduction with
    | last => simp only [Fin.val_last]; omega
    | cast i ih =>
      have := Fin.lt_def.mp (hf (Fin.castSucc_lt_succ i))
      simp only [Fin.val_succ, Fin.coe_castSucc] at ih ⊢
      omega

private theorem pos_compat (c : Coarsens a b) (h : c.IsProd)
    (i : Fin b.m) (j : Fin a.m)
    (x : Fin ((b.pos i).m + 1)) (y : Fin ((a.pos j).m + 1))
    (hx : (b.a i.castSucc).val + x.val = (a.a j.castSucc).val + y.val) :
    ((b.pos i).emb x).val = ((a.pos j).emb y).val := by
  have hj (v : Fin (a.ell + 1)) : (c.ιj v).val = v.val := by
    have := range_bounds c.ιj_mono v
    have := h.2
    omega
  suffices ∀ (r : Fin (b.ell + 1)) (s : Fin (a.ell + 1)),
      r.val = s.val → (b.j r).val = (a.j s).val by
    exact this _ _ hx
  intro r s hrs
  rw [show r = c.ιj s from Fin.ext (hrs.trans (hj s).symm), c.j_comp]

/-- Recover the middle generator from the common total label. On either
zero-dimensional half the required strict inequality comes from that half. -/
private theorem product_of_faces {T A B : FlowTriple P} (k : Fin (T.n + 1))
    (hl : (⟨_, (leftPos k).face T.σ⟩ : Σ n, Z.cell n) = ⟨A.n, A.σ⟩)
    (hr : (⟨_, (rightPos k).face T.σ⟩ : Σ n, Z.cell n) = ⟨B.n, B.σ⟩)
    (hp : (⟨_, T.p⟩ : P.total) = ⟨_, A.p⟩)
    (hq : (⟨_, A.q⟩ : P.total) = ⟨_, B.p⟩)
    (hs : (⟨_, T.q⟩ : P.total) = ⟨_, B.q⟩) :
    Nonempty (ProdDatum T A B) := by
  have e : Z.lastVertex A.σ = Z.vertexAt T.σ k := by
    refine (congrArg (fun s : Σ n, Z.cell n => Z.lastVertex s.2) hl.symm).trans ?_
    exact (Z.lastVertex_face T.σ (leftPos k).emb (leftPos k).strict).trans
      (congrArg (Z.vertexAt T.σ) (leftPos_last_eq k).symm)
  let q := cast (congrArg P.gen e) A.q
  have eqA : (⟨_, q⟩ : P.total) = ⟨_, A.q⟩ := total_cast e _
  have eqB := eqA.trans hq
  have hleft : 0 < k.val ∨ P.action _ T.p < P.action _ q := by
    rcases A.allowed with h | h
    · have : k.val = A.n := congrArg Sigma.fst hl
      exact Or.inl (by omega)
    · right
      exact (total_action hp).symm ▸ (show P.action _ A.p < P.action _ q from
        (total_action eqA).symm ▸ h)
  have hright : k.val < T.n ∨ P.action _ q < P.action _ T.q := by
    rcases B.allowed with h | h
    · have : T.n - k.val = B.n := congrArg Sigma.fst hr
      exact Or.inl (by omega)
    · right
      exact (total_action eqB).symm ▸ (show P.action _ B.p < P.action _ T.q from
        (total_action hs).symm ▸ h)
  refine ⟨⟨k, q, hleft, hright, ?_, ?_⟩⟩
  · exact FlowTriple.ext_total hl ((T.left_p_total k q hleft).trans hp)
      ((T.left_q_total k q hleft).trans eqA)
  · exact FlowTriple.ext_total hr ((T.right_p_total k q hright).trans eqB)
      ((T.right_q_total k q hright).trans hs)

private theorem kept_position (c : Coarsens a b) (h : c.IsProd)
    {s : Fin (b.m + 1)} {r : Fin (a.m + 1)} (e : c.ιa s = r) :
    (b.a s).val = (a.a r).val := by
  rw [c.a_comp, e]
  have := range_bounds c.ιj_mono (a.a r)
  have := h.2
  omega

private theorem kept_label (c : Coarsens a b)
    {s : Fin (b.m + 1)} {r : Fin (a.m + 1)} (e : c.ιa s = r) :
    (⟨_, b.label s⟩ : P.total) = ⟨_, a.label r⟩ := by
  subst r
  exact c.label_comp s

/-- One surviving interval consists of a single old factor or two adjacent
old factors. The cut may occur at either endpoint of the new simplex. -/
private theorem factor_interval (c : Coarsens a b) (h : c.IsProd)
    (i : Fin b.m) (j l : Fin a.m)
    (e₁ : c.ιa i.castSucc = j.castSucc) (e₂ : c.ιa i.succ = l.succ)
    (hjl : l.val = j.val + 1) :
    Nonempty (ProdDatum (b.factor i) (a.factor j) (a.factor l)) := by
  have hmid : j.succ = l.castSucc := Fin.ext hjl.symm
  have p := c.kept_position h e₁
  have q := c.kept_position h e₂
  have r := Fin.le_def.mp (a.a_mono (Fin.castSucc_le_succ j))
  have s := Fin.le_def.mp (a.a_mono (Fin.castSucc_le_succ l))
  rw [← hmid] at s
  have hd : (b.pos i).m = (a.pos j).m + (a.pos l).m := by
    simp only [pos, ← hmid]
    omega
  let k : Fin ((b.factor i).n + 1) := ⟨(a.pos j).m, by rw [factor_n]; omega⟩
  apply product_of_faces k
  · refine face_comp_sigma_congr t.σ (b.pos i).emb (b.pos i).strict
      (leftPos k).emb (leftPos k).strict (a.pos j).emb (a.pos j).strict rfl ?_
    intro x
    apply c.pos_compat h
    exact congrArg (fun n => n + x.val) p
  · have hm : (rightPos k).m = (a.pos l).m := by
      change (b.pos i).m - (a.pos j).m = (a.pos l).m
      omega
    refine face_comp_sigma_congr t.σ (b.pos i).emb (b.pos i).strict
      (rightPos k).emb (rightPos k).strict (a.pos l).emb (a.pos l).strict hm ?_
    intro x
    apply c.pos_compat h
    change (b.a i.castSucc).val + ((a.pos j).m + x.val) =
      (a.a l.castSucc).val + x.val
    simp only [pos, ← hmid]
    omega
  · exact (b.factor_p_total i).trans ((c.kept_label e₁).trans (a.factor_p_total j).symm)
  · refine (a.factor_q_total j).trans (Eq.trans ?_ (a.factor_p_total l).symm)
    rw [hmid]
  · exact (b.factor_q_total i).trans ((c.kept_label e₂).trans (a.factor_q_total l).symm)

/-- Pardon (7.1.1) and Definition 7.1.7. The two alternatives give exactly
the old support witness or the inputs for product closure. -/
theorem prod_factor (c : Coarsens a b) (h : c.IsProd) (i : Fin b.m) :
    (∃ j : Fin a.m, b.factor i = a.factor j) ∨
    (∃ j l : Fin a.m, l.val = j.val + 1 ∧
      Nonempty (ProdDatum (b.factor i) (a.factor j) (a.factor l))) := by
  have e := Fin.lt_def.mp (c.ιa_mono (Fin.castSucc_lt_succ i))
  have lo := (range_bounds c.ιa_mono i.castSucc).1
  have hi := (range_bounds c.ιa_mono i.succ).2
  simp only [Fin.coe_castSucc, Fin.val_succ] at lo hi
  have hm := h.1
  let j : Fin a.m := ⟨(c.ιa i.castSucc).val, by omega⟩
  have e₁ : c.ιa i.castSucc = j.castSucc := Fin.ext rfl
  by_cases hgap : (c.ιa i.succ).val = j.val + 1
  · have e₂ : c.ιa i.succ = j.succ := Fin.ext hgap
    have p := c.kept_position h e₁
    have q := c.kept_position h e₂
    have hd : (b.pos i).m = (a.pos j).m := by simp only [pos, p, q]
    refine Or.inl ⟨j, FlowTriple.ext_total ?_ ?_ ?_⟩
    · refine face_sigma_congr t.σ (b.pos i).emb (b.pos i).strict
        (a.pos j).emb (a.pos j).strict hd ?_
      intro x
      apply c.pos_compat h
      exact congrArg (fun n => n + x.val) p
    · exact (b.factor_p_total i).trans ((c.kept_label e₁).trans (a.factor_p_total j).symm)
    · exact (b.factor_q_total i).trans ((c.kept_label e₂).trans (a.factor_q_total j).symm)
  · have hj : j.val = (c.ιa i.castSucc).val := rfl
    let l : Fin a.m := ⟨j.val + 1, by omega⟩
    have e₂ : c.ιa i.succ = l.succ := by
      apply Fin.ext
      change (c.ιa i.succ).val = j.val + 1 + 1
      omega
    exact Or.inr ⟨j, l, rfl, c.factor_interval h i j l e₁ e₂ rfl⟩

end ImplicitAtlas.Full.FA.FlowFactors.Coarsens
end
