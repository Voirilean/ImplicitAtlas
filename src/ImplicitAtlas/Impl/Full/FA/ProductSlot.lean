import ImplicitAtlas.Specs.Full.FA.DecompositionOrder
import ImplicitAtlas.Impl.Full.FA.FModuleDef.IteratedRestrictions

/-! Pardon §7.1, (7.1.1) and (7.1.6). Locate the product in tensor order. -/
noncomputable section
namespace ImplicitAtlas.Full.FA.FlowFactors.Coarsens

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {a b : FlowFactors t}

/-- Compress the range at a missing index. The resulting strictly monotone
self-map is the identity, even when different labels have the same vertex. -/
private theorem skip_index (c : Coarsens a b) (h : c.IsProd) :
    ∃ k : Fin b.m, ∀ i : Fin (b.m + 1),
      (c.ιa i).val = if i.val ≤ k.val then i.val else i.val + 1 := by
  have hm := h.1
  have hn : ¬Function.Surjective c.ιa := by
    intro hs
    have := Fintype.card_le_of_surjective c.ιa hs
    simp only [Fintype.card_fin] at this
    omega
  unfold Function.Surjective at hn
  push_neg at hn
  obtain ⟨r, hr⟩ := hn
  have hr0 : r.val ≠ 0 := fun e => hr 0 (c.ιa_first.trans (Fin.ext e.symm))
  have hr1 : r.val ≠ a.m := fun e => hr _ (c.ιa_last.trans (Fin.ext e.symm))
  have miss (i) : (c.ιa i).val ≠ r.val := fun e => hr i (Fin.ext e)
  let g : Fin (b.m + 1) → Fin (b.m + 1) := fun i =>
    ⟨if (c.ιa i).val < r.val then (c.ιa i).val else (c.ιa i).val - 1, by
      split <;> omega⟩
  have hg : StrictMono g := by
    intro i j hij
    have := Fin.lt_def.mp (c.ιa_mono hij)
    have hi := miss i
    have hj := miss j
    simp only [Fin.lt_def, g]
    split_ifs <;> omega
  have eq : g = id := le_antisymm hg.le_id hg.id_le
  refine ⟨⟨r.val - 1, by omega⟩, ?_⟩
  intro i
  have hi := miss i
  have he := congrArg Fin.val (congrFun eq i)
  simp only [g, id_eq] at he
  change (c.ιa i).val = if i.val ≤ r.val - 1 then i.val else i.val + 1
  split at he <;> split <;> omega

private theorem chain_val (c : Coarsens a b) (h : c.IsProd) (v : Fin (a.ell + 1)) :
    (c.ιj v).val = v.val := by
  have aux {m n : ℕ} (f : Fin m → Fin n) (hf : StrictMono f) (e : n = m)
      (x : Fin m) : (f x).val = x.val := by
    subst n
    have he : f = id := le_antisymm hf.le_id hf.id_le
    rw [he]; rfl
  exact aux c.ιj c.ιj_mono (congrArg Nat.succ h.2) v

/- The interval computations below adapt the private helpers in
ProductStepFactors. We need the indices and the actual cut, which are
forgotten in its support statement. -/
private theorem offset_compat (c : Coarsens a b) (h : c.IsProd)
    (i : Fin b.m) (j : Fin a.m)
    (x : Fin ((b.pos i).m + 1)) (y : Fin ((a.pos j).m + 1))
    (hx : (b.a i.castSucc).val + x.val = (a.a j.castSucc).val + y.val) :
    ((b.pos i).emb x).val = ((a.pos j).emb y).val := by
  have hj := c.chain_val h
  suffices ∀ (r : Fin (b.ell + 1)) (s : Fin (a.ell + 1)),
      r.val = s.val → (b.j r).val = (a.j s).val by
    exact this _ _ hx
  intro r s hrs
  rw [show r = c.ιj s from Fin.ext (hrs.trans (hj s).symm), c.j_comp]

/-- Recover the middle generator from the common total label. On either
zero-dimensional half the required strict inequality comes from that half. -/
private theorem cut_datum {T A B : FlowTriple P} (k : Fin (T.n + 1))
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

private theorem endpoint_position (c : Coarsens a b) (h : c.IsProd)
    {s : Fin (b.m + 1)} {r : Fin (a.m + 1)} (e : c.ιa s = r) :
    (b.a s).val = (a.a r).val := by
  rw [c.a_comp, e]
  exact c.chain_val h _

private theorem endpoint_label (c : Coarsens a b)
    {s : Fin (b.m + 1)} {r : Fin (a.m + 1)} (e : c.ιa s = r) :
    (⟨_, b.label s⟩ : P.total) = ⟨_, a.label r⟩ := by
  subst r
  exact c.label_comp s

/-- One surviving interval consists of a single old factor or two adjacent
old factors. The cut may occur at either endpoint of the new simplex. -/
private theorem adjacent_interval (c : Coarsens a b) (h : c.IsProd)
    (i : Fin b.m) (j l : Fin a.m)
    (e₁ : c.ιa i.castSucc = j.castSucc) (e₂ : c.ιa i.succ = l.succ)
    (hjl : l.val = j.val + 1) :
    Nonempty (ProdDatum (b.factor i) (a.factor j) (a.factor l)) := by
  have hmid : j.succ = l.castSucc := Fin.ext hjl.symm
  have p := c.endpoint_position h e₁
  have q := c.endpoint_position h e₂
  have r := Fin.le_def.mp (a.a_mono (Fin.castSucc_le_succ j))
  have s := Fin.le_def.mp (a.a_mono (Fin.castSucc_le_succ l))
  rw [← hmid] at s
  have hd : (b.pos i).m = (a.pos j).m + (a.pos l).m := by
    simp only [pos, ← hmid]
    omega
  let k : Fin ((b.factor i).n + 1) := ⟨(a.pos j).m, by rw [factor_n]; omega⟩
  apply cut_datum k
  · refine face_comp_sigma_congr t.σ (b.pos i).emb (b.pos i).strict
      (leftPos k).emb (leftPos k).strict (a.pos j).emb (a.pos j).strict rfl ?_
    intro x
    apply c.offset_compat h
    exact congrArg (fun n => n + x.val) p
  · have hm : (rightPos k).m = (a.pos l).m := by
      change (b.pos i).m - (a.pos j).m = (a.pos l).m
      omega
    refine face_comp_sigma_congr t.σ (b.pos i).emb (b.pos i).strict
      (rightPos k).emb (rightPos k).strict (a.pos l).emb (a.pos l).strict hm ?_
    intro x
    apply c.offset_compat h
    change (b.a i.castSucc).val + ((a.pos j).m + x.val) =
      (a.a l.castSucc).val + x.val
    simp only [pos, ← hmid]
    omega
  · exact (b.factor_p_total i).trans ((c.endpoint_label e₁).trans (a.factor_p_total j).symm)
  · refine (a.factor_q_total j).trans (Eq.trans ?_ (a.factor_p_total l).symm)
    rw [hmid]
  · exact (b.factor_q_total i).trans ((c.endpoint_label e₂).trans (a.factor_q_total l).symm)


private theorem same_interval (c : Coarsens a b) (h : c.IsProd)
    (i : Fin b.m) (j : Fin a.m)
    (e₁ : c.ιa i.castSucc = j.castSucc) (e₂ : c.ιa i.succ = j.succ) :
    b.factor i = a.factor j := by
  have p := c.endpoint_position h e₁
  have q := c.endpoint_position h e₂
  have hd : (b.pos i).m = (a.pos j).m := by simp only [pos, p, q]
  refine FlowTriple.ext_total ?_ ?_ ?_
  · refine face_sigma_congr t.σ (b.pos i).emb (b.pos i).strict
      (a.pos j).emb (a.pos j).strict hd ?_
    intro x
    apply c.offset_compat h
    exact congrArg (fun n => n + x.val) p
  · exact (b.factor_p_total i).trans ((c.endpoint_label e₁).trans (a.factor_p_total j).symm)
  · exact (b.factor_q_total i).trans ((c.endpoint_label e₂).trans (a.factor_q_total j).symm)

/-- The unique omitted breakpoint specifies the tensor slot, both outer blocks,
the cut in the new factor, and the generator at that cut. -/
theorem product_slot (c : Coarsens a b) (h : c.IsProd) :
    ∃ k : Fin b.m,
      (∀ i : Fin (b.m + 1), (c.ιa i).val = if i.val ≤ k.val then i.val else i.val + 1) ∧
      (∀ i : Fin b.m, i < k → b.factor i = a.factor (i.castSucc.cast h.1)) ∧
      (∀ i : Fin b.m, k < i → b.factor i = a.factor (i.succ.cast h.1)) ∧
      ∃ d : ProdDatum (b.factor k) (a.factor (k.castSucc.cast h.1)) (a.factor (k.succ.cast h.1)),
        d.k.val = (a.factor (k.castSucc.cast h.1)).n ∧
        (⟨_, d.q⟩ : P.total) = ⟨_, a.label (k.succ.cast h.1).castSucc⟩ := by
  obtain ⟨k, hk⟩ := c.skip_index h
  refine ⟨k, hk, ?_, ?_, ?_⟩
  · intro i hi
    apply c.same_interval h
    · apply Fin.ext
      rw [hk, if_pos (show i.castSucc.val ≤ k.val from Nat.le_of_lt hi)]
      rfl
    · apply Fin.ext
      rw [hk, if_pos (show i.succ.val ≤ k.val from hi)]
      rfl
  · intro i hi
    apply c.same_interval h
    · apply Fin.ext
      rw [hk, if_neg (show ¬i.castSucc.val ≤ k.val from Nat.not_le.mpr hi)]
      rfl
    · apply Fin.ext
      rw [hk, if_neg (show ¬i.succ.val ≤ k.val by simp only [Fin.val_succ]; omega)]
      rfl
  · have e₁ : c.ιa k.castSucc = (k.castSucc.cast h.1).castSucc := by
      apply Fin.ext
      rw [hk, if_pos (show k.castSucc.val ≤ k.val from le_rfl)]
      rfl
    have e₂ : c.ιa k.succ = (k.succ.cast h.1).succ := by
      apply Fin.ext
      rw [hk, if_neg (show ¬k.succ.val ≤ k.val from Nat.not_le.mpr (Nat.lt_succ_self _))]
      rfl
    obtain ⟨d⟩ := c.adjacent_interval h k _ _ e₁ e₂ rfl
    refine ⟨d, congrArg FlowTriple.n d.left_eq, ?_⟩
    refine ((b.factor k).left_q_total d.k d.q d.hl).symm.trans ?_
    rw [d.left_eq]
    exact a.factor_q_total (k.castSucc.cast h.1)

end ImplicitAtlas.Full.FA.FlowFactors.Coarsens
end
