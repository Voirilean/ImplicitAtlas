import ImplicitAtlas.Specs.Full.FA.DecompositionOrder
import ImplicitAtlas.Specs.Full.FA.FModuleDef

/-! Pardon §7.1, (7.1.2), Definitions 7.1.6–7.
An elementary insertion affects an individual factor by at most one inner face. -/

noncomputable section
namespace ImplicitAtlas.Full.FA.FlowFactors.Coarsens

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P} {a b : FlowFactors t}

private theorem index_val {m n : ℕ} (h : m = n) (f : Fin m → Fin n)
    (hf : StrictMono f) (i : Fin m) : (f i).val = i.val := by
  subst n
  have e : f = id := le_antisymm hf.le_id hf.id_le
  rw [e]
  rfl

private theorem same_face {r m n : ℕ} (σ : Z.cell r)
    {f : Fin (m + 1) → Fin (r + 1)} {g : Fin (n + 1) → Fin (r + 1)}
    {hf : StrictMono f} {hg : StrictMono g}
    (hm : m = n) (he : ∀ (x : Fin (m + 1)) (y : Fin (n + 1)), x.val = y.val → f x = g y) :
    (⟨m, Z.face σ f hf⟩ : Σ d, Z.cell d) = ⟨n, Z.face σ g hg⟩ := by
  subst n
  have e : f = g := funext fun x => he x x rfl
  subst g
  rfl

/-- A chain embedding of corank one omits a single position. -/
private theorem missing {m n : ℕ} (h : n = m + 1) (f : Fin m → Fin n)
    (hf : StrictMono f) :
    ∃ r : ℕ, ∀ x, (f x).val = if x.val < r then x.val else x.val + 1 := by
  subst n
  have hn : ¬ Function.Surjective f := by
    intro hs
    have := Fintype.card_le_of_surjective f hs
    simp at this
  unfold Function.Surjective at hn
  push_neg at hn
  obtain ⟨r, hr⟩ := hn
  choose g hg using fun i => Fin.exists_succAbove_eq (hr i)
  have gm : StrictMono g := by
    intro i j hij
    apply (Fin.strictMono_succAbove r).lt_iff_lt.mp
    rw [hg, hg]
    exact hf hij
  have e : g = id := le_antisymm gm.le_id gm.id_le
  refine ⟨r.val, fun x => ?_⟩
  rw [← hg x, e]
  exact succAbove_val r x

/-- Pardon (7.1.2). The only nontrivial change to a factor is insertion
of one vertex strictly between its endpoints. -/
theorem face_factor (c : Coarsens a b) (h : c.IsFace) (i : Fin b.m) :
    ∃ j : Fin a.m, i.val = j.val ∧
      (b.factor i = a.factor j ∨ Nonempty (FaceDatum (b.factor i) (a.factor j))) := by
  obtain ⟨hm, he⟩ := h
  let j : Fin a.m := i.cast hm
  refine ⟨j, rfl, ?_⟩
  have el : c.ιa i.castSucc = j.castSucc :=
    Fin.ext (index_val (congrArg Nat.succ hm) c.ιa c.ιa_mono i.castSucc)
  have er : c.ιa i.succ = j.succ :=
    Fin.ext (index_val (congrArg Nat.succ hm) c.ιa c.ιa_mono i.succ)
  have hp : (⟨_, (b.factor i).p⟩ : P.total) = ⟨_, (a.factor j).p⟩ := by
    rw [factor_p_total, factor_p_total, c.label_comp, el]
  have hq : (⟨_, (b.factor i).q⟩ : P.total) = ⟨_, (a.factor j).q⟩ := by
    rw [factor_q_total, factor_q_total, c.label_comp, er]
  obtain ⟨r, hr⟩ := missing (congrArg Nat.succ he) c.ιj c.ιj_mono
  let L := (a.a j.castSucc).val
  let R := (a.a j.succ).val
  let B := (b.a i.castSucc).val
  have hl : B = if L < r then L else L + 1 := by
    unfold B
    rw [c.a_comp, el, hr]
  have hu : (b.a i.succ).val = if R < r then R else R + 1 := by
    rw [c.a_comp, er, hr]
  have lr : L ≤ R := Fin.le_def.mp (a.a_mono (Fin.castSucc_le_succ j))
  have ma : (a.pos j).m = R - L := rfl
  have mb : (b.pos i).m = (if R < r then R else R + 1) - B := by
    rw [← hu]; rfl
  have compare : ∀ (x : Fin ((b.pos i).m + 1)) (y : Fin ((a.pos j).m + 1)),
      B + x.val = (if L + y.val < r then L + y.val else L + y.val + 1) →
      (b.pos i).emb x = (a.pos j).emb y := by
    intro x y hxy
    unfold pos
    dsimp only
    rw [← c.j_comp]
    apply congrArg b.j
    apply Fin.ext
    rw [hr]
    exact hxy
  by_cases inside : L < r ∧ r ≤ R
  · right
    have hdim : (b.pos i).m = (a.pos j).m + 1 := by
      rw [mb, if_neg (not_lt.mpr inside.2), hl, if_pos inside.1, ma]
      omega
    let k : Fin ((b.pos i).m + 1) := ⟨r - L, by omega⟩
    have hk : k.val = r - L := rfl
    have h0 : 0 < k.val := by omega
    have hn : k.val < (b.pos i).m := by omega
    refine ⟨⟨k, h0, hn, FlowTriple.ext_total ?_ ?_ ?_⟩⟩
    · change (⟨(omitPos k h0 hn).m, (omitPos k h0 hn).face ((b.pos i).face t.σ)⟩ :
          Σ n, Z.cell n) = ⟨(a.pos j).m, (a.pos j).face t.σ⟩
      unfold FactorPos.face
      rw [Z.face_comp]
      apply same_face
      · change (b.pos i).m - 1 = (a.pos j).m
        omega
      · intro x y hxy
        apply compare
        rw [hl, if_pos inside.1]
        simp only [omitPos, succAbove_val]
        split_ifs <;> omega
    · exact (FlowTriple.omit_p_total _ _ _ _).trans hp
    · exact (FlowTriple.omit_q_total _ _ _ _).trans hq
  · left
    refine FlowTriple.ext_total ?_ hp hq
    change (⟨(b.pos i).m, (b.pos i).face t.σ⟩ : Σ n, Z.cell n) =
      ⟨(a.pos j).m, (a.pos j).face t.σ⟩
    unfold FactorPos.face
    apply same_face
    · rw [mb, hl, ma]
      split_ifs <;> omega
    · intro x y hxy
      apply compare
      rw [hl]
      have hy : y.val < R - L + 1 := y.isLt
      split_ifs <;> omega

end ImplicitAtlas.Full.FA.FlowFactors.Coarsens
end
