import ImplicitAtlas.Specs.Full.FA.FModuleBlocks
import ImplicitAtlas.Impl.Full.FA.FModuleDef.IteratedRestrictions

/-! Pardon §7.1 (7.1.3)–(7.1.7). Restriction to a retained interval. -/
noncomputable section
namespace ImplicitAtlas.Full.FA.FlowFactors.Coarsens

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {a b : FlowFactors t}

private theorem restrict_interval {m n : ℕ} (x y : Fin (m+1)) (h : x ≤ y)
    (u v : Fin (n+1)) (f : Fin (m+1) → Fin (n+1)) (hf : Monotone f)
    (h₀ : f x = u) (h₁ : f y = v) :
    ∃ g : Fin (y.val - x.val + 1) → Fin (v.val - u.val + 1),
      Monotone g ∧ g 0 = 0 ∧ g (Fin.last _) = Fin.last _ ∧
      (StrictMono f → StrictMono g) ∧
      ∀ k (r : Fin (m+1)), r.val = x.val + k.val → u.val + (g k).val = (f r).val := by
  let l : Fin (y.val - x.val + 1) → Fin (m+1) := fun k => ⟨x.val + k.val, by omega⟩
  have lh (k) : x ≤ l k ∧ l k ≤ y := by
    simp only [l, Fin.le_def]
    omega
  have bounds (k) : u.val ≤ (f (l k)).val ∧ (f (l k)).val ≤ v.val := by
    rw [← h₀, ← h₁]
    exact ⟨hf (lh k).1, hf (lh k).2⟩
  let g : Fin (y.val - x.val + 1) → Fin (v.val - u.val + 1) :=
    fun k => ⟨(f (l k)).val - u.val, by have := bounds k; omega⟩
  have gv (k) : u.val + (g k).val = (f (l k)).val := Nat.add_sub_of_le (bounds k).1
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have h' : (f (l i)).val ≤ (f (l j)).val := hf (by simp only [l, Fin.le_def]; omega)
    exact Nat.sub_le_sub_right h' _
  · have e : l 0 = x := Fin.ext (Nat.add_zero _)
    apply Fin.ext
    simp [g, e, h₀]
  · have e : l (Fin.last _) = y := Fin.ext (Nat.add_sub_of_le h)
    apply Fin.ext
    simp [g, e, h₁]
  · intro hs i j hij
    have h' : (f (l i)).val < (f (l j)).val := hs (by simp only [l, Fin.lt_def]; omega)
    have := gv i
    have := gv j
    omega
  · intro k r hr
    rw [gv, show r = l k from Fin.ext hr]

private theorem block_factor (c : Coarsens a b) (i : Fin b.m)
    (w : FlowFactors (b.factor i)) (h : w.m = c.width i)
    (hj : ∀ (k : Fin (w.ell + 1)) (r : Fin (a.ell + 1)),
      r.val = (a.a (c.ιa i.castSucc)).val + k.val →
      (b.a i.castSucc).val + (w.j k).val = (c.ιj r).val)
    (ha : ∀ (k : Fin (w.m + 1)) (r : Fin (a.m + 1)), r.val = c.cut i.val + k.val →
      (a.a (c.ιa i.castSucc)).val + (w.a k).val = (a.a r).val)
    (hp : ∀ (k : Fin (w.m + 1)) (r : Fin (a.m + 1)), r.val = c.cut i.val + k.val →
      (⟨_, w.label k⟩ : P.total) = ⟨_, a.label r⟩) (k : Fin w.m) :
    w.factor k = a.factor (c.sourceIndex i (k.cast h)) := by
  let r := c.sourceIndex i (k.cast h)
  have hl : r.castSucc.val = c.cut i.val + k.castSucc.val := rfl
  have hr : r.succ.val = c.cut i.val + k.succ.val := Nat.add_assoc _ _ _
  have el := ha _ _ hl
  have er := ha _ _ hr
  have ed : (w.pos k).m = (a.pos r).m := by simp only [pos]; omega
  refine FlowTriple.ext_total ?_ ?_ ?_
  · refine face_comp_sigma_congr t.σ (b.pos i).emb (b.pos i).strict
      (w.pos k).emb (w.pos k).strict (a.pos r).emb (a.pos r).strict ed ?_
    intro x
    apply congrArg Fin.val
    suffices ∀ (y : Fin (w.ell+1)) (z : Fin (a.ell+1)),
        z.val = (a.a (c.ιa i.castSucc)).val + y.val →
        (b.pos i).emb (w.j y) = a.j z by
      apply this
      change (a.a r.castSucc).val + x.val = _ + ((w.a k.castSucc).val + x.val)
      omega
    intro y z hz
    rw [← c.j_comp]
    exact congrArg b.j (Fin.ext (hj y z hz))
  · exact (w.factor_p_total k).trans ((hp _ _ hl).trans (a.factor_p_total r).symm)
  · exact (w.factor_q_total k).trans ((hp _ _ hr).trans (a.factor_q_total r).symm)

/-- Restrict the three rows of (7.1.3)–(7.1.5) to one interval. -/
theorem block_exists (c : Coarsens a b) (i : Fin b.m) : Nonempty (c.Block i) := by
  let x := c.ιa i.castSucc
  let y := c.ιa i.succ
  have xy : x ≤ y := c.ιa_mono.monotone (Fin.castSucc_le_succ i)
  have e₀ : c.cut i.val = x.val := c.cut_at i.castSucc
  have e₁ : c.cut (i.val+1) = y.val := c.cut_at i.succ
  have hw : y.val - x.val = c.width i := by rw [width, e₀, e₁]
  obtain ⟨j, -, j₀, j₁, hj, jv⟩ := restrict_interval (a.a x) (a.a y)
    (a.a_mono xy) (b.a i.castSucc) (b.a i.succ) c.ιj c.ιj_mono.monotone
    (c.a_comp i.castSucc).symm (c.a_comp i.succ).symm
  obtain ⟨s, hs, s₀, s₁, -, sv⟩ := restrict_interval x y xy (a.a x) (a.a y)
    a.a a.a_mono rfl rfl
  let idx : Fin (y.val - x.val + 1) → Fin (a.m + 1) :=
    fun k => ⟨x.val + k.val, by omega⟩
  have base (k) : Z.vertexAt t.σ (a.j (a.a (idx k))) =
      Z.vertexAt (b.factor i).σ (j (s k)) := by
    have h := jv (s k) (a.a (idx k)) (sv k (idx k) rfl).symm
    have emb : (b.pos i).emb (j (s k)) = a.j (a.a (idx k)) :=
      (congrArg b.j (Fin.ext h)).trans (c.j_comp _)
    change _ = Z.face (Z.face t.σ (b.pos i).emb (b.pos i).strict)
      (fun _ : Fin 1 => j (s k)) _
    rw [Z.face_comp]
    exact congrArg (Z.vertexAt t.σ) emb.symm
  let p := fun k => cast (congrArg P.gen (base k)) (a.label (idx k))
  have pt (k) (r : Fin (a.m + 1)) (h : r.val = x.val + k.val) :
      (⟨_, p k⟩ : P.total) = ⟨_, a.label r⟩ := by
    rw [show r = idx k from Fin.ext h]
    exact total_cast (base k) _
  have first : (⟨_, p 0⟩ : P.total) = ⟨_, (b.factor i).p⟩ :=
    (pt 0 x rfl).trans ((c.label_comp i.castSucc).symm.trans (b.factor_p_total i).symm)
  have last : (⟨_, p (Fin.last _)⟩ : P.total) = ⟨_, (b.factor i).q⟩ :=
    (pt _ y (Nat.add_sub_of_le xy).symm).trans
      ((c.label_comp i.succ).symm.trans (b.factor_q_total i).symm)
  have adm (k : Fin (y.val - x.val)) : s k.castSucc < s k.succ ∨
      P.action _ (p k.castSucc) < P.action _ (p k.succ) := by
    let r := c.sourceIndex i (k.cast hw)
    have hl : r.castSucc.val = x.val + k.castSucc.val := by
      change c.cut i.val + k.val = x.val + k.val
      rw [e₀]
    have hr : r.succ.val = x.val + k.succ.val := by
      change c.cut i.val + k.val + 1 = x.val + (k.val + 1)
      rw [e₀, Nat.add_assoc]
    rcases a.admissible r with h | h
    · left
      have := sv _ _ hl
      have := sv _ _ hr
      omega
    · right
      exact (total_action (pt _ _ hl)).symm ▸
        (show P.action _ (a.label r.castSucc) < P.action _ (p k.succ) from
          (total_action (pt _ _ hr)).symm ▸ h)
  let w : FlowFactors (b.factor i) :=
    ⟨y.val - x.val, (a.a y).val - (a.a x).val, j, hj c.ιj_mono, j₀, j₁,
      s, hs, s₀, s₁, p, first, last, adm⟩
  have br (k : Fin (w.m+1)) (r : Fin (a.m+1)) (e : r.val = c.cut i.val + k.val) :
      (a.a x).val + (w.a k).val = (a.a r).val :=
    sv k r (e.trans (congrArg (· + k.val) e₀))
  have lab (k : Fin (w.m+1)) (r : Fin (a.m+1)) (e : r.val = c.cut i.val + k.val) :
      (⟨_, w.label k⟩ : P.total) = ⟨_, a.label r⟩ :=
    pt k r (e.trans (congrArg (· + k.val) e₀))
  exact ⟨⟨w, hw, rfl, jv, br, lab, block_factor c i w hw jv br lab⟩⟩

private theorem word_ext (u v : FlowFactors t) (hm : u.m = v.m) (hl : u.ell = v.ell)
    (hj : ∀ (k : Fin (u.ell+1)) (l : Fin (v.ell+1)), k.val = l.val → u.j k = v.j l)
    (ha : ∀ (k : Fin (u.m+1)) (l : Fin (v.m+1)), k.val = l.val → (u.a k).val = (v.a l).val)
    (hp : ∀ (k : Fin (u.m+1)) (l : Fin (v.m+1)), k.val = l.val → (⟨_, u.label k⟩ : P.total) = ⟨_, v.label l⟩) :
    u = v := by
  rcases u with ⟨m, e, j, _, _, _, s, _, _, _, p, _, _, _⟩
  rcases v with ⟨m', e', j', _, _, _, s', _, _, _, p', _, _, _⟩
  change m = m' at hm
  change e = e' at hl
  subst m' e'
  have ej : j = j' := funext fun k => hj k k rfl
  have es : s = s' := funext fun k => Fin.ext (ha k k rfl)
  subst j' s'
  have ep : p = p' := funext fun k => eq_of_heq (Sigma.mk.inj_iff.mp (hp k k rfl)).2
  subst p'
  rfl

/-- All three rows are fixed, even when the face map does not distinguish positions. -/
theorem block_word_unique (c : Coarsens a b) (i : Fin b.m) (B B' : c.Block i) :
    B.word = B'.word := by
  have bounds (k : Fin (B.word.m + 1)) : c.cut i.val + k.val < a.m + 1 := by
    have h : B.word.m = c.cut (i.val+1) - c.cut i.val := B.size
    have h' : c.cut (i.val+1) = (c.ιa i.succ).val := c.cut_at i.succ
    have := c.cut_lt i
    omega
  refine word_ext B.word B'.word (B.size.trans B'.size.symm)
    (B.length.trans B'.length.symm) ?_ ?_ ?_
  · intro k l h
    let r : Fin (a.ell + 1) :=
      ⟨(a.a (c.ιa i.castSucc)).val + k.val, by
        have := B.length
        have := (a.a (c.ιa i.succ)).isLt
        omega⟩
    apply Fin.ext
    exact Nat.add_left_cancel ((B.vertices k r rfl).trans
      (B'.vertices l r (congrArg (_ + ·) h)).symm)
  · intro k l h
    let r : Fin (a.m+1) := ⟨c.cut i.val + k.val, bounds k⟩
    exact Nat.add_left_cancel ((B.breaks k r rfl).trans
      (B'.breaks l r (congrArg (_ + ·) h)).symm)
  · intro k l h
    let r : Fin (a.m+1) := ⟨c.cut i.val + k.val, bounds k⟩
    exact (B.labels k r rfl).trans (B'.labels l r (congrArg (_ + ·) h)).symm

end ImplicitAtlas.Full.FA.FlowFactors.Coarsens
end
