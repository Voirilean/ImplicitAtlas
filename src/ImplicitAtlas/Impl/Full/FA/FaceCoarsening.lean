import ImplicitAtlas.Specs.Full.FA.FlowFactorsCore

/-! Pardon §7.1, (7.1.2) and Definition 7.1.7. Insert one missing vertex. -/

noncomputable section
namespace ImplicitAtlas.Full.FA.FlowFactors

/-- Enumerating the image together with one omitted position factors the old inclusion
through a chain longer by one. Both ends already lie in the old image. -/
private theorem insertPosition {l r : ℕ} (f : Fin (l + 1) → Fin (r + 1))
    (hf : StrictMono f) (h₀ : f 0 = 0) (h₁ : f (Fin.last l) = Fin.last r) (hl : l < r) :
    ∃ (b : Fin (l + 1) → Fin (l + 1 + 1)) (e : Fin (l + 1 + 1) → Fin (r + 1)),
      StrictMono b ∧ StrictMono e ∧ b 0 = 0 ∧ b (Fin.last l) = Fin.last (l + 1) ∧
      ∀ k, e (b k) = f k := by
  have hn : ¬ Function.Surjective f := by
    intro hs
    have h := Fintype.card_le_of_surjective f hs
    simp only [Fintype.card_fin] at h
    omega
  unfold Function.Surjective at hn
  push_neg at hn
  obtain ⟨x, hx⟩ := hn
  have hx' : x ∉ Finset.univ.image f := by
    intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
    exact hx k hk
  let s := insert x (Finset.univ.image f)
  have hs : s.card = l + 1 + 1 := by
    dsimp [s]
    rw [Finset.card_insert_of_not_mem hx', Finset.card_image_of_injective _ hf.injective,
      Finset.card_univ, Fintype.card_fin]
  let e := s.orderEmbOfFin hs
  have he : ∀ k, ∃ i, e i = f k := by
    intro k
    change f k ∈ Set.range (s.orderEmbOfFin hs)
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ k))
  choose b hb using he
  refine ⟨b, e, ?_, e.strictMono, ?_, ?_, hb⟩
  · intro i j hij
    apply e.strictMono.lt_iff_lt.mp
    rw [hb, hb]
    exact hf hij
  · apply le_antisymm _ (Fin.zero_le _)
    apply e.strictMono.le_iff_le.mp
    rw [hb, h₀]
    exact Fin.zero_le _
  · apply le_antisymm (Fin.le_last _) _
    apply e.strictMono.le_iff_le.mp
    rw [hb, h₁]
    exact Fin.le_last _

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}

/-- One face operation in the coarsening order. All old breakpoints survive the first
step. The second map reuses the given breakpoint inclusion unchanged. -/
theorem Coarsens.face_step {u v : FlowFactors t} (c : Coarsens u v)
    (_hm : v.m = u.m) (h : u.ell < v.ell) :
    ∃ w : FlowFactors t, Nonempty (Coarsens u w) ∧ w.m = u.m ∧
      w.ell = u.ell + 1 ∧ Le w v := by
  have h₀ : c.ιj 0 = 0 :=
    v.j_mono.injective (by rw [c.j_comp, u.j_first, v.j_first])
  have h₁ : c.ιj (Fin.last u.ell) = Fin.last v.ell :=
    v.j_mono.injective (by rw [c.j_comp, u.j_last, v.j_last])
  obtain ⟨b, e, hb, he, b₀, b₁, eb⟩ := insertPosition c.ιj c.ιj_mono h₀ h₁ h
  have hj (k) : v.j (e (b k)) = u.j k := by rw [eb, c.j_comp]
  have hv (i) : Z.vertexAt t.σ (u.j (u.a i)) = Z.vertexAt t.σ (v.j (e (b (u.a i)))) :=
    congrArg (Z.vertexAt t.σ) (hj _).symm
  let p := fun i => cast (congrArg P.gen (hv i)) (u.label i)
  have hp (i) : (⟨_, p i⟩ : P.total) = ⟨_, u.label i⟩ := total_cast (hv i) _
  let w : FlowFactors t := {
    m := u.m
    ell := u.ell + 1
    j := fun k => v.j (e k)
    j_mono := v.j_mono.comp he
    j_first := by dsimp only; rw [← b₀, hj, u.j_first]
    j_last := by dsimp only; rw [← b₁, hj, u.j_last]
    a := fun i => b (u.a i)
    a_mono := hb.monotone.comp u.a_mono
    a_first := by dsimp only; rw [u.a_first, b₀]
    a_last := by dsimp only; rw [u.a_last, b₁]
    label := p
    label_first := (hp _).trans u.label_first
    label_last := (hp _).trans u.label_last
    admissible := by
      intro i
      rcases u.admissible i with ha | ha
      · exact Or.inl (hb ha)
      · right
        exact lt_of_eq_of_lt (action_cast P (hv i.castSucc) _)
          (lt_of_lt_of_eq ha (action_cast P (hv i.succ) _).symm)
  }
  refine ⟨w, ⟨?_⟩, rfl, rfl, ⟨?_⟩⟩
  · exact {
      ιa := id
      ιa_mono := strictMono_id
      ιa_first := rfl
      ιa_last := rfl
      ιj := b
      ιj_mono := hb
      j_comp := hj
      a_comp := fun _ => rfl
      label_comp := hp
    }
  · exact {
      ιa := c.ιa
      ιa_mono := c.ιa_mono
      ιa_first := c.ιa_first
      ιa_last := c.ιa_last
      ιj := e
      ιj_mono := he
      j_comp := fun _ => rfl
      a_comp := fun k => (c.a_comp k).trans (eb _).symm
      label_comp := fun k => (c.label_comp k).trans (hp _).symm
    }

end ImplicitAtlas.Full.FA.FlowFactors
end
