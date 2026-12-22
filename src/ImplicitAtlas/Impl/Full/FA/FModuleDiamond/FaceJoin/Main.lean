import ImplicitAtlas.Specs.Full.FA.FModuleStep

/-! The square for two elementary inner faces, Pardon §7.1, (7.1.2)–(7.1.6).
We work with positions in the original simplex, even when its faces repeat. -/

noncomputable section
namespace ImplicitAtlas.Full.FA.FlowFactors.Coarsens

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {x y z w : FlowFactors t}

private def chainSet (u : FlowFactors t) : Finset (Fin (t.n + 1)) :=
  Finset.univ.image u.j

private theorem chainCard (u : FlowFactors t) : (chainSet u).card = u.ell + 1 := by
  rw [chainSet, Finset.card_image_of_injective _ u.j_mono.injective,
    Finset.card_univ, Fintype.card_fin]

private theorem chainSub (c : Coarsens x y) : chainSet x ⊆ chainSet y := by
  intro k hk
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
  exact Finset.mem_image.mpr ⟨c.ιj i, Finset.mem_univ _, c.j_comp i⟩

/-- Enlarging the chain alone preserves the labels in the total generator space. -/
private theorem enlarge (s : Finset (Fin (t.n + 1))) (l : ℕ)
    (hs : s.card = l + 1) (sub : chainSet x ⊆ s) :
    ∃ w : FlowFactors t, Nonempty (Coarsens x w) ∧ w.m = x.m ∧
      w.ell = l ∧ chainSet w = s := by
  let e := s.orderEmbOfFin hs
  have cover (i) : ∃ k, e k = x.j i := by
    change x.j i ∈ Set.range (s.orderEmbOfFin hs)
    rw [Finset.range_orderEmbOfFin]
    exact sub (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  choose b hb using cover
  have bm : StrictMono b := by
    intro i j hij
    apply e.strictMono.lt_iff_lt.mp
    rw [hb, hb]
    exact x.j_mono hij
  have b₀ : b 0 = 0 := by
    apply le_antisymm _ (Fin.zero_le _)
    apply e.strictMono.le_iff_le.mp
    rw [hb, x.j_first]
    exact Fin.zero_le _
  have b₁ : b (Fin.last x.ell) = Fin.last l := by
    apply le_antisymm (Fin.le_last _) _
    apply e.strictMono.le_iff_le.mp
    rw [hb, x.j_last]
    exact Fin.le_last _
  have hv (i) : Z.vertexAt t.σ (x.j (x.a i)) = Z.vertexAt t.σ (e (b (x.a i))) :=
    congrArg (Z.vertexAt t.σ) (hb _).symm
  let p := fun i => cast (congrArg P.gen (hv i)) (x.label i)
  have hp (i) : (⟨_, p i⟩ : P.total) = ⟨_, x.label i⟩ := total_cast (hv i) _
  let w : FlowFactors t := {
    m := x.m
    ell := l
    j := e
    j_mono := e.strictMono
    j_first := by rw [← b₀, hb, x.j_first]
    j_last := by rw [← b₁, hb, x.j_last]
    a := fun i => b (x.a i)
    a_mono := bm.monotone.comp x.a_mono
    a_first := by dsimp only; rw [x.a_first, b₀]
    a_last := by dsimp only; rw [x.a_last, b₁]
    label := p
    label_first := (hp _).trans x.label_first
    label_last := (hp _).trans x.label_last
    admissible := by
      intro i
      rcases x.admissible i with ha | ha
      · exact Or.inl (bm ha)
      · exact Or.inr (lt_of_eq_of_lt (action_cast P (hv i.castSucc) _)
          (lt_of_lt_of_eq ha (action_cast P (hv i.succ) _).symm))
  }
  refine ⟨w, ⟨?_⟩, rfl, rfl, ?_⟩
  · exact {
      ιa := id
      ιa_mono := strictMono_id
      ιa_first := rfl
      ιa_last := rfl
      ιj := b
      ιj_mono := bm
      j_comp := hb
      a_comp := fun _ => rfl
      label_comp := hp
    }
  · ext k
    change k ∈ Finset.univ.image e ↔ k ∈ s
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    change k ∈ Set.range (s.orderEmbOfFin hs) ↔ k ∈ s
    rw [Finset.range_orderEmbOfFin]
    rfl

private theorem fullIndex {n m : ℕ} (h : n = m)
    (f : Fin (n+1) → Fin (m+1)) (hf : StrictMono f) (i) :
    (f i).val = i.val := by
  subst m
  rw [show f = id from le_antisymm hf.le_id hf.id_le]
  rfl

/-- Factor through any elementary face whose new position is present.
The breakpoint embedding of an elementary face is an order isomorphism. -/
private theorem throughFace (c : Coarsens x y) (h : c.IsFace)
    (d : Coarsens x w) (sub : chainSet y ⊆ chainSet w) :
    Nonempty (Coarsens y w) := by
  have cover (i) : ∃ k, w.j k = y.j i := by
    obtain ⟨k, _, eq⟩ := Finset.mem_image.mp (sub (Finset.mem_image_of_mem y.j (Finset.mem_univ i)))
    exact ⟨k, eq⟩
  choose b hb using cover
  have bm : StrictMono b := by
    intro i j hij
    apply w.j_mono.lt_iff_lt.mp
    rw [hb, hb]
    exact y.j_mono hij
  let a := fun i => (d.ιa i).cast (congrArg Nat.succ h.1.symm)
  have ha (i) : c.ιa (a i) = d.ιa i :=
    Fin.ext (fullIndex h.1 c.ιa c.ιa_mono (a i))
  refine ⟨{
    ιa := a
    ιa_mono := fun _ _ hij => Fin.lt_def.mpr (Fin.lt_def.mp (d.ιa_mono hij))
    ιa_first := c.ιa_mono.injective (by rw [ha, d.ιa_first, c.ιa_first])
    ιa_last := c.ιa_mono.injective (by rw [ha, d.ιa_last, c.ιa_last])
    ιj := b
    ιj_mono := bm
    j_comp := hb
    a_comp := ?_
    label_comp := ?_
  }⟩
  · intro i
    apply w.j_mono.injective
    rw [hb, d.a_comp, d.j_comp, c.a_comp, c.j_comp, ha]
  · intro i
    rw [c.label_comp, ha, d.label_comp]

private theorem subset_of_gap_eq (d : Coarsens y w) (h : d.IsFace)
    (e : Coarsens z w) (g : e.IsFace)
    (eq : (d.facePosition h).gap = (e.facePosition g).gap) :
    chainSet y ⊆ chainSet z := by
  intro k hk
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
  have len : y.ell + 1 = z.ell + 1 := h.2.symm.trans g.2
  refine Finset.mem_image.mpr ⟨i.cast len, Finset.mem_univ _, ?_⟩
  rw [← e.j_comp, ← d.j_comp]
  apply congrArg w.j
  apply Fin.ext
  rw [(d.facePosition h).skip, (e.facePosition g).skip, eq]
  rfl

/-- The two orders of adding distinct inner vertices give a common chain.
This is the face-face part of the combinatorics underlying (7.1.6). -/
theorem face_join {y₁ y₂ : FlowFactors t}
    (c₁ : Coarsens x y₁) (h₁ : c₁.IsFace)
    (c₂ : Coarsens x y₂) (h₂ : c₂.IsFace) :
    y₁ = y₂ ∨ ∃ (w : FlowFactors t) (d₁ : Coarsens y₁ w) (e₁ : d₁.IsFace)
      (d₂ : Coarsens y₂ w) (e₂ : d₂.IsFace),
      (d₁.facePosition e₁).gap ≠ (d₂.facePosition e₂).gap := by
  by_cases sub : chainSet y₁ ⊆ chainSet y₂
  · obtain ⟨e⟩ := throughFace c₁ h₁ c₂ sub
    exact Or.inl (e.eq_of_lengths (h₁.1.trans h₂.1.symm) (h₁.2.trans h₂.2.symm))
  right
  let s := chainSet y₁ ∪ chainSet y₂
  have small : chainSet x ⊆ chainSet y₁ ∩ chainSet y₂ :=
    fun _ hk => Finset.mem_inter.mpr ⟨chainSub c₁ hk, chainSub c₂ hk⟩
  have strict : chainSet y₂ ⊂ s := by
    refine ⟨Finset.subset_union_right, fun hs => sub ?_⟩
    exact Finset.Subset.trans Finset.subset_union_left hs
  have card : s.card = x.ell + 2 + 1 := by
    have low := Finset.card_lt_card strict
    have high := Finset.card_le_card small
    have bound := Finset.card_union_add_card_inter (chainSet y₁) (chainSet y₂)
    rw [chainCard, h₂.2] at low
    rw [chainCard] at high
    rw [chainCard, chainCard, h₁.2, h₂.2] at bound
    change s.card + _ = _ at bound
    omega
  obtain ⟨w, ⟨d⟩, hm, hl, he⟩ := enlarge s (x.ell+2) card
    (Finset.Subset.trans (chainSub c₁) Finset.subset_union_left)
  obtain ⟨d₁⟩ := throughFace c₁ h₁ d (by rw [he]; exact Finset.subset_union_left)
  obtain ⟨d₂⟩ := throughFace c₂ h₂ d (by rw [he]; exact Finset.subset_union_right)
  have e₁ : d₁.IsFace := ⟨hm.trans h₁.1.symm, by rw [hl, h₁.2]⟩
  have e₂ : d₂.IsFace := ⟨hm.trans h₂.1.symm, by rw [hl, h₂.2]⟩
  exact ⟨w, d₁, e₁, d₂, e₂, fun eq => sub (subset_of_gap_eq d₁ e₁ d₂ e₂ eq)⟩

end ImplicitAtlas.Full.FA.FlowFactors.Coarsens
end
