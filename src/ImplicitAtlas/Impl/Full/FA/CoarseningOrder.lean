import ImplicitAtlas.Specs.Full.FA.FlowFactorsCore

/-! The order on the combinatorial data in Pardon, Definition 7.1.7. -/

noncomputable section
namespace ImplicitAtlas.Full.FA.FlowFactors

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {u v w : FlowFactors t}

/-- No factors would identify the two ends both in the simplex and in the total
generator space, contradicting Definition 7.1.3. -/
theorem m_pos (u : FlowFactors t) : 0 < u.m := by
  by_contra! h
  have em : Fin.last u.m = 0 := Fin.ext (by simp; omega)
  have el := u.a_last.symm.trans ((congrArg u.a em).trans u.a_first)
  have en := u.j_last.symm.trans ((congrArg u.j el).trans u.j_first)
  have hp := u.label_last
  rw [em, u.label_first] at hp
  rcases t.allowed with hn | ha
  · have hn' := congrArg Fin.val en
    simp at hn'
    omega
  · exact (ne_of_lt ha) (congrArg (fun z : P.total => P.action z.1 z.2) hp)

private theorem length_le {a b : ℕ} {f : Fin (a + 1) → Fin (b + 1)}
    (hf : StrictMono f) : a ≤ b := by
  simpa using Fintype.card_le_of_injective f hf.injective

theorem ell_le (u : FlowFactors t) : u.ell ≤ t.n := length_le u.j_mono

namespace Coarsens

def refl (u : FlowFactors t) : Coarsens u u where
  ιa := id
  ιa_mono := strictMono_id
  ιa_first := rfl
  ιa_last := rfl
  ιj := id
  ιj_mono := strictMono_id
  j_comp _ := rfl
  a_comp _ := rfl
  label_comp _ := rfl

/-- Breakpoints are retained contravariantly, vertices covariantly. -/
def trans (c : Coarsens u v) (d : Coarsens v w) : Coarsens u w where
  ιa := c.ιa ∘ d.ιa
  ιa_mono := c.ιa_mono.comp d.ιa_mono
  ιa_first := (congrArg c.ιa d.ιa_first).trans c.ιa_first
  ιa_last := (congrArg c.ιa d.ιa_last).trans c.ιa_last
  ιj := d.ιj ∘ c.ιj
  ιj_mono := d.ιj_mono.comp c.ιj_mono
  j_comp k := (d.j_comp _).trans (c.j_comp k)
  a_comp k := (d.a_comp k).trans (congrArg d.ιj (c.a_comp _))
  label_comp k := (d.label_comp k).trans (c.label_comp _)

theorem m_le (c : Coarsens u v) : v.m ≤ u.m := length_le c.ιa_mono

theorem ell_le (c : Coarsens u v) : u.ell ≤ v.ell := length_le c.ιj_mono

/-- Equal lengths force both embeddings to be identities. Recover the labels
from equality in the total space only after identifying their base points. -/
theorem eq_of_lengths (c : Coarsens u v) (hm : u.m = v.m) (he : u.ell = v.ell) :
    u = v := by
  rcases u with ⟨m, l, j, _, _, _, a, _, _, _, p, _, _, _⟩
  rcases v with ⟨m', l', j', _, _, _, a', _, _, _, p', _, _, _⟩
  change m = m' at hm
  change l = l' at he
  subst m' l'
  have ej : c.ιj = id := le_antisymm c.ιj_mono.le_id c.ιj_mono.id_le
  have ea : c.ιa = id := le_antisymm c.ιa_mono.le_id c.ιa_mono.id_le
  have hj : j' = j := by
    funext k
    have h := c.j_comp k
    rw [ej] at h
    exact h
  subst j'
  have ha : a' = a := by
    funext k
    have h := c.a_comp k
    rw [ea, ej] at h
    exact h
  subst a'
  have hp : p' = p := by
    funext k
    have h := c.label_comp k
    rw [ea] at h
    exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
  subst p'
  rfl

end Coarsens

instance : PartialOrder (FlowFactors t) where
  le := Le
  le_refl u := ⟨Coarsens.refl u⟩
  le_trans _ _ _ := fun ⟨c⟩ ⟨d⟩ => ⟨c.trans d⟩
  le_antisymm _ _ := fun ⟨c⟩ ⟨d⟩ =>
    c.eq_of_lengths (le_antisymm d.m_le c.m_le) (le_antisymm c.ell_le d.ell_le)

theorem le_def (u v : FlowFactors t) : u ≤ v ↔ Le u v := Iff.rfl

theorem codim_antitone (h : u ≤ v) : v.codim ≤ u.codim := by
  obtain ⟨c⟩ := (le_def u v).mp h
  exact Nat.add_le_add (Nat.sub_le_sub_right c.m_le 1) (Nat.sub_le_sub_left c.ell_le t.n)

theorem codim_strictAnti (h : u < v) : v.codim < u.codim := by
  obtain ⟨c⟩ := (le_def u v).mp h.le
  have := c.m_le
  have := c.ell_le
  have := v.m_pos
  have := v.ell_le
  unfold codim
  by_contra! hc
  exact h.ne (c.eq_of_lengths (by omega) (by omega))

end ImplicitAtlas.Full.FA.FlowFactors
end
