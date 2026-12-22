import ImplicitAtlas.Specs.Full.FA.FModuleStep
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.FaceCoordinates.Main

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory FlowFactors
universe v u
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace FModule
variable (W : FModule C P)

/-- At the selected coordinate retain the datum, including the local index. -/
private theorem component_at {x y : FlowFactors t} {c : Coarsens x y} {h : c.IsFace}
    (p : c.FacePosition h) (i : Fin y.m) (hi : i.val = p.slot.val) :
    ∃ d : FaceDatum (y.factor i) (x.factor (i.cast h.1)),
      d.k.val = p.datum.k.val ∧ W.faceComponent p i = W.toFModuleData.faceMap d := by
  have e : i = p.slot := Fin.ext hi
  subst i
  exact ⟨p.datum, rfl, by simp [faceComponent]⟩

private theorem component_off {x y : FlowFactors t} {c : Coarsens x y} {h : c.IsFace}
    (p : c.FacePosition h) (i : Fin y.m) (hi : i.val ≠ p.slot.val) :
    ∃ e : x.factor (i.cast h.1) = y.factor i,
      W.faceComponent p i = eqToHom (congrArg W.obj e) := by
  have e : i ≠ p.slot := fun h => hi (congrArg Fin.val h)
  exact ⟨(p.other i e).symm, by simp [faceComponent, e]⟩

/-- Moving a face map across transports in the other slots preserves the map.
The coordinate is essential since two different omitted positions may give the same face. -/
private theorem transport_face {A B D E : FlowTriple P}
    (f : FaceDatum B A) (g : FaceDatum E D)
    (h : B = E) (l : A = D) (k : f.k.val = g.k.val) :
    W.toFModuleData.faceMap f ≫ eqToHom (congrArg W.obj h) =
      eqToHom (congrArg W.obj l) ≫ W.toFModuleData.faceMap g := by
  subst E
  subst D
  have he : f.k = g.k := Fin.ext k
  have eq : f = g := by cases f; cases g; cases he; rfl
  subst g
  simp

/-- Pardon (7.1.2), (7.1.6), face-face square at one factor of the final word. -/
theorem faceComponent_square {x y₁ y₂ : FlowFactors t}
    (c₁ : Coarsens x y₁) (h₁ : c₁.IsFace)
    (c₂ : Coarsens x y₂) (h₂ : c₂.IsFace)
    {w : FlowFactors t}
    (d₁ : Coarsens y₁ w) (e₁ : d₁.IsFace)
    (d₂ : Coarsens y₂ w) (e₂ : d₂.IsFace)
    (hne : (d₁.facePosition e₁).gap ≠ (d₂.facePosition e₂).gap)
    (i : Fin w.m) :
    W.faceComponent (c₁.facePosition h₁) (i.cast e₁.1) ≫
      W.faceComponent (d₁.facePosition e₁) i =
    W.faceComponent (c₂.facePosition h₂) (i.cast e₂.1) ≫
      W.faceComponent (d₂.facePosition e₂) i :=
by
  let p := c₁.facePosition h₁
  let q := c₂.facePosition h₂
  let a := d₁.facePosition e₁
  let b := d₂.facePosition e₂
  obtain ⟨ha, hb, rel⟩ := Coarsens.face_square_indices c₁ h₁ c₂ h₂ d₁ e₁ d₂ e₂ hne
  change a.slot.val = q.slot.val at ha
  change b.slot.val = p.slot.val at hb
  change W.faceComponent p (i.cast e₁.1) ≫ W.faceComponent a i =
    W.faceComponent q (i.cast e₂.1) ≫ W.faceComponent b i
  by_cases hp : i.val = p.slot.val
  · obtain ⟨u, ku, hu⟩ := W.component_at p (i.cast e₁.1) hp
    obtain ⟨v, kv, hv⟩ := W.component_at b i (hp.trans hb.symm)
    rw [hu, hv]
    by_cases hq : i.val = q.slot.val
    · obtain ⟨s, ks, hs⟩ := W.component_at q (i.cast e₂.1) hq
      obtain ⟨r, kr, hr⟩ := W.component_at a i (hq.trans ha.symm)
      rw [hs, hr]
      rcases rel with ⟨hne', -⟩ | ⟨-, h | h⟩
      · exact (hne' (hp.symm.trans hq)).elim
      · apply W.face_face r v u s <;> simp only [kr, kv, ku, ks] <;>
          first | exact h.1 | exact h.2.1 | exact h.2.2
      · symm
        apply W.face_face v r s u <;> simp only [kr, kv, ku, ks] <;>
          first | exact h.1 | exact h.2.1 | exact h.2.2
    · obtain ⟨l, hl⟩ := W.component_off q (i.cast e₂.1) hq
      obtain ⟨m, hm⟩ := W.component_off a i (fun h => hq (h.trans ha))
      rw [hl, hm]
      rcases rel with ⟨-, -, eq⟩ | ⟨eq, -⟩
      · exact W.transport_face u v m l (ku.trans (eq.symm.trans kv.symm))
      · exact (hq (hp.trans eq)).elim
  · obtain ⟨l, hl⟩ := W.component_off p (i.cast e₁.1) hp
    obtain ⟨m, hm⟩ := W.component_off b i (fun h => hp (h.trans hb))
    rw [hl, hm]
    by_cases hq : i.val = q.slot.val
    · obtain ⟨u, ku, hu⟩ := W.component_at q (i.cast e₂.1) hq
      obtain ⟨v, kv, hv⟩ := W.component_at a i (hq.trans ha.symm)
      rw [hu, hv]
      rcases rel with ⟨-, eq, -⟩ | ⟨eq, -⟩
      · exact (W.transport_face u v m l (ku.trans (eq.symm.trans kv.symm))).symm
      · exact (hp (hq.trans eq.symm)).elim
    · obtain ⟨l', hl'⟩ := W.component_off q (i.cast e₂.1) hq
      obtain ⟨m', hm'⟩ := W.component_off a i (fun h => hq (h.trans ha))
      rw [hl', hm', eqToHom_trans, eqToHom_trans]

end FModule
end ImplicitAtlas.Full.FA
end
