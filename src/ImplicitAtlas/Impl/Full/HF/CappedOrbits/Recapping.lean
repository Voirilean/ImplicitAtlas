import ImplicitAtlas.Specs.Full.HF.CappedOrbits

/-! HF01. The zero translation on the quotient, the induced action on
periodic orbits, and the bridge to FA at a vertex. -/
noncomputable section
namespace ImplicitAtlas.Full.HF

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
  {D : DiskChain} {x : X} {H : Hamiltonian M}

theorem recaps_zero_iff (p q : CappedLoop D M x) : Recaps D 0 p q ↔ p = q := by
  constructor
  · rintro ⟨l, u, v, rfl, rfl, h⟩
    exact congrArg (CappedLoop.mk l) ((sameCap_iff D v u).mpr h).symm
  · rintro rfl
    obtain ⟨l, c⟩ := p
    obtain ⟨u, rfl⟩ := Quotient.exists_rep c
    exact ⟨l, u, u, rfl, rfl, (sameCap_iff D u u).mp rfl⟩

theorem recaps_forget {p q : CappedLoop D M x} {a : sphereGroup D x}
    (h : Recaps D a p q) : p.base = q.base := by
  obtain ⟨l, u, v, rfl, rfl, _⟩ := h
  rfl

/-- The action descends to the orbit subtype by the unchanged base loop. -/
def recapOrbit (h : CoverStatement M) (a : sphereGroup D x) (p : P_H D H x) :
    P_H D H x :=
  ⟨Classical.choose (h D x).2.2 a p.val,
    ((Classical.choose_spec (h D x).2.2).2.2.2.2.2.2 H a p.val).mpr p.property⟩

theorem recapOrbit_eq (h : CoverStatement M) (a : sphereGroup D x) (p q : P_H D H x) :
    recapOrbit h a p = q ↔ Recaps D a p.val q.val := by
  rw [← (Classical.choose_spec (h D x).2.2).1 a p.val q.val]
  exact Subtype.ext_iff

theorem recapOrbit_add (h : CoverStatement M) (a b : sphereGroup D x) (p : P_H D H x) :
    recapOrbit h (a + b) p = recapOrbit h a (recapOrbit h b p) :=
  Subtype.ext ((Classical.choose_spec (h D x).2.2).2.2.2.1 a b p.val)

theorem recapOrbit_free (h : CoverStatement M) (a : sphereGroup D x) (p : P_H D H x) :
    recapOrbit h a p = p ↔ a = 0 := by
  constructor
  · exact fun hp => (Classical.choose_spec (h D x).2.2).2.2.2.2.1 a p.val (congrArg Subtype.val hp)
  · rintro rfl
    exact (recapOrbit_eq h 0 p p).mpr ((recaps_zero_iff p.val p.val).mpr rfl)

/-- The geometric period statement gives the FA grading and action increments
on the actual vertex family, without any extra choices of functions. -/
theorem generator_difference {Z : FA.SemiBase} (K : Z.cell 0 → Hamiltonian M)
    (F : ∀ z, Flow (K z)) (reg : ∀ z, Regular (F z)) (h : PeriodStatement M)
    (hr : RecappingStatement M) (c : sphereGroup D x →+ ℤ) (r : sphereGroup D x →+ ℝ)
    (hc : ChernPeriod D M c) (ha : AreaPeriod D M r)
    (z : Z.cell 0) (a : sphereGroup D x) (p q : P_H D (K z) x) (hpq : Recaps D a p.val q.val) :
    let P := generators D (Z := Z) x K F reg h
    (P.grade z q - P.grade z p, P.action z q - P.action z p) = spherePeriod c r a := by
  let values := (h D x).2.2 (K z) (F z) (reg z)
  exact hr D x c r hc ha (K z) (F z) (reg z) a p q hpq _ _ _ _
    (Classical.choose_spec (values p).1.exists) (Classical.choose_spec (values q).1.exists)
    (Classical.choose_spec (values p).2.exists) (Classical.choose_spec (values q).2.exists)

end ImplicitAtlas.Full.HF
end
