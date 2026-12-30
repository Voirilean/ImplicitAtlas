import ImplicitAtlas.Impl.Full.EQ.ClosedStratumRangeUpper.Basic

namespace ImplicitAtlas.Full.EQ

/-- Product and face steps preserve support in the smaller diagram, so the
stratum embedding of the closed piece has upper image (Pardon, §7.1). -/
theorem closed_stratum_range_upper : ClosedStratumRangeUpperStatement := by
  intro Z P H instH E A C B E0 i t
  let supported (u : FA.FlowFactors t) := ∀ j : Fin u.m, E0.X.Supp (u.factor j)
  have mem_iff (v : E.X.Strata t) :
      v ∈ Set.range (i.stratum t) ↔ supported v.1 := by
    constructor
    · rintro ⟨u, rfl⟩
      rw [i.stratum_factors]
      exact u.2
    · intro hv
      let u : E0.X.Strata t := ⟨v.1, hv⟩
      exact ⟨u, Subtype.ext (i.stratum_factors t u)⟩
  have transport {u w : FA.FlowFactors t} (h : u ≤ w) (hu : supported u) :
      supported w := by
    replace h := (FA.FlowFactors.le_iff_reflTransGen u w).mp h
    induction h with
    | refl => exact hu
    | tail _ step ih =>
      intro j
      obtain ⟨c, hp | hf⟩ := step
      · rcases c.prod_factor hp j with ⟨k, e⟩ | ⟨k, l, _, ⟨d⟩⟩
        · rw [e]
          exact ih k
        · exact FA.FModule.Supp.of_prodDatum E0.X d (ih k) (ih l)
      · obtain ⟨k, _, e | hd⟩ := c.face_factor hf j
        · rw [e]
          exact ih k
        · obtain ⟨d⟩ := hd
          exact FA.FModule.Supp.of_faceDatum E0.X d (ih k)
  intro v w hvw hv
  exact (mem_iff w).mpr
    (transport ((FA.FModule.Strata.le_iff E.X v w).mp hvw) ((mem_iff v).mp hv))

end ImplicitAtlas.Full.EQ
