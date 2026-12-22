import ImplicitAtlas.Specs.Full.EL.LinearizedPerturbation

/-! Local and representative-level reductions in Pardon (B.5.3)–(B.5.9)
and (C.5.4)–(C.5.8). -/
noncomputable section
namespace ImplicitAtlas.Full.EL
variable {ι : Type} [Fintype ι] [DecidableEq ι] (L : LinearizedDatum ι)

/-- Subtracting the coefficient leaves the covariant derivative, including
its connection coefficients even in a nonparallel frame. -/
theorem connectionPart_core (a : L.data.A) :
    connectionPart (L.data.op a) (L.coreZ a) =
      ChartFirstOrder.fromConnection L.connection a (L.fibre.J a) (fun _ => 0) := by
  rw [L.coreFormula]
  simp [connectionPart, ChartFirstOrder.fromConnection]

theorem connectionPart_end (e : L.data.E) :
    connectionPart (L.data.endData e).op (L.ends e).Z =
      cylindricalDbar (L.ends e).scale (L.ends e).J (L.ends e).Γs (L.ends e).Γt
        (fun _ => 0) := by
  rw [(L.ends e).formula]
  simp [connectionPart, cylindricalDbar]

/-- The moving-point and E terms together factor through a finite-dimensional
space, before passing to Sobolev classes. -/
def finiteTermMap : ((Fin L.r → ι → ℝ) × L.E) →ₗ[ℝ] SectionFamily L.data.A ι where
  toFun p := L.finiteTerms p.1 p.2
  map_add' p q := by
    simp only [LinearizedDatum.finiteTerms, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      map_add, neg_add, Finset.sum_add_distrib]
    abel
  map_smul' c p := by
    simp [LinearizedDatum.finiteTerms, Finset.smul_sum, smul_neg, smul_add]

theorem finiteTermMap_range :
    FiniteDimensional ℝ (LinearMap.range (finiteTermMap L)) := by
  infer_instance

theorem mem_tangencySpace {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {rep : X → SectionFamily L.data.A ι → Prop}
    (ev : MarkedEvaluations L X rep) (x : X) :
    x ∈ tangencySpace L ev ↔ ∀ j, ev.ev j x ∈ L.tangent j := by
  simp [tangencySpace, Submodule.mem_iInf]

variable (k : ℕ) (δb δm : ℝ) (R : ComparisonRealization L.data k δb δm)

/-- For (B.5.9) it suffices to produce an ordinary representative whose
pullback represents the given weighted element. This does not require
literal equality of two choices of an a.e. representative. -/
theorem nodalLifting_iff_representative :
    NodalLifting L k δb δm R ↔
      ∀ (x : R.XsW) (η : R.XtOrd), R.opW x = R.incT η →
        ∃ u ∈ ordinarySrcSections L.data k δb δm,
          R.relSW x (incSrcRep L.data δb δm u) := by
  constructor
  · intro lift x η h
    obtain ⟨v, rfl⟩ := lift x ⟨η, h.symm⟩
    obtain ⟨u, hu⟩ := R.classSOrd.exists_rep v
    exact ⟨u, R.classSOrd.rep_mem v u hu, R.incS_rep v u hu⟩
  · rintro h x ⟨η, hη⟩
    obtain ⟨u, hu, hx⟩ := h x η hη.symm
    obtain ⟨v, hv⟩ := R.classSOrd.surj u hu
    exact ⟨v, R.classSW.unique _ _ _ (R.incS_rep v u hv) hx⟩

/-- The lift is a solution downstairs. The lower solution is unique as
a lift of x, not necessarily unique among solutions with RHS η. -/
theorem NodalLifting.unique_lift (h : NodalLifting L k δb δm R)
    (x : R.XsW) (η : R.XtOrd) (hx : R.opW x = R.incT η) :
    ∃! y : R.XsOrd, R.incS y = x ∧ R.opOrd y = η := by
  obtain ⟨y, hy⟩ := h x ⟨η, hx.symm⟩
  refine ⟨y, ⟨hy, R.incT_injective ?_⟩, fun z hz => R.incS_injective (hz.1.trans hy.symm)⟩
  rw [← R.commute, hy, hx]

end ImplicitAtlas.Full.EL
end
