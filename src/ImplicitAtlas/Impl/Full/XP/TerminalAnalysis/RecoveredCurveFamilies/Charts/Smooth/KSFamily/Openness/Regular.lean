import ImplicitAtlas.Specs.Full.DM.CurveFamilyData

/-!
# Node-free fibres: the projection is a complex submersion

Deligne–Mumford 1969, §1, Lemmas 1.3 and 1.4; Pardon, arXiv:1309.2370, Appendix B.1.3.

If every fibre of a curve family is node-free, the normalization of each fibre is injective, so
`FibreNormalization.two_lifts` leaves no critical point of the projection.  The real derivative is
then surjective, and it is the restriction of scalars of the complex derivative.

`LiftVec` and `IsLift` package the data and the four premises of `KSInjective`, for use by the
openness argument.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

variable {g n : ℕ}

/-- Vectors of the total model along the normalization of the fibre over `b`. -/
abbrev LiftVec (F : CurveFamilyData g n) (b : F.B) : Type :=
  (F.geom.norm b).surface.carrier → TotalModel g n

/-- `ξ` is a holomorphic lift of the base tangent vector `v` along the fibre over `b`, tangent to
the marks.  These are exactly the four premises of `KSInjective`. -/
structure IsLift (F : CurveFamilyData g n) (b : F.B) (v : BaseModel g n) (ξ : LiftVec F b) :
    Prop where
  holo : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, TotalModel g n)).tangent ω
    (fun z => (⟨((F.geom.norm b).ν z).val, ξ z⟩ : TangentBundle 𝓘(ℂ, TotalModel g n) F.T))
  compat : ∀ z z', (F.geom.norm b).ν z = (F.geom.norm b).ν z' → ξ z = ξ z'
  proj : ∀ z, (show BaseModel g n from
    mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj
      ((F.geom.norm b).ν z).val (ξ z)) = v
  marks : ∀ i z, ((F.geom.norm b).ν z).val = F.F.mark i b →
    ξ z = (show TotalModel g n from
      mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (F.F.mark i) b v)

/-- `KSInjective` restated through `IsLift`. -/
theorem ksInjective_iff (F : CurveFamilyData g n) (b : F.B) :
    KSInjective F b ↔ ∀ v ξ, IsLift F b v ξ → v = 0 :=
  ⟨fun h v ξ hl => h v ξ hl.holo hl.compat hl.proj hl.marks,
   fun h v ξ h1 h2 h3 h4 => h v ξ ⟨h1, h2, h3, h4⟩⟩

/-- The normalization of a node-free fibre is injective. -/
theorem normalization_injective (F : CurveFamilyData g n) (b : F.B)
    (h : (F.obj b).val.curve.nodes = ∅) : Function.Injective (F.geom.norm b).ν := by
  intro w1 w2 he
  obtain ⟨z1, rfl⟩ := (F.norm b).surjective w1
  obtain ⟨z2, rfl⟩ := (F.norm b).surjective w2
  have hν : (F.obj b).val.curve.ν z1 = (F.obj b).val.curve.ν z2 := by
    apply (F.realise b).injective
    apply Eq.trans (F.descent b z1)
    exact he.trans (F.descent b z2).symm
  have hz : z1 = z2 := by
    by_contra hne
    have hmem : (F.obj b).val.curve.ν z1 ∈ (F.obj b).val.curve.nodes :=
      ⟨z1, z2, hne, rfl, hν.symm⟩
    rw [h] at hmem
    exact hmem
  rw [hz]

/-- A family with node-free fibres has no real critical points. -/
theorem mem_smoothLocus_of_nodefree (F : CurveFamilyData g n)
    (hnodes : ∀ x : F.B, (F.obj x).val.curve.nodes = ∅) (y : F.T) :
    y ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) := by
  by_contra hy
  obtain ⟨z, w, hne, hz⟩ := (F.geom.norm (F.F.proj y)).two_lifts ⟨y, rfl⟩ hy
  exact hne (normalization_injective F _ (hnodes _)
    (((hz z).2 (Or.inl rfl)).trans ((hz w).2 (Or.inr rfl)).symm))

/-- A family with node-free fibres is a holomorphic submersion. -/
theorem regular_of_nodefree :
    ∀ (g n : ℕ) (_hg : stableRange g n) (F : CurveFamilyData g n)
      (_hnodes : ∀ x : F.B, (F.obj x).val.curve.nodes = ∅),
      ∀ y : F.T, Function.Surjective
        (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y) := by
  intro g n _ F hnodes y
  have hd : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y :=
    (F.hol y).mdifferentiableAt le_top
  have h1 := hd.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, BaseModel g n) F.F.proj y
      ((show TotalModel g n →L[ℂ] BaseModel g n from
        mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y).restrictScalars ℝ) := by
    refine ⟨h1.1, ?_⟩
    have h := h1.2
    simp only [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h ⊢
    exact h.restrictScalars ℝ
  have hr : Function.Surjective
      (mfderiv 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, BaseModel g n) F.F.proj y) :=
    mem_smoothLocus_of_nodefree F hnodes y
  rw [h2.mfderiv] at hr
  exact hr

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness
