import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Labels

/-! One chart for each ordered subtuple suffices, even if several tuples
give isomorphic marked curves. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW.SmoothOrient
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Gauge

variable {g n m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  [TopologicalSpace ↥(locus J β α)]
  {e d : PartialHomeomorph ↥(locus J β α) (Par m)} {z : ↥(locus J β α)}
  (A : Gauge e z)
  (B : Gauge d z)

/-- The local re-marking problem for just one tuple of distinct sections. -/
def Remark : Prop :=
  ∀ t : Fin A.ℓ → Par m → B.P.T,
    Function.Injective (fun i => t i (d z)) →
    (∀ i, ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, TotalModel g (n+B.ℓ)) 1 (t i) (d z)) →
    (∀ i, ∀ᶠ v in 𝓝 (d z), B.P.F.proj (t i v) = B.b v ∧ t i v ∈ A.intersections B v) →
    ∃ (Q : CurvePatch g (n+A.ℓ)) (a : Par m → Q.B) (ρ : Par m → Q.T → B.P.T),
      VersalPatch Q ∧
      ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, BaseModel g (n+A.ℓ)) 1 a (d z) ∧
      (∀ s : Par m → Q.T,
        ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, TotalModel g (n+A.ℓ)) 1 s (d z) →
        (∀ᶠ v in 𝓝 (d z), Q.F.proj (s v) = a v) →
        ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, TotalModel g (n+B.ℓ)) 1
          (fun v => ρ v (s v)) (d z)) ∧
      ∀ᶠ v in 𝓝 (d z), ∃ j : MarkedCurve.Iso (dropAux (n := n) (Q.obj (a v)).val)
          (dropAux (n := n) (B.P.obj (B.b v)).val),
        (∀ c, ρ v (Q.realise (a v) c).val = (B.P.realise (B.b v) (j.hom c)).val) ∧
        ∀ l : Fin A.ℓ, (B.P.realise (B.b v)
          (j.hom ((Q.obj (a v)).val.mark (Fin.natAdd n l)))).val = t l v

private theorem extend_iso {l : ℕ} {C D : MarkedCurve g (n+l)} {M : MarkedCurve g n}
    (i : MarkedCurve.Iso (dropAux (n := n) C) M)
    (j : MarkedCurve.Iso (dropAux (n := n) D) M)
    (h : ∀ k : Fin l, i.hom (C.mark (Fin.natAdd n k)) = j.hom (D.mark (Fin.natAdd n k))) :
    ∃ e : MarkedCurve.Iso C D, ∀ c, i.hom c = j.hom (e.hom c) := by
  let f := i.trans j.symm
  have hm : ∀ k : Fin (n+l), f.hom (C.mark k) = D.mark k := by
    intro k
    obtain ⟨t,rfl⟩ := (finSumFinEquiv (m := n) (n := l)).surjective k
    cases t with
    | inl t =>
      rw [finSumFinEquiv_apply_left]
      exact f.hom_mark t
    | inr t =>
      rw [finSumFinEquiv_apply_right]
      change j.hom.symm (i.hom _) = _
      rw [h,j.hom.symm_apply_apply]
  exact ⟨⟨f.lift,f.hom,f.hom_ν,hm⟩,fun c => (j.hom.apply_symm_apply (i.hom c)).symm⟩

set_option maxHeartbeats 1600000 in
theorem markings_of_local (hl : A.LocalRoots B) (hr : A.Remark B) : A.Markings B := by
  classical
  obtain ⟨I,hI,t,ht,he⟩ := A.branches_of_local B hl
  letI := hI
  let K := Fin A.ℓ ↪ I
  have hi (l : K) : Function.Injective (fun i => t (l i) (d z)) :=
    he.self_of_nhds.1.comp l.injective
  have hy (l : K) (i : Fin A.ℓ) : ∀ᶠ v in 𝓝 (d z),
      B.P.F.proj (t (l i) v) = B.b v ∧ t (l i) v ∈ A.intersections B v :=
    he.mono fun _ h => (h.2 _).mpr ⟨l i,rfl⟩
  choose Q a ρ hQ ha hρ hj using fun l : K =>
    hr (fun i => t (l i)) (hi l) (fun i => ht (l i)) (hy l)
  refine ⟨K,inferInstance,Q,a,ρ,fun l => ⟨hQ l,ha l,hρ l⟩,?_⟩
  filter_upwards [he,eventually_all.mpr hj] with v hv hj'
  constructor
  · intro l
    obtain ⟨j,hjv,hm⟩ := hj' l
    refine ⟨j,hjv,fun i => ?_⟩
    rw [hm]
    exact ((hv.2 _).mpr ⟨l i,rfl⟩).2
  · intro y j h
    obtain ⟨l,hl'⟩ := A.label_tuple B (fun i => t i v) hv.2 j h
    obtain ⟨i,hi',hm⟩ := hj' l
    obtain ⟨e',he'⟩ := extend_iso i j (fun r =>
      (B.P.realise (B.b v)).injective (Subtype.ext ((hm r).trans (hl' r))))
    refine ⟨l,e',fun c => ?_⟩
    rw [hi',he']

/-- The same argument in the original source and in the second chart.
The set of observations is chosen only after both families are fixed. -/
theorem readouts_of_local (hl : A.LocalRoots A) (hr : A.Remark A)
    (hl' : A.LocalRoots B) (hr' : A.Remark B) :
    ∃ T : ↥(locus J β α) → Set (Par m),
      (∀ᶠ v in 𝓝 (e z), v - e z ∈ T (e.symm v)) ∧
      Branches T e.symm (e z) ∧ Branches T d.symm (d z) :=
  A.of_presentations
    (A.present A (A.lifts_of_markings A (A.markings_of_local A hl hr)))
    (A.present B (A.lifts_of_markings B (A.markings_of_local B hl' hr')))

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Gauge
