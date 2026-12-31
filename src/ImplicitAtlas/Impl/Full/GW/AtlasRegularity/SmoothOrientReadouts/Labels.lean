import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Proper
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Families

/-! Each target marking is an ordered choice in the moving intersection set.
There is no disjointness requirement from the forgotten auxiliary markings. -/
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

def intersections (v : Par m) : Set B.P.T :=
  {p | B.U (v,p) ∈ A.Div.interior}

/-- Missing the divisor at a central point is an open condition on the
moving fibre. Transversality for the target representative excludes the boundary. -/
theorem miss (p : B.P.T) (hp : B.P.F.proj p = B.b (d z))
    (hm : p ∉ A.intersections B (d z)) :
    ∀ᶠ q in 𝓝 (d z,p), B.P.F.proj q.2 = B.b q.1 → q.2 ∉ A.intersections B q.1 := by
  letI := W.hausdorff
  obtain ⟨r,_,hr,_,htr,_⟩ := A.center_rep
  obtain ⟨j,hj⟩ := B.center_on r hr
  obtain ⟨c,hc⟩ := (B.P.realise (B.b (d z))).surjective ⟨p,hp⟩
  obtain ⟨a,rfl⟩ := j.hom.surjective c
  have he : (B.P.realise (B.b (d z)) (j.hom a)).val = p := congrArg Subtype.val hc
  have hv := hj a
  rw [he] at hv
  have hn : B.U (d z,p) ∉ A.Div.carrier := by
    intro h
    refine hm ⟨h,fun h' => ?_⟩
    have hpre : a ∈ r.val.u ⁻¹' A.Div.bdry := show r.val.u a ∈ A.Div.bdry by rw [hv]; exact h'
    rw [htr.2.1] at hpre
    exact hpre
  obtain ⟨N,G,hN,hg⟩ := B.ext p hp
  have h0 := hg.2.2 (d z,p) hN B.mem hp
  have hGn : G (d z,p) ∈ A.Div.carrierᶜ := by rw [h0]; exact hn
  have hcG := (hg.2.1.contMDiffAt (hg.1.mem_nhds hN)).continuousAt
  have hv' : ∀ᶠ q in 𝓝 (d z,p), q.1 ∈ B.O :=
    continuousAt_fst.eventually (B.op.eventually_mem B.mem)
  filter_upwards [hg.1.mem_nhds hN,hv',
    hcG.eventually (A.Div.compact.isClosed.isOpen_compl.eventually_mem hGn)] with q hq hq' hG
  intro he' hcar
  rw [hg.2.2 q hq hq' he'] at hG
  exact hG hcar.1

def LocalRoots : Prop :=
  ∀ p, B.P.F.proj p = B.b (d z) → p ∈ A.intersections B (d z) →
    ∃ t : Par m → B.P.T, t (d z) = p ∧
      ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, TotalModel g (n+B.ℓ)) 1 t (d z) ∧
      (∀ᶠ v in 𝓝 (d z), B.P.F.proj (t v) = B.b v ∧ t v ∈ A.intersections B v) ∧
      ∀ᶠ q in 𝓝 (d z,p), B.P.F.proj q.2 = B.b q.1 →
        q.2 ∈ A.intersections B q.1 → q.2 = t q.1

theorem branches_of_local (hl : A.LocalRoots B) :
    ∃ (I : Type) (_ : Finite I) (t : I → Par m → B.P.T),
      (∀ i, ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, TotalModel g (n+B.ℓ)) 1 (t i) (d z)) ∧
      ∀ᶠ v in 𝓝 (d z), Function.Injective (fun i => t i v) ∧
        ∀ p, B.P.F.proj p = B.b v ∧ p ∈ A.intersections B v ↔ ∃ i, t i v = p :=
  enumerate_hits B.P (B.op.mem_nhds B.mem) B.base.continuousOn (A.intersections B) (A.miss B) hl

theorem label_tuple {I : Type} {v : Par m} {y : A.P.B} (t : I → B.P.T)
    (ht : ∀ p, B.P.F.proj p = B.b v ∧ p ∈ A.intersections B v ↔ ∃ i, t i = p)
    (j : A.Relabel B v y) (hj : A.Hits B v y j) :
    ∃ l : Fin A.ℓ ↪ I, ∀ i, t (l i) =
      (B.P.realise (B.b v) (j.hom ((A.P.obj y).val.mark (Fin.natAdd n i)))).val := by
  choose l hl using fun i => (ht _).mp
    ⟨(B.P.realise (B.b v) (j.hom ((A.P.obj y).val.mark (Fin.natAdd n i)))).property,hj i⟩
  refine ⟨⟨l,?_⟩,hl⟩
  intro i i' he
  have he' := (hl i).symm.trans ((congrArg t he).trans (hl i'))
  have hj' := j.hom.injective ((B.P.realise (B.b v)).injective (Subtype.ext he'))
  have hv := congrArg Fin.val ((A.P.obj y).val.legal.1 hj')
  exact Fin.ext (Nat.add_left_cancel (show n + i.val = n + i'.val from hv))

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Gauge
