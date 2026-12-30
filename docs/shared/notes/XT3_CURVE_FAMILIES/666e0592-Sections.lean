import ImplicitAtlas.Specs.Full.DM.ForgetStabilize

/-! Étale topology from local sections agreeing as germs wherever they meet.
No topology on the set of lifts is required initially. -/
noncomputable section
open scoped Topology
open Set Filter
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Sections

variable {X Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
  (U : X → Set Y) (s : X → Y → X)

def top (hU : ∀ a, IsOpen (U a)) : TopologicalSpace X where
  IsOpen V := ∀ a, IsOpen (U a ∩ s a ⁻¹' V)
  isOpen_univ := fun a => by simpa using hU a
  isOpen_inter := by
    intro V W hV hW a
    have eq : U a ∩ s a ⁻¹' (V ∩ W) = (U a ∩ s a ⁻¹' V) ∩ (U a ∩ s a ⁻¹' W) := by
      ext
      simp only [mem_inter_iff, mem_preimage]
      tauto
    rw [eq]
    exact (hV a).inter (hW a)
  isOpen_sUnion := by
    intro S hS a
    rw [Set.sUnion_eq_biUnion, preimage_iUnion, inter_iUnion]
    refine isOpen_iUnion fun V => ?_
    rw [preimage_iUnion, inter_iUnion]
    exact isOpen_iUnion fun hV => hS V hV a

variable (hU : ∀ a, IsOpen (U a))

theorem continuous {f : X → Z}
    (hf : ∀ a, ContinuousOn (f ∘ s a) (U a)) :
    @Continuous X Z (top U s hU) _ f := by
  letI := top U s hU
  refine continuous_def.mpr fun V hV => ?_
  exact fun a => (hf a).isOpen_inter_preimage (hU a) hV

theorem charts (π : X → Y) (hc : ∀ a, π a ∈ U a) (hs : ∀ a, s a (π a) = a)
    (hr : ∀ a y, y ∈ U a → π (s a y) = y)
    (hg : ∀ a b y, y ∈ U a → y ∈ U b → s a y = s b y →
      ∀ᶠ z in 𝓝 y, s a z = s b z) :
    letI := top U s hU
    IsLocalHomeomorph π ∧ Continuous π ∧ ∀ a, IsOpen (s a '' U a) := by
  letI := top U s hU
  have hp : Continuous π :=
    continuous U s hU (fun a => continuousOn_id.congr (fun y hy => hr a y hy))
  have ho : ∀ a, IsOpen (s a '' U a) := by
    intro a b
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro y ⟨hy, x, hx, he⟩
    have e : x = y := (hr a x hx).symm.trans ((congrArg π he).trans (hr b y hy))
    subst x
    filter_upwards [(hU a).mem_nhds hx, (hU b).mem_nhds hy, hg a b y hx hy he]
      with z hza hzb hz
    exact ⟨hzb, z, hza, hz⟩
  refine ⟨?_, hp, ho⟩
  intro a
  let e : PartialHomeomorph X Y :=
    { toFun := π
      invFun := s a
      source := s a '' U a
      target := U a
      map_source' := by
        rintro _ ⟨y,hy,rfl⟩
        rwa [hr a y hy]
      map_target' := fun y hy => ⟨y,hy,rfl⟩
      left_inv' := by
        rintro _ ⟨y,hy,rfl⟩
        rw [hr a y hy]
      right_inv' := fun y hy => hr a y hy
      open_source := ho a
      open_target := hU a
      continuousOn_toFun := hp.continuousOn
      continuousOn_invFun := by
        intro y hy V hV
        obtain ⟨W,hW,hWo,hyW⟩ := mem_nhds_iff.mp hV
        change s a ⁻¹' V ∈ 𝓝[U a] y
        exact mem_of_superset (mem_nhdsWithin_of_mem_nhds ((hWo a).mem_nhds ⟨hy,hyW⟩))
          (fun z hz => hW hz.2) }
  exact ⟨e, ⟨π a, hc a, hs a⟩, rfl⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Sections
