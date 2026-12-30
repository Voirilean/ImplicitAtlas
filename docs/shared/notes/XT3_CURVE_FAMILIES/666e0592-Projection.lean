import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Window

/-! The modification is a proper surjection and is an isomorphism away from its centre. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.AN.RiemannSphere
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Blowup

namespace Window
variable {X : Type} [TopologicalSpace X] (A : Window X)

def centre : Set X := {x | x ∈ A.D ∧ A.z x = 0 ∧ A.w x = 0}

theorem free_open : IsOpen A.centreᶜ := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  by_cases hd : x ∈ A.D
  · have h := A.opened.mem_nhds hd
    by_cases hz : A.z x = 0
    · have hw : A.w x ≠ 0 := fun e => hx ⟨hd,hz,e⟩
      exact mem_of_superset ((A.hw.continuousAt h).eventually_ne hw)
        fun _ hy h' => hy h'.2.2
    have h' := (A.hz.continuousAt h).eventually_ne hz
    exact mem_of_superset h' fun _ hy he => hy he.2.1
  refine mem_of_superset (A.outside _ hd) ?_
  exact fun y hy he => zero_ne_one (hy.symm.trans (A.inside y he.1 he.2.1).self_of_nhds)

theorem unique {x : X} (hx : x ∉ A.centre)
    {p q : A.T} (hp : A.down p = x) (hq : A.down q = x) : p = q := by
  have h1 : A.record x (A.line p) := hp ▸ A.eqn p
  have h2 : A.record x (A.line q) := hq ▸ A.eqn q
  apply Subtype.ext
  apply Prod.ext (hp.trans hq.symm)
  change A.line p = A.line q
  by_cases hd : x ∈ A.D
  · apply inc_unique _ ((A.in_D hd _).mp h1) ((A.in_D hd _).mp h2)
    by_cases hz : A.z x = 0
    · rw [(A.inside x hd hz).self_of_nhds,one_mul]
      exact Or.inr fun hw => hx ⟨hd,hz,hw⟩
    exact Or.inl hz
  exact ((A.not_D hd _).mp h1).trans ((A.not_D hd _).mp h2).symm

def lift (x : X) : A.T := (A.surj x).choose

theorem down_lift (x : X) : A.down (A.lift x) = x := (A.surj x).choose_spec

theorem lift_down (p : A.T) (hp : A.down p ∉ A.centre) : A.lift (A.down p) = p :=
  A.unique hp (A.down_lift _) rfl

theorem closed_down : IsClosedMap A.down :=
  isClosedMap_fst_of_compactSpace.comp A.closed.isClosedEmbedding_subtypeVal.isClosedMap

theorem proper (K : Set X) (hK : IsCompact K) : IsCompact (A.down ⁻¹' K) := by
  have he : A.down ⁻¹' K = (Subtype.val : A.T → X × RiemannSphere) ⁻¹' (K ×ˢ univ) :=
    Set.ext fun _ => ⟨fun h => ⟨h,trivial⟩,fun h => h.1⟩
  rw [he]
  exact A.closed.isProperMap_subtypeVal.isCompact_preimage
    (hK.prod (isCompact_univ (X := RiemannSphere)))

theorem lift_cont {x : X} (hx : x ∉ A.centre) : ContinuousAt A.lift x := by
  intro V hV
  obtain ⟨U,hUV,ho,hu⟩ := mem_nhds_iff.mp hV
  have h : x ∉ A.down '' Uᶜ := by
    rintro ⟨p,hp,he⟩
    exact hp ((A.unique hx (A.down_lift x) he) ▸ hu)
  apply mem_of_superset ((A.closed_down _ ho.isClosed_compl).isOpen_compl.mem_nhds h)
  intro y hy
  apply hUV
  exact Classical.byContradiction fun he => hy ⟨A.lift y,he,A.down_lift y⟩

def exterior : PartialHomeomorph A.T X where
  toFun := A.down
  invFun := A.lift
  source := A.down ⁻¹' A.centreᶜ
  target := A.centreᶜ
  map_source' _ h := h
  map_target' x hx := by change A.down (A.lift x) ∈ A.centreᶜ; rwa [A.down_lift]
  left_inv' := A.lift_down
  right_inv' x _ := A.down_lift x
  open_source := A.free_open.preimage A.down_cont
  open_target := A.free_open
  continuousOn_toFun := A.down_cont.continuousOn
  continuousOn_invFun _ h := (A.lift_cont h).continuousWithinAt

end Window
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Blowup
