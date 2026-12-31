import ImplicitAtlas.Impl.Full.EQ.OpenOrientationIdentification.Normal
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata.Orientation

/-!
Pardon, arXiv:1309.2370v6, Definitions 4.1.1–3 and Appendix A.6.2. The orientation data
induced on an open restriction of an implicit atlas: the pulled back orientation system, the
identification on each chart, sections over arbitrary subsets and the values in local homology.
-/

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas ImplicitAtlas.Full
open ImplicitAtlas.Full.GA.UniversalIdent (heq_eqToHom)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata (pbSystem pbFib SecAlong
  secAlong_pb isSection_image)

noncomputable section

namespace ImplicitAtlas.Impl.Full.EQ.OpenOrientationIdentification.Proof

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {X X₀ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace X₀]
  [CompactSpace X₀] [T2Space X₀] {ι ι₀ : Type} [DecidableEq ι] [DecidableEq ι₀] {d d₀ : ℤ}
  {M : GA.Atlas X ι d} {N : GA.Atlas X₀ ι₀ d₀} {r : ι₀ ≃ ι} {j : X₀ → X}
  {V : ∀ I, Set (M.charts.space I)} (H : GA.OpenRestriction M r N.toPre j V)

/-- Sections of the pulled back system over an arbitrary subset are the sections over the
image. -/
theorem section_iff (hj : IsOpenEmbedding j) (O : GA.OrientationSystem X ℤ) (K : Set X₀)
    (ν : ∀ x : ↥K, (pbSystem O j hj.continuous).fiber x.val) :
    GA.IsSection (pbSystem O j hj.continuous) K ν ↔
      ∃ μ : ∀ z : ↥(j '' K), O.fiber z.val, GA.IsSection O (j '' K) μ ∧
        ∀ x : ↥K, μ ⟨j x.val, Set.mem_image_of_mem _ x.property⟩ =
          pbFib O j hj.continuous x.val (ν x) := by
  have h1 : GA.IsSection (pbSystem O j hj.continuous) K ν ↔
      SecAlong (pbSystem O j hj.continuous) id K ν := by
    constructor
    · intro h x
      obtain ⟨V, hV, a, e⟩ := h x
      exact ⟨V, a, V, V.2, hV, fun y hy => ⟨hy, e y hy⟩⟩
    · intro h x
      obtain ⟨V, a, W, hW, hxW, e⟩ := h x
      obtain ⟨h0, _⟩ := e x hxW
      refine ⟨V ⊓ ⟨W, hW⟩, ⟨h0, hxW⟩,
        (pbSystem O j hj.continuous).openModule.res V _ inf_le_left a, fun y hy => ?_⟩
      obtain ⟨h2, e2⟩ := e y hy.2
      rw [HA.openGerm_res]
      exact e2
  rw [h1, secAlong_pb (K := K) (j := id) j hj.continuous O continuous_id ν]
  constructor
  · intro h
    have key : ∀ z : ↥(j '' K), ∃ w : O.fiber z.val, ∀ x : ↥K, j x.val = z.val →
        HEq w (pbFib O j hj.continuous x.val (ν x)) := by
      rintro ⟨_, x0, hx0, rfl⟩
      refine ⟨pbFib O j hj.continuous x0 (ν ⟨x0, hx0⟩), fun x hx => ?_⟩
      obtain rfl : x = ⟨x0, hx0⟩ := Subtype.ext (hj.injective hx)
      exact HEq.rfl
    choose μ hμ using key
    have hF : ∀ x : ↥K, μ ⟨j x.val, Set.mem_image_of_mem _ x.property⟩ =
        pbFib O j hj.continuous x.val (ν x) :=
      fun x => eq_of_heq (hμ _ x rfl)
    exact ⟨μ, isSection_image hj.toIsEmbedding.toIsInducing h μ hF, hF⟩
  · rintro ⟨μ, hμ, hF⟩ z
    obtain ⟨V, hV, a, e⟩ := hμ ⟨j z.val, Set.mem_image_of_mem _ z.property⟩
    refine ⟨V, a, j ⁻¹' V, V.2.preimage hj.continuous, hV, fun y hy => ⟨hy, ?_⟩⟩
    exact (hF y).symm.trans (e ⟨j y.val, Set.mem_image_of_mem _ y.property⟩ hy)

/-- The induced orientation data on the open restriction. -/
def layer (hd : d₀ = d) (hj : IsOpenEmbedding j) (O : GA.OrientationSystem X ℤ)
    (a : GA.OrientationIdentification M ℤ O) :
    ImplicitAtlas.Full.EQ.OpenOrientation.Layer N j O where
  system := pbSystem O j hj.continuous
  ident := ident H hd hj O a
  beta x :=
    { toFun := fun v => pbFib O j hj.continuous x v
      invFun := fun w => (pbFib O j hj.continuous x).symm w
      left_inv := fun v => (pbFib O j hj.continuous x).symm_apply_apply v
      right_inv := fun w => (pbFib O j hj.continuous x).apply_symm_apply w
      map_add' := fun v w => map_add (pbFib O j hj.continuous x) v w
      map_smul' := fun n v => map_zsmul (AddMonoidHom.mk'
        (fun w => pbFib O j hj.continuous x w)
        (fun v w => map_add (pbFib O j hj.continuous x) v w)) n v }

/-- The values of the two identifications correspond under the chart maps. -/
theorem chart_values (hd : d₀ = d) (hj : IsOpenEmbedding j) (O : GA.OrientationSystem X ℤ)
    (a : GA.OrientationIdentification M ℤ O) :
    ImplicitAtlas.Full.EQ.OpenOrientation.ChartValues (M := M) (N := N) (r := r) (j := j)
      (V := V) H a (layer H hd hj O a).ident (layer H hd hj O a).beta := by
  intro I
  refine ⟨chi H I, beta H I, ⟨phi H (memI I), (phi H (memI I)).continuous⟩,
    { toFun := fun v => obsEq (R := ℤ) H (memI I) v
      invFun := fun w => (obsEq (R := ℤ) H (memI I)).symm w
      left_inv := fun v => (obsEq (R := ℤ) H (memI I)).symm_apply_apply v
      right_inv := fun w => (obsEq (R := ℤ) H (memI I)).apply_symm_apply w
      map_add' := fun v w => map_add (obsEq (R := ℤ) H (memI I)) v w
      map_smul' := fun n v => map_zsmul (AddMonoidHom.mk'
        (fun w => obsEq (R := ℤ) H (memI I) w)
        (fun v w => map_add (obsEq (R := ℤ) H (memI I)) v w)) n v },
    fun _ => rfl, fun _ => rfl, chi_open H I, beta_open H I, ?_, ?_, ?_⟩
  · exact ⟨(phi H (memI I)).injective, phi_zero H _, fun e a' => phi_heq H (memI I) e a'⟩
  · intro w _
    exact (obsEq_heq H (memI I) w).symm
  · intro x y p
    refine ⟨footPush H I x y p, fun v w => ?_⟩
    have hU := chartEq_ident H hd hj O a I x y p v w
    intro u U
    have hU' : U = chartEq H hd I y u := hU.symm
    constructor
    · intro h
      refine ⟨mt (chi_bd H I y).2 h, fun _ => ?_⟩
      rw [hU']
      exact (chartEq_heq_int H hd I y h u).symm.trans (heq_eqToHom _ _).symm
    · intro h
      refine ⟨(chi_bd H I y).1 h, fun _ => ?_⟩
      rw [hU']
      exact (chartEq_heq_bd H hd I y h u).symm.trans (heq_eqToHom _ _).symm

theorem proved : ImplicitAtlas.Full.EQ.OpenOrientation.Identification := by
  intro X X₀ _ _ _ _ _ _ ι ι₀ _ _ d d₀ M N r j V H O a hd hj hlo hcompat
  refine ⟨layer H hd hj O a, ?_, compatible_ident H hd hj O a hcompat, ?_, ?_⟩
  · have hlo' : GA.LocallyOrientableOver M ℤ := hlo
    exact orientable_restrict H hd hlo'
  · intro K ν
    exact section_iff hj O K ν
  · exact chart_values H hd hj O a

end ImplicitAtlas.Impl.Full.EQ.OpenOrientationIdentification.Proof
end
