import ImplicitAtlas.Specs.Full.GW.SliceHomeoStages

/-!
# Flat Decomposition of `XT3_GW_REG_SLICE_COMP_FWD` (`SliceHomeoFwd`)

Splits `ImplicitAtlas.Full.GW.SliceHomeoStages.SliceHomeoFwd` into two independent
proof obligations:
1. `SliceFwdIncidence`: for `B.Nonempty`, an open neighborhood `U₁` of `⟨S.center, h⟩`
   in `S.Solutions` on which every `u_t` meets each divisor `D_i` transversally in
   precisely the `r_i` distinct points `t.val.pts (S.index ⟨i, j⟩)`;
2. `SliceFwdEmpty`: the empty index family case `B = ∅`.
-/

noncomputable section
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.SliceHomeoStages DM

namespace ImplicitAtlas.Full.GW.SliceFwdStages

/-- Stage 1 (`B.Nonempty`): exact transverse divisor incidence on an open neighborhood
of `⟨S.center, h⟩` in `S.Solutions`. -/
def SliceFwdIncidence : Prop :=
  Wrap (fun {_ _ _ _ _ _ _ _ _ g n _ _} data _ _ _ _ B _ S =>
    B.Nonempty →
    ∀ h : S.center.IsModuliPoint S.input,
      ∃ U : Set S.Solutions, IsOpen U ∧ (⟨S.center, h⟩ : S.Solutions) ∈ U ∧
        ∀ t ∈ U, ∀ i : ↥B,
          (FinFam data B i).incident
            (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj t.val.base).val)
            (fun z => t.val.map (S.P.realise t.val.base z)) ∧
          Set.range (fun j : Fin (FinFam data B i).r =>
            (S.P.realise t.val.base).symm (t.val.pts (S.index ⟨i, j⟩))) =
            (fun z => t.val.map (S.P.realise t.val.base z)) ⁻¹' (FinFam data B i).D.carrier ∧
          Function.Injective (fun j : Fin (FinFam data B i).r =>
            t.val.pts (S.index ⟨i, j⟩)))

/-- Stage 2 (`B = ∅`): continuous forward map on an open neighborhood of `⟨S.center, h⟩`
when the thickening index family is empty. -/
def SliceFwdEmpty : Prop :=
  Wrap (fun {_ _ _ _ _ _ _ _ J _ _ _ _} data β _ τ _ B a S =>
    B = ∅ →
    letI := τ B
    ∀ h : S.center.IsModuliPoint S.input,
      ∃ U : Set S.Solutions, IsOpen U ∧ (⟨S.center, h⟩ : S.Solutions) ∈ U ∧
        ∃ fwd : S.Solutions → ThickenedMapSpace J β (FinFam data B),
          ContinuousOn fwd U ∧ fwd ⟨S.center, h⟩ = a.classOf ∧
          ∀ z ∈ U, S.Same z (fwd z))

end ImplicitAtlas.Full.GW.SliceFwdStages
