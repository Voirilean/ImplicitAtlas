import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Variation

/-! The unchanged list has a classification in the original chart. -/
noncomputable section
open Set
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Label
variable {g n : ℕ}

theorem zero_variation {P : CurvePatch g n} (hp : WT.HolomorphicPatch P) :
    variation (n := n) (ℓ := 0) P 0 := by
  intro y _ _
  letI := labelTop (ℓ := 0) P 0
  have hb : Continuous (fun z : PatchLabels P 0 => z.1) :=
    (continuous_induced_dom : Continuous (fun z : PatchLabels P 0 =>
      (z.1, fun i => (P.realise z.1 (z.2 i)).val))).fst
  refine ⟨P,hp,univ,Sigma.fst,Prod.snd,isOpen_univ,mem_univ _,hb.continuousOn,
    continuous_snd.continuousOn,?_⟩
  intro z _
  have he : newLabels (n := n) (ℓ := 0) (P.obj z.1).val z.2 = (P.obj z.1).val.mark := by
    funext i
    obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := n) (n := 0)).surjective i
    simp only [newLabels, Function.comp_apply,Equiv.symm_apply_apply]
    rcases j with j|j
    · rfl
    exact Fin.elim0 j
  have hv : valid (n := n) (ℓ := 0) z := by
    unfold valid
    rw [he]
    exact (P.obj z.1).val.legal
  let i : MarkedCurve.Iso (marked (n := n) (ℓ := 0) (P := P) (r := 0) z hv) (P.obj z.1).val :=
    { lift := (MarkedCurve.Iso.refl (P.obj z.1).val).lift
      hom := Equiv.refl _
      hom_ν := fun _ => rfl
      hom_mark := fun k => congrFun he k }
  exact ⟨hv,i,fun _ => rfl⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Label
