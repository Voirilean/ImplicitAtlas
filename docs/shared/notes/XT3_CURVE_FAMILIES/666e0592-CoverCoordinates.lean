import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverFitted

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {r n m d G l : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ)
    {D : Decoration C d} {A : StableMarked G (n+m)}
    (R : Cfg G (n+m) A) (g : LiftedSite C D → PartialHomeomorph ℂ A.val.curve.N)
    (β : Fin R.δ ≃ NodeIndex C D) (α : Fin R.m ≃ Shift C d ⊕ Fin l)

def shifted (b : C.B) (j : Fin R.m) :=
  Sum.elim (fun k : Shift C d => (C.t b).val k.1) (fun _ => (0 : ℂ)) (α j)

def smoothed (t : Fin C.δ → Fin d → ℂ) (j : Fin R.δ) :=
  t (β j).1 (β j).2.val

def assigned (b : C.B) (t : Fin C.δ → Fin d → ℂ) (z : R.B) : Prop :=
  (R.t z).val = shifted C R α b ∧ R.σ z = smoothed C R β t

def roots (b : C.B) (t : Fin C.δ → Fin d → ℂ) : Prop :=
  ∀ e j, t e j ^ degreeAt (D (.inl e)).1 j = C.σ b e

theorem lifted_shift_cont : Tendsto (shifted C R α) (𝓝 C.b0) (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro j
  simp only [shifted,Pi.zero_apply]
  rcases he : α j with k|k
  · have hh := ((continuous_apply k.1).comp (continuous_subtype_val.comp
      C.contMDiff_t.continuous)).tendsto C.b0
    change Tendsto (fun b => (C.t b).val k.1) _ (𝓝 ((C.t C.b0).val k.1)) at hh
    rw [C.t_b0] at hh
    exact hh
  exact tendsto_const_nhds

theorem compact_coordinates :
    ∃ U ∈ 𝓝 C.b0, ∃ K : Set R.B, IsCompact K ∧
      ∀ b ∈ U, ∀ t, roots C (D := D) b t → ∃ z ∈ K, assigned C R β α b t z := by
  let X := {p : C.B × (Fin C.δ → Fin d → ℂ) // roots C (D := D) p.1 p.2}
  let b := fun x : X => x.val.1
  let t := fun x : X => x.val.2
  let L := comap b (𝓝 C.b0)
  have hb : Tendsto b L (𝓝 C.b0) := tendsto_comap
  have h1 := (lifted_shift_cont C R α).comp hb
  have h2 : Tendsto (fun x => smoothed C R β (t x)) L (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have hh := ((continuous_apply (β j).1).comp C.contMDiff_σ.continuous).tendsto C.b0
    change Tendsto (fun b => C.σ b (β j).1) _ (𝓝 (C.σ C.b0 (β j).1)) at hh
    rw [C.σ_b0] at hh
    exact root_limit (e := degreeAt (D (.inl (β j).1)).1 (β j).2.val)
      (hh.comp hb) (Eventually.of_forall fun x => x.property _ _)
  let r := fun x => R.ΛB (shifted C R α (b x),smoothed C R β (t x))
  have h3 : Tendsto r L (𝓝 R.b0.val) :=
    (R.ΛB.continuous.tendsto 0).comp (h1.prod_mk_nhds h2)
  haveI := ChartedSpace.locallyCompactSpace (BaseModel G (n+m)) R.B
  obtain ⟨K,hK,hK'⟩ := exists_compact_mem_nhds R.b0
  have he := h3 (R.B.isOpen.isOpenMap_subtype_val.image_mem_nhds hK')
  change r ⁻¹' (Subtype.val '' K) ∈ comap b (𝓝 C.b0) at he
  obtain ⟨U,hU,hU'⟩ := he
  refine ⟨U,hU,K,hK,?_⟩
  intro y hy w hw
  let x : X := ⟨⟨y,w⟩,hw⟩
  obtain ⟨z,hz,hz'⟩ := hU' (show x ∈ b ⁻¹' U from hy)
  have hv : R.ΛB.symm z.val = (shifted C R α y,smoothed C R β w) := by
    rw [hz']
    exact R.ΛB.symm_apply_apply _
  exact ⟨z,hz,congrArg Prod.fst hv,congrArg Prod.snd hv⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
