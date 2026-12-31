import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Marked
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Forward

/-! Classify a moving ordered tuple after deletion of the auxiliary markings. -/
noncomputable section
open scoped Manifold ContDiff Topology ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Label
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab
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

open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift

set_option maxHeartbeats 4200000 in
theorem forward : A.Forward B := by
  classical
  intro t hi ht hp
  let P := B.P
  let x := d z
  let b := B.b
  let a := b x
  have hb : ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, BaseModel g (n+B.ℓ)) 1 b x :=
    B.base.contMDiffAt (B.op.mem_nhds B.mem)
  have hg := stableRange_of_isStable _ (A.P.obj (A.b (e z))).property
  have hg' := stableRange_of_isStable _ (P.obj a).property
  let y : PatchLabels P A.ℓ :=
    ⟨a,fun j => (P.realise a).symm ⟨t j x,(hp j).self_of_nhds.1⟩⟩
  have hy : ∀ j, (P.realise a (y.2 j)).val = t j x :=
    fun j => congrArg Subtype.val ((P.realise a).apply_symm_apply _)
  have hl : valid (n := n) (ℓ := B.ℓ) y := by
    apply A.valid_center B y rfl
    · intro i j h
      exact hi ((hy i).symm.trans ((congrArg (fun c => (P.realise a c).val) h).trans (hy j)))
    · intro j
      change (P.realise a (y.2 j)).val ∈ _
      rw [hy]; exact (hp j).self_of_nhds.2
  obtain ⟨L,U,β',φ,ha,h0,hβ,hfol,hφ,h⟩ :=
    Move.source (n := n) (ℓ := B.ℓ) (r := A.ℓ) P B.hol y hl
  let G := extended P B.hol hg' L U h hfol
  let c₀ : G.B := center (P.toData B.hol) hg' L U a ha h0
  have hd : decode P B.hol hg' L U h c₀ = y :=
    read_tuple P B.hol hg' L U h c₀ y rfl (fun j => at_zero (P.toData B.hol) (hφ j))
  have hs := cut_stable P B.hol hg' L U h hβ c₀ y hd hl (stable_smooth hg (marked y hl) B.no_nodes)
  obtain ⟨Q,hQ,S,f,u,hSo,hc₀,hf,hu,hj⟩ := drop_locally_hol
    (n := n+A.ℓ) (k := B.ℓ) (m := n+B.ℓ+A.ℓ) (Move.count n B.ℓ A.ℓ) hg G c₀ hs
  let w : Par m → Coord A.ℓ := fun v j => (φ j (t j v)).2
  have hsrc : ∀ j, t j x ∈ (φ j).source := fun j => by rw [← hy]; exact (hφ j).1
  have hw0 : w x = 0 := by
    funext j
    change (φ j (t j x)).2 = 0
    rw [← hy]
    exact congrArg Prod.snd (hφ j).2.1
  have hw : ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, Coord A.ℓ) 1 w x := by
    apply ContDiffAt.contMDiffAt
    refine contDiffAt_pi.mpr fun j => ?_
    have hφ' := (contMDiffOn_real_of_complex (hφ j).2.2.1).contMDiffAt
      ((φ j).open_source.mem_nhds (hsrc j))
    exact contMDiffAt_iff_contDiffAt.mp
      (contDiffAt_snd.contMDiffAt.comp x ((hφ'.of_le (by simp)).comp x (ht j)))
  let b' := fun v => intoOpen L ⟨a,ha⟩ (b v)
  let w' := fun v => intoOpen U ⟨0,h0⟩ (w v)
  have hb' := intoOpen_smooth L ⟨a,ha⟩ hb (show b x ∈ L from ha)
  have hw' := intoOpen_smooth U ⟨0,h0⟩ hw (show w x ∈ U by rw [hw0]; exact h0)
  let c : Par m → G.B := fun v => Pad.join (baseChange hg' A.ℓ) U
    (b' v : restrictBase (P.toData B.hol) (L : Set P.B) L.isOpen) (w' v)
  have he : c x = c₀ := by
    simp only [c, b', w', intoOpen, hw0, h0, ↓reduceDIte]
    rw [dif_pos (show b x ∈ L from ha)]
    rfl
  have hcS : c x ∈ S := he.symm ▸ hc₀
  have hc : ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, BaseModel g (n+B.ℓ+A.ℓ)) 1 c x :=
    ((join_smooth (M := restrictBase (P.toData B.hol) (L : Set P.B) L.isOpen)
      (baseChange hg' A.ℓ) U).contMDiffAt.of_le (by simp)).comp x (hb'.prod_mk hw')
  obtain ⟨p₀⟩ := (P.obj a).val.curve.connected.toNonempty
  let L' := restrictTotal (P.toData B.hol) (L : Set P.B) L.isOpen
  let p' : L' := ⟨(P.realise a p₀).val,by
    change P.F.proj (P.realise a p₀).val ∈ (L : Set P.B)
    rw [(P.realise a p₀).property]; exact ha⟩
  let q : Par m × P.T → G.T := fun r =>
    Pad.join (totalChange hg' A.ℓ) U (intoOpen L' p' r.2) (w' r.1)
  have hq : ∀ v, b v ∈ L → ∀ p, P.F.proj p = b v → G.F.proj (q (v,p)) = c v ∧
      forget (P.toData B.hol) hg' L U (q (v,p)) = p := by
    intro v hv p hpp
    have hm : p ∈ L' := show P.F.proj p ∈ (L : Set P.B) by rw [hpp]; exact hv
    have hval := intoOpen_val L' p' hm
    refine ⟨?_,hval⟩
    apply congrArg (fun d => Pad.join (baseChange hg' A.ℓ) U d (w' v))
    apply Subtype.ext
    change P.F.proj (intoOpen L' p' p).val = (intoOpen L ⟨a,ha⟩ (b v)).val
    rw [hval,hpp,intoOpen_val L _ hv]
  refine ⟨Q,f ∘ c,u ∘ q,hQ,?_,?_,?_⟩
  · exact (((contMDiffOn_real_of_complex hf).contMDiffAt
      (hSo.mem_nhds hcS)).of_le (by simp)).comp x hc
  · intro p hpp
    have hm : p ∈ L' := show P.F.proj p ∈ (L : Set P.B) by rw [hpp]; exact ha
    have hq' : ContMDiffAt (𝓘(ℝ, Par m).prod 𝓘(ℝ, TotalModel g (n+B.ℓ)))
        𝓘(ℝ, TotalModel g (n+B.ℓ+A.ℓ)) 1 q (x,p) := by
      have hsnd : ContMDiffAt (𝓘(ℝ, Par m).prod 𝓘(ℝ, TotalModel g (n+B.ℓ)))
          𝓘(ℝ, TotalModel g (n+B.ℓ)) 1 (@Prod.snd (Par m) P.T) (x,p) := contMDiffAt_snd
      exact ((join_smooth (M := L') (totalChange hg' A.ℓ) U).contMDiffAt.of_le
        (by simp)).comp (x,p) ((intoOpen_smooth L' p' hsnd hm).prod_mk
          (hw'.comp (x,p) contMDiffAt_fst))
    have hμ : q (x,p) ∈ G.F.proj ⁻¹' S := by
      change G.F.proj (q (x,p)) ∈ S
      rw [(hq x ha p hpp).1]; exact hcS
    exact (((contMDiffOn_real_of_complex hu).contMDiffAt
      ((hSo.preimage G.F.proj_continuous).mem_nhds hμ)).of_le (by simp)).comp (x,p) hq'
  · have hevt : ∀ᶠ v in 𝓝 x, ∀ j, t j v ∈ (φ j).source :=
      eventually_all.mpr fun j => (ht j).continuousAt.eventually
        ((φ j).open_source.eventually_mem (hsrc j))
    filter_upwards [hc.continuousAt.eventually (hSo.eventually_mem hcS),
      hb.continuousAt.eventually (L.isOpen.eventually_mem (show b x ∈ L from ha)),
      hw.continuousAt.eventually (U.isOpen.eventually_mem (show w x ∈ U by rw [hw0]; exact h0)),
      hevt,eventually_all.mpr hp] with v hv hvL hvU hvφ hvp
    let yv : PatchLabels P A.ℓ :=
      ⟨b v,fun j => (P.realise (b v)).symm ⟨t j v,(hvp j).1⟩⟩
    have hyv : ∀ j, (P.realise (b v) (yv.2 j)).val = t j v :=
      fun j => congrArg Subtype.val ((P.realise (b v)).apply_symm_apply _)
    have hdv : decode P B.hol hg' L U h (c v) = yv := by
      refine read_tuple P B.hol hg' L U h (c v) yv (intoOpen_val L ⟨a,ha⟩ hvL) ?_
      intro j
      have hwv : coord (P.toData B.hol) hg' L U (c v) j = w v j :=
        congrFun (intoOpen_val U ⟨0,h0⟩ hvU) j
      rw [hwv,show (P.realise yv.1 (yv.2 j)).val = t j v from hyv j]
      have hat := at_source (P.toData B.hol) (hφ j) (hvφ j)
      rw [show (P.toData B.hol).F.proj (t j v) = b v from (hvp j).1] at hat
      exact hat
    obtain ⟨k,hk⟩ := hj (c v) hv
    obtain ⟨l,i,hi'⟩ := eval_descend P B.hol hg' L U h hβ hfol (c v) yv hdv
      (fun p => q (v,p)) (hq v hvL) Q (f (c v)) u k hk
    let j : MarkedCurve.Iso (dropAux (n := n) (P.obj (b v)).val)
        (dropAux (n := n) (Q.obj (f (c v))).val) :=
      { hom := i.hom
        lift := i.lift
        hom_ν := i.hom_ν
        hom_mark := fun s => by
          have ho := remarkCurve_old (P.obj (b v)).val yv.2 l s
          have hm := i.hom_mark (finSumFinEquiv (.inl s))
          rw [finSumFinEquiv_apply_left] at ho hm
          exact (congrArg i.hom ho.symm).trans hm }
    refine ⟨j,hi',fun s => ?_⟩
    have hn := remarkCurve_new (P.obj (b v)).val yv.2 l s
    have hm := i.hom_mark (finSumFinEquiv (.inr s))
    rw [finSumFinEquiv_apply_right] at hn hm
    have hj' := (congrArg i.hom hn.symm).trans hm
    exact (congrArg (fun r => (P.realise (b v) r).val)
      (i.hom.symm_apply_eq.mpr hj'.symm)).trans (hyv s)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Gauge
