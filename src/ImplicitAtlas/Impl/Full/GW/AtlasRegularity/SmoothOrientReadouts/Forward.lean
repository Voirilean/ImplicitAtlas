import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Along
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Root
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Tuples

/-! Forward substitution into a versal patch implies regularity of the
inverse along any section. -/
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

open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift

def Forward : Prop :=
  ∀ t : Fin A.ℓ → Par m → B.P.T,
    Function.Injective (fun i => t i (d z)) →
    (∀ i, ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, TotalModel g (n+B.ℓ)) 1 (t i) (d z)) →
    (∀ i, ∀ᶠ v in 𝓝 (d z), B.P.F.proj (t i v) = B.b v ∧ t i v ∈ A.intersections B v) →
    ∃ (Q : CurvePatch g (n+A.ℓ)) (a : Par m → Q.B) (F : Par m × B.P.T → Q.T),
      VersalPatch Q ∧
      ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, BaseModel g (n+A.ℓ)) 1 a (d z) ∧
      (∀ p, B.P.F.proj p = B.b (d z) →
        ContMDiffAt (𝓘(ℝ, Par m).prod 𝓘(ℝ, TotalModel g (n+B.ℓ)))
          𝓘(ℝ, TotalModel g (n+A.ℓ)) 1 F (d z,p)) ∧
      ∀ᶠ v in 𝓝 (d z), ∃ j : MarkedCurve.Iso
          (dropAux (n := n) (B.P.obj (B.b v)).val) (dropAux (n := n) (Q.obj (a v)).val),
        (∀ c, F (v,(B.P.realise (B.b v) c).val) = (Q.realise (a v) (j.hom c)).val) ∧
        ∀ l : Fin A.ℓ, (B.P.realise (B.b v)
          (j.hom.symm ((Q.obj (a v)).val.mark (Fin.natAdd n l)))).val = t l v

set_option maxHeartbeats 2300000 in
theorem remark_of_forward (h : A.Forward B) : A.Remark B := by
  classical
  intro t hi ht hh
  obtain ⟨Q,a,F,hQ,ha,hF,hj⟩ := h t hi ht hh
  let g' (v : Par m) (c : (B.P.obj (B.b v)).val.curve.C) :=
    F (v,(B.P.realise (B.b v) c).val)
  letI : ∀ v, Nonempty (B.P.obj (B.b v)).val.curve.C :=
    fun v => (B.P.obj (B.b v)).val.curve.connected.toNonempty
  let ρ (v : Par m) (y : Q.T) :=
    (B.P.realise (B.b v) (Function.invFun (g' v) y)).val
  have hmap : ∀ᶠ v in 𝓝 (d z), ∀ p, B.P.F.proj p = B.b v →
      Q.F.proj (F (v,p)) = a v ∧ ρ v (F (v,p)) = p := by
    filter_upwards [hj] with v hv
    obtain ⟨j,hj',_⟩ := hv
    have hinj : Function.Injective (g' v) := by
      intro x y he
      exact j.hom.injective ((Q.realise (a v)).injective
        (Subtype.ext ((hj' x).symm.trans (he.trans (hj' y)))))
    intro p hp
    obtain ⟨x,hx⟩ := (B.P.realise (B.b v)).surjective ⟨p,hp⟩
    have hxp : (B.P.realise (B.b v) x).val = p := congrArg Subtype.val hx
    rw [← hxp]
    constructor
    · rw [hj']; exact (Q.realise (a v) _).property
    · exact congrArg (fun c => (B.P.realise (B.b v) c).val)
        (Function.leftInverse_invFun hinj x)
  refine ⟨Q,a,ρ,hQ,ha,?_,?_⟩
  · intro y hy hπ
    obtain ⟨j,hj',_⟩ := hj.self_of_nhds
    have hn : (Q.obj (a (d z))).val.curve.nodes = ∅ := by
      apply Set.eq_empty_iff_forall_not_mem.mpr
      intro c
      obtain ⟨w,rfl⟩ := j.hom.surjective c
      exact (j.mem_nodes_iff w).not.mpr (show w ∉ (B.P.obj (B.b (d z))).val.curve.nodes by rw [B.no_nodes]; simp)
    let b₀ := B.b (d z)
    let a₀ := a (d z)
    let N := Q.geom.norm a₀
    obtain ⟨c,hc⟩ := N.onto ⟨y (d z),hπ.self_of_nhds⟩
    let r (w : N.surface.carrier) := (N.ν w).val
    let s (w : N.surface.carrier) :=
      (B.P.realise b₀ (j.hom.symm ((Q.obj a₀).val.curve.ν ((Q.norm a₀).symm w)))).val
    have hs : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g (n+B.ℓ)) ω s := by
      have he : s = fun w => ((B.P.geom.norm b₀).ν
          (B.P.norm b₀ (j.symm.lift ((Q.norm a₀).symm w)))).val := by
        funext w
        change (B.P.realise b₀ (j.symm.hom ((Q.obj a₀).val.curve.ν ((Q.norm a₀).symm w)))).val = _
        refine (congrArg (fun c => (B.P.realise b₀ c).val) (j.symm.hom_ν ((Q.norm a₀).symm w))).trans ?_
        exact congrArg Subtype.val (B.P.descent _ _)
      rw [he]
      exact (B.hol _).comp ((B.P.norm _).contMDiff.comp
        (j.symm.lift.contMDiff.comp (Q.norm a₀).symm.contMDiff))
    have hsr : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n+B.ℓ)) ∞ s :=
      fun w => contMDiffOn_real_of_complex hs.contMDiffOn w (mem_univ w)
    refine inverse_along B.P Q B.hol hQ.1 B.b a (d z) (B.base.contMDiffAt (B.op.mem_nhds B.mem))
      ha B.no_nodes hn F ρ hF hmap y hy hπ c r s (N.immersion c)
      ((hsr c).of_le (by simp)) (fun w => (B.P.realise _ _).property) (congrArg Subtype.val hc) ?_
    intro w
    unfold s
    rw [hj',j.hom.apply_symm_apply]
    have hd := Q.descent a₀ ((Q.norm a₀).symm w)
    rw [(Q.norm a₀).apply_symm_apply] at hd
    exact congrArg Subtype.val hd
  · filter_upwards [hj,hmap] with v hv hm
    obtain ⟨j,hj',hh'⟩ := hv
    refine ⟨j.symm,fun c => ?_,hh'⟩
    have he := (hm _ (B.P.realise (B.b v) (j.hom.symm c)).property).2
    rw [hj',j.hom.apply_symm_apply] at he
    exact he

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Gauge
