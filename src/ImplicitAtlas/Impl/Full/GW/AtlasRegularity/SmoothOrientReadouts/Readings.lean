import ImplicitAtlas.Specs.Full.GW.SmoothOrientReadouts
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.MatchedCharts.LocalProduct
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift.HolomorphicDrop


/-! A data-valued spelling of the given smooth chart witness. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW.SmoothOrient
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts

variable {g n m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  [TopologicalSpace ↥(locus J β α)]
  {e : PartialHomeomorph ↥(locus J β α) (Par m)} {z : ↥(locus J β α)}

/-- Exactly the existential data of SmoothAt, with no comparison information. -/
structure Gauge (e : PartialHomeomorph ↥(locus J β α) (Par m)) (z : ↥(locus J β α)) where
  source : z ∈ e.source
  ℓ : ℕ
  P : CurvePatch g (n+ℓ)
  Div : IncidenceDivisor V X
  O : Set (Par m)
  b : Par m → P.B
  κ : Par m → Coeff α
  U : Par m × P.T → X
  hol : CurvePatchHolomorphic P
  op : IsOpen O
  mem : e z ∈ O
  sub : O ⊆ e.target
  base : ContMDiffOn 𝓘(ℝ, Par m) 𝓘(ℝ, BaseModel g (n+ℓ)) 1 b O
  coeff : ∀ φ : Coeff α →ₗ[ℝ] ℝ, ContDiffOn ℝ 1 (fun v => φ (κ v)) O
  rep : ∀ v ∈ O, ∃ (r : StableThickened J β α)
        (h : MarkedCurve.Iso r.val.domain (dropAux (P.obj (b v)).val)),
      r.classOf = (e.symm v).val ∧ r.val.domain.curve.nodes = ∅ ∧
      TransverseToDivisor Div r.val.domain r.val.u ∧ r.val.param = κ v ∧
      ∀ c, r.val.u c = U (v, (P.realise (b v) (h.hom c)).val)
  marks : ∀ v ∈ O, ∀ j : Fin ℓ, U (v, P.F.mark (Fin.natAdd n j) (b v)) ∈ Div.interior
  ext : ∀ p : P.T, P.F.proj p = b (e z) → ∃ (N : Set (Par m × P.T)) (G : Par m × P.T → X),
      (e z, p) ∈ N ∧ Extends (V := V) P O b U G N
  inj : ∀ δ : Par m,
      mfderiv 𝓘(ℝ, Par m) 𝓘(ℝ, BaseModel g (n+ℓ)) b (e z) δ = 0 →
      (∀ φ : Coeff α →ₗ[ℝ] ℝ, fderiv ℝ (fun v => φ (κ v)) (e z) δ = 0) →
      (∀ p : P.T, P.F.proj p = b (e z) →
        ∀ (N : Set (Par m × P.T)) (G : Par m × P.T → X), (e z, p) ∈ N → Extends (V := V) P O b U G N →
        mfderiv (𝓘(ℝ, Par m).prod 𝓘(ℝ, TotalModel g (n+ℓ))) 𝓘(ℝ, V) G (e z, p)
          ((δ, 0) : Par m × TotalModel g (n+ℓ)) = 0) →
      δ = 0

theorem gauge_of_smooth (he : SmoothAt e z) : Nonempty (Gauge e z) := by
  obtain ⟨hs,ℓ,P,Div,O,b,κ,U,hP,ho,hx,hsub,hb,hκ,hr,hm,he,hi⟩ := he
  exact ⟨⟨hs,ℓ,P,Div,O,b,κ,U,hP,ho,hx,hsub,hb,hκ,hr,hm,he,hi⟩⟩

namespace Gauge
variable (A : Gauge e z)

theorem no_nodes : (A.P.obj (A.b (e z))).val.curve.nodes = ∅ := by
  obtain ⟨r,h,_,hn,_⟩ := A.rep _ A.mem
  apply Set.eq_empty_iff_forall_not_mem.mpr
  intro y
  obtain ⟨x,rfl⟩ := h.hom.surjective y
  exact (h.mem_nodes_iff x).not.mpr (by simp [hn])

theorem center_rep :
    ∃ (r : StableThickened J β α) (h : MarkedCurve.Iso r.val.domain
      (dropAux (A.P.obj (A.b (e z))).val)), r.classOf = z.val ∧ r.val.domain.curve.nodes = ∅ ∧
        TransverseToDivisor A.Div r.val.domain r.val.u ∧
        ∀ c, r.val.u c = A.U (e z,(A.P.realise (A.b (e z)) (h.hom c)).val) := by
  obtain ⟨r,h,hr,hn,ht,_,hu⟩ := A.rep _ A.mem
  rw [e.left_inv A.source] at hr
  exact ⟨r,h,hr,hn,ht,hu⟩

/-- Use the same central representative for both charts, so transversality
can be tested on its own normalization. -/
theorem center_on {d : PartialHomeomorph ↥(locus J β α) (Par m)}
    (B : Gauge d z) (r : StableThickened J β α) (hr : r.classOf = z.val) :
    ∃ h : MarkedCurve.Iso r.val.domain (dropAux (B.P.obj (B.b (d z))).val),
      ∀ c, r.val.u c = B.U (d z,(B.P.realise (B.b (d z)) (h.hom c)).val) := by
  obtain ⟨s,j,hs,_,_,hu⟩ := B.center_rep
  obtain ⟨i⟩ : Nonempty (ThickenedMap.Iso r.val s.val) := Quotient.exact (hr.trans hs.symm)
  exact ⟨i.hom.trans j, fun c => (i.u_eq c).trans (hu _)⟩

end Gauge
end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts
end

/-! Local sections through arbitrary points of the smooth central fibre. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts

variable {g k : ℕ} (P : CurvePatch g k)

def SectionAt (b : P.B) (s : P.B → P.T) : Prop :=
  ContMDiffAt 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k) 1 s b ∧
  ∀ᶠ a in 𝓝 b, P.F.proj (s a) = a

theorem section_through (hP : CurvePatchHolomorphic P) (b : P.B)
    (hn : (P.obj b).val.curve.nodes = ∅) (p : P.T) (hp : P.F.proj p = b) :
    ∃ s, SectionAt P b s ∧ s b = p := by
  let F := P.toData hP
  have hs : p ∈ Sm F := by
    let x := (P.realise b).symm ⟨p,hp⟩
    have h := (mem_smoothLocus_iff_not_mem_nodes F b x).mpr (show x ∉ (P.obj b).val.curve.nodes by
      simp [hn])
    have he : (F.realise b x).val = p := congrArg Subtype.val ((P.realise b).apply_symm_apply _)
    rw [he] at h
    exact h
  obtain ⟨φ,hpφ,hφ0,_,hφ,hover⟩ := exists_disc F b hp hs
  let a := chartAt (BaseModel g k) b
  let q : P.B → BaseModel g k × ℂ := fun t => (a t,0)
  have ht : q b ∈ φ.target := (show φ p = q b from hφ0) ▸ φ.map_source hpφ
  have hq : ContMDiffAt 𝓘(ℂ, BaseModel g k) 𝓘(ℂ, BaseModel g k × ℂ) ω q b :=
    ((contMDiffOn_chart (x := b)).contMDiffAt (a.open_source.mem_nhds (mem_chart_source _ _))).prod_mk_space contMDiffAt_const
  refine ⟨φ.symm ∘ q,⟨?_,?_⟩,?_⟩
  · have hh := (hφ.contMDiffAt (φ.open_target.mem_nhds ht)).comp b hq
    rw [contMDiffAt_iff] at hh ⊢
    exact ⟨hh.1,(hh.2.of_le (show (1 : WithTop ℕ∞) ≤ ω from le_top)).restrict_scalars ℝ⟩
  · filter_upwards [a.open_source.mem_nhds (mem_chart_source _ _),
      hq.continuousAt.eventually (φ.open_target.eventually_mem ht)] with t ha h
    exact disc_proj F hover ha h
  · exact (congrArg φ.symm hφ0.symm).trans (φ.left_inv hpφ)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts
end

/-! Global scalar observations of manifold-valued curves. Local coordinates
alone need not be smooth on other sheets of the same observation. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts

variable {E V X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X] [ChartedSpace V X]
  [IsManifold 𝓘(ℝ, V) ∞ X] [FiniteDimensional ℝ V] [T2Space X]

/-- Extend chart coordinates with a bump supported in the source. -/
theorem global_chart (p : X) :
    ∃ χ : X → V, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ χ ∧
      χ =ᶠ[𝓝 p] (chartAt V p : X → V) := by
  obtain ⟨f⟩ : Nonempty (SmoothBumpFunction 𝓘(ℝ, V) p) := inferInstance
  refine ⟨fun q => f q • chartAt V p q,?_,?_⟩
  · intro q
    by_cases h : q ∈ tsupport f
    · have hs := f.tsupport_subset_chartAt_source h
      exact f.contMDiff.contMDiffAt.smul ((contMDiffOn_chart (x := p)).contMDiffAt
        ((chartAt V p).open_source.mem_nhds hs))
    · have hc : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (fun _ : X => (0 : V)) q := contMDiffAt_const
      refine hc.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds h] with y hy
      rw [image_eq_zero_of_nmem_tsupport hy,zero_smul]
  · filter_upwards [f.eventuallyEq_one] with q h
    rw [show f q = 1 from h,one_smul]

theorem detected {f : E → X} {x : E} (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) 1 f x)
    (δ : E) (h : ∀ φ : X → ℝ, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ φ →
      fderiv ℝ (φ ∘ f) x δ = 0) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) f x δ = 0 := by
  obtain ⟨χ,hχ,hc⟩ := global_chart (V := V) (f x)
  have hχf : DifferentiableAt ℝ (χ ∘ f) x :=
    (((hχ (f x)).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).comp x hf).contDiffAt.differentiableAt le_rfl
  have hz : fderiv ℝ (χ ∘ f) x δ = 0 := by
    by_contra hn
    obtain ⟨g,_,hg⟩ := exists_dual_vector ℝ _ hn
    have he := h (g ∘ χ) (g.contDiff.contMDiff.comp hχ)
    rw [Function.comp_assoc, fderiv_comp x g.differentiableAt hχf, g.fderiv] at he
    change g (fderiv ℝ (χ ∘ f) x δ) = 0 at he
    exact (norm_ne_zero_iff.mpr hn) (by simpa using hg.symm.trans he)
  have he : χ ∘ f =ᶠ[𝓝 x] (chartAt V (f x) : X → V) ∘ f :=
    hc.comp_tendsto hf.continuousAt
  rw [he.fderiv_eq] at hz
  rw [mfderiv, if_pos (hf.mdifferentiableAt le_rfl), show range (𝓘(ℝ, E) : E → E) = univ from range_id, fderivWithin_univ]
  exact hz

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts
end
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts

variable {E V X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X] [ChartedSpace V X]

theorem graph_deriv {f : E → X} {x : E} (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) 1 f x)
    (δ : E) :
    mfderiv 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, V)) (fun v => (v,f v)) x δ =
      ((δ,mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) f x δ) : E × V) := by
  have hh : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, V)) 1 (fun v => (v,f v)) x :=
    contMDiffAt_id.prod_mk hf
  have he : range (𝓘(ℝ, E) : E → E) = univ := range_id
  rw [mfderiv, if_pos (hh.mdifferentiableAt le_rfl),he,fderivWithin_univ,
      mfderiv, if_pos (hf.mdifferentiableAt le_rfl),he,fderivWithin_univ]
  let g := (chartAt V (f x) : X → V) ∘ f
  have hg : DifferentiableAt ℝ g x := by
    have h := (contMDiffAt_iff.mp hf).2
    rw [he,contDiffWithinAt_univ] at h
    exact h.differentiableAt le_rfl
  change fderiv ℝ (fun v => (id v,g v)) x δ = (δ,fderiv ℝ g x δ)
  rw [((hasFDerivAt_id (𝕜 := ℝ) x).prod hg.hasFDerivAt).fderiv]
  rfl

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts
end

/-! Finite measurement selection and local left inversion. -/
noncomputable section
open Set Filter Topology
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts
variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A finite subset still separates velocities, including on the zero space. -/
theorem select_finite (L : I → E →L[ℝ] ℝ)
    (h : ∀ v, (∀ i, L i v = 0) → v = 0) :
    ∃ S : Finset I, ∀ v, (∀ i : S, L i v = 0) → v = 0 := by
  classical
  let K (S : Finset I) : Submodule ℝ E :=
    { carrier := {v | ∀ i ∈ S, L i v = 0}
      add_mem' := fun {x y} hx hy i hi => by rw [map_add,hx i hi,hy i hi,add_zero]
      zero_mem' := fun i _ => map_zero _
      smul_mem' := fun s x hx i hi => by rw [map_smul,hx i hi,smul_zero] }
  let p (n : ℕ) := ∃ S, Module.finrank ℝ (K S) = n
  have hp : ∃ n, p n := ⟨_,∅,rfl⟩
  obtain ⟨S,hS⟩ := Nat.find_spec hp
  refine ⟨S,fun v hv => h v fun i => ?_⟩
  by_contra hn
  have hlt : K (insert i S) < K S := by
    refine lt_of_le_not_le (fun x hx j hj => hx j (Finset.mem_insert_of_mem hj)) ?_
    intro hle
    exact hn (hle (show v ∈ K S from fun j hj => hv ⟨j,hj⟩) i (Finset.mem_insert_self _ _))
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  rw [hS] at hdim
  exact Nat.find_min hp hdim ⟨_,rfl⟩

/-- Take a linear retraction of the derivative, then invert the resulting
map between spaces of equal dimension. -/
theorem normalize (f : I → E → ℝ) (x : E) (hf : ∀ i, ContDiffAt ℝ 1 (f i) x)
    (h : ∀ v, (∀ i, fderiv ℝ (f i) x v = 0) → v = 0) :
    ∃ (S : Finset I) (H : (S → ℝ) → E),
      DifferentiableAt ℝ H (fun i => f i x) ∧
      ∀ᶠ v in 𝓝 x, H (fun i => f i v) = v - x := by
  classical
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨S,hS⟩ := select_finite (fun i => fderiv ℝ (f i) x) h
  let A : E →L[ℝ] (S → ℝ) := ContinuousLinearMap.pi (fun i : S => fderiv ℝ (f i) x)
  let F : E → (S → ℝ) := fun v i => f i v
  have hF : HasStrictFDerivAt F A x :=
    hasStrictFDerivAt_pi.mpr fun i => (hf i).hasStrictFDerivAt le_rfl
  have hker : LinearMap.ker A.toLinearMap = ⊥ := by
    refine eq_bot_iff.mpr fun v hv => hS v fun i => ?_
    exact congrFun (show A v = 0 from hv) i
  obtain ⟨l,hl⟩ := LinearMap.exists_leftInverse_of_injective A.toLinearMap hker
  let L := l.toContinuousLinearMap
  have hid : L.comp A = (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap := by
    ext v
    exact LinearMap.congr_fun hl v
  have hg := L.hasStrictFDerivAt.comp x hF
  rw [hid] at hg
  let g := hg.localInverse (L ∘ F) (ContinuousLinearEquiv.refl ℝ E) x
  refine ⟨S,fun r => g (L r) - x,?_,?_⟩
  · exact (hg.to_localInverse.hasFDerivAt.differentiableAt.comp (F x) L.differentiableAt).sub
      (differentiableAt_const x)
  · filter_upwards [hg.eventually_left_inverse] with v hv
    exact congrArg (fun y => y - x) hv

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts
end

/-! Truncation of unnormalised observations in two given charts, Pardon B.13. -/
noncomputable section
open Set Filter Topology
open ImplicitAtlas.Full.GW.SmoothOrient
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts
variable {B : Type} [TopologicalSpace B] {Z : Type*}
  {E R : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup R] [NormedSpace ℝ R]

/-- First work with all possible classifying bases and their raw measurements.
Only the base has been localised. Repeated central values remain distinct indices. -/
def Presents (T : Z → Set (B × R)) (b : B) (d : E → Z) (x : E) : Prop :=
  ∃ U ∈ 𝓝 b, ∃ (I : Type) (_ : Finite I) (f : I → E → B) (r : I → E → R),
    (∀ i, f i x = b ∧ ContinuousAt (f i) x ∧ DifferentiableAt ℝ (r i) x) ∧
    ∀ᶠ v in 𝓝 x, (∀ i, (f i v, r i v) ∈ T (d v)) ∧
      ∀ y ∈ U, ∀ t, (y,t) ∈ T (d v) → ∃ i, f i v = y ∧ r i v = t

def truncate (T : Z → Set (B × R)) (U : Set B) (c : R) (ε : ℝ) (H : R → E)
    (z : Z) : Set E :=
  {w | ∃ y ∈ U, ∃ t, (y,t) ∈ T z ∧ ‖t - c‖ < ε ∧ H t = w}

private theorem truncate_branches {T : Z → Set (B × R)} {b : B} {d : E → Z} {x : E}
    (h : Presents T b d x) (c : R) (H : R → E) (h0 : H c = 0)
    (hH : DifferentiableAt ℝ H c) :
    ∃ U ∈ 𝓝 b, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ V ∈ 𝓝 b, V ⊆ U →
      Branches (truncate T V c ε H) d x := by
  classical
  obtain ⟨U,hU,I,hI,f,r,hr,hex⟩ := h
  letI := hI
  have small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, r i x ≠ c → ε < ‖r i x - c‖ := by
    rw [eventually_all]
    intro i
    by_cases he : r i x = c
    · exact Eventually.of_forall (fun _ hne => (hne he).elim)
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with ε hε using fun _ => hε
  refine ⟨U,hU,?_⟩
  filter_upwards [small,self_mem_nhdsWithin] with ε hε hpos
  intro V hV hsub
  let J := {i : I // r i x = c}
  letI := Fintype.ofFinite J
  let e := (Fintype.equivFin J).symm
  refine ⟨_,fun j => H ∘ r (e j).val,?_,?_⟩
  · intro j
    have he : r (e j).val x = c := (e j).property
    refine ⟨(congrArg H he).trans h0, ?_⟩
    exact DifferentiableAt.comp x (by rw [he]; exact hH) (hr (e j).val).2.2
  · have hw : ∀ᶠ v in 𝓝 x, ∀ i, f i v ∈ V ∧ (‖r i v - c‖ < ε ↔ r i x = c) := by
      rw [eventually_all]
      intro i
      have hv : ∀ᶠ v in 𝓝 x, f i v ∈ V := (hr i).2.1 (by rw [(hr i).1]; exact hV)
      have hc : ContinuousAt (fun v => ‖r i v - c‖) x :=
        ((hr i).2.2.continuousAt.sub continuousAt_const).norm
      by_cases he : r i x = c
      · have hlt : ‖r i x - c‖ < ε := by rw [he,sub_self,norm_zero]; exact hpos
        filter_upwards [hv,hc.eventually (gt_mem_nhds hlt)] with v hv' ht
        exact ⟨hv',fun _ => he,fun _ => ht⟩
      · filter_upwards [hv,hc.eventually (lt_mem_nhds (hε i he))] with v hv' ht
        exact ⟨hv',fun hlt => (lt_asymm hlt ht).elim,fun h => (he h).elim⟩
    filter_upwards [hw,hex] with v hv ht
    ext w
    constructor
    · rintro ⟨y,hy,t,hyt,hs,rfl⟩
      obtain ⟨i,_,rfl⟩ := ht.2 y (hsub hy) t hyt
      let j : J := ⟨i,(hv i).2.mp hs⟩
      exact ⟨e.symm j,congrArg (fun t : J => H (r t.val v)) (e.apply_symm_apply j)⟩
    · rintro ⟨j,rfl⟩
      exact ⟨_,(hv (e j).val).1,_,ht.1 (e j).val,(hv (e j).val).2.mpr (e j).property,rfl⟩

/-- Select one cut-off after both parametrisations have been given. -/
theorem two_charts {T : Z → Set (B × R)} {b : B} {e d : E → Z} {x y : E}
    (he : Presents T b e x) (hd : Presents T b d y)
    (f : E → B) (r : E → R) (H : R → E) (hf : Tendsto f (𝓝 x) (𝓝 b))
    (hr : ContinuousAt r x) (hH : DifferentiableAt ℝ H (r x))
    (ha : ∀ᶠ v in 𝓝 x, (f v,r v) ∈ T (e v) ∧ H (r v) = v - x) :
    ∃ S : Z → Set E, (∀ᶠ v in 𝓝 x, v - x ∈ S (e v)) ∧ Branches S e x ∧ Branches S d y := by
  have h0 : H (r x) = 0 := ha.self_of_nhds.2.trans (sub_self x)
  obtain ⟨U,hU,h1⟩ := truncate_branches he _ H h0 hH
  obtain ⟨V,hV,h2⟩ := truncate_branches hd _ H h0 hH
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,hε1,hε2⟩ := (hpos.and (h1.and h2)).exists
  have huv := inter_mem hU hV
  refine ⟨truncate T (U ∩ V) (r x) ε H,?_,hε1 _ huv inter_subset_left,hε2 _ huv inter_subset_right⟩
  have hn : ContinuousAt (fun v => ‖r v - r x‖) x := (hr.sub continuousAt_const).norm
  have hp : ‖r x - r x‖ < ε := by rw [sub_self,norm_zero]; exact hε
  filter_upwards [ha,hf huv,hn.eventually (gt_mem_nhds hp)] with v hva hvb hvr
  exact ⟨_,hvb,_,hva.1,hvr,hva.2⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts
end

/-! Raw observations on classes of thickened maps (Pardon 9.2.3 and B.13). -/
noncomputable section
open Set Filter Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW.SmoothOrient
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts

variable {g n ℓ : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  (P : CurvePatch g (n+ℓ)) (Div : IncidenceDivisor V X)
  {R : Type} (L : P.B → Coeff α → (P.T → X) → R)

/-- All original markings are fixed. The inverse images of the last ℓ
markings are an ordered choice of distinct intersections, without any
requirement that the choice exhaust the intersections. -/
def InGauge (A : MarkedCurve g n) (u : A.curve.C → X) (κ : Coeff α)
    (b : P.B) (t : R) : Prop :=
  ∃ (_i : MarkedCurve.Iso A (dropAux (P.obj b).val)) (U : P.T → X),
    (∀ x, u x = U (P.realise b (_i.hom x)).val) ∧
    (∀ j : Fin ℓ, U (P.F.mark (Fin.natAdd n j) b) ∈ Div.interior) ∧ L b κ U = t

omit [Fintype ι] in
/-- Pullback of the entire choice of new markings. -/
theorem inGauge_transport {A C : MarkedCurve g n} {u : A.curve.C → X} {v : C.curve.C → X}
    {κ : Coeff α} {b : P.B} {t : R} (e : MarkedCurve.Iso A C)
    (h : ∀ x, u x = v (e.hom x)) :
    InGauge P Div L C v κ b t → InGauge P Div L A u κ b t := by
  rintro ⟨i,U,hu,hm,ht⟩
  exact ⟨e.trans i,U,fun x => (h x).trans (hu _),hm,ht⟩

/-- All choices on any representative of the given regular point. -/
def raw (q : ↥(locus J β α)) : Set (P.B × R) :=
  {p | ∃ a : StableThickened J β α, a.classOf = q.val ∧
    InGauge P Div L a.val.domain a.val.u a.val.param p.1 p.2}

theorem mem_raw {q : ↥(locus J β α)} {a : StableThickened J β α}
    (ha : a.classOf = q.val) {b : P.B} {t : R} :
    (b,t) ∈ raw P Div L q ↔ InGauge P Div L a.val.domain a.val.u a.val.param b t := by
  constructor
  · rintro ⟨c,hc,h⟩
    obtain ⟨e⟩ : Nonempty (ThickenedMap.Iso a.val c.val) := Quotient.exact (ha.trans hc.symm)
    have hk : a.val.param = c.val.param := funext e.param_eq
    rw [hk]
    exact inGauge_transport P Div L e.hom e.u_eq h
  · exact fun h => ⟨a,ha,h⟩

/-- On any source chart compute the same observation on its moving domain.
No comparison between auxiliary markings of source and target is needed. -/
theorem raw_on_chart {q : ↥(locus J β α)} {a : StableThickened J β α}
    (ha : a.classOf = q.val) {C : MarkedCurve g n} (e : MarkedCurve.Iso a.val.domain C)
    {u : C.curve.C → X} (hu : ∀ x, a.val.u x = u (e.hom x)) {κ : Coeff α}
    (hκ : a.val.param = κ) {b : P.B} {t : R} :
    (b,t) ∈ raw P Div L q ↔ InGauge P Div L C u κ b t := by
  rw [mem_raw P Div L ha,hκ]
  refine ⟨inGauge_transport P Div L e.symm ?_,inGauge_transport P Div L e hu⟩
  intro y
  change u y = a.val.u (e.hom.symm y)
  rw [hu,e.hom.apply_symm_apply]

theorem raw_self {q : ↥(locus J β α)} {a : StableThickened J β α}
    (ha : a.classOf = q.val) {b : P.B} (e : MarkedCurve.Iso a.val.domain (dropAux (P.obj b).val))
    {U : P.T → X} (hu : ∀ x, a.val.u x = U (P.realise b (e.hom x)).val)
    {κ : Coeff α} (hκ : a.val.param = κ)
    (hm : ∀ j : Fin ℓ, U (P.F.mark (Fin.natAdd n j) b) ∈ Div.interior) :
    (b,L b κ U) ∈ raw P Div L q :=
  (mem_raw P Div L ha).mpr ⟨e,U,hu,hm,by rw [hκ]⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts
end

/-! Scalar observations of a moving family in a fixed target chart. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW.SmoothOrient
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts

variable {g n k m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {ι : Type}

/-- Global smooth scalar functions avoid the chart-boundary problem for other
branches whose evaluations at the centre may differ from the original ones. -/
inductive Sensor (P : CurvePatch g k) (α : ι → ThickeningDatum g n atlas J) (a : P.B)
  | base (f : P.B → ℝ) (hf : ContMDiff 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, ℝ) ∞ f)
  | param (φ : Coeff α →ₗ[ℝ] ℝ)
  | value (s : P.B → P.T) (hs : SectionAt P a s) (φ : X → ℝ)
      (hφ : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ φ)

variable {P : CurvePatch g k} {α : ι → ThickeningDatum g n atlas J} {a : P.B}

def Sensor.sample (i : Sensor P α a) (b : P.B) (κ : Coeff α) (U : P.T → X) : ℝ :=
  match i with
  | .base f _ => f b
  | .param φ => φ κ
  | .value s _ φ _ => φ (U (s b))

theorem sample_eventually (i : Sensor P α a) :
    ∀ᶠ b in 𝓝 a, ∀ (κ : Coeff α) (U U' : P.T → X),
      (∀ p, P.F.proj p = b → U p = U' p) → i.sample b κ U = i.sample b κ U' := by
  cases i with
  | base | param => exact Eventually.of_forall (fun _ _ _ _ _ => rfl)
  | value s hi φ _ =>
    filter_upwards [hi.2] with b hb
    exact fun _ _ _ h => congrArg φ (h _ hb)

variable {x : Par m} {O : Set (Par m)} {b : Par m → P.B} {κ : Par m → Coeff α}
  {U : Par m × P.T → X}

theorem sample_smooth
    (hb : ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, BaseModel g k) 1 b x)
    (hκ : ∀ φ : Coeff α →ₗ[ℝ] ℝ, ContDiffAt ℝ 1 (fun v => φ (κ v)) x)
    (hU : ∀ s, SectionAt P a s →
      ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, V) 1 (fun v => U (v,s (b v))) x)
    (i : Sensor P α a) :
    ContDiffAt ℝ 1 (fun v => i.sample (b v) (κ v) (fun t => U (v,t))) x := by
  cases i with
  | base f hf => exact (((hf _).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).comp x hb).contDiffAt
  | param φ => exact hκ φ
  | value s hs φ hφ =>
    exact (((hφ _).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).comp x (hU s hs)).contDiffAt

theorem evaluate_section
    (ho : O ∈ 𝓝 x)
    (hb : ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, BaseModel g k) 1 b x)
    {s : P.B → P.T} (hs : SectionAt P (b x) s)
    {N : Set (Par m × P.T)} {G : Par m × P.T → X}
    (hN : (x,s (b x)) ∈ N) (hg : Extends (V := V) P O b U G N) :
    ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, V) 1 (fun v => U (v,s (b v))) x ∧
    ∀ δ : Par m, mfderiv 𝓘(ℝ, Par m) 𝓘(ℝ, BaseModel g k) b x δ = 0 →
      (mfderiv 𝓘(ℝ, Par m) 𝓘(ℝ, V) (fun v => U (v,s (b v))) x δ : V) =
      mfderiv (𝓘(ℝ, Par m).prod 𝓘(ℝ, TotalModel g k)) 𝓘(ℝ, V) G (x,s (b x))
        ((δ,0) : Par m × TotalModel g k) := by
  let F : Par m → Par m × P.T := fun v => (v,s (b v))
  have hf : ContMDiffAt 𝓘(ℝ, Par m) (𝓘(ℝ, Par m).prod 𝓘(ℝ, TotalModel g k)) 1 F x :=
    contMDiffAt_id.prod_mk (hs.1.comp x hb)
  have hG := hg.2.1.contMDiffAt (hg.1.mem_nhds hN)
  have he : (fun v => U (v,s (b v))) =ᶠ[𝓝 x] G ∘ F := by
    filter_upwards [ho,hb.continuousAt.eventually hs.2,
      hf.continuousAt.eventually (hg.1.eventually_mem hN)] with v hv hv' hv''
    exact (hg.2.2 _ hv'' hv hv').symm
  refine ⟨(hG.comp x hf).congr_of_eventuallyEq he,?_⟩
  intro δ hδ
  have hd : mfderiv 𝓘(ℝ, Par m) (𝓘(ℝ, Par m).prod 𝓘(ℝ, TotalModel g k)) F x δ =
      ((δ,0) : Par m × TotalModel g k) := by
    refine (graph_deriv (hs.1.comp x hb) δ).trans ?_
    rw [mfderiv_comp x (hs.1.mdifferentiableAt le_rfl) (hb.mdifferentiableAt le_rfl)]
    exact Prod.ext rfl ((congrArg (mfderiv 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k) s (b x))
      hδ).trans (map_zero _))
  have he' := he.mfderiv_eq (I := 𝓘(ℝ, Par m)) (I' := 𝓘(ℝ, V))
  rw [he',mfderiv_comp x (hG.mdifferentiableAt le_rfl) (hf.mdifferentiableAt le_rfl)]
  exact congrArg (mfderiv (𝓘(ℝ, Par m).prod 𝓘(ℝ, TotalModel g k)) 𝓘(ℝ, V) G (F x)) hd

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts
end

/-! The first chart supplies scalar observations that recover its parameters. -/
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

abbrev Index := Sensor A.P α (A.b (e z))

def reading (i : A.Index) (v : Par m) := i.sample (A.b v) (A.κ v) (fun t => A.U (v,t))

theorem reading_smooth (i : A.Index) : ContDiffAt ℝ 1 (A.reading i) (e z) := by
  have ho := A.op.mem_nhds A.mem
  have hb := A.base.contMDiffAt ho
  refine sample_smooth (U := A.U) hb (fun φ => (A.coeff φ).contDiffAt ho) ?_ i
  intro s hs
  obtain ⟨N,G,hN,hg⟩ := A.ext _ hs.2.self_of_nhds
  exact (evaluate_section ho hb hs hN hg).1

set_option maxHeartbeats 800000 in
theorem reading_separates (δ : Par m)
    (h : ∀ i, fderiv ℝ (A.reading i) (e z) δ = 0) : δ = 0 := by
  letI := A.P.geom.base
  letI := A.P.geom.base_hausdorff
  letI := W.symp.manifold
  letI := W.hausdorff
  letI := W.symp.finite
  have ho := A.op.mem_nhds A.mem
  have hb := A.base.contMDiffAt ho
  have hz := detected hb δ (fun f hf => h (.base f hf))
  refine A.inj δ hz (fun φ => h (.param φ)) ?_
  intro p hp N G hN hg
  obtain ⟨s,hs,rfl⟩ := section_through A.P A.hol _ A.no_nodes p hp
  have hsec := evaluate_section ho hb hs hN hg
  exact (hsec.2 δ hz).symm.trans (detected hsec.1 δ (fun f hf => h (.value s hs f hf)))

def measurements (S : Finset A.Index) (b : A.P.B) (κ : Coeff α) (U : A.P.T → X) :
    S → ℝ := fun i => i.val.sample b κ U

def own (S : Finset A.Index) (v : Par m) : S → ℝ := fun i => A.reading i.val v

def observations (S : Finset A.Index) : ↥(locus J β α) → Set (A.P.B × (S → ℝ)) :=
  raw A.P A.Div (A.measurements S)

/-- A finite collection of scalar measurements has a differentiable left
inverse near the centre, translated to return the parameter difference. -/
theorem recover : ∃ (S : Finset A.Index) (H : (S → ℝ) → Par m),
    DifferentiableAt ℝ H (A.own S (e z)) ∧
    ∀ᶠ v in 𝓝 (e z), (A.b v,A.own S v) ∈ A.observations S (e.symm v) ∧
      H (A.own S v) = v - e z := by
  obtain ⟨S,H,hH,h⟩ := normalize A.reading (e z) A.reading_smooth A.reading_separates
  refine ⟨S,H,hH,?_⟩
  filter_upwards [h,A.op.mem_nhds A.mem] with v hv hO
  obtain ⟨r,i,hr,_,_,hk,hu⟩ := A.rep v hO
  exact ⟨raw_self A.P A.Div (A.measurements S) hr i (U := fun t => A.U (v,t))
    hu hk (A.marks v hO),hv⟩

/-- Apply simultaneous truncation once the re-markings have been enumerated
in the two given charts. -/
theorem of_presentations
    (he : ∀ S, Presents (A.observations S) (A.b (e z)) e.symm (e z))
    (hd : ∀ S, Presents (A.observations S) (A.b (e z)) d.symm (d z)) :
    ∃ T : ↥(locus J β α) → Set (Par m),
      (∀ᶠ v in 𝓝 (e z), v - e z ∈ T (e.symm v)) ∧
      Branches T e.symm (e z) ∧ Branches T d.symm (d z) := by
  obtain ⟨S,H,hH,h⟩ := A.recover
  have hr : ContDiffAt ℝ 1 (A.own S) (e z) :=
    contDiffAt_pi.mpr fun i => A.reading_smooth i.val
  exact two_charts (he S) (hd S) A.b (A.own S) H
    (A.base.contMDiffAt (A.op.mem_nhds A.mem)).continuousAt hr.continuousAt hH h

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Gauge
end

/-! Finite enumeration of geometric lifts gives a presentation of raw
observations in the source chart. -/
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

/-- Identify the target fibre with the moving source, keeping the n original labels. -/
abbrev Relabel (v : Par m) (y : A.P.B) :=
  MarkedCurve.Iso (dropAux (n := n) (A.P.obj y).val) (dropAux (n := n) (B.P.obj (B.b v)).val)

def Hits (v : Par m) (y : A.P.B) (j : A.Relabel B v y) : Prop :=
  ∀ l : Fin A.ℓ, B.U (v,(B.P.realise (B.b v)
    (j.hom ((A.P.obj y).val.mark (Fin.natAdd n l)))).val) ∈ A.Div.interior

def OnFibre (v : Par m) (y : A.P.B) (j : A.Relabel B v y) (w : A.P.T → B.P.T) : Prop :=
  ∀ c, w (A.P.realise y c).val = (B.P.realise (B.b v) (j.hom c)).val

theorem onFibre_proj {v : Par m} {y : A.P.B} {j : A.Relabel B v y} {w : A.P.T → B.P.T}
    (h : A.OnFibre B v y j w) {p : A.P.T} (hp : A.P.F.proj p = y) :
    B.P.F.proj (w p) = B.b v := by
  obtain ⟨c,hc⟩ := (A.P.realise y).surjective ⟨p,hp⟩
  have he : (A.P.realise y c).val = p := congrArg Subtype.val hc
  rw [← he,h]
  exact (B.P.realise (B.b v) _).property

theorem source_raw (S : Finset A.Index) {v : Par m} (hv : v ∈ B.O)
    (y : A.P.B) (t : S → ℝ) :
    (y,t) ∈ A.observations S (d.symm v) ↔
      ∃ (j : A.Relabel B v y) (U : A.P.T → X), A.Hits B v y j ∧
        (∀ c, U (A.P.realise y c).val = B.U (v,(B.P.realise (B.b v) (j.hom c)).val)) ∧
        A.measurements S y (B.κ v) U = t := by
  obtain ⟨r,i,hr,_,_,hk,hu⟩ := B.rep v hv
  have h := raw_on_chart A.P A.Div (A.measurements S) hr i
    (u := fun c => B.U (v,(B.P.realise (B.b v) c).val)) hu hk (b := y) (t := t)
  refine h.trans ⟨?_,?_⟩
  · rintro ⟨j,U,hU,hm,ht⟩
    have he (c : (A.P.obj y).val.curve.C) :
        U (A.P.realise y c).val = B.U (v,(B.P.realise (B.b v) (j.hom.symm c)).val) := by
      have hl := (hU (j.hom.symm c)).symm
      rw [j.hom.apply_symm_apply] at hl
      exact hl
    refine ⟨j.symm,U,fun l => ?_,he,ht⟩
    have hm' := hm l
    rw [← A.P.mark,he] at hm'
    exact hm'
  · rintro ⟨j,U,hh,he,ht⟩
    refine ⟨j.symm,U,fun c => ?_,fun l => ?_,ht⟩
    · have hl := he (j.hom.symm c)
      rw [j.hom.apply_symm_apply] at hl
      exact hl.symm
    · rw [← A.P.mark,he]; exact hh l

/-- A property entirely about the re-marking maps. The inverse map on total
spaces is needed only along local target sections. -/
def Lifts : Prop :=
  ∃ W ∈ 𝓝 (A.b (e z)), ∃ (I : Type) (_ : Finite I)
    (f : I → Par m → A.P.B) (w : I → Par m → A.P.T → B.P.T),
    (∀ i, f i (d z) = A.b (e z) ∧
      ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, BaseModel g (n+A.ℓ)) 1 (f i) (d z) ∧
      ∀ s, SectionAt A.P (A.b (e z)) s →
        ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, TotalModel g (n+B.ℓ)) 1
          (fun v => w i v (s (f i v))) (d z)) ∧
    ∀ᶠ v in 𝓝 (d z),
      (∀ i, ∃ j, A.Hits B v (f i v) j ∧ A.OnFibre B v (f i v) j (w i v)) ∧
      ∀ y ∈ W, ∀ j, A.Hits B v y j → ∃ i, f i v = y ∧ A.OnFibre B v y j (w i v)

theorem lift_eval {p : Par m → B.P.T}
    (hp : ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, TotalModel g (n+B.ℓ)) 1 p (d z))
    (hπ : ∀ᶠ v in 𝓝 (d z), B.P.F.proj (p v) = B.b v) :
    ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, V) 1 (fun v => B.U (v,p v)) (d z) := by
  obtain ⟨N,G,hN,hg⟩ := B.ext _ hπ.self_of_nhds
  have h : ContMDiffAt 𝓘(ℝ, Par m) (𝓘(ℝ, Par m).prod 𝓘(ℝ, TotalModel g (n+B.ℓ))) 1
      (fun v => (v,p v)) (d z) := contMDiffAt_id.prod_mk hp
  have hG := hg.2.1.contMDiffAt (hg.1.mem_nhds hN)
  refine (hG.comp (d z) h).congr_of_eventuallyEq ?_
  filter_upwards [B.op.mem_nhds B.mem,hπ,h.continuousAt.eventually (hg.1.eventually_mem hN)]
    with v hv he hn
  exact (hg.2.2 _ hn hv he).symm

set_option maxHeartbeats 1200000 in
theorem present (h : A.Lifts B) (S : Finset A.Index) :
    Presents (A.observations S) (A.b (e z)) d.symm (d z) := by
  obtain ⟨W',hW,I,hI,f,w,hs,he⟩ := h
  letI := hI
  let R (i : I) (v : Par m) := A.measurements S (f i v) (B.κ v) (fun t => B.U (v,w i v t))
  have ht (i : I) : Tendsto (f i) (𝓝 (d z)) (𝓝 (A.b (e z))) := by
    rw [← (hs i).1]; exact (hs i).2.1.continuousAt
  refine ⟨W',hW,I,hI,f,R,fun i => ⟨(hs i).1,(hs i).2.1.continuousAt,?_⟩,?_⟩
  · have hC : ContDiffAt ℝ 1 (R i) (d z) := by
      refine contDiffAt_pi.mpr fun l => sample_smooth (U := fun p => B.U (p.1,w i p.1 p.2))
        (κ := B.κ) (hs i).2.1 (fun φ => (B.coeff φ).contDiffAt (B.op.mem_nhds B.mem)) ?_ l.val
      intro s hsec
      refine B.lift_eval ((hs i).2.2 s hsec) ?_
      filter_upwards [he,(ht i).eventually hsec.2] with v hv hv'
      obtain ⟨j,_,hw⟩ := hv.1 i
      exact A.onFibre_proj B hw hv'
    exact hC.differentiableAt le_rfl
  · have ha := eventually_all.mpr (fun i : I => (ht i).eventually
      (eventually_all.mpr fun l : S => sample_eventually l.val))
    filter_upwards [he,ha,B.op.mem_nhds B.mem] with v hv hv' hvO
    constructor
    · intro i
      obtain ⟨j,hj,hw⟩ := hv.1 i
      refine (A.source_raw B S hvO _ _).mpr ⟨j,fun p => B.U (v,w i v p),hj,fun c => ?_,rfl⟩
      exact congrArg (fun p => B.U (v,p)) (hw c)
    · intro y hy t hyt
      obtain ⟨j,U,hj,hU,rfl⟩ := (A.source_raw B S hvO _ _).mp hyt
      obtain ⟨i,rfl,hw⟩ := hv.2 _ hy j hj
      refine ⟨i,rfl,?_⟩
      funext l
      apply hv' i l (B.κ v) (fun p => B.U (v,w i v p)) U
      intro p hp
      obtain ⟨c,hc⟩ := (A.P.realise (f i v)).surjective ⟨p,hp⟩
      have hc' : (A.P.realise (f i v) c).val = p := congrArg Subtype.val hc
      rw [← hc',hw,hU]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Gauge
end
