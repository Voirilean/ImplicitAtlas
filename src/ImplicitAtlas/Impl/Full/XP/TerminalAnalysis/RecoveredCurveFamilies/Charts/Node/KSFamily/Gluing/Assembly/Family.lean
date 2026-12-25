import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Assembly.Fibres
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Assembly.Real
import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize

/-!
# The plumbed holomorphic family of stable curves
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily

/-- All choices entering the plumbed family. -/
structure Cfg (g n : ℕ) (A : StableMarked g n) where
  m : ℕ
  δ : ℕ
  S : Setup A.val.curve.N m
  br : Fin δ × Bool → A.val.curve.N
  node : Fin δ → A.val.curve.C
  ρ : ℝ
  H : Discs S br ρ
  G : Plumb S br ρ
  q : Fin n → A.val.curve.N
  hgn : stableRange g n
  dim : m + δ = 3 * g + n - 3
  ne : Nonempty A.val.curve.N
  node_inj : Function.Injective node
  br_inj : Function.Injective br
  br_ν : ∀ e β, A.val.curve.ν (br (e, β)) = node e
  branch : ∀ a ∈ A.val.curve.branchPoints, ∃ k, br k = a
  q_ν : ∀ i, A.val.curve.ν (q i) = A.val.mark i
  q_O : ∀ i, q i ∈ S.O
  q_disc : ∀ i k, q i ∉ (nodeChart S (br k)).symm '' Metric.closedBall 0 ρ

namespace Cfg

variable {g n : ℕ} {A : StableMarked g n} (C : Cfg g n A)

instance : Nonempty A.val.curve.N := C.ne

lemma q_unique {a : A.val.curve.N} {i : Fin n} (h : A.val.curve.ν a = A.val.mark i) :
    a = C.q i := by
  by_contra hne
  exact A.val.mark_not_mem_nodes i ⟨a, C.q i, hne, h, C.q_ν i⟩

lemma q_half (i : Fin n) (k : Fin C.δ × Bool) : C.q i ∉ half C.S C.br C.ρ k :=
  fun h => C.q_disc i k (C.H.half_sub k h)

/-- The base coordinates: Schiffer parameters and node parameters. -/
def ΛB : ((Fin C.m → ℂ) × (Fin C.δ → ℂ)) ≃L[ℂ] BaseModel g n :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
      Module.finrank_fin_fun, C.dim])

/-- The total coordinates. -/
def ΛT : ((Fin (C.m + 1) → ℂ) × (Fin C.δ → ℂ)) ≃L[ℂ] TotalModel g n :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
      Module.finrank_fin_fun]
    have := C.dim
    omega)

/-- The base. -/
def B : Opens (BaseModel g n) :=
  ⟨{v | (C.ΛB.symm v).1 ∈ C.S.B ∧ ∀ e, ‖(C.ΛB.symm v).2 e‖ < C.ρ ^ 2 / 4}, by
    refine IsOpen.and (C.S.B.isOpen.preimage (continuous_fst.comp C.ΛB.symm.continuous)) ?_
    rw [setOf_forall]
    exact isOpen_iInter_of_finite fun e => isOpen_lt
      (((continuous_apply e).comp (continuous_snd.comp C.ΛB.symm.continuous)).norm)
      continuous_const⟩

/-- The total space. -/
abbrev T : Type := Re C.ΛT C.G.T

/-- The Schiffer parameters of a base point. -/
def t (v : C.B) : C.S.B := ⟨(C.ΛB.symm v.1).1, v.2.1⟩

/-- The node parameters of a base point. -/
def σ (v : C.B) : Fin C.δ → ℂ := (C.ΛB.symm v.1).2

lemma hσ (v : C.B) : ∀ e, ‖C.σ v e‖ < C.ρ ^ 2 / 4 := v.2.2

lemma coords_eq (v : C.B) : C.ΛB ((C.t v).1, C.σ v) = v.1 := C.ΛB.apply_symm_apply _

/-- The projection. -/
def proj (x : C.T) : C.B :=
  ⟨C.ΛB (C.G.proj (show C.G.T from x)), by
    have h := C.G.proj_mem (show C.G.T from x)
    show (C.ΛB.symm (C.ΛB _)).1 ∈ C.S.B ∧ ∀ e, ‖(C.ΛB.symm (C.ΛB _)).2 e‖ < C.ρ ^ 2 / 4
    rw [C.ΛB.symm_apply_apply]
    exact h⟩

lemma proj_eq_iff (x : C.T) (v : C.B) :
    C.proj x = v ↔ C.G.proj (show C.G.T from x) = ((C.t v).1, C.σ v) := by
  constructor
  · intro h
    have h1 : C.ΛB (C.G.proj (show C.G.T from x)) = v.1 := congrArg Subtype.val h
    rw [← C.coords_eq v] at h1
    exact C.ΛB.injective h1
  · intro h
    refine Subtype.ext ?_
    show C.ΛB (C.G.proj (show C.G.T from x)) = v.1
    rw [h, C.coords_eq]

lemma sect_mem {x : A.val.curve.N} (hx : ∀ k, x ∉ half C.S C.br C.ρ k) (v : C.B) :
    ((show Tot C.S from (C.t v, x)), C.σ v) ∈ C.G.a.source := by
  rw [C.G.a_source]
  exact ⟨C.hσ v, hx⟩

/-- The section through a point away from the node discs. -/
def sect (x : A.val.curve.N) (v : C.B) : C.T :=
  show C.G.T from C.G.a ((show Tot C.S from (C.t v, x)), C.σ v)

lemma proj_sect {x : A.val.curve.N} (hx : ∀ k, x ∉ half C.S C.br C.ρ k) (v : C.B) :
    C.proj (C.sect x v) = v := by
  rw [C.proj_eq_iff]
  exact C.G.proj_a _ (C.sect_mem hx v)

/-- The marked family. -/
def F : NodalCurveFamily C.B C.T n where
  proj := C.proj
  mark i v := C.sect (C.q i) v
  mark_section i v := C.proj_sect (C.q_half i) v
  distinct v i j h := by
    have h1 := C.G.a.injOn (C.sect_mem (C.q_half i) v) (C.sect_mem (C.q_half j) v) h
    have h2 : C.q i = C.q j :=
      congrArg (fun c : Tot C.S × (Fin C.δ → ℂ) => (show C.S.B × A.val.curve.N from c.1).2) h1
    refine A.val.legal.1 ?_
    show A.val.mark i = A.val.mark j
    rw [← C.q_ν i, ← C.q_ν j, h2]
  proj_continuous := by
    refine Continuous.subtype_mk ?_ _
    exact C.ΛB.continuous.comp C.G.proj_hol.continuous
  mark_continuous i := by
    have h1 : Continuous fun v : C.B => ((show Tot C.S from (C.t v, C.q i)), C.σ v) := by
      have ht : Continuous fun v : C.B => C.t v :=
        ((continuous_fst.comp (C.ΛB.symm.continuous.comp continuous_subtype_val))).subtype_mk _
      have hs : Continuous fun v : C.B => C.σ v :=
        continuous_snd.comp (C.ΛB.symm.continuous.comp continuous_subtype_val)
      exact (show Continuous (fun v : C.B => ((C.t v, C.q i) : C.S.B × A.val.curve.N)) from
        ht.prod_mk continuous_const).prod_mk hs
    exact C.G.a.continuousOn.comp_continuous h1 fun v => C.sect_mem (C.q_half i) v

/-! ### Holomorphy -/

lemma contMDiff_vt : ContMDiff 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, Fin C.m → ℂ) ω
    (fun v : C.B => (C.ΛB.symm v.1).1) :=
  (C.ΛB.symm.contDiff.fst).contMDiff.comp contMDiff_subtype_val

lemma contMDiff_t : ContMDiff 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, Fin C.m → ℂ) ω C.t := by
  intro v
  exact contMDiffWithinAt_univ.1 ((ImplicitAtlas.Full.DM.Impl.Deformation.contMDiffWithinAt_opens_iff
    C.S.B _ univ v).2 (C.contMDiff_vt v))

lemma contMDiff_σ : ContMDiff 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, Fin C.δ → ℂ) ω C.σ :=
  (C.ΛB.symm.contDiff.snd).contMDiff.comp contMDiff_subtype_val

lemma contMDiff_toT : ContMDiff 𝓘(ℂ, (Fin (C.m + 1) → ℂ) × (Fin C.δ → ℂ)) 𝓘(ℂ, TotalModel g n) ω
    (fun x : C.G.T => (show C.T from x)) := toRe_hol C.ΛT C.G.T

lemma contMDiff_ofT : ContMDiff 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, (Fin (C.m + 1) → ℂ) × (Fin C.δ → ℂ)) ω
    (fun x : C.T => (show C.G.T from x)) := ofRe_hol C.ΛT C.G.T

/-- A holomorphic map into the base is checked in the model. -/
lemma contMDiffAt_base {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type}
    [TopologicalSpace X] [ChartedSpace E X] {f : X → C.B} {x : X}
    (h : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, BaseModel g n) ω (fun y => (f y).1) x) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, BaseModel g n) ω f x :=
  contMDiffWithinAt_univ.1 ((ImplicitAtlas.Full.DM.Impl.Deformation.contMDiffWithinAt_opens_iff
    C.B _ univ x).2 h)

lemma hol_proj : ContMDiff 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) ω C.proj := by
  intro x
  refine C.contMDiffAt_base ?_
  exact C.ΛB.contDiff.contMDiff.contMDiffAt.comp x
    ((C.G.proj_hol.comp C.contMDiff_ofT) x)

lemma a_holAt {c : Tot C.S × (Fin C.δ → ℂ)} (hc : c ∈ C.G.a.source) :
    ContMDiffAt (𝓘(ℂ, Fin (C.m + 1) → ℂ).prod 𝓘(ℂ, Fin C.δ → ℂ))
      𝓘(ℂ, (Fin (C.m + 1) → ℂ) × (Fin C.δ → ℂ)) ω C.G.a c :=
  C.G.a_hol.contMDiffAt (C.G.a.open_source.mem_nhds hc)

/-- Composing the outer chart of the total space with a holomorphic map into the central total
space. -/
lemma hol_a {s : C.B → Tot C.S} {v : C.B}
    (hs : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, Fin (C.m + 1) → ℂ) ω s v)
    (hm : (s v, C.σ v) ∈ C.G.a.source) :
    ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) ω
      (fun w => (show C.T from C.G.a (s w, C.σ w))) v := by
  have h1 : ContMDiffAt 𝓘(ℂ, BaseModel g n)
      (𝓘(ℂ, Fin (C.m + 1) → ℂ).prod 𝓘(ℂ, Fin C.δ → ℂ)) ω (fun w => (s w, C.σ w)) v :=
    hs.prod_mk (C.contMDiff_σ v)
  have h2 : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, (Fin (C.m + 1) → ℂ) × (Fin C.δ → ℂ)) ω
      (fun w => C.G.a (s w, C.σ w)) v :=
    ContMDiffAt.comp (g := C.G.a) (f := fun w => (s w, C.σ w)) v (C.a_holAt hm) h1
  exact ContMDiffAt.comp (g := fun x : C.G.T => (show C.T from x))
    (f := fun w => C.G.a (s w, C.σ w)) v (C.contMDiff_toT _) h2

lemma hol_sect {x : A.val.curve.N} (hO : x ∈ C.S.O) (hx : ∀ k, x ∉ half C.S C.br C.ρ k) :
    ContMDiff 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) ω (C.sect x) := fun v =>
  C.hol_a (s := fun w => (show Tot C.S from (C.t w, x)))
    (ContMDiffAt.comp (g := fun s : C.S.B => (show Tot C.S from (s, x))) (f := C.t) v
      (C.S.contMDiff_mark (𝕜 := ℂ) (n := ω) x hO _)
      (show ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, Fin C.m → ℂ) ω C.t v from C.contMDiff_t v))
    (C.sect_mem hx v)

/-! ### The smooth locus -/

/-- The nodes of the fibres. -/
def Z : Set C.T :=
  {p | ∃ (e : Fin C.δ) (d : plumbTotalNeckModel C.m e), d ∈ (C.G.b e).source ∧ d.1 = 0 ∧
    d.2.1 = 0 ∧ (show C.G.T from p) = C.G.b e d}

abbrev sm : Set C.T :=
  C.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)

lemma mdiff_proj (x : C.T) :
    MDifferentiableAt 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, BaseModel g n) C.proj x :=
  (contMDiff_real C.hol_proj x).mdifferentiableAt (by simp)

lemma surj_of_section {p : C.T} (s : C.B → C.T) (v0 : C.B)
    (hs : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) ω s v0) (h0 : s v0 = p)
    (h : ∀ᶠ v in 𝓝 v0, C.proj (s v) = v) : p ∈ C.sm := by
  have hsd : MDifferentiableAt 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) s v0 :=
    (contMDiffAt_real hs).mdifferentiableAt (by simp)
  have hc := mfderiv_comp v0 (C.mdiff_proj (s v0)) hsd
  have e : C.proj ∘ s =ᶠ[𝓝 v0] id := h
  rw [e.mfderiv_eq, mfderiv_id] at hc
  intro w
  refine ⟨mfderiv 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) s v0 w, ?_⟩
  have h' := DFunLike.congr_fun hc w
  subst h0
  have hv : C.proj (s v0) = v0 := h.self_of_nhds
  exact h'.symm

/-- Points of the outer chart are submersion points. -/
lemma sm_a {c : Tot C.S × (Fin C.δ → ℂ)} (hc : c ∈ C.G.a.source) :
    (show C.T from C.G.a c) ∈ C.sm := by
  obtain ⟨c1, c2⟩ := c
  set t0 : C.S.B := (show C.S.B × A.val.curve.N from c1).1 with ht0
  set x0 : A.val.curve.N := (show C.S.B × A.val.curve.N from c1).2 with hx0
  set k := C.S.idx x0 with hk
  set w := C.S.psi t0 k x0 with hw
  have hys : x0 ∈ (C.S.psi t0 k).source := C.S.mem_psi_idx _ _
  set sS : C.S.B → Tot C.S := fun τ => (C.S.Th k).symm (Setup.L C.m (τ.1, w)) with hsS
  have hsS0 : sS t0 = c1 := by
    show (C.S.Th k).symm (Setup.L C.m (t0.1, w)) = c1
    rw [C.S.Th_symm' t0]
    show (show Tot C.S from (t0, (C.S.psi t0 k).symm w)) = c1
    rw [hw, (C.S.psi t0 k).left_inv hys]
    rfl
  have hfst : ∀ τ : C.S.B, (show C.S.B × A.val.curve.N from sS τ).1 = τ := fun τ => by
    show (show C.S.B × A.val.curve.N from (C.S.Th k).symm (Setup.L C.m (τ.1, w))).1 = τ
    rw [C.S.Th_symm' τ]
  have hsSh : ContMDiffAt 𝓘(ℂ, Fin C.m → ℂ) 𝓘(ℂ, Fin (C.m + 1) → ℂ) ω sS t0 := by
    have h1 : ContDiff ℂ ω (fun τ : Fin C.m → ℂ => Setup.L C.m (τ, w)) :=
      (Setup.L C.m).contDiff.comp (contDiff_id.prod contDiff_const)
    have h2 : ContMDiffAt 𝓘(ℂ, Fin C.m → ℂ) 𝓘(ℂ, Fin (C.m + 1) → ℂ) ω
        (fun τ : C.S.B => Setup.L C.m (τ.1, w)) t0 :=
      h1.contMDiff.contMDiffAt.comp t0 (contMDiff_subtype_val (I := 𝓘(ℂ, Fin C.m → ℂ))).contMDiffAt
    have ht : Setup.L C.m (t0.1, w) ∈ (C.S.Th k).target :=
      (C.S.mem_Th_target _ t0 _).2 ((C.S.psi t0 k).map_source hys)
    exact ContMDiffAt.comp (g := (C.S.Th k).symm) (f := fun τ : C.S.B => Setup.L C.m (τ.1, w)) t0
      (C.S.Th_symm_contMDiffAt _ ht) h2
  set v0 : C.B := C.proj (C.G.a (c1, c2)) with hv0
  have hpr : C.G.proj (C.G.a (c1, c2)) = (t0.1, c2) := C.G.proj_a _ hc
  have hv : C.ΛB.symm v0.1 = (t0.1, c2) := by
    show C.ΛB.symm (C.ΛB (C.G.proj (C.G.a (c1, c2)))) = _
    rw [C.ΛB.symm_apply_apply, hpr]
  have htv : C.t v0 = t0 := Subtype.ext (congrArg Prod.fst hv)
  have hsv : C.σ v0 = c2 := congrArg Prod.snd hv
  have hsh : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, Fin (C.m + 1) → ℂ) ω
      (fun v => sS (C.t v)) v0 := by
    refine ContMDiffAt.comp (g := sS) (f := C.t) v0 ?_ (C.contMDiff_t v0)
    rw [htv]
    exact hsSh
  have hm : (sS (C.t v0), C.σ v0) ∈ C.G.a.source := by
    rw [htv, hsS0, hsv]
    exact hc
  refine C.surj_of_section (fun v => (show C.T from C.G.a (sS (C.t v), C.σ v))) v0
    (C.hol_a hsh hm) ?_ ?_
  · show C.G.a (sS (C.t v0), C.σ v0) = C.G.a (c1, c2)
    rw [htv, hsS0, hsv]
  · have hcont : ContinuousAt (fun v => (sS (C.t v), C.σ v)) v0 :=
      hsh.continuousAt.prod (C.contMDiff_σ v0).continuousAt
    filter_upwards [hcont.preimage_mem_nhds (C.G.a.open_source.mem_nhds hm)] with v hv'
    rw [C.proj_eq_iff, C.G.proj_a _ hv', hfst]

lemma update_norm {e : Fin C.δ} (s' : {e' : Fin C.δ // e' ≠ e} → ℂ) (c : ℂ) :
    Function.extend Subtype.val s' (fun _ => c) e = c := by
  rw [Function.extend_apply']
  rintro ⟨⟨a, ha⟩, h⟩
  exact ha h

/-- Points of a neck with a nonvanishing branch coordinate are submersion points. -/
lemma sm_b (e : Fin C.δ) (β : Bool) {d : plumbTotalNeckModel C.m e}
    (hd : d ∈ (C.G.b e).source) (h0 : plumbTotalZ β d ≠ 0) :
    (show C.T from C.G.b e d) ∈ C.sm := by
  set v0 : C.B := C.proj (C.G.b e d) with hv0
  set z0 : ℂ := plumbTotalZ β d with hz0
  set sN : C.B → plumbTotalNeckModel C.m e := fun v =>
    plumbTotalFwd e β (C.ΛB.symm v.1).1 z0 (C.σ v) with hsN
  have hpr := C.G.proj_b e d hd
  have hv : C.ΛB.symm v0.1 =
      (d.2.2.1, Function.extend Subtype.val d.2.2.2 (fun _ => d.1 * d.2.1)) := by
    show C.ΛB.symm (C.ΛB (C.G.proj (C.G.b e d))) = _
    rw [C.ΛB.symm_apply_apply, hpr]
  have hs0 : sN v0 = d := by
    have h1 : (C.ΛB.symm v0.1).1 = d.2.2.1 := congrArg Prod.fst hv
    have h2 : C.σ v0 = Function.extend Subtype.val d.2.2.2 (fun _ => d.1 * d.2.1) :=
      congrArg Prod.snd hv
    have h3 : C.σ v0 e = d.1 * d.2.1 := by rw [h2, C.update_norm]
    have h4 : (fun e' : {e' : Fin C.δ // e' ≠ e} => C.σ v0 e'.1) = d.2.2.2 := by
      funext e'
      rw [h2]
      exact Subtype.val_injective.extend_apply _ _ e'
    show plumbTotalFwd e β (C.ΛB.symm v0.1).1 z0 (C.σ v0) = d
    unfold plumbTotalFwd
    rw [h1, h3, h4]
    obtain ⟨x, y, τ, s'⟩ := d
    cases β
    · change y ≠ 0 at h0
      change (x * y / y, y, τ, s') = (x, y, τ, s')
      rw [mul_div_cancel_right₀ _ h0]
    · change x ≠ 0 at h0
      change (x, x * y / x, τ, s') = (x, y, τ, s')
      rw [mul_div_cancel_left₀ _ h0]
  have hsh : ContMDiffAt 𝓘(ℂ, BaseModel g n)
      𝓘(ℂ, ℂ × ℂ × (Fin C.m → ℂ) × ({e' : Fin C.δ // e' ≠ e} → ℂ)) ω sN v0 := by
    have hτ : ContDiff ℂ ω (fun w : BaseModel g n => (C.ΛB.symm w).1) := C.ΛB.symm.contDiff.fst
    have hse : ContDiff ℂ ω (fun w : BaseModel g n => (C.ΛB.symm w).2 e) :=
      contDiff_pi.1 C.ΛB.symm.contDiff.snd e
    have hs' : ContDiff ℂ ω (fun w : BaseModel g n =>
        fun e' : {e' : Fin C.δ // e' ≠ e} => (C.ΛB.symm w).2 e'.1) :=
      contDiff_pi.2 fun e' => contDiff_pi.1 C.ΛB.symm.contDiff.snd e'.1
    have hdiv : ContDiff ℂ ω (fun w : BaseModel g n => (C.ΛB.symm w).2 e / z0) := by
      simp only [div_eq_mul_inv]
      exact hse.mul contDiff_const
    have hG : ContDiff ℂ ω (fun w : BaseModel g n =>
        plumbTotalFwd e β (C.ΛB.symm w).1 z0 (C.ΛB.symm w).2) := by
      unfold plumbTotalFwd
      cases β
      · exact hdiv.prod (contDiff_const.prod (hτ.prod hs'))
      · exact contDiff_const.prod (hdiv.prod (hτ.prod hs'))
    exact (hG.contMDiff.comp contMDiff_subtype_val) v0
  have hm : sN v0 ∈ (C.G.b e).source := by
    rw [hs0]
    exact hd
  have hb : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) ω
      (fun v => (show C.T from C.G.b e (sN v))) v0 := by
    have h1 : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, (Fin (C.m + 1) → ℂ) × (Fin C.δ → ℂ)) ω
        (fun v => C.G.b e (sN v)) v0 :=
      ContMDiffAt.comp (g := C.G.b e) (f := sN) v0
        ((C.G.b_hol e).contMDiffAt ((C.G.b e).open_source.mem_nhds hm)) hsh
    exact ContMDiffAt.comp (g := fun x : C.G.T => (show C.T from x))
      (f := fun v => C.G.b e (sN v)) v0 (C.contMDiff_toT _) h1
  refine C.surj_of_section (fun v => (show C.T from C.G.b e (sN v))) v0 hb ?_ ?_
  · show C.G.b e (sN v0) = C.G.b e d
    rw [hs0]
  · filter_upwards [hsh.continuousAt.preimage_mem_nhds
      ((C.G.b e).open_source.mem_nhds hm)] with v hv'
    rw [C.proj_eq_iff, C.G.proj_b e _ hv']
    have hfst : (sN v).2.2.1 = (C.t v).1 := by cases β <;> rfl
    have hrest : (sN v).2.2.2 = fun e' => C.σ v e'.1 := by cases β <;> rfl
    have hprod : (sN v).1 * (sN v).2.1 = C.σ v e := by
      cases β
      · show C.σ v e / z0 * z0 = C.σ v e
        exact div_mul_cancel₀ _ h0
      · show z0 * (C.σ v e / z0) = C.σ v e
        exact mul_div_cancel₀ _ h0
    rw [hfst, hrest, hprod]
    exact Prod.ext rfl (extend_eq e (C.σ v) _ rfl)

/-- The fibres are singular at the nodes. -/
lemma not_sm_Z {p : C.T} (hp : p ∈ C.Z) : p ∉ C.sm := by
  obtain ⟨e, d, hd, h1, h2, hpd⟩ := hp
  intro hsm
  set v0 : C.B := C.proj p with hv0
  -- the node parameter as a function on the base
  set ℓ : BaseModel g n →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj e).comp ((ContinuousLinearMap.snd ℂ (Fin C.m → ℂ)
      (Fin C.δ → ℂ)).comp C.ΛB.symm.toContinuousLinearMap) with hℓ
  set κ : C.B → ℂ := fun v => ℓ v.1 with hκ
  have hκh : ContMDiffAt 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, ℂ) ∞ κ v0 :=
    contMDiffAt_real ((ℓ.contDiff.contMDiff.comp contMDiff_subtype_val) v0)
  have hκd : MDifferentiableAt 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, ℂ) κ v0 := hκh.mdifferentiableAt (by simp)
  -- the inclusion of the base has a surjective derivative
  have hval : Function.Surjective (mfderiv 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, ℂ) κ v0) := by
    classical
    set s : BaseModel g n → C.B := fun w => if h : w ∈ C.B then ⟨w, h⟩ else v0 with hs
    have hsval : (fun w => (s w).1) =ᶠ[𝓝 v0.1] id := by
      filter_upwards [C.B.isOpen.mem_nhds v0.2] with w hw
      have hw' : w ∈ C.B := hw
      simp only [hs, dif_pos hw', id]
    have hs0 : s v0.1 = v0 := by
      simp only [hs, dif_pos v0.2]
    have hsh : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω s v0.1 :=
      C.contMDiffAt_base (contMDiffAt_id.congr_of_eventuallyEq hsval)
    have hsd : MDifferentiableAt 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, BaseModel g n) s v0.1 :=
      (contMDiffAt_real hsh).mdifferentiableAt (by simp)
    have hκd' : MDifferentiableAt 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, ℂ) κ (s v0.1) := by
      rw [hs0]
      exact hκd
    have hc := mfderiv_comp v0.1 hκd' hsd
    have e1 : κ ∘ s =ᶠ[𝓝 v0.1] fun w => ℓ w := by
      filter_upwards [hsval] with w hw
      exact congrArg ℓ hw
    have e2 : HasMFDerivAt 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, ℂ) (fun w => ℓ w) v0.1
        (ℓ.restrictScalars ℝ) := (ℓ.restrictScalars ℝ).hasMFDerivAt
    rw [e1.mfderiv_eq, e2.mfderiv] at hc
    intro w
    have hℓs : Function.Surjective ℓ := by
      intro z
      refine ⟨C.ΛB (0, Pi.single e z), ?_⟩
      show (C.ΛB.symm (C.ΛB (0, Pi.single e z))).2 e = z
      rw [C.ΛB.symm_apply_apply]
      exact Pi.single_eq_same (f := fun _ : Fin C.δ => ℂ) e z
    obtain ⟨u, hu⟩ := hℓs w
    have h' := DFunLike.congr_fun hc u
    rw [hs0] at h'
    exact ⟨mfderiv 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, BaseModel g n) s v0.1 u, h'.symm.trans hu⟩
  -- near the node the node parameter is the product of the branch coordinates
  set P : plumbTotalNeckModel C.m e → ℂ := fun d => d.1 * d.2.1 with hP
  set bs : C.T → plumbTotalNeckModel C.m e := fun x => (C.G.b e).symm (show C.G.T from x) with hbs
  have hpt : (show C.G.T from p) ∈ (C.G.b e).target := by
    rw [hpd]
    exact (C.G.b e).map_source hd
  have hbsp : bs p = d := by
    show (C.G.b e).symm (show C.G.T from p) = d
    rw [hpd, (C.G.b e).left_inv hd]
  have hbsh : ContMDiffAt 𝓘(ℂ, TotalModel g n)
      𝓘(ℂ, ℂ × ℂ × (Fin C.m → ℂ) × ({e' : Fin C.δ // e' ≠ e} → ℂ)) ω bs p :=
    ContMDiffAt.comp (g := (C.G.b e).symm) (f := fun x : C.T => (show C.G.T from x)) p
      ((C.G.b_symm_hol e).contMDiffAt ((C.G.b e).open_target.mem_nhds hpt)) (C.contMDiff_ofT p)
  have hbsd := (contMDiffAt_real hbsh).mdifferentiableAt (by simp)
  have hPf : HasFDerivAt (𝕜 := ℝ) P
      (0 : (ℂ × ℂ × (Fin C.m → ℂ) × ({e' : Fin C.δ // e' ≠ e} → ℂ)) →L[ℝ] ℂ) (bs p) := by
    have hf : HasFDerivAt (𝕜 := ℝ) (fun d : plumbTotalNeckModel C.m e => d.1)
        (ContinuousLinearMap.fst ℝ ℂ (ℂ × (Fin C.m → ℂ) × ({e' : Fin C.δ // e' ≠ e} → ℂ)))
        (bs p) := hasFDerivAt_fst
    have hg : HasFDerivAt (𝕜 := ℝ) (fun d : plumbTotalNeckModel C.m e => d.2.1)
        ((ContinuousLinearMap.fst ℝ ℂ ((Fin C.m → ℂ) × ({e' : Fin C.δ // e' ≠ e} → ℂ))).comp
          (ContinuousLinearMap.snd ℝ ℂ (ℂ × (Fin C.m → ℂ) × ({e' : Fin C.δ // e' ≠ e} → ℂ))))
        (bs p) := hasFDerivAt_snd.fst
    have h := hf.mul hg
    rw [hbsp] at h ⊢
    refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp [h1, h2]
  have hPm : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ × (Fin C.m → ℂ) × ({e' : Fin C.δ // e' ≠ e} → ℂ))
      𝓘(ℝ, ℂ) P (bs p) 0 := hPf.hasMFDerivAt
  have hc1 := mfderiv_comp p hPm.mdifferentiableAt hbsd
  rw [hPm.mfderiv, ContinuousLinearMap.zero_comp] at hc1
  have hκd2 : MDifferentiableAt 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, ℂ) κ (C.proj p) := hκd
  have hc2 := mfderiv_comp p hκd2 (C.mdiff_proj p)
  have e3 : κ ∘ C.proj =ᶠ[𝓝 p] P ∘ bs := by
    have ho : ∀ᶠ x : C.T in 𝓝 p, (show C.G.T from x) ∈ (C.G.b e).target :=
      (C.G.b e).open_target.mem_nhds hpt
    filter_upwards [ho] with x hx
    have hs := (C.G.b e).map_target hx
    have hpr := C.G.proj_b e _ hs
    rw [(C.G.b e).right_inv hx] at hpr
    show (C.ΛB.symm (C.ΛB (C.G.proj (show C.G.T from x)))).2 e = _
    rw [C.ΛB.symm_apply_apply, hpr]
    exact C.update_norm _ _
  rw [e3.mfderiv_eq, hc1] at hc2
  obtain ⟨u, hu⟩ := hval (show TangentSpace 𝓘(ℝ, ℂ) (κ v0) from (1 : ℂ))
  obtain ⟨u', hu'⟩ := hsm u
  have h := DFunLike.congr_fun hc2 u'
  change (0 : ℂ) = mfderiv 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, ℂ) κ v0
    (mfderiv 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, BaseModel g n) C.proj p u') at h
  have hu2 : mfderiv 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, BaseModel g n) C.proj p u' = u := hu'
  rw [hu2, hu] at h
  exact zero_ne_one (α := ℂ) h

lemma sm_iff (p : C.T) : p ∈ C.sm ↔ p ∉ C.Z := by
  refine ⟨fun h hz => C.not_sm_Z hz h, fun h => ?_⟩
  have hc : (show C.G.T from p) ∈ C.G.a.target ∪ (⋃ e, (C.G.b e).target) := by
    rw [C.G.cover]
    exact mem_univ _
  rcases hc with hc | hc
  · have h1 := C.sm_a (C.G.a.map_target hc)
    rwa [C.G.a.right_inv hc] at h1
  · obtain ⟨e, hc⟩ := mem_iUnion.1 hc
    have hs := (C.G.b e).map_target hc
    have he := (C.G.b e).right_inv hc
    set d := (C.G.b e).symm (show C.G.T from p) with hd
    have hne : d.1 ≠ 0 ∨ d.2.1 ≠ 0 := by
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      exact h ⟨e, d, hs, hcon.1, hcon.2, he.symm⟩
    rcases hne with hne | hne
    · have h1 := C.sm_b e true hs hne
      rwa [he] at h1
    · have h1 := C.sm_b e false hs hne
      rwa [he] at h1

lemma open_sm : IsOpen C.sm := by
  have key : IsOpen ((C.Z)ᶜ : Set C.T) := by
    rw [isOpen_iff_forall_mem_open]
    intro p hp
    have hc : (show C.G.T from p) ∈ C.G.a.target ∪ (⋃ e, (C.G.b e).target) := by
      rw [C.G.cover]
      exact mem_univ _
    rcases hc with hc | hc
    · refine ⟨show Set C.T from C.G.a.target, fun y hy hz => ?_, C.G.a.open_target, hc⟩
      obtain ⟨e, d, hd, h1, h2, hyd⟩ := hz
      have hs := C.G.a.map_target hy
      have he : C.G.a (C.G.a.symm (show C.G.T from y)) = C.G.b e d := by
        exact (C.G.a.right_inv hy).trans hyd
      obtain ⟨β, z, hz1, hz2, -, hdz⟩ := (C.G.glue _ hs e d hd).1 he
      have hz0 : z ≠ 0 := norm_pos_iff.1 (lt_trans (half_pos C.H.pos) hz1)
      rw [hdz] at h1 h2
      cases β
      · exact hz0 h2
      · exact hz0 h1
    · obtain ⟨e, hc⟩ := mem_iUnion.1 hc
      have hs := (C.G.b e).map_target hc
      have he := (C.G.b e).right_inv hc
      set U : Set (plumbTotalNeckModel C.m e) := (C.G.b e).source ∩ {d | d.1 ≠ 0 ∨ d.2.1 ≠ 0}
        with hU
      have hUo : IsOpen U := by
        refine (C.G.b e).open_source.inter (IsOpen.union ?_ ?_)
        · exact isOpen_ne.preimage continuous_fst
        · exact isOpen_ne.preimage (continuous_fst.comp continuous_snd)
      refine ⟨show Set C.T from C.G.b e '' U, ?_,
        (C.G.b e).isOpen_image_of_subset_source hUo inter_subset_left, ?_⟩
      · rintro y ⟨d, ⟨hd, hne⟩, rfl⟩ ⟨e', d', hd', h1, h2, hyd⟩
        change C.G.b e d = C.G.b e' d' at hyd
        have hee : e = e' := by
          by_contra hne'
          have m1 := (C.G.b e).map_source hd
          rw [hyd] at m1
          exact Set.disjoint_left.1 (C.G.b_disj hne') m1 ((C.G.b e').map_source hd')
        subst hee
        have hdd := (C.G.b e).injOn hd hd' hyd
        rcases hne with hne | hne
        · exact hne (hdd ▸ h1)
        · exact hne (hdd ▸ h2)
      · refine ⟨(C.G.b e).symm (show C.G.T from p), ⟨hs, ?_⟩, he⟩
        by_contra hcon
        change ¬ (_ ≠ 0 ∨ _ ≠ 0) at hcon
        rw [not_or, not_not, not_not] at hcon
        exact hp ⟨e, _, hs, hcon.1, hcon.2, he.symm⟩
  have e : C.sm = (C.Z)ᶜ := by
    ext p
    exact C.sm_iff p
  rw [e]
  exact key

/-! ### Node charts -/

/-- The local plumbing charts at a node of a fibre. -/
lemma node_chart {p : C.T} (hp : p ∈ C.Z) :
    ∃ (k : ℕ) (a : PartialHomeomorph C.T (ℂ × ℂ × (Fin k → ℂ)))
      (β : PartialHomeomorph C.B (ℂ × (Fin k → ℂ))),
      p ∈ a.source ∧ a p = 0 ∧ MapsTo C.proj a.source β.source ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin k → ℂ)) ω a a.source ∧
      ContMDiffOn 𝓘(ℂ, ℂ × ℂ × (Fin k → ℂ)) 𝓘(ℂ, TotalModel g n) ω a.symm a.target ∧
      ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × (Fin k → ℂ)) ω β β.source ∧
      ContMDiffOn 𝓘(ℂ, ℂ × (Fin k → ℂ)) 𝓘(ℂ, BaseModel g n) ω β.symm β.target ∧
      ∀ y ∈ a.source, β (C.proj y) = ((a y).1 * (a y).2.1, (a y).2.2) := by
  classical
  obtain ⟨e, d, hd, h1, h2, hpd⟩ := hp
  set τ0 : Fin C.m → ℂ := d.2.2.1 with hτ0
  set s0 : {e' : Fin C.δ // e' ≠ e} → ℂ := d.2.2.2 with hs0
  set k := C.m + Fintype.card {e' : Fin C.δ // e' ≠ e} with hk
  set Θ : ((Fin C.m → ℂ) × ({e' : Fin C.δ // e' ≠ e} → ℂ)) ≃L[ℂ] (Fin k → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card,
        Module.finrank_fin_fun]) with hΘ
  let Φ : (ℂ × ℂ × (Fin C.m → ℂ) × ({e' : Fin C.δ // e' ≠ e} → ℂ)) ≃ₜ (ℂ × ℂ × (Fin k → ℂ)) :=
    { toFun := fun x => (x.1, x.2.1, Θ (x.2.2.1 - τ0, x.2.2.2 - s0))
      invFun := fun w => (w.1, w.2.1, τ0 + (Θ.symm w.2.2).1, s0 + (Θ.symm w.2.2).2)
      left_inv := fun x => by
        obtain ⟨x1, x2, x3, x4⟩ := x
        simp only [Θ.symm_apply_apply, add_sub_cancel]
      right_inv := fun w => by
        obtain ⟨w1, w2, w3⟩ := w
        simp only [add_sub_cancel_left, Prod.mk.eta, Θ.apply_symm_apply]
      continuous_toFun := continuous_fst.prod_mk ((continuous_fst.comp continuous_snd).prod_mk
        (Θ.continuous.comp
          (((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub continuous_const).prod_mk
            ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub continuous_const))))
      continuous_invFun := continuous_fst.prod_mk ((continuous_fst.comp continuous_snd).prod_mk
        ((continuous_const.add (continuous_fst.comp (Θ.symm.continuous.comp
          (continuous_snd.comp continuous_snd)))).prod_mk
          (continuous_const.add (continuous_snd.comp (Θ.symm.continuous.comp
          (continuous_snd.comp continuous_snd)))))) }
  have hΦ : ContDiff ℂ ω Φ := by
    refine contDiff_fst.prod (contDiff_snd.fst.prod (Θ.contDiff.comp ?_))
    exact (contDiff_snd.snd.fst.sub contDiff_const).prod (contDiff_snd.snd.snd.sub contDiff_const)
  have hΦ' : ContDiff ℂ ω Φ.symm := by
    have h3 : ContDiff ℂ ω (fun w : ℂ × ℂ × (Fin k → ℂ) => Θ.symm w.2.2) :=
      Θ.symm.contDiff.comp contDiff_snd.snd
    exact contDiff_fst.prod (contDiff_snd.fst.prod
      ((contDiff_const.add h3.fst).prod (contDiff_const.add h3.snd)))
  -- the base coordinates
  let gB : BaseModel g n → ℂ × (Fin k → ℂ) := fun w =>
    ((C.ΛB.symm w).2 e, Θ ((C.ΛB.symm w).1 - τ0,
      (fun e' : {e' : Fin C.δ // e' ≠ e} => (C.ΛB.symm w).2 e'.1) - s0))
  let gBi : ℂ × (Fin k → ℂ) → BaseModel g n := fun w =>
    C.ΛB (τ0 + (Θ.symm w.2).1, fun e' => if h : e' = e then w.1
      else s0 ⟨e', h⟩ + (Θ.symm w.2).2 ⟨e', h⟩)
  have hgB : ContDiff ℂ ω gB := by
    have hs' : ContDiff ℂ ω (fun w : BaseModel g n =>
        fun e' : {e' : Fin C.δ // e' ≠ e} => (C.ΛB.symm w).2 e'.1) :=
      contDiff_pi.2 fun e' => contDiff_pi.1 C.ΛB.symm.contDiff.snd e'.1
    exact (contDiff_pi.1 C.ΛB.symm.contDiff.snd e).prod (Θ.contDiff.comp
      ((C.ΛB.symm.contDiff.fst.sub contDiff_const).prod (hs'.sub contDiff_const)))
  have hgBi : ContDiff ℂ ω gBi := by
    have h3 : ContDiff ℂ ω (fun w : ℂ × (Fin k → ℂ) => Θ.symm w.2) :=
      Θ.symm.contDiff.comp contDiff_snd
    refine C.ΛB.contDiff.comp ((contDiff_const.add h3.fst).prod (contDiff_pi.2 fun e' => ?_))
    by_cases h : e' = e
    · simp only [dif_pos h]
      exact contDiff_fst
    · simp only [dif_neg h]
      exact contDiff_const.add (contDiff_pi.1 h3.snd ⟨e', h⟩)
  have hleft : ∀ w, gBi (gB w) = w := by
    intro w
    simp only [gB, gBi, Θ.symm_apply_apply, add_sub_cancel]
    have e1 : (fun e' => if h : e' = e then (C.ΛB.symm w).2 e
        else s0 ⟨e', h⟩ + ((fun e' : {e' : Fin C.δ // e' ≠ e} => (C.ΛB.symm w).2 e'.1) - s0)
          ⟨e', h⟩) = (C.ΛB.symm w).2 := by
      funext e'
      split_ifs with h
      · rw [h]
      · simp only [Pi.sub_apply, add_sub_cancel]
    rw [e1, Prod.mk.eta, C.ΛB.apply_symm_apply]
  have hright : ∀ w, gB (gBi w) = w := by
    intro w
    simp only [gB, gBi, C.ΛB.symm_apply_apply, dif_pos, add_sub_cancel_left]
    have e1 : (fun e' : {e' : Fin C.δ // e' ≠ e} => if h : e'.1 = e then w.1
        else s0 ⟨e'.1, h⟩ + (Θ.symm w.2).2 ⟨e'.1, h⟩) - s0 = (Θ.symm w.2).2 := by
      funext e'
      simp only [Pi.sub_apply, dif_neg e'.2, Subtype.coe_eta, add_sub_cancel_left]
    rw [e1, Prod.mk.eta, Θ.apply_symm_apply]
  let HB : BaseModel g n ≃ₜ ℂ × (Fin k → ℂ) :=
    { toFun := gB
      invFun := gBi
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hgB.continuous
      continuous_invFun := hgBi.continuous }
  have hne : Nonempty C.B := ⟨C.proj p⟩
  set a : PartialHomeomorph C.T (ℂ × ℂ × (Fin k → ℂ)) :=
    (show PartialHomeomorph C.T (ℂ × ℂ × (Fin C.m → ℂ) × ({e' : Fin C.δ // e' ≠ e} → ℂ)) from
      (C.G.b e).symm).transHomeomorph Φ with ha
  set β : PartialHomeomorph C.B (ℂ × (Fin k → ℂ)) :=
    (C.B.partialHomeomorphSubtypeCoe hne).transHomeomorph HB with hβ
  have hpt : (show C.G.T from p) ∈ (C.G.b e).target := by
    rw [hpd]
    exact (C.G.b e).map_source hd
  have hβs : β.source = univ := C.B.partialHomeomorphSubtypeCoe_source hne
  refine ⟨k, a, β, hpt, ?_, fun y _ => by rw [hβs]; exact mem_univ _, ?_, ?_, ?_, ?_, ?_⟩
  · have e1 : (C.G.b e).symm (show C.G.T from p) = d := by
      rw [hpd, (C.G.b e).left_inv hd]
    show Φ ((C.G.b e).symm (show C.G.T from p)) = 0
    rw [e1]
    show (d.1, d.2.1, Θ (d.2.2.1 - τ0, d.2.2.2 - s0)) = 0
    rw [h1, h2, ← hτ0, ← hs0, sub_self, sub_self, Prod.mk_zero_zero, map_zero]
    rfl
  · intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    have h3 : ContMDiffAt 𝓘(ℂ, TotalModel g n)
        𝓘(ℂ, ℂ × ℂ × (Fin C.m → ℂ) × ({e' : Fin C.δ // e' ≠ e} → ℂ)) ω
        (fun x : C.T => (C.G.b e).symm (show C.G.T from x)) y :=
      ContMDiffAt.comp (g := (C.G.b e).symm) (f := fun x : C.T => (show C.G.T from x)) y
        ((C.G.b_symm_hol e).contMDiffAt ((C.G.b e).open_target.mem_nhds hy)) (C.contMDiff_ofT y)
    exact ContMDiffAt.comp (g := Φ) (f := fun x : C.T => (C.G.b e).symm (show C.G.T from x)) y
      hΦ.contMDiff.contMDiffAt h3
  · intro w hw
    apply ContMDiffAt.contMDiffWithinAt
    have hw' : Φ.symm w ∈ (C.G.b e).source := hw
    have h3 : ContMDiffAt 𝓘(ℂ, ℂ × ℂ × (Fin k → ℂ))
        𝓘(ℂ, (Fin (C.m + 1) → ℂ) × (Fin C.δ → ℂ)) ω (fun w => C.G.b e (Φ.symm w)) w :=
      ContMDiffAt.comp (g := C.G.b e) (f := Φ.symm) w
        ((C.G.b_hol e).contMDiffAt ((C.G.b e).open_source.mem_nhds hw'))
        hΦ'.contMDiff.contMDiffAt
    exact ContMDiffAt.comp (g := fun x : C.G.T => (show C.T from x))
      (f := fun w => C.G.b e (Φ.symm w)) w (C.contMDiff_toT _) h3
  · exact (hgB.contMDiff.comp contMDiff_subtype_val).contMDiffOn
  · intro w hw
    apply ContMDiffAt.contMDiffWithinAt
    refine C.contMDiffAt_base ?_
    refine hgBi.contMDiff.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [β.open_target.mem_nhds hw] with u hu
    have h3 : β (β.symm u) = u := β.right_inv hu
    change gB (β.symm u).1 = u at h3
    show (β.symm u).1 = gBi u
    rw [← hleft (β.symm u).1, h3]
  · intro y hy
    have hs := (C.G.b e).map_target (show (show C.G.T from y) ∈ (C.G.b e).target from hy)
    have hpr := C.G.proj_b e _ hs
    rw [(C.G.b e).right_inv (show (show C.G.T from y) ∈ (C.G.b e).target from hy)] at hpr
    set d' := (C.G.b e).symm (show C.G.T from y) with hd'
    have hv : C.ΛB.symm (C.proj y).1 =
        (d'.2.2.1, Function.extend Subtype.val d'.2.2.2 (fun _ => d'.1 * d'.2.1)) := by
      show C.ΛB.symm (C.ΛB (C.G.proj (show C.G.T from y))) = _
      rw [C.ΛB.symm_apply_apply, hpr]
    show gB (C.proj y).1 = (d'.1 * d'.2.1, Θ (d'.2.2.1 - τ0, d'.2.2.2 - s0))
    simp only [gB, hv, C.update_norm]
    have e1 : (fun e' : {e' : Fin C.δ // e' ≠ e} =>
        Function.extend Subtype.val d'.2.2.2 (fun _ => d'.1 * d'.2.1) e'.1) = d'.2.2.2 := by
      funext e'
      exact Subtype.val_injective.extend_apply _ _ e'
    rw [e1]

/-! ### The fibres -/

/-- The chosen normalization of the fibre over `v`. -/
def Q (v : C.B) : Nrm C.S C.br C.ρ (C.t v) (C.σ v) :=
  Classical.choice (exists_nrm C.S C.br C.ρ C.H (C.t v) (C.σ v) (C.hσ v))

/-- The normalization map of the fibre over `v`. -/
def ν (v : C.B) (y : (C.Q v).Y) : C.T := show C.G.T from (C.Q v).nu C.G y

lemma proj_ν (v : C.B) (y : (C.Q v).Y) : C.proj (C.ν v y) = v := by
  rw [C.proj_eq_iff]
  exact (C.Q v).proj_nu C.H C.G (C.hσ v) y

lemma hol_ν (v : C.B) : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (C.ν v) :=
  C.contMDiff_toT.comp ((C.Q v).nu_hol C.H C.G (C.hσ v))

lemma ν_surj (v : C.B) {p : C.T} (hp : C.proj p = v) : ∃ y, C.ν v y = p :=
  (C.Q v).nu_surj C.H C.G (C.hσ v) ((C.proj_eq_iff p v).1 hp)

instance (v : C.B) : Nonempty (C.Q v).Y := by
  obtain ⟨x⟩ := C.ne
  by_cases hx : (show Fib C.S (C.t v) from x) ∈ (C.Q v).f.source
  · exact ⟨(C.Q v).f (show Fib C.S (C.t v) from x)⟩
  · rw [(C.Q v).f_source, not_mem_compl_iff] at hx
    obtain ⟨k, -⟩ := mem_iUnion.1 hx
    exact ⟨(C.Q v).h k.1 (((3 * C.ρ / 4 : ℝ) : ℂ))⟩

/-- The normalizing surface of the fibre over `v`. -/
def surf (v : C.B) : NormalizingSurface where
  carrier := (C.Q v).Y
  nonempty := inferInstance
  smooth := isManifold_real ℂ (C.Q v).Y

/-- The normalization map into the fibre. -/
def νfib (v : C.B) (y : (C.Q v).Y) : C.F.fibre v := ⟨C.ν v y, C.proj_ν v y⟩

lemma νfib_continuous (v : C.B) : Continuous (C.νfib v) :=
  (C.hol_ν v).continuous.subtype_mk _

lemma νfib_surj (v : C.B) : Function.Surjective (C.νfib v) := by
  rintro ⟨p, hp⟩
  obtain ⟨y, hy⟩ := C.ν_surj v hp
  exact ⟨y, Subtype.ext hy⟩

lemma ν_eq (v : C.B) {y y' : (C.Q v).Y} (h : C.ν v y = C.ν v y') :
    y = y' ∨ ∃ (e : Fin C.δ) (β : Bool), C.σ v e = 0 ∧
      y = (C.Q v).f (show Fib C.S (C.t v) from C.br (e, β)) ∧
      y' = (C.Q v).f (show Fib C.S (C.t v) from C.br (e, !β)) :=
  (C.Q v).nu_eq C.H C.G (C.hσ v) h

lemma ν_br (v : C.B) {e : Fin C.δ} (he : C.σ v e = 0) (β : Bool) :
    C.ν v ((C.Q v).f (show Fib C.S (C.t v) from C.br (e, β))) =
      (show C.T from C.G.b e (0, 0, (C.t v).1, fun e' => C.σ v e'.1)) :=
  (C.Q v).nu_br C.H C.G he β

lemma br_mem_Z (v : C.B) {e : Fin C.δ} (he : C.σ v e = 0) (β : Bool) :
    C.ν v ((C.Q v).f (show Fib C.S (C.t v) from C.br (e, β))) ∈ C.Z := by
  rw [C.ν_br v he]
  refine ⟨e, _, ?_, rfl, rfl, rfl⟩
  have h := Nrm.b_mem0 (t := C.t v) C.H C.G (C.hσ v) he true (z := 0)
    (by rw [norm_zero]; exact C.H.pos)
  have e0 : neckPt e true (C.t v).1 0 (C.σ v) = (0, 0, (C.t v).1, fun e' => C.σ v e'.1) := by
    simp [neckPt, plumbTotalFwd]
  rwa [e0] at h

lemma br_ne (v : C.B) {e : Fin C.δ} (he : C.σ v e = 0) (β : Bool) :
    (C.Q v).f (show Fib C.S (C.t v) from C.br (e, β)) ≠
      (C.Q v).f (show Fib C.S (C.t v) from C.br (e, !β)) := by
  intro h
  have h1 := (C.Q v).f.injOn ((C.Q v).br_source C.H he β) ((C.Q v).br_source C.H he (!β)) h
  have h2 := C.br_inj (show C.br (e, β) = C.br (e, !β) from h1)
  cases β <;> simp at h2

/-- The normalization map has a local holomorphic retraction. -/
lemma retraction (v : C.B) (z : (C.Q v).Y) : ∃ r : C.T → (C.Q v).Y,
    ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω r (C.ν v z) ∧ ∀ᶠ y in 𝓝 z, r (C.ν v y) = y := by
  rcases (C.Q v).cases C.H z with ⟨x, hx, rfl, h0⟩ | ⟨k, x, hk, hx, rfl⟩ | ⟨e, w, hw1, hw2, rfl⟩
  · refine ⟨fun p => (C.Q v).f (C.S.retr (C.t v) (show Fib C.S (C.t v) from x)
      (C.G.a.symm (show C.G.T from p)).1), ?_, ?_⟩
    · have hm : ((show Tot C.S from ((C.t v), x)), C.σ v) ∈ C.G.a.source := (C.Q v).a_mem C.G (C.hσ v) hx h0
      have hν : C.ν v ((C.Q v).f (show Fib C.S (C.t v) from x)) =
          (show C.T from C.G.a ((show Tot C.S from ((C.t v), x)), C.σ v)) :=
        (C.Q v).nu_out C.H C.G (C.hσ v) hx h0
      have hpt : (show C.G.T from C.ν v ((C.Q v).f (show Fib C.S (C.t v) from x))) ∈ C.G.a.target := by
        rw [hν]
        exact C.G.a.map_source hm
      have hinv : C.G.a.symm (show C.G.T from C.ν v ((C.Q v).f (show Fib C.S (C.t v) from x))) =
          ((show Tot C.S from ((C.t v), x)), C.σ v) := by
        rw [hν]
        exact C.G.a.left_inv hm
      have h1 : ContMDiffAt 𝓘(ℂ, TotalModel g n)
          (𝓘(ℂ, Fin (C.m + 1) → ℂ).prod 𝓘(ℂ, Fin C.δ → ℂ)) ω
          (fun p : C.T => C.G.a.symm (show C.G.T from p)) (C.ν v ((C.Q v).f (show Fib C.S (C.t v) from x))) :=
        ContMDiffAt.comp (g := C.G.a.symm) (f := fun p : C.T => (show C.G.T from p)) _
          (C.G.a_symm_hol.contMDiffAt (C.G.a.open_target.mem_nhds hpt)) (C.contMDiff_ofT _)
      have h2 := h1.fst
      have h3 : ContMDiffAt 𝓘(ℂ, Fin (C.m + 1) → ℂ) 𝓘(ℂ, ℂ) ω
          (C.S.retr (C.t v) (show Fib C.S (C.t v) from x))
          (C.G.a.symm (show C.G.T from C.ν v ((C.Q v).f (show Fib C.S (C.t v) from x)))).1 := by
        rw [hinv]
        exact C.S.contMDiffAt_retr (𝕜 := ℂ) (n := ω) (C.t v) x
      have h4 := ContMDiffAt.comp (M' := Tot C.S) (M'' := Fib C.S (C.t v))
        (g := C.S.retr (C.t v) (show Fib C.S (C.t v) from x))
        (f := fun p : C.T => (C.G.a.symm (show C.G.T from p)).1) _ h3 h2
      have h5 : C.S.retr (C.t v) (show Fib C.S (C.t v) from x)
          (C.G.a.symm (show C.G.T from C.ν v ((C.Q v).f (show Fib C.S (C.t v) from x)))).1 = x := by
        rw [hinv]
        exact C.S.retr_nu (C.t v) x (C.S.mem_psi_idx _ _)
      have h6 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (C.Q v).f (C.S.retr (C.t v) (show Fib C.S (C.t v) from x)
          (C.G.a.symm (show C.G.T from C.ν v ((C.Q v).f (show Fib C.S (C.t v) from x)))).1) := by
        rw [h5]
        exact (C.Q v).f_hol.contMDiffAt ((C.Q v).f.open_source.mem_nhds hx)
      exact ContMDiffAt.comp (M' := Fib C.S (C.t v)) (M'' := (C.Q v).Y) (g := (C.Q v).f)
        (f := fun p : C.T => C.S.retr (C.t v) (show Fib C.S (C.t v) from x)
          (C.G.a.symm (show C.G.T from p)).1) _ h6 h4
    · have hy := (C.Q v).f.map_source hx
      have hxs : (C.Q v).f.symm ((C.Q v).f (show Fib C.S (C.t v) from x)) = x := (C.Q v).f.left_inv hx
      have hc : ContinuousAt (fun y => (show A.val.curve.N from (C.Q v).f.symm y))
          ((C.Q v).f (show Fib C.S (C.t v) from x)) := (C.Q v).f.continuousAt_symm hy
      have hcl : IsClosed (⋃ k ∈ {k : Fin C.δ × Bool | C.σ v k.1 = 0},
          half C.S C.br C.ρ k) := by
        refine (Set.toFinite _).isClosed_biUnion fun k _ => ?_
        exact ((isCompact_closedBall _ _).image_of_continuousOn
          ((nodeChart C.S (C.br k)).continuousOn_symm.mono fun z hz =>
            C.H.symm_mem k (le_trans (mem_closedBall_zero_iff.1 hz)
              (half_le_self C.H.pos.le)))).isClosed
      have hmem : (show A.val.curve.N from (C.Q v).f.symm ((C.Q v).f (show Fib C.S (C.t v) from x))) ∈
          (⋃ k ∈ {k : Fin C.δ × Bool | C.σ v k.1 = 0}, half C.S C.br C.ρ k)ᶜ ∩
            (chartAt ℂ x).source ∩ (C.S.psi (C.t v) (C.S.idx x)).source := by
        rw [hxs]
        refine ⟨⟨fun h => ?_, mem_chart_source ℂ x⟩, C.S.mem_psi_idx _ _⟩
        obtain ⟨k, hk, h⟩ := mem_iUnion₂.1 h
        exact h0 k hk h
      have ho : IsOpen ((⋃ k ∈ {k : Fin C.δ × Bool | C.σ v k.1 = 0}, half C.S C.br C.ρ k)ᶜ ∩
          (chartAt ℂ x).source ∩ (C.S.psi (C.t v) (C.S.idx x)).source) :=
        (hcl.isOpen_compl.inter (chartAt ℂ x).open_source).inter (C.S.psi (C.t v) _).open_source
      filter_upwards [(C.Q v).f.open_target.mem_nhds hy, hc.preimage_mem_nhds (ho.mem_nhds hmem)]
        with y h1 h2
      have h := (C.Q v).nu_out C.H C.G (C.hσ v) (x := show A.val.curve.N from (C.Q v).f.symm y)
        ((C.Q v).f.map_target h1) (fun k hk h => h2.1.1 (mem_iUnion₂.2 ⟨k, hk, h⟩))
      rw [show (C.Q v).f (show Fib C.S (C.t v) from (show A.val.curve.N from (C.Q v).f.symm y)) = y from
        (C.Q v).f.right_inv h1] at h
      show (C.Q v).f (C.S.retr (C.t v) x (C.G.a.symm ((C.Q v).nu C.G y)).1) = y
      rw [h, C.G.a.left_inv ((C.Q v).a_mem C.G (C.hσ v) ((C.Q v).f.map_target h1)
        (fun k hk h' => h2.1.1 (mem_iUnion₂.2 ⟨k, hk, h'⟩)))]
      have h7 : C.S.retr (C.t v) x (show Tot C.S from ((C.t v), (show A.val.curve.N from (C.Q v).f.symm y))) =
          (show A.val.curve.N from (C.Q v).f.symm y) := C.S.retr_nu (C.t v) x h2.2
      rw [h7]
      exact (C.Q v).f.right_inv h1
  · have hs := (C.Q v).mem_source_disc C.H hk hx
    have hy := (C.Q v).f.map_source hs
    have hxs : (C.Q v).f.symm ((C.Q v).f (show Fib C.S (C.t v) from x)) = x := (C.Q v).f.left_inv hs
    have hm := Nrm.b_mem0 (t := (C.t v)) C.H C.G (C.hσ v) hk k.2 hx.2
    have hν : C.ν v ((C.Q v).f (show Fib C.S (C.t v) from x)) =
        (show C.T from C.G.b k.1 (neckPt k.1 k.2 (C.t v).1 (nodeChart C.S (C.br k) x) (C.σ v))) :=
      (C.Q v).nu_disc C.G C.H hk hx
    have hpt : (show C.G.T from C.ν v ((C.Q v).f (show Fib C.S (C.t v) from x))) ∈ (C.G.b k.1).target := by
      rw [hν]
      exact (C.G.b k.1).map_source hm
    have hinv : (C.G.b k.1).symm (show C.G.T from C.ν v ((C.Q v).f (show Fib C.S (C.t v) from x))) =
        neckPt k.1 k.2 (C.t v).1 (nodeChart C.S (C.br k) x) (C.σ v) := by
      rw [hν]
      exact (C.G.b k.1).left_inv hm
    refine ⟨fun p => (C.Q v).f (show Fib C.S (C.t v) from (nodeChart C.S (C.br k)).symm
      (plumbTotalZ k.2 ((C.G.b k.1).symm (show C.G.T from p)))), ?_, ?_⟩
    · have h1 : ContMDiffAt 𝓘(ℂ, TotalModel g n)
          𝓘(ℂ, ℂ × ℂ × (Fin C.m → ℂ) × ({e' : Fin C.δ // e' ≠ k.1} → ℂ)) ω
          (fun p : C.T => (C.G.b k.1).symm (show C.G.T from p))
          (C.ν v ((C.Q v).f (show Fib C.S (C.t v) from x))) :=
        ContMDiffAt.comp (g := (C.G.b k.1).symm) (f := fun p : C.T => (show C.G.T from p)) _
          ((C.G.b_symm_hol k.1).contMDiffAt ((C.G.b k.1).open_target.mem_nhds hpt))
          (C.contMDiff_ofT _)
      have hZ : ContDiff ℂ ω (fun d : plumbTotalNeckModel C.m k.1 => plumbTotalZ k.2 d) := by
        unfold plumbTotalZ
        cases k.2
        · exact contDiff_snd.fst
        · exact contDiff_fst
      have h2 := hZ.contMDiff.contMDiffAt.comp _ h1
      have h3 : plumbTotalZ k.2 ((C.G.b k.1).symm
          (show C.G.T from C.ν v ((C.Q v).f (show Fib C.S (C.t v) from x)))) =
          nodeChart C.S (C.br k) x := by
        rw [hinv]
        exact plumbTotalZ_fwd _ _ _ _ _
      have h4 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (M' := Fib C.S (C.t v)) (nodeChart C.S (C.br k)).symm
          (plumbTotalZ k.2 ((C.G.b k.1).symm
            (show C.G.T from C.ν v ((C.Q v).f (show Fib C.S (C.t v) from x))))) := by
        rw [h3]
        exact (nodeChart_symm_hol C.S (C.t v) (C.br k)).contMDiffAt
          ((nodeChart C.S (C.br k)).open_target.mem_nhds
            ((nodeChart C.S (C.br k)).map_source hx.1))
      have h5 := ContMDiffAt.comp (M' := ℂ) (M'' := Fib C.S (C.t v)) (g := (nodeChart C.S (C.br k)).symm)
        (f := fun p : C.T => plumbTotalZ k.2 ((C.G.b k.1).symm (show C.G.T from p))) _ h4 h2
      have h6 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (C.Q v).f ((nodeChart C.S (C.br k)).symm
          (plumbTotalZ k.2 ((C.G.b k.1).symm
            (show C.G.T from C.ν v ((C.Q v).f (show Fib C.S (C.t v) from x)))))) := by
        rw [h3, (nodeChart C.S (C.br k)).left_inv hx.1]
        exact (C.Q v).f_hol.contMDiffAt ((C.Q v).f.open_source.mem_nhds hs)
      exact ContMDiffAt.comp (M' := Fib C.S (C.t v)) (M'' := (C.Q v).Y) (g := (C.Q v).f)
        (f := fun p : C.T => (show Fib C.S (C.t v) from (nodeChart C.S (C.br k)).symm
          (plumbTotalZ k.2 ((C.G.b k.1).symm (show C.G.T from p))))) _ h6 h5
    · have hc : ContinuousAt (fun y => (show A.val.curve.N from (C.Q v).f.symm y))
          ((C.Q v).f (show Fib C.S (C.t v) from x)) := (C.Q v).f.continuousAt_symm hy
      have hmem : (show A.val.curve.N from (C.Q v).f.symm ((C.Q v).f (show Fib C.S (C.t v) from x))) ∈
          disc C.S C.br C.ρ k := by
        rw [hxs]
        exact hx
      filter_upwards [(C.Q v).f.open_target.mem_nhds hy, hc.preimage_mem_nhds
        ((disc_open C.S C.br C.ρ k).mem_nhds hmem)] with y h1 h2
      have h := (C.Q v).nu_disc C.G C.H hk h2
      rw [show (C.Q v).f (show Fib C.S (C.t v) from (show A.val.curve.N from (C.Q v).f.symm y)) = y from
        (C.Q v).f.right_inv h1] at h
      show (C.Q v).f ((nodeChart C.S (C.br k)).symm
        (plumbTotalZ k.2 ((C.G.b k.1).symm ((C.Q v).nu C.G y)))) = y
      rw [h, (C.G.b k.1).left_inv (Nrm.b_mem0 (t := (C.t v)) C.H C.G (C.hσ v) hk k.2 h2.2)]
      have h3 : plumbTotalZ k.2 (neckPt k.1 k.2 (C.t v).1
          (nodeChart C.S (C.br k) (show A.val.curve.N from (C.Q v).f.symm y)) (C.σ v)) =
          nodeChart C.S (C.br k) (show A.val.curve.N from (C.Q v).f.symm y) := plumbTotalZ_fwd _ _ _ _ _
      rw [h3, (nodeChart C.S (C.br k)).left_inv h2.1]
      exact (C.Q v).f.right_inv h1
  · have hws := (C.Q v).h_mem e hw1 hw2
    have hy := ((C.Q v).h e).map_source hws
    obtain ⟨hw0, hw3⟩ := Nrm.flip_lt C.H e hw1
    have hm := Nrm.b_mem (t := (C.t v)) C.H C.G (C.hσ v) e.1 true hw2 hw3
    have hν : C.ν v ((C.Q v).h e w) = (show C.T from C.G.b e.1 (neckPt e.1 true (C.t v).1 w (C.σ v))) :=
      (C.Q v).nu_neck C.H C.G (C.hσ v) e hw1 hw2
    have hpt : (show C.G.T from C.ν v ((C.Q v).h e w)) ∈ (C.G.b e.1).target := by
      rw [hν]
      exact (C.G.b e.1).map_source hm
    have hinv : (C.G.b e.1).symm (show C.G.T from C.ν v ((C.Q v).h e w)) =
        neckPt e.1 true (C.t v).1 w (C.σ v) := by
      rw [hν]
      exact (C.G.b e.1).left_inv hm
    refine ⟨fun p => (C.Q v).h e ((C.G.b e.1).symm (show C.G.T from p)).1, ?_, ?_⟩
    · have h1 : ContMDiffAt 𝓘(ℂ, TotalModel g n)
          𝓘(ℂ, ℂ × ℂ × (Fin C.m → ℂ) × ({e' : Fin C.δ // e' ≠ e.1} → ℂ)) ω
          (fun p : C.T => (C.G.b e.1).symm (show C.G.T from p)) (C.ν v ((C.Q v).h e w)) :=
        ContMDiffAt.comp (g := (C.G.b e.1).symm) (f := fun p : C.T => (show C.G.T from p)) _
          ((C.G.b_symm_hol e.1).contMDiffAt ((C.G.b e.1).open_target.mem_nhds hpt))
          (C.contMDiff_ofT _)
      have h2 := (contDiff_fst (𝕜 := ℂ) (E := ℂ)
        (F := ℂ × (Fin C.m → ℂ) × ({e' : Fin C.δ // e' ≠ e.1} → ℂ))
        (n := ω)).contMDiff.contMDiffAt.comp _ h1
      have h3 : ((C.G.b e.1).symm (show C.G.T from C.ν v ((C.Q v).h e w))).1 = w := by
        rw [hinv]
        rfl
      have h4 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ((C.Q v).h e)
          ((C.G.b e.1).symm (show C.G.T from C.ν v ((C.Q v).h e w))).1 := by
        rw [h3]
        exact ((C.Q v).h_hol e).contMDiffAt (((C.Q v).h e).open_source.mem_nhds hws)
      exact ContMDiffAt.comp (M' := ℂ) (M'' := (C.Q v).Y) (g := (C.Q v).h e)
        (f := fun p : C.T => ((C.G.b e.1).symm (show C.G.T from p)).1) _ h4 h2
    · filter_upwards [((C.Q v).h e).open_target.mem_nhds hy] with y h1
      have hs := ((C.Q v).h e).map_target h1
      rw [(C.Q v).h_source] at hs
      have h := (C.Q v).nu_neck C.H C.G (C.hσ v) e hs.1 hs.2
      rw [((C.Q v).h e).right_inv h1] at h
      obtain ⟨_, h5⟩ := Nrm.flip_lt C.H e hs.1
      show (C.Q v).h e ((C.G.b e.1).symm ((C.Q v).nu C.G y)).1 = y
      rw [h, (C.G.b e.1).left_inv (Nrm.b_mem (t := (C.t v)) C.H C.G (C.hσ v) e.1 true hs.2 h5)]
      exact ((C.Q v).h e).right_inv h1

lemma immersion (v : C.B) (z : (C.Q v).Y) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) (C.ν v) z) := by
  obtain ⟨r, hr, he⟩ := C.retraction v z
  have hν : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) (C.ν v) z :=
    (contMDiff_real (C.hol_ν v) z).mdifferentiableAt (by simp)
  have hrd : MDifferentiableAt 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, ℂ) r (C.ν v z) :=
    (contMDiffAt_real hr).mdifferentiableAt (by simp)
  have h := mfderiv_comp z hrd hν
  have e : r ∘ C.ν v =ᶠ[𝓝 z] id := he
  rw [e.mfderiv_eq, mfderiv_id] at h
  intro a b hab
  have ha := DFunLike.congr_fun h a
  have hb := DFunLike.congr_fun h b
  exact ha.trans ((congrArg (mfderiv 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, ℂ) r (C.ν v z)) hab).trans
    hb.symm)

lemma vertical_ν (v : C.B) (z : (C.Q v).Y)
    (u : TangentSpace 𝓘(ℝ, ℂ) z) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) (C.ν v) z u ∈
      C.F.vertical 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) (C.ν v z) := by
  refine LinearMap.mem_ker.2 ?_
  have hν : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) (C.ν v) z :=
    (contMDiff_real (C.hol_ν v) z).mdifferentiableAt (by simp)
  have h := mfderiv_comp z (C.mdiff_proj (C.ν v z)) hν
  have e : C.proj ∘ C.ν v = fun _ => v := funext (C.proj_ν v)
  rw [e, mfderiv_const] at h
  exact (DFunLike.congr_fun h u).symm

lemma spans (v : C.B) (z : (C.Q v).Y) (hz : C.ν v z ∈ C.sm) (u : TotalModel g n)
    (hu : (show TangentSpace 𝓘(ℝ, TotalModel g n) (C.ν v z) from u) ∈
      C.F.vertical 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) (C.ν v z)) :
    ∃ w : ℂ, (show TotalModel g n from
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) (C.ν v) z w) = u := by
  set D : TotalModel g n →L[ℝ] BaseModel g n :=
    mfderiv 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, BaseModel g n) C.proj (C.ν v z) with hD
  set E : ℂ →L[ℝ] TotalModel g n :=
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) (C.ν v) z with hE
  have hsurj : Function.Surjective D := hz
  have hinj : Function.Injective E := C.immersion v z
  have hle : LinearMap.range E.toLinearMap ≤ LinearMap.ker D.toLinearMap := by
    rintro _ ⟨w, rfl⟩
    exact C.vertical_ν v z w
  have h1 : Module.finrank ℝ (LinearMap.range E.toLinearMap) = 2 := by
    rw [LinearMap.finrank_range_of_inj (f := E.toLinearMap) hinj]
    exact Complex.finrank_real_complex
  have h2 : Module.finrank ℝ (LinearMap.ker D.toLinearMap) = 2 := by
    have h := D.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (show Function.Surjective D.toLinearMap from hsurj),
      finrank_top] at h
    have e1 : Module.finrank ℝ (TotalModel g n) = 2 * (3 * g + n - 3 + 1) := by
      rw [← Module.finrank_mul_finrank ℝ ℂ (TotalModel g n), Complex.finrank_real_complex,
        Module.finrank_fin_fun]
    have e2 : Module.finrank ℝ (BaseModel g n) = 2 * (3 * g + n - 3) := by
      rw [← Module.finrank_mul_finrank ℝ ℂ (BaseModel g n), Complex.finrank_real_complex,
        Module.finrank_fin_fun]
    omega
  have heq := Submodule.eq_of_le_of_finrank_eq hle (h1.trans h2.symm)
  have hmem : u ∈ LinearMap.range E.toLinearMap := by
    rw [heq]
    exact hu
  exact hmem

/-- The fibre as a normalized nodal curve. -/
def fnorm (v : C.B) : FibreNormalization C.F 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) v where
  surface := C.surf v
  ν := C.νfib v
  continuous := C.νfib_continuous v
  onto := C.νfib_surj v
  unique_lift z w hz h := by
    have h' : C.ν v z = C.ν v w := congrArg Subtype.val h
    rcases C.ν_eq v h' with h1 | ⟨e, β, he, rfl, -⟩
    · exact h1
    · exact absurd (C.br_mem_Z v he β) ((C.sm_iff _).1 hz)
  two_lifts p hp := by
    have hz : p.val ∈ C.Z := by
      by_contra h
      exact hp ((C.sm_iff _).2 h)
    obtain ⟨e, d, hd, h1, h2, hpd⟩ := hz
    have hpr := (C.proj_eq_iff p.val v).1 p.2
    rw [hpd, C.G.proj_b e d hd, Prod.mk.injEq] at hpr
    have he : C.σ v e = 0 := by
      rw [← hpr.2, C.update_norm, h1, zero_mul]
    have hd0 : d = (0, 0, (C.t v).1, fun e' => C.σ v e'.1) := by
      obtain ⟨x, y, τ, s'⟩ := d
      change x = 0 at h1
      change y = 0 at h2
      have h3 : τ = (C.t v).1 := hpr.1
      have h4 : s' = fun e' => C.σ v e'.1 := by
        funext e'
        rw [← hpr.2]
        exact (Subtype.val_injective.extend_apply _ _ e').symm
      rw [h1, h2, h3, h4]
    have hp0 : ∀ β : Bool,
        C.ν v ((C.Q v).f (show Fib C.S (C.t v) from C.br (e, β))) = p.val := by
      intro β
      rw [C.ν_br v he, ← hd0]
      exact hpd.symm
    refine ⟨(C.Q v).f (show Fib C.S (C.t v) from C.br (e, true)),
      (C.Q v).f (show Fib C.S (C.t v) from C.br (e, false)), C.br_ne v he true, fun q => ?_⟩
    constructor
    · intro hq
      have hq' : C.ν v q = C.ν v ((C.Q v).f (show Fib C.S (C.t v) from C.br (e, true))) := by
        rw [hp0]
        exact congrArg Subtype.val hq
      rcases C.ν_eq v hq' with h | ⟨e', β', he', h5, h6⟩
      · exact Or.inl h
      · have h7 := (C.Q v).f.injOn ((C.Q v).br_source C.H he true)
          ((C.Q v).br_source C.H he' (!β')) h6
        have h8 := C.br_inj (show C.br (e, true) = C.br (e', !β') from h7)
        rw [Prod.mk.injEq] at h8
        obtain ⟨h9, h10⟩ := h8
        subst h9
        cases β'
        · exact Or.inr h5
        · simp at h10
    · rintro (rfl | rfl)
      · exact Subtype.ext (hp0 true)
      · exact Subtype.ext (hp0 false)
  smooth := contMDiff_real (C.hol_ν v)
  vertical z u := C.vertical_ν v z u
  immersion z := C.immersion v z
  spans z hz u hu := C.spans v z hz u hu

/-! ### Geometry -/

lemma I_vertical (c : C.T) (u : TotalModel g n)
    (hu : (show TangentSpace 𝓘(ℝ, TotalModel g n) c from u) ∈
      C.F.vertical 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) c) :
    (show TangentSpace 𝓘(ℝ, TotalModel g n) c from Complex.I • u) ∈
      C.F.vertical 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) c := by
  have h : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) C.proj c :=
    (C.hol_proj c).mdifferentiableAt le_top
  refine LinearMap.mem_ker.2 ?_
  have hu' := LinearMap.mem_ker.1 hu
  change (show BaseModel g n from
    mfderiv 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, BaseModel g n) C.proj c u) = 0 at hu'
  show (show BaseModel g n from
    mfderiv 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, BaseModel g n) C.proj c (Complex.I • u)) = 0
  rw [mfderiv_real h] at hu' ⊢
  have e := (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) C.proj c).map_smul Complex.I u
  refine e.trans ?_
  show Complex.I • (show BaseModel g n from
    mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) C.proj c u) = 0
  rw [hu', smul_zero]

/-- Multiplication by `i` on the vertical spaces. -/
def jmap (c : C.T) :
    C.F.vertical 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) c →ₗ[ℝ]
      C.F.vertical 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) c where
  toFun u := ⟨show TotalModel g n from Complex.I • (show TotalModel g n from u.1),
    C.I_vertical c u.1 u.2⟩
  map_add' u w := Subtype.ext (smul_add Complex.I (show TotalModel g n from u.1) w.1)
  map_smul' r u := Subtype.ext (smul_comm Complex.I r (show TotalModel g n from u.1))

lemma contMDiffOn_real' {E E' M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace M'] [ChartedSpace E' M'] {f : M → M'} {s : Set M} (hs : IsOpen s)
    (h : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E') ω f s) : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f s :=
  fun _ hx => (contMDiffAt_real (h.contMDiffAt (hs.mem_nhds hx))).contMDiffWithinAt

/-- The differential geometry of the family. -/
def geom : NodalGeometry C.F 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) where
  base := inferInstanceAs (IsManifold 𝓘(ℝ, BaseModel g n) ∞ C.B)
  total := inferInstanceAs (IsManifold 𝓘(ℝ, TotalModel g n) ∞ C.T)
  base_finite := inferInstance
  total_finite := inferInstance
  base_hausdorff := inferInstanceAs (T2Space C.B)
  total_hausdorff := inferInstanceAs (T2Space C.T)
  projection := contMDiff_real C.hol_proj
  sections i := contMDiff_real (C.hol_sect (C.q_O i) (C.q_half i))
  marked_smooth i v := C.sm_a (C.sect_mem (C.q_half i) v)
  open_smooth := C.open_sm
  nodes c h := by
    have hz : c ∈ C.Z := by
      by_contra hc
      exact h ((C.sm_iff _).2 hc)
    obtain ⟨k, a, β, h1, h2, h3, h4, h5, h6, h7, h8⟩ := C.node_chart hz
    exact ⟨k, a, β, h1, h2, h3, contMDiffOn_real' a.open_source h4,
      contMDiffOn_real' a.open_target h5, contMDiffOn_real' β.open_source h6,
      contMDiffOn_real' β.open_target h7, h8⟩
  norm := C.fnorm
  j c _ := C.jmap c
  sq c _ u := Subtype.ext (by
    show Complex.I • (Complex.I • (show TotalModel g n from u.1)) =
      -(show TotalModel g n from u.1)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul])
  smooth_j := ⟨jbundle (E := TotalModel g n) (M := C.T), contMDiff_jbundle.contMDiffOn,
    fun _ _ _ => rfl⟩
  compatible v z _ u := Subtype.ext (by
    have h : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) (C.ν v) z :=
      (C.hol_ν v z).mdifferentiableAt le_top
    show Complex.I • (show TotalModel g n from
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) (C.ν v) z u) =
      (show TotalModel g n from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) (C.ν v) z
        (Complex.I * (show ℂ from u)))
    rw [mfderiv_real h, mfderiv_real h]
    exact ((mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) (C.ν v) z).map_smul Complex.I
      (show ℂ from u)).symm)

/-! ### The fibres as stable curves -/

lemma paired_br {a b : A.val.curve.N} (h : A.val.curve.Paired a b) :
    ∃ (e : Fin C.δ) (β : Bool), a = C.br (e, β) ∧ b = C.br (e, !β) := by
  obtain ⟨⟨e, β⟩, rfl⟩ := C.branch a ⟨b, h.1, h.2⟩
  refine ⟨e, β, rfl, ?_⟩
  have h1 : A.val.curve.ν (C.br (e, β)) = A.val.curve.ν (C.br (e, !β)) := by
    rw [C.br_ν, C.br_ν]
  have hne : C.br (e, β) ≠ C.br (e, !β) := by
    intro h'
    have := C.br_inj h'
    cases β <;> simp at this
  exact h.unique ⟨hne, h1⟩

lemma conn (W : Set A.val.curve.N) (hW : IsClopen W)
    (hsat : ∀ e, C.br (e, true) ∈ W ↔ C.br (e, false) ∈ W) : W = ∅ ∨ W = univ := by
  have hpre : A.val.curve.ν ⁻¹' (A.val.curve.ν '' W) = W := by
    refine Subset.antisymm (fun a ha => ?_) (subset_preimage_image _ _)
    obtain ⟨b, hb, hab⟩ := ha
    by_cases h : a = b
    · exact h ▸ hb
    obtain ⟨e, β, h1, h2⟩ := C.paired_br (a := a) (b := b) ⟨h, hab.symm⟩
    rw [h1]
    rw [h2] at hb
    cases β
    · exact (hsat e).1 hb
    · exact (hsat e).2 hb
  haveI := A.val.curve.connected
  have hcl : IsClopen (A.val.curve.ν '' W) := by
    constructor
    · rw [← A.val.curve.isQuotientMap.isClosed_preimage, hpre]
      exact hW.isClosed
    · rw [← A.val.curve.isQuotientMap.isOpen_preimage, hpre]
      exact hW.isOpen
  by_cases h : (A.val.curve.ν '' W).Nonempty
  · have h1 : univ ⊆ A.val.curve.ν '' W :=
      isPreconnected_univ.subset_isClopen hcl (by rwa [univ_inter])
    refine Or.inr (eq_univ_of_forall fun x => ?_)
    rw [← hpre]
    exact h1 (mem_univ _)
  · refine Or.inl (eq_empty_of_forall_not_mem fun x hx => h ⟨_, mem_image_of_mem _ hx⟩)

lemma fibre_connected (v : C.B) : ConnectedSpace (C.F.fibre v) := by
  haveI := C.ne
  have h : ConnectedSpace (Nrm.fib C.G (C.t v) (C.σ v)) :=
    (C.Q v).fib_connected C.H C.G (C.hσ v) C.conn
  have e : (show Set C.T from Nrm.fib C.G (C.t v) (C.σ v)) = C.F.fibre v := by
    ext x
    exact (C.proj_eq_iff x v).symm
  have h' : ConnectedSpace (show Set C.T from Nrm.fib C.G (C.t v) (C.σ v)) := h
  exact (Homeomorph.setCongr e).surjective.connectedSpace (Homeomorph.setCongr e).continuous

/-- The fibre as a nodal curve. -/
def curve (v : C.B) : NodalCurve where
  N := (C.Q v).Y
  C := C.F.fibre v
  ν := C.νfib v
  isQuotientMap := (C.νfib_continuous v).isClosedMap.isQuotientMap (C.νfib_continuous v)
    (C.νfib_surj v)
  fibre_le_two a b c hab hac := by
    have h1 : C.ν v a = C.ν v b := congrArg Subtype.val hab
    have h2 : C.ν v a = C.ν v c := congrArg Subtype.val hac
    rcases C.ν_eq v h1 with h | ⟨e, β, he, ha, hb⟩
    · exact Or.inl h
    rcases C.ν_eq v h2 with h' | ⟨e', β', he', ha', hc⟩
    · exact Or.inr (Or.inl h')
    refine Or.inr (Or.inr ?_)
    have h3 := (C.Q v).f.injOn ((C.Q v).br_source C.H he β) ((C.Q v).br_source C.H he' β')
      (ha.symm.trans ha')
    have h4 := C.br_inj (show C.br (e, β) = C.br (e', β') from h3)
    rw [Prod.mk.injEq] at h4
    obtain ⟨h5, h6⟩ := h4
    subst h5 h6
    rw [hb, hc]
  nodes_finite := by
    refine (Set.finite_range fun k : Fin C.δ × Bool =>
      C.νfib v ((C.Q v).f (show Fib C.S (C.t v) from C.br k))).subset ?_
    rintro c ⟨a, b, hne, ha, hb⟩
    have h1 : C.ν v a = C.ν v b := congrArg Subtype.val (ha.trans hb.symm)
    rcases C.ν_eq v h1 with h | ⟨e, β, -, h2, -⟩
    · exact absurd h hne
    · exact ⟨(e, β), by rw [← ha, h2]⟩
  connected := C.fibre_connected v

/-- The marked points of a fibre. -/
def fmark (v : C.B) (i : Fin n) : C.F.fibre v := ⟨C.F.mark i v, C.F.mark_section i v⟩

lemma ν_mark (v : C.B) (i : Fin n) :
    (show Fib C.S (C.t v) from C.q i) ∈ (C.Q v).f.source ∧
      C.ν v ((C.Q v).f (show Fib C.S (C.t v) from C.q i)) = C.F.mark i v := by
  have h1 : (show Fib C.S (C.t v) from C.q i) ∈ (C.Q v).f.source :=
    (C.Q v).mem_source C.H fun k _ => C.q_half i k
  exact ⟨h1, (C.Q v).nu_out C.H C.G (C.hσ v) h1 fun k _ => C.q_half i k⟩

theorem stable_fibre (v : C.B) :
    ∃ (hlegal : legalMarks (C.curve v).ν (C.fmark v))
      (hgen : (C.curve v).arithmeticGenus = g),
      IsStable (markedRelation g n) ⟨C.curve v, C.fmark v, hlegal, hgen⟩ := by
  classical
  set Q := C.Q v with hQ
  let E := {e : Fin C.δ // C.σ v e ≠ 0}
  let node' : E → A.val.curve.C := fun e => C.node e.1
  have hnode : ∀ e : Fin C.δ, C.node e ∈ Set.range node' ↔ C.σ v e ≠ 0 := by
    intro e
    constructor
    · rintro ⟨e', he'⟩
      exact C.node_inj he' ▸ e'.2
    · intro h
      exact ⟨⟨e, h⟩, rfl⟩
  have hinj : Function.Injective (fun k : E × Bool => C.br (k.1.1, k.2)) := by
    intro k k' h
    have h' := C.br_inj h
    rw [Prod.mk.injEq] at h'
    exact Prod.ext (Subtype.ext h'.1) h'.2
  refine plumbedFibreStable g n C.hgn A (C.curve v) (C.fmark v) (Fib C.S (C.t v))
    (show A.val.curve.N ≃ₜ Fib C.S (C.t v) from Homeomorph.refl A.val.curve.N) E node'
    (fun k => C.br (k.1.1, k.2))
    (fun k => show PartialHomeomorph (Fib C.S (C.t v)) ℂ from
      nodeChart (N := A.val.curve.N) C.S (C.br (k.1.1, k.2)))
    C.ρ (fun e => C.σ v e.1) Q.f (fun e => Q.h e)
    (fun a b h => Subtype.ext (C.node_inj h)) hinj (fun e β => C.br_ν _ _) C.H.pos
    (fun k => nodeChart_hol C.S _ _) (fun k => nodeChart_symm_hol C.S _ _) (fun k => C.H.cap _)
    (fun k => ?_) (fun k k' hkk => C.H.disj fun h => hkk ?_) (fun e => e.2) (fun e => C.hσ v e.1)
    ?_ ?_ ?_ ?_ ?_ ?_ (fun e x h1 h2 => Q.h_true e x h1 h2) (fun e x h1 h2 => Q.h_false e x h1 h2)
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact nodeChart_self C.S (C.H.mem _)
  · have h' : ((k.1.1, k.2) : Fin C.δ × Bool) = (k'.1.1, k'.2) := h
    rw [Prod.mk.injEq] at h'
    exact Prod.ext (Subtype.ext h'.1) h'.2
  · have h := Q.f_hol
    rw [Q.f_source] at h
    exact h
  · have h := Q.f.injOn
    rw [Q.f_source] at h
    exact h
  · intro U hU hUo
    exact Q.f.isOpen_image_of_subset_source hUo (by rw [Q.f_source]; exact hU)
  · intro e
    have h := Q.h_hol e
    rw [Q.h_source] at h
    exact h
  · intro e
    have h := (Q.h e).injOn
    rw [Q.h_source] at h
    exact h
  · intro e U hU hUo
    exact (Q.h e).isOpen_image_of_subset_source hUo (by rw [Q.h_source]; exact hU)
  · have h1 : Q.f '' Q.f.source = Q.f.target := Q.f.toPartialEquiv.image_source_eq_target
    have h2 : ∀ e : E, Q.h e '' {x : ℂ | ‖C.σ v e.1‖ / C.ρ < ‖x‖ ∧ ‖x‖ < C.ρ} =
        (Q.h e).target := fun e => by
      rw [← Q.h_source]
      exact (Q.h e).toPartialEquiv.image_source_eq_target
    rw [Q.f_source] at h1
    simp only [h2]
    exact (congrArg (· ∪ ⋃ e, (Q.h e).target) h1).trans Q.cover
  · intro e x h1 h2 h3
    have h4 : Q.f '' Q.f.source = Q.f.target := Q.f.toPartialEquiv.image_source_eq_target
    rw [Q.f_source] at h4
    exact fun h => Q.middle e x h1 h2 h3 (h4 ▸ h)
  · intro e e' hee
    have h2 : ∀ e : E, Q.h e '' {x : ℂ | ‖C.σ v e.1‖ / C.ρ < ‖x‖ ∧ ‖x‖ < C.ρ} =
        (Q.h e).target := fun e => by
      rw [← Q.h_source]
      exact (Q.h e).toPartialEquiv.image_source_eq_target
    simp only [h2]
    exact Q.h_disj hee
  · intro a ha k hk
    rcases ha with ⟨ha, hn⟩ | ⟨i, hi⟩
    · obtain ⟨⟨e, β⟩, rfl⟩ := C.branch a ha
      rw [C.br_ν, hnode, not_not] at hn
      have hne : ((e, β) : Fin C.δ × Bool) ≠ (k.1.1, k.2) := by
        intro h
        rw [Prod.mk.injEq] at h
        exact k.1.2 (h.1 ▸ hn)
      exact Set.disjoint_left.1 (C.H.disj hne) (C.H.disc_sub _ (C.H.br_disc (e, β)).1) hk
    · have h1 : a = C.q i := C.q_unique hi.symm
      rw [h1] at hk
      exact C.q_disc i _ hk
  · intro y z
    constructor
    · rintro ⟨hne, h⟩
      have h1 : C.ν v y = C.ν v z := congrArg Subtype.val h
      rcases C.ν_eq v h1 with h2 | ⟨e, β, he, hy, hz⟩
      · exact absurd h2 hne
      have hne' : C.br (e, β) ≠ C.br (e, !β) := by
        intro h'
        have := C.br_inj h'
        cases β <;> simp at this
      refine ⟨C.br (e, β), C.br (e, !β), ⟨hne', by rw [C.br_ν, C.br_ν]⟩, ?_, hy, hz⟩
      rw [C.br_ν, hnode, not_not]
      exact he
    · rintro ⟨a, b, hab, hn, rfl, rfl⟩
      obtain ⟨e, β, rfl, rfl⟩ := C.paired_br hab
      rw [C.br_ν, hnode, not_not] at hn
      refine ⟨C.br_ne v hn β, Subtype.ext ?_⟩
      show C.ν v (Q.f (show Fib C.S (C.t v) from C.br (e, β))) =
        C.ν v (Q.f (show Fib C.S (C.t v) from C.br (e, !β)))
      rw [C.ν_br v hn, C.ν_br v hn]
  · intro i a ha
    have h1 : a = C.q i := C.q_unique ha
    refine Subtype.ext ?_
    show C.F.mark i v = C.ν v (Q.f (show Fib C.S (C.t v) from a))
    rw [h1]
    exact ((C.ν_mark v i).2).symm

/-- The stable marked curve over a base point. -/
def obj (v : C.B) : StableMarked g n :=
  ⟨⟨C.curve v, C.fmark v, (C.stable_fibre v).choose, (C.stable_fibre v).choose_spec.choose⟩,
    (C.stable_fibre v).choose_spec.choose_spec⟩

lemma proper (K : Set C.B) (hK : IsCompact K) : IsCompact (C.F.proj ⁻¹' K) := by
  set K' : Set ((Fin C.m → ℂ) × (Fin C.δ → ℂ)) := C.ΛB.symm '' (Subtype.val '' K) with hK'
  have h1 : IsCompact K' := (hK.image continuous_subtype_val).image C.ΛB.symm.continuous
  have h2 : ∀ c ∈ K', c.1 ∈ C.S.B ∧ ∀ e, ‖c.2 e‖ < C.ρ ^ 2 / 4 := by
    rintro _ ⟨_, ⟨v, -, rfl⟩, rfl⟩
    exact v.2
  have e : C.F.proj ⁻¹' K = (show Set C.T from C.G.proj ⁻¹' K') := by
    ext x
    constructor
    · intro h
      refine ⟨(C.proj x).1, ⟨_, h, rfl⟩, ?_⟩
      exact C.ΛB.symm_apply_apply _
    · rintro ⟨_, ⟨v, hv, rfl⟩, h⟩
      have : C.proj x = v := by
        refine Subtype.ext ?_
        show C.ΛB (C.G.proj (show C.G.T from x)) = v.1
        rw [← h, C.ΛB.apply_symm_apply]
      show C.proj x ∈ K
      rw [this]
      exact hv
  rw [e]
  exact C.G.proper K' h1 h2

/-- The holomorphic family of stable curves. -/
def data : CurveFamilyData g n where
  B := C.B
  T := C.T
  F := C.F
  geom := C.geom
  hol := C.hol_proj
  proper := C.proper
  sections i := C.hol_sect (C.q_O i) (C.q_half i)
  obj := C.obj
  realise v := Homeomorph.refl (C.F.fibre v)
  mark _ _ := rfl
  norm v := Diffeomorph.refl 𝓘(ℂ, ℂ) (C.Q v).Y ω
  descent _ _ := rfl
  holNorm v := C.hol_ν v

end Cfg

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
