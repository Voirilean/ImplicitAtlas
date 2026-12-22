/-
Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6):
Definition 4.2.1 (p. 35) and (4.2.1) — the deformation to the normal cone `X_{I,J,𝒜}` over the
finite implicit atlas `GA.Atlas`, its `Γ_𝒜`-action, its atlas-boundary part `(∂X)_{I,J,𝒜}`, its
support condition `X^K_{I,J,𝒜}`, and the structure maps for `I ⊆ I′ ⊆ J′ ⊆ J ⊆ 𝒜 ⊆ 𝒜′`.
Lemma 4.3.1 (p. 37) — manifold structure and tame embedding, recorded for VA04.

Card VA01 (SPEC).  Everything proved here follows from the GA axioms (`Compatible`, `lifts`,
`Footprints.equivariant`).  The general extension case `𝒜 ⊆ 𝒜′` is recorded as a statement
(`ExtensionMapStatement`), since the GA Specs carry no atlas-extension structure; the case
`𝒜 = 𝒜′` of (4.2.1) (which contains (4.2.8)) is constructed as `deformMap`.
-/
import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GA.Atlas

open scoped ContDiff Manifold

noncomputable section

namespace ImplicitAtlas.Full.VA

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (I J : Finset ι)

/-! ### Definition 4.2.1: the deformation space `X_{I,J,𝒜}` -/

/-- Definition 4.2.1 (p. 35): the positive index set `I(t) := {α ∈ 𝒜 | t_α > 0}` of a
parameter vector `t ∈ ℝ^𝒜`. -/
def positiveIndex (t : ι → ℝ) : Finset ι := Finset.univ.filter (fun a => 0 < t a)

@[simp] theorem mem_positiveIndex {t : ι → ℝ} {a : ι} : a ∈ positiveIndex t ↔ 0 < t a := by
  simp [positiveIndex]

/-- **Definition 4.2.1** (Pardon p. 35): the deformation to the normal cone
`X_{I,J,𝒜} := {(e, t, x) ∈ E_𝒜 × ℝ^𝒜_{≥ 0} × X_J^reg | t_α = 0 (α ∈ 𝒜 ∖ I),
s_α(x) = t_α e_α (α ∈ J), ψ_{I(t),J}(x) ∈ X^reg_{I(t)}}`, where `I(t) = positiveIndex t`.
Here `𝒜 = Finset.univ` and `E_𝒜 = GA.E A.lab Finset.univ`; the condition
`ψ_{I(t),J}(x) ∈ X^reg_{I(t)}` is expressed through the graph `GA.Foot` of the footprint map. -/
def deform : Set (GA.E A.lab Finset.univ × (ι → ℝ) × A.charts.space J) :=
  {p | I ⊆ J ∧ p.2.2 ∈ A.charts.reg J ∧ (∀ a, 0 ≤ p.2.1 a) ∧
    (∀ a, a ∉ I → p.2.1 a = 0) ∧
    (∀ a : ↥J, A.charts.coord J a p.2.2 = p.2.1 a.val • p.1 ⟨a.val, Finset.mem_univ _⟩) ∧
    ∃ y ∈ A.charts.reg (positiveIndex p.2.1),
      GA.Foot A.transitions (positiveIndex p.2.1) J p.2.2 y}

theorem mem_deform {p : GA.E A.lab Finset.univ × (ι → ℝ) × A.charts.space J} :
    p ∈ deform A I J ↔ I ⊆ J ∧ p.2.2 ∈ A.charts.reg J ∧ (∀ a, 0 ≤ p.2.1 a) ∧
      (∀ a, a ∉ I → p.2.1 a = 0) ∧
      (∀ a : ↥J, A.charts.coord J a p.2.2 = p.2.1 a.val • p.1 ⟨a.val, Finset.mem_univ _⟩) ∧
      ∃ y ∈ A.charts.reg (positiveIndex p.2.1),
        GA.Foot A.transitions (positiveIndex p.2.1) J p.2.2 y := Iff.rfl

/-- **Definition 4.2.1**: the support condition
`X^K_{I,J,𝒜} := {(e,t,x) ∈ X_{I,J,𝒜} | e = 0 and x ∈ ψ^{-1}_{∅J}(K)}`. -/
def supp (K : KSet X) : Set ↥(deform A I J) :=
  {p | p.val.1 = 0 ∧ ∃ x ∈ K.val, GA.Foot A.transitions ∅ J p.val.2.2 (A.base x)}

theorem mem_supp {K : KSet X} {p : ↥(deform A I J)} :
    p ∈ supp A I J K ↔ p.val.1 = 0 ∧ ∃ x ∈ K.val, GA.Foot A.transitions ∅ J p.val.2.2 (A.base x) :=
  Iff.rfl

/-- **Definition 4.2.1**: the atlas-boundary part
`(∂X)_{I,J,𝒜} := {(e,t,x) ∈ X_{I,J,𝒜} | x ∈ ∂X_J^reg}`.  This is the piece of the boundary of
`X_{I,J,𝒜}` coming from the atlas boundary; it is distinct from the orthant faces `t_α = 0`
(`face` below), which are the other piece (Lemma 4.3.1). -/
def boundaryPart : Set ↥(deform A I J) := {p | p.val.2.2 ∈ A.charts.bd J}

theorem mem_boundaryPart {p : ↥(deform A I J)} :
    p ∈ boundaryPart A I J ↔ p.val.2.2 ∈ A.charts.bd J := Iff.rfl

/-- The orthant face `{t_α = 0}` of `X_{I,J,𝒜}` (a face of the parameter orthant, distinct from
the atlas-boundary piece `boundaryPart`). -/
def face (a : ι) : Set ↥(deform A I J) := {p | p.val.2.1 a = 0}

theorem mem_face {a : ι} {p : ↥(deform A I J)} : p ∈ face A I J a ↔ p.val.2.1 a = 0 := Iff.rfl

/-! ### Basic facts -/

theorem deform_eq_empty (h : ¬ I ⊆ J) : deform A I J = ∅ := by
  ext p
  exact ⟨fun hp => (h ((mem_deform A I J).mp hp).1).elim, fun hp => False.elim hp⟩

theorem deform_subset (p : ↥(deform A I J)) : I ⊆ J := p.property.1
theorem deform_reg (p : ↥(deform A I J)) : p.val.2.2 ∈ A.charts.reg J := p.property.2.1
theorem deform_nonneg (p : ↥(deform A I J)) (a : ι) : 0 ≤ p.val.2.1 a := p.property.2.2.1 a
theorem deform_time_zero (p : ↥(deform A I J)) {a : ι} (ha : a ∉ I) : p.val.2.1 a = 0 :=
  p.property.2.2.2.1 a ha
theorem deform_coord (p : ↥(deform A I J)) (a : ↥J) :
    A.charts.coord J a p.val.2.2 = p.val.2.1 a.val • p.val.1 ⟨a.val, Finset.mem_univ _⟩ :=
  p.property.2.2.2.2.1 a
theorem deform_posFoot (p : ↥(deform A I J)) :
    ∃ y ∈ A.charts.reg (positiveIndex p.val.2.1),
      GA.Foot A.transitions (positiveIndex p.val.2.1) J p.val.2.2 y := p.property.2.2.2.2.2

/-- `I(t) ⊆ I`: the positive index set is contained in `I`. -/
theorem deform_positive_subset (p : ↥(deform A I J)) : positiveIndex p.val.2.1 ⊆ I := by
  intro a ha
  by_contra hI
  have h : 0 < p.val.2.1 a := mem_positiveIndex.1 ha
  rw [deform_time_zero A I J p hI] at h
  exact lt_irrefl _ h

theorem isClosed_boundaryPart : IsClosed (boundaryPart A I J) :=
  (A.charts.bd_closed J).preimage
    (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))

/-- The second argument of `GA.Foot` is unique (`ψ_{IJ}` is a function). -/
theorem foot_unique {K L : Finset ι} {y : A.charts.space L} {x x' : A.charts.space K}
    (h₁ : GA.Foot A.transitions K L y x) (h₂ : GA.Foot A.transitions K L y x') : x = x' := by
  obtain ⟨h, z, e₁⟩ := h₁
  obtain ⟨h', z', e₂⟩ := h₂
  rw [← e₁, ← e₂]

/-- Under `I ⊆ I′ ⊆ J′ ⊆ J` the chart point of `X_{I,J,𝒜}` lies in `(s_{J∖J′})^{-1}(0)`, so
`ψ_{J′J}` may be applied to it. -/
theorem deform_extraZero_of_subset {I' J' : Finset ι} (hI : I ⊆ I') (hI' : I' ⊆ J') (hJ : J' ⊆ J)
    (p : ↥(deform A I J)) : p.val.2.2 ∈ GA.extraZero A.charts J' J := by
  intro a ha
  have ht : p.val.2.1 a.val = 0 :=
    deform_time_zero A I J p fun hIa => ha (hI' (hI hIa))
  rw [deform_coord A I J p a, ht, zero_smul]

/-! ### The `Γ_𝒜`-action on `X_{I,J,𝒜}` (Definition 4.2.1) -/

/-- Definition 4.2.1: `Γ_𝒜` acts on `X_{I,J,𝒜}` through `Γ_𝒜 → Γ_J` on `X_J^reg` (via
`GA.gammaRes`) and on `E_𝒜` (via `GA.rhoI`), leaving `t` fixed. -/
theorem deformAct_mem (g : GA.Gamma A.lab Finset.univ) (p : ↥(deform A I J)) :
    (GA.rhoI A.lab Finset.univ g p.val.1, p.val.2.1,
      A.charts.act J (GA.gammaRes A.lab (Finset.subset_univ J) g) p.val.2.2) ∈ deform A I J := by
  obtain ⟨y, hy, hψ⟩ := deform_posFoot A I J p
  have hPJ : positiveIndex p.val.2.1 ⊆ J :=
    (deform_positive_subset A I J p).trans (deform_subset A I J p)
  refine ⟨deform_subset A I J p, A.charts.reg_act J _ _ (deform_reg A I J p),
    deform_nonneg A I J p, fun a ha => deform_time_zero A I J p ha, ?_,
    A.charts.act (positiveIndex p.val.2.1)
      (GA.gammaRes A.lab hPJ (GA.gammaRes A.lab (Finset.subset_univ J) g)) y,
    A.charts.reg_act _ _ _ hy,
    GA.Foot.act A.transitions hPJ hψ (GA.gammaRes A.lab (Finset.subset_univ J) g)⟩
  intro a
  rw [A.charts.coord_act J a _ p.val.2.2, deform_coord A I J p a, map_smul]
  rfl

/-- The `Γ_𝒜`-action on `X_{I,J,𝒜}` (Definition 4.2.1). -/
def deformAct (g : GA.Gamma A.lab Finset.univ) (p : ↥(deform A I J)) : ↥(deform A I J) :=
  ⟨(GA.rhoI A.lab Finset.univ g p.val.1, p.val.2.1,
    A.charts.act J (GA.gammaRes A.lab (Finset.subset_univ J) g) p.val.2.2),
    deformAct_mem A I J g p⟩

theorem deformAct_vec (g : GA.Gamma A.lab Finset.univ) (p : ↥(deform A I J)) :
    (deformAct A I J g p).val.1 = GA.rhoI A.lab Finset.univ g p.val.1 := rfl

theorem deformAct_time (g : GA.Gamma A.lab Finset.univ) (p : ↥(deform A I J)) :
    (deformAct A I J g p).val.2.1 = p.val.2.1 := rfl

theorem deformAct_foot (g : GA.Gamma A.lab Finset.univ) (p : ↥(deform A I J)) :
    (deformAct A I J g p).val.2.2 =
      A.charts.act J (GA.gammaRes A.lab (Finset.subset_univ J) g) p.val.2.2 := rfl

theorem deformAct_one (p : ↥(deform A I J)) : deformAct A I J 1 p = p := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext rfl ?_))
  · show GA.rhoI A.lab Finset.univ 1 p.val.1 = p.val.1
    rw [(GA.rhoI A.lab Finset.univ).map_one]
    simp
  · show A.charts.act J (GA.gammaRes A.lab (Finset.subset_univ J) 1) p.val.2.2 = p.val.2.2
    rw [(GA.gammaRes A.lab (Finset.subset_univ J)).map_one, A.charts.act_one]

theorem deformAct_mul (g h : GA.Gamma A.lab Finset.univ) (p : ↥(deform A I J)) :
    deformAct A I J (g * h) p = deformAct A I J g (deformAct A I J h p) := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext rfl ?_))
  · show GA.rhoI A.lab Finset.univ (g * h) p.val.1 =
      GA.rhoI A.lab Finset.univ g (GA.rhoI A.lab Finset.univ h p.val.1)
    rw [map_mul, ContinuousLinearMap.mul_apply]
  · show A.charts.act J (GA.gammaRes A.lab (Finset.subset_univ J) (g * h)) p.val.2.2 =
      A.charts.act J (GA.gammaRes A.lab (Finset.subset_univ J) g)
        (A.charts.act J (GA.gammaRes A.lab (Finset.subset_univ J) h) p.val.2.2)
    rw [map_mul, A.charts.act_mul]

theorem continuous_deformAct (g : GA.Gamma A.lab Finset.univ) : Continuous (deformAct A I J g) :=
  Continuous.subtype_mk
    (Continuous.prod_mk
      ((GA.rhoI A.lab Finset.univ g).continuous.comp (continuous_fst.comp continuous_subtype_val))
      (Continuous.prod_mk (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
        ((A.charts.act_continuous J _).comp
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))) _

theorem rhoI_inv_mul_apply (g : GA.Gamma A.lab Finset.univ) (e : GA.E A.lab Finset.univ) :
    GA.rhoI A.lab Finset.univ g⁻¹ (GA.rhoI A.lab Finset.univ g e) = e := by
  have h : GA.rhoI A.lab Finset.univ g⁻¹ * GA.rhoI A.lab Finset.univ g = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  rw [← ContinuousLinearMap.mul_apply, h]
  simp

theorem rhoI_injective (g : GA.Gamma A.lab Finset.univ) :
    Function.Injective (GA.rhoI A.lab Finset.univ g) := by
  intro u v huv
  have h := congrArg (GA.rhoI A.lab Finset.univ g⁻¹) huv
  rwa [rhoI_inv_mul_apply A g u, rhoI_inv_mul_apply A g v] at h

theorem deformAct_mem_boundaryPart_iff (g : GA.Gamma A.lab Finset.univ) (p : ↥(deform A I J)) :
    deformAct A I J g p ∈ boundaryPart A I J ↔ p ∈ boundaryPart A I J :=
  A.charts.act_mem_bd_iff J _ _

/-- Definition 4.2.1: the `Γ_𝒜`-action preserves `X^K_{I,J,𝒜}` and `(∂X)_{I,J,𝒜}`. -/
theorem deformAct_mem_supp_iff (g : GA.Gamma A.lab Finset.univ) (K : KSet X)
    (p : ↥(deform A I J)) :
    deformAct A I J g p ∈ supp A I J K ↔ p ∈ supp A I J K := by
  have key : ∀ x : X,
      GA.Foot A.transitions ∅ J
          (A.charts.act J (GA.gammaRes A.lab (Finset.subset_univ J) g) p.val.2.2) (A.base x) ↔
        GA.Foot A.transitions ∅ J p.val.2.2 (A.base x) := by
    intro x
    constructor
    · intro hfx
      have h := GA.Foot.act A.transitions (Finset.empty_subset J) hfx
        (GA.gammaRes A.lab (Finset.subset_univ J) g)⁻¹
      rw [A.charts.act_inv_act] at h
      simpa only [GA.Charts.resAct, GA.Charts.act_empty] using h
    · intro hfx
      have h := GA.Foot.act A.transitions (Finset.empty_subset J) hfx
        (GA.gammaRes A.lab (Finset.subset_univ J) g)
      simpa only [GA.Charts.resAct, GA.Charts.act_empty] using h
  constructor
  · rintro ⟨h0, x, hx, hfx⟩
    have h0' : GA.rhoI A.lab Finset.univ g p.val.1 = 0 := h0
    exact ⟨rhoI_injective A g (by rw [h0', map_zero]), x, hx, (key x).1 hfx⟩
  · rintro ⟨h0, x, hx, hfx⟩
    exact ⟨by rw [deformAct_vec A I J g p, h0, map_zero], x, hx, (key x).2 hfx⟩

/-! ### Structure maps (4.2.1), the case `𝒜 = 𝒜′` (contains (4.2.8)) -/

/-- (4.2.1): the chart component `x ↦ ψ_{J′J}(x)` of the structure map (well-defined by
`deform_extraZero_of_subset`). -/
def deformProj {I' J' : Finset ι} (hI : I ⊆ I') (hI' : I' ⊆ J') (hJ : J' ⊆ J)
    (p : ↥(deform A I J)) : A.charts.space J' :=
  (A.transitions.psi J' J hJ ⟨p.val.2.2, deform_extraZero_of_subset A I J hI hI' hJ p⟩).val

theorem deform_foot_proj {I' J' : Finset ι} (hI : I ⊆ I') (hI' : I' ⊆ J') (hJ : J' ⊆ J)
    (p : ↥(deform A I J)) :
    GA.Foot A.transitions J' J p.val.2.2 (deformProj A I J hI hI' hJ p) :=
  ⟨hJ, _, rfl⟩

theorem continuous_deformProj {I' J' : Finset ι} (hI : I ⊆ I') (hI' : I' ⊆ J') (hJ : J' ⊆ J) :
    Continuous (deformProj A I J hI hI' hJ) :=
  continuous_subtype_val.comp
    ((A.transitions.cont J' J hJ).comp
      (Continuous.subtype_mk (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)) _))

theorem deformMap_mem {I' J' : Finset ι} (hI : I ⊆ I') (hI' : I' ⊆ J') (hJ : J' ⊆ J)
    (p : ↥(deform A I J)) :
    (p.val.1, p.val.2.1, deformProj A I J hI hI' hJ p) ∈ deform A I' J' := by
  obtain ⟨y, hy, hψ⟩ := deform_posFoot A I J p
  have hP : positiveIndex p.val.2.1 ⊆ J' :=
    (deform_positive_subset A I J p).trans (hI.trans hI')
  have hf := deform_foot_proj A I J hI hI' hJ p
  have hf'' : GA.Foot A.transitions (positiveIndex p.val.2.1) J'
      (deformProj A I J hI hI' hJ p) y := by
    obtain ⟨w, hw, hw'⟩ :=
      (A.compatible.2.1 (positiveIndex p.val.2.1) J' J hP hJ p.val.2.2 y).1 hψ
    rw [foot_unique A hw hf] at hw'
    exact hw'
  refine ⟨hI', (A.lifts (positiveIndex p.val.2.1) J' hP _ y hf'' hy).1,
    deform_nonneg A I J p, fun a ha => deform_time_zero A I J p fun hIa => ha (hI hIa),
    ?_, y, hy, hf''⟩
  intro a
  exact (A.compatible.2.2.1 J' J hJ p.val.2.2 _ hf a).trans
    (deform_coord A I J p ⟨a.val, hJ a.property⟩)

/-- **(4.2.1)** (case `𝒜 = 𝒜′`; `I = I′`, `J = J′` gives (4.2.8)): the structure map
`X_{I,J,𝒜} → X_{I′,J′,𝒜}`, `(e,t,x) ↦ (e, t, ψ_{J′J}(x))`. -/
def deformMap {I' J' : Finset ι} (hI : I ⊆ I') (hI' : I' ⊆ J') (hJ : J' ⊆ J) :
    ContinuousMap ↥(deform A I J) ↥(deform A I' J') where
  toFun p := ⟨(p.val.1, p.val.2.1, deformProj A I J hI hI' hJ p), deformMap_mem A I J hI hI' hJ p⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (Continuous.prod_mk (continuous_fst.comp continuous_subtype_val)
        (Continuous.prod_mk (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
          (continuous_deformProj A I J hI hI' hJ))) _

theorem deformMap_vec {I' J' : Finset ι} (hI : I ⊆ I') (hI' : I' ⊆ J') (hJ : J' ⊆ J)
    (p : ↥(deform A I J)) : (deformMap A I J hI hI' hJ p).val.1 = p.val.1 := rfl

theorem deformMap_time {I' J' : Finset ι} (hI : I ⊆ I') (hI' : I' ⊆ J') (hJ : J' ⊆ J)
    (p : ↥(deform A I J)) : (deformMap A I J hI hI' hJ p).val.2.1 = p.val.2.1 := rfl

theorem deformMap_foot {I' J' : Finset ι} (hI : I ⊆ I') (hI' : I' ⊆ J') (hJ : J' ⊆ J)
    (p : ↥(deform A I J)) :
    (deformMap A I J hI hI' hJ p).val.2.2 = deformProj A I J hI hI' hJ p := rfl

theorem Foot_deformMap {I' J' : Finset ι} (hI : I ⊆ I') (hI' : I' ⊆ J') (hJ : J' ⊆ J)
    (p : ↥(deform A I J)) :
    GA.Foot A.transitions J' J p.val.2.2 (deformMap A I J hI hI' hJ p).val.2.2 :=
  deform_foot_proj A I J hI hI' hJ p

/-- (4.2.1): support is preserved (`X^K` pulls back). -/
theorem deformMap_mem_supp_iff {I' J' : Finset ι} (hI : I ⊆ I') (hI' : I' ⊆ J') (hJ : J' ⊆ J)
    (K : KSet X) (p : ↥(deform A I J)) :
    deformMap A I J hI hI' hJ p ∈ supp A I' J' K ↔ p ∈ supp A I J K := by
  have hf := deform_foot_proj A I J hI hI' hJ p
  constructor
  · rintro ⟨h1, x, hx, hfx⟩
    exact ⟨h1, x, hx,
      (A.compatible.2.1 ∅ J' J (Finset.empty_subset _) hJ p.val.2.2 (A.base x)).2 ⟨_, hf, hfx⟩⟩
  · rintro ⟨h1, x, hx, hfx⟩
    obtain ⟨w, hw, hw'⟩ :=
      (A.compatible.2.1 ∅ J' J (Finset.empty_subset _) hJ p.val.2.2 (A.base x)).1 hfx
    rw [foot_unique A hw hf] at hw'
    exact ⟨h1, x, hx, hw'⟩

/-- (4.2.1) with Def. 3.2.1: the atlas-boundary part pulls back
(`ψ^{-1}_{J′J}(∂X_{J′}) = (s_{J∖J′}|∂X_J)^{-1}(0)`). -/
theorem deformMap_mem_boundaryPart_iff {I' J' : Finset ι} (hI : I ⊆ I') (hI' : I' ⊆ J')
    (hJ : J' ⊆ J) (p : ↥(deform A I J)) :
    deformMap A I J hI hI' hJ p ∈ boundaryPart A I' J' ↔ p ∈ boundaryPart A I J :=
  (A.compatible.2.2.2.2.2.2 J' J p.val.2.2 _ (deform_foot_proj A I J hI hI' hJ p)).symm

/-- (4.2.1): the time coordinate is unchanged, so the orthant faces pull back. -/
theorem deformMap_mem_face_iff {I' J' : Finset ι} (hI : I ⊆ I') (hI' : I' ⊆ J') (hJ : J' ⊆ J)
    (a : ι) (p : ↥(deform A I J)) :
    deformMap A I J hI hI' hJ p ∈ face A I' J' a ↔ p ∈ face A I J a := Iff.rfl

/-- (4.2.1): identity law. -/
theorem deformMap_id (hIJ : I ⊆ J) :
    deformMap A I J (Finset.Subset.refl I) hIJ (Finset.Subset.refl J) = ContinuousMap.id _ := by
  refine ContinuousMap.ext fun p => ?_
  refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
  exact (A.compatible.1 J
      (deformProj A I J (Finset.Subset.refl I) hIJ (Finset.Subset.refl J) p) p.val.2.2).1
    (deform_foot_proj A I J (Finset.Subset.refl I) hIJ (Finset.Subset.refl J) p)

/-- (4.2.1): composition law. -/
theorem deformMap_comp {I' J' I'' J'' : Finset ι} (hI : I ⊆ I') (hI' : I' ⊆ J') (hJ : J' ⊆ J)
    (hI₂ : I' ⊆ I'') (hI₂' : I'' ⊆ J'') (hJ₂ : J'' ⊆ J') (p : ↥(deform A I J)) :
    deformMap A I' J' hI₂ hI₂' hJ₂ (deformMap A I J hI hI' hJ p) =
      deformMap A I J (hI.trans hI₂) hI₂' (hJ₂.trans hJ) p := by
  have h1 := deform_foot_proj A I J hI hI' hJ p
  have h2 := deform_foot_proj A I' J' hI₂ hI₂' hJ₂ (deformMap A I J hI hI' hJ p)
  have h3 := deform_foot_proj A I J (hI.trans hI₂) hI₂' (hJ₂.trans hJ) p
  exact Subtype.ext (Prod.ext rfl (Prod.ext rfl (foot_unique A
    ((A.compatible.2.1 J'' J' J hJ₂ hJ p.val.2.2 _).2 ⟨_, h1, h2⟩) h3)))

/-- Definition 4.2.1: the structure maps are `Γ_𝒜`-equivariant. -/
theorem deformMap_equivariant {I' J' : Finset ι} (hI : I ⊆ I') (hI' : I' ⊆ J') (hJ : J' ⊆ J)
    (g : GA.Gamma A.lab Finset.univ) (p : ↥(deform A I J)) :
    deformMap A I J hI hI' hJ (deformAct A I J g p) =
      deformAct A I' J' g (deformMap A I J hI hI' hJ p) := by
  have hf := deform_foot_proj A I J hI hI' hJ p
  have hfa := deform_foot_proj A I J hI hI' hJ (deformAct A I J g p)
  have hgg : GA.gammaRes A.lab hJ (GA.gammaRes A.lab (Finset.subset_univ J) g) =
      GA.gammaRes A.lab (Finset.subset_univ J') g := by
    ext a
    rfl
  have he : GA.Foot A.transitions J' J (A.charts.act J (GA.gammaRes A.lab (Finset.subset_univ J) g) p.val.2.2)
      (A.charts.act J' (GA.gammaRes A.lab hJ (GA.gammaRes A.lab (Finset.subset_univ J) g))
        (deformProj A I J hI hI' hJ p)) :=
    GA.Foot.act A.transitions hJ hf (GA.gammaRes A.lab (Finset.subset_univ J) g)
  rw [hgg] at he
  exact Subtype.ext (Prod.ext rfl (Prod.ext rfl (foot_unique A he hfa).symm))

/-! ### (4.2.1), the general case `I ⊆ I′ ⊆ J′ ⊆ J ⊆ 𝒜 ⊆ 𝒜′` (statement) -/

section Extension

variable {ι' : Type} [DecidableEq ι'] [Fintype ι'] {d' : ℤ}

/-- **(4.2.1)**, general case (statement with explicit premises).  The GA Specs carry no
atlas-extension structure, so the extension `𝒜 ⊆ 𝒜′` enters through the *padding map*
`pad : X_{I,J,𝒜} → X_{fI,fJ,𝒜′}` (the inclusion of deformation spaces: `t` and `e` extended by
zero on `𝒜′ ∖ 𝒜`, chart point unchanged), whose required properties are the explicit premises:
`pad` is continuous, identifies the time coordinates along `f : 𝒜 ↪ 𝒜′`, and transports the
support and atlas-boundary conditions.  Conclusion: a continuous map
`Φ : X_{I,J,𝒜} × E_{𝒜′∖𝒜} → X_{I′,J′,𝒜′}`, `(e,t,x; e″) ↦ (e ⊕ e″, t ⊕ 0, ψ_{fJ′,fJ}(x))`, i.e.
`t_{𝒜′∖𝒜} = 0`, the `𝒜′∖𝒜`-component of the obstruction vector is `e″`, the `𝒜`-component is that
of `pad`, the chart component is `ψ_{fJ′,fJ} ∘ pad`, and support / atlas boundary are preimages. -/
def ExtensionMapStatement (A' : GA.Atlas X ι' d') (f : ι ↪ ι') (hI : I ⊆ I') (hI' : I' ⊆ J')
    (hJ : J' ⊆ J) (K : KSet X) : Prop :=
  ∀ pad : ContinuousMap ↥(deform A I J) ↥(deform A' (Finset.image f I) (Finset.image f J)),
    (∀ p b, (pad p).val.2.1 (f b) = p.val.2.1 b) →
    (∀ p, pad p ∈ supp A' _ _ K ↔ p ∈ supp A I J K) →
    (∀ p, pad p ∈ boundaryPart A' _ _ ↔ p ∈ boundaryPart A I J) →
    ∃ Φ : ContinuousMap
        (↥(deform A I J) × GA.E A'.lab (Finset.univ \ Finset.image f Finset.univ))
        ↥(deform A' (Finset.image f I') (Finset.image f J')),
      (∀ p v, (Φ (p, v)).val.2.1 = Function.extend f p.val.2.1 0) ∧
      (∀ p v b, (Φ (p, v)).val.1 ⟨f b, Finset.mem_univ _⟩ =
        (pad p).val.1 ⟨f b, Finset.mem_univ _⟩) ∧
      (∀ p v, GA.eCompl A'.lab (Finset.subset_univ _) (Φ (p, v)).val.1 = v) ∧
      (∀ p v, GA.Foot A'.transitions (Finset.image f J') (Finset.image f J) (pad p).val.2.2
        (Φ (p, v)).val.2.2) ∧
      (∀ p v, Φ (p, v) ∈ supp A' _ _ K ↔ p ∈ supp A I J K) ∧
      (∀ p v, Φ (p, v) ∈ boundaryPart A' _ _ ↔ p ∈ boundaryPart A I J)

end Extension

/-! ### Compatibility with PhaseOne (cards D11, D18) and statements for VA04 -/

/-- Compatibility with PhaseOne (D11 `ImplicitAtlas.deformation`, D18 `ImplicitAtlas.deformationMap`):
over the trivial-group atlas `GA.ofTrivial B`, if `B` satisfies the PhaseOne axioms (`B.valid`),
the deformation space of Def. 4.2.1 is homeomorphic to PhaseOne's `deformation B I J`, and the
structure maps (4.2.1) correspond to PhaseOne's `deformationMap B h g k` (statement). -/
def TrivialCompatStatement (B : ImplicitAtlas.Atlas X ι d) : Prop :=
  ∀ (I J I' J' : Finset ι) (h : I ⊆ I') (g : I' ⊆ J') (k : J' ⊆ J),
    ∃ e : Homeomorph ↥(deform (GA.ofTrivial B) I J) ↥(ImplicitAtlas.deformation B I J),
    ∃ e' : Homeomorph ↥(deform (GA.ofTrivial B) I' J') ↥(ImplicitAtlas.deformation B I' J'),
      (e'.toContinuousMap).comp (deformMap (GA.ofTrivial B) I J h g k) =
        (ImplicitAtlas.deformationMap B h g k).comp (e.toContinuousMap)

/-- **Lemma 4.3.1** (Pardon p. 37), recorded for VA04 (statement): by the submersion axiom,
`X_{I,J,𝒜}` is a topological manifold with boundary (naturally, with corners) of dimension
`n = vdim_𝒜 X + dim E_𝒜 + #I`, modelled on a model with corners `I₀`, and the boundary of the
manifold is the union of the closed atlas-boundary piece `(∂X)_{I,J,𝒜}` and the orthant faces
`t_α = 0`, `α ∈ I`. -/
def DeformationManifoldStatement (I J : Finset ι) : Prop :=
  ∃ (n : ℕ) (H : Type) (hs : NormedAddCommGroup H) (hr : NormedSpace ℝ H)
    (I₀ : ModelWithCorners ℝ H H) (𝒞 : Set (PartialHomeomorph ↥(deform A I J) H)),
    (n : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ) + (I.card : ℤ) ∧
    (⋃ e ∈ 𝒞, e.source) = Set.univ ∧
    (∀ e ∈ 𝒞, IsOpen e.source ∧ IsOpen e.target ∧ e.target ⊆ Set.range I₀) ∧
    (∀ e ∈ 𝒞, ∀ e' ∈ 𝒞, IsOpen (e.symm.trans e').source) ∧
    (∀ p : ↥(deform A I J),
      (∀ e ∈ 𝒞, p ∈ e.source → e p ∈ frontier (Set.range I₀)) ↔
        p ∈ boundaryPart A I J ∪ ⋃ α ∈ I, face A I J α)

/-- **Lemma 4.3.1** (recorded for VA04, statement): the atlas-boundary piece
`(∂X)_{I,J,𝒜} ⊆ ∂(X_{I,J,𝒜})` is a closed, tamely embedded codimension-zero submanifold with
boundary: it carries a manifold-with-boundary atlas of the same dimension `n`, every chart of
which is the restriction of a chart of `X_{I,J,𝒜}` (tameness), cf. `isClosed_boundaryPart`. -/
def BoundaryTameEmbeddingStatement (I J : Finset ι) : Prop :=
  ∃ (n : ℕ) (H : Type) (hs : NormedAddCommGroup H) (hr : NormedSpace ℝ H)
    (I₀ : ModelWithCorners ℝ H H) (𝒞 : Set (PartialHomeomorph ↥(deform A I J) H))
    (ℬ : Set (PartialHomeomorph ↥(boundaryPart A I J) H)),
    (n : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ) + (I.card : ℤ) ∧
    (⋃ e ∈ 𝒞, e.source) = Set.univ ∧
    (∀ e ∈ 𝒞, IsOpen e.source ∧ IsOpen e.target ∧ e.target ⊆ Set.range I₀) ∧
    (∀ e ∈ 𝒞, ∀ e' ∈ 𝒞, IsOpen (e.symm.trans e').source) ∧
    (⋃ e ∈ ℬ, e.source) = Set.univ ∧
    (∀ e ∈ ℬ, IsOpen e.source ∧ IsOpen e.target ∧ e.target ⊆ Set.range I₀) ∧
    (∀ e ∈ ℬ, ∃ e' ∈ 𝒞, e.source = (Subtype.val ⁻¹' e'.source) ∧
      ∀ x ∈ e.source, e x = e' x.val)

end ImplicitAtlas.Full.VA

end
