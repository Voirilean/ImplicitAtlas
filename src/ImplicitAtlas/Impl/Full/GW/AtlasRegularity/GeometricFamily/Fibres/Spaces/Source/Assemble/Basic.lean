import ImplicitAtlas.Specs.Full.GW.AtlasFamilyFibresPieces

/-! Closed matching of the local source spaces in Pardon's Definition B.4.2.
The slots are only points of the open charts, and a separate node slot for
the two unsmoothed ends. No value outside a chart is recorded. -/

noncomputable section
open Set Topology Filter
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Assemble

structure Ban where
  X : Type
  [ngroup : NormedAddCommGroup X]
  [space : NormedSpace ℝ X]
  [complete : CompleteSpace X]

attribute [instance] Ban.ngroup Ban.space Ban.complete

variable {Z V A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A local norm is represented using only its controlled samples.
The slots may repeat a point of the original nodal curve. -/
def LocalModel (q : A → Z) (R : (Z → V) → ℝ → Prop) : Prop :=
  ∃ B : Ban, ∃ e : A → B.X →L[ℝ] V,
    (∀ x y, (∀ a, e a x = e a y) → x = y) ∧
    (∀ w r, R w r → ∃ x, ∀ a, e a x = w (q a)) ∧
    ∀ w x, (∀ a, e a x = w (q a)) → R w (‖x‖ ^ 2)

variable {ι τ : Type} [Fintype ι] {S : ι → Type}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def sumEnergy (q₀ : τ → Z) (T : τ → Submodule ℝ V)
    (R : ι → (Z → V) → ℝ → Prop) (w : Z → V) (c : E) (r : ℝ) : Prop :=
  (∀ t, w (q₀ t) ∈ T t) ∧ ∃ a : ι → ℝ, (∀ i, R i w (a i)) ∧ r = ‖c‖ ^ 2 + ∑ i, a i

def Realizes (R : (Z → V) → E → ℝ → Prop) (B : Ban)
    (f : B.X →ₗ[ℝ] (Z → V)) (c : B.X →L[ℝ] E) : Prop :=
  (∀ w e, (∃ x, f x = w ∧ c x = e) ↔ ∃ r, R w e r) ∧
  (∀ x, R (f x) (c x) (‖x‖ ^ 2)) ∧ Function.Injective (fun x => (f x, c x))

/-- A closed subspace of the finite ℓ² product suffices. The matching constraints
are imposed after taking the inverse of each frame, at the actual curve points. -/
theorem glue [FiniteDimensional ℝ V]
    (q : ∀ i, S i → Z) (q₀ : τ → Z) (T : τ → Submodule ℝ V)
    (R : ι → (Z → V) → ℝ → Prop)
    (cover : ∀ z, ∃ i a, q i a = z)
    (localModels : ∀ i, LocalModel (q i) (R i)) :
    ∃ (B : Ban) (f : B.X →ₗ[ℝ] (Z → V)) (c : B.X →L[ℝ] E),
      Realizes (sumEnergy q₀ T R) B f c := by
  classical
  unfold LocalModel at localModels
  choose D ev sep lift read using localModels
  choose i₀ a₀ ha₀ using cover
  let F := fun i => (D i).X
  letI : ∀ i, CompleteSpace (F i) := fun i => (D i).complete
  let P := PiLp 2 F
  let L : ∀ i, S i → P →L[ℝ] V := fun i a => (ev i a).comp (PiLp.proj 2 F i)
  let d : Z → P →L[ℝ] V := fun z => L (i₀ z) (a₀ z)
  let U : Submodule ℝ P :=
    { carrier := {x | (∀ i a, L i a x = d (q i a) x) ∧ (∀ t, d (q₀ t) x ∈ T t)}
      zero_mem' := by
        exact ⟨fun i a => by rw [map_zero, map_zero], fun t => by rw [map_zero]; exact (T t).zero_mem⟩
      add_mem' := by
        intro x y hx hy
        constructor
        · intro i a
          rw [map_add, map_add, hx.1 i a, hy.1 i a]
        · intro t
          rw [map_add]
          exact (T t).add_mem (hx.2 t) (hy.2 t)
      smul_mem' := by
        intro b x hx
        constructor
        · intro i a
          rw [map_smul, map_smul, hx.1 i a]
        · intro t
          rw [map_smul]
          exact (T t).smul_mem b (hx.2 t) }
  letI : CompleteSpace P := by
    let e := PiLp.continuousLinearEquiv 2 ℝ F
    constructor
    intro u hu
    have hh : Cauchy (Filter.map e u) := hu.map e.toContinuousLinearMap.uniformContinuous
    obtain ⟨y, hy⟩ := CompleteSpace.complete hh
    have hlim : Tendsto e u (𝓝 y) := hy
    refine ⟨e.symm y, ?_⟩
    have hid : Tendsto id u (𝓝 (e.symm y)) := by
      simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply, id_eq] using
        (e.symm.continuous.tendsto y).comp hlim
    simpa only [Tendsto, Filter.map_id] using hid
  have hU : IsClosed (U : Set P) := by
    change IsClosed {x | (∀ i a, L i a x = d (q i a) x) ∧ (∀ t, d (q₀ t) x ∈ T t)}
    simp only [setOf_and, setOf_forall]
    exact (isClosed_iInter fun i => isClosed_iInter fun a =>
      isClosed_eq (L i a).continuous (d (q i a)).continuous).inter
        (isClosed_iInter fun t => (T t).closed_of_finiteDimensional.preimage (d (q₀ t)).continuous)
  letI : CompleteSpace U := hU.completeSpace_coe
  let B : Ban := { X := WithLp 2 (E × U) }
  let H : B.X ≃L[ℝ] E × U := WithLp.prodContinuousLinearEquiv 2 ℝ E U
  let c : B.X →L[ℝ] E := (ContinuousLinearMap.fst ℝ E U).comp H.toContinuousLinearMap
  let field : B.X →ₗ[ℝ] (Z → V) :=
    LinearMap.pi fun z => ((d z).comp (U.subtypeL.comp
      ((ContinuousLinearMap.snd ℝ E U).comp H.toContinuousLinearMap))).toLinearMap
  have read_field : ∀ (x : B.X) i a, ev i a ((H x).2.val i) = field x (q i a) :=
    fun x i a => (H x).2.property.1 i a
  have sq : ∀ x, sumEnergy q₀ T R (field x) (c x) (‖x‖ ^ 2) := by
    intro x
    refine ⟨(H x).2.property.2, fun i => ‖(H x).2.val i‖ ^ 2,
      fun i => read i (field x) _ (read_field x i), ?_⟩
    calc
      ‖x‖ ^ 2 = ‖c x‖ ^ 2 + ‖(H x).2.val‖ ^ 2 :=
        WithLp.prod_norm_sq_eq_of_L2 (α := E) (β := U) x
      _ = _ := by rw [PiLp.norm_sq_eq_of_L2 F]
  refine ⟨B, field, c, ?_, sq, ?_⟩
  · intro w e
    constructor
    · rintro ⟨x, rfl, rfl⟩
      exact ⟨_, sq x⟩
    · rintro ⟨r, ht, a, hr, _⟩
      choose y hy using fun i => lift i w (a i) (hr i)
      let x : P := (PiLp.continuousLinearEquiv 2 ℝ F).symm y
      have hx : ∀ z, d z x = w z := fun z => (hy (i₀ z) (a₀ z)).trans (congrArg w (ha₀ z))
      have hu : x ∈ U :=
        ⟨fun i b => (hy i b).trans (hx (q i b)).symm,
          fun t => by rw [hx]; exact ht t⟩
      exact ⟨H.symm (e, ⟨x, hu⟩), funext hx, rfl⟩
  · intro x y h
    apply H.injective
    have hc : c x = c y := congrArg Prod.snd h
    refine Prod.ext hc ?_
    apply Subtype.ext
    apply (PiLp.continuousLinearEquiv 2 ℝ F).injective
    funext i
    apply sep i
    intro a
    exact (read_field x i a).trans ((congrFun (congrArg Prod.fst h) (q i a)).trans
      (read_field y i a).symm)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Assemble

open scoped ContDiff Manifold
open MeasureTheory

/-! Pardon B.2, B.4. The sampled open disks, cylindrical interiors, and
nodes together detect every value of a source field. -/

noncomputable section
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open Set Topology Filter AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Assemble

def active (a : ℂ) (b : Bool) (y : PlaneCoord) : Prop :=
  (a = 0 ∨ b = true) ∧ 0 < y 1 ∧ (a = 0 ∨ y 1 < 6 * length a)

theorem active.valid {a : ℂ} {b : Bool} {y : PlaneCoord} (h : active a b y) :
    AtlasFamily.valid a (y 1) :=
  ⟨h.2.1.le, h.2.2.imp_right le_of_lt⟩

theorem active.wide {a : ℂ} {b : Bool} {y : PlaneCoord} (h : active a b y) :
    y ∈ AtlasFamily.wide a :=
  ⟨by linarith [h.2.1], h.2.2.imp_right fun h' => by linarith⟩

def polar (z : ℂ) : PlaneCoord :=
  plane (-Real.log ‖z‖) (-Complex.arg z / (2 * Real.pi))

theorem disc_polar {z : ℂ} (hz : z ≠ 0) : disc (polar z) = z := by
  have h : 2 * Real.pi * (polar z 0) = -Complex.arg z := by
    change 2 * Real.pi * (-Complex.arg z / (2 * Real.pi)) = _
    exact mul_div_cancel₀ _ (by positivity)
  have hs : Real.exp (-(polar z 1)) = ‖z‖ := by
    change Real.exp (- -Real.log ‖z‖) = _
    rw [neg_neg, Real.exp_log (norm_pos_iff.mpr hz)]
  have hn := norm_ne_zero_iff.mpr hz
  apply Complex.ext
  · change Real.exp (-(polar z 1)) * Real.cos (2 * Real.pi * (polar z 0)) = z.re
    rw [h, hs, Real.cos_neg, Complex.cos_arg hz]
    exact mul_div_cancel₀ _ hn
  · change -(Real.exp (-(polar z 1)) * Real.sin (2 * Real.pi * (polar z 0))) = z.im
    rw [h, hs, Real.sin_neg, mul_neg, neg_neg, Complex.sin_arg]
    exact mul_div_cancel₀ _ hn

theorem polar_pos {z : ℂ} (hz : z ≠ 0) (hz' : ‖z‖ < Real.exp (-1/4)) :
    0 < polar z 1 := by
  change 0 < -Real.log ‖z‖
  have h := Real.log_lt_log (norm_pos_iff.mpr hz) hz'
  rw [Real.log_exp] at h
  linarith

theorem ann_param {a : ℂ} {z : ℂ × ℂ} (hz : z ∈ ann a (Real.exp (-1/4))) :
    (a = 0 ∧ z = 0) ∨ ∃ b y, active a b y ∧ box a b y = z := by
  rcases z with ⟨x,y⟩
  change x * y = a ∧ ‖x‖ < Real.exp (-1/4) ∧ ‖y‖ < Real.exp (-1/4) at hz
  rcases hz with ⟨rfl, hx, hy⟩
  by_cases h : x = 0
  · subst x
    rw [zero_mul]
    by_cases h' : y = 0
    · exact Or.inl ⟨rfl, by subst y; rfl⟩
    refine Or.inr ⟨false, polar y, ⟨Or.inl rfl, polar_pos h' hy, Or.inl rfl⟩, ?_⟩
    simp only [box, Bool.false_eq_true, ↓reduceIte, disc_polar h', zero_div]
  · refine Or.inr ⟨true, polar x, ⟨Or.inr rfl, polar_pos h hx, ?_⟩, ?_⟩
    · by_cases h' : y = 0
      · exact Or.inl (by rw [h', mul_zero])
      right
      change -Real.log ‖x‖ < 6 * (-Real.log ‖x * y‖ / 6)
      have hy' := Real.log_lt_log (norm_pos_iff.mpr h') hy
      rw [Real.log_exp] at hy'
      rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr h) (norm_ne_zero_iff.mpr h')]
      linarith
    · simp only [box, ↓reduceIte, disc_polar h, mul_div_cancel_left₀ _ h]

variable {I : Context} (g : G I) (p : g.D.P)

abbrev NeckSlot (a : ℂ) :=
  {u : Bool × PlaneCoord // active a u.1 u.2} ⊕ {_u : Unit // a = 0}

abbrev Index := Fin g.c.m ⊕ Fin g.D.N

def Slot : Index g → Type
  | .inl _ => ↥(disk 1)
  | .inr j => NeckSlot (p.1 j)

def place : ∀ i, Slot g p i → g.D.C p
  | .inl i, z => g.c.pos p i z.val
  | .inr j, .inl y => g.c.endPt p j y.val.1 y.val.2
  | .inr j, .inr _ => g.c.pair p j 0

theorem covers (hg : g.Good) (hp : p ∈ g.D.Ω) :
    ∀ z, ∃ i a, place g p i a = z := by
  intro z
  by_cases hm : z ∈ g.c.middle p (Real.exp (-1/4))
  · obtain ⟨j, x, hx, rfl⟩ := hm
    rcases ann_param hx with ⟨h, rfl⟩ | ⟨b, y, hy, rfl⟩
    · exact ⟨.inr j, Sum.inr ⟨(), h⟩, rfl⟩
    · refine ⟨.inr j, Sum.inl ⟨(b,y), hy⟩, ?_⟩
      exact (((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 y hy.wide)).1
  · obtain ⟨i, x, hx, rfl⟩ := (hg.2.1.2 p hp).2.1 hm
    exact ⟨.inl i, (⟨x, hx⟩ : ↥(disk 1)), rfl⟩

theorem tube_target (hg : g.Good) (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (b : Bool) (y : PlaneCoord) (hy : valid (p.1 j) (y 1)) :
    (g.u p (g.c.endPt p j b y), g.node j) ∈ g.tube.target := by
  obtain ⟨h, hs, _⟩ := (((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hy)
  have ht := hg.2.2.2.1.2.2.2.2.2.2
  exact (ht.2 _ _ (by rw [h]; exact (ht.1 _ hs).1)).1

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Assemble
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Assemble
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
variable {I : Context} (g : G I) (p : g.D.P)

/-- Lifting the open-piece cover to the regular part uses uniqueness of
normalization lifts, with the node slot eliminated by regularity. -/
theorem regularCover (hg : g.Good) (hp : p ∈ g.D.Ω) (x : g.D.Riem p)
    (hx : ((g.D.norm p).ν x).val ∈ g.D.reg) :
    ∃ b, ∃ y ∈ AtlasFamilyFibresPieces.inner g p b, lift g p b y = x := by
  obtain ⟨i, a, heq⟩ := covers g p hg hp ((g.D.norm p).ν x)
  cases i with
  | inl i =>
    change ↥(disk 1) at a
    exact ⟨.inl i, a.val, a.property, ((g.D.norm p).unique_lift x _ hx heq.symm).symm⟩
  | inr j =>
    change NeckSlot (p.1 j) at a
    cases a with
    | inl y =>
      exact ⟨.inr (j, y.val.1), y.val.2, y.property,
        ((g.D.norm p).unique_lift x _ hx heq.symm).symm⟩
    | inr h =>
      exact False.elim (((hg.2.2.1.2 p hp).1 _).mpr ⟨j, h.property, heq.symm⟩ hx)

/-- Restrict a chart change over any open target neighbourhood in the old
coordinates. This keeps the new-chart domain open and the two maps inverse. -/
theorem Transition.restrictOpen {U W V : Set PlaneCoord} {Φ Ψ : PlaneCoord → PlaneCoord}
    (h : Transition W V Φ Ψ) (ho : IsOpen U) :
    Transition (W ∩ U) (V ∩ Ψ ⁻¹' U) Φ Ψ := by
  obtain ⟨hW, hV, hΦ, hΨ, hl, hr, dΦ, dΨ⟩ := h
  refine ⟨hW.inter ho, dΨ.continuousOn.isOpen_inter_preimage hV ho, ?_, ?_, ?_, ?_,
    dΦ.mono inter_subset_left, dΨ.mono inter_subset_left⟩
  · intro y hy
    exact ⟨hΦ hy.1, show Ψ (Φ y) ∈ U by rw [hl hy.1]; exact hy.2⟩
  · intro y hy
    exact ⟨hΨ hy.1, hy.2⟩
  · exact fun _ hx => hl hx.1
  · exact fun _ hx => hr hx.1

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Assemble
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Assemble
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces

variable {I : Context} (g : G I) (p : g.D.P)

def diskEnergy (i : Fin g.c.m) (w : g.Field p) :=
  AtlasFamilyFibresPieces.InnerSq g.D.k (g.coreField p w i) 0

def capsule (j : Fin g.D.N) (w : g.Field p) (r : ℝ) : Prop :=
  if p.1 j = 0 then ∃ x y,
    OpenPiece true g.D.k g.D.δ .bubbleEnd (g.neckField p w j true)
      (g.nodeFrame j (w (g.c.pair p j 0))) x ∧
    OpenPiece true g.D.k g.D.δ .bubbleEnd (g.neckField p w j false)
      (g.nodeFrame j (w (g.c.pair p j 0))) y ∧ r = x + y
  else ∃ c, OpenPiece true g.D.k g.D.δ (.bubbleNeck (length (p.1 j)))
    (g.neckField p w j true) c r

def undo (A : I.V ≃ₗ[ℝ] I.R) : I.R →L[ℝ] I.V :=
  A.symm.toLinearMap.toContinuousLinearMap

theorem undo_eq (A : I.V ≃ₗ[ℝ] I.R) {x : I.R} {y : I.V} :
    undo (I := I) A x = y ↔ A y = x := by
  change A.symm x = y ↔ A y = x
  constructor
  · rintro rfl; exact A.apply_symm_apply x
  · rintro rfl; exact A.symm_apply_apply y

theorem diskModel (i : Fin g.c.m)
    (h : Realization (ι := Component I) (disk 1) (InnerSq g.D.k)) :
    LocalModel (place g p (.inl i)) (diskEnergy g p i) := by
  obtain ⟨B, n, s, t, ev, m, law, sep⟩ := h
  have hm (x : B) : m x = 0 :=
    ((law (fun z => ev z x) (m x) (‖x‖ ^ 2)).2 ⟨x, fun _ _ => rfl, rfl, rfl⟩).1
  let f : ↥(disk 1) → B →L[ℝ] I.V := fun z =>
    (undo (I := I) (g.frame i z.val)).comp (ev z.val)
  refine ⟨{ X := B }, f, ?_, ?_, ?_⟩
  · intro x y hxy
    refine sep x y ?_ ((hm x).trans (hm y).symm)
    intro z hz
    exact (g.frame i z).symm.injective (hxy (⟨z,hz⟩ : ↥(disk 1)))
  · intro w r hw
    obtain ⟨x, hx, _, _⟩ := (law _ _ _).1 hw
    refine ⟨x, fun z => ?_⟩
    change ↥(disk 1) at z
    exact (undo_eq (I := I) (g.frame i z.val)).2 (hx z.property)
  · intro w x hx
    refine (law _ _ _).2 ⟨x, ?_, hm x, rfl⟩
    intro z hz
    exact (undo_eq (I := I) (g.frame i z)).1 (hx (⟨z,hz⟩ : ↥(disk 1)))

def neckFrame (j : Fin g.D.N) (b : Bool) (y : PlaneCoord) : I.V ≃ₗ[ℝ] I.R :=
  (g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j)).trans (g.nodeFrame j)

/-- On a finite neck the sample determines its mode by the middle circle.
There is no additional free evaluation or matching condition for the opposite side. -/
theorem finiteModel (j : Fin g.D.N) (ha : p.1 j ≠ 0) (hL : 0 < length (p.1 j))
    (h : Realization (ι := Component I) (PieceKind.bubbleNeck (length (p.1 j))).region.strip
      (OpenPiece true g.D.k g.D.δ (.bubbleNeck (length (p.1 j))))) :
    LocalModel (place g p (.inr j)) (capsule g p j) := by
  obtain ⟨B, n, s, t, ev, m, law, sep⟩ := h
  let L := length (p.1 j)
  let f : NeckSlot (p.1 j) → B →L[ℝ] I.V
    | .inl a => (undo (I := I) (neckFrame g p j a.val.1 a.val.2)).comp (ev a.val.2)
    | .inr _ => 0
  have mode (x : B) : m x = ∫ u in Ioc (0 : ℝ) 1, ev !₂[u, 3 * L] x := by
    have hv := ((law (fun z => ev z x) (m x) (‖x‖ ^ 2)).2 ⟨x, fun _ _ => rfl, rfl, rfl⟩).2.2.1
    change PieceKind.IsConstant (.bubbleNeck L) (fun z => ev z x) (m x) at hv
    exact hv.2.2
  refine ⟨{ X := B }, f, ?_, ?_, ?_⟩
  · intro x y hxy
    have he : EqOn (fun z => ev z x) (fun z => ev z y) (PieceKind.bubbleNeck L).region.strip := by
      intro z hz
      change 0 < z 1 ∧ z 1 < 6 * L at hz
      exact (neckFrame g p j true z).symm.injective
        (hxy (Sum.inl ⟨(true,z), Or.inr rfl, hz.1, Or.inr hz.2⟩ : NeckSlot (p.1 j)))
    refine sep x y he ?_
    rw [mode x, mode y]
    apply MeasureTheory.integral_congr_ae
    refine Eventually.of_forall fun u => he (show !₂[u, 3 * L] ∈ (PieceKind.bubbleNeck L).region.strip from ?_)
    change 0 < 3 * L ∧ 3 * L < 6 * L
    change 0 < L at hL
    constructor <;> linarith
  · intro w r hw
    rw [capsule, if_neg ha] at hw
    obtain ⟨c, hc⟩ := hw
    obtain ⟨x, hx, _, _⟩ := (law _ _ _).1 hc
    refine ⟨x, fun a => ?_⟩
    change NeckSlot (p.1 j) at a
    rcases a with ⟨⟨b,z⟩, hb, hz, h'⟩ | a
    · have hb' : b = true := hb.resolve_left ha
      subst b
      exact (undo_eq (I := I) (neckFrame g p j true z)).2
        (hx (show z ∈ (PieceKind.bubbleNeck L).region.strip from ⟨hz, h'.resolve_left ha⟩))
    · exact (ha a.property).elim
  · intro w x hx
    rw [capsule, if_neg ha]
    refine ⟨m x, (law _ _ _).2 ⟨x, ?_, rfl, rfl⟩⟩
    intro z hz
    change 0 < z 1 ∧ z 1 < 6 * L at hz
    exact (undo_eq (I := I) (neckFrame g p j true z)).1
      (hx (Sum.inl ⟨(true,z), Or.inr rfl, hz.1, Or.inr hz.2⟩ : NeckSlot (p.1 j)))

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Assemble
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Assemble
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
variable {I : Context} (g : G I) (p : g.D.P)

/-- The common limit at a node is enforced by a closed kernel; it still
occurs in both copies of the end norm. -/
theorem endsModel (j : Fin g.D.N) (ha : p.1 j = 0)
    (h : Realization (ι := Component I) PieceKind.bubbleEnd.region.strip
      (OpenPiece true g.D.k g.D.δ .bubbleEnd)) :
    LocalModel (place g p (.inr j)) (capsule g p j) := by
  obtain ⟨B, n, s, t, ev, m, law, sep⟩ := h
  let P := WithLp 2 (B × B)
  let e : P ≃L[ℝ] B × B := WithLp.prodContinuousLinearEquiv 2 ℝ B B
  let a : Bool → P →L[ℝ] B
    | true => (ContinuousLinearMap.fst ℝ B B).comp e.toContinuousLinearMap
    | false => (ContinuousLinearMap.snd ℝ B B).comp e.toContinuousLinearMap
  let d : P →L[ℝ] I.R := (m.comp (a true)) - (m.comp (a false))
  let U := LinearMap.ker d.toLinearMap
  letI : CompleteSpace U := d.isClosed_ker.completeSpace_coe
  let q : Bool → U →L[ℝ] B := fun b => (a b).comp U.subtypeL
  have mode (x : U) (b : Bool) : m (q b x) = m (q true x) := by
    cases b
    · exact (sub_eq_zero.mp (show m (q true x) - m (q false x) = 0 from x.property)).symm
    · rfl
  let f : NeckSlot (p.1 j) → U →L[ℝ] I.V
    | .inl z => (undo (I := I) (neckFrame g p j z.val.1 z.val.2)).comp
        ((ev z.val.2).comp (q z.val.1))
    | .inr _ => (undo (I := I) (g.nodeFrame j)).comp (m.comp (q true))
  refine ⟨{ X := U }, f, ?_, ?_, ?_⟩
  · intro x y hxy
    have hn : m (q true x) = m (q true y) :=
      (g.nodeFrame j).symm.injective
        (hxy (Sum.inr ⟨(), ha⟩ : NeckSlot (p.1 j)))
    have he (b : Bool) : q b x = q b y := by
      refine sep _ _ ?_ ((mode x b).trans (hn.trans (mode y b).symm))
      intro z hz
      exact (neckFrame g p j b z).symm.injective
        (hxy (Sum.inl ⟨(b,z), Or.inl ha, hz, Or.inl ha⟩ : NeckSlot (p.1 j)))
    apply Subtype.ext
    apply e.injective
    exact Prod.ext (he true) (he false)
  · intro w r hw
    rw [capsule, if_pos ha] at hw
    obtain ⟨r₁, r₂, h₁, h₂, _⟩ := hw
    obtain ⟨x, hx, hmx, _⟩ := (law _ _ _).1 h₁
    obtain ⟨y, hy, hmy, _⟩ := (law _ _ _).1 h₂
    have hu : e.symm (x,y) ∈ U := sub_eq_zero.mpr (hmx.trans hmy.symm)
    refine ⟨⟨e.symm (x,y), hu⟩, fun z => ?_⟩
    change NeckSlot (p.1 j) at z
    rcases z with ⟨⟨b,z⟩, _, hz, _⟩ | a
    · cases b
      · exact (undo_eq (I := I) (neckFrame g p j false z)).2 (hy (show z ∈ PieceKind.bubbleEnd.region.strip from hz))
      · exact (undo_eq (I := I) (neckFrame g p j true z)).2 (hx (show z ∈ PieceKind.bubbleEnd.region.strip from hz))
    · exact (undo_eq (I := I) (g.nodeFrame j)).2 hmx.symm
  · intro w x hx
    rw [capsule, if_pos ha]
    have hn : m (q true x) = g.nodeFrame j (w (g.c.pair p j 0)) :=
      ((undo_eq (I := I) (g.nodeFrame j)).1 (hx (Sum.inr ⟨(),ha⟩ : NeckSlot (p.1 j)))).symm
    have he (b : Bool) : OpenPiece true g.D.k g.D.δ .bubbleEnd (g.neckField p w j b)
        (g.nodeFrame j (w (g.c.pair p j 0))) (‖q b x‖ ^ 2) := by
      refine (law _ _ _).2 ⟨q b x, ?_, (mode x b).trans hn, rfl⟩
      intro z hz
      exact (undo_eq (I := I) (neckFrame g p j b z)).1
        (hx (Sum.inl ⟨(b,z), Or.inl ha, hz, Or.inl ha⟩ : NeckSlot (p.1 j)))
    exact ⟨_, _, he true, he false, WithLp.prod_norm_sq_eq_of_L2 (α := B) (β := B) x.val⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Assemble
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Assemble
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.GW.AtlasFamilyFibresSpaces
variable {I : Context} (g : G I) (p : g.D.P)

def energy : Index g → g.Field p → ℝ → Prop
  | .inl i => diskEnergy g p i
  | .inr j => capsule g p j

def tangent (i : Fin g.D.S.stab.ℓ) : Submodule ℝ I.V :=
  g.D.S.stab.D.tangent (g.u p (g.tip p i))

def interiorEnergy := sumEnergy (E := g.D.S.E) (g.tip p) (tangent g p) (energy g p)

theorem interiorExists (hg : g.Good) (hp : p ∈ g.D.Ω) (ha : Pieces) :
    ∃ (B : Ban) (f : B.X →ₗ[ℝ] g.Field p) (c : B.X →L[ℝ] g.D.S.E),
      Realizes (interiorEnergy g p) B f c := by
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  have hd := hg.1.2.2.2.2.2.2.2.2
  have hs := ha (Component I) g.D.k (by have := hd.1; omega)
  apply glue (place g p) (g.tip p) (tangent g p) (energy g p) (covers g p hg hp)
  intro i
  cases i with
  | inl i => exact diskModel g p i hs.1
  | inr j =>
    have hn := hs.2.1 true g.D.δ hd.2.1
    by_cases he : p.1 j = 0
    · exact endsModel g p j he hn.1
    · have hl : 0 < length (p.1 j) :=
        lt_trans (by norm_num) (((hg.2.2.1.2 p hp).2.2 j).1 he)
      exact finiteModel g p j he hl (hn.2 _ hl)

theorem toFamily (hg : g.Good) (ha : Pieces)
    (he : ∀ᶠ p in 𝓝 (0 : g.D.P), p ∈ g.D.Ω ∧
      ∀ w e r, g.SourceSq p w e r ↔ interiorEnergy g p w e r) :
    ∃ S : SourceFiberSpaces g, ∀ᶠ p in 𝓝 (0 : g.D.P), S.At p := by
  classical
  have h : ∀ p : g.D.P, ∃ (B : Ban) (f : B.X →ₗ[ℝ] g.Field p) (c : B.X →L[ℝ] g.D.S.E),
      p ∈ g.D.Ω → Realizes (interiorEnergy g p) B f c := by
    intro p
    by_cases hp : p ∈ g.D.Ω
    · obtain ⟨B,f,c,h⟩ := interiorExists g p hg hp ha
      exact ⟨B, f, c, fun _ => h⟩
    · exact ⟨{ X := ℝ }, 0, 0, fun h => (hp h).elim⟩
  choose B f c hB using h
  let S : SourceFiberSpaces g := { X := fun p => (B p).X, fld := f, coeff := c }
  refine ⟨S, ?_⟩
  filter_upwards [he] with p hp
  obtain ⟨hr, hn, hi⟩ := hB p hp.1
  exact ⟨fun w e => (hr w e).trans (exists_congr fun r => (hp.2 w e r).symm),
    fun x => (hp.2 _ _ _).mpr (hn x), hi⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Assemble
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Assemble

variable {ι : Type} [Fintype ι]

open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces

private theorem supportIntegral {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (h : U ⊆ V) {g : PlaneCoord → ℝ} (hg : ∀ x, x ∉ U → g x = 0) :
    (∫ x in V, g x) = ∫ x in U, g x := by
  rw [← integral_indicator hV.measurableSet, ← integral_indicator hU.measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx, indicator_of_mem (h hx)]
  · rw [indicator_of_not_mem hx]
    by_cases hx' : x ∈ V
    · rw [indicator_of_mem hx', hg x hx]
    · rw [indicator_of_not_mem hx']

private theorem restrictWeak {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (h : U ⊆ V) {v : PlaneCoord} {f g : PlaneCoord → ℝ} (hf : chartWeakDeriv V v f g) :
    chartWeakDeriv U v f g := by
  refine ⟨hf.1.mono_set h, hf.2.1.mono_set h, fun φ hφ => ?_⟩
  have hF := hf.2.2 φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans h⟩
  have out : ∀ x, x ∉ U → x ∉ tsupport φ := fun x hx ht => hx (hφ.2.2 ht)
  have h1 : (∫ y in V, f y * fderiv ℝ φ y v) = ∫ y in U, f y * fderiv ℝ φ y v := by
    apply supportIntegral hU hV h
    intro y hy
    have hd : fderiv ℝ φ y = 0 := by
      by_contra hn
      exact out y hy (support_fderiv_subset ℝ hn)
    simp only [hd, ContinuousLinearMap.zero_apply, mul_zero]
  have h2 : (∫ y in V, g y * φ y) = ∫ y in U, g y * φ y := by
    apply supportIntegral hU hV h
    intro y hy
    rw [image_eq_zero_of_nmem_tsupport (out y hy), mul_zero]
  rwa [h1, h2] at hF

theorem restrictWord {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (h : U ⊆ V) {Γ : PlaneCoord → Fin 2 → Matrix ι ι ℝ}
    {w : List (Fin 2)} {f g : PlaneCoord → ι → ℝ} (hf : chartWeakCovWord V Γ w f g) :
    chartWeakCovWord U Γ w f g := by
  induction w generalizing g with
  | nil => exact Eventually.filter_mono (ae_mono (Measure.restrict_mono h le_rfl)) hf
  | cons d w ih =>
    rw [chartWeakCovWord] at hf ⊢
    obtain ⟨k, hk, l, hl, he⟩ := hf
    exact ⟨k, ih hk, l, fun i => restrictWeak hU hV h (hl i),
      Eventually.filter_mono (ae_mono (Measure.restrict_mono h le_rfl)) he⟩

theorem restrictDisk {k : ℕ} {f : PlaneCoord → ι → ℝ} {r : ℝ} (hf : CompactSq k f r) :
    InnerSq k f 0 r := by
  have h : disk 1 ⊆ disk 2 := Metric.ball_subset_ball (by norm_num)
  obtain ⟨hc, J, hJ, hN⟩ := hf
  exact ⟨rfl, hc.mono h, J, fun w hw => restrictWord Metric.isOpen_ball Metric.isOpen_ball h (hJ w hw), hN⟩

variable {I : Context} (g : G I) (p : g.D.P)

theorem restrictCyl (j : Fin g.D.N) (w : g.Field p) (r : ℝ)
    (hf : CylSq true g.D.k g.D.δ (p.1 j) (g.neckField p w j)
      (g.nodeFrame j (w (g.c.pair p j 0))) r) : capsule g p j w r := by
  by_cases h : p.1 j = 0
  · simp only [CylSq, capsule, if_pos h, ↓reduceIte] at hf ⊢
    obtain ⟨x, y, ⟨h₁, t₁⟩, ⟨h₂, t₂⟩, hr⟩ := hf
    have hs : PieceKind.bubbleEnd.region.strip ⊆ {y | valid (p.1 j) (y 1)} :=
      fun _ hy => ⟨le_of_lt hy, Or.inl h⟩
    exact ⟨x, y, ⟨h₁.mono hs, t₁⟩, ⟨h₂.mono hs, t₂⟩, hr⟩
  · simp only [CylSq, capsule, if_neg h, ↓reduceIte] at hf ⊢
    obtain ⟨c, hc, ht⟩ := hf
    have hs : (PieceKind.bubbleNeck (length (p.1 j))).region.strip ⊆ {y | valid (p.1 j) (y 1)} := by
      intro y hy
      change 0 < y 1 ∧ y 1 < 6 * length (p.1 j) at hy
      exact ⟨hy.1.le, Or.inr hy.2.le⟩
    exact ⟨c, hc.mono hs, ht⟩

theorem sourceToInterior (w : g.Field p) (e : g.D.S.E) (r : ℝ)
    (h : g.SourceSq p w e r) : interiorEnergy g p w e r := by
  obtain ⟨ht, a, b, hc, hd, he⟩ := h
  let u : Index g → ℝ := Sum.elim a b
  refine ⟨ht, u, ?_, ?_⟩
  · rintro (i|j)
    · exact restrictDisk (hc i)
    · exact restrictCyl g p j w _ (hd j)
  · rw [Fintype.sum_sum_type, ← add_assoc]
    exact he

theorem keepDiskIntegral {k : ℕ} {f : PlaneCoord → ι → ℝ} {r : ℝ}
    (hf : ContinuousOn f (disk 2))
    (h : InnerSq k f 0 r)
    (extend : ∀ J, HasCovJet (disk 1) 0 k f J →
      ∃ J', HasCovJet (disk 2) 0 k f J' ∧ ∀ w, w.length ≤ k → EqOn (J' w) (J w) (disk 1)) :
    CompactSq k f r := by
  classical
  obtain ⟨_, _, J, hJ, hN⟩ := h
  obtain ⟨K, hK, he⟩ := extend J hJ
  let H : List (Fin 2) → PlaneCoord → ι → ℝ := fun w => if w.length ≤ k then K w else J w
  have hH : HasCovJet (disk 2) 0 k f H := by
    intro w hw
    simpa only [H, if_pos hw] using hK w hw
  refine ⟨hf, H, hH, ?_⟩
  have eq : ∀ y ∈ disk 1, pieceJets 0 f H y = pieceJets 0 f J y := by
    intro y hy
    have ew (w : List (Fin 2)) : H w y = J w y := by
      by_cases h : w.length ≤ k
      · simpa only [H, if_pos h] using he w h hy
      · simp only [H, if_neg h]
    funext j
    cases j with
    | zero => rfl
    | succ j => simp only [pieceJets, covTensorNormSq, ew]
  have ae : pieceJets 0 f H =ᵐ[volume.restrict (disk 1)] pieceJets 0 f J :=
    (ae_restrict_iff' Metric.isOpen_ball.measurableSet).2 (Eventually.of_forall eq)
  have ae' : weightedIntegrand k 0 (fun _ => 0) (pieceJets 0 f H)
      =ᵐ[volume.restrict (disk 1)] weightedIntegrand k 0 (fun _ => 0) (pieceJets 0 f J) := by
    filter_upwards [ae] with y hy
    unfold weightedIntegrand
    rw [hy]
  exact ⟨(integrable_congr ae').mpr hN.1, hN.2.trans (congrArg (0 + ·) (integral_congr_ae ae'.symm))⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Assemble
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Assemble
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
variable {I : Context} (g : G I) (p : g.D.P)

def viewed (w : g.Field p) (a : Patch g) (z : PlaneCoord) : I.R :=
  frame g p a z (w ((g.D.norm p).ν (lift g p a z)))

theorem sobolev_restrict {ι : Type} {V W : Set PlaneCoord} {k : ℕ}
    {h : PlaneCoord → ι → ℝ} (hs : IsChartSobolevLocVec W k 2 h) (hV : V ⊆ W) :
    IsChartSobolevLocVec V k 2 h :=
  fun i U hU hr => hs i U hU ⟨hr.1, hr.2.trans hV⟩

theorem innerRegular (hg : g.Good) (hp : p ∈ g.D.Ω) (ha : Pieces)
    (w : g.Field p) (a : Index g → ℝ) (h : ∀ i, energy g p i w (a i))
    (b : Patch g) (z : PlaneCoord) (hz : z ∈ AtlasFamilyFibresPieces.inner g p b) :
    ContinuousOn (viewed g p w b) (AtlasFamilyFibresPieces.inner g p b) ∧
    IsChartSobolevLocVec (AtlasFamilyFibresPieces.inner g p b) g.D.k 2 (viewed g p w b) := by
  have hd := hg.1.2.2.2.2.2.2.2.2
  have hs := ha (Component I) g.D.k (by have := hd.1; omega)
  cases b with
  | inl i =>
    have hu : InnerSq g.D.k (g.coreField p w i) 0 (a (.inl i)) := h (.inl i)
    exact ⟨hu.2.1, hs.2.2.1 _ _ _ hu⟩
  | inr u =>
    rcases u with ⟨j,b⟩
    have hu : capsule g p j w (a (.inr j)) := h (.inr j)
    have he := hs.2.2.2.1 true g.D.δ hd.2.1
    by_cases hx : p.1 j = 0
    · rw [capsule, if_pos hx] at hu
      obtain ⟨x,y,hx₁,hx₂,_⟩ := hu
      have hm : AtlasFamilyFibresPieces.inner g p (.inr (j,b)) ⊆ PieceKind.bubbleEnd.region.strip :=
        fun _ hy => hy.2.1
      have ho : ∃ r, OpenPiece true g.D.k g.D.δ .bubbleEnd (g.neckField p w j b)
          (g.nodeFrame j (w (g.c.pair p j 0))) r := by
        cases b
        · exact ⟨_, hx₂⟩
        · exact ⟨_, hx₁⟩
      obtain ⟨r, hr⟩ := ho
      exact ⟨hr.1.mono hm, sobolev_restrict (he _ (Or.inl rfl) _ _ _ hr) hm⟩
    · rw [capsule, if_neg hx] at hu
      obtain ⟨c,hc⟩ := hu
      have hb : b = true := hz.1.resolve_left hx
      subst b
      have hm : AtlasFamilyFibresPieces.inner g p (.inr (j,true)) ⊆
          (PieceKind.bubbleNeck (length (p.1 j))).region.strip :=
        fun _ hy => ⟨hy.2.1, hy.2.2.resolve_left hx⟩
      have hL : 0 < length (p.1 j) :=
        lt_trans (by norm_num) (((hg.2.2.1.2 p hp).2.2 j).1 hx)
      exact ⟨hc.1.mono hm, sobolev_restrict (he _ (Or.inr ⟨_,hL,rfl⟩) _ _ _ hc) hm⟩

def LocalChanges : Prop :=
  ∀ a, ∀ z ∈ buffer g p a, ∃ b, Changes g p a b z

theorem readChange (hg : g.Good) (hp : p ∈ g.D.Ω) (ha : Pieces)
    (w : g.Field p) (a : Index g → ℝ) (h : ∀ i, energy g p i w (a i))
    (hc : LocalChanges g p)
    (b : Patch g) (z : PlaneCoord) (hz : z ∈ buffer g p b) :
    ∃ (W V : Set PlaneCoord) (Φ Ψ : PlaneCoord → PlaneCoord)
      (M : PlaneCoord → Matrix (Component I) (Component I) ℝ) (u : PlaneCoord → I.R),
      z ∈ W ∧ Transition W V Φ Ψ ∧
      ContDiffOn ℝ ∞ (fun y i j => M y i j) W ∧ ContinuousOn u V ∧
      IsChartSobolevLocVec V g.D.k 2 u ∧
      EqOn (viewed g p w b) (fun y => (M y).mulVec (u (Φ y))) W := by
  obtain ⟨c,W,V,Φ,Ψ,M,hz',hV,htr,hM,_,hG⟩ := hc b z hz
  obtain ⟨hcont,hs⟩ := innerRegular g p hg hp ha w a h c (Φ z) (hV (htr.2.2.1 hz'))
  refine ⟨W,V,Φ,Ψ,M,viewed g p w c,hz',htr,hM,hcont.mono hV,sobolev_restrict hs hV,?_⟩
  intro y hy
  unfold viewed
  rw [(hG y hy).1, (hG y hy).2.1]

theorem continuousBuffer (hg : g.Good) (hp : p ∈ g.D.Ω) (ha : Pieces)
    (w : g.Field p) (a : Index g → ℝ) (h : ∀ i, energy g p i w (a i))
    (hc : LocalChanges g p) (b : Patch g) :
    ContinuousOn (viewed g p w b) (buffer g p b) := by
  intro z hz
  obtain ⟨W,V,Φ,Ψ,M,u,hz',ht,hM,hu,_,he⟩ := readChange g p hg hp ha w a h hc b z hz
  have hf : ContinuousOn (fun y => (M y).mulVec (u (Φ y))) W := by
    have hm : ContinuousOn (fun y i j => M y i j) W := hM.continuousOn
    have hcomp : ContinuousOn (fun y => u (Φ y)) W := hu.comp ht.2.2.2.2.2.2.1.continuousOn ht.2.2.1
    apply continuousOn_pi.mpr
    intro i
    change ContinuousOn (fun y => ∑ j, M y i j * u (Φ y) j) W
    exact continuousOn_finset_sum _ fun j _ =>
      (continuousOn_pi.mp (continuousOn_pi.mp hm i) j).mul (continuousOn_pi.mp hcomp j)
  exact ((hf.congr he z hz').continuousAt (ht.1.mem_nhds hz')).continuousWithinAt

theorem restoreDisk (hg : g.Good) (hp : p ∈ g.D.Ω) (ha : Pieces)
    (w : g.Field p) (a : Index g → ℝ) (h : ∀ i, energy g p i w (a i))
    (hc : LocalChanges g p) (i : Fin g.c.m) :
    CompactSq g.D.k (g.coreField p w i) (a (.inl i)) := by
  have hd := hg.1.2.2.2.2.2.2.2.2
  have hs := ha (Component I) g.D.k (by have := hd.1; omega)
  refine keepDiskIntegral (continuousBuffer g p hg hp ha w a h hc (.inl i)) (h (.inl i)) ?_
  apply hs.2.2.2.2 (disk 2) _ Metric.isOpen_ball _ (disk 1) Metric.isOpen_ball
    (Metric.ball_subset_ball (by norm_num))
  intro z hz
  obtain ⟨W,V,Φ,Ψ,M,u,hz',ht,hM,_,hu,he⟩ := readChange g p hg hp ha w a h hc (.inl i) z hz
  exact ⟨W ∩ disk 2, V ∩ Ψ ⁻¹' disk 2, Φ, Ψ, M, u, ⟨hz',hz⟩, inter_subset_right,
    Transition.restrictOpen ht Metric.isOpen_ball, hM.mono inter_subset_left,
    sobolev_restrict hu inter_subset_left, he.mono inter_subset_left⟩

theorem restoreCyl (hg : g.Good) (hp : p ∈ g.D.Ω) (ha : Pieces)
    (w : g.Field p) (a : Index g → ℝ) (h : ∀ i, energy g p i w (a i))
    (hc : LocalChanges g p) (j : Fin g.D.N) :
    CylSq true g.D.k g.D.δ (p.1 j) (g.neckField p w j)
      (g.nodeFrame j (w (g.c.pair p j 0))) (a (.inr j)) := by
  have c (b : Bool) := continuousBuffer g p hg hp ha w a h hc (.inr (j,b))
  have hj : capsule g p j w (a (.inr j)) := h (.inr j)
  by_cases hx : p.1 j = 0
  · simp only [capsule, CylSq, if_pos hx] at hj ⊢
    obtain ⟨x,y,c₁,c₂,he⟩ := hj
    exact ⟨x,y,⟨c true,c₁.2⟩,⟨c false,c₂.2⟩,he⟩
  · simp only [capsule, CylSq, if_neg hx] at hj ⊢
    obtain ⟨d,hd⟩ := hj
    exact ⟨d,c true,hd.2⟩

theorem fromInterior (hg : g.Good) (hp : p ∈ g.D.Ω) (ha : Pieces)
    (hc : LocalChanges g p) (w : g.Field p) (e : g.D.S.E) (r : ℝ)
    (h : interiorEnergy g p w e r) : g.SourceSq p w e r := by
  obtain ⟨ht,a,h,he⟩ := h
  refine ⟨ht, fun i => a (.inl i), fun j => a (.inr j),
    restoreDisk g p hg hp ha w a h hc, restoreCyl g p hg hp ha w a h hc, ?_⟩
  rw [Fintype.sum_sum_type, ← add_assoc] at he
  exact he

theorem assemble : SourceAssemble := by
  intro ha hc I g hg
  apply toFamily g hg ha
  filter_upwards [hc I g hg] with p hp
  exact ⟨hp.1, fun w e r => ⟨sourceToInterior g p w e r,
    fromInterior g p hg hp.1 ha hp.2.2 w e r⟩⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Assemble

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Assemble.Basic
theorem proved : ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces.SourceAssemble :=
  ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Assemble.assemble
end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Assemble.Basic
