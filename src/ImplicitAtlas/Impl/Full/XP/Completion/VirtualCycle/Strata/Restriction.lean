import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata.CellLike
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata.Orientation
import ImplicitAtlas.Impl.Full.GA.Restriction.Boundary

/-!
# Restrictions of a stratified implicit atlas (Pardon Def. 6.1.6, last paragraph)

* `boundary_restriction`: restriction to `∂X → ∂S`, orientation lines twisted by `o_ℝ`.
* `closed_restriction`: restriction to `(X_{≤s}, X_{<s})`, orientation lines twisted by `o_s^∨`.

The orientation sheaves of the restricted atlases are pull-backs of those of the given atlas.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

open TopologicalSpace Topology Set Function
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata

/-! ## Linear algebra of the twisted normal identifications -/

section Linear

variable {M M0 N N0 : Type} [AddCommGroup M] [AddCommGroup M0] [AddCommGroup N] [AddCommGroup N0]

/-- Transport of a linear equivalence along two linear equivalences. -/
def conjEquiv (a : M ≃ₗ[ℤ] M0) (f : M0 ≃ₗ[ℤ] N0) (b : N ≃ₗ[ℤ] N0) : M ≃ₗ[ℤ] N :=
  a.trans (f.trans b.symm)

theorem conjEquiv_apply (a : M ≃ₗ[ℤ] M0) (f : M0 ≃ₗ[ℤ] N0) (b : N ≃ₗ[ℤ] N0) (m : M) :
    conjEquiv a f b m = b.symm (f (a m)) := rfl

theorem conjEquiv_mid (a : M ≃ₗ[ℤ] M0) (f : M0 ≃ₗ[ℤ] N0) (b : N ≃ₗ[ℤ] N0) (m : M) :
    b (conjEquiv a f b m) = f (a m) := b.apply_symm_apply _

theorem conjEquiv_symm_mid (a : M ≃ₗ[ℤ] M0) (f : M0 ≃ₗ[ℤ] N0) (b : N ≃ₗ[ℤ] N0) (n : N) :
    a ((conjEquiv a f b).symm n) = f.symm (b n) := a.apply_symm_apply _

/-- Twisting a normal identification by the line `ℤ` (restriction to the boundary). -/
def twistRight {L : Type} [AddCommGroup L] (a : M ≃ₗ[ℤ] M0)
    (f : TensorProduct ℤ M0 L ≃ₗ[ℤ] N0) (b : N ≃ₗ[ℤ] N0) :
    TensorProduct ℤ M (TensorProduct ℤ L ℤ) ≃ₗ[ℤ] N :=
  (TensorProduct.congr a (LinearEquiv.refl ℤ _)).trans
    ((TensorProduct.assoc ℤ M0 L ℤ).symm.trans
      ((TensorProduct.congr f (LinearEquiv.refl ℤ ℤ)).trans ((TensorProduct.rid ℤ N0).trans b.symm)))

theorem twistRight_tmul {L : Type} [AddCommGroup L] (a : M ≃ₗ[ℤ] M0)
    (f : TensorProduct ℤ M0 L ≃ₗ[ℤ] N0) (b : N ≃ₗ[ℤ] N0) (m : M) (l : L) (n : ℤ) :
    twistRight a f b (TensorProduct.tmul ℤ m (TensorProduct.tmul ℤ l n)) =
      b.symm (LinearMap.lsmul ℤ N0 n (f (TensorProduct.tmul ℤ (a m) l))) := by
  simp only [twistRight, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    TensorProduct.assoc_symm_tmul, TensorProduct.rid_tmul, LinearMap.lsmul_apply]

/-- The contraction `L ⊗ L^∨ ≃ ℤ` of a free module of rank one. -/
def lineContract {L : Type} [AddCommGroup L] (e : L ≃ₗ[ℤ] ℤ) :
    TensorProduct ℤ L (L →ₗ[ℤ] ℤ) ≃ₗ[ℤ] ℤ :=
  LinearEquiv.ofLinear (contractRight ℤ L)
    (LinearMap.toSpanSingleton ℤ (TensorProduct ℤ L (L →ₗ[ℤ] ℤ))
      (TensorProduct.tmul ℤ (e.symm 1) e.toLinearMap))
    (LinearMap.ext_ring (by
      rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul, contractRight_apply,
        LinearMap.id_apply]
      exact e.apply_symm_apply 1))
    (TensorProduct.ext' fun x φ => by
      rw [LinearMap.comp_apply, contractRight_apply, LinearMap.toSpanSingleton_apply,
        LinearMap.id_apply]
      have hx : x = e x • e.symm 1 := by
        apply e.injective
        rw [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one]
      have hφ : φ = φ (e.symm 1) • e.toLinearMap := by
        apply LinearMap.ext
        intro z
        have hz : z = e z • e.symm 1 := by
          apply e.injective
          rw [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one]
        conv_lhs => rw [hz]
        rw [map_smul, LinearMap.smul_apply, LinearEquiv.coe_coe, smul_eq_mul, smul_eq_mul, mul_comm]
      have h3 : φ x = φ (e.symm 1) * e x := by
        conv_lhs => rw [hx]
        rw [map_smul, smul_eq_mul, mul_comm]
      have h4 : TensorProduct.tmul ℤ x φ = (φ (e.symm 1) * e x) •
          TensorProduct.tmul ℤ (e.symm 1) e.toLinearMap := by
        conv_lhs => rw [hx, hφ]
        rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul]
      rw [h4, h3])

theorem lineContract_tmul {L : Type} [AddCommGroup L] (e : L ≃ₗ[ℤ] ℤ) (l : L) (φ : L →ₗ[ℤ] ℤ) :
    lineContract e (TensorProduct.tmul ℤ l φ) = φ l := contractRight_apply _ _

theorem contract_step {Ls : Type} [AddCommGroup Ls] (e : Ls ≃ₗ[ℤ] ℤ) (φ : Ls →ₗ[ℤ] ℤ)
    (q : TensorProduct ℤ N0 Ls) :
    TensorProduct.rid ℤ N0 (TensorProduct.congr (LinearEquiv.refl ℤ N0) (lineContract e)
      (TensorProduct.assoc ℤ N0 Ls (Ls →ₗ[ℤ] ℤ) (TensorProduct.tmul ℤ q φ))) = lineEval φ q := by
  induction q using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, map_zero]
  | tmul n l =>
    rw [TensorProduct.assoc_tmul, TensorProduct.congr_tmul, TensorProduct.rid_tmul, lineEval_tmul,
      lineContract_tmul]
    rfl
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]

/-- Twisting a normal identification by the dual of the line of the closed stratum. -/
def twistDual {R Lt Ls : Type} [AddCommGroup R] [AddCommGroup Lt] [AddCommGroup Ls]
    (a : M ≃ₗ[ℤ] M0) (f : TensorProduct ℤ M0 Lt ≃ₗ[ℤ] R) (g : TensorProduct ℤ N0 Ls ≃ₗ[ℤ] R)
    (e : Ls ≃ₗ[ℤ] ℤ) (b : N ≃ₗ[ℤ] N0) :
    TensorProduct ℤ M (TensorProduct ℤ Lt (Ls →ₗ[ℤ] ℤ)) ≃ₗ[ℤ] N :=
  (TensorProduct.congr a (LinearEquiv.refl ℤ _)).trans
    ((TensorProduct.assoc ℤ M0 Lt (Ls →ₗ[ℤ] ℤ)).symm.trans
      ((TensorProduct.congr (f.trans g.symm) (LinearEquiv.refl ℤ _)).trans
        ((TensorProduct.assoc ℤ N0 Ls (Ls →ₗ[ℤ] ℤ)).trans
          ((TensorProduct.congr (LinearEquiv.refl ℤ N0) (lineContract e)).trans
            ((TensorProduct.rid ℤ N0).trans b.symm)))))

theorem twistDual_tmul {R Lt Ls : Type} [AddCommGroup R] [AddCommGroup Lt]
    [AddCommGroup Ls] (a : M ≃ₗ[ℤ] M0) (f : TensorProduct ℤ M0 Lt ≃ₗ[ℤ] R)
    (g : TensorProduct ℤ N0 Ls ≃ₗ[ℤ] R) (e : Ls ≃ₗ[ℤ] ℤ) (b : N ≃ₗ[ℤ] N0) (m : M) (x : Lt)
    (φ : Ls →ₗ[ℤ] ℤ) :
    twistDual a f g e b (TensorProduct.tmul ℤ m (TensorProduct.tmul ℤ x φ)) =
      b.symm (lineEval φ (g.symm (f (TensorProduct.tmul ℤ (a m) x)))) := by
  simp only [twistDual, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    TensorProduct.assoc_symm_tmul]
  exact congrArg b.symm (contract_step e φ _)

theorem lineEval_symm_comm {A A' R R' Ls : Type} [AddCommGroup A] [AddCommGroup A']
    [AddCommGroup R] [AddCommGroup R'] [AddCommGroup Ls]
    (g : TensorProduct ℤ A Ls ≃ₗ[ℤ] R) (g' : TensorProduct ℤ A' Ls ≃ₗ[ℤ] R') (fa : A ≃ₗ[ℤ] A')
    (fr : R ≃ₗ[ℤ] R')
    (hc : ∀ n l, g' (TensorProduct.tmul ℤ (fa n) l) = fr (g (TensorProduct.tmul ℤ n l)))
    (φ : Ls →ₗ[ℤ] ℤ) (r : R) : lineEval φ (g'.symm (fr r)) = fa (lineEval φ (g.symm r)) := by
  have h1 : ∀ q : TensorProduct ℤ A Ls,
      g' (TensorProduct.congr fa (LinearEquiv.refl ℤ Ls) q) = fr (g q) := by
    intro q
    induction q using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul n l => rw [TensorProduct.congr_tmul]; exact hc n l
    | add x y hx hy => simp only [map_add, hx, hy]
  have h2 : ∀ q : TensorProduct ℤ A Ls,
      lineEval φ (TensorProduct.congr fa (LinearEquiv.refl ℤ Ls) q) = fa (lineEval φ q) := by
    intro q
    induction q using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul n l =>
      rw [TensorProduct.congr_tmul, lineEval_tmul, lineEval_tmul]
      exact (map_zsmul fa (φ l) n).symm
    | add x y hx hy => simp only [map_add, hx, hy]
  have h3 : g'.symm (fr r) = TensorProduct.congr fa (LinearEquiv.refl ℤ Ls) (g.symm r) := by
    apply g'.injective
    rw [h1, g'.apply_symm_apply, g.apply_symm_apply]
  rw [h3, h2]

end Linear

/-- The stalk identification of a pulled back orientation sheaf, as a map of `ℤ`-modules. -/
def intFib {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (O : GA.OrientationSystem Y ℤ) (f : Z → Y) (hf : Continuous f) (z : Z) :
    (pbSystem O f hf).fiber z ≃ₗ[ℤ] O.fiber (f z) where
  toFun x := pbFib O f hf z x
  invFun y := (pbFib O f hf z).symm y
  left_inv x := (pbFib O f hf z).symm_apply_apply x
  right_inv y := (pbFib O f hf z).apply_symm_apply y
  map_add' x y := map_add (pbFib O f hf z) x y
  map_smul' n x := map_zsmul (pbFib O f hf z) n x

theorem secAlong_of_isSection {R Y : Type} [CommRing R] [TopologicalSpace Y]
    (O : GA.OrientationSystem Y R) (K : Set Y) (s : ∀ y : ↥K, O.fiber y.val)
    (h : GA.IsSection O K s) : SecAlong O id K s := by
  intro z
  obtain ⟨V, hz, a, e⟩ := h z
  exact ⟨V, a, V.1, V.2, hz, fun z' hz' => ⟨hz', e z' hz'⟩⟩

variable {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
  {ι : Type} [DecidableEq ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)

/-! ## Restriction to the boundary -/

/-- A cell-like stratification of a half space restricts to a cell-like stratification of its
boundary hyperplane. -/
theorem halfModel_boundary {T : Type} [PartialOrder T] {m : ℕ}
    (τ : Stratification (Set.Ici (0 : ℝ) × VFC.Rn m) T) (h : IsCellLike τ ((m : ℤ) + 1))
    (B : Set T) (hB : τ.boundary = B) :
    ∃ τ' : Stratification (VFC.Rn m) ↥B, τ'.boundary = ∅ ∧ (∀ s : ↥B, τ'.dim s = τ.dim s.val) ∧
      IsCellLike τ' (m : ℤ) ∧ ∀ w, (τ'.level w).val = τ.level (bdIncl m w) := by
  subst hB
  have hb : ∀ x, x ∈ boundarySet τ ↔ x.1.val = 0 := fun x => halfSpace_boundary h.1 x
  let g : VFC.Rn m ≃ₜ ↥(boundarySet τ) :=
    { toFun := fun w => ⟨bdIncl m w, (hb _).2 rfl⟩
      invFun := fun p => p.val.2
      left_inv := fun _ => rfl
      right_inv := fun p => Subtype.ext (Prod.ext (Subtype.ext ((hb p.val).1 p.property).symm) rfl)
      continuous_toFun := (continuous_bdIncl m).subtype_mk _
      continuous_invFun := continuous_snd.comp continuous_subtype_val }
  refine ⟨τ.restrictBoundary.pullback g g.continuous, rfl, fun _ => rfl, ?_, fun _ => rfl⟩
  have hc := cellLike_pullback τ.restrictBoundary ((m : ℤ) + 1 - 1) g g.isOpenEmbedding
    (cellLike_restrictBoundary τ _ h)
  rwa [add_sub_cancel_right] at hc

theorem boundary_slp (hbd : GA.BoundaryRestrictionValid SA.atlas) (I J : Finset ι) (h : I ⊆ J)
    (y : ↥(SA.atlas.charts.bd J)) (x : ↥(SA.atlas.charts.bd I))
    (hf : GA.Foot (GA.boundaryTransitions SA.atlas) I J y x) (hx : x.val ∈ SA.atlas.charts.reg I) :
    StratifiedLocalProjection SA.boundaryBaseStrata (GA.Atlas.ofPre (GA.boundaryPre SA.atlas) hbd)
      SA.boundaryChartLevel I J y := by
  classical
  have hf' := (GA.foot_boundary_iff SA.atlas y x).1 hf
  rcases SA.stratified_lifts I J h y.val x.val hf' hx with
    ⟨m, hm, e, hye, he, -⟩ | ⟨m, hm, e, hye, _, he, τ, hτb, hτd, hτc, hlev⟩
  · exact absurd y.property (he y.val hye).2
  obtain ⟨τ', hb', hd', hc', hl'⟩ := halfModel_boundary τ hτc _ hτb
  let κ : VFC.Rn m × GA.E SA.atlas.lab (J \ I) →
      (Set.Ici (0 : ℝ) × VFC.Rn m) × GA.E SA.atlas.lab (J \ I) := Prod.map (bdIncl m) id
  have hκ : ∀ p, p ∈ range κ ↔ p.1.1.val = 0 := by
    intro p
    constructor
    · rintro ⟨q, rfl⟩
      rfl
    · intro hp
      obtain ⟨w, hw⟩ := (mem_range_bdIncl m p.1).2 hp
      exact ⟨(w, p.2), Prod.ext hw rfl⟩
  obtain ⟨e', hs', he'⟩ := exists_subChart e (SA.atlas.charts.bd J) κ
    ((isInducing_bdIncl m).prodMap IsInducing.id) ((bdIncl_injective m).prodMap injective_id)
    (fun z hz => (he z hz).2.trans (hκ _).symm) y hye
  refine Or.inl ⟨m, ?_, e', ?_, ?_, τ', ?_, ?_, hc', ?_⟩
  · show (m : ℤ) = d - 1 + (GA.dimE SA.atlas.lab I : ℤ)
    omega
  · rw [hs']
    exact hye
  · intro z hz
    rw [hs'] at hz
    have h1 : κ (e' z) = e z.val := he' z hz
    have h2 : (e' z).2 = (e z.val).2 := congrArg Prod.snd h1
    exact ⟨h2.trans (he z.val hz).1, Set.not_mem_empty z⟩
  · exact hb'
  · intro s
    exact (hd' s).trans (hτd s.val)
  · intro z hz
    rw [hs'] at hz
    have h1 : κ (e' z) = e z.val := he' z hz
    have h2 : bdIncl m (e' z).1 = (e z.val).1 := congrArg Prod.fst h1
    apply Subtype.ext
    show SA.chartLevel J z.val = (τ'.level (e' z).1).val
    rw [hl', h2]
    exact hlev z.val hz

section BoundaryOrientations

variable (hbd : GA.BoundaryRestrictionValid SA.atlas)

/-- The restricted atlas on `∂X`. -/
abbrev bdAtlas : GA.Atlas ↥SA.atlas.boundary ι (d - 1) :=
  GA.Atlas.ofPre (GA.boundaryPre SA.atlas) hbd

def bdReg (I : Finset ι) (y : (bdAtlas SA hbd).Regular I) : SA.atlas.Regular I :=
  ⟨(show ↥(SA.atlas.charts.bd I) from y.val).val, y.property⟩

theorem continuous_bdReg (I : Finset ι) : Continuous (bdReg SA hbd I) :=
  Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _

def bdStr (I : Finset ι) (s : ↥SA.baseStrata.boundary)
    (y : ↥(regClosedStratum (bdAtlas SA hbd) SA.boundaryChartLevel I s)) :
    ↥(regClosedStratum SA.atlas SA.chartLevel I s.val) :=
  ⟨bdReg SA hbd I y.val, y.property⟩

theorem continuous_bdStr (I : Finset ι) (s : ↥SA.baseStrata.boundary) :
    Continuous (bdStr SA hbd I s) :=
  Continuous.subtype_mk ((continuous_bdReg SA hbd I).comp continuous_subtype_val) _

def bdRegOrient (I : Finset ι) : GA.OrientationSystem ((bdAtlas SA hbd).Regular I) ℤ :=
  pbSystem (SA.normalCompat.regOrient I) (bdReg SA hbd I) (continuous_bdReg SA hbd I)

def bdStratumOrient (I : Finset ι) (s : ↥SA.baseStrata.boundary) :
    GA.OrientationSystem ↥(regClosedStratum (bdAtlas SA hbd) SA.boundaryChartLevel I s) ℤ :=
  pbSystem (SA.normalCompat.stratumOrient I s.val) (bdStr SA hbd I s)
    (continuous_bdStr SA hbd I s)

def bdRegFib (I : Finset ι) (y : (bdAtlas SA hbd).Regular I) :
    (bdRegOrient SA hbd I).fiber y ≃ₗ[ℤ]
      (SA.normalCompat.regOrient I).fiber (bdReg SA hbd I y) :=
  intFib (SA.normalCompat.regOrient I) (bdReg SA hbd I) (continuous_bdReg SA hbd I) y

def bdStrFib (I : Finset ι) (s : ↥SA.baseStrata.boundary)
    (y : ↥(regClosedStratum (bdAtlas SA hbd) SA.boundaryChartLevel I s)) :
    (bdStratumOrient SA hbd I s).fiber y ≃ₗ[ℤ]
      (SA.normalCompat.stratumOrient I s.val).fiber (bdStr SA hbd I s y) :=
  intFib (SA.normalCompat.stratumOrient I s.val) (bdStr SA hbd I s) (continuous_bdStr SA hbd I s) y

def bdBoundaryIso (I : Finset ι) (s t : ↥SA.baseStrata.boundary) (hst : s ≤ t)
    (hdim : SA.baseStrata.dim t.val = SA.baseStrata.dim s.val + 1)
    (y : ↥(regClosedStratum (bdAtlas SA hbd) SA.boundaryChartLevel I s)) :
    (bdStratumOrient SA hbd I t).fiber ⟨y.val, le_trans y.property hst⟩ ≃ₗ[ℤ]
      (bdStratumOrient SA hbd I s).fiber y :=
  conjEquiv (bdStrFib SA hbd I t ⟨y.val, le_trans y.property hst⟩)
    (SA.normalCompat.boundaryIso I (s := s.val) (t := t.val) hst hdim (bdStr SA hbd I s y))
    (bdStrFib SA hbd I s y)

def bdFootRegIso (I J : Finset ι) (y : (bdAtlas SA hbd).Regular J)
    (x : (bdAtlas SA hbd).Regular I)
    (hf : GA.Foot SA.atlas.transitions I J (bdReg SA hbd J y).val (bdReg SA hbd I x).val) :
    (bdRegOrient SA hbd I).fiber x ≃ₗ[ℤ] (bdRegOrient SA hbd J).fiber y :=
  conjEquiv (bdRegFib SA hbd I x)
    (SA.normalCompat.footRegIso I J (bdReg SA hbd J y) (bdReg SA hbd I x) hf)
    (bdRegFib SA hbd J y)

def bdFootStratumIso (I J : Finset ι) (s : ↥SA.baseStrata.boundary)
    (y : ↥(regClosedStratum (bdAtlas SA hbd) SA.boundaryChartLevel J s))
    (x : ↥(regClosedStratum (bdAtlas SA hbd) SA.boundaryChartLevel I s))
    (hf : GA.Foot SA.atlas.transitions I J (bdStr SA hbd J s y).val.val
      (bdStr SA hbd I s x).val.val) :
    (bdStratumOrient SA hbd I s).fiber x ≃ₗ[ℤ] (bdStratumOrient SA hbd J s).fiber y :=
  conjEquiv (bdStrFib SA hbd I s x)
    (SA.normalCompat.footStratumIso I J s.val (bdStr SA hbd J s y) (bdStr SA hbd I s x) hf)
    (bdStrFib SA hbd J s y)

def bdNormalIso (I : Finset ι) (s : ↥SA.baseStrata.boundary)
    (y : ↥(regClosedStratum (bdAtlas SA hbd) SA.boundaryChartLevel I s)) :
    TensorProduct ℤ ((bdStratumOrient SA hbd I s).fiber y)
        ((SA.orientData.twistBoundary SA.baseStrata.boundary).line s).carrier ≃ₗ[ℤ]
      (bdRegOrient SA hbd I).fiber y.val :=
  twistRight (L := (SA.orientData.line s.val).carrier) (bdStrFib SA hbd I s y)
    (SA.normalCompat.normalIso I s.val (bdStr SA hbd I s y)) (bdRegFib SA hbd I y.val)

theorem bdNormalIso_tmul (I : Finset ι) (s : ↥SA.baseStrata.boundary)
    (y : ↥(regClosedStratum (bdAtlas SA hbd) SA.boundaryChartLevel I s))
    (ω : (bdStratumOrient SA hbd I s).fiber y) (a : (SA.orientData.line s.val).carrier) (n : ℤ) :
    bdNormalIso SA hbd I s y (TensorProduct.tmul ℤ ω
        (TensorProduct.tmul ℤ a n : TensorProduct ℤ (SA.orientData.line s.val).carrier ℤ)) =
      (bdRegFib SA hbd I y.val).symm (LinearMap.lsmul ℤ _ n
        (SA.normalCompat.normalIso I s.val (bdStr SA hbd I s y)
          (TensorProduct.tmul ℤ (bdStrFib SA hbd I s y ω) a))) :=
  twistRight_tmul _ _ _ _ _ _

theorem bd_sections (I : Finset ι) (s : ↥SA.baseStrata.boundary)
    (K : Set ↥(regClosedStratum (bdAtlas SA hbd) SA.boundaryChartLevel I s))
    (sec : ∀ y : ↥K, (bdStratumOrient SA hbd I s).fiber y.val)
    (v : TensorProduct ℤ (SA.orientData.line s.val).carrier ℤ)
    (h : GA.IsSection (bdStratumOrient SA hbd I s) K sec) :
    SecAlong (bdRegOrient SA hbd I)
      (Subtype.val : ↥(regClosedStratum (bdAtlas SA hbd) SA.boundaryChartLevel I s) →
        (bdAtlas SA hbd).Regular I) K
      (fun z => bdNormalIso SA hbd I s z.val (TensorProduct.tmul ℤ (sec z) v)) := by
  have h0 : SecAlong (SA.normalCompat.stratumOrient I s.val) (bdStr SA hbd I s) K
      (fun z => bdStrFib SA hbd I s z.val (sec z)) :=
    (secAlong_pb (j := id) (bdStr SA hbd I s) (continuous_bdStr SA hbd I s)
      (SA.normalCompat.stratumOrient I s.val) continuous_id sec).1
      (secAlong_of_isSection _ K sec h)
  refine (secAlong_pb (bdReg SA hbd I) (continuous_bdReg SA hbd I) (SA.normalCompat.regOrient I)
    continuous_subtype_val _).2 ?_
  show SecAlong (SA.normalCompat.regOrient I) (fun z => (bdStr SA hbd I s z).val) K
    (fun z => bdRegFib SA hbd I z.val.val
      (bdNormalIso SA hbd I s z.val (TensorProduct.tmul ℤ (sec z) v)))
  induction v using TensorProduct.induction_on with
  | zero =>
    exact secAlong_congr secAlong_zero fun z => by
      simp only [TensorProduct.tmul_zero, map_zero]
  | tmul a n =>
    refine secAlong_congr (secAlong_smul n (normal_secAlong SA.normalCompat I s.val
      (bdStr SA hbd I s) K (continuous_bdStr SA hbd I s) _ a h0)) fun z => ?_
    rw [bdNormalIso_tmul, LinearEquiv.apply_symm_apply]
    exact (int_smul_eq_zsmul _ n _).symm
  | add v w hv hw =>
    refine secAlong_congr (secAlong_add hv hw) fun z => ?_
    show bdRegFib SA hbd I z.val.val (bdNormalIso SA hbd I s z.val
      (TensorProduct.tmul ℤ (sec z) (v + w))) = _
    rw [TensorProduct.tmul_add]
    exact (congrArg (bdRegFib SA hbd I z.val.val) (map_add _ _ _)).trans (map_add _ _ _)

theorem bd_foot_compat (I J : Finset ι) (s : ↥SA.baseStrata.boundary)
    (y : ↥(regClosedStratum (bdAtlas SA hbd) SA.boundaryChartLevel J s))
    (x : ↥(regClosedStratum (bdAtlas SA hbd) SA.boundaryChartLevel I s))
    (hf : GA.Foot SA.atlas.transitions I J (bdStr SA hbd J s y).val.val
      (bdStr SA hbd I s x).val.val)
    (ω : (bdStratumOrient SA hbd I s).fiber x)
    (v : TensorProduct ℤ (SA.orientData.line s.val).carrier ℤ) :
    bdNormalIso SA hbd J s y (TensorProduct.tmul ℤ (bdFootStratumIso SA hbd I J s y x hf ω) v) =
      bdFootRegIso SA hbd I J y.val x.val hf
        (bdNormalIso SA hbd I s x (TensorProduct.tmul ℤ ω v)) := by
  induction v using TensorProduct.induction_on with
  | zero =>
    show bdNormalIso SA hbd J s y (TensorProduct.tmul ℤ _ 0) =
      bdFootRegIso SA hbd I J y.val x.val hf
        (bdNormalIso SA hbd I s x (TensorProduct.tmul ℤ ω 0))
    rw [TensorProduct.tmul_zero, TensorProduct.tmul_zero]
    exact (map_zero (bdNormalIso SA hbd J s y)).trans
      (((congrArg (bdFootRegIso SA hbd I J y.val x.val hf)
        (map_zero (bdNormalIso SA hbd I s x))).trans (map_zero _)).symm)
  | tmul a n =>
    refine (bdNormalIso_tmul SA hbd J s y _ a n).trans ?_
    refine Eq.trans ?_ (congrArg (bdFootRegIso SA hbd I J y.val x.val hf)
      (bdNormalIso_tmul SA hbd I s x ω a n)).symm
    refine congrArg (bdRegFib SA hbd J y.val).symm ?_
    refine Eq.trans ?_ (congrArg (SA.normalCompat.footRegIso I J (bdReg SA hbd J y.val)
      (bdReg SA hbd I x.val) hf) (LinearEquiv.apply_symm_apply _ _)).symm
    refine Eq.trans ?_ (map_smul (SA.normalCompat.footRegIso I J (bdReg SA hbd J y.val)
      (bdReg SA hbd I x.val) hf) n _).symm
    refine congrArg (LinearMap.lsmul ℤ _ n) ?_
    have h1 : bdStrFib SA hbd J s y (bdFootStratumIso SA hbd I J s y x hf ω) =
        SA.normalCompat.footStratumIso I J s.val (bdStr SA hbd J s y) (bdStr SA hbd I s x) hf
          (bdStrFib SA hbd I s x ω) := conjEquiv_mid _ _ _ _
    rw [h1]
    exact SA.normalCompat.foot_compat I J s.val (bdStr SA hbd J s y) (bdStr SA hbd I s x) hf
      (bdStrFib SA hbd I s x ω) a
  | add v w hv hw =>
    show bdNormalIso SA hbd J s y (TensorProduct.tmul ℤ _ (v + w)) =
      bdFootRegIso SA hbd I J y.val x.val hf
        (bdNormalIso SA hbd I s x (TensorProduct.tmul ℤ ω (v + w)))
    rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
    refine (map_add (bdNormalIso SA hbd J s y) _ _).trans ?_
    refine (congrArg₂ (· + ·) hv hw).trans ?_
    exact ((congrArg (bdFootRegIso SA hbd I J y.val x.val hf)
      (map_add (bdNormalIso SA hbd I s x) _ _)).trans (map_add _ _ _)).symm

theorem bd_diagram (I : Finset ι) (s t : ↥SA.baseStrata.boundary) (hst : s ≤ t)
    (hdim : SA.baseStrata.dim t.val = SA.baseStrata.dim s.val + 1)
    (y : ↥(regClosedStratum (bdAtlas SA hbd) SA.boundaryChartLevel I s))
    (ω : (bdStratumOrient SA hbd I s).fiber y)
    (v : TensorProduct ℤ (SA.orientData.line s.val).carrier ℤ) :
    bdNormalIso SA hbd I t ⟨y.val, le_trans y.property hst⟩
        (TensorProduct.tmul ℤ ((bdBoundaryIso SA hbd I s t hst hdim y).symm ω)
          (TensorProduct.congr (SA.orientData.coboundary (s := s.val) (t := t.val) hst hdim)
            (LinearEquiv.refl ℤ ℤ) v)) =
      bdNormalIso SA hbd I s y (TensorProduct.tmul ℤ ω v) := by
  induction v using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, TensorProduct.tmul_zero, TensorProduct.tmul_zero]
    exact (map_zero (bdNormalIso SA hbd I t _)).trans (map_zero (bdNormalIso SA hbd I s y)).symm
  | tmul a n =>
    rw [TensorProduct.congr_tmul]
    refine (bdNormalIso_tmul SA hbd I t _ _ _ n).trans ?_
    refine Eq.trans ?_ (bdNormalIso_tmul SA hbd I s y ω a n).symm
    refine congrArg (bdRegFib SA hbd I y.val).symm (congrArg (LinearMap.lsmul ℤ _ n) ?_)
    have h1 : bdStrFib SA hbd I t ⟨y.val, le_trans y.property hst⟩
          ((bdBoundaryIso SA hbd I s t hst hdim y).symm ω) =
        (SA.normalCompat.boundaryIso I (s := s.val) (t := t.val) hst hdim
          (bdStr SA hbd I s y)).symm (bdStrFib SA hbd I s y ω) := conjEquiv_symm_mid _ _ _ _
    rw [h1]
    exact SA.normalCompat.diagram_611 I (s := s.val) (t := t.val) hst hdim (bdStr SA hbd I s y)
      (bdStrFib SA hbd I s y ω) a
  | add v w hv hw =>
    rw [map_add, TensorProduct.tmul_add, TensorProduct.tmul_add]
    refine (map_add (bdNormalIso SA hbd I t _) _ _).trans ?_
    exact (congrArg₂ (· + ·) hv hw).trans (map_add (bdNormalIso SA hbd I s y) _ _).symm

/-- The normal orientation compatibility of the boundary atlas, twisted by `o_ℝ`. -/
def boundaryCompat : NormalOrientationCompatibility SA.boundaryBaseStrata (bdAtlas SA hbd)
    SA.boundaryChartLevel (SA.orientData.twistBoundary SA.baseStrata.boundary) where
  regOrient := bdRegOrient SA hbd
  stratumOrient := bdStratumOrient SA hbd
  boundaryIso I s t hst hdim y := bdBoundaryIso SA hbd I s t hst hdim y
  footRegIso I J y x hf :=
    bdFootRegIso SA hbd I J y x ((GA.foot_boundary_iff SA.atlas y.val x.val).1 hf)
  footStratumIso I J s y x hf :=
    bdFootStratumIso SA hbd I J s y x ((GA.foot_boundary_iff SA.atlas y.val.val x.val.val).1 hf)
  normalIso := bdNormalIso SA hbd
  normalIso_sections I s K sec v h := by
    refine isSection_image IsInducing.subtypeVal (bd_sections SA hbd I s K sec v h) _ fun z => ?_
    have key : ∀ (y : ↥K) (hy : y.val.val = z.val.val),
        (hy ▸ bdNormalIso SA hbd I s y.val (TensorProduct.tmul ℤ (sec y) v) :
          (bdRegOrient SA hbd I).fiber z.val.val) =
        bdNormalIso SA hbd I s z.val (TensorProduct.tmul ℤ (sec z) v) := by
      intro y hy
      have : y = z := Subtype.ext (Subtype.ext hy)
      subst this
      rfl
    exact key _ _
  foot_compat I J s y x hf ω v :=
    bd_foot_compat SA hbd I J s y x ((GA.foot_boundary_iff SA.atlas y.val.val x.val.val).1 hf) ω v
  diagram_611 I s t hst hdim y ω v := bd_diagram SA hbd I s t hst hdim y ω v
  boundaryIso_anticomm I s t₁ t₂ w h₁ h₁' h₂ h₂' d₁ d₁' d₂ d₂' hne y θ := by
    have hne' : t₁.val ≠ t₂.val := fun h => hne (Subtype.ext h)
    have key := SA.normalCompat.boundaryIso_anticomm I (s := s.val) (t₁ := t₁.val)
      (t₂ := t₂.val) (w := w.val) h₁ h₁' h₂ h₂' d₁ d₁' d₂ d₂' hne' (bdStr SA hbd I s y)
      (bdStrFib SA hbd I w ⟨y.val, le_trans y.property (le_trans h₁ h₁')⟩ θ)
    show (bdStrFib SA hbd I s y).symm (SA.normalCompat.boundaryIso I h₁ d₁ (bdStr SA hbd I s y)
        (bdStrFib SA hbd I t₁ ⟨y.val, le_trans y.property h₁⟩
          ((bdStrFib SA hbd I t₁ ⟨y.val, le_trans y.property h₁⟩).symm
            (SA.normalCompat.boundaryIso I h₁' d₁'
              (bdStr SA hbd I t₁ ⟨y.val, le_trans y.property h₁⟩)
              (bdStrFib SA hbd I w ⟨y.val, le_trans y.property (le_trans h₁ h₁')⟩ θ))))) =
      -(bdStrFib SA hbd I s y).symm (SA.normalCompat.boundaryIso I h₂ d₂ (bdStr SA hbd I s y)
        (bdStrFib SA hbd I t₂ ⟨y.val, le_trans y.property h₂⟩
          ((bdStrFib SA hbd I t₂ ⟨y.val, le_trans y.property h₂⟩).symm
            (SA.normalCompat.boundaryIso I h₂' d₂'
              (bdStr SA hbd I t₂ ⟨y.val, le_trans y.property h₂⟩)
              (bdStrFib SA hbd I w ⟨y.val, le_trans y.property (le_trans h₁ h₁')⟩ θ)))))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact (congrArg (bdStrFib SA hbd I s y).symm key).trans (map_neg _ _)

end BoundaryOrientations

theorem boundary_restriction :
    StratifiedAtlas.BoundaryStratifiedRestrictionStatement (SA := SA) := by
  refine ⟨GA.boundaryRestrictionValid SA.atlas, ?_⟩
  intro A'
  exact ⟨fun I J h y x hf hx => boundary_slp SA _ I J h y x hf hx,
    ⟨boundaryCompat SA (GA.boundaryRestrictionValid SA.atlas)⟩⟩

/-! ## Restriction to a closed stratum -/

section Closed

variable (s : S)

theorem cl_foot_iff {I J : Finset ι} (y : ↥(SA.chartClosedSet s J))
    (x : ↥(SA.chartClosedSet s I)) :
    GA.Foot (SA.closedStratumTransitions s) I J y x ↔
      GA.Foot SA.atlas.transitions I J y.val x.val := by
  constructor
  · rintro ⟨h, z, hψ⟩
    exact ⟨h, z, congrArg Subtype.val hψ⟩
  · rintro ⟨h, z, hψ⟩
    exact ⟨h, z, Subtype.ext hψ⟩

theorem cl_compatible : GA.Compatible (SA.closedStratumTransitions s) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := SA.atlas.compatible
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I (x : ↥(SA.chartClosedSet s I)) (y : ↥(SA.chartClosedSet s I))
    rw [cl_foot_iff]
    exact (c1 I x.val y.val).trans Subtype.ext_iff.symm
  · intro I J K hIJ hJK (z : ↥(SA.chartClosedSet s K)) (x : ↥(SA.chartClosedSet s I))
    rw [cl_foot_iff, c2 I J K hIJ hJK z.val x.val]
    constructor
    · rintro ⟨y', hy1, hy2⟩
      have hle : SA.chartLevel J y' ≤ s := by
        rw [SA.agree.2.2 I J y' x.val hy2]
        exact x.property
      exact ⟨⟨y', hle⟩, (cl_foot_iff SA s z ⟨y', hle⟩).2 hy1,
        (cl_foot_iff SA s ⟨y', hle⟩ x).2 hy2⟩
    · rintro ⟨y, hy1, hy2⟩
      exact ⟨_, (cl_foot_iff SA s z y).1 hy1, (cl_foot_iff SA s y x).1 hy2⟩
  · intro I J h (y : ↥(SA.chartClosedSet s J)) (x : ↥(SA.chartClosedSet s I)) hf a
    exact c3 I J h y.val x.val ((cl_foot_iff SA s y x).1 hf) a
  · intro I
    exact Set.eq_univ_of_forall fun (x : ↥(SA.chartClosedSet s I)) =>
      (Set.ext_iff.1 (c4 I) x.val).2 (Set.mem_univ _)
  · intro I J K hIJ hIK
    ext (x : ↥(SA.chartClosedSet s I))
    exact Set.ext_iff.1 (c5 I J K hIJ hIK) x.val
  · intro I J K hJK (y : ↥(SA.chartClosedSet s J)) (x : ↥(SA.chartClosedSet s I)) hf
    exact c6 I J K hJK y.val x.val ((cl_foot_iff SA s y x).1 hf)
  · intro I J (y : ↥(SA.chartClosedSet s J)) (x : ↥(SA.chartClosedSet s I)) hf
    have h := SA.agree.2.2 I J y.val x.val ((cl_foot_iff SA s y x).1 hf)
    show SA.chartLevel J y.val < s ↔ SA.chartLevel I x.val < s
    rw [h]

theorem cl_covering (x : ↥(closedStratum SA.baseStrata s)) :
    ∃ (I : Finset ι) (y : (SA.closedStratumCharts s).space I),
      y ∈ (SA.closedStratumCharts s).reg I ∧
        GA.Foot (SA.closedStratumTransitions s) ∅ I y ((SA.closedStratumPre s).base x) := by
  obtain ⟨I, y, hy, hf⟩ := SA.atlas.covering x.val
  have hle : SA.chartLevel I y ≤ s := by
    rw [SA.agree.2.2 ∅ I y _ hf, SA.agree.2.1]
    exact x.property
  exact ⟨I, ⟨y, hle⟩, hy, (cl_foot_iff SA s ⟨y, hle⟩ _).2 hf⟩

/-- The stratified local model of the closed stratum atlas. -/
def ClModel (I J : Finset ι) (y : ↥(SA.chartClosedSet s J)) : Prop :=
  (∃ m : ℕ, (m : ℤ) = SA.baseStrata.dim s + (GA.dimE SA.atlas.lab I : ℤ) ∧
    ∃ e : PartialHomeomorph ↥(SA.chartClosedSet s J) (VFC.Rn m × GA.E SA.atlas.lab (J \ I)),
      y ∈ e.source ∧
      (∀ z ∈ e.source, (e z).2 = GA.added (SA.closedStratumCharts s) I J z ∧
        z ∉ SA.chartClosedBd s J) ∧
      ∃ τ : Stratification (VFC.Rn m) {t : S // t ≤ s},
        τ.boundary = (SA.baseStrata.restrictClosed s).boundary ∧
        (∀ t, τ.dim t = (SA.baseStrata.restrictClosed s).dim t + (GA.dimE SA.atlas.lab I : ℤ)) ∧
        IsCellLike τ (m : ℤ) ∧
        ∀ z ∈ e.source, SA.closedStratumChartLevel s J z = τ.level (e z).1) ∨
  (∃ m : ℕ, (m : ℤ) + 1 = SA.baseStrata.dim s + (GA.dimE SA.atlas.lab I : ℤ) ∧
    ∃ e : PartialHomeomorph ↥(SA.chartClosedSet s J)
        ((Set.Ici (0 : ℝ) × VFC.Rn m) × GA.E SA.atlas.lab (J \ I)),
      y ∈ e.source ∧ y ∈ SA.chartClosedBd s J ∧
      (∀ z ∈ e.source, (e z).2 = GA.added (SA.closedStratumCharts s) I J z ∧
        (z ∈ SA.chartClosedBd s J ↔ (e z).1.1.val = 0)) ∧
      ∃ τ : Stratification (Set.Ici (0 : ℝ) × VFC.Rn m) {t : S // t ≤ s},
        τ.boundary = (SA.baseStrata.restrictClosed s).boundary ∧
        (∀ t, τ.dim t = (SA.baseStrata.restrictClosed s).dim t + (GA.dimE SA.atlas.lab I : ℤ)) ∧
        IsCellLike τ ((m : ℤ) + 1) ∧
        ∀ z ∈ e.source, SA.closedStratumChartLevel s J z = τ.level (e z).1)

/-- A local model of `A` whose stratification is cell-like restricts to the closed stratum. -/
theorem clModel_of_chart {N : Type} [TopologicalSpace N] (I J : Finset ι)
    (y : ↥(SA.chartClosedSet s J))
    (e : PartialHomeomorph (SA.atlas.charts.space J) (N × GA.E SA.atlas.lab (J \ I)))
    (hye : y.val ∈ e.source) (hadd : ∀ z ∈ e.source, (e z).2 = GA.added SA.atlas.charts I J z)
    (τ : Stratification N S) (n : ℤ) (hτc : IsCellLike τ n)
    (hτd : ∀ t, τ.dim t = SA.baseStrata.dim t + (GA.dimE SA.atlas.lab I : ℤ))
    (hlev : ∀ z ∈ e.source, SA.chartLevel J z = τ.level (e z).1) : ClModel SA s I J y := by
  have hn0 : τ.level (e y.val).1 ≤ s := by
    rw [← hlev y.val hye]
    exact y.property
  let p : ↥(closedStratum τ s) := ⟨(e y.val).1, hn0⟩
  have key : ∀ (N' : Type) [TopologicalSpace N'] (φ : N' → ↥(closedStratum τ s))
      (hφ : IsOpenEmbedding φ) (w0 : N'), φ w0 = p →
      ∃ e2 : PartialHomeomorph ↥(SA.chartClosedSet s J) (N' × GA.E SA.atlas.lab (J \ I)),
        y ∈ e2.source ∧ ∀ z ∈ e2.source,
          (e2 z).2 = GA.added (SA.closedStratumCharts s) I J z ∧
          SA.closedStratumChartLevel s J z =
            ((τ.restrictClosed s).pullback φ hφ.continuous).level (e2 z).1 ∧
          (z ∈ SA.chartClosedBd s J ↔ τ.level (φ (e2 z).1).val < s) := by
    intro N' _ φ hφ w0 h0
    obtain ⟨V, hV, hVr⟩ := isOpen_induced_iff.1 hφ.isOpen_range
    let e1 := e.trans (PartialHomeomorph.ofSet
      (V ×ˢ (univ : Set (GA.E SA.atlas.lab (J \ I)))) (hV.prod isOpen_univ))
    have hsrc : ∀ z, z ∈ e1.source ↔ z ∈ e.source ∧ (e z).1 ∈ V := by
      intro z
      rw [PartialHomeomorph.trans_source]
      exact and_congr_right fun _ => ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩
    let ι2 : N' × GA.E SA.atlas.lab (J \ I) → N × GA.E SA.atlas.lab (J \ I) :=
      Prod.map (fun w => (φ w).val) id
    have hι : IsInducing ι2 := (IsInducing.subtypeVal.comp hφ.isInducing).prodMap IsInducing.id
    have hinj : Injective ι2 := (Subtype.val_injective.comp hφ.injective).prodMap injective_id
    have hmem : ∀ z ∈ e1.source, z ∈ SA.chartClosedSet s J ↔ e1 z ∈ range ι2 := by
      intro z hz
      obtain ⟨hz1, hzV⟩ := (hsrc z).1 hz
      show SA.chartLevel J z ≤ s ↔ e z ∈ range ι2
      rw [hlev z hz1]
      constructor
      · intro hle
        have : (⟨(e z).1, hle⟩ : ↥(closedStratum τ s)) ∈ range φ := by
          rw [← hVr]
          exact hzV
        obtain ⟨w, hw⟩ := this
        exact ⟨(w, (e z).2), Prod.ext (congrArg Subtype.val hw) rfl⟩
      · rintro ⟨q, hq⟩
        rw [← hq]
        exact (φ q.1).property
    have hye1 : y.val ∈ e1.source := by
      refine (hsrc _).2 ⟨hye, ?_⟩
      have : p ∈ range φ := ⟨w0, h0⟩
      rw [← hVr] at this
      exact this
    obtain ⟨e2, hs2, he2⟩ := exists_subChart e1 (SA.chartClosedSet s J) ι2 hι hinj hmem y hye1
    refine ⟨e2, by rw [hs2]; exact hye1, fun z hz => ?_⟩
    rw [hs2] at hz
    have h1 : ι2 (e2 z) = e z.val := he2 z hz
    have h1a : (φ (e2 z).1).val = (e z.val).1 := congrArg Prod.fst h1
    have h1b : (e2 z).2 = (e z.val).2 := congrArg Prod.snd h1
    have hz1 : z.val ∈ e.source := ((hsrc _).1 hz).1
    refine ⟨h1b.trans (hadd _ hz1), Subtype.ext ?_, ?_⟩
    · show SA.chartLevel J z.val = τ.level (φ (e2 z).1).val
      rw [h1a]
      exact hlev _ hz1
    · show SA.chartLevel J z.val < s ↔ τ.level (φ (e2 z).1).val < s
      rw [h1a, hlev _ hz1]
  have hcl := cellLike_restrictClosed τ n s hτc
  rcases (hτc.2 s).2 p with ⟨_, m, hm, c, hpc, hc⟩ | ⟨hpB, m, hm, c, hpc, hc⟩
  · haveI : Nonempty ↥(closedStratum τ s) := ⟨p⟩
    obtain ⟨ψ, hψ, hψ0, hψr⟩ := exists_ballEmb c.open_target (c.map_source hpc)
    have hφ : IsOpenEmbedding (fun w => c.symm (ψ w)) := symm_comp_isOpenEmbedding c ψ hψ hψr
    have h0 : c.symm (ψ 0) = p := by rw [hψ0]; exact c.left_inv hpc
    obtain ⟨e2, hy2, h2⟩ := key (VFC.Rn m) (fun w => c.symm (ψ w)) hφ 0 h0
    have hnB : ∀ w, ¬ τ.level (c.symm (ψ w)).val < s := fun w hw =>
      hc (c.symm (ψ w)) (c.map_target (hψr ⟨w, rfl⟩)) hw
    refine Or.inl ⟨m, hm.trans (hτd s), e2, hy2,
      fun z hz => ⟨(h2 z hz).1, fun hb => hnB _ ((h2 z hz).2.2.1 hb)⟩,
      (τ.restrictClosed s).pullback _ hφ.continuous, rfl, fun t => hτd t.val, ?_,
      fun z hz => (h2 z hz).2.1⟩
    rw [hm]
    exact cellLike_pullback _ _ _ hφ hcl
  · have hpt : c p ∈ c.target := c.map_source hpc
    have hp0 : (c p).1.val = 0 := (hc p hpc).1 hpB
    have hpb : bdIncl m (c p).2 = c p := Prod.ext (Subtype.ext hp0.symm) rfl
    have hpt' : bdIncl m (c p).2 ∈ c.target := by rw [hpb]; exact hpt
    obtain ⟨ψ, hψ, hψ0, hψr, hψz⟩ := exists_halfEmb c.open_target (c p).2 hpt'
    have hφ : IsOpenEmbedding (fun w => c.symm (ψ w)) := symm_comp_isOpenEmbedding c ψ hψ hψr
    have h0 : c.symm (ψ (bdIncl m 0)) = p := by rw [hψ0, hpb]; exact c.left_inv hpc
    obtain ⟨e2, hy2, h2⟩ := key (Set.Ici (0 : ℝ) × VFC.Rn m) (fun w => c.symm (ψ w)) hφ
      (bdIncl m 0) h0
    have hB : ∀ w, τ.level (c.symm (ψ w)).val < s ↔ w.1.val = 0 := fun w => by
      have hw : ψ w ∈ c.target := hψr ⟨w, rfl⟩
      have h := hc (c.symm (ψ w)) (c.map_target hw)
      rw [c.right_inv hw] at h
      exact h.trans (hψz w)
    have hybd : y ∈ SA.chartClosedBd s J := by
      show SA.chartLevel J y.val < s
      rw [hlev _ hye]
      exact hpB
    refine Or.inr ⟨m, hm.trans (hτd s), e2, hy2, hybd,
      fun z hz => ⟨(h2 z hz).1, (h2 z hz).2.2.trans (hB _)⟩,
      (τ.restrictClosed s).pullback _ hφ.continuous, rfl, fun t => hτd t.val, ?_,
      fun z hz => (h2 z hz).2.1⟩
    rw [hm]
    exact cellLike_pullback _ _ _ hφ hcl

theorem cl_model (I J : Finset ι) (h : I ⊆ J) (y : ↥(SA.chartClosedSet s J))
    (x : ↥(SA.chartClosedSet s I)) (hf : GA.Foot (SA.closedStratumTransitions s) I J y x)
    (hx : x.val ∈ SA.atlas.charts.reg I) : ClModel SA s I J y := by
  have hf' := (cl_foot_iff SA s y x).1 hf
  rcases SA.stratified_lifts I J h y.val x.val hf' hx with
    ⟨m, _, e, hye, he, τ, _, hτd, hτc, hlev⟩ | ⟨m, _, e, hye, _, he, τ, _, hτd, hτc, hlev⟩
  · exact clModel_of_chart SA s I J y e hye (fun z hz => (he z hz).1) τ _ hτc hτd hlev
  · exact clModel_of_chart SA s I J y e hye (fun z hz => (he z hz).1) τ _ hτc hτd hlev

theorem cl_valid : (SA.closedStratumPre s).Valid (SA.baseStrata.dim s) := by
  refine ⟨cl_compatible SA s,
    fun I => (SA.atlas.reg_open I).preimage continuous_subtype_val, ?_, cl_covering SA s⟩
  intro I J h (y : ↥(SA.chartClosedSet s J)) (x : ↥(SA.chartClosedSet s I)) hf hx
  obtain ⟨hyreg, -, hfree⟩ :=
    SA.atlas.lifts I J h y.val x.val ((cl_foot_iff SA s y x).1 hf) hx
  refine ⟨hyreg, ?_, fun g hg hact => hfree g hg (congrArg Subtype.val hact)⟩
  rcases cl_model SA s I J h y x hf hx with
    ⟨m, hm, e, hye, he, -⟩ | ⟨m, hm, e, hye, hbd, he, -⟩
  · exact Or.inl ⟨m, hm, e, hye, he⟩
  · exact Or.inr ⟨m, hm, e, hye, hbd, he⟩

/-! ### Orientations on the closed stratum -/

/-- The restricted atlas on `X_{≤s}`. -/
abbrev clAtlas : GA.Atlas ↥(closedStratum SA.baseStrata s) ι (SA.baseStrata.dim s) :=
  GA.Atlas.ofPre (SA.closedStratumPre s) (cl_valid SA s)

def clReg (I : Finset ι) (y : (clAtlas SA s).Regular I) :
    ↥(regClosedStratum SA.atlas SA.chartLevel I s) :=
  ⟨⟨(show ↥(SA.chartClosedSet s I) from y.val).val, y.property⟩,
    (show ↥(SA.chartClosedSet s I) from y.val).property⟩

theorem continuous_clReg (I : Finset ι) : Continuous (clReg SA s I) :=
  Continuous.subtype_mk (Continuous.subtype_mk
    (continuous_subtype_val.comp continuous_subtype_val) _) _

def clStr (I : Finset ι) (t : {t : S // t ≤ s})
    (y : ↥(regClosedStratum (clAtlas SA s) (SA.closedStratumChartLevel s) I t)) :
    ↥(regClosedStratum SA.atlas SA.chartLevel I t.val) :=
  ⟨(clReg SA s I y.val).val, y.property⟩

theorem continuous_clStr (I : Finset ι) (t : {t : S // t ≤ s}) : Continuous (clStr SA s I t) :=
  Continuous.subtype_mk (continuous_subtype_val.comp
    ((continuous_clReg SA s I).comp continuous_subtype_val)) _

def clRegOrient (I : Finset ι) : GA.OrientationSystem ((clAtlas SA s).Regular I) ℤ :=
  pbSystem (SA.normalCompat.stratumOrient I s) (clReg SA s I) (continuous_clReg SA s I)

def clStratumOrient (I : Finset ι) (t : {t : S // t ≤ s}) :
    GA.OrientationSystem ↥(regClosedStratum (clAtlas SA s) (SA.closedStratumChartLevel s) I t)
      ℤ :=
  pbSystem (SA.normalCompat.stratumOrient I t.val) (clStr SA s I t) (continuous_clStr SA s I t)

def clRegFib (I : Finset ι) (y : (clAtlas SA s).Regular I) :
    (clRegOrient SA s I).fiber y ≃ₗ[ℤ]
      (SA.normalCompat.stratumOrient I s).fiber (clReg SA s I y) :=
  intFib (SA.normalCompat.stratumOrient I s) (clReg SA s I) (continuous_clReg SA s I) y

def clStrFib (I : Finset ι) (t : {t : S // t ≤ s})
    (y : ↥(regClosedStratum (clAtlas SA s) (SA.closedStratumChartLevel s) I t)) :
    (clStratumOrient SA s I t).fiber y ≃ₗ[ℤ]
      (SA.normalCompat.stratumOrient I t.val).fiber (clStr SA s I t y) :=
  intFib (SA.normalCompat.stratumOrient I t.val) (clStr SA s I t) (continuous_clStr SA s I t) y

def clBoundaryIso (I : Finset ι) (t u : {t : S // t ≤ s}) (htu : t ≤ u)
    (hdim : SA.baseStrata.dim u.val = SA.baseStrata.dim t.val + 1)
    (y : ↥(regClosedStratum (clAtlas SA s) (SA.closedStratumChartLevel s) I t)) :
    (clStratumOrient SA s I u).fiber ⟨y.val, le_trans y.property htu⟩ ≃ₗ[ℤ]
      (clStratumOrient SA s I t).fiber y :=
  conjEquiv (clStrFib SA s I u ⟨y.val, le_trans y.property htu⟩)
    (SA.normalCompat.boundaryIso I (s := t.val) (t := u.val) htu hdim (clStr SA s I t y))
    (clStrFib SA s I t y)

def clFootRegIso (I J : Finset ι) (y : (clAtlas SA s).Regular J) (x : (clAtlas SA s).Regular I)
    (hf : GA.Foot SA.atlas.transitions I J (clReg SA s J y).val.val (clReg SA s I x).val.val) :
    (clRegOrient SA s I).fiber x ≃ₗ[ℤ] (clRegOrient SA s J).fiber y :=
  conjEquiv (clRegFib SA s I x)
    (SA.normalCompat.footStratumIso I J s (clReg SA s J y) (clReg SA s I x) hf)
    (clRegFib SA s J y)

def clFootStratumIso (I J : Finset ι) (t : {t : S // t ≤ s})
    (y : ↥(regClosedStratum (clAtlas SA s) (SA.closedStratumChartLevel s) J t))
    (x : ↥(regClosedStratum (clAtlas SA s) (SA.closedStratumChartLevel s) I t))
    (hf : GA.Foot SA.atlas.transitions I J (clStr SA s J t y).val.val
      (clStr SA s I t x).val.val) :
    (clStratumOrient SA s I t).fiber x ≃ₗ[ℤ] (clStratumOrient SA s J t).fiber y :=
  conjEquiv (clStrFib SA s I t x)
    (SA.normalCompat.footStratumIso I J t.val (clStr SA s J t y) (clStr SA s I t x) hf)
    (clStrFib SA s J t y)

def clLineEquiv : (SA.orientData.line s).carrier ≃ₗ[ℤ] ℤ :=
  Classical.choice (SA.orientData.line s).rankOne

def clNormalIso (I : Finset ι) (t : {t : S // t ≤ s})
    (y : ↥(regClosedStratum (clAtlas SA s) (SA.closedStratumChartLevel s) I t)) :
    TensorProduct ℤ ((clStratumOrient SA s I t).fiber y)
        ((SA.orientData.twistClosed s).line t).carrier ≃ₗ[ℤ]
      (clRegOrient SA s I).fiber y.val :=
  twistDual (Lt := (SA.orientData.line t.val).carrier) (Ls := (SA.orientData.line s).carrier)
    (clStrFib SA s I t y) (SA.normalCompat.normalIso I t.val (clStr SA s I t y))
    (SA.normalCompat.normalIso I s (clReg SA s I y.val)) (clLineEquiv SA s)
    (clRegFib SA s I y.val)

theorem clNormalIso_tmul (I : Finset ι) (t : {t : S // t ≤ s})
    (y : ↥(regClosedStratum (clAtlas SA s) (SA.closedStratumChartLevel s) I t))
    (ω : (clStratumOrient SA s I t).fiber y) (a : (SA.orientData.line t.val).carrier)
    (φ : (SA.orientData.line s).carrier →ₗ[ℤ] ℤ) :
    clNormalIso SA s I t y (TensorProduct.tmul ℤ ω
        (TensorProduct.tmul ℤ a φ : TensorProduct ℤ (SA.orientData.line t.val).carrier
          ((SA.orientData.line s).carrier →ₗ[ℤ] ℤ))) =
      (clRegFib SA s I y.val).symm (lineEval φ
        ((SA.normalCompat.normalIso I s (clReg SA s I y.val)).symm
          (SA.normalCompat.normalIso I t.val (clStr SA s I t y)
            (TensorProduct.tmul ℤ (clStrFib SA s I t y ω) a)))) :=
  twistDual_tmul _ _ _ _ _ _ _ _

theorem cl_sections (I : Finset ι) (t : {t : S // t ≤ s})
    (K : Set ↥(regClosedStratum (clAtlas SA s) (SA.closedStratumChartLevel s) I t))
    (sec : ∀ y : ↥K, (clStratumOrient SA s I t).fiber y.val)
    (v : TensorProduct ℤ (SA.orientData.line t.val).carrier
      ((SA.orientData.line s).carrier →ₗ[ℤ] ℤ))
    (h : GA.IsSection (clStratumOrient SA s I t) K sec) :
    SecAlong (clRegOrient SA s I)
      (Subtype.val : ↥(regClosedStratum (clAtlas SA s) (SA.closedStratumChartLevel s) I t) →
        (clAtlas SA s).Regular I) K
      (fun z => clNormalIso SA s I t z.val (TensorProduct.tmul ℤ (sec z) v)) := by
  have h0 : SecAlong (SA.normalCompat.stratumOrient I t.val) (clStr SA s I t) K
      (fun z => clStrFib SA s I t z.val (sec z)) :=
    (secAlong_pb (j := id) (clStr SA s I t) (continuous_clStr SA s I t)
      (SA.normalCompat.stratumOrient I t.val) continuous_id sec).1
      (secAlong_of_isSection _ K sec h)
  refine (secAlong_pb (clReg SA s I) (continuous_clReg SA s I)
    (SA.normalCompat.stratumOrient I s) continuous_subtype_val _).2 ?_
  show SecAlong (SA.normalCompat.stratumOrient I s) (fun z => clReg SA s I z.val) K
    (fun z => clRegFib SA s I z.val.val
      (clNormalIso SA s I t z.val (TensorProduct.tmul ℤ (sec z) v)))
  induction v using TensorProduct.induction_on with
  | zero =>
    refine secAlong_congr secAlong_zero fun z => ?_
    show clRegFib SA s I z.val.val (clNormalIso SA s I t z.val
      (TensorProduct.tmul ℤ (sec z) 0)) = 0
    rw [TensorProduct.tmul_zero]
    exact (congrArg (clRegFib SA s I z.val.val) (map_zero _)).trans (map_zero _)
  | tmul a φ =>
    have h1 := normal_secAlong SA.normalCompat I t.val (clStr SA s I t) K
      (continuous_clStr SA s I t) _ a h0
    refine secAlong_congr (normal_inverse_secAlong SA.normalCompat I s
      (fun z : ↥(regClosedStratum (clAtlas SA s) (SA.closedStratumChartLevel s) I t) =>
        clReg SA s I z.val) K ((continuous_clReg SA s I).comp continuous_subtype_val)
      _ φ h1) fun z => ?_
    rw [clNormalIso_tmul, LinearEquiv.apply_symm_apply]
  | add v w hv hw =>
    refine secAlong_congr (secAlong_add hv hw) fun z => ?_
    show clRegFib SA s I z.val.val (clNormalIso SA s I t z.val
      (TensorProduct.tmul ℤ (sec z) (v + w))) = _
    rw [TensorProduct.tmul_add]
    exact (congrArg (clRegFib SA s I z.val.val) (map_add _ _ _)).trans (map_add _ _ _)

theorem cl_foot_compat (I J : Finset ι) (t : {t : S // t ≤ s})
    (y : ↥(regClosedStratum (clAtlas SA s) (SA.closedStratumChartLevel s) J t))
    (x : ↥(regClosedStratum (clAtlas SA s) (SA.closedStratumChartLevel s) I t))
    (hf : GA.Foot SA.atlas.transitions I J (clStr SA s J t y).val.val
      (clStr SA s I t x).val.val)
    (ω : (clStratumOrient SA s I t).fiber x)
    (v : TensorProduct ℤ (SA.orientData.line t.val).carrier
      ((SA.orientData.line s).carrier →ₗ[ℤ] ℤ)) :
    clNormalIso SA s J t y (TensorProduct.tmul ℤ (clFootStratumIso SA s I J t y x hf ω) v) =
      clFootRegIso SA s I J y.val x.val hf
        (clNormalIso SA s I t x (TensorProduct.tmul ℤ ω v)) := by
  induction v using TensorProduct.induction_on with
  | zero =>
    show clNormalIso SA s J t y (TensorProduct.tmul ℤ _ 0) =
      clFootRegIso SA s I J y.val x.val hf
        (clNormalIso SA s I t x (TensorProduct.tmul ℤ ω 0))
    rw [TensorProduct.tmul_zero, TensorProduct.tmul_zero]
    exact (map_zero (clNormalIso SA s J t y)).trans
      (((congrArg (clFootRegIso SA s I J y.val x.val hf)
        (map_zero (clNormalIso SA s I t x))).trans (map_zero _)).symm)
  | tmul a φ =>
    refine (clNormalIso_tmul SA s J t y _ a φ).trans ?_
    refine Eq.trans ?_ (congrArg (clFootRegIso SA s I J y.val x.val hf)
      (clNormalIso_tmul SA s I t x ω a φ)).symm
    refine congrArg (clRegFib SA s J y.val).symm ?_
    refine Eq.trans ?_ (congrArg (SA.normalCompat.footStratumIso I J s (clReg SA s J y.val)
      (clReg SA s I x.val) hf) (LinearEquiv.apply_symm_apply _ _)).symm
    have h1 : clStrFib SA s J t y (clFootStratumIso SA s I J t y x hf ω) =
        SA.normalCompat.footStratumIso I J t.val (clStr SA s J t y) (clStr SA s I t x) hf
          (clStrFib SA s I t x ω) := conjEquiv_mid _ _ _ _
    have h2 : SA.normalCompat.normalIso J t.val (clStr SA s J t y)
          (TensorProduct.tmul ℤ (clStrFib SA s J t y (clFootStratumIso SA s I J t y x hf ω)) a) =
        SA.normalCompat.footRegIso I J (clReg SA s J y.val).val (clReg SA s I x.val).val hf
          (SA.normalCompat.normalIso I t.val (clStr SA s I t x)
            (TensorProduct.tmul ℤ (clStrFib SA s I t x ω) a)) := by
      rw [h1]
      exact SA.normalCompat.foot_compat I J t.val (clStr SA s J t y) (clStr SA s I t x) hf
        (clStrFib SA s I t x ω) a
    refine (congrArg (fun r => lineEval φ
      ((SA.normalCompat.normalIso J s (clReg SA s J y.val)).symm r)) h2).trans ?_
    exact lineEval_symm_comm (SA.normalCompat.normalIso I s (clReg SA s I x.val))
      (SA.normalCompat.normalIso J s (clReg SA s J y.val))
      (SA.normalCompat.footStratumIso I J s (clReg SA s J y.val) (clReg SA s I x.val) hf)
      (SA.normalCompat.footRegIso I J (clReg SA s J y.val).val (clReg SA s I x.val).val hf)
      (fun n l => SA.normalCompat.foot_compat I J s (clReg SA s J y.val) (clReg SA s I x.val) hf
        n l) φ _
  | add v w hv hw =>
    show clNormalIso SA s J t y (TensorProduct.tmul ℤ _ (v + w)) =
      clFootRegIso SA s I J y.val x.val hf
        (clNormalIso SA s I t x (TensorProduct.tmul ℤ ω (v + w)))
    rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
    refine (map_add (clNormalIso SA s J t y) _ _).trans ?_
    refine (congrArg₂ (· + ·) hv hw).trans ?_
    exact ((congrArg (clFootRegIso SA s I J y.val x.val hf)
      (map_add (clNormalIso SA s I t x) _ _)).trans (map_add _ _ _)).symm

theorem cl_diagram (I : Finset ι) (t u : {t : S // t ≤ s}) (htu : t ≤ u)
    (hdim : SA.baseStrata.dim u.val = SA.baseStrata.dim t.val + 1)
    (y : ↥(regClosedStratum (clAtlas SA s) (SA.closedStratumChartLevel s) I t))
    (ω : (clStratumOrient SA s I t).fiber y)
    (v : TensorProduct ℤ (SA.orientData.line t.val).carrier
      ((SA.orientData.line s).carrier →ₗ[ℤ] ℤ)) :
    clNormalIso SA s I u ⟨y.val, le_trans y.property htu⟩
        (TensorProduct.tmul ℤ ((clBoundaryIso SA s I t u htu hdim y).symm ω)
          (TensorProduct.congr (SA.orientData.coboundary (s := t.val) (t := u.val) htu hdim)
            (LinearEquiv.refl ℤ ((SA.orientData.line s).carrier →ₗ[ℤ] ℤ)) v)) =
      clNormalIso SA s I t y (TensorProduct.tmul ℤ ω v) := by
  induction v using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, TensorProduct.tmul_zero, TensorProduct.tmul_zero]
    exact (map_zero (clNormalIso SA s I u _)).trans (map_zero (clNormalIso SA s I t y)).symm
  | tmul a φ =>
    rw [TensorProduct.congr_tmul]
    refine (clNormalIso_tmul SA s I u _ _ _ φ).trans ?_
    refine Eq.trans ?_ (clNormalIso_tmul SA s I t y ω a φ).symm
    refine congrArg (fun r => (clRegFib SA s I y.val).symm (lineEval φ
      ((SA.normalCompat.normalIso I s (clReg SA s I y.val)).symm r))) ?_
    have h1 : clStrFib SA s I u ⟨y.val, le_trans y.property htu⟩
          ((clBoundaryIso SA s I t u htu hdim y).symm ω) =
        (SA.normalCompat.boundaryIso I (s := t.val) (t := u.val) htu hdim
          (clStr SA s I t y)).symm (clStrFib SA s I t y ω) := conjEquiv_symm_mid _ _ _ _
    rw [h1]
    exact SA.normalCompat.diagram_611 I (s := t.val) (t := u.val) htu hdim (clStr SA s I t y)
      (clStrFib SA s I t y ω) a
  | add v w hv hw =>
    rw [map_add, TensorProduct.tmul_add, TensorProduct.tmul_add]
    refine (map_add (clNormalIso SA s I u _) _ _).trans ?_
    exact (congrArg₂ (· + ·) hv hw).trans (map_add (clNormalIso SA s I t y) _ _).symm

/-- The normal orientation compatibility of the closed stratum atlas, twisted by `o_s^∨`. -/
def closedCompat : NormalOrientationCompatibility (SA.baseStrata.restrictClosed s) (clAtlas SA s)
    (SA.closedStratumChartLevel s) (SA.orientData.twistClosed s) where
  regOrient := clRegOrient SA s
  stratumOrient := clStratumOrient SA s
  boundaryIso I t u htu hdim y := clBoundaryIso SA s I t u htu hdim y
  footRegIso I J y x hf :=
    clFootRegIso SA s I J y x ((cl_foot_iff SA s y.val x.val).1 hf)
  footStratumIso I J t y x hf :=
    clFootStratumIso SA s I J t y x ((cl_foot_iff SA s y.val.val x.val.val).1 hf)
  normalIso := clNormalIso SA s
  normalIso_sections I t K sec v h := by
    refine isSection_image IsInducing.subtypeVal (cl_sections SA s I t K sec v h) _ fun z => ?_
    have key : ∀ (y : ↥K) (hy : y.val.val = z.val.val),
        (hy ▸ clNormalIso SA s I t y.val (TensorProduct.tmul ℤ (sec y) v) :
          (clRegOrient SA s I).fiber z.val.val) =
        clNormalIso SA s I t z.val (TensorProduct.tmul ℤ (sec z) v) := by
      intro y hy
      have : y = z := Subtype.ext (Subtype.ext hy)
      subst this
      rfl
    exact key _ _
  foot_compat I J t y x hf ω v :=
    cl_foot_compat SA s I J t y x ((cl_foot_iff SA s y.val.val x.val.val).1 hf) ω v
  diagram_611 I t u htu hdim y ω v := cl_diagram SA s I t u htu hdim y ω v
  boundaryIso_anticomm I t t₁ t₂ w h₁ h₁' h₂ h₂' d₁ d₁' d₂ d₂' hne y θ := by
    have hne' : t₁.val ≠ t₂.val := fun h => hne (Subtype.ext h)
    have key := SA.normalCompat.boundaryIso_anticomm I (s := t.val) (t₁ := t₁.val)
      (t₂ := t₂.val) (w := w.val) h₁ h₁' h₂ h₂' d₁ d₁' d₂ d₂' hne' (clStr SA s I t y)
      (clStrFib SA s I w ⟨y.val, le_trans y.property (le_trans h₁ h₁')⟩ θ)
    show (clStrFib SA s I t y).symm (SA.normalCompat.boundaryIso I h₁ d₁ (clStr SA s I t y)
        (clStrFib SA s I t₁ ⟨y.val, le_trans y.property h₁⟩
          ((clStrFib SA s I t₁ ⟨y.val, le_trans y.property h₁⟩).symm
            (SA.normalCompat.boundaryIso I h₁' d₁'
              (clStr SA s I t₁ ⟨y.val, le_trans y.property h₁⟩)
              (clStrFib SA s I w ⟨y.val, le_trans y.property (le_trans h₁ h₁')⟩ θ))))) =
      -(clStrFib SA s I t y).symm (SA.normalCompat.boundaryIso I h₂ d₂ (clStr SA s I t y)
        (clStrFib SA s I t₂ ⟨y.val, le_trans y.property h₂⟩
          ((clStrFib SA s I t₂ ⟨y.val, le_trans y.property h₂⟩).symm
            (SA.normalCompat.boundaryIso I h₂' d₂'
              (clStr SA s I t₂ ⟨y.val, le_trans y.property h₂⟩)
              (clStrFib SA s I w ⟨y.val, le_trans y.property (le_trans h₁ h₁')⟩ θ)))))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact (congrArg (clStrFib SA s I t y).symm key).trans (map_neg _ _)

theorem closed_restriction :
    StratifiedAtlas.ClosedStratumRestrictionStatement (SA := SA) s := by
  refine ⟨cl_valid SA s, ?_⟩
  intro A'
  exact ⟨fun I J h y x hf hx => cl_model SA s I J h y x hf hx, ⟨closedCompat SA s⟩⟩

end Closed

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata

end
