import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.Estimates
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy.LocalTransport

/-! # Cutting and shifting Sobolev representatives on the regions of agreement -/

noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped Manifold ContDiff

def zone (b : Bool) (c : ℝ) := {s : ℝ | -c-2 < orient b s}

def axial (b : Bool) (L : ℝ) : PlaneCoord := !₂[0, orient b L]

theorem axial_zero (b : Bool) (L : ℝ) : axial b L 0 = 0 := rfl
theorem axial_one (b : Bool) (L : ℝ) : axial b L 1 = orient b L := rfl

theorem orient_cont (b : Bool) : Continuous (orient b) := by
  cases b
  · exact continuous_id.neg
  · exact continuous_id

theorem zone_open (b : Bool) (c : ℝ) : IsOpen (zone b c) :=
  isOpen_lt continuous_const (orient_cont b)

theorem collar_supp (b : Bool) (c : ℝ) : tsupport (collar b c) ⊆ zone b c := by
  have hs : Function.support (collar b c) ⊆ {s | -c-1 ≤ orient b s} := by
    intro s h
    exact le_of_not_gt fun hg => h (stepUp_zero_of_le hg.le)
  refine (closure_minimal hs (isClosed_le continuous_const (orient_cont b))).trans ?_
  intro s h
  change -c-1 ≤ orient b s at h
  change -c-2 < orient b s
  linarith

variable {T : FloerTarget} {p q p' q' : FloerEnd T} {k : ℕ} {d : ℝ}

def ShiftMap (u : FloerCylinderMap T p q) (v : FloerCylinderMap T p' q')
    (b : Bool) (c L : ℝ) : Prop :=
  ∀ s ∈ zone b c, ∀ t : FloerTime, v.u (t,s) = u.u (t,s - orient b L)

theorem source_shift
    (D : FloerModelledDatum T p q k d) (G : FloerModelledDatum T p' q' k d)
    (b : Bool) (c L : ℝ) (hc : 2 ≤ c) (hL : 0 ≤ L)
    (horb : floerOrbitAt p q b = floerOrbitAt p' q' b)
    (A : FloerNormChoice D.stage.includeData.1.raw)
    (ht : HEq (A.tube b) (G.src.choice.tube b))
    (hm : ShiftMap D.stage.map G.stage.map b c L)
    {w ξ} (hw : D.src.rel w ξ) :
    ∃ u, G.src.rel u (fun y => collar b c (y 1) • ξ (y - axial b L)) := by
  let x := D.stage.includeData.1
  let g := G.stage.includeData.1
  let f : FloerAlong g.raw := fun y => collar b c (y 1) • ξ (y - axial b L)
  have hk : 4 ≤ k := (by norm_num : 4 ≤ 6).trans D.stage.small.1
  have hξ := D.src.isRealization.rep_mem _ _ hw
  have hper : IsPeriodicAE f := by
    have hsh := (measurePreserving_add_right volume (-axial b L)).quasiMeasurePreserving.ae hξ.1
    filter_upwards [hsh] with z hz
    have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir]
    have he : z + planeDir 0 - axial b L = (z - axial b L) + planeDir 0 := by abel
    simp only [f, h1, he]; rw [sub_eq_add_neg,hz]
  have hloc : g.raw.IsLocalSobolev k f :=
    isLocalSobolev_shiftCutoff (X_a := x.raw) (X_b := g.raw) rfl rfl k (orient b L)
      (smooth_collar b c) (zone_open b c) (collar_supp b c) hm hξ.2.1
  refine G.src.isRealization.surj _ ⟨hper,hloc,fun a => ?_⟩
  by_cases hab : a = b
  · subst a
    have hξ' := alongSet_change D.src.choice A k hk le_rfl hξ
    have ho : (if b then orient b L else -orient b L) = L := by cases b <;> simp [orient]
    refine isFloerTail_of_shift_far (x_a := x) (x_b := g) rfl rfl rfl hk le_rfl
      b (heq_of_eq horb) A G.src.choice ht (orient b L) (ho.symm ▸ hL)
      (hξ'.2.2 b) hper hloc 0 ?_
    intro y hy
    rw [ho]
    have hzone : orient b (y 1) ∈ zone b c := by
      change -c-2 < orient b (orient b (y 1))
      cases b <;> simp only [orient, Bool.false_eq_true, ↓reduceIte,neg_neg] <;> linarith
    have hu := hm _ hzone (y 0 : FloerTime)
    have hcut : collar b c ((reflectAt b y) 1) = 1 := by
      apply stepUp_one_of_le
      rw [show orient b ((reflectAt b y) 1) = y 1 from reflectAt_same_coord1 b y]
      linarith
    refine ⟨heq_of_eq ?_,heq_of_eq ?_⟩
    · change G.stage.map.outward b y = D.stage.map.outward b (y + !₂[0,-L])
      have h0 : (y + !₂[0,-L]) 0 = y 0 := by change y 0 + 0 = y 0; ring
      have h1 : (y + !₂[0,-L]) 1 = y 1 - L := by change y 1 + -L = y 1 - L; ring
      cases b <;> simp only [FloerCylinderMap.outward,Bool.false_eq_true,↓reduceIte,h0,h1,orient] at hu ⊢
      · rw [show -(y 1 - L) = -y 1 - -L by ring]; exact hu
      · exact hu
    · have he : reflectAt b y - axial b L = reflectAt b (y + !₂[0,-L]) := by
        cases b <;> ext i <;> fin_cases i <;> simp [reflectAt,axial,orient,planeDir] <;> ring
      simp only [f,hcut,one_smul,he]
  · have hab' : a = !b := by cases a <;> cases b <;> simp_all only [not_true_eq_false, Bool.not_true, Bool.not_false]
    subst a
    refine isFloerTail_of_zero_far (x := g) hk le_rfl G.src.choice (!b) f hper hloc (c+1) ?_
    intro y hy
    have hcut : collar b c ((reflectAt (!b) y) 1) = 0 := by
      apply stepUp_zero_of_le
      rw [show orient b ((reflectAt (!b) y) 1) = -y 1 from reflectAt_not_coord1 b y]
      linarith
    simp only [f,hcut,zero_smul]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end

noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

variable {F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)}
  (U : UniformCompactStab t F) (γ : unitInterval → unitInterval) (d : ℝ)

open ImplicitAtlas.Full.EL.FloerGluingAssoc

variable {U γ d} (V : LocalFrame U γ d)

open scoped ContDiff

theorem pull_compact (s : unitInterval) (η : Form T)
    (hη : η ∈ (F.tgt (γ s)).choice.targetCarrier)
    (R : ℝ) (hs : ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0) :
    ∃ w, V.D.tgt.rel w (fun y => (V.σ s y).symm.toContinuousLinearMap.comp (η y)) := by
  obtain ⟨v,hv⟩ := (F.tgt (γ s)).isRealization.surj _ hη
  obtain ⟨x,rfl⟩ := (F.Ψ (γ s)).surjective v
  let ζ : Form T := fun y => (F.tgtTransport (γ s) y).symm.toContinuousLinearMap.comp (η y)
  let θ : unitInterval → Form T := fun t y =>
    (F.tgtTransport (γ t) y).toContinuousLinearMap.comp (ζ y)
  have hζ : (F.tgt 0).rel (F.Ψ 0 x) ζ := untransport F _ hv
  have he : θ s = η := by
    funext y; ext a; exact (F.tgtTransport (γ s) y).apply_symm_apply _
  have hθ : Supported R θ := by
    intro t y hy
    simp only [θ,ζ,hs _ hy,ContinuousLinearMap.comp_zero]
  obtain ⟨u,_,hu⟩ := (V.carries R θ hθ).mp ⟨fun _ => x,continuous_const,
    fun t => F.tgt_rep (γ t) _ _ hζ⟩
  refine ⟨u s,?_⟩
  rw [← he]
  exact hu s

def part (b : Bool) : ℝ → ℝ := if b then stepUp 0 else stepDown 0

theorem part_zero (b : Bool) (s : ℝ) (h : orient b s < -1) : part b s = 0 := by
  cases b
  · change -s < -1 at h
    exact stepDown_zero_of_le (by linarith)
  · change s < -1 at h
    exact stepUp_zero_of_le (by linarith)

theorem part_smooth (b : Bool) : ContDiff ℝ ∞ (part b) := by
  cases b
  · exact contDiff_stepDown _
  · exact contDiff_stepUp _

variable {p' q' : FloerEnd T} {δ' : ℝ}

private theorem shifted_cut (D : FloerModelledDatum T p' q' k δ')
    {R : ℕ} (S : FloerStage T p q k δ' R)
    (M : FloerNormChoice S.includeData.1.raw)
    (b : Bool) (c L : ℝ) (hc : 2 ≤ c)
    (hm : ShiftMap S.map D.stage.map b c L)
    (hj : ∀ t ∈ zone b c, D.stage.path.J t = S.path.J (t - orient b L))
    (η : Form T) (hη : η ∈ D.tgt.choice.targetCarrier)
    (N : ℝ) (hs : ∀ y : PlaneCoord, N ≤ |y 1| → η y = 0) :
    (fun y : PlaneCoord => part b ((y + axial b L) 1) • η (y + axial b L)) ∈
      M.targetCarrier := by
  let v := axial b L
  let f := fun y : PlaneCoord => part b (y 1)
  have hf : ContDiff ℝ ∞ f := (part_smooth b).comp
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hper : ∀ y : PlaneCoord, f (y + planeDir 0) = f y := by
    intro y; simp [f,planeDir]
  have hm' := mul_mem D.tgt f hf hper η hη N hs
  have hcont : Continuous (fun y : PlaneCoord => (y + v) 1) := by fun_prop
  refine Associativity.TripleGeom.shifted_mem_targetCarrier_stage D S M v _
    hm' N (fun y hy => by simp only [hs _ hy, smul_zero])
    {y | (y + v) 1 ∈ zone b c} {y | orient b ((y + v) 1) < -1}
    ((zone_open b c).preimage hcont) (isOpen_lt ((orient_cont b).comp hcont) continuous_const)
    ?_ ?_ ?_ ?_
  · intro y
    rcases lt_or_ge (orient b ((y + v) 1)) (-1) with hy|hy
    · exact .inl hy
    · exact .inr (show -c-2 < orient b ((y + v) 1) from by linarith)
  · intro y hy
    exact (congrArg (· • η (y+v)) (part_zero b _ hy)).trans (zero_smul _ _)
  · intro y hy
    have h := hj _ hy
    have e : (y + v) 1 - orient b L = y 1 := add_sub_cancel_right _ _
    rw [e] at h
    exact h.symm
  · intro y hy
    have h := hm _ hy (y 0 : FloerTime)
    have e : (y + v) 1 - orient b L = y 1 := add_sub_cancel_right _ _
    have h0 : (y+v) 0 = y 0 := add_zero _
    rw [e] at h
    change S.map.u ((y 0 : FloerTime),y 1) = D.stage.map.u (((y+v) 0 : FloerTime),(y+v) 1)
    rw [h0]
    exact h.symm

theorem split_rhs (s : unitInterval) (D : FloerModelledDatum T p' q' k δ')
    (hw : δ' = F.weight (γ s)) (b : Bool) (c L : ℝ) (hc : 2 ≤ c)
    (hm : ShiftMap (F.stage (γ s)).map D.stage.map b c L)
    (hj : ∀ t ∈ zone b c, D.stage.path.J t = (F.stage (γ s)).path.J (t - orient b L))
    (η : Form T) (hη : η ∈ D.tgt.choice.targetCarrier)
    (N : ℝ) (hs : ∀ y : PlaneCoord, N ≤ |y 1| → η y = 0) :
    ∃ w ζ, V.D.tgt.rel w ζ ∧
      ∀ y, push (V.σ s) ζ (y - axial b L) = part b (y 1) • η y := by
  subst δ'
  have hm' := shifted_cut D (F.stage (γ s)) (F.tgt (γ s)).choice b c L hc hm hj η hη N hs
  let v := axial b L
  obtain ⟨w,hw⟩ := pull_compact V s _ hm' (N + |v 1|) (by
    intro y hy
    have ha : N ≤ |(y + v) 1| := by
      change N ≤ |y 1 + v 1|
      have he := abs_sub (y 1 + v 1) (v 1)
      rw [add_sub_cancel_right] at he
      linarith
    rw [hs _ ha,smul_zero])
  refine ⟨w,_,hw,fun y => ?_⟩
  simp only [push, sub_add_cancel]
  ext a
  exact (V.σ s (y-axial b L)).apply_symm_apply _

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end

noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

variable {F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)}
  (U : UniformCompactStab t F) (γ : unitInterval → unitInterval) (d : ℝ)

open ImplicitAtlas.Full.EL.FloerGluingAssoc

variable {U γ d} (V : LocalFrame U γ d)

open scoped ContDiff

variable {r : FloerEnd T} {m' n' : FloerModelledDatum T q r k δ}
  {t' : FloerTransport m' n'}
  {F' : FloerDataFamily m' n' t'.W t'.Y t'.entry t'.exit t'.entry' t'.exit' (fun s => (t'.path s).1)}
  {U' : UniformCompactStab t' F'} (Z : LocalFrame U' γ d)

theorem map_left_end {R : ℕ} {D : FloerModelledDatum T p q k d}
    (hs : IsSmoothEndConstantAt D R) (x : ℝ) (hx : x < -(R:ℝ)) (t : FloerTime) :
    D.stage.map.u (t,x) = q.loop t := by
  induction t using QuotientAddGroup.induction_on with
  | H t₀ =>
    have h0 : ¬0 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) R]
    have h := hs.2 !₂[t₀,x] (by change (R:ℝ) ≤ |x|; linarith [neg_le_abs x])
    change D.stage.map.u ((t₀ : FloerTime),x) =
      if 0 ≤ x then p.loop (t₀ : FloerTime) else q.loop (t₀ : FloerTime) at h
    rw [if_neg h0] at h
    exact h

theorem map_right_end {R : ℕ} {D : FloerModelledDatum T p q k d}
    (hs : IsSmoothEndConstantAt D R) (x : ℝ) (hx : (R:ℝ) < x) (t : FloerTime) :
    D.stage.map.u (t,x) = p.loop t := by
  induction t using QuotientAddGroup.induction_on with
  | H t₀ =>
    have h0 : 0 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) R]
    have h := hs.2 !₂[t₀,x] (by change (R:ℝ) ≤ |x|; linarith [le_abs_self x])
    change D.stage.map.u ((t₀ : FloerTime),x) =
      if 0 ≤ x then p.loop (t₀ : FloerTime) else q.loop (t₀ : FloerTime) at h
    rw [if_pos h0] at h
    exact h

theorem map_agree (A : FloerTube q) {R : ℕ} {c L : ℝ} (hc : 2 ≤ c)
    (hL : (R:ℝ) + c + 4 ≤ L) {D : FloerModelledDatum T p q k d}
    {D' : FloerModelledDatum T q r k d} {u : FloerCylinderMap T p r}
    (hs : IsSmoothEndConstantAt D R) (hs' : IsSmoothEndConstantAt D' R)
    (h : Splice A L D.stage.map D'.stage.map u) :
    ShiftMap D.stage.map u true c L ∧ ShiftMap D'.stage.map u false c L := by
  have he (x : ℝ) (hx : |x| < c+2) (t : FloerTime) :
      u.u (t,x) = q.loop t ∧ D.stage.map.u (t,x-L) = q.loop t ∧
        D'.stage.map.u (t,x+L) = q.loop t := by
    obtain ⟨hl,hr⟩ := abs_lt.mp hx
    have hu := map_left_end hs (x-L) (by linarith) t
    have hv := map_right_end hs' (x+L) (by linarith) t
    refine ⟨?_,hu,hv⟩
    by_cases h₁ : 1 ≤ x
    · exact (h.1 t x h₁).trans hu
    by_cases h₂ : x ≤ -1
    · exact (h.2.1 t x h₂).trans hv
    have hz : A.log t (q.loop t) = 0 := by
      simpa only [A.center] using (A.log_exp t 0 (A.zero t)).2
    rw [h.2.2 t x (abs_le.mpr ⟨by linarith,by linarith⟩),hu,hv,hz,smul_zero,
      smul_zero,add_zero,A.center]
  constructor
  · intro x hx t
    change -c-2 < x at hx
    by_cases h₁ : 1 ≤ x
    · exact h.1 t x h₁
    obtain ⟨hu,hv,_⟩ := he x (abs_lt.mpr ⟨by linarith,by linarith⟩) t
    exact hu.trans hv.symm
  · intro x hx t
    change -c-2 < -x at hx
    change u.u (t,x) = D'.stage.map.u (t,x - -L)
    rw [sub_neg_eq_add]
    by_cases h₂ : x ≤ -1
    · exact h.2.1 t x h₂
    obtain ⟨hu,_,hv⟩ := he x (abs_lt.mpr ⟨by linarith,by linarith⟩) t
    exact hu.trans hv.symm

def ShiftPath {p' q' : FloerEnd T} (P : FloerCylinderPath T p q)
    (Q : FloerCylinderPath T p' q') (b : Bool) (c L : ℝ) : Prop :=
  ∀ s ∈ zone b c, Q.H s = P.H (s - orient b L) ∧ Q.J s = P.J (s - orient b L)

theorem overlap_path {R : ℕ} {c L : ℝ} (hL : (R:ℝ) + c + 4 ≤ L)
    (hR : F.R ≤ R) (hR' : F'.R ≤ R) (s : unitInterval)
    (hp : (F.stage s).path.matches (F'.stage s).path)
    {x : ℝ} (hx : |x| < c+2) :
    (F.stage s).path.H (x-L) = (F'.stage s).path.H (x+L) ∧
    (F.stage s).path.J (x-L) = (F'.stage s).path.J (x+L) := by
  have h : (F.R:ℝ) ≤ R := by exact_mod_cast hR
  have h' : (F'.R:ℝ) ≤ R := by exact_mod_cast hR'
  obtain ⟨hl,hr⟩ := abs_lt.mp hx
  obtain ⟨h₁,h₂⟩ := (F.stage s).left (x-L) (by linarith)
  obtain ⟨h₃,h₄⟩ := (F'.stage s).right (x+L) (by linarith)
  exact ⟨h₁.trans h₃.symm,h₂.trans ((show _ = _ from hp).trans h₄.symm)⟩

theorem path_agree {R : ℕ} {c L : ℝ} (hc : 2 ≤ c) (hL : (R:ℝ) + c + 4 ≤ L)
    (hR : F.R ≤ R) (hR' : F'.R ≤ R) (s : unitInterval)
    (hp : (F.stage s).path.matches (F'.stage s).path)
    (Q : FloerCylinderPath T p r)
    (h₁ : ∀ x : ℝ, 0 ≤ x → Q.H x = (F.stage s).path.H (x-L) ∧
      Q.J x = (F.stage s).path.J (x-L))
    (h₂ : ∀ x : ℝ, x ≤ 0 → Q.H x = (F'.stage s).path.H (x+L) ∧
      Q.J x = (F'.stage s).path.J (x+L)) :
    ShiftPath (F.stage s).path Q true c L ∧ ShiftPath (F'.stage s).path Q false c L := by
  constructor
  · intro x hx
    change -c-2 < x at hx
    rcases le_total 0 x with h | h
    · exact h₁ x h
    have he := overlap_path hL hR hR' s hp (x := x) (abs_lt.mpr ⟨by linarith,by linarith⟩)
    exact ⟨(h₂ x h).1.trans he.1.symm,(h₂ x h).2.trans he.2.symm⟩
  · intro x hx
    change -c-2 < -x at hx
    simp only [orient,Bool.false_eq_true,↓reduceIte,sub_neg_eq_add]
    rcases le_total x 0 with h | h
    · exact h₂ x h
    have he := overlap_path hL hR hR' s hp (x := x) (abs_lt.mpr ⟨by linarith,by linarith⟩)
    exact ⟨(h₁ x h).1.trans he.1,(h₁ x h).2.trans he.2⟩

def Overlap (τ τ' : PlaneCoord → (T.E ≃L[ℝ] T.E)) (c L : ℝ) (b : Bool) : Prop :=
  ∀ y : PlaneCoord, |y 1| < c+2 → τ (y - axial b L) = τ' (y - axial (!b) L)

theorem frame_overlap {R : ℕ} {c L : ℝ} (hL : (R:ℝ) + c + 4 ≤ L)
    (hR : F.R ≤ R) (hR' : F'.R ≤ R) (s : unitInterval)
    (hp : ∀ t, (F.stage t).path.matches (F'.stage t).path)
    (hs : IsSmoothEndConstantAt V.D R) (hs' : IsSmoothEndConstantAt Z.D R) :
    Overlap (V.σ s) (Z.σ s) c L true := by
  intro y hy
  have h1 : (y-axial true L) 1 = y 1 - L := rfl
  have h2 : (y-axial false L) 1 = y 1 + L := sub_neg_eq_add _ _
  have hz (b : Bool) : (y-axial b L) 0 = y 0 := sub_zero _
  have hm : floerPoint (F.stage (γ 0)).map (y-axial true L) =
      floerPoint (F'.stage (γ 0)).map (y-axial false L) := by
    rw [← V.map_ref,← Z.map_ref]
    change V.D.stage.map.u (((y-axial true L) 0 : FloerTime),(y-axial true L) 1) =
      Z.D.stage.map.u (((y-axial false L) 0 : FloerTime),(y-axial false L) 1)
    rw [hz,hz,h1,h2]
    exact (map_left_end hs _ (by linarith [(abs_lt.mp hy).2]) _).trans
      (map_right_end hs' _ (by linarith [(abs_lt.mp hy).1]) _).symm
  have he t := (overlap_path hL hR hR' t (hp t) hy).2
  ext w
  change (V.σ s _).toContinuousLinearMap w = (Z.σ s _).toContinuousLinearMap w
  rw [V.matrix,Z.matrix]
  simp only [Bool.not_true,standardMatrix,h1,h2,he,hm]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end
