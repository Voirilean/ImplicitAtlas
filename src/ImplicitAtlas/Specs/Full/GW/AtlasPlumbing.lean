import ImplicitAtlas.Specs.Full.GW.AtlasFamily

/-! Pardon Appendix B, (B.1.7)–(B.3.3). The incoming data are those of AtlasFamily.
The four existence statements are kept separate from the conditional
reduction. All chart restrictions use the same underlying functions. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Full.GW.AtlasPlumbing

set_option maxHeartbeats 3500000
set_option maxRecDepth 4000

section
/-- Pardon B.3.1. -/
def blend : PregluingCutoff where
  χ := Real.smoothTransition
  smooth := Real.smoothTransition.contDiff
  nonneg := Real.smoothTransition.nonneg
  le_one := Real.smoothTransition.le_one
  zero_of_nonpos _ h := Real.smoothTransition.zero_of_nonpos h
  one_of_one_le _ h := Real.smoothTransition.one_of_one_le h

/-- The reflective partition of unity for the return map, obtained from the
same smooth transition used to flatten the two incoming ends. -/
def partitionOf (c : PregluingCutoff) : SmoothCutoff where
  b t := (1 + c.χ (1 - t) - c.χ (1 + t)) / 2
  smooth := ((contDiff_const.add
    (c.smooth.comp (contDiff_const.sub contDiff_id))).sub
      (c.smooth.comp (contDiff_const.add contDiff_id))).div_const _
  range t := by
    constructor <;> linarith [c.nonneg (1 - t), c.le_one (1 - t),
      c.nonneg (1 + t), c.le_one (1 + t)]
  left t ht := by
    dsimp only
    rw [c.zero_of_nonpos (1 + t) (by linarith), c.one_of_one_le (1 - t) (by linarith)]
    norm_num
  right t ht := by
    dsimp only
    rw [c.zero_of_nonpos (1 - t) (by linarith), c.one_of_one_le (1 + t) (by linarith)]
    norm_num
  partition t := by
    dsimp only
    rw [sub_neg_eq_add, ← sub_eq_add_neg]
    ring

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The two transition regions are disjoint. Their sum gives the specified
piecewise pregluing even at the four endpoints. -/
theorem preglue_eq_sum (c : PregluingCutoff) {S : ℝ} (hS : 0 ≤ S)
    (θ : ℝ) (u v : ℝ × ℝ → V) (q : ℝ × ℝ) :
    pregluedBubbleMap c.χ S θ u v q =
    c.χ (S - q.1) • u q +
    c.χ (S - (bubbleSeamPoint S θ q).1) • v (bubbleSeamPoint S θ q) := by
  have h : (bubbleSeamPoint S θ q).1 = 6 * S - q.1 := rfl
  unfold pregluedBubbleMap flattenEnd
  split_ifs <;> rw [h]
  · rw [c.one_of_one_le _ (by linarith), c.zero_of_nonpos _ (by linarith),
      one_smul, zero_smul, add_zero]
  · rw [c.zero_of_nonpos (S - (6 * S - q.1)) (by linarith), zero_smul, add_zero]
  · rw [c.zero_of_nonpos _ (by linarith), c.zero_of_nonpos _ (by linarith),
      zero_smul, zero_smul, add_zero]
  · rw [c.zero_of_nonpos (S - q.1) (by linarith), zero_smul, zero_add]
  · rw [c.zero_of_nonpos _ (by linarith), c.one_of_one_le _ (by linarith),
      zero_smul, one_smul, zero_add]

theorem preglue_swap (c : PregluingCutoff) {S : ℝ} (hS : 0 ≤ S)
    (θ : ℝ) (u v : ℝ × ℝ → V) (q : ℝ × ℝ) :
    pregluedBubbleMap c.χ S θ v u (bubbleSeamPoint S θ q) =
      pregluedBubbleMap c.χ S θ u v q := by
  rw [preglue_eq_sum c hS, preglue_eq_sum c hS,
    bubbleSeamPoint_involutive S θ q, add_comm]

end
end

section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {I : Context} {a : StableThickened I.J I.β (FinFam I.data I.B)}
    (S : Slice a.val)

abbrev regular := S.P.F.smoothLocus 𝓘(ℝ,BaseModel I.g (I.n+S.stab.ℓ))
  𝓘(ℝ,TotalModel I.g (I.n+S.stab.ℓ))

/-- All intersections with each fixed divisor form a finite set in the
centre fibre. This uses the original enumeration, with no genericity
assumption on different divisors. -/
theorem finite_hits (i : Fin I.r) :
    {q : S.P.F.fibre S.s | S.center.map q ∈ (S.input.Dpt i).carrier}.Finite := by
  let d := (S.index.symm i).1
  let f := fun j : Fin ((FinFam I.data I.B d).r) =>
    S.P.realise S.s (S.iso.hom (((S.enumerate d).symm j).val))
  apply (Set.finite_range f).subset
  intro q hq
  let w : ↥(a.val.u ⁻¹' (FinFam I.data I.B d).D.carrier) :=
    ⟨S.iso.hom.symm ((S.P.realise S.s).symm q), hq⟩
  refine ⟨S.enumerate d w, ?_⟩
  unfold f
  rw [Equiv.symm_apply_apply]
  change S.P.realise S.s (S.iso.hom (S.iso.hom.symm ((S.P.realise S.s).symm q))) = q
  rw [S.iso.hom.apply_symm_apply, Homeomorph.apply_symm_apply]

/-- `V` is a base neighbourhood and `W` a total-space neighbourhood of the
singular locus. They are chosen before shrinking the plumbing charts. -/
def Windows (V : Set S.P.B) (W : Set S.P.T) (B : Fin I.r → Set S.P.T) : Prop :=
  IsOpen V ∧ S.s ∈ V ∧ IsOpen W ∧ (regular S)ᶜ ⊆ W ∧
  (∀ i, IsOpen (B i) ∧ (S.center.pts i).val ∈ B i ∧
    (∀ q : S.P.F.fibre S.s, q.val ∈ closure (B i) →
      S.center.map q ∈ (S.input.Dpt i).carrier → q = S.center.pts i) ∧
    Disjoint (closure (B i)) W) ∧
  (∀ e t x, S.lam.value e t x = 0 ∨ t.val.2 ∉ W) ∧
  ∀ b ∈ V, ∀ t : Fin I.r → S.P.T, (∀ i, t i ∈ B i) →
    (∀ i, (b, fun j => t (S.index ⟨i,j⟩)) ∈ (S.lift i).domain) ∧
    ∀ e ht z x v, S.lam.pullback e b t ht z x v = S.sum t e b z x v

theorem windows (ha : S.Assembled) (hc : S.center.IsModuliPoint S.input) :
    ∃ V W B, Windows S V W B := by
  classical
  letI := S.P.geom.total_hausdorff
  letI : LocallyCompactSpace S.P.T := ChartedSpace.locallyCompactSpace (TotalModel I.g (I.n+S.stab.ℓ)) _
  obtain ⟨χ,hχ,hdom,he⟩ := ha
  obtain ⟨U,hU,T,hT,hsub⟩ := mem_nhds_prod_iff.mp hχ
  obtain ⟨V,hVU,hV,hVs⟩ := mem_nhds_iff.mp hU
  rw [nhds_pi] at hT
  obtain ⟨_,_,J,hJ,hJT⟩ := Filter.mem_pi.mp hT
  have hi (i : Fin I.r) : ∃ B : Set S.P.T, IsOpen B ∧ (S.center.pts i).val ∈ B ∧
      (∀ q : S.P.F.fibre S.s, q.val ∈ closure B →
        S.center.map q ∈ (S.input.Dpt i).carrier → q = S.center.pts i) ∧
      closure B ⊆ regular S ∧ B ⊆ J i := by
    let F := Subtype.val '' ({q : S.P.F.fibre S.s |
      S.center.map q ∈ (S.input.Dpt i).carrier} \ {S.center.pts i})
    have hF : IsClosed F := ((finite_hits S i).diff.image Subtype.val).isClosed
    have hnot : (S.center.pts i).val ∈ Fᶜ := by
      rintro ⟨q, hq, h⟩
      exact hq.2 (Subtype.ext h)
    have hN := inter_mem (hF.isOpen_compl.mem_nhds hnot)
      (inter_mem (S.P.geom.open_smooth.mem_nhds (hc.choose i)) (hJ i))
    obtain ⟨C,hC,hcl,hCs⟩ := exists_mem_nhds_isClosed_subset hN
    refine ⟨interior C,isOpen_interior,mem_interior_iff_mem_nhds.mpr hC,?_,?_,?_⟩
    · intro q hq hhit
      by_contra hne
      exact (hCs (hcl.closure_subset_iff.mpr interior_subset hq)).1 ⟨q,⟨hhit,hne⟩,rfl⟩
    · exact fun _ h => (hCs (hcl.closure_subset_iff.mpr interior_subset h)).2.1
    · exact fun _ h => (hCs (interior_subset h)).2.2
  choose B ho hb hu hr hj using hi
  obtain ⟨W,hW,hw,hl⟩ := S.lam.zero_near_nodes
  let O := W ∩ (⋃ i, closure (B i))ᶜ
  have hO : IsOpen O := hW.inter (isClosed_iUnion_of_finite fun i => isClosed_closure).isOpen_compl
  refine ⟨V,O,B,hV,hVs,hO,?_,?_,fun e t x => or_iff_not_imp_right.mpr fun ht => hl e t (not_not.mp ht).1 x,?_⟩
  · intro x hx
    refine ⟨hw hx, ?_⟩
    intro hm
    obtain ⟨i,hi⟩ := mem_iUnion.mp hm
    exact hx (hr i hi)
  · intro i
    exact ⟨ho i,hb i,hu i,Set.disjoint_left.mpr fun x hx h => h.2 (mem_iUnion.mpr ⟨i,hx⟩)⟩
  · intro b h t ht
    have heq : χ (b,t) = 1 := hsub ⟨hVU h,hJT (fun i _ => hj i (ht i))⟩
    refine ⟨hdom b t (by rw [heq]; exact one_ne_zero),?_⟩
    intro e hh z x v
    rw [he, heq, one_smul]
end

section
set_option maxHeartbeats 3500000
set_option maxRecDepth 4000

variable (I : Context)
local instance mt (I : Context) : TopologicalSpace I.Mod := I.τ I.B

/-- Only the data selected from the original comparison, before making
any plumbing choices. -/
structure Pointed where
  a : StableThickened I.J I.β (FinFam I.data I.B)
  S : Slice a.val
  U : Set S.Solutions
  O : Set I.Mod
  e : ↥U ≃ₜ ↥O
  origin : ↥U

variable {I} (A : Pointed I)

def Selected : Prop :=
  A.a.classOf = I.x ∧ A.S.Assembled ∧ A.S.RegularWith (supported I.data I.A I.B) ∧
  IsOpen A.U ∧ IsOpen A.O ∧ A.origin.val.val = A.S.center ∧ (A.e A.origin).val = I.x ∧
  ∀ y, A.S.Same y.val (A.e y).val

theorem select_pointed (I : Context) : ∃ A : Pointed I, Selected A := by
  obtain ⟨a,ha,S,hS,hr,hc,U,O,hU,hO,ho,e,he,hs⟩ := I.localSlice
  exact ⟨⟨a,S,U,O,e,⟨⟨S.center,hc⟩,ho⟩⟩,ha,hS,hr,hU,hO,rfl,he,hs⟩

theorem selected_center (h : Selected A) : A.S.center.IsModuliPoint A.S.input := by
  rw [← h.2.2.2.2.2.1]
  exact A.origin.val.property

/-- Data of the joint base coordinates. -/
structure Parameters where
  N : ℕ
  b : ℕ
  base : GWChartParameters N b → A.S.P.B
  inv : A.S.P.B → GWChartParameters N b
  Ω : Set (GWChartParameters N b)

variable {A} (P : Parameters A)

def presentation : Presentation I :=
  ⟨A.a,A.S,A.U,A.O,A.e,A.origin,P.N,P.b,6,1/2,P.base,P.inv,P.Ω⟩

def ChartOK : Prop :=
  2 * P.N + P.b = 2 * (3 * I.g + (I.n + A.S.stab.ℓ) - 3) ∧
  IsOpen P.Ω ∧ 0 ∈ P.Ω ∧ P.base 0 = A.S.s ∧ IsOpen (P.base '' P.Ω) ∧
  LeftInvOn P.inv P.base P.Ω ∧
  ContMDiffOn 𝓘(ℝ,GWChartParameters P.N P.b) 𝓘(ℝ, BaseModel I.g (I.n+A.S.stab.ℓ))
    ∞ P.base P.Ω ∧
  ContMDiffOn 𝓘(ℝ, BaseModel I.g (I.n+A.S.stab.ℓ)) 𝓘(ℝ,GWChartParameters P.N P.b)
    ∞ P.inv (P.base '' P.Ω)

theorem presentation_good (h : Selected A) (hp : ChartOK P) :
    (presentation P).Good := by
  obtain ⟨ha,hs,hr,hu,ho,hc,he,hy⟩ := h
  exact ⟨ha,hs,hr,hu,ho,hc,he,hy,le_rfl,
    show (0 : ℝ) < 1/2 by norm_num,show (1 : ℝ)/2 < 1 by norm_num,hp⟩



end

section
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

variable {I : Context} (g : G I)

/-- Marked sections sit on the compact part, so the value of a pregluing
which is frozen on its disks is frozen along every auxiliary mark. -/
theorem tips_fixed (hc : g.c.CoreAtlas)
    (hf : ∀ p ∈ g.D.Ω, ∀ i z, z ∈ disk 2 → g.u p (g.c.pos p i z) = g.u 0 (g.c.pos 0 i z))
    (p : g.D.P) (hp : p ∈ g.D.Ω) (k : Fin g.D.S.stab.ℓ) :
    g.u p (g.tip p k) = g.u 0 (g.tip 0 k) := by
  obtain ⟨_,hcov,_,_,_,_,hmark,hcore⟩ := hc.2 p hp
  have h1 : g.tip p k ∈ g.c.core p := hcore _
  have hsub : g.c.middle p (Real.exp (-1/4)) ⊆ g.c.middle p 1 := by
    rintro q ⟨j,z,⟨ha,hb,hc'⟩,rfl⟩
    have h : Real.exp (-1/4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    exact ⟨j,z,⟨ha,hb.trans h,hc'.trans h⟩,rfl⟩
  obtain ⟨i,z,hz,hpt⟩ := hcov (show g.tip p k ∈ (g.c.middle p (Real.exp (-1/4)))ᶜ
    from fun h => h1 (hsub h))
  have hz' : z ∈ disk 2 := Metric.ball_subset_ball (by norm_num : (1:ℝ) ≤ 2) hz
  have h0 : g.c.pos 0 i z = g.tip 0 k :=
    Subtype.ext ((hmark i z hz' (Fin.natAdd I.n k)).mp (congrArg Subtype.val hpt))
  rw [← hpt, ← h0]
  exact hf p hp i z hz'

/-- A single linear coordinate system suffices at the nodes. It does not
supply a varying tangent frame along the compact part. -/
def modelFrame (I : Context) : I.V ≃ₗ[ℝ] I.R := by
  letI := I.J.ac.finite
  exact LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,Module.finrank_self,mul_one])
end
variable {I : Context}

/-- A segment of any one of the two logarithms, viewed from either
branch. The zero and full segments are included. -/
def TubeWindow (T : Tube I) (x : I.X) (U : Set I.X) : Prop :=
  IsOpen U ∧ x ∈ U ∧ ∀ z ∈ U, (x,z) ∈ T.target ∧
    ∀ t ∈ Icc (0:ℝ) 1, (⟨x, t • T.log x z⟩ : I.TX) ∈ T.source ∧
      ∀ w ∈ U, (w,T.exp x (t • T.log x z)) ∈ T.target

/-- Adaptedness is only imposed at the original finite set of auxiliary
images. No chart, radius, or domain enters this predicate. -/
def Adapted {a : ThickenedMap I.J I.β (FinFam I.data I.B)} (S : Slice a) (T : Tube I) : Prop :=
  ∀ i : Fin S.stab.ℓ,
    let x := S.center.map ⟨S.P.F.mark (Fin.natAdd I.n i) S.s, S.P.F.mark_section _ _⟩
    ∀ᶠ v : I.V in 𝓝 0, T.exp x v ∈ S.stab.D.interior ↔ v ∈ S.stab.D.tangent x

/-- 2. Pardon B.3, before (B.3.1). -/
def TubeProblem : Prop :=
  ∀ (I : Context) {a : ThickenedMap I.J I.β (FinFam I.data I.B)} (S : Slice a),
    S.center.IsModuliPoint S.input →
    ∃ T : Tube I, T.Good ∧ Adapted S T ∧ ∀ x : I.X, ∃ U, TubeWindow T x U

variable {A : Pointed I} {P : Parameters A}

abbrev Central (A : Pointed I) := ↥(A.S.P.F.fibre A.S.s)
abbrev Disks (P : Parameters A) := Cover (presentation P)

/-- Use the actual fibre point as the index, before numbering the nodes.
The conditions on W concern just the central singular points. -/
def SmallNodes (T : Tube I) (W : Central A → Set I.X) : Prop :=
  ∀ z, z.val ∉ regular A.S → TubeWindow T (A.S.center.map z) (W z)

/-- Radius two clearance includes the annuli needed for the fixed collars.
Marks are excluded even when the prescribed closed set is empty. -/
def Clearance (c : Disks P) (K : Set A.S.P.T) (W : Central A → Set I.X) : Prop :=
  (∀ p ∈ P.Ω, Disjoint (Subtype.val '' c.middle p 2) K ∧
    ∀ l, A.S.P.F.mark l (P.base p) ∉ Subtype.val '' c.middle p 2) ∧
  ∀ j : Fin P.N, ∀ z : Central A, z.val = (c.pair 0 j 0).val →
    ∀ y : Central A, (∃ q ∈ ann 0 2, y.val = (c.pair 0 j q).val) →
      A.S.center.map y ∈ W z

/-- 1. B.2.1–5. Nodal coordinates can be made arbitrarily small both
in the total space and as seen by the central map. No compact atlas is
required of c at this stage. -/
def NodeProblem : Prop :=
  ∀ (I : Context) (A : Pointed I), Selected A →
    ∀ K : Set A.S.P.T, IsClosed K → (∀ z : Central A, z.val ∈ K → z.val ∈ regular A.S) →
    ∀ W : Central A → Set I.X, (∀ z, z.val ∉ regular A.S →
      IsOpen (W z) ∧ A.S.center.map z ∈ W z) →
      ∃ (P : Parameters A) (c : Disks P), ChartOK P ∧ c.NodeAtlas ∧ Clearance c K W

/-- Changing the open domain leaves the type of every fibre and cylinder
definitionally unchanged. -/
def restrictBase (P : Parameters A) (U : Set (GWChartParameters P.N P.b)) : Parameters A :=
  {P with Ω := U}

/-- The literal equalities below preserve the parametrizations, not just
the images of the annular charts. The equality of presentations includes
the pointed comparison, both dimensions, k, δ, base and its inverse. -/
def Retains (c : Disks P) (U : Set (GWChartParameters P.N P.b))
    (d : Disks (restrictBase P U)) : Prop :=
  U ⊆ P.Ω ∧ IsOpen U ∧ 0 ∈ U ∧
  presentation (restrictBase P U) = {presentation P with Ω := U} ∧
  d.pair = c.pair ∧ d.xy = c.xy ∧ d.cyl = c.cyl

/-- Labels, stated independently of any eventual pregluing or frame. -/
def LabelData (d : Disks P) (B : Fin I.r → Set A.S.P.T) : Prop :=
  (∀ i, IsOpen (B i) ∧ (A.S.center.pts i).val ∈ B i ∧
    ∀ q : Central A, q.val ∈ closure (B i) →
      A.S.center.map q ∈ (A.S.input.Dpt i).carrier → q = A.S.center.pts i) ∧
  ∀ p ∈ P.Ω,
    (∀ i (q : (presentation P).C p), q.val ∈ closure (B i) → q ∈ d.core p ∧
      q.val ∈ regular A.S) ∧
    (∀ e t x, (A.S.lam.value e t x = 0 ∨ t.val.2 ∉ Subtype.val '' d.middle p 1)) ∧
    ∀ t : Fin I.r → A.S.P.T, (∀ i, t i ∈ B i) →
      (∀ i, (P.base p, fun j => t (A.S.index ⟨i,j⟩)) ∈ (A.S.lift i).domain) ∧
      ∀ e ht z x v, A.S.lam.pullback e (P.base p) t ht z x v =
        A.S.sum t e (P.base p) z x v

/-- The label assertions are inherited after the base restriction. -/
theorem labelData_of_windows {V : Set A.S.P.B} {O : Set A.S.P.T}
    {B : Fin I.r → Set A.S.P.T} {W : Central A → Set I.X}
    (h : Windows A.S V O B) (d : Disks P) (hv : MapsTo P.base P.Ω V)
    (hd : Clearance d Oᶜ W) : LabelData d B := by
  obtain ⟨_,_,_,hs,hb,hz,he⟩ := h
  refine ⟨fun i => ⟨(hb i).1,(hb i).2.1,(hb i).2.2.1⟩,?_⟩
  intro p hp
  have hm : Subtype.val '' d.middle p 1 ⊆ O := by
    rintro t ⟨q,⟨j,z,⟨ha,hx,hy⟩,rfl⟩,rfl⟩
    by_contra hn
    have h12 : (1:ℝ) < 2 := by norm_num
    exact Set.disjoint_left.mp (hd.1 p hp).1
      ⟨_,⟨j,z,⟨ha,hx.trans h12,hy.trans h12⟩,rfl⟩,rfl⟩ hn
  refine ⟨?_,?_,he _ (hv hp)⟩
  · intro i q hq
    have hn : q.val ∉ O := Set.disjoint_left.mp (hb i).2.2.2 hq
    exact ⟨fun h => hn (hm ⟨q,h,rfl⟩), by_contra fun h => hn (hs h)⟩
  · intro e t x
    exact (hz e t x).imp_right (fun h hh => h (hm hh))

/-- 3. B.1.7–9, B.2.1–6. Only the open base may shrink. The inputs V, O
and B are the original label and perturbation windows, not new choices. -/
def CoreProblem : Prop :=
  ∀ (I : Context) (A : Pointed I), Selected A →
    ∀ (V : Set A.S.P.B) (O : Set A.S.P.T) (B : Fin I.r → Set A.S.P.T),
    Windows A.S V O B →
    ∀ (P : Parameters A) (c : Disks P) (W : Central A → Set I.X),
    ChartOK P → c.NodeAtlas → Clearance c Oᶜ W →
    ∃ (U : Set (GWChartParameters P.N P.b)) (d : Disks (restrictBase P U)),
      Retains c U d ∧ MapsTo P.base U V ∧ ChartOK (restrictBase P U) ∧
      d.NodeAtlas ∧ Clearance d Oᶜ W ∧ d.CoreAtlas ∧ LabelData d B

/-- 4. B.3.1–3. Only the actual map and local frames remain to be chosen. -/
def PreglueProblem : Prop :=
  ∀ (I : Context) (A : Pointed I), Selected A →
    ∀ (T : Tube I), T.Good → Adapted A.S T →
    ∀ (P : Parameters A) (d : Disks P) (W : Central A → Set I.X)
      (K : Set A.S.P.T) (B : Fin I.r → Set A.S.P.T),
    SmallNodes T W → ChartOK P → d.NodeAtlas → Clearance d K W →
    d.CoreAtlas → LabelData d B →
    ∃ (u : ∀ p, (presentation P).C p → I.X)
      (frame : Fin d.m → PlaneCoord → I.V ≃ₗ[ℝ] I.R),
      (⟨presentation P,d,T,blend,partitionOf blend,u,fun _ => modelFrame I,frame,B⟩ : G I).Preglue

/-- The only dependency order is the mathematical one. Tubular radii
are fixed before the two branch disks are chosen. -/
theorem reduce (nodes : NodeProblem) (tubes : TubeProblem)
    (cores : CoreProblem) (glue : PreglueProblem) : Plumbing := by
  intro I
  obtain ⟨A,hA⟩ := select_pointed I
  have hc := selected_center A hA
  obtain ⟨T,hT,ht,hsmall⟩ := tubes I A.S hc
  choose R hr using hsmall
  let W : Central A → Set I.X := fun z => R (A.S.center.map z)
  have hw : SmallNodes T W := fun z _ => hr _
  obtain ⟨V,O,B,hB⟩ := windows A.S hA.2.1 hc
  have hK : Oᶜ ⊆ regular A.S := by
    intro x hx
    by_contra h
    exact hx (hB.2.2.2.1 h)
  obtain ⟨P,c,hp,hn,hclear⟩ := nodes I A hA Oᶜ hB.2.2.1.isClosed_compl (fun _ hz => hK hz) W
    (fun z hz => ⟨(hw z hz).1,(hw z hz).2.1⟩)
  obtain ⟨U,d,_,_,hp',hn',hclear',hcore,hlabels⟩ :=
    cores I A hA V O B hB P c W hp hn hclear
  obtain ⟨u,frame,hg⟩ := glue I A hA T hT ht (restrictBase P U) d W Oᶜ B hw hp' hn'
    hclear' hcore hlabels
  exact ⟨⟨presentation (restrictBase P U),d,T,blend,partitionOf blend,u,
    fun _ => modelFrame I,frame,B⟩, presentation_good _ hA hp',hcore,hn',hT,hg,hlabels⟩

end ImplicitAtlas.Full.GW.AtlasPlumbing
