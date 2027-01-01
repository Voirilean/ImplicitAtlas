import ImplicitAtlas.Specs.Full.GW.AtlasFamilyLinearResidual
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Surface

noncomputable section
open Set Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidual
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Basic

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

/-- Every nonzero point of a plumbing annulus belongs to a valid cylinder. -/
theorem annulus_cases {a : ℂ} {z : ℂ × ℂ} (hz : z ∈ ann a (Real.exp (-1/4))) :
    (a = 0 ∧ z = 0) ∨ ∃ b y, valid a (y 1) ∧ box a b y = z := by
  by_cases h : z = 0
  · exact Or.inl ⟨hz.1.symm.trans (by simp [h]), h⟩
  right
  obtain ⟨b, hb⟩ : ∃ b, cmp b z ≠ 0 := by
    by_cases h₁ : z.1 = 0
    · exact ⟨false, fun h₂ => h (Prod.ext h₁ h₂)⟩
    exact ⟨true, h₁⟩
  obtain ⟨y, hy, hs⟩ := disc_surj hb
  refine ⟨b, y, ?_, box_eq hz.1 hy⟩
  have neg : ∀ d, cmp d z ≠ 0 → Real.log ‖cmp d z‖ < 0 := by
    intro d hd
    exact Real.log_neg (norm_pos_iff.mpr hd) ((cmp_norm_lt hz d).trans
      (Real.exp_lt_one_iff.mpr (by norm_num)))
  rw [hs]
  refine ⟨neg_nonneg.mpr (neg b hb).le, or_iff_not_imp_left.mpr ?_⟩
  intro ha
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp (hz.1.symm ▸ ha)
  have hlog := log_add_of_mul (V := ℝ) (fun _ _ => 0) (fun _ => rfl) ha hz.1
  have hx : Real.log ‖z.1‖ < 0 := neg true h₁
  have hy' : Real.log ‖z.2‖ < 0 := neg false h₂
  cases b <;> simp only [Plumbing.Preglue.Basic.cmp, Bool.false_eq_true, ↓reduceIte] <;> linarith

variable {I : Context} {g : G I} {w : W g} {p : g.D.P}

theorem cover_induction (hg : g.Good) (hp : p ∈ g.D.Ω) (P : g.D.C p → Prop)
    (core : ∀ i z, z ∈ disk 2 → P (g.c.pos p i z))
    (node : ∀ j, p.1 j = 0 → P (g.c.pair p j 0))
    (cyl : ∀ j b y, valid (p.1 j) (y 1) → P (g.c.endPt p j b y)) :
    ∀ q, P q := by
  intro q
  by_cases hm : q ∈ g.c.middle p (Real.exp (-1/4))
  · obtain ⟨j, z, hz, rfl⟩ := hm
    rcases annulus_cases hz with ⟨ha, rfl⟩ | ⟨b, y, hv, rfl⟩
    · exact node j ha
    have hy : y ∈ wide (p.1 j) :=
      ⟨by linarith [hv.1], hv.2.imp_right (fun h => by linarith)⟩
    have he := (((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 y hy).1)
    rw [← he]
    exact cyl j b y hv
  obtain ⟨i, z, hz, rfl⟩ := (hg.2.1.2 p hp).2.1 hm
  exact core i z (Metric.ball_subset_ball (by norm_num : (1:ℝ) ≤ 2) hz)

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem bubble_axpy (χ : ℝ → ℝ) (S θ : ℝ) (PT : ℝ → V → V → V →ₗ[ℝ] V)
    (u u' x x' y y' : ℝ × ℝ → V) (n m : V) (U : ℝ × ℝ → V) (q : ℝ × ℝ) (r : ℝ) :
    pregluedBubbleField χ S θ PT u u' (r • x + y) (r • x' + y') (r • n + m) U q =
      r • pregluedBubbleField χ S θ PT u u' x x' n U q +
        pregluedBubbleField χ S θ PT u u' y y' m U q := by
  unfold pregluedBubbleField
  split_ifs <;> simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul] <;> module

end

/-- The pregluing map is initially only a function. Its linearity follows from
the formula on the two branches and the faithful realization of fields. -/
theorem pre_axpy (hg : g.Good) (hp : p ∈ g.D.Ω) (hs : w.SpacesAt p)
    (hi : ∀ κ : w.K, w.Insert p true κ.val (w.pre p κ))
    (r : ℝ) (x y : w.K) :
    w.pre p (r • x + y) = r • w.pre p x + w.pre p y := by
  apply hs.2.2.2.2.1
  apply Prod.ext
  · change w.fld p _ = w.fld p _
    funext q
    refine cover_induction hg hp
      (fun z => w.fld p (w.pre p (r • x + y)) z =
        w.fld p (r • w.pre p x + w.pre p y) z) ?_ ?_ ?_ q
    · intro i z hz
      have h : ∀ k : w.K, w.fld p (w.pre p k) (g.c.pos p i z) =
          w.fld 0 k.val (g.c.pos 0 i z) :=
        fun k => (g.frame i z).injective ((hi k).2.1 i z hz)
      simp only [h, Submodule.coe_add, Submodule.coe_smul_of_tower, map_add, map_smul,
        Pi.add_apply, Pi.smul_apply]
    · intro j hj
      have h : ∀ k : w.K, w.fld p (w.pre p k) (g.c.pair p j 0) =
          w.fld 0 k.val (g.c.pair 0 j 0) := fun k => ((hi k).2.2 j).1 hj
      simp only [h, Submodule.coe_add, Submodule.coe_smul_of_tower, map_add, map_smul,
        Pi.add_apply, Pi.smul_apply]
    · intro j b z hz
      rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply]
      rw [((hi _).2.2 j).2 b z hz, ((hi x).2.2 j).2 b z hz, ((hi y).2.2 j).2 b z hz]
      by_cases ha : p.1 j = 0
      · simp only [ha, ↓reduceIte, Submodule.coe_add, Submodule.coe_smul_of_tower,
          map_add, map_smul, Pi.add_apply, Pi.smul_apply]
      simp only [if_neg ha, ↓reduceIte, Submodule.coe_add, Submodule.coe_smul_of_tower,
        map_add, map_smul, Pi.add_apply, Pi.smul_apply]
      exact bubble_axpy _ _ _ _ _ _
        (fun q => w.fld 0 x.val (g.c.endPt 0 j b (plane q.1 q.2)))
        (fun q => w.fld 0 x.val (g.c.endPt 0 j (!b) (plane q.1 q.2)))
        (fun q => w.fld 0 y.val (g.c.endPt 0 j b (plane q.1 q.2)))
        (fun q => w.fld 0 y.val (g.c.endPt 0 j (!b) (plane q.1 q.2)))
        _ _ _ _ _
  · change w.coeff p _ = w.coeff p _
    simp only [fun k => (hi k).1, Submodule.coe_add, Submodule.coe_smul_of_tower,
      map_add, map_smul]


theorem pre_linear (hg : g.Good) (hw : w.Good) :
    ∀ᶠ p in 𝓝 (0 : g.D.P), ∃ L : w.K →ₗ[ℝ] (w.f p).X, ∀ x, L x = w.pre p x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ho,hz,_⟩ := hg.1
  filter_upwards [ho.mem_nhds hz, hw.2.2.2.2.2] with p hp h
  have ha := pre_axpy hg hp h.1 h.2.2.1
  refine ⟨{ toFun := w.pre p
            map_add' := ?_
            map_smul' := ?_ }, fun _ => rfl⟩
  · intro x y
    simpa only [one_smul] using ha 1 x y
  · intro r x
    simpa only [RingHom.id_apply, hw.2.2.1 p, add_zero] using ha r x 0

section
variable {P E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {l : Filter P} {H : P → Type}
  [∀ p, NormedAddCommGroup (H p)] [∀ p, NormedSpace ℝ (H p)]

/-- Pointwise bounds suffice in a fixed finite dimensional source, even with
varying target norms. The constant also works in rank zero. -/
theorem finite_uniform (R : P → ℝ) (hr : ∀ p, 0 ≤ R p) (T : ∀ p, E → H p)
    (hl : ∀ᶠ p in l, ∃ L : E →ₗ[ℝ] H p, ∀ x, L x = T p x)
    (hb : ∀ x, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in l, ‖T p x‖ ≤ C * R p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in l, ∀ x, ‖T p x‖ ≤ C * R p * ‖x‖ := by
  classical
  let b := Module.finBasis ℝ E
  let e := fun i => (b.coord i).toContinuousLinearMap
  choose C hC hest using fun i => hb (b i)
  have hsum : 0 ≤ ∑ i, ‖e i‖ * C i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (hC _)
  refine ⟨(∑ i, ‖e i‖ * C i) + 1, by positivity, ?_⟩
  filter_upwards [hl, eventually_all.mpr hest] with p hp h
  obtain ⟨L, heq⟩ := hp
  intro x
  calc
    ‖T p x‖ = ‖∑ i, (b.repr x i) • L (b i)‖ := by
      conv_lhs => rw [← heq x, ← b.sum_repr x, map_sum]
      simp only [map_smul, b.sum_repr]
    _ ≤ ∑ i, ‖(b.repr x i) • L (b i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖e i‖ * C i * R p * ‖x‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, heq]
      calc
        _ ≤ (‖e i‖ * ‖x‖) * (C i * R p) :=
          mul_le_mul ((e i).le_opNorm x) (h i) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (hr p)) (norm_nonneg _)

end

local instance modTop (I : Context) : TopologicalSpace I.Mod := I.τ I.B
local instance zTop (I : Context) : TopologicalSpace I.Z :=
  paramTopology (FinFam I.data (I.B \ I.A))

theorem rate_nonneg (σ : Sites w) (p : g.D.P) : 0 ≤ (family I g w σ).rate p := by
  change 0 ≤ gwErrorRate g.D.δ p.1 ‖p.2‖
  unfold gwErrorRate
  refine add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ => ?_)
  split <;> positivity

/-- No neck is smoothed at the base point. In particular the kernel vectors
are inserted as themselves, without any choice of normalization. -/
theorem pre_origin (hg : g.Good) (hw : w.Good) (x : w.K) :
    w.pre 0 x = x.val := by
  have h0 := hw.2.2.2.2.2.self_of_nhds
  have hi := h0.2.2.1 x
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hz,_⟩ := hg.1
  apply h0.1.2.2.2.2.1
  apply Prod.ext
  · change w.fld 0 (w.pre 0 x) = w.fld 0 x.val
    funext q
    refine cover_induction hg hz (fun z => w.fld 0 (w.pre 0 x) z = w.fld 0 x.val z)
      ?_ ?_ ?_ q
    · intro i z h
      exact (g.frame i z).injective (hi.2.1 i z h)
    · intro j hj
      exact (hi.2.2 j).1 hj
    · intro j b y hy
      have hj : (0 : g.D.P).1 j = 0 := rfl
      simpa only [hj, ↓reduceIte, plane_eta] using (hi.2.2 j).2 b y hy
  · exact hi.1

theorem kernelDefect_origin (hg : g.Good) (hw : w.Good) (x : w.K) :
    kernelDefect w 0 x = 0 := by
  have hx : (w.f 0).D x.val = 0 := x.property
  rw [kernelDefect, pre_origin hg hw x, hx, map_zero]

theorem reduce (hc : LinearCoreBound) (hn : LinearNeckBound) : KernelLinearizedBound := by
  intro I g w σ hg hw hi
  letI : FiniteDimensional ℝ w.K := hi.2.2.1
  apply finite_uniform (H := fun p => (w.f p).H) (family I g w σ).rate (rate_nonneg σ)
    (fun p x => (w.f p).D (w.pre p x))
  · filter_upwards [pre_linear hg hw] with p hp
    obtain ⟨L,hL⟩ := hp
    exact ⟨(w.f p).D.toLinearMap.comp L, fun x => congrArg (w.f p).D (hL x)⟩
  intro x
  choose A hA heA using hc I g w σ hg hw hi x
  choose B hB heB using hn I g w σ hg hw hi x
  have hsum : 0 ≤ (∑ i, A i) + ∑ j, B j :=
    add_nonneg (Finset.sum_nonneg fun i _ => hA i) (Finset.sum_nonneg fun j _ => hB j)
  refine ⟨Real.sqrt ((∑ i, A i) + ∑ j, B j), Real.sqrt_nonneg _, ?_⟩
  filter_upwards [eventually_all.mpr heA, eventually_all.mpr heB, hw.2.2.2.2.2] with p hp hq hf
  obtain ⟨_, a, b, ha, hb, hab⟩ :=
    hf.1.2.2.2.1 ((w.f p).D (w.pre p x))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (rate_nonneg σ p))).mp
  rw [hab, mul_pow, Real.sq_sqrt hsum, add_mul, Finset.sum_mul, Finset.sum_mul]
  exact add_le_add (Finset.sum_le_sum fun i _ => hp i _ (ha i))
    (Finset.sum_le_sum fun j _ => hq j _ (hb j))

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin
end
