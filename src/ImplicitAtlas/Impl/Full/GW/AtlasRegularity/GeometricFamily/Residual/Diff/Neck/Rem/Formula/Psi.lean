import ImplicitAtlas.Specs.Full.GW.AtlasFamilyResidualNeckRem
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist.Basic

/-!
# The local one-jet operator of the neck/end remainder

`psi g j` is the Cauchy–Riemann expression `nform2` read from a one-jet of the base map and a
one-jet of the field.  It is smooth on `psiDom g j`, its field derivative is `dnform2`, and it is
odd in the two derivative slots.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyResidualNeckRem
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckGeom
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
open Set Filter
open scoped Topology ContDiff Classical Manifold

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Formula

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

variable {I : Context}

/-- The argument of `nform2` read from a one-jet of the base map and of the field. -/
def psiArg (a : Fin 2) (q : JetBase I × JetField I) :
    (I.V × I.R) × (I.V × I.R) × (I.V × I.R) :=
  ((q.1.1, q.2.1), (q.1.2 (planeDir a), q.2.2 (planeDir a)),
    (q.1.2 (planeDir (1 - a)), q.2.2 (planeDir (1 - a))))

/-- The local one-jet operator. -/
def psi (g : G I) (j : Fin g.D.N) (q : JetBase I × JetField I) : AtlasFamilyNeck.Values I :=
  fun l => nform2 g j (cst l.1) l.2 (psiArg l.1 q)

/-- The open set on which `psi` is smooth. -/
def psiDom (g : G I) (j : Fin g.D.N) : Set (JetBase I × JetField I) :=
  {q | (q.1.1, q.2.1) ∈ exp2Dom g j}

lemma psiDom_open {g : G I} (hg : g.Good) (j : Fin g.D.N) : IsOpen (psiDom g j) :=
  (exp2Dom_open hg j).preimage (continuous_fst.fst.prod_mk continuous_snd.fst)

lemma nform2_smooth {g : G I} (hg : g.Good) (j : Fin g.D.N) (c : ℝ)
    (i : G.UnitFrame (I := I)) :
    ContDiffOn ℝ ∞ (nform2 g j c i) (exp2Dom g j ×ˢ univ ×ˢ univ) := by
  have h1 : ContDiffOn ℝ ∞
      (fun q : (I.V × I.R) × (I.V × I.R) × (I.V × I.R) => tubeD2 g j (q.1, q.2.1))
      (exp2Dom g j ×ˢ univ ×ˢ univ) :=
    (tubeD2_smooth hg j).comp
      (contDiffOn_fst.prod (contDiff_fst.comp contDiff_snd).contDiffOn)
      (fun q hq => ⟨hq.1, mem_univ _⟩)
  have h2 : ContDiffOn ℝ ∞
      (fun q : (I.V × I.R) × (I.V × I.R) × (I.V × I.R) => tubeD2 g j (q.1, q.2.2))
      (exp2Dom g j ×ˢ univ ×ˢ univ) :=
    (tubeD2_smooth hg j).comp
      (contDiffOn_fst.prod (contDiff_snd.comp contDiff_snd).contDiffOn)
      (fun q hq => ⟨hq.1, mem_univ _⟩)
  exact (frameL g j i).contDiff.comp_contDiffOn
    ((h1.add (((endoL g j).contDiff.comp_contDiffOn h2).const_smul c)).const_smul (1 / 2 : ℝ))

lemma psiArg_contDiff (a : Fin 2) : ContDiff ℝ ∞ (psiArg (I := I) a) := by
  have hP : ∀ d : Fin 2, ContDiff ℝ ∞ (fun q : JetBase I × JetField I => q.1.2 (planeDir d)) :=
    fun d => (ContinuousLinearMap.apply ℝ I.V (planeDir d)).contDiff.comp
      (contDiff_snd.comp contDiff_fst)
  have hQ : ∀ d : Fin 2, ContDiff ℝ ∞ (fun q : JetBase I × JetField I => q.2.2 (planeDir d)) :=
    fun d => (ContinuousLinearMap.apply ℝ I.R (planeDir d)).contDiff.comp
      (contDiff_snd.comp contDiff_snd)
  exact ((contDiff_fst.comp contDiff_fst).prod (contDiff_fst.comp contDiff_snd)).prod
    (((hP a).prod (hQ a)).prod ((hP (1 - a)).prod (hQ (1 - a))))

lemma psi_smooth {g : G I} (hg : g.Good) (j : Fin g.D.N) :
    ContDiffOn ℝ ∞ (psi g j) (psiDom g j) := by
  refine contDiffOn_pi.2 fun l => ?_
  exact (nform2_smooth hg j (cst l.1) l.2).comp (psiArg_contDiff l.1).contDiffOn
    (fun q hq => ⟨hq, mem_univ _, mem_univ _⟩)

/-- The field derivative of `psi` is the explicit directional derivative `dnform2`. -/
lemma fderiv_psi_apply {g : G I} (hg : g.Good) (j : Fin g.D.N) (xb : JetBase I) {u v : JetField I}
    (hq : (xb.1, u.1) ∈ exp2Dom g j) (a : Fin 2) (i : G.UnitFrame (I := I)) :
    fderiv ℝ (fun q : JetField I => psi g j (xb, q)) u v (a, i) =
      dnform2 g j (cst a) i xb.1 u.1 v.1 (xb.2 (planeDir a)) (xb.2 (planeDir (1 - a)))
        (u.2 (planeDir a)) (u.2 (planeDir (1 - a)))
        (v.2 (planeDir a)) (v.2 (planeDir (1 - a))) := by
  have hpair : ContDiff ℝ ∞ (fun q : JetField I => (xb, q)) := contDiff_const.prod contDiff_id
  have hdiff : DifferentiableAt ℝ (fun q : JetField I => psi g j (xb, q)) u := by
    have h1 : DifferentiableAt ℝ (psi g j) (xb, u) :=
      ((psi_smooth hg j).contDiffAt ((psiDom_open hg j).mem_nhds hq)).differentiableAt (by simp)
    exact h1.comp u (hpair.differentiable (by simp)).differentiableAt
  have hline : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have hdiff' : HasFDerivAt (fun q : JetField I => psi g j (xb, q))
      (fderiv ℝ (fun q : JetField I => psi g j (xb, q)) u) (u + (0 : ℝ) • v) := by
    simpa using hdiff.hasFDerivAt
  have hcomp := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => u + t • v)
    (l := fun q : JetField I => psi g j (xb, q)) (0 : ℝ) hdiff' hline
  have h_ai := hasDerivAt_pi.1 hcomp (a, i)
  have h2 : HasDerivAt (fun t : ℝ => nform2 g j (cst a) i ((xb.1, u.1 + t • v.1),
        (xb.2 (planeDir a), u.2 (planeDir a) + t • v.2 (planeDir a)),
        (xb.2 (planeDir (1 - a)), u.2 (planeDir (1 - a)) + t • v.2 (planeDir (1 - a)))))
      (fderiv ℝ (fun q : JetField I => psi g j (xb, q)) u v (a, i)) 0 := h_ai
  exact h2.unique (hasDerivAt_nform2 hg j (cst a) i (w := v.1) hq _ _ _ _ _ _)

lemma nform2_neg (g : G I) (j : Fin g.D.N) (c : ℝ) (i : G.UnitFrame (I := I)) (q : I.V × I.R)
    (dx₁ dx₂ : I.V) (dv₁ dv₂ : I.R) :
    nform2 g j c i (q, (-dx₁, -dv₁), (-dx₂, -dv₂)) =
      -nform2 g j c i (q, (dx₁, dv₁), (dx₂, dv₂)) := by
  rw [nform2_expand, nform2_expand]
  simp only [map_neg, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  ring

lemma dnform2_neg (g : G I) (j : Fin g.D.N) (c : ℝ) (i : G.UnitFrame (I := I))
    (x : I.V) (v w : I.R) (dx₁ dx₂ : I.V) (dv₁ dv₂ dw₁ dw₂ : I.R) :
    dnform2 g j c i x v w (-dx₁) (-dx₂) (-dv₁) (-dv₂) (-dw₁) (-dw₂) =
      -dnform2 g j c i x v w dx₁ dx₂ dv₁ dv₂ dw₁ dw₂ := by
  unfold dnform2
  simp only [map_neg, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  ring

lemma psi_neg (g : G I) (j : Fin g.D.N) (X : I.V) (P : PlaneCoord →L[ℝ] I.V) (U : I.R)
    (Q : PlaneCoord →L[ℝ] I.R) :
    psi g j ((X, -P), (U, -Q)) = -psi g j ((X, P), (U, Q)) := by
  funext l
  exact nform2_neg g j (cst l.1) l.2 (X, U) (P (planeDir l.1)) (P (planeDir (1 - l.1)))
    (Q (planeDir l.1)) (Q (planeDir (1 - l.1)))

/-- The remainder of `psi` changes sign when both one-jet derivatives change sign. -/
lemma remOp_psi_neg {g : G I} (hg : g.Good) (j : Fin g.D.N) (X : I.V) (P : PlaneCoord →L[ℝ] I.V)
    {U V : I.R} {Q W : PlaneCoord →L[ℝ] I.R} (hq : (X, U) ∈ exp2Dom g j) :
    remOp (psi g j) (X, -P) (U, -Q) (V, -W) = -remOp (psi g j) (X, P) (U, Q) (V, W) := by
  have hsum : ((U, -Q) : JetField I) + (V, -W) = (U + V, -(Q + W)) := by
    rw [Prod.mk_add_mk, neg_add]
  have hsum' : ((U, Q) : JetField I) + (V, W) = (U + V, Q + W) := rfl
  funext l
  obtain ⟨a, i⟩ := l
  simp only [remOp, Pi.sub_apply, Pi.neg_apply]
  rw [hsum, hsum', psi_neg, psi_neg, fderiv_psi_apply hg j (X, -P) (u := (U, -Q)) hq,
    fderiv_psi_apply hg j (X, P) (u := (U, Q)) hq]
  simp only [Pi.neg_apply, ContinuousLinearMap.neg_apply]
  rw [dnform2_neg]
  ring

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Formula
