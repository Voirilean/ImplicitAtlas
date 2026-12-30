import Mathlib

/-! Differentiating transition identities in an arbitrary base
direction gives the normalized Čech cochain for the second family. -/
noncomputable section
open Set Filter
open scoped Topology
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Transport
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def partialBase (f : ℂ × E → ℂ) (z : ℂ) (v : E) := fderiv ℂ f (z,0) (0,v)

def coefficient (f : ℂ × E → ℂ) (g : ℂ → ℂ) (v : E) (z : ℂ) :=
  partialBase f z v / deriv g z

theorem coefficient_hol {U : Set ℂ} {f : ℂ × E → ℂ} {g : ℂ → ℂ} (v : E)
    (hf : ∀ z ∈ U, AnalyticAt ℂ f (z,0)) (hg : ∀ z ∈ U, AnalyticAt ℂ g z)
    (hn : ∀ z ∈ U, deriv g z ≠ 0) :
    DifferentiableOn ℂ (coefficient f g v) U := by
  intro z hz
  have ha : DifferentiableAt ℂ (fun w => fderiv ℂ f (w,0)) z :=
    (hf z hz).fderiv.differentiableAt.comp z (differentiableAt_id.prod (differentiableAt_const _))
  obtain ⟨V,hV,ho,hzV⟩ := mem_nhds_iff.mp (hg z hz).eventually_analyticAt
  have hd := AnalyticOnNhd.deriv (s := V) (fun x hx => hV hx) z hzV
  exact ((ha.clm_apply (differentiableAt_const (0,v))).div hd.differentiableAt (hn z hz)).differentiableWithinAt

theorem vertical {f : ℂ × E → ℂ} {g : ℂ → ℂ} {z : ℂ}
    (hd : DifferentiableAt ℂ f (z,0)) (h0 : ∀ᶠ x in 𝓝 z, f (x,0) = g x) (w : ℂ) (v : E) :
    fderiv ℂ f (z,0) (w,v) = deriv g z * w + partialBase f z v := by
  have h : HasDerivAt (fun x => (x,(0 : E))) ((1 : ℂ),(0 : E)) z :=
    (hasDerivAt_id z).prod (hasDerivAt_const z _)
  have he : HasDerivAt g (fderiv ℂ f (z,0) (1,0)) z :=
    (hd.hasFDerivAt.comp_hasDerivAt z h).congr_of_eventuallyEq (h0.mono (fun _ hh => hh.symm))
  have e : ((w,v) : ℂ × E) = w • ((1 : ℂ),(0 : E)) + (0,v) := by simp
  rw [e,map_add,map_smul,smul_eq_mul,he.deriv,mul_comm]
  rfl

theorem cocycle {f g h : ℂ × E → ℂ} {a b c : ℂ → ℂ} {z : ℂ} (v : E)
    (hg : AnalyticAt ℂ g (z,0)) (hh : AnalyticAt ℂ h (b z,0))
    (hg0 : g (z,0) = b z) (hh0 : ∀ᶠ y in 𝓝 (b z), h (y,0) = c y)
    (he : ∀ᶠ p in 𝓝 (z,(0 : E)), f p = h (g p,p.2))
    (hd : deriv a z = deriv c (b z) * deriv b z)
    (hb : deriv b z ≠ 0) (hc : deriv c (b z) ≠ 0) :
    coefficient f a v z = coefficient g b v z + coefficient h c v (b z) / deriv b z := by
  have hdg := hg.differentiableAt.hasFDerivAt.prod hasFDerivAt_snd
  have hdh : DifferentiableAt ℂ h (g (z,0),0) := by rw [hg0]; exact hh.differentiableAt
  have hm := (hdh.hasFDerivAt.comp (f := fun p => (g p,p.2)) (z,(0 : E)) hdg).congr_of_eventuallyEq
    (show f =ᶠ[𝓝 (z,(0:E))] h ∘ (fun p => (g p,p.2)) from he)
  have hp : partialBase f z v =
      fderiv ℂ h (g (z,0),0) (partialBase g z v,v) := DFunLike.congr_fun hm.fderiv (0,v)
  rw [hg0,vertical hh.differentiableAt hh0] at hp
  unfold coefficient
  rw [hd,hp]
  field_simp
  ring

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Transport
