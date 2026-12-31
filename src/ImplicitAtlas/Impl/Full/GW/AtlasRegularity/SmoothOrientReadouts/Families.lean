import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Readings
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Matching
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab.StableRange

/-! From a versal chart for each choice of moving labels to the complete
list of re-marking isomorphisms into the first witness. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW.SmoothOrient
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts

private theorem real_of_hol {E F M N : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N] {f : M → N} {x : M}
    (h : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ω f x) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) 1 f x := by
  rw [contMDiffAt_iff] at h ⊢
  exact ⟨h.1,(h.2.of_le (show (1 : WithTop ℕ∞) ≤ ω from le_top)).restrict_scalars ℝ⟩

private def forget {g n l : ℕ} {A B : MarkedCurve g (n+l)}
    (j : MarkedCurve.Iso A B) : MarkedCurve.Iso (dropAux (n := n) A) (dropAux B) where
  lift := j.lift
  hom := j.hom
  hom_ν := j.hom_ν
  hom_mark t := j.hom_mark (Fin.castAdd l t)

private theorem reverse_cover {g k : ℕ} {Q P : CurvePatch g k} {x : Q.B} {y : P.B}
    {u : Q.T → P.T} {w : P.T → Q.T} {j : MarkedCurve.Iso (Q.obj x).val (P.obj y).val}
    (h : CoversIso Q P x y u j) (hw : ∀ c, w (u (Q.realise x c).val) = (Q.realise x c).val) :
    CoversIso P Q y x w j.symm := by
  intro t
  have hd := hw (j.hom.symm t)
  rw [h,j.hom.apply_symm_apply] at hd
  exact hd

private theorem cover_proj {g k : ℕ} {Q P : CurvePatch g k} {x : Q.B} {y : P.B}
    {u : Q.T → P.T} {j : MarkedCurve.Iso (Q.obj x).val (P.obj y).val}
    (h : CoversIso Q P x y u j) {t : Q.T} (ht : Q.F.proj t = x) : P.F.proj (u t) = y := by
  obtain ⟨c,hc⟩ := (Q.realise x).surjective ⟨t,ht⟩
  have hct : (Q.realise x c).val = t := congrArg Subtype.val hc
  rw [← hct,h]
  exact (P.realise _ _).property

namespace Gauge
variable {g n m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  [TopologicalSpace ↥(locus J β α)]
  {e d : PartialHomeomorph ↥(locus J β α) (Par m)} {z : ↥(locus J β α)}
  (A : Gauge e z)
  (B : Gauge d z)

/-- Each choice of an ordered tuple of intersections gets its own versal
chart. An arbitrary labelling into the target factors via one of them,
with no choice or regularity required of the factorizing isomorphism. -/
def Markings : Prop :=
  ∃ (K : Type) (_ : Finite K) (Q : K → CurvePatch g (n+A.ℓ))
    (a : ∀ k, Par m → (Q k).B) (ρ : ∀ k, Par m → (Q k).T → B.P.T),
    (∀ k, VersalPatch (Q k) ∧
      ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, BaseModel g (n+A.ℓ)) 1 (a k) (d z) ∧
      ∀ t : Par m → (Q k).T,
        ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, TotalModel g (n+A.ℓ)) 1 t (d z) →
        (∀ᶠ v in 𝓝 (d z), (Q k).F.proj (t v) = a k v) →
        ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, TotalModel g (n+B.ℓ)) 1
          (fun v => ρ k v (t v)) (d z)) ∧
    ∀ᶠ v in 𝓝 (d z),
      (∀ k, ∃ j : MarkedCurve.Iso (dropAux (n := n) ((Q k).obj (a k v)).val)
          (dropAux (n := n) (B.P.obj (B.b v)).val),
        (∀ c, ρ k v ((Q k).realise (a k v) c).val = (B.P.realise (B.b v) (j.hom c)).val) ∧
        ∀ l : Fin A.ℓ, B.U (v,(B.P.realise (B.b v)
          (j.hom (((Q k).obj (a k v)).val.mark (Fin.natAdd n l)))).val) ∈ A.Div.interior) ∧
      ∀ y, ∀ j, A.Hits B v y j →
        ∃ k, ∃ i : MarkedCurve.Iso ((Q k).obj (a k v)).val (A.P.obj y).val,
          ∀ c, ρ k v ((Q k).realise (a k v) c).val =
            (B.P.realise (B.b v) (j.hom (i.hom c))).val

set_option maxHeartbeats 1800000 in
theorem lifts_of_markings (hm : A.Markings B) : A.Lifts B := by
  classical
  obtain ⟨K,hK,Q,a,ρ,hs,he⟩ := hm
  letI := hK
  have hg := stableRange_of_isStable _ (A.P.obj (A.b (e z))).property
  have h (k : K) := classification (Q k) A.P hg (hs k).1 A.hol (a k (d z)) (A.b (e z))
  unfold Classification at h
  choose W' hW I hI f u w hc hh using h
  letI : ∀ k, Finite (I k) := hI
  let F (i : Σ k, I k) := f i.1 i.2 ∘ a i.1
  let V' (i : Σ k, I k) (v : Par m) := ρ i.1 v ∘ w i.1 i.2
  have hall := eventually_all.mpr (fun k => (hs k).2.1.continuousAt.eventually (hh k))
  refine ⟨⋂ k, W' k, Filter.iInter_mem.mpr hW, Σ k, I k, inferInstance, F,V',?_,?_⟩
  · rintro ⟨k,l⟩
    have h0 := (hc k l).1
    have hf := (real_of_hol (hc k l).2.1).comp (d z) (hs k).2.1
    refine ⟨h0,hf,?_⟩
    intro s hsec
    have hc' : ContMDiffAt 𝓘(ℝ, BaseModel g (n+A.ℓ)) 𝓘(ℝ, TotalModel g (n+A.ℓ)) 1 s
        ((f k l ∘ a k) (d z)) := by rw [Function.comp_apply,h0]; exact hsec.1
    have hw := (hc k l).2.2.2 _ hsec.2.self_of_nhds
    have hp : s ((f k l ∘ a k) (d z)) = s (A.b (e z)) := congrArg s h0
    rw [← hp] at hw
    refine (hs k).2.2 _ ((real_of_hol hw).comp (d z) (hc'.comp (d z) hf)) ?_
    have ht : Tendsto (f k l ∘ a k) (𝓝 (d z)) (𝓝 (A.b (e z))) := by
      rw [← h0]; exact hf.continuousAt
    filter_upwards [hall,ht.eventually hsec.2] with v hv hv'
    obtain ⟨⟨i,hi⟩,hinv⟩ := (hv k).1 l
    exact cover_proj (reverse_cover hi hinv) hv'
  · filter_upwards [hall,he] with v hv hve
    constructor
    · rintro ⟨k,l⟩
      obtain ⟨j,hj,hmark⟩ := hve.1 k
      obtain ⟨⟨i,hi⟩,hinv⟩ := (hv k).1 l
      have hi' := reverse_cover hi hinv
      refine ⟨(forget (n := n) i.symm).trans j,?_,?_⟩
      · intro t
        change B.U (v,(B.P.realise (B.b v)
          (j.hom (i.symm.hom ((A.P.obj (f k l (a k v))).val.mark (Fin.natAdd n t))))).val)
          ∈ A.Div.interior
        rw [i.symm.hom_mark]
        exact hmark t
      · intro c
        exact (congrArg (ρ k v) (hi' c)).trans (hj _)
    · intro y hy j hj
      obtain ⟨k,i,hi⟩ := hve.2 y j hj
      obtain ⟨l,hly,hl⟩ := (hv k).2 y (mem_iInter.mp hy k) i
      have hinv := ((hv k).1 l).2
      have hi' := reverse_cover hl hinv
      refine ⟨⟨k,l⟩,hly,fun c => ?_⟩
      have h' := hi (i.hom.symm c)
      rw [i.hom.apply_symm_apply] at h'
      exact (congrArg (ρ k v) (hi' c)).trans h'

end Gauge
end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts
