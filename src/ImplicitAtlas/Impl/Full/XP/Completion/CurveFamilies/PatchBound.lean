import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.LineFields
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.TransitionCost

/-! Common estimate for all three overlap types, retaining
the prescribed linear Cousin equations on the whole overlap. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
open Higher Buffer Transport Principal
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)
variable {I : Type} {l : Filter I} {δ : I → ℝ} {N : I → ℕ} {β : I → ℕ → ℝ}
variable {W : Type*} (P : Fin D.m → ℂ × (BaseModel g n) → W)
    {x : I → (BaseModel g n) → ℕ → Sol D}

def region_ok (j : Fin D.m) (T : F.T → ℂ) (U K : Set ℂ) :=
  IsOpen U ∧ IsCompact K ∧ U ⊆ K ∧
    ∀ z ∈ K, AnalyticAt ℂ (target D T j) (z,0) ∧ deriv (core D T j) z ≠ 0

def area (V : Type) [NormedAddCommGroup V] (U : Set ℂ) :=
  U ×ˢ closedBall (0 : V) 1

theorem area_norm (V : Type) [NormedAddCommGroup V] (U : Set ℂ) :
    ∀ p ∈ area V U, ‖Prod.snd p‖ ≤ 1 := fun _ hp => mem_closedBall_zero_iff.mp hp.2

def patch (δ : I → ℝ) (x : I → (BaseModel g n) → ℕ → Sol D) (j : Fin D.m)
    (T : F.T → ℂ) (U : Set ℂ) (V : I → (BaseModel g n) → ℕ → W → ℂ → ℂ)
    (q : Sol D → ℂ → ℂ) (c : I → ℕ → (BaseModel g n) → ℂ → ℂ) :=
  ∀ i k v, ∀ z ∈ U,
    good (k+1) (residual D (along D P (δ i) v) (base D (x i v) k) (disc D (x i v) k)
      T (V i v k) j) z ∧
    c i k v z = term D (along D P (δ i) v) (base D (x i v) k) (disc D (x i v) k)
      (k+1) T (V i v k) j z ∧
    c i k v z = coefficient (target D T j) (core D T j) (x i v k).v z +
      (q (x i v k) (core D T j z) / deriv (core D T j) z - (x i v k).w j z)

theorem normalized {f : ℂ × (BaseModel g n) → ℂ} {a : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f (z,0)) (ha : ∀ y, f (y,0) = a y) (hd : deriv a z ≠ 0)
    {u v c : ℂ} {w : (BaseModel g n)} (he : c = coefficient f a w z + (v / deriv a z - u)) :
    fderiv ℂ f (z,0) (-u,w) + v = deriv a z * c := by
  rw [vertical hf.differentiableAt (Eventually.of_forall ha),he]
  unfold coefficient
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem patch_bound {j : Fin D.m} {T : F.T → ℂ} {U K S : Set ℂ}
    {V : I → (BaseModel g n) → ℕ → W → ℂ → ℂ} {q : Sol D → ℂ → ℂ} {c : I → ℕ → (BaseModel g n) → ℂ → ℂ}
    {y z : I → ℂ × (BaseModel g n) → ℂ → ℂ}
    (hk : region_ok D j T U K) (hs : S ⊆ U)
    (hδ : Tendsto δ l (𝓝 0)) (hn : ∀ᶠ i in l, 0 ≤ δ i)
    (hb : budget l δ N β) (h : restricted D l N β x)
    (hp : patch D P δ x j T U V q c)
    (hy : buffered l δ (area (BaseModel g n) S) D.r Prod.fst y)
    (hy0 : ∀ i, ∀ p ∈ area (BaseModel g n) S, y i p 0 = p.1)
    (he : ∀ i, ∀ p ∈ area (BaseModel g n) S, ∀ᶠ t in 𝓝 (0 : ℂ),
      V i p.2 (N i) (P j (y i p t,line (δ i) p.2 t)) t = z i p t)
    (hz : small l δ 2 (area (BaseModel g n) S) (fun i p t => z i p t - core D T j p.1 +
      poly (N i) (fun k => q (x i p.2 k) (core D T j p.1)) t)) :
    cost l δ N (fun i k B => ∀ p ∈ area (BaseModel g n) S, ‖c i k p.2 p.1‖ ≤ B) := by
  obtain ⟨ho,hK,hh,ha⟩ := hk
  have hv := area_norm (BaseModel g n) S
  have hi : MapsTo Prod.fst (area (BaseModel g n) S) K := fun _ h => hh (hs h.1)
  have hc : AnalyticOnNhd ℂ (core D T j) K := by
    intro a h
    rw [show core D T j = fun w => target D T j (w,0) by exact funext (fun w => (centre D T j w).symm)]
    exact (ha a h).1.comp (f := fun w => (w,0)) (analyticAt_id.prod analyticAt_const)
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn
    (hc.deriv.continuousOn.inv₀ (fun a h => (ha a h).2))
  let R := fun i (p : ℂ × (BaseModel g n)) => residual D (along D P (δ i) p.2) (base D (x i p.2) (N i))
    (disc D (x i p.2) (N i)) T (V i p.2 (N i)) j
  let Z := fun w : ℂ => (w,(0 : (BaseModel g n)))
  have ht : AnalyticOnNhd ℂ (target D T j) (Z '' K) := by
    rintro _ ⟨w,hw,rfl⟩
    exact (ha w hw).1
  have hz' : small l δ 2 (area (BaseModel g n) S) (fun i p t => z i p t - target D T j (p.1,0) +
      poly (N i) (fun k => q (x i p.2 k) (core D T j p.1)) t) := by simpa only [centre] using hz
  apply transition_cost (R := R) (D := fun p => deriv (core D T j) p.1)
    (hK.image (show Continuous Z by unfold Z;fun_prop)) (fun p h => ⟨p.1,hi h,rfl⟩) ht
    hy hb hδ hn (on_disc D h hv j) (on_base D h hv) hz' (abs_nonneg A)
    (fun p h => ⟨(ha _ (hi h)).2,(hA _ (hi h)).trans (le_abs_self _)⟩)
  refine Eventually.of_forall fun i p h => ?_
  have hu := hs h.1
  have hd := (ha _ (hi h)).2
  obtain ⟨hg,ht',_⟩ := hp i (N i) p.2 p.1 hu
  refine ⟨hg.1,?_,hy0 i p h,?_,?_,?_⟩
  · exact (ho.eventually_mem hu).mono fun w hw => (hp i (N i) p.2 w hw).1.2
  · filter_upwards [he i p h] with t ht
    rw [← ht]
    rfl
  · rw [ht',term,negative,mul_div_cancel₀ _ hd,neg_neg]
  intro k _
  exact normalized (ha _ (hi h)).1 (centre D T j) hd (hp i k p.2 _ hu).2.2

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
