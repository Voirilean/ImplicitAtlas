import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.PatchBound
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.InverseDrift
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Region
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Joint

/-! The contribution of smooth overlaps. The input is fixed in the
outer disc, and the target is evaluated from the smaller disc. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinNonlinear.Solver Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
open Higher Buffer Transport
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)
variable {I : Type} {l : Filter I} {δ : I → ℝ} {N : I → ℕ} {β : I → ℕ → ℝ}
variable {W : Type*} (P : Fin D.m → ℂ × BaseModel g n → W) (φ : Fin D.m → W → ℂ)
    (X Y : Fin D.δ → W → ℂ) (σ : Fin D.δ → BaseModel g n → ℂ)
    {x : I → BaseModel g n → ℕ → Sol D}

theorem smooth_patch (a j : Fin D.m)
    (hx : family D P φ X Y σ δ x) :
    patch D P δ x a (D.φ j) (D.Ov a j)
      (fun i v k => smoothRead D φ (disc D (x i v) k) j)
      (fun z => z.w j) (fun i k v => (rhs D P φ X Y σ δ x i k v).θ a j) := by
  intro i k v z h
  refine ⟨(hx i v k).1.2.1.1 a j z h,rfl,?_⟩
  have he := (hx i v k).2.2.1 a j z h
  rw [← coeff_G D h] at he
  exact he

theorem smooth_region (a j : Fin D.m) {K : Set ℂ} (hK : IsCompact K)
    (hi : D.Ov a j ⊆ K) (ho : K ⊆ (outer D).Ov a j) :
    region_ok D a (D.φ j) (D.Ov a j) K := by
  refine ⟨D.isOpen_Ov a j,hK,hi,?_⟩
  intro z hz
  have hF := analyticAt_shift ((outer D).Φ_analytic (ho hz))
  have hD := (outer D).G_deriv_ne (ho hz)
  exact ⟨hF,hD⟩

theorem compact_motion {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : ℂ × V → ℂ} {a : ℂ → ℂ} {K U : Set ℂ} (hK : IsCompact K) (hi : U ⊆ K)
    (hf : ∀ z ∈ K, AnalyticAt ℂ f (z,0) ∧ f (z,0) = a z)
    (hδ : Tendsto δ l (𝓝 0)) :
    drift l δ (area V U) (fun p => a p.1) (fun i p t => f (p.1,line (δ i) p.2 t)) := by
  have hm : MapsTo Prod.fst (area V U) K := fun _ hp => hi hp.1
  exact drift_direct (X := f) (x := Prod.fst) (y := fun p : ℂ × V => a p.1) (v := Prod.snd)
    hK hm (fun z hz => (hf z hz).1) hδ (area_norm V U) (fun p hp => (hf p.1 (hm hp)).2)

set_option maxHeartbeats 900000 in
theorem smooth_place (a j : Fin D.m) (U : Set ℂ) (hU : U ⊆ D.Ov a j)
    {R : ℝ} (hr : R < D.r) (he : ∀ w ∈ U, ‖D.G a j w‖ ≤ R)
    (hj : joint (outer D) P φ X Y)
    (hδ : Tendsto δ l (𝓝 0)) :
    ∃ K, region_ok D a (D.φ j) (D.Ov a j) K ∧
      buffered l δ (area (BaseModel g n) U) D.r (fun p => D.G a j p.1)
        (fun i p t => φ j (P a (p.1,line (δ i) p.2 t))) := by
  obtain ⟨K,hK,hi,ho⟩ := smooth_compact D a j
  refine ⟨K,smooth_region D a j hK hi ho,?_,?_,?_⟩
  · apply compact_motion (f := φ j ∘ P a) (a := D.G a j) hK (hU.trans hi) _ hδ
    exact fun z hz => hj.1 a j z (ho hz)
  · exact fun p hp => (D.Ov_spec (hU hp.1)).2.1
  · exact Or.inl ⟨R,hr,fun p hp => he p.1 hp.1⟩

set_option maxHeartbeats 900000 in
theorem smooth_bound (a j : Fin D.m) (U : Set ℂ) (hU : U ⊆ D.Ov a j)
    {R : ℝ} (hr : R < D.r) (he : ∀ w ∈ U, ‖D.G a j w‖ ≤ R)
    (hj : joint (outer D) P φ X Y)
    (hδ : Tendsto δ l (𝓝 0)) (hn : ∀ᶠ i in l, 0 ≤ δ i)
    (hx : family D P φ X Y σ δ x) (hb : budget l δ N β) (h : restricted D l N β x) :
    cost l δ N (fun i k B => ∀ p ∈ area (BaseModel g n) U, ‖(rhs D P φ X Y σ δ x i k p.2).θ a j p.1‖ ≤ B) := by
  obtain ⟨K,hmk,hy⟩ := smooth_place D P φ X Y a j U hU hr he hj hδ
  have hv := area_norm (BaseModel g n) U
  let y := fun i (p : ℂ × (BaseModel g n)) t => φ j (P a (p.1,line (δ i) p.2 t))
  have ha := (disc_estimate hy hb hδ hn (on_disc D h hv j)).2
  have hz : small l δ 2 (area (BaseModel g n) U) (fun i p t =>
      displaced (N i) (fun k => (x i p.2 k).w j) (y i p t) t - D.G a j p.1 +
        poly (N i) (fun k => (x i p.2 k).w j (D.G a j p.1)) t) := by
    simpa only [sub_neg_eq_add] using ha
  have hw := buffered.fixed l δ (x := Prod.fst) (S := area (BaseModel g n) U) (fun _ hp => (hU hp.1).1)
  exact patch_bound D P (c := fun i k v => (rhs D P φ X Y σ δ x i k v).θ a j)
    (y := fun _ p _ => p.1)
    (z := fun i p t => displaced (N i) (fun k => (x i p.2 k).w j) (y i p t) t)
    hmk hU hδ hn hb h (smooth_patch D P φ X Y σ a j hx) hw (fun _ _ _ => rfl)
    (fun _ _ _ => Eventually.of_forall fun _ => rfl) hz

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
