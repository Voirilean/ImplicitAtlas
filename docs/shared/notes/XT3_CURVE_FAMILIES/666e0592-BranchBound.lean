import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.SmoothBound

/-! Absolute bounds on branches. If the target coordinate is not in
the inner disc, invert the source branch, freezing that target input.
The disc coordinate is then allowed to move inside a strict subdisc. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
open Higher Buffer Transport
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)
variable {I : Type} {l : Filter I} {δ : I → ℝ} {N : I → ℕ} {β : I → ℕ → ℝ}
variable {W : Type*} (P : Fin D.m → ℂ × BaseModel g n → W)
    {x : I → BaseModel g n → ℕ → Sol D}

def read (X Y : W → ℂ) (u v : Sol D → ℂ → ℂ) (x : I → (BaseModel g n) → ℕ → Sol D)
    (i : I) (p : (BaseModel g n)) (k : ℕ) (s : W) (t : ℂ) :=
  BranchUnit.X (fun z => slopeSum k (fun m => u (x i p m)) z t)
    (fun z => slopeSum k (fun m => v (x i p m)) z t) (X s) (Y s)

def axis_region (a : Fin D.m) (T : F.T → ℂ) (X Y : W → ℂ) (U K : Set ℂ) :=
  region_ok D a T U K ∧
  (∀ z ∈ K, AnalyticAt ℂ (X ∘ P a) (z,0) ∧ AnalyticAt ℂ (Y ∘ P a) (z,0) ∧
    (∀ᶠ w in 𝓝 z, X (P a (w,0)) = core D T a w)) ∧
  ∀ z ∈ U, z ∈ ball (0 : ℂ) D.r ∧ core D T a z ∈ ball (0 : ℂ) D.δr ∧ Y (P a (z,0)) = 0


set_option maxHeartbeats 800000 in
theorem place {a : Fin D.m} {T : F.T → ℂ} {X Y : W → ℂ} {U K S : Set ℂ}
    (hk : axis_region D P a T X Y U K) (hs : S ⊆ U) (hδ : Tendsto δ l (𝓝 0))
    (hh : (∃ r, r < D.r ∧ ∀ z ∈ S, ‖z‖ ≤ r) ∨
      (∃ r, r < D.δr ∧ ∀ z ∈ S, ‖core D T a z‖ ≤ r)) :
    ∃ y z : I → ℂ × (BaseModel g n) → ℂ → ℂ,
      buffered l δ (area (BaseModel g n) S) D.r Prod.fst y ∧
      buffered l δ (area (BaseModel g n) S) D.δr (fun p => core D T a p.1) z ∧
      buffered l δ (area (BaseModel g n) S) D.δr 0 (fun i p t => Y (P a (y i p t,line (δ i) p.2 t))) ∧
      (∀ i, ∀ p ∈ area (BaseModel g n) S, y i p 0 = p.1) ∧
      ∀ i, ∀ p ∈ area (BaseModel g n) S, ∀ᶠ t in 𝓝 (0 : ℂ),
        X (P a (y i p t,line (δ i) p.2 t)) = z i p t := by
  obtain ⟨⟨_,hK,hi,ha⟩,hb,hc⟩ := hk
  have hv := area_norm (BaseModel g n) S
  have hm : MapsTo Prod.fst (area (BaseModel g n) S) K := fun _ hp => hi (hs hp.1)
  have h₁ : ∀ p ∈ area (BaseModel g n) S, p.1 ∈ ball (0 : ℂ) D.r := fun _ hp => (hc _ (hs hp.1)).1
  have h₂ : ∀ p ∈ area (BaseModel g n) S, core D T a p.1 ∈ ball (0 : ℂ) D.δr :=
    fun _ hp => (hc _ (hs hp.1)).2.1
  have h₃ : ∀ p ∈ area (BaseModel g n) S, Y (P a (p.1,0)) = 0 := fun _ hp => (hc _ (hs hp.1)).2.2
  have h₄ : ∀ p ∈ area (BaseModel g n) S, X (P a (p.1,0)) = core D T a p.1 :=
    fun _ hp => (hb _ (hm hp)).2.2.self_of_nhds
  have h₀ (u : I → ℂ × (BaseModel g n) → ℂ → ℂ) (hu : drift l δ (area (BaseModel g n) S) 0 u) :
      buffered l δ (area (BaseModel g n) S) D.δr 0 u :=
    ⟨hu,fun _ _ => mem_ball_self D.hδr,Or.inl ⟨0,D.hδr,fun _ _ => by simp⟩⟩
  rcases hh with ⟨r,hr,he⟩|⟨r,hr,he⟩
  · have hd : ∀ z ∈ K, deriv (fun w => X (P a (w,0))) z ≠ 0 := by
      intro z hz
      rw [Filter.EventuallyEq.deriv_eq (show (fun w => X (P a (w,0))) =ᶠ[𝓝 z] core D T a from
        (hb _ hz).2.2)]
      exact (ha _ hz).2
    obtain ⟨y,hy,hy',hy0⟩ := drift_inverse hK hm (fun z hz => (hb z hz).1)
      (fun z hz => (hb z hz).2.1) hd hδ hv h₃
    refine ⟨y,_,⟨hy,h₁,Or.inl ⟨r,hr,fun _ hp => he _ hp.1⟩⟩,
      buffered.fixed l δ h₂,h₀ _ hy',fun i p hp => (hy0 i p hp).1,?_⟩
    intro i p hp
    exact (hy0 i p hp).2.mono fun _ h => h.trans (h₄ _ hp)
  exact ⟨_,_,buffered.fixed l δ h₁,
    ⟨drift_direct hK hm (fun z hz => (hb z hz).1) hδ hv h₄,h₂,
      Or.inl ⟨r,hr,fun _ hp => he _ hp.1⟩⟩,
    h₀ _ (drift_direct hK hm (fun z hz => (hb z hz).2.1) hδ hv h₃),
    fun _ _ _ => rfl,fun _ _ _ => Eventually.of_forall fun _ => rfl⟩

set_option maxHeartbeats 1200000 in
theorem branch_bound {a : Fin D.m} {T : F.T → ℂ} {X Y : W → ℂ} {U K S : Set ℂ}
    {u v : Sol D → ℂ → ℂ} {c : I → ℕ → (BaseModel g n) → ℂ → ℂ}
    (hk : axis_region D P a T X Y U K) (hs : S ⊆ U)
    (hh : (∃ r, r < D.r ∧ ∀ z ∈ S, ‖z‖ ≤ r) ∨
      (∃ r, r < D.δr ∧ ∀ z ∈ S, ‖core D T a z‖ ≤ r))
    (hδ : Tendsto δ l (𝓝 0)) (hn : ∀ᶠ i in l, 0 ≤ δ i)
    (hb : budget l δ N β) (h : restricted D l N β x)
    (hp : patch D P δ x a T U (read D X Y u v x) u c)
    (hu : branchField l (area (BaseModel g n) S) D.δr N β (fun i p k => u (x i p.2 k)))
    (hv : branchField l (area (BaseModel g n) S) D.δr N β (fun i p k => v (x i p.2 k))) :
    cost l δ N (fun i k B => ∀ p ∈ area (BaseModel g n) S, ‖c i k p.2 p.1‖ ≤ B) := by
  obtain ⟨y,z,hy,hz,hw,hy0,hz'⟩ := place D P hk hs hδ hh
  have he := field_estimate hz hw hb hδ hn D.hδr hu hv
  refine patch_bound D P (z := fun i p t =>
    BranchUnit.X (fun w => slopeSum (N i) (fun k => u (x i p.2 k)) w t)
      (fun w => slopeSum (N i) (fun k => v (x i p.2 k)) w t)
      (z i p t) (Y (P a (y i p t,line (δ i) p.2 t))))
    hk.1 hs hδ hn hb h hp hy hy0 ?_ he
  intro i p hp
  filter_upwards [hz' i p hp] with t ht
  simp only [read,ht]

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
