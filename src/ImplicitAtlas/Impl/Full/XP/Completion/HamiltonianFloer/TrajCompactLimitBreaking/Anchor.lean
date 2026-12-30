import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking.Pair

/-! Fixed shifted heights avoid the finitely many heights of limiting bubbles. They test the entire neck at any converging sequence of angles. -/

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1800000
noncomputable section
open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Filter MeasureTheory
namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking
open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitSplit

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
  {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
  {S : FloerMarkedSeq D x} {Dom : FloerDomainLimit S} {ML : FloerMorseLimit S Dom}

variable {A : DM.CurveCharts}

theorem shifts_far (Dom : FloerDomainLimit S) (i i' : Fin Dom.k) (hi : i < i') (R : ℝ) :
    ∀ᶠ m in atTop, Dom.pieceIdx m i = Dom.pieceIdx m i' →
      R < Dom.sShift m i' - Dom.sShift m i := by
  have hi' : i.val + 1 < Dom.k := lt_of_le_of_lt hi i'.isLt
  let b : Fin Dom.k := ⟨i.val+1, hi'⟩
  filter_upwards [Dom.sShift_gap i hi' R, ordered_eventually Dom] with m hm ho he
  have h1 : Dom.pieceIdx m i = Dom.pieceIdx m b :=
    le_antisymm (Dom.pieceIdx_mono m (show i ≤ b from Nat.le_succ _))
      ((Dom.pieceIdx_mono m (show b ≤ i' from hi)).trans_eq he.symm)
  have h2 : Dom.sShift m b ≤ Dom.sShift m i' := ho b i' hi (h1.symm.trans he)
  exact lt_of_lt_of_le (hm h1) (sub_le_sub_right h2 _)

theorem shifted_unique (Dom : FloerDomainLimit S) (i i' : Fin Dom.k) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) (s v : ℝ)
    (he : ∀ᶠ m in atTop, Dom.pieceIdx (φ m) i = Dom.pieceIdx (φ m) i')
    (hv : Tendsto (fun m => s + Dom.sShift (φ m) i - Dom.sShift (φ m) i') atTop (𝓝 v)) :
    i = i' := by
  rcases lt_trichotomy i i' with h | h | h
  · obtain ⟨m, hm, hb, hc⟩ := (he.and ((hφ.eventually (shifts_far Dom i i' h (s-v+1))).and
      (hv.eventually (Ioi_mem_nhds (show v-1 < v by linarith))))).exists
    have hh : v-1 < s + Dom.sShift (φ m) i - Dom.sShift (φ m) i' := hc
    linarith [hb hm]
  · exact h
  · obtain ⟨m, hm, hb, hc⟩ := (he.and ((hφ.eventually (shifts_far Dom i' i h (v-s+1))).and
      (hv.eventually (Iio_mem_nhds (show v < v+1 by linarith))))).exists
    have hh : s + Dom.sShift (φ m) i - Dom.sShift (φ m) i' < v+1 := hc
    linarith [hb hm.symm]

def timeIdx (I : FloerInteriorLimit S Dom ML) (m : ℕ) := ML.ψ₂ (I.ψ₃ m)

def anchor (I : FloerInteriorLimit S Dom ML) (i : Fin Dom.k)
    (m : ℕ) (t : AN.AngleCircle) (s : ℝ) : (S.rep (I.seq m)).1.2.tree.Preimage :=
  mainQ (S.rep (I.seq m)).1.2.tree (Dom.pieceIdx (timeIdx I m) i) t
    (s + Dom.sShift (timeIdx I m) i)

theorem unique_metric {Y : Type} [MetricSpace Y] {a b : Y} {f : ℕ → Y}
    (ha : Tendsto f atTop (𝓝 a)) (hb : Tendsto f atTop (𝓝 b)) : a = b :=
  dist_le_zero.mp (le_of_tendsto (ha.dist hb) (Eventually.of_forall fun _ => le_of_eq (dist_self _)))

theorem anchor_cluster (dm : Genus0DMData D.curves A)
    (I : FloerInteriorLimit S Dom ML) (i : Fin Dom.k) (s : ℝ)
    (hs : ∀ c : Dom.tree.Branch, (Dom.tree.cylinder i c default).2 ≠ s)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (t : ℕ → AN.AngleCircle) {t₀}
    (ht : Tendsto t atTop (𝓝 t₀)) :
    letI := D.curves.points 0 (2 + S.r)
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun m => obs S (I.seq (φ (ψ m))) (anchor I i (φ (ψ m)) (t (ψ m)) s))
        atTop (𝓝 (obsLim I (mainQ Dom.tree i t₀ s))) := by
  letI := D.curves.points 0 (2 + S.r)
  let a := fun m => (S.rep (I.seq (φ m))).1.2
  let q := fun m => anchor I i (φ m) (t m) s
  obtain ⟨q₀, ψ, hψ, hz⟩ := point_cluster dm Dom (I.seq_strictMono.tendsto_atTop.comp hφ) q
  let ρ := fun m => timeIdx I (φ (ψ m))
  have hρ : Tendsto ρ atTop atTop :=
    ((ML.ψ₂_mono.comp I.ψ₃_mono).tendsto_atTop.comp (hφ.comp hψ.tendsto_atTop))
  have hv : ∀ m, Valid (a (ψ m)).tree (q (ψ m)) := fun _ => mainQ_valid _ _ _ _
  have hp : ∀ m, (a (ψ m)).tree.pieceOf (q (ψ m)).1 = Dom.pieceIdx (ρ m) i :=
    fun m => (a (ψ m)).tree.main_piece _
  have hc : ∀ m, coords (a (ψ m)).tree (q (ψ m)) =
      (t (ψ m), s + Dom.sShift (ρ m) i) := fun _ => mainQ_coords _ _ _ _
  rcases point_cases Dom q₀ with ⟨i', hi⟩ | ⟨j, hj⟩
  · obtain ⟨he, ht', hs'⟩ := Dom.punctured_tendsto i' q₀ hi ρ hρ (fun m => q (ψ m)) hv hz
    have heq : i = i' := by
      refine shifted_unique Dom i i' hρ s (Dom.tree.cylinder i' q₀.1 q₀.2).2
        (he.mono fun m hm => (hp m).symm.trans hm) ?_
      exact hs'.congr' (Eventually.of_forall fun m =>
        congrArg (fun z : AN.Cylinder => z.2 - Dom.sShift (ρ m) i') (hc m))
    subst i'
    have hec : Dom.tree.cylinder i q₀.1 q₀.2 = (t₀,s) := by
      refine Prod.ext ?_ ?_
      · exact unique_metric ht' ((ht.comp hψ.tendsto_atTop).congr'
          (Eventually.of_forall fun m => (congrArg Prod.fst (hc m)).symm))
      · refine unique_metric hs' (tendsto_const_nhds.congr' (Eventually.of_forall fun m => ?_))
        change s = (coords (a (ψ m)).tree (q (ψ m))).2 - Dom.sShift (ρ m) i
        rw [hc, add_sub_cancel_right]
    have hm : q₀.1 = Dom.tree.main i := by
      by_contra h
      exact hs q₀.1 (congrArg Prod.snd
        ((bubble_coord Dom.tree i q₀.1 hi.1 h default q₀.2).trans hec))
    have hv0 : Valid Dom.tree q₀ := by
      unfold Valid
      rw [show Dom.tree.pieceOf q₀.1 = i from hi.1]
      exact (Dom.tree.mem_cylinderDomain_iff _ _ hi.1 _).mpr hi
    have heq : q₀ = mainQ Dom.tree i t₀ s := by
      have hx : q₀.2 ∈ mainOpen Dom.tree i := by
        have h0 := (Dom.tree.mem_cylinderDomain_iff i _ hi.1 _).mpr hi
        rwa [hm] at h0
      let z : {x // x ≠ Dom.tree.negEnd i ∧ x ≠ Dom.tree.posEnd i} :=
        ⟨_, (mem_mainOpen _ _ _).mp hx⟩
      have he : Dom.tree.mainEquiv i z = (t₀,s) := by rw [hm] at hec; exact hec
      exact Prod.ext hm (congrArg Subtype.val ((Dom.tree.mainEquiv i).eq_symm_apply.mpr he))
    refine ⟨ψ,hψ,?_⟩
    rw [← heq]
    exact obs_tendsto I (hφ.comp hψ.tendsto_atTop) (fun m => q (ψ m)) hv q₀ hv0 hz
  · rw [hj] at hz
    obtain ⟨m, hm⟩ := (deep_at_mark Dom j hρ (fun m => q (ψ m)) hv hz (|s|+1)).exists
    have hh : Deep (Dom.pieceIdx (ρ m)) (Dom.sShift (ρ m)) j (|s|+1)
        ((a (ψ m)).tree.pieceOf (q (ψ m)).1) (coords (a (ψ m)).tree (q (ψ m))).2 := hm
    rw [hp, hc] at hh
    rcases lt_or_ge i.val j.val with h | h
    · have he := (hh.1 i h).2 rfl
      dsimp only at he
      linarith [le_abs_self s]
    · have he := (hh.2 i h).2 rfl
      dsimp only at he
      linarith [neg_le_abs s]

def Along {k : ℕ} (i : Fin k) (j : Fin (k+1)) (l : Filter ℝ) : Prop :=
  (j = i.castSucc ∧ l = atBot) ∨ (j = i.succ ∧ l = atTop)

theorem anchor_deep (I : FloerInteriorLimit S Dom ML)
    {i : Fin Dom.k} {j : Fin (Dom.k+1)} {l : Filter ℝ} (e : Along i j l) (R : ℝ) :
    ∀ᶠ s in l, ∀ᶠ m in atTop,
      Deep (Dom.pieceIdx (timeIdx I m)) (Dom.sShift (timeIdx I m)) j R
        (Dom.pieceIdx (timeIdx I m) i) (s + Dom.sShift (timeIdx I m) i) := by
  have ht : Tendsto (timeIdx I) atTop atTop := (ML.ψ₂_mono.comp I.ψ₃_mono).tendsto_atTop
  have ha : ∀ᶠ s in l, (j = i.castSucc ∧ s < -R) ∨ (j = i.succ ∧ R < s) := by
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (eventually_lt_atBot (-R)).mono fun _ h => Or.inl ⟨rfl,h⟩
    · exact (eventually_gt_atTop R).mono fun _ h => Or.inr ⟨rfl,h⟩
  filter_upwards [ha] with s hs
  have hb : ∀ᶠ m in atTop, ∀ b : Fin Dom.k, b.val < j.val →
      Dom.pieceIdx m b ≤ Dom.pieceIdx m i ∧ (Dom.pieceIdx m b = Dom.pieceIdx m i →
        R < s + Dom.sShift m i - Dom.sShift m b) := by
    refine eventually_all.mpr fun b => ?_
    by_cases h : b < i
    · filter_upwards [shifts_far Dom b i h (R-s)] with m hm _
      exact ⟨Dom.pieceIdx_mono m h.le, fun he => by linarith [hm he]⟩
    · refine Eventually.of_forall fun m hj => ?_
      rcases hs with ⟨rfl,_⟩ | ⟨rfl,hs⟩
      · exact (h hj).elim
      · have he : i = b := le_antisymm (le_of_not_gt h) (Nat.le_of_lt_succ hj)
        subst b
        exact ⟨le_rfl, fun _ => by linarith⟩
  have hd : ∀ᶠ m in atTop, ∀ b : Fin Dom.k, j.val ≤ b.val →
      Dom.pieceIdx m i ≤ Dom.pieceIdx m b ∧ (Dom.pieceIdx m b = Dom.pieceIdx m i →
        s + Dom.sShift m i - Dom.sShift m b < -R) := by
    refine eventually_all.mpr fun b => ?_
    by_cases h : i < b
    · filter_upwards [shifts_far Dom i b h (R+s)] with m hm _
      exact ⟨Dom.pieceIdx_mono m h.le, fun he => by linarith [hm he.symm]⟩
    · refine Eventually.of_forall fun m hj => ?_
      rcases hs with ⟨rfl,hs⟩ | ⟨rfl,_⟩
      · have he : i = b := le_antisymm hj (le_of_not_gt h)
        subst b
        exact ⟨le_rfl, fun _ => by linarith⟩
      · exact (h hj).elim
  exact ht.eventually (hb.and hd)

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking
end

