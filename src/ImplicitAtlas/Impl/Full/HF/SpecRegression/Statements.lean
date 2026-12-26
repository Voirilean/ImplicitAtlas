import ImplicitAtlas.Specs.Full.HF.BrokenTrajectories
import ImplicitAtlas.Specs.Full.HF.ContinuationFamilies
import ImplicitAtlas.Specs.Full.AN.NeckDecay

/-!
Regressions for the corrected Floer statements.

* `WaveLaws` holds: the travelling wave `flowWave` solves `f' = π sin(πf)`, `f 0 = 1/2`.
* With the simplicial identity as compatibility, the boundary of every simplex is a sphere and
  the codiscrete semi-simplicial set on any nonempty type is a contractible Kan complex.
* The connecting cylinder data no longer admit maps depending on `s`.
-/

noncomputable section
open Filter Topology ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.AN

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.HF.SpecRegression

theorem waveLaws_holds : WaveLaws := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have hg : ∀ t, flowWave t = (2 / Real.pi) * Real.arctan (Real.exp (Real.pi ^ 2 * t)) := by
    intro t
    simp only [flowWave, wave]
    rw [show Real.pi * (Real.pi * t) = Real.pi ^ 2 * t by ring]
  have hf : flowWave = fun t => (2 / Real.pi) * Real.arctan (Real.exp (Real.pi ^ 2 * t)) :=
    funext hg
  have hmono : StrictMono flowWave := by
    intro x y h
    have : Real.exp (Real.pi ^ 2 * x) < Real.exp (Real.pi ^ 2 * y) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h (by positivity))
    rw [hg, hg]
    exact mul_lt_mul_of_pos_left (Real.arctan_strictMono this) (div_pos two_pos Real.pi_pos)
  have h1 : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, hmono⟩
  · rw [hg]; simp only [mul_zero, Real.exp_zero, Real.arctan_one]; field_simp; ring
  · intro t
    have d1 : HasDerivAt (fun t : ℝ => Real.exp (Real.pi ^ 2 * t))
        (Real.exp (Real.pi ^ 2 * t) * Real.pi ^ 2) t := by
      have := ((hasDerivAt_id t).const_mul (Real.pi ^ 2)).exp
      simpa using this
    have d2 := (d1.arctan).const_mul (2 / Real.pi)
    rw [hg, hf]
    refine d2.congr_deriv ?_
    set u := Real.exp (Real.pi ^ 2 * t) with hu
    have hq : (0:ℝ) < 1 + u ^ 2 := by positivity
    have hs : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt hq.le
    have hs0 : Real.sqrt (1 + u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
    have hsin : Real.sin (Real.pi * ((2 / Real.pi) * Real.arctan u)) = 2 * u / (1 + u ^ 2) := by
      have : Real.pi * ((2 / Real.pi) * Real.arctan u) = 2 * Real.arctan u := by field_simp
      rw [this, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
      field_simp
    rw [hsin]
    field_simp
    ring
  · have l1 : Tendsto (fun t : ℝ => Real.pi ^ 2 * t) atBot atBot :=
      Tendsto.const_mul_atBot (by positivity) tendsto_id
    have h4 := ((Real.continuous_arctan.tendsto 0).comp
      (Real.tendsto_exp_atBot.comp l1)).const_mul (2 / Real.pi)
    rw [hf]
    simpa [Function.comp_def] using h4
  · have l1 : Tendsto (fun t : ℝ => Real.pi ^ 2 * t) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_id
    have h4 := ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (Real.tendsto_exp_atTop.comp l1)).const_mul (2 / Real.pi)
    rw [h1] at h4
    rw [hf]
    simpa [Function.comp_def] using h4
  · intro t
    have h0 : 0 < Real.arctan (Real.exp (Real.pi ^ 2 * t)) := by
      rw [← Real.arctan_zero]; exact Real.arctan_strictMono (Real.exp_pos _)
    have h2 := Real.arctan_lt_pi_div_two (Real.exp (Real.pi ^ 2 * t))
    rw [hg]
    refine ⟨mul_pos (div_pos two_pos Real.pi_pos) h0, ?_⟩
    calc (2 / Real.pi) * Real.arctan (Real.exp (Real.pi ^ 2 * t))
        < (2 / Real.pi) * (Real.pi / 2) :=
          mul_lt_mul_of_pos_left h2 (div_pos two_pos Real.pi_pos)
      _ = 1 := h1

theorem skip_eq_succAbove {N : ℕ} (i : Fin (N + 1)) : skip i = i.succAbove := by
  funext j
  simp only [skip, Fin.succAbove, Fin.lt_def, Fin.coe_castSucc]

theorem succAbove_val {N : ℕ} (p : Fin (N + 1)) (x : Fin N) :
    (p.succAbove x).val = if x.val < p.val then x.val else x.val + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.coe_castSucc]
  split_ifs <;> simp

/-- The simplicial identity `δᵢ ∘ δ_{j−1} = δⱼ ∘ δᵢ` for `i < j`. -/
theorem skip_comm {N : ℕ} (i j : Fin (N + 2)) (h : i < j) :
    skip i ∘ skip (j.pred (Fin.ne_zero_of_lt h)) =
      skip j ∘ skip (i.castPred (Fin.ne_last_of_lt h)) := by
  have h' : i.val < j.val := h
  funext x
  simp only [Function.comp_apply, skip_eq_succAbove]
  apply Fin.ext
  simp only [succAbove_val, Fin.coe_pred, Fin.coe_castPred]
  split_ifs <;> omega

/-- The boundary of any `(n+2)`-simplex is a sphere. -/
def boundarySphere (Z : FA.SemiBase) (n : ℕ) (τ : Z.cell (n + 2)) : Sphere Z n where
  face i := Z.face τ (skip (N := n + 2) i) (skip_strictMono (N := n + 2) i)
  compat i j h := by
    rw [Z.face_comp, Z.face_comp]
    congr 1
    exact skip_comm i j h

/-- The codiscrete semi-simplicial set: an `n`-simplex is any `n+1` points. -/
def codiscrete (V : Type) : FA.SemiBase where
  cell n := Fin (n + 1) → V
  face σ f _ := σ ∘ f
  face_id _ := rfl
  face_comp _ _ _ _ _ := rfl

/-- The contractible Kan condition is satisfiable with arbitrarily many vertices. -/
theorem contractibleKan_codiscrete (V : Type) [Nonempty V] : ContractibleKan (codiscrete V) := by
  refine ⟨⟨fun _ => Classical.arbitrary V⟩, fun σ₀ σ₁ => ?_, fun n s => ?_⟩
  · let τ : Fin 2 → V := ![σ₁ 0, σ₀ 0]
    refine ⟨τ, ?_, ?_⟩
    · funext x
      have : x = 0 := Subsingleton.elim (α := Fin 1) x 0
      subst this; rfl
    · funext x
      have : x = 0 := Subsingleton.elim (α := Fin 1) x 0
      subst this; rfl
  · let pick : Fin (n + 3) → Fin (n + 3) := fun v => if v = 0 then 1 else 0
    have hpick : ∀ v, pick v ≠ v := by
      intro v
      dsimp only [pick]
      split_ifs with h
      · subst h; exact one_ne_zero
      · exact Ne.symm h
    have hex : ∀ v, ∃ z : Fin (n + 2), (pick v).succAbove z = v :=
      fun v => Fin.exists_succAbove_eq (Ne.symm (hpick v))
    let face : Fin (n + 3) → Fin (n + 2) → V := s.face
    have key : ∀ (i j : Fin (n + 3)), i < j → ∀ (k l : Fin (n + 2)),
        i.succAbove k = j.succAbove l → face i k = face j l := by
      intro i j h k l e
      have h' : i.val < j.val := h
      have hk : k ≠ j.pred (Fin.ne_zero_of_lt h) := by
        intro hk
        have e1 := congrArg Fin.val e
        have e2 := congrArg Fin.val hk
        simp only [succAbove_val, Fin.coe_pred] at e1 e2
        split_ifs at e1 <;> omega
      obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hk
      have hl : (i.castPred (Fin.ne_last_of_lt h)).succAbove m = l := by
        refine Fin.succAbove_right_injective (p := j) ?_
        have c := congrFun (skip_comm i j h) m
        simp only [Function.comp_apply, skip_eq_succAbove] at c
        rw [← c, hm, e]
      have c2 := congrFun (s.compat i j h) m
      change face i (skip (j.pred (Fin.ne_zero_of_lt h)) m) =
        face j (skip (i.castPred (Fin.ne_last_of_lt h)) m) at c2
      simpa only [skip_eq_succAbove, hm, hl] using c2
    have key' : ∀ (i j : Fin (n + 3)) (k l : Fin (n + 2)),
        i.succAbove k = j.succAbove l → face i k = face j l := by
      intro i j k l e
      rcases lt_trichotomy i j with h | h | h
      · exact key i j h k l e
      · subst h
        rw [Fin.succAbove_right_injective e]
      · exact (key j i h l k e.symm).symm
    let τ : Fin (n + 3) → V := fun v => face (pick v) (Classical.choose (hex v))
    refine ⟨τ, fun i => ?_⟩
    funext k
    change τ (skip i k) = face i k
    rw [skip_eq_succAbove]
    exact key' _ _ _ _ (Classical.choose_spec (hex (i.succAbove k)))

/-! ### Connecting cylinder data -/

/-- The zero data satisfy `ConnectingCylinderData`. -/
theorem data_zero (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ConnectingCylinderData (V := V) (fun _ _ _ => 0) (fun _ _ _ => 0) := by
  refine ⟨contDiff_const, contDiff_const, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  exact fderiv_const_apply (0 : V)

/-- `Q (t, s, v) = −(e^{6s} v₀²) e₂` depends on `s`; it gave solutions decaying too slowly. -/
theorem counterexample_excluded :
    ¬ ConnectingCylinderData (V := EuclideanSpace ℝ (Fin 4)) (fun _ _ _ => 0)
      (fun _ s v => -(Real.exp (6 * s) * (v 0) ^ 2) • EuclideanSpace.single 2 1) := by
  rintro ⟨-, -, -, -, -, -, -, -, h⟩
  have h1 := congrFun (h 0 1) (EuclideanSpace.single 0 1)
  have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 2) h1
  simp at h2

end ImplicitAtlas.Impl.Full.HF.SpecRegression
end
