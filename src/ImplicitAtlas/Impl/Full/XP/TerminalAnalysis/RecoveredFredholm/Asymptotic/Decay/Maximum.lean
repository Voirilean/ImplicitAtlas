import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
noncomputable section
open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL Set Filter
open scoped ContDiff Manifold RealInnerProductSpace Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay

private theorem finite_compare {f : ℝ → ℝ} {a b k : ℝ}
    (hab : a < b) (hk : 0 < k)
    (hc : ContinuousOn f (Icc a b)) (hs : ContDiffOn ℝ 2 f (Ioo a b))
    (hf : ∀ x ∈ Ioo a b, k^2 * f x ≤ deriv (deriv f) x)
    (ha : 0 ≤ f a) (hb : 0 ≤ f b) :
    ∀ x ∈ Icc a b, f x ≤ Real.exp (-k * (x-a)) * f a +
      Real.exp (-k * (b-x)) * f b := by
  let F := fun x : ℝ => Real.exp (-k * (x-a)) * f a + Real.exp (-k * (b-x)) * f b
  have hF : ContDiff ℝ 2 F := by unfold F; fun_prop
  have hFder (x : ℝ) : HasDerivAt F
      ((-k) * (Real.exp (-k * (x-a)) * f a) + k * (Real.exp (-k * (b-x)) * f b)) x := by
    unfold F
    have h1 := (((hasDerivAt_id x).sub_const a).const_mul (-k)).exp.mul_const (f a)
    have h2 := (((hasDerivAt_const x b).sub (hasDerivAt_id x)).const_mul (-k)).exp.mul_const (f b)
    convert h1.add h2 using 1 <;> simp only [id_eq] <;> ring
  have hFder2 (x : ℝ) : deriv (deriv F) x = k^2 * F x := by
    have heq : deriv F = fun x => (-k) * (Real.exp (-k * (x-a)) * f a) +
        k * (Real.exp (-k * (b-x)) * f b) := funext fun y => (hFder y).deriv
    rw [heq]
    have h1 := ((((hasDerivAt_id x).sub_const a).const_mul (-k)).exp.mul_const (f a)).const_mul (-k)
    have h2 := ((((hasDerivAt_const x b).sub (hasDerivAt_id x)).const_mul (-k)).exp.mul_const (f b)).const_mul k
    have hh := (h1.add h2).deriv
    simp only [id_eq] at hh
    rw [hh]
    unfold F
    ring
  let w := f - F
  have hwc : ContinuousOn w (Icc a b) := hc.sub hF.continuous.continuousOn
  have hwa : w a ≤ 0 := by
    change f a - F a ≤ 0
    simp only [F, sub_self, mul_zero, Real.exp_zero, one_mul]
    nlinarith [mul_nonneg (Real.exp_nonneg (-k * (b-a))) hb]
  have hwb : w b ≤ 0 := by
    change f b - F b ≤ 0
    simp only [F, sub_self, mul_zero, Real.exp_zero, one_mul]
    nlinarith [mul_nonneg (Real.exp_nonneg (-k * (b-a))) ha]
  intro x hx
  change f x ≤ F x
  by_contra! hbad
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab.le⟩ hwc
  have hwm : 0 < w m := lt_of_lt_of_le (by change 0 < f x - F x; linarith) (hmax hx)
  have hml : a < m := lt_of_le_of_ne hm.1 (fun he => by rw [← he] at hwm; linarith)
  have hmr : m < b := lt_of_le_of_ne hm.2 (fun he => by rw [he] at hwm; linarith)
  have hmi : m ∈ Ioo a b := ⟨hml,hmr⟩
  have hsAt : ContDiffAt ℝ 2 f m := hs.contDiffAt (isOpen_Ioo.mem_nhds hmi)
  have hwAt : ContDiffAt ℝ 2 w m := hsAt.sub hF.contDiffAt
  have hmLocal : IsLocalMax w m := by
    filter_upwards [isOpen_Ioo.mem_nhds hmi] with y hy
    exact hmax (Ioo_subset_Icc_self hy)
  have hws : ContDiffOn ℝ 2 w (Ioo a b) := hs.sub hF.contDiffOn
  have hwd : ContDiffOn ℝ 1 (deriv w) (Ioo a b) :=
    hws.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hfd : ContDiffOn ℝ 1 (deriv f) (Ioo a b) :=
    hs.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hFd : ContDiffOn ℝ 1 (deriv F) (Ioo a b) :=
    hF.contDiffOn.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hsecond (z : ℝ) (hz : z ∈ Ioo a b) :
      deriv (deriv w) z = deriv (deriv f) z - k^2 * F z := by
    have hEq : deriv w =ᶠ[𝓝 z] fun y => deriv f y - deriv F y := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with y hy
      have hd := (hs.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt
        (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
      simpa only [(hFder y).deriv] using (hd.hasDerivAt.sub (hFder y)).deriv
    have hdF := (hFd.contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt (by norm_num)
    have hdf := (hfd.contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt (by norm_num)
    rw [hEq.deriv_eq, (hdf.hasDerivAt.sub hdF.hasDerivAt).deriv, hFder2]
  have hposEv : {y : ℝ | y ∈ Ioo a b ∧ 0 < w y} ∈ 𝓝 m := by
    have ht : Tendsto w (𝓝 m) (𝓝 (w m)) := hwAt.continuousAt
    filter_upwards [isOpen_Ioo.mem_nhds hmi, ht (Ioi_mem_nhds hwm)] with y hy hy'
    exact ⟨hy,hy'⟩
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hposEv
  let c := m + δ/2
  have hmc : m < c := by dsimp [c]; linarith
  have hsub : Icc m c ⊆ {y : ℝ | y ∈ Ioo a b ∧ 0 < w y} := by
    intro y hy
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]
    have hy' : y ≤ m + δ/2 := hy.2
    linarith
  have hsub' : Icc m c ⊆ Ioo a b := fun y hy => (hsub hy).1
  have hdmono : StrictMonoOn (deriv w) (Icc m c) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hwd.continuousOn.mono hsub')
    rw [interior_Icc]
    intro y hy
    have hp := hsub (Ioo_subset_Icc_self hy)
    rw [hsecond y hp.1]
    have hpos : 0 < k^2 * w y := mul_pos (sq_pos_of_pos hk) hp.2
    change 0 < k^2 * (f y - F y) at hpos
    linarith [hf y hp.1]
  have hwmono : StrictMonoOn w (Icc m c) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hws.continuousOn.mono hsub')
    rw [interior_Icc]
    intro y hy
    have hh := hdmono (show m ∈ Icc m c from ⟨le_rfl,hmc.le⟩)
      (Ioo_subset_Icc_self hy) hy.1
    rw [hmLocal.deriv_eq_zero] at hh
    exact hh
  have hm' : m ∈ Icc m c := ⟨le_rfl,hmc.le⟩
  have hc' : c ∈ Icc m c := ⟨hmc.le,le_rfl⟩
  have hlt := hwmono hm' hc' hmc
  exact (not_lt_of_ge (hmax (Ioo_subset_Icc_self (hsub' hc')))) hlt

private theorem small_exp {k d B : ℝ} (hk : 0 < k) (hd : 0 < d) :
    ∃ L : ℝ, 0 < L ∧ Real.exp (-k*L) * B^2 < d := by
  let q := d / (B^2+1)
  have hden : 0 < B^2+1 := by positivity
  have hq : 0 < q := div_pos hd hden
  let L := (|Real.log q| + 1) / k
  have hL : 0 < L := div_pos (by positivity) hk
  have harg : -k*L < Real.log q := by
    have he : -k*L = -(|Real.log q| + 1) := by
      unfold L
      field_simp
      <;> ring
    rw [he]
    linarith [neg_abs_le (Real.log q)]
  have hexp : Real.exp (-k*L) < q := by
    rw [← Real.exp_log hq]
    exact Real.exp_lt_exp.mpr harg
  refine ⟨L,hL,?_⟩
  have h1 := mul_le_mul_of_nonneg_right hexp.le (sq_nonneg B)
  have h2 : q * (B^2+1) = d := by dsimp [q]; field_simp
  linarith

private theorem positive_compare {f : ℝ → ℝ} {a k B : ℝ}
    (hk : 0 < k) (hc : ContinuousOn f (Ici a))
    (hs : ContDiffOn ℝ 2 f (Ioi a))
    (hf : ∀ x ∈ Ioi a, k^2 * f x ≤ deriv (deriv f) x)
    (hn : ∀ x ∈ Ici a, 0 ≤ f x)
    (hb : ∀ x ∈ Ici a, f x ≤ B^2) :
    ∀ x ∈ Ici a, f x ≤ Real.exp (-k*(x-a)) * f a := by
  intro x hx
  by_contra! hbad
  let d := f x - Real.exp (-k*(x-a)) * f a
  have hd : 0 < d := by dsimp [d]; linarith
  obtain ⟨L,hL,hsmall⟩ := small_exp (B:=B) hk hd
  let b := x+L
  have hab : a < b := by change a < x+L; linarith [show a ≤ x from hx]
  have hsub : Icc a b ⊆ Ici a := fun _ h => h.1
  have hsub' : Ioo a b ⊆ Ioi a := fun _ h => h.1
  have hcmp := finite_compare hab hk (hc.mono hsub) (hs.mono hsub')
    (fun z hz => hf z (hsub' hz)) (hn a (show a ≤ a from le_rfl)) (hn b hab.le)
    x ⟨hx, by show x ≤ x+L; linarith⟩
  have hterm := mul_le_mul_of_nonneg_left (hb b hab.le) (Real.exp_nonneg (-k*(b-x)))
  have heq : b-x = L := by dsimp [b]; ring
  rw [heq] at hcmp hterm
  change 0 < f x - Real.exp (-k*(x-a)) * f a at hd
  dsimp [d] at hsmall
  linarith

private theorem negative_compare {f : ℝ → ℝ} {b k B : ℝ}
    (hk : 0 < k) (hc : ContinuousOn f (Iic b))
    (hs : ContDiffOn ℝ 2 f (Iio b))
    (hf : ∀ x ∈ Iio b, k^2 * f x ≤ deriv (deriv f) x)
    (hn : ∀ x ∈ Iic b, 0 ≤ f x)
    (hb : ∀ x ∈ Iic b, f x ≤ B^2) :
    ∀ x ∈ Iic b, f x ≤ Real.exp (-k*(b-x)) * f b := by
  intro x hx
  by_contra! hbad
  let d := f x - Real.exp (-k*(b-x)) * f b
  have hd : 0 < d := by dsimp [d]; linarith
  obtain ⟨L,hL,hsmall⟩ := small_exp (B:=B) hk hd
  let a := x-L
  have hab : a < b := by change x-L < b; linarith [show x ≤ b from hx]
  have hsub : Icc a b ⊆ Iic b := fun _ h => h.2
  have hsub' : Ioo a b ⊆ Iio b := fun _ h => h.2
  have hcmp := finite_compare hab hk (hc.mono hsub) (hs.mono hsub')
    (fun z hz => hf z (hsub' hz)) (hn a hab.le) (hn b (show b ≤ b from le_rfl))
    x ⟨by show x-L ≤ x; linarith, hx⟩
  have hterm := mul_le_mul_of_nonneg_left (hb a hab.le) (Real.exp_nonneg (-k*(x-a)))
  have heq : x-a = L := by dsimp [a]; ring
  rw [heq] at hcmp hterm
  dsimp [d] at hsmall
  linarith

private theorem sq_bound {g B : ℝ} (hg : 0 ≤ g) (hb : g ≤ B) : g^2 ≤ B^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ B+g by linarith)]

private theorem exp_sq_compare {μ gap d c : ℝ} (hg : 0 < gap)
    (hd : 0 ≤ d) (hc : 0 ≤ c) :
    Real.exp (-(2 * max μ (1/2) * gap)*d) * c^2 ≤
      (Real.exp (-μ*gap*d)*c)^2 := by
  have hmul : μ * (gap*d) ≤ max μ (1/2) * (gap*d) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hg.le hd)
  have he : -(2 * max μ (1/2) * gap)*d ≤
      (-μ*gap*d)+(-μ*gap*d) := by linarith
  have h := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (sq_nonneg c)
  rw [Real.exp_add] at h
  calc
    _ ≤ Real.exp (-μ*gap*d)*Real.exp (-μ*gap*d)*c^2 := h
    _ = _ := by ring

private theorem square_le_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^2 ≤ y^2) : x ≤ y := by
  nlinarith [mul_nonneg hx hy]

theorem scalarDecay (r : CylinderRegion) (hr : ∀ a b, r = .finite a b → a < b)
    (g : ℝ → ℝ) (μ gap : ℝ) (hg : 0 < gap)
    (hn : ∀ s, 0 ≤ g s)
    (hc : ContinuousOn (fun s => (g s)^2) ({s : ℝ | !₂[0,s] ∈ cylinderDomain r}))
    (hs : ContDiffOn ℝ 2 (fun s => (g s)^2) (interior ({s : ℝ | !₂[0,s] ∈ cylinderDomain r})))
    (hb : ∃ B : ℝ, ∀ s ∈ ({s : ℝ | !₂[0,s] ∈ cylinderDomain r}), g s ≤ B)
    (hd : ∀ s ∈ interior ({s : ℝ | !₂[0,s] ∈ cylinderDomain r}),
      (2 * max μ (1/2) * gap)^2 * (g s)^2 ≤ deriv (deriv (fun s => (g s)^2)) s) :
    ∀ s ∈ ({s : ℝ | !₂[0,s] ∈ cylinderDomain r}), g s ≤
      r.decayBound μ gap s
        (match r with | .positive a => g a | .negative _ => 0 | .finite a _ => g a)
        (match r with | .positive _ => 0 | .negative b => g b | .finite _ b => g b) := by
  let k := 2 * max μ (1/2) * gap
  have hk : 0 < k := by
    have : (0:ℝ) < max μ (1/2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    dsimp [k]
    positivity
  obtain ⟨B,hB⟩ := hb
  cases r with
  | positive a =>
    change ContinuousOn (fun s => (g s)^2) (Ici a) at hc
    change ContDiffOn ℝ 2 (fun s => (g s)^2) (interior (Ici a)) at hs
    change ∀ s ∈ interior (Ici a), k^2 * (g s)^2 ≤ _ at hd
    rw [interior_Ici] at hs hd
    change ∀ s ∈ Ici a, g s ≤ B at hB
    intro s hs'
    change s ∈ Ici a at hs'
    change g s ≤ Real.exp (-μ*gap*(s-a))*g a
    have h := positive_compare (B:=B) hk hc hs hd
      (fun z _ => sq_nonneg (g z)) (fun z hz => sq_bound (hn z) (hB z hz)) s hs'
    have h2 := exp_sq_compare (μ:=μ) hg (sub_nonneg.mpr hs') (hn a)
    apply square_le_nonneg (hn s) (mul_nonneg (Real.exp_nonneg _) (hn a))
    exact h.trans h2
  | negative b =>
    change ContinuousOn (fun s => (g s)^2) (Iic b) at hc
    change ContDiffOn ℝ 2 (fun s => (g s)^2) (interior (Iic b)) at hs
    change ∀ s ∈ interior (Iic b), k^2 * (g s)^2 ≤ _ at hd
    rw [interior_Iic] at hs hd
    change ∀ s ∈ Iic b, g s ≤ B at hB
    intro s hs'
    change s ∈ Iic b at hs'
    change g s ≤ Real.exp (-μ*gap*(b-s))*g b
    have h := negative_compare (B:=B) hk hc hs hd
      (fun z _ => sq_nonneg (g z)) (fun z hz => sq_bound (hn z) (hB z hz)) s hs'
    have h2 := exp_sq_compare (μ:=μ) hg (sub_nonneg.mpr hs') (hn b)
    apply square_le_nonneg (hn s) (mul_nonneg (Real.exp_nonneg _) (hn b))
    exact h.trans h2
  | finite a b =>
    change ContinuousOn (fun s => (g s)^2) (Icc a b) at hc
    change ContDiffOn ℝ 2 (fun s => (g s)^2) (interior (Icc a b)) at hs
    change ∀ s ∈ interior (Icc a b), k^2 * (g s)^2 ≤ _ at hd
    rw [interior_Icc] at hs hd
    intro s hs'
    change s ∈ Icc a b at hs'
    change g s ≤ Real.exp (-μ*gap*(s-a))*g a + Real.exp (-μ*gap*(b-s))*g b
    have h := finite_compare (hr a b rfl) hk hc hs hd (sq_nonneg (g a)) (sq_nonneg (g b)) s hs'
    have h1 := exp_sq_compare (μ:=μ) hg (sub_nonneg.mpr hs'.1) (hn a)
    have h2 := exp_sq_compare (μ:=μ) hg (sub_nonneg.mpr hs'.2) (hn b)
    have hpa := mul_nonneg (Real.exp_nonneg (-μ*gap*(s-a))) (hn a)
    have hpb := mul_nonneg (Real.exp_nonneg (-μ*gap*(b-s))) (hn b)
    apply square_le_nonneg (hn s) (add_nonneg hpa hpb)
    dsimp [k] at h
    nlinarith [mul_nonneg hpa hpb]

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
