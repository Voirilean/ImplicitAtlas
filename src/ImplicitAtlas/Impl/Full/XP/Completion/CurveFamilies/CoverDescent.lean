import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverRoot

noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {A : Set ℂ} {e : ℕ} {E : Type*}

def rootDomain (e : ℕ) (A : Set ℂ) := {w : ℂ | w ≠ 0 ∧ w^e ∈ A}

def rootLog (e : ℕ) (w : ℂ) := (e : ℂ) * Complex.log w

theorem exp_rootLog {w : ℂ} (hw : w ≠ 0) : Complex.exp (rootLog e w) = w ^ e := by
  rw [rootLog,Complex.exp_nat_mul,Complex.exp_log hw]

theorem rootExp_rootLog (he : 0 < e) {w : ℂ} (hw : w ≠ 0) :
    rootExp e (rootLog e w) = w := by
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  rw [rootExp,rootLog,mul_div_cancel_left₀ _ he',Complex.exp_log hw]

theorem rootLog_mem {w : ℂ} (hw : w ∈ rootDomain e A) :
    rootLog e w ∈ Complex.exp ⁻¹' A := by
  rw [mem_preimage,exp_rootLog hw.1]
  exact hw.2

theorem rootExp_mem (he : 0 < e) {z : ℂ} (hz : z ∈ Complex.exp ⁻¹' A) :
    rootExp e z ∈ rootDomain e A :=
  ⟨rootExp_ne e z,by rw [rootExp_pow he];exact hz⟩

theorem rootDomain_open (hA : IsOpen A) : IsOpen (rootDomain e A) :=
  isClosed_singleton.isOpen_compl.inter (hA.preimage (continuous_id.pow e))

theorem descends (he : 0 < e) (s : ℂ → E)
    (hh : ∀ z ∈ Complex.exp ⁻¹' A, ∀ w ∈ Complex.exp ⁻¹' A,
      s z = s w ↔ rootExp e z = rootExp e w)
    {z : ℂ} (hz : z ∈ Complex.exp ⁻¹' A) :
    s (rootLog e (rootExp e z)) = s z :=
  (hh _ (rootLog_mem (rootExp_mem he hz)) _ hz).mpr (rootExp_rootLog he (rootExp_ne _ _))

theorem descent_injective (he : 0 < e) (s : ℂ → E)
    (hh : ∀ z ∈ Complex.exp ⁻¹' A, ∀ w ∈ Complex.exp ⁻¹' A,
      s z = s w ↔ rootExp e z = rootExp e w) :
    InjOn (s ∘ rootLog e) (rootDomain e A) := by
  intro u hu v hv huv
  have h := (hh _ (rootLog_mem hu) _ (rootLog_mem hv)).mp huv
  rwa [rootExp_rootLog he hu.1,rootExp_rootLog he hv.1] at h

theorem descent_cont [TopologicalSpace E] (hA : IsOpen A) (he : 0 < e) (s : ℂ → E)
    (hc : ContinuousOn s (Complex.exp ⁻¹' A))
    (hh : ∀ z ∈ Complex.exp ⁻¹' A, ∀ w ∈ Complex.exp ⁻¹' A,
      s z = s w ↔ rootExp e z = rootExp e w) :
    ContinuousOn (s ∘ rootLog e) (rootDomain e A) := by
  intro w hw
  apply ContinuousAt.continuousWithinAt
  have hU := hA.preimage Complex.continuous_exp
  have hm := hU.mem_nhds (rootLog_mem hw)
  intro V hV
  have h : s ⁻¹' V ∈ 𝓝 (rootLog e w) := (hc.continuousAt hm) hV
  have hr := (rootExp_open he).image_mem_nhds (inter_mem hm h)
  rw [rootExp_rootLog he hw.1] at hr
  apply mem_of_superset hr
  rintro _ ⟨z,⟨hz,hz'⟩,rfl⟩
  change s (rootLog e (rootExp e z)) ∈ V
  rw [descends he s hh hz]
  exact hz'

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
