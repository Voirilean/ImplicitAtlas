import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.WeakClosedGraph
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Agreement
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Coordinate


noncomputable section
open scoped Manifold ContDiff ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibresSpaces ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open Set Topology Filter MeasureTheory AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000


variable {ι : Type} [Fintype ι] {k : ℕ} {μ : Measure PlaneCoord}
    {U : Set PlaneCoord} {f : Raw ι} {J : Jets ι}

/-- Selecting an ordered word in the fibre, with all out-of-range coordinates zero. -/
def readWord (k : ℕ) (a : List (Fin 2)) (v : Fibre ι k) (i : ι) : ℝ :=
  if ha : a.length ≤ k then
    v ⟨a.length, Nat.lt_succ_of_le ha⟩ a.get i
  else 0

lemma readBound (a : List (Fin 2)) (i : ι) (v : Fibre ι k) :
    ‖readWord k a v i‖ ≤ ‖v‖ := by
  unfold readWord
  split
  · exact (projectionBound _ _).trans ((projectionBound _ _).trans (projectionBound _ _))
  · simp

def readCLM (k : ℕ) (a : List (Fin 2)) (i : ι) : Fibre ι k →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v => readWord k a v i
      map_add' := by
        intro x y
        by_cases ha : a.length ≤ k
        · simp only [readWord, dif_pos ha]; rfl
        · simp [readWord,ha]
      map_smul' := by
        intro c x
        by_cases ha : a.length ≤ k
        · simp only [readWord, dif_pos ha]; rfl
        · simp [readWord,ha] }
    1 (fun v => by rw [one_mul]; exact readBound _ _ _)

lemma read_bundle (a : List (Fin 2)) (ha : a.length ≤ k) (x : PlaneCoord) (i : ι) :
    readWord k a (bundle k 0 (fun _ => 0) J x) i = J a x i := by
  rw [readWord, dif_pos ha]
  change Real.exp (0 * 0) * J (List.ofFn a.get) x i = J a x i
  simp

def rawJet (v : Hilbert ι k μ) : Jets ι :=
  fun a x i => readWord k a (v x) i

lemma rawJetLp (v : Hilbert ι k μ) (a : List (Fin 2)) (i : ι) :
    Memℒp (fun x => rawJet v a x i) 2 μ :=
  ⟨(readCLM k a i).continuous.comp_aestronglyMeasurable (Lp.memℒp v).1,
    (eLpNorm_mono (fun _ => readBound a i _)).trans_lt (Lp.memℒp v).2⟩

lemma rawJetAE {v : Hilbert ι k μ} (h : (⇑v) =ᵐ[μ] bundle k 0 (fun _ => 0) J)
    (a : List (Fin 2)) (ha : a.length ≤ k) (i : ι) :
    (fun x => rawJet v a x i) =ᵐ[μ] (fun x => J a x i) := by
  filter_upwards [h] with x hx
  unfold rawJet
  rw [hx, read_bundle a ha]

lemma bundle_rawJet (v : Hilbert ι k μ) (x : PlaneCoord) :
    bundle k 0 (fun _ => 0) (rawJet v) x = v x := by
  refine PiLp.ext fun j => PiLp.ext fun a => PiLp.ext fun i => ?_
  change Real.exp (0 * 0) * readWord k (List.ofFn a) (v x) i = v x j a i
  rcases j with ⟨n,hn⟩
  change Real.exp (0 * 0) * readWord k (List.ofFn a) (v x) i = v x ⟨n,hn⟩ a i
  generalize h : List.ofFn a = l
  have hl : l.length = n := by rw [← h, List.length_ofFn]
  subst n
  have he : l.get = a := by
    apply List.ofFn_injective
    simp only [List.ofFn_get, h]
  rw [readWord, dif_pos (Nat.le_of_lt_succ hn), he]
  simp

def readLp (a : List (Fin 2)) (i : ι) (v : Hilbert ι k μ) : Lp ℝ 2 μ :=
  (rawJetLp v a i).toLp _

lemma readLp_coe (a : List (Fin 2)) (i : ι) (v : Hilbert ι k μ) :
    (⇑(readLp a i v)) =ᵐ[μ] (fun x => rawJet v a x i) := (rawJetLp v a i).coeFn_toLp

lemma readLp_bound (a : List (Fin 2)) (i : ι) (v w : Hilbert ι k μ) :
    (eLpNorm (fun x => readLp a i v x - readLp a i w x) 2 μ).toReal ≤ dist v w := by
  rw [dist_eq_norm,Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.memℒp _).2.ne (eLpNorm_mono_ae ?_)
  filter_upwards [readLp_coe a i v, readLp_coe a i w, Lp.coeFn_sub v w] with x hx hy hz
  rw [hx, hy, hz, Pi.sub_apply]
  change ‖readCLM k a i (v x) - readCLM k a i (w x)‖ ≤ _
  rw [← map_sub]
  exact readBound _ _ _

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap
  (deriv_congr)
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach (weakDerivLimit)

lemma readLp_step (ho : IsOpen U) {v : Hilbert ι k (volume.restrict U)}
    (hv : Rep U 0 (fun _ => 0) f v) (a : List (Fin 2)) (ha : a.length < k) (i : ι) (e : Fin 2) :
    chartWeakDeriv U (planeDir e) (readLp a i v) (readLp (e :: a) i v) := by
  obtain ⟨J,hJ,he⟩ := hv
  obtain ⟨F,hF,hd⟩ := hJ (e :: a) ha
  have hun := wordUnique ho a hF (hJ a ha.le)
  exact deriv_congr (derive_iff.mp hd i)
    ((hun.fun_comp (fun u => u i)).trans ((readLp_coe a i v).trans (rawJetAE he a ha.le i)).symm)
    ((readLp_coe _ i v).trans (rawJetAE he (e :: a) ha i)).symm

lemma limit_jet (ho : IsOpen U) {v : Hilbert ι k (volume.restrict U)}
    {u : ℕ → Hilbert ι k (volume.restrict U)} (hu : Tendsto u atTop (𝓝 v))
    (h : ∀ n, ∃ f, Rep U 0 (fun _ => 0) f (u n)) :
    HasCovJet U 0 k (rawJet v []) (rawJet v) := by
  have conv : ∀ (a : List (Fin 2)) (i : ι) (ε : ℝ), 0 < ε → ∃ m : ℕ, ∀ n, m ≤ n →
      (eLpNorm (fun x => readLp a i (u n) x - readLp a i v x) 2 (volume.restrict U)).toReal < ε := by
    intro a i ε hε
    obtain ⟨m,hm⟩ := Metric.tendsto_atTop.mp hu ε hε
    exact ⟨m,fun n hn => (readLp_bound a i _ _).trans_lt (hm n hn)⟩
  intro a ha
  induction a with
  | nil => exact EventuallyEq.rfl
  | cons e a ih =>
    have hal : a.length < k := ha
    refine ⟨_, ih hal.le, derive_iff.mpr ?_⟩
    intro i
    have hd := weakDerivLimit U ho 2 ⟨by norm_num, by norm_num⟩ (planeDir e)
      (fun n => readLp a i (u n)) (fun n => readLp (e :: a) i (u n)) _ _
      (conv a i) (conv (e :: a) i)
      (fun n => readLp_step ho (h n).choose_spec a hal i e)
    exact deriv_congr hd (readLp_coe _ _ _) (readLp_coe _ _ _)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
