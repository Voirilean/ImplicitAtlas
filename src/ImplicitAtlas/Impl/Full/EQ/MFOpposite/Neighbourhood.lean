import ImplicitAtlas.Impl.Full.EQ.MFOpposite.Glue

noncomputable section
open Set Filter Topology Metric Classical
namespace ImplicitAtlas.Full.EQ.MFSquare.OppositeProof
open MFWellPosed.Product MFWellPosed.Face
open MFWellPosed.Sign (coneMap D)

variable {n : ℕ} {M N : PLCellsData}

/-- The ambient representative of a point map, with irrelevant values off the carrier. -/
def liftFace (M N : PLCellsData) (i : N.space → M.space) (z : Euc N.amb) : Euc M.amb :=
  if h : z ∈ N.carrier then M.emb (i h.choose) else 0

theorem lift_emb (hN : N.IsPLCells) (i : N.space → M.space) (x : N.space) :
    liftFace M N i (N.emb x) = M.emb (i x) := by
  have h : N.emb x ∈ N.carrier := mem_range_self x
  rw [liftFace, dif_pos h, hN.1 h.choose_spec]

def label (M : PLCellsData) (c : BallChart M.carrier) (hc : c.k = n) (z : Euc n) : M.S :=
  if h : ci c hc z ∈ M.carrier then M.strat h.choose else M.top

theorem label_cc (hM : M.IsPLCells) (c : BallChart M.carrier) (hc : c.k = n)
    (x : M.space) (hx : M.emb x ∈ c.dom) : label M c hc (cc c hc (M.emb x)) = M.strat x := by
  unfold label
  simp only [ci_cc c hc hx]
  have h : M.emb x ∈ M.carrier := mem_range_self x
  rw [dif_pos h,hM.1 h.choose_spec]

theorem upper_label (S : Setup) (hn : S.n = n) (c : BallChart S.M.carrier)
    (c' : BallChart S.M'.carrier) {s : S.M.S} {σ : S.M'.S → S.M.S}
    (hi : IsFaceIdentification S.M S.M' s S.incl σ)
    (z : Euc n) (hz : z ∈ openCube n)
    (hm : c'.dom ∈ 𝓝[S.M'.carrier] (ci c' ((S.kM' c').trans hn) z))
    (hc : c.dom ∈ 𝓝[S.M.carrier] (S.φ (ci c' ((S.kM' c').trans hn) z))) :
    label S.M c ((S.kM c).trans (congrArg Nat.succ hn)) (upper S hn c c' z) = s := by
  subst n
  have hzc := openCube_subset_cube _ hz
  obtain ⟨x,hx⟩ := S.ci_mem_carrier c' hzc
  change c'.dom ∈ 𝓝[S.M'.carrier] (ci c' (S.kM' c') z) at hm
  change c.dom ∈ 𝓝[S.M.carrier] (S.φ (ci c' (S.kM' c') z)) at hc
  change label S.M c (S.kM c) (cc c (S.kM c) (S.φ (ci c' (S.kM' c') z))) = s
  rw [← hx,S.φ_emb] at hc ⊢
  rw [← hx] at hm
  have hxc : S.M'.emb x ∈ c'.dom := mem_of_mem_nhdsWithin (mem_range_self _) hm
  have hxc' : S.M.emb (S.incl x) ∈ c.dom := mem_of_mem_nhdsWithin (mem_range_self _) hc
  have htop : S.M'.strat x = S.M'.top := (top_stratum S.hM' x).1
    (interior_of_chart c' (S.kM' c') hm hxc (by rw [hx,cc_ci c' _ hzc]; exact hz))
  rw [label_cc S.hM c _ _ hxc', hi.2.2.2.1, htop, top_image S.hM' hi]

theorem nhd_pull {m k : ℕ} {A : Set (Euc m)} {B C : Set (Euc k)}
    (f : Euc m → Euc k) (hf : ContinuousOn f A) {z : Euc m} (hz : z ∈ A)
    (h : C ∈ 𝓝[B] (f z)) :
    ∀ᶠ x in 𝓝 z, x ∈ A → C ∈ 𝓝[B] (f x) := by
  obtain ⟨Ω,hΩ,hzΩ,hsub⟩ := mem_nhdsWithin.1 h
  obtain ⟨O,hO,hzO,hsub'⟩ := mem_nhdsWithin.1 (hf z hz (hΩ.mem_nhds hzΩ))
  filter_upwards [hO.mem_nhds hzO] with x hx hxA
  exact mem_nhdsWithin.2 ⟨Ω,hΩ,hsub' ⟨hx,hxA⟩,hsub⟩

theorem upper_nhd (S : Setup) (hn : S.n = n) (c : BallChart S.M.carrier)
    (c' : BallChart S.M'.carrier) {z : Euc n} (hz : z ∈ cube n)
    (hm : c'.dom ∈ 𝓝[S.M'.carrier] (ci c' ((S.kM' c').trans hn) z))
    (hc : c.dom ∈ 𝓝[S.M.carrier] (S.φ (ci c' ((S.kM' c').trans hn) z))) :
    ∀ᶠ x in 𝓝 z, x ∈ cube n →
      c'.dom ∈ 𝓝[S.M'.carrier] (ci c' ((S.kM' c').trans hn) x) ∧
      c.dom ∈ 𝓝[S.M.carrier] (S.φ (ci c' ((S.kM' c').trans hn) x)) := by
  subst n
  have hcont : ContinuousOn (fun y => S.φ (ci c' (S.kM' c') y)) (cube S.n) :=
    S.continuousOn_φ.comp (continuousOn_ci c' _) (fun _ hy => S.ci_mem_carrier c' hy)
  filter_upwards [nhd_pull _ (continuousOn_ci c' (S.kM' c')) hz hm,
    nhd_pull _ hcont hz hc] with x hx hx' hxc
  exact ⟨hx hxc, hx' hxc⟩

end ImplicitAtlas.Full.EQ.MFSquare.OppositeProof
end
