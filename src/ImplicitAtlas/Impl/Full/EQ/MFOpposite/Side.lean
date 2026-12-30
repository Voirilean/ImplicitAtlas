import ImplicitAtlas.Impl.Full.EQ.MFOpposite.Neighbourhood

noncomputable section
open Set Filter Topology Metric Classical
namespace ImplicitAtlas.Full.EQ.MFSquare.OppositeProof
open MFWellPosed.Product MFWellPosed.Face
open MFWellPosed.Sign (coneMap D)

variable {n : ℕ}

/-- A half-chart inherits the upper face sign times its affine change-of-variables sign. -/
theorem half_chart (A : Setup) (hn : A.n = n + 1)
    (c : BallChart A.M.carrier) (c' : BallChart A.M'.carrier)
    {s : A.M.S} {σ : A.M'.S → A.M.S} (hi : IsFaceIdentification A.M A.M' s A.incl σ)
    (d : Bool) (T : Euc (n + 1) →ᵃ[ℝ] Euc (n + 1)) (hT : Function.Injective T.linear)
    (wall : Euc (n + 1) → Euc (n + 2))
    (hw : ∀ᶠ x in 𝓝 0, x 0 = 0 → upper A hn c c' (T x) = wall x)
    (hnear : ∀ᶠ x in 𝓝 0, x ∈ half d →
      T x ∈ cube _ ∧ (x ∈ strictHalf d → T x ∈ openCube _))
    (hm : c'.dom ∈ 𝓝[A.M'.carrier] (ci c' ((A.kM' c').trans hn) (T 0)))
    (hc : c.dom ∈ 𝓝[A.M.carrier] (A.φ (ci c' ((A.kM' c').trans hn) (T 0))))
    {ε : Orientation A.M.carrier} {ε' : Orientation A.M'.carrier}
    (ho : IsFaceOrientation A.incl ε ε') :
    ∃ V ∈ 𝓝 (0 : Euc (n + 1)), SideOn V d (label A.M c ((A.kM c).trans (congrArg Nat.succ hn)))
      s (upper A hn c c' ∘ T) wall (ε.sign c) (ε'.sign c' * signOf (LinearMap.det T.linear)) := by
  have h0 : T 0 ∈ cube _ := (hnear.self_of_nhds (by simp [half])).1
  have ha := T.continuous_of_finiteDimensional.continuousAt.eventually
    (upper_nhd A hn c c' h0 hm hc)
  have hh := ((hw.and hnear).and ha).and (show ∀ᶠ x in 𝓝 (0 : Euc (n + 1)), x ∈ Box n from
    box_nhd n)
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff_ball.1 hh
  let V := ball (0 : Euc (n + 1)) r
  let B := V ∩ half d
  have hB : B ⊆ Box n ∩ half d := fun _ hx => ⟨(hs _ hx.1).2,hx.2⟩
  have hTc : ∀ x ∈ B, T x ∈ cube _ := fun _ hx => ((hs _ hx.1).1.1.2 hx.2).1
  have hTc' : ∀ x ∈ V ∩ strictHalf d, T x ∈ openCube _ :=
    fun _ hx => ((hs _ hx.1).1.1.2 (strict_sub d hx.2)).2 hx.2
  have hcx : ∀ x ∈ B, c.dom ∈ 𝓝[A.M.carrier] (A.φ (ci c' ((A.kM' c').trans hn) (T x))) :=
    fun x hx => ((hs _ hx.1).1.2 (hTc x hx)).2
  obtain ⟨hp,hinj,hno⟩ := upper_geometry A hn c c' (O := T '' B)
    (by rintro _ ⟨x,hx,rfl⟩; exact hTc x hx)
    (by rintro _ ⟨x,hx,rfl⟩; exact hcx x hx)
  refine ⟨V,ball_mem_nhds _ hr,fun x hx => (hs x hx).1.1.1,?_,?_,?_,?_,?_⟩
  · intro x hx
    have hb : x ∈ B := ⟨hx.1,strict_sub d hx.2⟩
    exact upper_label A hn c c' hi (T x) (hTc' x hx) ((hs _ hx.1).1.2 (hTc x hb)).1 (hcx x hb)
  · exact pl_comp (f := T) (g := upper A hn c c') (pl_affine (pl_id_small d hB) T) hp
      (fun x hx => mem_image_of_mem _ hx)
  · intro x hx y hy he
    have ht := hinj (mem_image_of_mem T hx) (mem_image_of_mem T hy) he
    apply (affE T hT).injective
    rw [affE_apply,affE_apply,ht]
  · exact fun x hx => hno (T x) (mem_image_of_mem T hx)
  · intro U hU hO hne
    exact upper_reparam A hn c c' ho T hT hO hne
      (fun x hx => hTc' x (hU hx)) (fun x hx => hcx x ⟨(hU hx).1,strict_sub d (hU hx).2⟩)

variable {S : Setup} {c' : BallChart S.M'.carrier} {M : PLCellsData}

theorem germ_ci (G : S.FGerm c') {y : Euc S.n} (hy : y ∈ G.W) :
    ci G.c (S.kM G.c) (G.L y) = S.φ (ci c' (S.kM' c') y) := by
  rw [← G.eq y hy]
  exact ci_cc _ _ (G.mem y hy)

/-- A common map of the equator, expressed in the fixed top and bottom charts. -/
def equator (M N : PLCellsData) (j : N.space → M.space)
    (c : BallChart M.carrier) (hc : c.k = N.topDim + 2)
    (c' : BallChart N.carrier) (hc' : c'.k = N.topDim) (y : Euc N.topDim)
    (x : Euc (N.topDim + 1)) : Euc (N.topDim + 2) :=
  cc c hc (liftFace M N j (ci c' hc' (y + dropL 0 x)))

theorem realise (G : S.FGerm c') (d : Bool) {y : Euc S.n} (hy : y ∈ G.W)
    (hm : G.c.dom ∈ 𝓝[S.M.carrier] (S.φ (ci c' (S.kM' c') y)))
    (hM : M.IsPLCells) {s : M.S} {i : S.M.space → M.space} {σ : S.M.S → M.S}
    (hi : IsFaceIdentification M S.M s i σ) (hd : S.M.topDim + 1 = M.topDim)
    (j : S.M'.space → M.space) (hj : ∀ x, i (S.incl x) = j x)
    (c : BallChart M.carrier) (hk : c.k = S.n + 2)
    (hc : c.dom ∈ 𝓝[M.carrier] (liftFace M S.M' j (ci c' (S.kM' c') y)))
    {ε : Orientation M.carrier} {ε' : Orientation S.M.carrier} {p : Orientation S.M'.carrier}
    (ho : IsFaceOrientation i ε ε') (hp : IsFaceOrientation S.incl ε' p) :
    ∃ (f : Euc (S.n + 1) → Euc (S.n + 2)) (V : Set (Euc (S.n + 1))), V ∈ 𝓝 0 ∧
      SideOn V d (label M c hk) s f (equator M S.M' j c hk c' (S.kM' c') y)
        (ε.sign c) (signOf (δ d) * p.sign c') := by
  let A := makeSetup hM S.hM hi hd
  have hn : A.n = S.n + 1 := S.hdim.symm
  have hcomp : ∀ z ∈ G.W, A.φ (ci G.c (S.kM G.c) (G.L z)) =
      liftFace M S.M' j (ci c' (S.kM' c') z) := by
    intro z hz
    rw [germ_ci G hz]
    obtain ⟨x,hx⟩ := S.ci_mem_carrier c' (G.sub_cube hz)
    rw [← hx, S.φ_emb, lift_emb S.hM' j]
    exact (A.φ_emb (S.incl x)).trans (congrArg M.emb (hj x))
  let T := collar G d y
  have hw : ∀ᶠ x in 𝓝 (0 : Euc (S.n + 1)), x 0 = 0 →
      upper A hn c G.c (T x) = equator M S.M' j c hk c' (S.kM' c') y x := by
    have hcont : Continuous (fun x : Euc (S.n + 1) => y + dropL 0 x) :=
      continuous_const.add (dropL 0).continuous_of_finiteDimensional
    have h0 : y + dropL 0 (0 : Euc (S.n + 1)) ∈ G.W := by simpa using hy
    filter_upwards [hcont.continuousAt (G.isOpen.mem_nhds h0)] with x hx hx0
    change cc c hk (A.φ (ci G.c (S.kM G.c) (collar G d y x))) = _
    rw [collar_wall G d y x hx0, hcomp _ hx]
    rfl
  have hm' : G.c.dom ∈ 𝓝[S.M.carrier] (ci G.c (S.kM G.c) (collar G d y 0)) := by
    rw [collar_zero,germ_ci G hy]
    exact hm
  have hc' : c.dom ∈ 𝓝[M.carrier] (A.φ (ci G.c (S.kM G.c) (collar G d y 0))) := by
    rw [collar_zero,hcomp _ hy]
    exact hc
  obtain ⟨V,hV,h⟩ := half_chart A hn c G.c hi d T (collar_inj G d y) _ hw
    (collar_near G d hy) hm' hc' ho
  refine ⟨upper A hn c G.c ∘ T,V,hV,?_⟩
  have he : signOf (δ d) * p.sign c' = ε'.sign G.c * signOf (LinearMap.det T.linear) := by
    rw [germ_sign S c' hp G, Setup.FGerm.val, show T = collar G d y from rfl, collar_det]
    ac_rfl
  rw [he]
  exact h

end ImplicitAtlas.Full.EQ.MFSquare.OppositeProof
end
