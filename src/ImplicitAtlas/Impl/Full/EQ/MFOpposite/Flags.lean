import ImplicitAtlas.Impl.Full.EQ.MFOpposite.Germ

noncomputable section
open Set Filter Topology Metric Classical
namespace ImplicitAtlas.Full.EQ.MFSquare.OppositeProof
open MFWellPosed.Product MFWellPosed.Face
open MFWellPosed.Sign (coneMap D)

variable {M N : PLCellsData} {s : M.S} {i : N.space → M.space} {σ : N.S → M.S}

theorem top_image (hN : N.IsPLCells) (h : IsFaceIdentification M N s i σ) :
    σ N.top = s := by
  obtain ⟨e, he⟩ := h.2.2.1
  rw [← he]
  refine le_antisymm (e N.top).2 ?_
  have h2 := e.monotone (hN.2.2.2.1 (e.symm ⟨s, le_rfl⟩))
  rw [e.apply_symm_apply] at h2
  exact h2

theorem top_dim (hN : N.IsPLCells) (h : IsFaceIdentification M N s i σ) :
    N.topDim = M.dim s := by
  rw [← top_image hN h, h.2.2.2.2.1]
  rfl

theorem top_stratum (hM : M.IsPLCells) (x : M.space) :
    IsPLInteriorPoint M.topDim M.carrier (M.emb x) ↔ M.strat x = M.top := by
  have h := (hM.2.2.2.2 M.top).2.2.2 x
  have e : M.closedFace M.top = univ := eq_univ_of_forall fun y => hM.2.2.2.1 _
  rw [e, image_univ, and_iff_right (mem_univ _)] at h
  exact h

def makeSetup (hM : M.IsPLCells) (hN : N.IsPLCells)
    (h : IsFaceIdentification M N s i σ) (hd : N.topDim + 1 = M.topDim) : Setup where
  M := M
  M' := N
  incl := i
  hM := hM
  hM' := hN
  inj := h.1
  pl := h.2.2.2.2.2.1
  hdim := hd
  bdry := by
    intro x hint
    have htop := (top_stratum hM _).1 hint
    have hle : M.strat (i x) ≤ s := by
      rw [h.2.2.2.1]
      obtain ⟨e, he⟩ := h.2.2.1
      rw [← he]
      exact (e _).2
    rw [htop] at hle
    have he := top_dim hN h
    rw [le_antisymm (hM.2.2.2.1 s) hle] at he
    change N.topDim = M.topDim at he
    omega

/-- A lower germ chosen so that the intermediate chart is a neighbourhood
also at the common face, where the two half-charts will be glued. -/
theorem nice_germ (S : Setup) (c' : BallChart S.M'.carrier) {O : Set (Euc S.n)}
    (hO : IsOpen O) (hne : O.Nonempty) (hsub : O ⊆ openCube S.n) :
    ∃ G : S.FGerm c', G.W ⊆ O ∧
      ∀ y ∈ G.W, G.c.dom ∈ 𝓝[S.M.carrier] (S.φ (ci c' (S.kM' c') y)) := by
  obtain ⟨z,hz⟩ := hne
  obtain ⟨c, r, hr, -, hc⟩ := S.exists_ball c' (hsub hz)
  let V := O ∩ ball z r
  have hV : IsOpen V := hO.inter isOpen_ball
  have hne' : V.Nonempty := ⟨z,hz,mem_ball_self hr⟩
  have hVc : V ⊆ cube S.n := inter_subset_left.trans (hsub.trans (openCube_subset_cube _))
  have hm : ∀ y ∈ V, S.φ (ci c' (S.kM' c') y) ∈ c.dom := fun y hy =>
    mem_of_mem_nhdsWithin (S.φ_mem (S.ci_mem_carrier c' (hVc hy))) (hc y hy.2)
  obtain ⟨W,hW,hWne,hWV,L,hL⟩ := exists_affine_piece (S.pl_face c c' hVc hm) hV hne' Subset.rfl
  obtain ⟨U,hU,hUne,hUW,j,b,hf⟩ := exists_facet hW hWne L (fun y hy => by
    rw [← hL hy]
    exact ⟨cc_mem_cube _ _ (hm y (hWV hy)), S.face_not_open c c' (hVc (hWV hy))
      (hc y (hWV hy).2)⟩)
  have hUO : U ⊆ O := fun _ hu => (hWV (hUW hu)).1
  exact ⟨⟨c,j,b,U,hU,hUne,hUO.trans hsub,L,fun y hy => hm y (hWV (hUW hy)),
    fun y hy => hL (hUW hy),hf⟩, hUO,fun y hy => hc y (hWV (hUW hy)).2⟩

end ImplicitAtlas.Full.EQ.MFSquare.OppositeProof
end
