import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Transport.Main
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceFace.Main
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Point.Main

/-! Transport of signed orientation values along a face, Pardon (7.2.5). -/
open CategoryTheory
open scoped DirectSum Classical TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.AugBoundaryFace
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugBoundaryCornerCoherence

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 6000

section
variable {X Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  {ι μ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq μ] {d d' : ℤ}
theorem refValue_scale (A : GA.Atlas X ι d) (R : Type) [CommRing R] (pA : GA.Atlas Z μ d')
    (O : GA.OrientationSystem Z ℤ) (e : GA.OrientationIdentification pA ℤ O) (f : ι → μ)
    (m : ∀ I : Finset ι, C(A.charts.space I, pA.charts.space (I.image f)))
    (p : Z) (sx : R ⊗[ℤ] ↥(O.fiber p))
    (I : Finset ι) (y : A.Regular I) (hy : y.val ∉ A.charts.bd I)
    (w : GA.ObsLine A.lab I R) (c : GA.interiorLine A I y R) (n : ℤ)
    (h : RefValue A R pA O e f m p sx I y hy w c) :
    RefValue A R pA O e f m p (n • sx) I y hy w (n • c) := by
  obtain ⟨g,r,rfl,y',ey',hf',hy',φ,hφ,hφ',hd,χ,hχ,hχ',hn,wz,cz,cR,h1,h2,h3,rfl⟩ := h
  refine ⟨g,n • r,?_,y',ey',hf',hy',φ,hφ,hφ',hd,χ,hχ,hχ',hn,wz,cz,cR,h1,h2,h3,?_⟩
  · exact (TensorProduct.smul_tmul' n r g).symm
  · exact (smul_assoc n r cR).symm

theorem refValue_scale_iff (A : GA.Atlas X ι d) (R : Type) [CommRing R] (pA : GA.Atlas Z μ d')
    (O : GA.OrientationSystem Z ℤ) (e : GA.OrientationIdentification pA ℤ O) (f : ι → μ)
    (m : ∀ I : Finset ι, C(A.charts.space I, pA.charts.space (I.image f)))
    (p : Z) (sx : R ⊗[ℤ] ↥(O.fiber p))
    (I : Finset ι) (y : A.Regular I) (hy : y.val ∉ A.charts.bd I)
    (w : GA.ObsLine A.lab I R) (c : GA.interiorLine A I y R) (n : ℤ) (hn : n * n = 1) :
    RefValue A R pA O e f m p (n • sx) I y hy w c ↔
      RefValue A R pA O e f m p sx I y hy w (n • c) := by
  constructor <;> intro h <;>
    simpa only [smul_smul, hn, one_smul] using
      refValue_scale A R pA O e f m p _ I y hy w _ n h

end

variable (c : GeomContext) {T X : FlowTriple c.P}

abbrev Pt (t : FlowTriple c.P) (s : c.F.X.Strata t) :=
  ↥(closedStratum (c.subB.atlas t s).baseStrata ⟨s, le_refl s⟩)

def atValue (t : FlowTriple c.P) (s : c.F.X.Strata t) (x : Pt c t s)
    (u : GA.NormalProductLaws (closedA c.data t (le_refl s)) c.R)
    (v : c.R ⊗[ℤ] ↥((c.ω.O t s).fiber x.val))
    (y : (relV c.data t (le_refl s)).X 0) : Prop :=
  HasRefValueAt (closedA c.data t (le_refl s)) c.R (c.data.units t s) u
    (c.Atl.atlas t s).atlas (c.ω.O t s) (c.ω.isOrientation t s) (Resolution.incIdx c.e t s)
    (fun I => ⟨fun z => c.hc t s I z.val, (c.hc t s I).continuous.comp continuous_subtype_val⟩)
    x x.val v y

/-- Transport a signed reference value along the face. -/
theorem faceValue (d : FaceDatum T X) (s : c.F.X.Strata X)
    (x : Pt c X s) (hx : (c.subB.atlas X s).baseStrata.level x.val = ⟨s, le_refl s⟩)
    (x' : Pt c T (faceStratum c.F.X d s)) (hx' : x'.val.val = c.F.X.toFModuleData.faceMap d x.val.val)
    (v : ↥((c.ω.O X s).fiber x.val))
    (V : ↥((c.ω.O T (faceStratum c.F.X d s)).fiber x'.val))
    (hv : IsFaceValue c d s x x'.val v V)
    (n : ℤ) (hn : n * n = 1)
    (u : GA.NormalProductLaws (closedA c.data X (le_refl s)) c.R)
    (u' : GA.NormalProductLaws (closedA c.data T (le_refl (faceStratum c.F.X d s))) c.R)
    (y : (relV c.data X (le_refl s)).X 0)
    (hy : atValue c X s x u (n • ((1 : c.R) ⊗ₜ[ℤ] v)) y) :
    atValue c T (faceStratum c.F.X d s) x' u' (n • ((1 : c.R) ⊗ₜ[ℤ] V))
      (((faceVirtual c.data d (le_refl s)).f 0).hom y) := by
  let t := faceStratum c.F.X d s
  let fP := Resolution.incIdx c.e T t ∘ faceIdx c.subB.index d s
  have hP : ∀ J : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index X s),
      ∃ m : C((closedA c.data X (le_refl s)).charts.space J,
        (c.Atl.atlas T t).atlas.charts.space (J.image fP)),
        ∀ z, HEq (m z) (c.hc T t (J.image (faceIdx c.subB.index d s))
          (c.data.ident.face d s J z.val)) := by
    intro J
    unfold fP
    rw [← Finset.image_image]
    exact ⟨⟨fun z => c.hc T t _ (c.data.ident.face d s J z.val),
      (c.hc T t _).continuous.comp ((c.data.ident.face d s J).continuous.comp
        continuous_subtype_val)⟩, fun _ => HEq.rfl⟩
  choose mP hmP using hP
  obtain ⟨I,z,hz,hbz,hval⟩ := hv
  have href := ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Transport.proved.2.2.2
  refine ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Transport.proved.2.2.1
    c.data d s _ _ _ (c.ω.orientationCompatible X s) (c.ω.locallyOrientable X s)
    _ _ (href c X s) _ _ _ (c.ω.orientationCompatible T t) (c.ω.locallyOrientable T t)
    _ _ (href c T t) fP mP (fun _ => rfl) hmP x hx x' hx' _ _ ?_ u u' y hy
  refine ⟨I,z,hz,hbz,fun w l => ?_⟩
  rw [refValue_scale_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ n hn,
    refValue_scale_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ n hn]
  exact hval fP mP (fun _ => rfl) hmP w (n • l)

end ImplicitAtlas.Full.FA.AugBoundaryFace
end
