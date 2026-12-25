import ImplicitAtlas.Specs.Full.GA.OrientationEquivariance

/-!
# The transport of chart orientation lines is an action

Pardon, arXiv:1309.2370v6, A.6.2 (p. 126) and Definition 4.1.2–3 (pp. 34–35).  The three statements
`ChartTransportId`, `ChartTransportComp` and `ChartTransportFixed` hold for every atlas, every
coefficient ring, every `I` and every regular point.

Both `chartTransport` and `chartLineAction` are induced on local homology by the homeomorphism
`act g`.  We describe them by one map `chartMap g y z`, whose target point `z = g · y` is a free
variable, so that the identifications of points become substitutions.
-/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence

open ImplicitAtlas.Full ImplicitAtlas.Full.GA

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ} (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R] (I : Finset ι)

/-- The map on interior local homology induced by `act g`, with target point `z = g · y`. -/
def interiorMap (g : Gamma A.lab I) (y z : A.Regular I) (hz : A.regularAct I g y = z) :
    interiorLine A I y R ⟶ interiorLine A I z R :=
  HomologicalComplex.homologyMap
    (HA.pairMap R ({y}ᶜ : Set (A.Regular I)) ({z}ᶜ : Set (A.Regular I)) (regCont A I g)
      (by subst hz; exact regCont_mapsTo_any A I y g)) (regDim A I)

/-- The map on boundary local homology induced by `act g`, with target point `z = g · y`. -/
def boundaryMap (g : Gamma A.lab I) (y z : A.Regular I) (hz : A.regularAct I g y = z)
    (hy : y.val ∈ A.charts.bd I) (hzb : z.val ∈ A.charts.bd I) :
    boundaryLine A I y hy R ⟶ boundaryLine A I z hzb R :=
  HomologicalComplex.homologyMap
    (HA.pairMap R ({⟨y, hy⟩}ᶜ : Set (BoundaryRegular A I))
      ({⟨z, hzb⟩}ᶜ : Set (BoundaryRegular A I)) (bdCont A I g)
      (by subst hz; exact bdCont_mapsTo_any A I y hy g)) (regDim A I - 1)

theorem mem_bd_iff_of_regularAct (g : Gamma A.lab I) (y z : A.Regular I)
    (hz : A.regularAct I g y = z) : z.val ∈ A.charts.bd I ↔ y.val ∈ A.charts.bd I := by
  subst hz
  exact regularAct_mem_bd_iff A I y g

open Classical in
/-- The map `g_* : o_{reg, y} → o_{reg, z}` for `z = g · y`. -/
def chartMap (g : Gamma A.lab I) (y z : A.Regular I) (hz : A.regularAct I g y = z) :
    chartLine A I y R ⟶ chartLine A I z R :=
  if hy : y.val ∈ A.charts.bd I then
    eqToHom (chartLine_of_bd A I y hy R) ≫
      boundaryMap A R I g y z hz hy ((mem_bd_iff_of_regularAct A I g y z hz).2 hy) ≫
      eqToHom (chartLine_of_bd A I z ((mem_bd_iff_of_regularAct A I g y z hz).2 hy) R).symm
  else
    eqToHom (chartLine_of_not_bd A I y hy R) ≫ interiorMap A R I g y z hz ≫
      eqToHom (chartLine_of_not_bd A I z
        ((mem_bd_iff_of_regularAct A I g y z hz).not.2 hy) R).symm

theorem chartTransport_eq_chartMap (g : Gamma A.lab I) (y : A.Regular I) :
    chartTransport A R I y g = (chartMap A R I g y (A.regularAct I g y) rfl).hom := by
  by_cases hy : y.val ∈ A.charts.bd I
  · rw [chartTransport_of_bd A R I y hy g, chartMap, dif_pos hy]
    rfl
  · rw [chartTransport_of_not_bd A R I y hy g, chartMap, dif_neg hy]
    rfl

theorem chartLineAction_eq_chartMap (g : Gamma A.lab I) (y : A.Regular I)
    (h : A.charts.act I g y.val = y.val) :
    chartLineAction (R := R) A I y g h = chartMap A R I g y y (regularAct_fixed A I y g h) := by
  unfold chartLineAction chartMap
  by_cases hy : y.val ∈ A.charts.bd I
  · simp only [dif_pos hy]
    rfl
  · simp only [dif_neg hy]
    rfl

/-- Changing the name of the target point is composition with the canonical identification. -/
theorem chartMap_cast (g : Gamma A.lab I) (y z z' : A.Regular I) (hz : A.regularAct I g y = z)
    (e : z = z') :
    chartMap A R I g y z hz ≫ eqToHom (chartLine_congr A I e) =
      chartMap A R I g y z' (hz.trans e) := by
  subst e
  rw [eqToHom_refl, Category.comp_id]

theorem chartMap_one (y : A.Regular I) :
    chartMap A R I 1 y y (regularAct_one A I y) = 𝟙 _ := by
  rw [← chartLineAction_eq_chartMap A R I 1 y (A.charts.act_one I y.val)]
  exact chartLineAction_one A I y _

theorem chartMap_mul (g h : Gamma A.lab I) (y z w : A.Regular I) (hz : A.regularAct I h y = z)
    (hw : A.regularAct I g z = w) (hgh : A.regularAct I (g * h) y = w) :
    chartMap A R I (g * h) y w hgh = chartMap A R I h y z hz ≫ chartMap A R I g z w hw := by
  subst hz hw
  by_cases hy : y.val ∈ A.charts.bd I
  · have hz : (A.regularAct I h y).val ∈ A.charts.bd I := (regularAct_mem_bd_iff A I y h).2 hy
    have hwb : (A.regularAct I g (A.regularAct I h y)).val ∈ A.charts.bd I :=
      (regularAct_mem_bd_iff A I _ g).2 hz
    have hb : boundaryMap A R I (g * h) y _ hgh hy hwb =
        boundaryMap A R I h y _ rfl hy hz ≫ boundaryMap A R I g _ _ rfl hz hwb := by
      unfold boundaryMap
      rw [← HomologicalComplex.homologyMap_comp, HA.pairMap_comp]
      congr 1
      congr 1
      exact bdCont_mul A I g h
    unfold chartMap
    rw [dif_pos hy, dif_pos hy, dif_pos hz]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [hb, Category.assoc]
  · have hz : (A.regularAct I h y).val ∉ A.charts.bd I := (regularAct_mem_bd_iff A I y h).not.2 hy
    have hi : interiorMap A R I (g * h) y _ hgh =
        interiorMap A R I h y _ rfl ≫ interiorMap A R I g _ _ rfl := by
      unfold interiorMap
      rw [← HomologicalComplex.homologyMap_comp, HA.pairMap_comp]
      congr 1
      congr 1
      exact regCont_mul A I g h
    unfold chartMap
    rw [dif_neg hy, dif_neg hy, dif_neg hz]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [hi, Category.assoc]

theorem chartTransportId (y : A.Regular I) : ChartTransportId A R I y := by
  unfold ChartTransportId
  rw [chartTransport_eq_chartMap]
  have key := chartMap_cast A R I 1 y y (A.regularAct I 1 y) (regularAct_one A I y)
    (regularAct_one A I y).symm
  rw [chartMap_one, Category.id_comp] at key
  exact congrArg ModuleCat.Hom.hom key.symm

theorem chartTransportComp (y : A.Regular I) (g h : Gamma A.lab I) :
    ChartTransportComp A R I y g h := by
  unfold ChartTransportComp
  rw [chartTransport_eq_chartMap, chartTransport_eq_chartMap, chartTransport_eq_chartMap]
  have key : chartMap A R I (g * h) y (A.regularAct I (g * h) y) rfl =
      (chartMap A R I h y (A.regularAct I h y) rfl ≫
        chartMap A R I g (A.regularAct I h y) (A.regularAct I g (A.regularAct I h y)) rfl) ≫
      eqToHom (chartLine_congr A I (regularAct_mul A I g h y)) := by
    rw [← chartMap_mul A R I g h y _ _ rfl rfl (regularAct_mul A I g h y).symm, chartMap_cast]
    exact regularAct_mul A I g h y
  exact congrArg ModuleCat.Hom.hom key

theorem chartTransportFixed (y : A.Regular I) (g : Gamma A.lab I)
    (h : A.charts.act I g y.val = y.val) : ChartTransportFixed A R I y g h := by
  unfold ChartTransportFixed
  rw [chartTransport_eq_chartMap, chartLineAction_eq_chartMap]
  have key := chartMap_cast A R I g y y (A.regularAct I g y) (regularAct_fixed A I y g h)
    (regularAct_fixed A I y g h).symm
  exact congrArg ModuleCat.Hom.hom key.symm

/-- The three laws of the chart transport, for every atlas, ring, index set and regular point. -/
def ChartTransportLaws : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (d : ℤ) (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R] (I : Finset ι) (y : A.Regular I),
    ChartTransportId A R I y ∧
    (∀ g h : Gamma A.lab I, ChartTransportComp A R I y g h) ∧
    (∀ (g : Gamma A.lab I) (h : A.charts.act I g y.val = y.val), ChartTransportFixed A R I y g h)

theorem chartTransportLaws : ChartTransportLaws := by
  intro ι _ X _ _ _ d A R _ I y
  exact ⟨chartTransportId A R I y, chartTransportComp A R I y, chartTransportFixed A R I y⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence

end
