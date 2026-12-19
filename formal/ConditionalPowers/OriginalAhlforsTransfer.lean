import ConditionalPowers.OriginalAhlforsSharp
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic
noncomputable section
open Function Set Metric MeasureTheory Filter Topology Real
open scoped NNReal ENNReal
namespace ConditionalPowers.OriginalAhlforsTransfer
open OriginalAhlforsSharp
variable {X Y:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
omit [BorelSpace X] [BorelSpace Y] in
theorem product (μ:Measure X) (ν:Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (S:Set X) (T:Set Y)
    {s t:ℝ} (h:Bounds μ S s) (k:Bounds ν T t):Bounds (μ.prod ν) (S×ˢT) (s+t):=by
  obtain ⟨l,u,b,hl,hu,hb,all⟩:=h;obtain ⟨l',u',b',hl',hu',hb',other⟩:=k
  refine ⟨l*l',u*u',min b b',mul_pos hl hl',mul_pos hu hu',lt_min hb hb',?_⟩
  rintro ⟨x,y⟩ ⟨hx,hy⟩ r hr small
  have a:=all x hx r hr (small.trans (min_le_left ..));have v:=other y hy r hr (small.trans (min_le_right ..))
  rw [←ball_prod_same,measureReal_prod_prod,Real.rpow_add hr]
  constructor
  · calc
     _=(l*r^s)*(l'*r^t):=by ring
     _≤_:=mul_le_mul a.1 v.1 (mul_nonneg hl'.le (rpow_nonneg hr.le _)) measureReal_nonneg
  · calc
     _≤(u*r^s)*(u'*r^t):=mul_le_mul a.2 v.2 measureReal_nonneg (mul_nonneg hu.le (rpow_nonneg hr.le _))
     _=_:=by ring
/-- Transfer fixed-radius two-sided estimates through an injective Lipschitz map controlled from below on distances. The image can live in a higher-dimensional space. -/
theorem image (μ:Measure X) [IsFiniteMeasure μ] (S:Set X) {s:ℝ} (h:Bounds μ S s) (f:X→Y)
    {L H:ℝ≥0} (lf:LipschitzWith L f) (af:AntilipschitzWith H f):Bounds (μ.map f) (f '' S) s:=by
  obtain ⟨l,u,b,hl,hu,hb,all⟩:=h
  let A:ℝ:=(L:ℝ)+1
  let B:ℝ:=(H:ℝ)+1
  have ap:0<A:=by dsimp [A];positivity
  have bp:0<B:=by dsimp [B];positivity
  refine ⟨l/(A^s),u*B^s,min b (b/B),div_pos hl (rpow_pos_of_pos ap _),mul_pos hu (rpow_pos_of_pos bp _),lt_min hb (div_pos hb bp),?_⟩
  rintro _ ⟨x,hx,rfl⟩ r hr small
  have rA:r/A≤b:=by
    apply (div_le_iff₀ ap).mpr
    have ge:b≤b*A:=by dsimp [A];nlinarith [mul_nonneg hb.le L.coe_nonneg]
    exact (small.trans (min_le_left ..)).trans ge
  have rB:B*r≤b:=by rw [mul_comm];exact (le_div_iff₀ bp).mp (small.trans (min_le_right ..))
  have a:=all x hx (r/A) (div_pos hr ap) rA
  have v:=all x hx (B*r) (mul_pos bp hr) rB
  have left:ball x (r/A)⊆f ⁻¹' ball (f x) r:=by
    intro y hy;apply mem_ball.mpr
    have e:= (lt_div_iff₀ ap).mp (mem_ball.mp hy)
    have z:=lf.dist_le_mul y x
    dsimp [A] at e;nlinarith [dist_nonneg (x:=y) (y:=x)]
  have right:f ⁻¹' ball (f x) r⊆ball x (B*r):=by
    intro y hy;apply mem_ball.mpr
    have e:dist (f y) (f x)<r:=hy
    have z:=af.le_mul_dist y x
    dsimp [B];nlinarith [mul_nonneg H.coe_nonneg (sub_nonneg.mpr e.le)]
  have eq:(μ.map f).real (ball (f x) r)=μ.real (f ⁻¹' ball (f x) r):=by rw [Measure.real,Measure.map_apply lf.continuous.measurable measurableSet_ball];rfl
  rw [eq];constructor
  · have g:=a.1.trans (measureReal_mono left (measure_ne_top _ _))
    rw [Real.div_rpow hr.le ap.le] at g
    convert g using 1;ring
  · have g:=(measureReal_mono right (measure_ne_top _ _)).trans v.2
    rwa [Real.mul_rpow bp.le hr.le,←mul_assoc] at g
#print axioms image
#print axioms product
end ConditionalPowers.OriginalAhlforsTransfer
