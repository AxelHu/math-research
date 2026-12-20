import ConditionalPowers.OriginalDustWords
import ConditionalPowers.OriginalDustAlignment
import Mathlib.Data.Int.Interval
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic
noncomputable section
open Set Function Filter Topology Metric
namespace ConditionalPowers.OriginalDustLattice
open OriginalDustWords OriginalDustAlignment
def window (t:ℝ) (n:ℕ) (a c:ℝ):Finset (Word n):=Finset.univ.filter (fun w=>|score t w-a|≤c)
def Burst (t:ℝ) (n M:ℕ):Prop:=∀ a:ℝ,(window t n a 2).card≤M
theorem close {m:ℕ} {l:ℤ} (n:ℕ):
    let q:ℤ:=4*m+2
    let p:ℤ:=4*l+1
    ∀ a:ℝ,(window ((p:ℝ)/q) n a 3).card≤(6*q+3).toNat:=by
  classical
  intro q p a
  let g:=column q p (n:=n)
  let h:ℤ:=⌊(q:ℝ)*a⌋
  have zq:0<(q:ℝ):=by dsimp [q];positivity
  have eq (w:Word n):(g w:ℝ)=(q:ℝ)*score ((p:ℝ)/q) w:=by
    dsimp [g,column,score];push_cast;field_simp
  let I:=Finset.Icc (h-3*q-1) (h+3*q+1)
  have maps:Set.MapsTo g (window ((p:ℝ)/q) n a 3) I:=by
    intro w hw
    have d:|score ((p:ℝ)/q) w-a|≤3:=(Finset.mem_filter.mp hw).2
    have b:=abs_le.mp d;have lo:(h:ℝ)≤q*a:=Int.floor_le _;have hi:(q:ℝ)*a<h+1:=Int.lt_floor_add_one _
    have small:((h-3*q-1:ℤ):ℝ)≤(g w:ℝ):=by rw [eq];push_cast;nlinarith [mul_le_mul_of_nonneg_left b.1 zq.le]
    have large:(g w:ℝ)≤((h+3*q+1:ℤ):ℝ):=by rw [eq];push_cast;nlinarith [mul_le_mul_of_nonneg_left b.2 zq.le]
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast small,by exact_mod_cast large⟩
  have bound:=Finset.card_le_card_of_injOn g maps (OriginalDustWords.good (m:ℤ) l n).injOn
  simpa only [I,Int.card_Icc,show h+3*q+1+1-(h-3*q-1)=6*q+3 by ring] using bound
theorem robust (n:ℕ) (t:ℝ) {M:ℕ} (h:∀ a:ℝ,(window t n a 3).card≤M):
    ∀ᶠ s in 𝓝 t,Burst s n M:=by
  classical
  have near:∀ᶠ s in 𝓝 t,∀ w:Word n,|score s w-score t w|<1:=by
    apply Filter.eventually_all.mpr;intro w
    have con:Continuous fun s=>|score s w-score t w|:=by unfold score;fun_prop
    apply con.continuousAt.eventually_lt continuousAt_const
    simp
  filter_upwards [near] with s hs
  intro a;apply (Finset.card_le_card ?_).trans (h a)
  intro w hw;apply Finset.mem_filter.mpr
  have old:|score s w-a|≤2:=(Finset.mem_filter.mp hw).2
  refine ⟨Finset.mem_univ _,?_⟩
  exact (abs_sub_le _ (score s w) _).trans (by rw [abs_sub_comm (score t w)];linarith [hs w])
/-- A single long block with a uniform multiplicity much smaller than the total number of words exists in a neighborhood of every good rational slope. These neighborhoods are dense for every prescribed entropy loss. -/
theorem abundant (H:ℕ):Dense (interior {s:ℝ|∃ (n M:ℕ),0<n ∧ 0<M ∧ M^H≤4^n ∧ Burst s n M}):=by
  rw [Metric.dense_iff];intro t ε pos
  obtain ⟨m,l,small⟩:=OriginalDustWords.dense t pos
  let q:ℤ:=4*m+2
  let p:ℤ:=4*l+1
  let M:ℕ:=(6*q+3).toNat
  have mp:0<M:=by dsimp [M,q];omega
  obtain ⟨n,nn⟩:=pow_unbounded_of_one_lt (M^H+1) (by norm_num : 1<(4:ℕ))
  have nz:0<n:=by cases n with
    | zero=>simp at nn
    | succ _=>omega
  refine ⟨(p:ℝ)/q,?_,?_⟩
  · rw [mem_ball,Real.dist_eq];simpa [q,p] using small
  · apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [robust n ((p:ℝ)/q) (close (m:=m) (l:=l) n)] with s hs
    exact ⟨n,M,nz,mp,by omega,hs⟩
#print axioms abundant
end ConditionalPowers.OriginalDustLattice
