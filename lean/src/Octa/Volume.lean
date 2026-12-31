module

public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# From disjoint assignments to cube density

The center set is arbitrary. Only the assignments must be disjoint.
All volume hypotheses use product Lebesgue measure, before conversion to real numbers.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Octa.Density

abbrev Point := Fin 3 → ℝ

/-- The product metric on this space is the sup metric. -/
def cube (R : ℝ) : Set Point := Metric.closedBall 0 R

theorem mem_cube {x : Point} {R : ℝ} : x ∈ cube R ↔ ∀ i, |x i| ≤ R := by
  simp only [cube, Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonempty,
    Real.norm_eq_abs]

theorem volumeReal_cube {R : ℝ} (hR : 0 ≤ R) :
    volume.real (cube R) = (2 * R) ^ 3 := by
  rw [measureReal_def, cube, Real.volume_pi_closedBall _ hR, Fintype.card_fin,
    ENNReal.toReal_ofReal (by positivity)]

/-- The bodies may overlap. No condition is imposed away from the center set. -/
structure Bodies (X : Set Point) (B : Point → Set Point) (b : ℝ) : Prop where
  nonneg : 0 ≤ b
  measurable : ∀ p ∈ X, MeasurableSet (B p)
  near : ∀ p ∈ X, B p ⊆ Metric.closedBall p b
  small : ∀ p ∈ X, volume (B p) ≤ 36

/-- Each center gets a measurable set in a fixed neighborhood. -/
structure Allocation (X : Set Point) (A : Point → Set Point) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  measurable : ∀ p ∈ X, MeasurableSet (A p)
  near : ∀ p ∈ X, A p ⊆ Metric.closedBall p a
  large : ∀ p ∈ X, 38 ≤ volume (A p)
  disjoint : X.PairwiseDisjoint A

/-- Centers whose bodies meet the observation cube, including boundary contacts. -/
def hits (X : Set Point) (B : Point → Set Point) (R : ℝ) : Set Point :=
  {p ∈ X | (cube R ∩ B p).Nonempty}

variable {X : Set Point} {B A : Point → Set Point} {b a R : ℝ}

/-- Sum the allocations of an arbitrary finite sample before assuming any local finiteness. -/
theorem Allocation.finset_bound (hA : Allocation X A a) {s : Finset Point}
    (hs : (s : Set Point) ⊆ X ∩ cube R) :
    (s.card : ℝ) * 38 ≤ volume.real (cube (R + a)) := by
  have hx : (s : Set Point) ⊆ X := hs.trans inter_subset_left
  have hsub : (⋃ p ∈ s, A p) ⊆ cube (R + a) := by
    refine iUnion₂_subset fun p hp => (hA.near p (hx hp)).trans ?_
    have hpR : dist p 0 ≤ R := (hs hp).2
    exact Metric.closedBall_subset_closedBall' ((add_le_add (le_refl a) hpR).trans_eq (add_comm a R))
  have h : (s.card : ℝ≥0∞) * 38 ≤ volume (cube (R + a)) := calc
    _ = ∑ _p ∈ s, (38 : ℝ≥0∞) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ s, volume (A p) := Finset.sum_le_sum fun p hp => hA.large p (hx hp)
    _ = volume (⋃ p ∈ s, A p) :=
      (measure_biUnion_finset (hA.disjoint.subset hx) fun p hp => hA.measurable p (hx hp)).symm
    _ ≤ _ := measure_mono hsub
  have hfin : volume (cube (R + a)) ≠ ∞ := measure_closedBall_lt_top.ne
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat] using ENNReal.toReal_mono hfin h

theorem Allocation.finite_centers (hA : Allocation X A a) (R : ℝ) : (X ∩ cube R).Finite := by
  by_contra hinf
  obtain ⟨n, hn⟩ := exists_nat_gt (volume.real (cube (R + a)) / 38)
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf n
  have h := hA.finset_bound hs
  rw [hcard] at h
  exact (not_lt_of_ge h) ((div_lt_iff₀ (by norm_num : (0 : ℝ) < 38)).mp hn)

theorem Allocation.countable_centers (hA : Allocation X A a) : X.Countable := by
  have h : (⋃ n : ℕ, X ∩ cube (n : ℝ)).Countable :=
    countable_iUnion fun n => (hA.finite_centers n).countable
  apply h.mono
  intro p hp
  obtain ⟨n, hn⟩ := exists_nat_gt (dist p 0)
  exact mem_iUnion.mpr ⟨n, hp, Metric.mem_closedBall.mpr hn.le⟩

theorem measurableSet_covered (hB : Bodies X B b) (hA : Allocation X A a) (R : ℝ) :
    MeasurableSet (cube R ∩ ⋃ p ∈ X, B p) :=
  measurableSet_closedBall.inter (MeasurableSet.biUnion hA.countable_centers hB.measurable)

theorem Bodies.hits_subset (hB : Bodies X B b) (R : ℝ) :
    hits X B R ⊆ X ∩ cube (R + b) := by
  rintro p ⟨hp, y, hy, hyp⟩
  refine ⟨hp, Metric.mem_closedBall.mpr ?_⟩
  rw [dist_comm]
  exact (dist_triangle_left 0 p y).trans
    (add_le_add (Metric.mem_closedBall.mp hy) (Metric.mem_closedBall.mp (hB.near p hp hyp)))

theorem finite_hits (hB : Bodies X B b) (hA : Allocation X A a) (R : ℝ) :
    (hits X B R).Finite :=
  (hA.finite_centers (R + b)).subset (hB.hits_subset R)

theorem count_hits_le (hB : Bodies X B b) (hA : Allocation X A a) (R : ℝ) :
    ((hits X B R).ncard : ℝ) * 38 ≤ volume.real (cube (R + b + a)) := by
  have hs := finite_hits hB hA R
  rw [ncard_eq_toFinset_card _ hs]
  apply hA.finset_bound
  rw [hs.coe_toFinset]
  exact hB.hits_subset R

/-- Bound the actual covered volume using subadditivity, without disjointness of bodies. -/
theorem covered_volume_le_count (hB : Bodies X B b) (hA : Allocation X A a) (R : ℝ) :
    volume.real (cube R ∩ ⋃ p ∈ X, B p) ≤ ((hits X B R).ncard : ℝ) * 36 := by
  have hs := finite_hits hB hA R
  have hsub : (cube R ∩ ⋃ p ∈ X, B p) ⊆ ⋃ p ∈ hs.toFinset, B p := by
    rintro y ⟨hy, hyB⟩
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.mp hyB
    exact mem_iUnion₂.mpr ⟨p, hs.mem_toFinset.mpr ⟨hp, y, hy, hyp⟩, hyp⟩
  have h : volume (cube R ∩ ⋃ p ∈ X, B p) ≤ (hs.toFinset.card : ℝ≥0∞) * 36 := calc
    _ ≤ volume (⋃ p ∈ hs.toFinset, B p) := measure_mono hsub
    _ ≤ ∑ p ∈ hs.toFinset, volume (B p) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ hs.toFinset, (36 : ℝ≥0∞) :=
      Finset.sum_le_sum fun p hp => hB.small p (hs.mem_toFinset.mp hp).1
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hfin : (hs.toFinset.card : ℝ≥0∞) * 36 ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofNat_ne_top
  rw [ncard_eq_toFinset_card _ hs]
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat] using ENNReal.toReal_mono hfin h

/-- The only loss is the fixed increase of half-width by the two radii. -/
theorem covered_volume_le (hB : Bodies X B b) (hA : Allocation X A a) (R : ℝ) :
    volume.real (cube R ∩ ⋃ p ∈ X, B p) ≤ (18 / 19) * volume.real (cube (R + b + a)) := by
  have hrate : (18 / 19 : ℝ) * 38 = 36 := by norm_num
  calc
    _ ≤ ((hits X B R).ncard : ℝ) * 36 := covered_volume_le_count hB hA R
    _ = (18 / 19) * (((hits X B R).ncard : ℝ) * 38) := by rw [mul_left_comm, hrate]
    _ ≤ _ := mul_le_mul_of_nonneg_left (count_hits_le hB hA R) (by norm_num)

theorem volume_fraction_le (hB : Bodies X B b) (hA : Allocation X A a) (hR : 0 < R) :
    volume.real (cube R ∩ ⋃ p ∈ X, B p) / volume.real (cube R) ≤
      (18 / 19) * (1 + (b + a) / R) ^ 3 := by
  have hpos : 0 < volume.real (cube R) := by rw [volumeReal_cube hR.le]; positivity
  have hw : (1 + (b + a) / R) * (2 * R) = 2 * (R + b + a) := by
    rw [mul_left_comm, add_mul, one_mul, div_mul_cancel₀ _ hR.ne', add_assoc]
  apply (div_le_iff₀ hpos).mpr
  refine (covered_volume_le hB hA R).trans_eq ?_
  rw [volumeReal_cube (add_nonneg (add_nonneg hR.le hB.nonneg) hA.nonneg),
    volumeReal_cube hR.le, mul_assoc, ← mul_pow, hw]

theorem tendsto_bound (c : ℝ) :
    Tendsto (fun R : ℝ => (18 / 19) * (1 + c / R) ^ 3) atTop (𝓝 (18 / 19 : ℝ)) := by
  have hz : Tendsto (fun R : ℝ => c / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa using (tendsto_const_nhds (x := (18 / 19 : ℝ))).mul
    (((tendsto_const_nhds (x := (1 : ℝ))).add hz).pow 3)

theorem eventually_volume_fraction_le (hB : Bodies X B b) (hA : Allocation X A a) :
    (fun R : ℝ => volume.real (cube R ∩ ⋃ p ∈ X, B p) / volume.real (cube R))
      ≤ᶠ[atTop] (fun R => (18 / 19) * (1 + (b + a) / R) ^ 3) :=
  (eventually_gt_atTop (0 : ℝ)).mono fun _ hR => volume_fraction_le hB hA hR

/-- The density bound without `limsup`: every larger constant is eventually an upper bound. -/
theorem eventually_volume_fraction_lt (hB : Bodies X B b) (hA : Allocation X A a) {c : ℝ}
    (hc : (18 : ℝ) / 19 < c) :
    ∀ᶠ R : ℝ in atTop,
      volume.real (cube R ∩ ⋃ p ∈ X, B p) / volume.real (cube R) < c := by
  filter_upwards [eventually_volume_fraction_le hB hA,
    (tendsto_bound (b + a)).eventually_lt_const hc] with R h h'
  exact h.trans_lt h'

/-- The fractions are eventually bounded above, so the real `limsup` below is not a default value. -/
theorem isBoundedUnder_volume_fraction (hB : Bodies X B b) (hA : Allocation X A a) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun R : ℝ => volume.real (cube R ∩ ⋃ p ∈ X, B p) / volume.real (cube R)) :=
  (tendsto_bound (b + a)).isBoundedUnder_le.mono_le (eventually_volume_fraction_le hB hA)

/-- Upper density in centered cubes, with the half-width ranging over the reals. -/
theorem limsup_volume_fraction_le (hB : Bodies X B b) (hA : Allocation X A a) :
    limsup (fun R : ℝ => volume.real (cube R ∩ ⋃ p ∈ X, B p) / volume.real (cube R))
      atTop ≤ (18 : ℝ) / 19 := by
  have hlim := tendsto_bound (b + a)
  refine (limsup_le_limsup (eventually_volume_fraction_le hB hA) ?_
    hlim.isBoundedUnder_le).trans_eq hlim.limsup_eq
  exact isCoboundedUnder_le_of_le atTop fun _ => div_nonneg measureReal_nonneg measureReal_nonneg

/-- The same bound written directly for the coordinate cube and its side length. -/
theorem limsup_coordinate_fraction_le (hB : Bodies X B b) (hA : Allocation X A a) :
    limsup (fun R : ℝ =>
      volume.real ({x : Point | ∀ i, -R ≤ x i ∧ x i ≤ R} ∩ ⋃ p ∈ X, B p) / (2 * R) ^ 3)
      atTop ≤ (18 : ℝ) / 19 := by
  refine le_trans (le_of_eq (limsup_congr ?_)) (limsup_volume_fraction_le hB hA)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  have heq : {x : Point | ∀ i, -R ≤ x i ∧ x i ≤ R} = cube R := by
    ext x
    change (∀ i, -R ≤ x i ∧ x i ≤ R) ↔ x ∈ cube R
    simp only [mem_cube, abs_le]
  rw [heq, volumeReal_cube hR]


end Octa.Density

end
