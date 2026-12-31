module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Notation.Prod
public import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Monoid.Unbundled.MinMax
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith

/-! Section 1. The four linear forms, the open face test and row separation. -/

@[expose] public section

noncomputable section
namespace Octa.Face

abbrev Point := ℝ × ℝ × ℝ

def coord (p : Point) : Fin 3 → ℝ
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2

def sum (p : Point) : ℝ := p.1 + p.2.1 + p.2.2

def taxicab (p q : Point) : ℝ :=
  |p.1 - q.1| + |p.2.1 - q.2.1| + |p.2.2 - q.2.2|

def form (p : Point) (i : Fin 3) : ℝ := 2 * coord p i - sum p

private theorem three : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2
  | 0 => .inl rfl
  | 1 => .inr (.inl rfl)
  | 2 => .inr (.inr rfl)

private theorem abs_pair (a b : ℝ) : |a| + |b| = max |a + b| |a - b| := by
  refine le_antisymm ?_ (max_le (abs_add_le a b) (abs_sub a b))
  have hs := abs_le.mp (le_max_left |a + b| |a - b|)
  have hd := abs_le.mp (le_max_right |a + b| |a - b|)
  rcases abs_choice a with ha | ha <;> rcases abs_choice b with hb | hb <;>
    rw [ha, hb] <;> linarith only [hs, hd]

/-- Two applications of the two-variable identity give all eight signs. -/
theorem taxicab_eq_max (p q : Point) :
    taxicab p q =
      max (max |sum p - sum q| |form p 2 - form q 2|)
          (max |form p 1 - form q 1| |form p 0 - form q 0|) := by
  let a := p.1 - q.1
  let b := p.2.1 - q.2.1
  let c := p.2.2 - q.2.2
  have hs : sum p - sum q = a + b + c := by unfold sum a b c; linarith
  have h₀ : form p 0 - form q 0 = a - b - c := by
    change 2 * p.1 - sum p - (2 * q.1 - sum q) = _
    unfold sum a b c
    linarith only
  have h₁ : form p 1 - form q 1 = -(a - b + c) := by
    change 2 * p.2.1 - sum p - (2 * q.2.1 - sum q) = _
    unfold sum a b c
    linarith only
  have h₂ : form p 2 - form q 2 = -(a + b - c) := by
    change 2 * p.2.2 - sum p - (2 * q.2.2 - sum q) = _
    unfold sum a b c
    linarith only
  change |a| + |b| + |c| = _
  rw [hs, h₀, h₁, h₂, abs_neg, abs_neg, abs_pair a b, ← max_add_add_right,
    abs_pair (a + b) c, abs_pair (a - b) c]

theorem taxicab_le_iff (p q : Point) (r : ℝ) :
    taxicab p q ≤ r ↔ |sum p - sum q| ≤ r ∧ ∀ i, |form p i - form q i| ≤ r := by
  rw [taxicab_eq_max, max_le_iff, max_le_iff, max_le_iff]
  constructor
  · rintro ⟨⟨h, h₂⟩, h₁, h₀⟩
    refine ⟨h, fun i => ?_⟩
    rcases three i with rfl | rfl | rfl
    · exact h₀
    · exact h₁
    · exact h₂
  · rintro ⟨h, hf⟩
    exact ⟨⟨h, hf 2⟩, hf 1, hf 0⟩

theorem le_taxicab_iff (p q : Point) (r : ℝ) :
    r ≤ taxicab p q ↔ r ≤ |sum p - sum q| ∨ ∃ i, r ≤ |form p i - form q i| := by
  rw [taxicab_eq_max, le_max_iff, le_max_iff, le_max_iff]
  constructor
  · rintro ((hs | h₂) | (h₁ | h₀))
    · exact .inl hs
    · exact .inr ⟨2, h₂⟩
    · exact .inr ⟨1, h₁⟩
    · exact .inr ⟨0, h₀⟩
  · rintro (hs | ⟨i, hi⟩)
    · exact .inl (.inl hs)
    · rcases three i with rfl | rfl | rfl
      · exact .inr (.inr hi)
      · exact .inr (.inl hi)
      · exact .inl (.inr hi)

def Positive (p : Point) : Prop := ∀ i, 0 < coord p i

def u (b : Point) : ℝ := (3 - sum b) / 2

def x (b : Point) : Point := b + (u b, u b, u b)

def E (p : Point) : ℝ := (sum p - 6) / 2

def s (p : Point) (i : Fin 3) : ℝ := coord p i - E p

/-- Restrictions independent of the point being tested in the simplex. -/
structure Row (p : Point) : Prop where
  nonneg : 0 ≤ E p
  lt : E p < 3 / 2
  bounds : ∀ i, 0 < s p i ∧ s p i < 6
  total : s p 0 + s p 1 + s p 2 = 6 - E p

/-- Both slab bounds and the depth cutoff in (1) are closed, including ties. -/
def Cuts (b p : Point) : Prop :=
  E p ≤ u b ∧ ∀ i, s p i - 3 - u b ≤ coord b i ∧ coord b i ≤ s p i

variable {b p r : Point}

theorem sum_coord (p : Point) : sum p = coord p 0 + coord p 1 + coord p 2 := rfl

theorem u_bounds (hb : Positive b) (hb3 : sum b < 3) : 0 < u b ∧ u b < 3 / 2 := by
  unfold u
  constructor <;> linarith only [hb3, sum_coord b, hb 0, hb 1, hb 2]

theorem coord_lt (hb : Positive b) (i : Fin 3) : coord b i < 3 - 2 * u b := by
  unfold u
  rcases three i with rfl | rfl | rfl <;> linarith only [sum_coord b, hb 0, hb 1, hb 2]

theorem coord_x (b : Point) (i : Fin 3) : coord (x b) i = coord b i + u b := by
  rcases three i with rfl | rfl | rfl <;> rfl

theorem sum_x (b : Point) : sum (x b) = 3 + u b := by
  rw [sum_coord, coord_x, coord_x, coord_x]
  unfold u
  linarith only [sum_coord b]

theorem x_positive (hb : Positive b) (hb3 : sum b < 3) : Positive (x b) := by
  intro i
  rw [coord_x]
  exact add_pos (hb i) (u_bounds hb hb3).1

theorem Positive.taxicab_zero (hp : Positive p) : taxicab p 0 = sum p := by
  change |coord p 0 - 0| + |coord p 1 - 0| + |coord p 2 - 0| = _
  rw [sub_zero, sub_zero, sub_zero, abs_of_pos (hp 0), abs_of_pos (hp 1),
    abs_of_pos (hp 2), sum_coord]

theorem taxicab_x (hb : Positive b) (hb3 : sum b < 3) : taxicab (x b) 0 = 3 + u b :=
  (x_positive hb hb3).taxicab_zero.trans (sum_x b)

theorem taxicab_x_lt (hb : Positive b) (hb3 : sum b < 3) : taxicab (x b) 0 < 9 / 2 := by
  linarith only [taxicab_x hb hb3, (u_bounds hb hb3).2]

theorem form_x (b : Point) (i : Fin 3) :
    form (x b) i = 2 * coord b i + u b - 3 := by
  unfold form
  rw [coord_x, sum_x]
  linarith

theorem form_x_lt (hb : Positive b) (hb3 : sum b < 3) (i : Fin 3) :
    |form (x b) i| < 3 - u b := by
  rw [form_x, abs_lt]
  constructor <;> linarith only [hb i, coord_lt hb i, (u_bounds hb hb3).1]

theorem first_form (p : Point) : sum p = 6 + 2 * E p := by
  unfold E
  linarith

theorem form_eq (p : Point) (i : Fin 3) : form p i = 2 * s p i - 6 := by
  unfold form s
  linarith only [first_form p]

theorem sum_s (p : Point) : s p 0 + s p 1 + s p 2 = 6 - E p := by
  unfold s
  linarith only [sum_coord p, first_form p]

theorem Row.positive (hp : Row p) : Positive p := by
  intro i
  have h := (hp.bounds i).1
  unfold s at h
  linarith only [hp.nonneg, h]

theorem Row.form_lt (hp : Row p) (i : Fin 3) : |form p i| < 6 := by
  rw [form_eq, abs_lt]
  constructor <;> linarith only [hp.bounds i]

/-- Before using separation, the first form gives just a nonnegative sum and
the depth cutoff. The remaining three forms give the coordinate cuts. -/
theorem distance_test (hb : Positive b) (hb3 : sum b < 3) (p : Point) :
    taxicab (x b) p ≤ taxicab (x b) 0 ↔ 0 ≤ sum p ∧ Cuts b p := by
  rw [taxicab_x hb hb3, taxicab_le_iff, sum_x, abs_le]
  constructor
  · rintro ⟨hs, hf⟩
    refine ⟨by linarith only [hs], by linarith only [hs, first_form p], fun i => ?_⟩
    have hi := hf i
    rw [form_x, form_eq, abs_le] at hi
    constructor <;> linarith only [hi]
  · rintro ⟨hn, he, hc⟩
    refine ⟨?_, fun i => ?_⟩
    · constructor <;> linarith only [hn, he, first_form p]
    · rw [form_x, form_eq, abs_le]
      constructor <;> linarith only [hc i]

/-- The strict open-simplex inequalities keep all three other forms below six.
Thus separation from the origin must be witnessed by the first form. -/
theorem competitor_forms (hb : Positive b) (hb3 : sum b < 3)
    (hp : 6 ≤ taxicab p 0) (hw : taxicab (x b) p ≤ taxicab (x b) 0) :
    (6 ≤ sum p ∧ sum p ≤ 6 + 2 * u b) ∧ ∀ i, |form p i| < 6 := by
  obtain ⟨hn, he, hc⟩ := (distance_test hb hb3 p).mp hw
  have hf (i : Fin 3) : |form p i| < 6 := by
    rw [form_eq, abs_lt]
    constructor <;> linarith only [hc i, hb i, coord_lt hb i, (u_bounds hb hb3).1]
  refine ⟨⟨?_, by linarith only [he, first_form p]⟩, hf⟩
  rcases (le_taxicab_iff p 0 6).mp hp with hs | ⟨i, hi⟩
  · have hz : sum 0 = 0 := by simp [sum]
    rwa [hz, sub_zero, abs_of_nonneg hn] at hs
  · have hz : form 0 i = 0 := by
      rcases three i with rfl | rfl | rfl <;> simp [form, sum, coord]
    rw [hz, sub_zero] at hi
    exact ((hf i).not_ge hi).elim

/-- Exact test (1), for an arbitrary real competitor at distance at least six. -/
theorem face_iff (hb : Positive b) (hb3 : sum b < 3) (hp : 6 ≤ taxicab p 0) :
    taxicab (x b) p ≤ taxicab (x b) 0 ↔ Row p ∧ Cuts b p := by
  constructor
  · intro hw
    obtain ⟨hs, hf⟩ := competitor_forms hb hb3 hp hw
    refine ⟨⟨?_, ?_, ?_, sum_s p⟩, ((distance_test hb hb3 p).mp hw).2⟩
    · linarith only [hs, first_form p]
    · linarith only [hs, first_form p, (u_bounds hb hb3).2]
    · intro i
      have hi := hf i
      rw [form_eq, abs_lt] at hi
      constructor <;> linarith only [hi]
  · rintro ⟨hr, hc⟩
    exact (distance_test hb hb3 p).mpr ⟨by linarith only [hr.nonneg, first_form p], hc⟩

theorem competitor_positive (hb : Positive b) (hb3 : sum b < 3)
    (hp : 6 ≤ taxicab p 0) (hw : taxicab (x b) p ≤ taxicab (x b) 0) : Positive p :=
  ((face_iff hb hb3 hp).mp hw).1.positive

/-! A Boolean sign choice acts on the test point and the competitor together. -/

def flip (negative : Bool) (a : ℝ) : ℝ := if negative then -a else a

def reflect (σ : Fin 3 → Bool) (p : Point) : Point :=
  (flip (σ 0) p.1, flip (σ 1) p.2.1, flip (σ 2) p.2.2)

private theorem flip_sub (e : Bool) (a b : ℝ) : |flip e a - flip e b| = |a - b| := by
  cases e
  · rfl
  · change |(-a) - (-b)| = |a - b|
    rw [show (-a) - (-b) = -(a - b) by linarith only, abs_neg]

theorem reflect_involutive (σ : Fin 3 → Bool) (p : Point) : reflect σ (reflect σ p) = p := by
  have hf (e : Bool) (a : ℝ) : flip e (flip e a) = a := by cases e <;> simp [flip]
  simp [reflect, hf]

theorem reflect_zero (σ : Fin 3 → Bool) : reflect σ 0 = 0 := by
  simp [reflect, flip]

theorem taxicab_reflect (σ : Fin 3 → Bool) (p r : Point) :
    taxicab (reflect σ p) (reflect σ r) = taxicab p r := by
  simp only [taxicab, reflect, flip_sub]

theorem taxicab_reflect_zero (σ : Fin 3 → Bool) (p : Point) :
    taxicab (reflect σ p) 0 = taxicab p 0 := by
  simpa only [reflect_zero] using taxicab_reflect σ p 0

/-- Test a point in any signed face, expressing the row in reflected coordinates. -/
theorem signed_face_iff (σ : Fin 3 → Bool) (hb : Positive b) (hb3 : sum b < 3)
    (hp : 6 ≤ taxicab p 0) :
    taxicab (reflect σ (x b)) p ≤ taxicab (reflect σ (x b)) 0 ↔
      Row (reflect σ p) ∧ Cuts b (reflect σ p) := by
  have hw : taxicab (reflect σ (x b)) p = taxicab (x b) (reflect σ p) := by
    simpa only [reflect_involutive] using taxicab_reflect σ (x b) (reflect σ p)
  rw [hw, taxicab_reflect_zero]
  exact face_iff hb hb3 (by rw [taxicab_reflect_zero]; exact hp)

/-- A tie already forces the open orthant and identifies the only form reaching six. -/
theorem signed_competitor_forms (σ : Fin 3 → Bool) (hb : Positive b) (hb3 : sum b < 3)
    (hp : 6 ≤ taxicab p 0)
    (hw : taxicab (reflect σ (x b)) p ≤ taxicab (reflect σ (x b)) 0) :
    Positive (reflect σ p) ∧ taxicab p 0 = sum (reflect σ p) ∧
    (6 ≤ sum (reflect σ p) ∧ sum (reflect σ p) ≤ 6 + 2 * u b) ∧
    ∀ i, |form (reflect σ p) i| < 6 := by
  obtain ⟨hr, he, _⟩ := (signed_face_iff σ hb hb3 hp).mp hw
  have hn := (taxicab_reflect_zero σ p).symm.trans hr.positive.taxicab_zero
  exact ⟨hr.positive, hn, ⟨hp.trans_eq hn, by linarith only [he, first_form (reflect σ p)]⟩,
    hr.form_lt⟩

/-! Pair constraints. Each row may come from a different simplex point. -/

theorem first_gap (hp : Row p) (hr : Row r) : |sum p - sum r| < 3 := by
  rw [abs_lt]
  constructor <;> linarith only [first_form p, first_form r, hp.nonneg, hp.lt, hr.nonneg, hr.lt]

/-- The necessary sup-norm gap is also sufficient for separation on this face. -/
theorem separation_iff (hp : Row p) (hr : Row r) :
    6 ≤ taxicab p r ↔ ∃ i, 3 ≤ |s p i - s r i| := by
  have hs : |sum p - sum r| < 6 := by linarith only [first_gap hp hr]
  rw [le_taxicab_iff, or_iff_right hs.not_ge]
  apply exists_congr
  intro i
  rw [form_eq, form_eq, le_abs, le_abs]
  apply or_congr <;> constructor <;> intro h <;> linarith only [h]

theorem signed_separation_iff (σ : Fin 3 → Bool) (hp : Row (reflect σ p))
    (hr : Row (reflect σ r)) :
    6 ≤ taxicab p r ↔ ∃ i, 3 ≤ |s (reflect σ p) i - s (reflect σ r) i| := by
  simpa only [taxicab_reflect] using separation_iff hp hr

/-- The two competitors may tie or win at different points of the same signed face. -/
theorem signed_competitors_separation_iff (σ : Fin 3 → Bool) {c : Point}
    (hb : Positive b) (hb3 : sum b < 3) (hc : Positive c) (hc3 : sum c < 3)
    (hp : 6 ≤ taxicab p 0) (hr : 6 ≤ taxicab r 0)
    (hbp : taxicab (reflect σ (x b)) p ≤ taxicab (reflect σ (x b)) 0)
    (hcr : taxicab (reflect σ (x c)) r ≤ taxicab (reflect σ (x c)) 0) :
    6 ≤ taxicab p r ↔ ∃ i, 3 ≤ |s (reflect σ p) i - s (reflect σ r) i| :=
  signed_separation_iff σ ((signed_face_iff σ hb hb3 hp).mp hbp).1
    ((signed_face_iff σ hc hc3 hr).mp hcr).1

def Primary (p : Point) : Prop := ∀ i, s p i ≤ 3

def Long (p : Point) (i : Fin 3) : Prop := 3 < s p i

def d (p : Point) (i : Fin 3) : ℝ := 3 - s p i

def S (p : Point) (i : Fin 3) : ℝ := s p i - 3

def q (p : Point) (i j : Fin 3) : ℝ := if j = i then E p else s p j

def h (p : Point) (i : Fin 3) : ℝ := 3 - S p i

variable {i j : Fin 3}

theorem d_sum (p : Point) : d p 0 + d p 1 + d p 2 = 3 + E p := by
  unfold d
  linarith only [sum_s p]

theorem h_sum (p : Point) (i : Fin 3) :
    h p i = q p i 0 + q p i 1 + q p i 2 := by
  unfold h S
  rcases three i with rfl | rfl | rfl
  · change _ = E p + s p 1 + s p 2
    linarith only [sum_s p]
  · change _ = s p 0 + E p + s p 2
    linarith only [sum_s p]
  · change _ = s p 0 + s p 1 + E p
    linarith only [sum_s p]

theorem Row.short (hp : Row p) (hl : Long p i) (hne : j ≠ i) :
    0 < s p j ∧ s p j < 3 := by
  refine ⟨(hp.bounds j).1, ?_⟩
  have hpair : s p i + s p j < 6 := by
    rcases three i with rfl | rfl | rfl <;> rcases three j with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim
            | linarith only [hp.nonneg, hp.total, (hp.bounds 0).1, (hp.bounds 1).1, (hp.bounds 2).1]
  unfold Long at hl
  linarith only [hpair, hl]

theorem Row.long_index_unique (hp : Row p) (hi : Long p i) (hj : Long p j) : i = j := by
  by_contra hne
  exact (hp.short hj hne).2.not_ge (le_of_lt hi)

theorem Row.classify (hp : Row p) :
    Primary p ∨ ∃ i, Long p i ∧ ∀ j, j ≠ i → 0 < s p j ∧ s p j < 3 := by
  by_cases hpr : Primary p
  · exact .inl hpr
  · unfold Primary at hpr
    obtain ⟨i, hi⟩ := not_forall.mp hpr
    exact .inr ⟨i, lt_of_not_ge hi, fun _ hne => hp.short (lt_of_not_ge hi) hne⟩

/-- Any separating coordinate points from a smaller entry to a long entry. -/
theorem directed_separation_iff (hp : Row p) (hr : Row r) :
    6 ≤ taxicab p r ↔
      (∃ i, Long p i ∧ h p i + s r i ≤ 3) ∨ (∃ j, Long r j ∧ h r j + s p j ≤ 3) := by
  rw [separation_iff hp hr]
  unfold Long h S
  constructor
  · rintro ⟨k, hk⟩
    rcases le_abs.mp hk with hw | hw
    · exact .inl ⟨k, by linarith only [hw, (hr.bounds k).1], by linarith only [hw]⟩
    · exact .inr ⟨k, by linarith only [hw, (hp.bounds k).1], by linarith only [hw]⟩
  · rintro (⟨k, _, hk⟩ | ⟨k, _, hk⟩)
    · exact ⟨k, le_abs.mpr (.inl (by linarith only [hk]))⟩
    · exact ⟨k, le_abs.mpr (.inr (by linarith only [hk]))⟩

theorem primary_unique (hp : Row p) (hr : Row r) (ha : Primary p) (hb : Primary r)
    (hsep : p ≠ r → 6 ≤ taxicab p r) : p = r := by
  by_contra hne
  rcases (directed_separation_iff hp hr).mp (hsep hne) with ⟨k, hk, _⟩ | ⟨k, hk, _⟩
  · exact (ha k).not_gt hk
  · exact (hb k).not_gt hk

theorem long_unique (hp : Row p) (hr : Row r) (ha : Long p i) (hb : Long r i)
    (hsep : p ≠ r → 6 ≤ taxicab p r) : p = r := by
  by_contra hne
  unfold Long at ha hb
  rcases (directed_separation_iff hp hr).mp (hsep hne) with ⟨k, hk, hc⟩ | ⟨k, hk, hc⟩
  · rw [hp.long_index_unique hk ha] at hc
    unfold h S at hc
    linarith only [hc, hb, (hp.bounds i).2]
  · rw [hr.long_index_unique hk hb] at hc
    unfold h S at hc
    linarith only [hc, ha, (hr.bounds i).2]

/-- First constraint of (2). The primary is p, the long row is r. -/
theorem primary_long_iff (hp : Row p) (hr : Row r) (ha : Primary p) (hb : Long r i) :
    6 ≤ taxicab p r ↔ h r i ≤ d p i := by
  rw [directed_separation_iff hp hr]
  unfold d
  constructor
  · rintro (⟨k, hk, _⟩ | ⟨k, hk, hc⟩)
    · exact ((ha k).not_gt hk).elim
    · rw [hr.long_index_unique hk hb] at hc
      linarith only [hc]
  · exact fun hc => .inr ⟨i, hb, by linarith only [hc]⟩

/-- Second constraint of (2). The row indices are distinct. -/
theorem long_long_iff (hp : Row p) (hr : Row r) (ha : Long p i) (hb : Long r j)
    (hne : i ≠ j) :
    6 ≤ taxicab p r ↔ h p i + q r j i ≤ 3 ∨ h r j + q p i j ≤ 3 := by
  rw [directed_separation_iff hp hr]
  simp only [q, ite_eq_right hne, ite_eq_right (Ne.symm hne)]
  constructor
  · rintro (⟨k, hk, hc⟩ | ⟨k, hk, hc⟩)
    · rw [hp.long_index_unique hk ha] at hc
      exact .inl hc
    · rw [hr.long_index_unique hk hb] at hc
      exact .inr hc
  · rintro (hc | hc)
    · exact .inl ⟨i, ha, hc⟩
    · exact .inr ⟨j, hb, hc⟩

/-- On any signed face, label a primary by `none` and a long row by its index.
Separation makes these labels injective, with no finiteness hypothesis on the centers. -/
theorem signed_rows_bound (σ : Fin 3 → Bool) (X : Set Point)
    (rows : ∀ p ∈ X, Row (reflect σ p))
    (sep : ∀ p ∈ X, ∀ r ∈ X, p ≠ r → 6 ≤ taxicab p r) :
    X.Finite ∧ X.ncard ≤ 4 := by
  let kind (v : Point) : Option (Fin 3) → Prop
    | none => Primary v
    | some k => Long v k
  have labels (a : X) : ∃ k, kind (reflect σ a.val) k := by
    rcases (rows a.val a.property).classify with ha | ⟨k, hk, _⟩
    · exact ⟨none, ha⟩
    · exact ⟨some k, hk⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice labels
  have inj : Function.Injective f := by
    intro a b hab
    have ha := hf a
    have hb := hf b
    rw [hab] at ha
    have hs : reflect σ a.val ≠ reflect σ b.val →
        6 ≤ taxicab (reflect σ a.val) (reflect σ b.val) := by
      intro hne
      rw [taxicab_reflect]
      exact sep _ a.property _ b.property (fun he => hne (congrArg (reflect σ) he))
    apply Subtype.ext
    apply (show Function.Involutive (reflect σ) from reflect_involutive σ).injective
    generalize f b = k at ha hb
    cases k with
    | none => exact primary_unique (rows _ a.property) (rows _ b.property) ha hb hs
    | some i => exact long_unique (i := i) (rows _ a.property) (rows _ b.property) ha hb hs
  refine ⟨Finite.of_injective f inj, ?_⟩
  have bound := Nat.card_le_card_of_injective f inj
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] at bound
  exact bound


end Octa.Face
end
