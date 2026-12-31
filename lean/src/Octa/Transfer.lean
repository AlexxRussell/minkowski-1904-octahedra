module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Algebraic implications of the assigned-volume estimates for octahedra.
The geometric inequalities remain hypotheses.
-/
@[expose] public section
namespace Octa.Transfer
open Finset

theorem combine_charges {d k e X I C L a : ℝ}
    (flux : I + C - L ≤ X) (root : 393 / 10 ≤ I)
    (outer : L ≤ 117 / 10 * k) (neighbours : 4 * d + 11 * a ≤ C)
    (coverage : 144 / 25 - e ≤ a) :
    5133 / 50 + 4*d - 11*e - 117/10*k ≤ X := by
  linarith

theorem up_to_seven {d k e : ℝ} (hd : 6 ≤ d)
    (hk : k ≤ 7) (he : 0 ≤ e) (he' : e ≤ 2) :
    169 / 25 ≤ 5133 / 50 - 137 / 10 * k + (d + k - 12)*e := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hd) he
  have h₂ := mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ (137 : ℝ) / 10 - e by linarith)
  nlinarith only [h₁, h₂, he]

theorem local_transfer {ι : Type*} (s : Finset ι) (V degree : ι → ℝ)
    {k e : ℝ} (hk : 0 ≤ k)
    (hcount : 6 ≤ (s.card : ℝ))
    (degrees : ∀ i ∈ s, 0 < degree i ∧ degree i ≤ (s.card : ℝ) + k)
    (flux : 5133 / 50 + 4 * (s.card : ℝ) - 11 * e - 117 / 10 * k ≤
        e + ∑ i ∈ s, (V i - 36))
    (test : 0 ≤ 5133 / 50 - 137 / 10 * k + ((s.card : ℝ) + k - 12)*e) :
    38 ≤ 36 + e + ∑ i ∈ s, max (V i - 38) 0 / degree i := by
  have hD : 0 < (s.card : ℝ) + k := by linarith
  have individual : ∀ i ∈ s,
      V i - 38 ≤ max (V i - 38) 0 / degree i * ((s.card : ℝ) + k) := by
    intro i hi
    obtain ⟨hpos, hle⟩ := degrees i hi
    have hh : 0 ≤ max (V i - 38) 0 / degree i :=
      div_nonneg (le_max_right _ _) hpos.le
    calc
      V i - 38 ≤ max (V i - 38) 0 := le_max_left _ _
      _ = max (V i - 38) 0 / degree i * degree i :=
        (div_mul_cancel₀ _ hpos.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hle hh
  have hl := Finset.sum_le_sum individual
  rw [← Finset.sum_mul] at hl
  have split : (∑ i ∈ s, (V i - 36)) =
      (∑ i ∈ s, (V i - 38)) + 2 * (s.card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [split] at flux
  apply le_of_mul_le_mul_right _ hD
  nlinarith only [test, hl, flux]

theorem periodic_balance {ι : Type*} (s : Finset ι) (V : ι → ℝ)
    (pay : ι → ι → ℝ)
    (incoming : ∀ i ∈ s, max (38 - V i) 0 ≤ ∑ j ∈ s, pay j i)
    (outgoing : ∀ j ∈ s, (∑ i ∈ s, pay j i) ≤ max (V j - 38) 0) :
    38 * (s.card : ℝ) ≤ ∑ i ∈ s, V i := by
  have h := Finset.sum_le_sum incoming
  rw [Finset.sum_comm] at h
  have h' := h.trans (Finset.sum_le_sum outgoing)
  have identity : (∑ i ∈ s, (max (38 - V i) 0 - max (V i - 38) 0)) =
      ∑ i ∈ s, (38 - V i) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    rcases le_total (V i) 38 with hle | hle
    · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle), sub_zero]
    · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]
      ring
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at identity
  linarith only [identity, h']

end Octa.Transfer
end
