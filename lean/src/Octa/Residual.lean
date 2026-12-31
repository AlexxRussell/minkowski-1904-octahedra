module

public import Octa.StrictTransfer
import Mathlib.Tactic.Linarith

/-! Conditional estimates for the cases of 15 and 18 sites. -/
@[expose] public section
namespace Octa.StrictTransfer
open Finset

theorem fifteen {ι : Type*} (s : Finset ι) (V d : ι → ℝ) {S e : ℝ}
    (card : (s.card : ℝ) = 8) (he : e < 2) (hS : 0 ≤ S)
    (degree : ∀ i ∈ s, 0 < d i ∧ d i ≤ 14)
    (flux : 13304/100-(29/2)*e-(1017/100)*6+S ≤ e+∑ i ∈ s, (V i-36)) :
    38+1251/700 < 36+e+∑ i ∈ s, max (V i-38) 0 / d i := by
  have h : 38+(2802/100-3/2*e)/14 ≤ 36+e+∑ i ∈ s, max (V i-38) 0 / d i := by
    apply transfer s V d (by norm_num) degree
    linarith only [card,flux,hS]
  linarith only [h,he]

theorem eighteen {ι : Type*} (s : Finset ι) (V d : ι → ℝ) {S e D B H : ℝ}
    (card : (s.card : ℝ) = 8) (hD : 0 < D)
    (degree : ∀ i ∈ s, 0 < d i ∧ d i ≤ D)
    (narrow : 4151/100-29/2*e+S ≤ e+∑ i ∈ s, (V i-36))
    (wide : 5173/100-16*e-B/3+S+H ≤ e+∑ i ∈ s, (V i-36))
    (h : B ≤ 519/100+3*(S+H+(17-D)*(2-e)) ∨
        849/100 ≤ S+(17-D)*(2-e)+3/2*e) :
    38 ≤ 36+e+∑ i ∈ s, max (V i-38) 0 / d i := by
  have suff : 2*(s.card : ℝ)+2*D-(D-1)*e+0 ≤ e+∑ i ∈ s, (V i-36) := by
    rcases h with h | h
    · linarith only [wide,h,card]
    · linarith only [narrow,h,card]
  simpa using (transfer s V d hD degree suff)

theorem three_lines {B S H D e : ℝ}
    (hB : B ≤ 3*(19/16)^3) (hS : 0 ≤ S) (hH : 0 ≤ H)
    (hD : D ≤ 17) (he : e ≤ 2) :
    B ≤ 519/100+3*(S+H+(17-D)*(2-e)) := by
  linarith only [hB,hS,hH,mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr he)]

end Octa.StrictTransfer
end
