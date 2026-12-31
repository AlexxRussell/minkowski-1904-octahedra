module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Implications of the geometric estimates for strict cells of octahedra.
Here n counts the other centres within distance six of the root,
k counts outside centres within distance strictly below eight of the group,
and e is the volume of the root cell minus 36. All cell bounds are hypotheses.
-/
@[expose] public section
namespace Octa.StrictTransfer
open Finset

noncomputable def floorX (n k e U : ℝ) : ℝ :=
  3932/100+n*U-1044/100*(n-8)-29/2*e-1017/100*k

theorem aggregate {n k e U X root inn ties outer δ weight credits : ℝ}
    (balance : root+inn-ties-outer ≤ X)
    (outside : outer ≤ 1017/100*k)
    (tied : ties ≤ weight/3+credits-n*U)
    (flux : credits ≤ inn+29/2*δ-weight/3)
    (coverage : δ ≤ e+72/100*(n-8))
    (central : 3932/100 ≤ root) :
    floorX n k e U ≤ X := by
  unfold floorX
  linarith

theorem transfer {ι : Type*} (s : Finset ι) (V d : ι → ℝ) {D e R : ℝ}
    (hD : 0 < D)
    (degree : ∀ i ∈ s, 0 < d i ∧ d i ≤ D)
    (floor : 2*(s.card : ℝ)+2*D-(D-1)*e+R ≤ e+∑ i ∈ s, (V i-36)) :
    38+R/D ≤ 36+e+∑ i ∈ s, max (V i-38) 0 / d i := by
  have point : ∀ i ∈ s, V i-38 ≤ max (V i-38) 0 / d i * D := by
    intro i hi
    obtain ⟨hd,hiD⟩ := degree i hi
    calc
      V i-38 ≤ max (V i-38) 0 := le_max_left _ _
      _ = max (V i-38) 0 / d i * d i := (div_mul_cancel₀ _ hd.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hiD (div_nonneg (le_max_right _ _) hd.le)
  have hs := Finset.sum_le_sum point
  rw [← Finset.sum_mul] at hs
  have split : (∑ i ∈ s, (V i-36)) = (∑ i ∈ s, (V i-38))+2*(s.card : ℝ) := by
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
    simp only [Finset.sum_const,nsmul_eq_mul]
    ring
  rw [split] at floor
  apply le_of_mul_le_mul_right _ hD
  rw [add_mul,div_mul_cancel₀ _ hD.ne']
  linarith only [floor,hs]

theorem eight {ι : Type*} (s : Finset ι) (V d : ι → ℝ) {k e : ℝ}
    (card : (s.card : ℝ) = 8) (hk : k ≤ 8) (he : 0 ≤ e)
    (degree : ∀ i ∈ s, 0 < d i ∧ d i ≤ (s.card : ℝ)+k)
    (flux : floorX 8 k e (11715/1000) ≤ e+∑ i ∈ s, (V i-36)) :
    38+(368/100+1017/100*(8-k))/16 ≤ 36+e+∑ i ∈ s, max (V i-38) 0 / d i := by
  apply transfer s V d (by norm_num)
  · intro i hi
    obtain ⟨h,h'⟩ := degree i hi
    exact ⟨h,by linarith⟩
  · unfold floorX at flux
    linarith

theorem nine_to_seventeen {ι : Type*} (s : Finset ι) (V d : ι → ℝ) {k e : ℝ}
    (h9 : 9 ≤ (s.card : ℝ)) (hk : (s.card : ℝ)+k ≤ 17) (hk0 : 0 ≤ k) (he : 0 ≤ e)
    (degree : ∀ i ∈ s, 0 < d i ∧ d i ≤ (s.card : ℝ)+k)
    (flux : floorX s.card k e (11645/1000+(9-(s.card : ℝ))*(64/100)/3)
      ≤ e+∑ i ∈ s, (V i-36)) :
    38+(13/40)/17 ≤ 36+e+∑ i ∈ s, max (V i-38) 0 / d i := by
  apply transfer s V d (by norm_num)
  · intro i hi
    obtain ⟨h,h'⟩ := degree i hi
    exact ⟨h,h'.trans hk⟩
  · unfold floorX at flux
    have h := mul_nonneg (sub_nonneg.mpr h9)
      (show 0 ≤ 9375/1000-(64/100)*(s.card : ℝ)/3 by linarith)
    linarith only [flux,h,hk,he]

end Octa.StrictTransfer
end
