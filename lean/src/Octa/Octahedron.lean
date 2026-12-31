module

public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! The finite packing question for the regular octahedron (Part 3).
All lifts of the chosen residues must be six apart in the taxicab metric. -/
@[expose] public section
namespace Octahedron
abbrev Grid := ℤ × ℤ × ℤ

def taxicab (u v : Grid) : ℤ :=
  |u.1 - v.1| + |u.2.1 - v.2.1| + |u.2.2 - v.2.2|

private theorem triangle (u v w : Grid) : taxicab u w ≤ taxicab u v + taxicab v w := by
  unfold taxicab
  linarith only [abs_sub_le u.1 v.1 w.1, abs_sub_le u.2.1 v.2.1 w.2.1,
    abs_sub_le u.2.2 v.2.2 w.2.2]

private theorem symmetry (u v : Grid) : taxicab u v = taxicab v u := by
  unfold taxicab
  rw [abs_sub_comm u.1, abs_sub_comm u.2.1, abs_sub_comm u.2.2]

private theorem shift (u v w : Grid) :
    taxicab (w + u - v) w = taxicab u v := by
  simp only [taxicab, Prod.fst_sub, Prod.fst_add, Prod.snd_sub, Prod.snd_add]
  rw [show w.1 + u.1 - v.1 - w.1 = u.1 - v.1 by abel,
      show w.2.1 + u.2.1 - v.2.1 - w.2.1 = u.2.1 - v.2.1 by abel,
      show w.2.2 + u.2.2 - v.2.2 - w.2.2 = u.2.2 - v.2.2 by abel]

private def e : Grid := (1,0,0)

/-- A double ball with slices of sizes 1, 5, 13, 13, 5, 1. -/
private def pts : List Grid :=
  [(-2,0,0),
   (-1,-1,0), (-1,0,-1), (-1,0,0), (-1,0,1), (-1,1,0),
   (0,-2,0), (0,-1,-1), (0,-1,0), (0,-1,1),
   (0,0,-2), (0,0,-1), (0,0,0), (0,0,1), (0,0,2),
   (0,1,-1), (0,1,0), (0,1,1), (0,2,0),
   (1,-2,0), (1,-1,-1), (1,-1,0), (1,-1,1),
   (1,0,-2), (1,0,-1), (1,0,0), (1,0,1), (1,0,2),
   (1,1,-1), (1,1,0), (1,1,1), (1,2,0),
   (2,-1,0), (2,0,-1), (2,0,0), (2,0,1), (2,1,0),
   (3,0,0)]

private def ball : Finset Grid := pts.toFinset

private theorem size : ball.card = 38 := by
  have h : pts.Nodup := by decide +kernel
  exact (List.toFinset_card_of_nodup h).trans rfl

private theorem near {p : Grid} (hp : p ∈ ball) :
    taxicab p 0 ≤ 2 ∨ taxicab p e ≤ 2 := by
  have h : pts.all (fun q => decide (taxicab q 0 ≤ 2 ∨ taxicab q e ≤ 2)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h p (List.mem_toFinset.mp hp))

private theorem diameter {u v : Grid} (hu : u ∈ ball) (hv : v ∈ ball) :
    taxicab u v ≤ 5 := by
  have h01 : taxicab 0 e = 1 := by decide +kernel
  rcases near hu with h|h <;> rcases near hv with k|k
  · linarith only [h,k,triangle u 0 v,symmetry 0 v]
  · linarith only [h,k,h01,triangle u 0 v,triangle 0 e v,symmetry e v]
  · linarith only [h,k,h01,triangle u e v,triangle e 0 v,symmetry 0 v,symmetry 0 e]
  · linarith only [h,k,triangle u e v,symmetry e v]

/-- Any surjective quotient map to a finite group, with arbitrary many chosen cosets. -/
theorem counting_bound {Q : Type*} [AddCommGroup Q] [Finite Q] (π : Grid →+ Q)
    (hsurj : Function.Surjective π) (S : Finset Q)
    (hsep : ∀ u v : Grid, π u ∈ S → π v ∈ S → u ≠ v → 6 ≤ taxicab u v) :
    38 * S.card ≤ Nat.card Q := by
  let pack : (↥ball × ↥S) → Q := fun t => t.2.val + π t.1.val
  have hi : Function.Injective pack := by
    rintro ⟨a,i⟩ ⟨b,j⟩ hij
    change i.val + π a.val = j.val + π b.val at hij
    obtain ⟨w, hw⟩ := hsurj i.val
    have hw' : π (w + a.val - b.val) = j.val := by
      rw [map_sub, map_add, hw, hij, add_sub_cancel_right]
    have he : w + a.val - b.val = w := by
      by_contra hne
      have h := hsep _ _ (hw'.symm ▸ j.property) (hw.symm ▸ i.property) hne
      rw [shift] at h
      linarith only [h, diameter a.property b.property]
    have he' : a.val = b.val := add_left_cancel (sub_eq_iff_eq_add.mp he)
    rw [he'] at hij
    exact Prod.ext (Subtype.ext he') (Subtype.ext (add_right_cancel hij))
  have h := Nat.card_le_card_of_injective pack hi
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := ↥S),
    Fintype.card_coe, Fintype.card_coe, size] at h
  exact h

/-- Volume I, Q14(3). The determinant is the index of the full-rank sublattice. -/
theorem no_smaller_period (Λ : AddSubgroup Grid) [Finite (Grid ⧸ Λ)]
    (S : Finset (Grid ⧸ Λ))
    (hsep : ∀ u v : Grid, QuotientAddGroup.mk' Λ u ∈ S → QuotientAddGroup.mk' Λ v ∈ S →
      u ≠ v → 6 ≤ taxicab u v) :
    ¬ Λ.index < 38 * S.card := by
  rw [AddSubgroup.index_eq_card]
  exact not_lt.mpr (counting_bound _ (QuotientAddGroup.mk'_surjective Λ) S hsep)

end Octahedron
end
