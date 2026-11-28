import SignedBlocks

/-! The two consecutive parity blocks differ by their boundary row. Expanding
both determinants along that row gives the same integer vector of cofactors. -/
namespace Astra71524.CommonCofactors

open Matrix

def entry (r c : ℕ) : ℤ := if (r^2+c^2).Prime then 1 else 0

def block (m shift : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j => entry (2*i.val+shift) (2*j.val+2)

def inside (m : ℕ) : Matrix (Fin m) (Fin (m+1)) ℤ :=
  fun i j => entry (2*i.val+3) (2*j.val+2)

def cofactor (m : ℕ) (j : Fin (m+1)) : ℤ :=
  (-1)^j.val * ((inside m).submatrix id j.succAbove).det

def score (m r : ℕ) : ℤ :=
  ∑ j : Fin (m+1), entry r (2*j.val+2) * cofactor m j

private def prepend (m r : ℕ) : Matrix (Fin (m+1)) (Fin (m+1)) ℤ :=
  Fin.cases (fun j => entry r (2*j.val+2)) (inside m)

private theorem det_prepend (m r : ℕ) : (prepend m r).det = score m r := by
  rw [det_succ_row_zero, score]
  apply Finset.sum_congr rfl
  intro j _
  change (-1 : ℤ)^j.val * entry r (2*j.val+2) * ((inside m).submatrix id j.succAbove).det =
    entry r (2*j.val+2) * ((-1)^j.val * ((inside m).submatrix id j.succAbove).det)
  ring

theorem common_zero (m : ℕ) (i : Fin m) : score m (2*i.val+3) = 0 := by
  rw [← det_prepend]
  exact det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm rfl

theorem last_cofactor (m : ℕ) : cofactor m (Fin.last m) = (-1)^m * (block m 3).det := by
  simp only [cofactor, Fin.val_last, Fin.succAbove_last]
  rfl

theorem even_det (m : ℕ) : (block (m+1) 1).det = score m 1 := by
  have eq : block (m+1) 1 = prepend m 1 := by
    ext i j
    refine Fin.cases ?_ (fun k => ?_) i
    · rfl
    · change entry (2*(k.val+1)+1) _ = entry (2*k.val+3) _
      rw [show 2*(k.val+1)+1 = 2*k.val+3 by omega]
  rw [eq, det_prepend]

theorem odd_det (m : ℕ) : (block (m+1) 3).det = (-1)^m * score m (2*m+3) := by
  rw [det_succ_row _ (Fin.last m), score, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fin.val_last, Fin.succAbove_last, pow_add]
  change (-1 : ℤ)^m * (-1)^j.val * entry (2*m+3) (2*j.val+2) *
    ((inside m).submatrix id j.succAbove).det = _
  unfold cofactor
  ring

/-- Two successive orders of the original sequence use the same cofactor vector. -/
theorem two_orders (m : ℕ) :
    (OeisA71524.a (2*(m+1)) ≠ 0 ∧ OeisA71524.a (2*(m+1)+1) ≠ 0) ↔
      score m 1 ≠ 0 ∧ score m (2*m+3) ≠ 0 := by
  obtain ⟨evenCase, oddCase⟩ := Signed.signed_blocks (m+1)
  change OeisA71524.a _ = (-1)^(m+1) * (block (m+1) 1).det^2 at evenCase
  change OeisA71524.a _ = (-1)^(m+1) * (block (m+1) 3).det^2 at oddCase
  rw [evenCase, oddCase, even_det, odd_det]
  simp

/-- Starting at a checked odd block, both infinite tails reduce to the two
boundary sums under the induction hypothesis that the preceding odd block is invertible. -/
theorem from_boundary_scores (M : ℕ) (start : (block M 3).det ≠ 0)
    (step : ∀ m ≥ M, (block m 3).det ≠ 0 → score m 1 ≠ 0 ∧ score m (2*m+3) ≠ 0) :
    ∀ m ≥ M, OeisA71524.a (2*(m+1)) ≠ 0 ∧ OeisA71524.a (2*(m+1)+1) ≠ 0 := by
  have odd (m : ℕ) (hm : M ≤ m) : (block m 3).det ≠ 0 := by
    induction m, hm using Nat.le_induction with
    | base => exact start
    | succ k hk ih =>
      rw [odd_det]
      exact mul_ne_zero (by simp) (step k hk ih).2
  exact fun m hm => (two_orders m).mpr (step m hm (odd m hm))

end Astra71524.CommonCofactors

#print axioms Astra71524.CommonCofactors.common_zero
#print axioms Astra71524.CommonCofactors.last_cofactor
#print axioms Astra71524.CommonCofactors.two_orders
#print axioms Astra71524.CommonCofactors.from_boundary_scores
