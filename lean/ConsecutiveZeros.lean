import CommonCofactors
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! Two consecutive zero determinants after a nonzero one force a third zero. -/
namespace Astra71524.ConsecutiveZeros

open Matrix CommonCofactors

private theorem even_zero (m : ℕ) :
    OeisA71524.a (2*m) = 0 ↔ (block m 1).det = 0 := by
  have h := (Signed.signed_blocks m).1
  change OeisA71524.a (2*m) = (-1)^m * (block m 1).det^2 at h
  rw [h]; simp

private theorem odd_zero (m : ℕ) :
    OeisA71524.a (2*m+1) = 0 ↔ (block m 3).det = 0 := by
  have h := (Signed.signed_blocks m).2
  change OeisA71524.a (2*m+1) = (-1)^m * (block m 3).det^2 at h
  rw [h]; simp

private theorem even_step (m : ℕ) (prev : (block m 3).det ≠ 0)
    (top : (block (m+1) 1).det = 0) (bottom : (block (m+1) 3).det = 0) :
    (block (m+2) 1).det = 0 := by
  have upper : score m 1 = 0 := (even_det m).symm.trans top
  have lower : score m (2*m+3) = 0 := by
    simpa only [odd_det, mul_eq_zero, pow_ne_zero _ (by decide : (-1:ℤ) ≠ 0),
      false_or] using bottom
  have row (i : Fin (m+2)) : score m (2*i.val+1) = 0 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact upper
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa only [Fin.val_succ, Fin.val_last, show 2*(m+1)+1 = 2*m+3 by omega] using lower
    · simpa only [Fin.val_succ, Fin.val_castSucc, show 2*(k.val+1)+1 = 2*k.val+3 by omega]
        using common_zero m k
  let v : Fin (m+2) → ℤ := Fin.snoc (cofactor m) 0
  have ker : (block (m+2) 1).mulVec v = 0 := by
    funext i
    change (∑ j, block (m+2) 1 i j * v j) = 0
    rw [Fin.sum_univ_castSucc]
    simpa only [v, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero, block, score,
      Fin.val_castSucc]
      using row i
  by_contra nz
  have h := congrFun (Matrix.eq_zero_of_mulVec_eq_zero nz ker) (Fin.last m).castSucc
  have w : cofactor m (Fin.last m) = 0 := by simpa [v] using h
  rw [last_cofactor] at w
  exact (mul_ne_zero (pow_ne_zero _ (by decide)) prev) w

private theorem shift_row (m : ℕ) (i : Fin m) (j : Fin (m+1)) :
    block (m+1) 1 i.succ j = block (m+1) 3 i.castSucc j := by
  change entry (2*(i.val+1)+1) _ = entry (2*i.val+3) _
  rw [show 2*(i.val+1)+1 = 2*i.val+3 by omega]

private theorem odd_step (m : ℕ) (prev : (block m 1).det ≠ 0)
    (bottom : (block m 3).det = 0) (top : (block (m+1) 1).det = 0) :
    (block (m+1) 3).det = 0 := by
  let A := block (m+1) 1
  let u := A.adjugate (Fin.last m)
  have zero_first : u 0 = 0 := by
    dsimp only [u]
    rw [adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last]
    have min_eq : A.submatrix (0 : Fin (m+1)).succAbove Fin.castSucc = block m 3 := by
      ext i j
      exact shift_row m i j.castSucc
    rw [min_eq, bottom, mul_zero]
  have nonzero_last : u (Fin.last m) ≠ 0 := by
    dsimp only [u]
    rw [adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last]
    exact mul_ne_zero (pow_ne_zero _ (by decide)) prev
  have cols (j : Fin (m+1)) : ∑ i, u i * A i j = 0 := by
    have eq := congrArg (fun M : Matrix (Fin (m+1)) (Fin (m+1)) ℤ => M (Fin.last m) j)
      (adjugate_mul A)
    change (A.adjugate * A) (Fin.last m) j = _ at eq
    have zero_det : A.det = 0 := top
    simpa only [Matrix.mul_apply, zero_det, zero_smul, Matrix.zero_apply] using eq
  let v : Fin (m+1) → ℤ := Fin.snoc (fun i : Fin m => u i.succ) 0
  have ker : vecMul v (block (m+1) 3) = 0 := by
    funext j
    have orig := cols j
    rw [Fin.sum_univ_succ, zero_first, zero_mul, zero_add] at orig
    change (∑ i, v i * block (m+1) 3 i j) = 0
    rw [Fin.sum_univ_castSucc]
    simpa only [v, Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero, A, shift_row] using orig
  by_contra nz
  have vanish := Matrix.eq_zero_of_vecMul_eq_zero nz ker
  have all_zero (i : Fin (m+1)) : u i = 0 := by
    refine Fin.cases zero_first (fun k => ?_) i
    simpa [v] using congrFun vanish k.castSucc
  exact nonzero_last (all_zero (Fin.last m))

/-- A run of zeros starting at order at least two cannot have length exactly two. -/
theorem third_zero (n : ℕ) (hn : 2 ≤ n) (before : OeisA71524.a (n-1) ≠ 0)
    (first : OeisA71524.a n = 0) (second : OeisA71524.a (n+1) = 0) :
    OeisA71524.a (n+2) = 0 := by
  rcases Nat.mod_two_eq_zero_or_one n with par | par
  · let m := n/2-1
    have form : n = 2*(m+1) := by dsimp [m]; omega
    have prev : (block m 3).det ≠ 0 := by
      rw [show n-1 = 2*m+1 by omega] at before
      exact fun h => before ((odd_zero m).mpr h)
    rw [form] at first second
    rw [show n+2 = 2*(m+2) by omega, even_zero]
    exact even_step m prev ((even_zero _).mp first) ((odd_zero _).mp second)
  · let m := n/2
    have form : n = 2*m+1 := by dsimp [m]; omega
    have prev : (block m 1).det ≠ 0 := by
      rw [show n-1 = 2*m by omega] at before
      exact fun h => before ((even_zero m).mpr h)
    rw [form] at first
    rw [show n+1 = 2*(m+1) by omega] at second
    rw [show n+2 = 2*(m+1)+1 by omega, odd_zero]
    exact odd_step m prev ((odd_zero _).mp first) ((even_zero _).mp second)

end Astra71524.ConsecutiveZeros

#print axioms Astra71524.ConsecutiveZeros.third_zero
