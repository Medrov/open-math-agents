import CommonCofactors
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Nat.Bitwise

/-! Two successive prime determinants from one integer vector on the common rows. -/
namespace Astra71524.BorderVector
open Matrix CommonCofactors

def rowSum (m r : ℕ) (v : Fin (m+1) → ℤ) : ℤ :=
  ∑ j, entry r (2*j.val+2) * v j

/-- The scale of the supplied vector can be arbitrary. This identity also holds
when the preceding odd block is singular. -/
theorem border_identity (m r : ℕ) (v : Fin (m+1) → ℤ)
    (zero : ∀ i : Fin m, rowSum m (2*i.val+3) v = 0) :
    score m r * v (Fin.last m) = cofactor m (Fin.last m) * rowSum m r v := by
  let A : Matrix (Fin (m+1)) (Fin (m+1)) ℤ :=
    Fin.cases (fun j => entry r (2*j.val+2)) (inside m)
  have image : A *ᵥ v = Pi.single 0 (rowSum m r v) := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [Pi.single_eq_same]; rfl
    · rw [Pi.single_eq_of_ne (Fin.succ_ne_zero k)]
      exact zero k
  have detA : A.det = score m r := by
    rw [det_succ_row_zero, score]
    apply Finset.sum_congr rfl
    intro j _
    change (-1 : ℤ)^j.val * entry r (2*j.val+2) * ((inside m).submatrix id j.succAbove).det =
      entry r (2*j.val+2) * ((-1)^j.val * ((inside m).submatrix id j.succAbove).det)
    ring
  have corner : A.adjugate (Fin.last m) 0 = cofactor m (Fin.last m) := by
    rw [adjugate_fin_succ_eq_det_submatrix]
    simp only [Fin.val_zero, zero_add, cofactor]
    rfl
  have h := congrArg (fun w => (A.adjugate *ᵥ w) (Fin.last m)) image
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply,
    smul_eq_mul, mulVec_single, detA] at h
  change score m r * v (Fin.last m) = A.adjugate (Fin.last m) 0 * rowSum m r v at h
  rwa [corner] at h

theorem next_pair (m : ℕ) (previous : OeisA71524.a (2*m+1) ≠ 0)
    (v : Fin (m+1) → ℤ) (zero : ∀ i : Fin m, rowSum m (2*i.val+3) v = 0)
    (first : rowSum m 1 v ≠ 0) (last : rowSum m (2*m+3) v ≠ 0) :
    OeisA71524.a (2*(m+1)) ≠ 0 ∧ OeisA71524.a (2*(m+1)+1) ≠ 0 := by
  have odd := (Signed.signed_blocks m).2
  change OeisA71524.a (2*m+1) = (-1)^m * (block m 3).det^2 at odd
  have hb : (block m 3).det ≠ 0 := by
    intro h
    exact previous (by simp [odd, h])
  have hc : cofactor m (Fin.last m) ≠ 0 := by
    rw [last_cofactor]; exact mul_ne_zero (by simp) hb
  have survives (r : ℕ) (hr : rowSum m r v ≠ 0) : score m r ≠ 0 := by
    intro h
    have eq := border_identity m r v zero
    rw [h, zero_mul] at eq
    exact mul_ne_zero hc hr eq.symm
  exact (two_orders m).mpr ⟨survives 1 first, survives _ last⟩

def primeWord (prime : ℕ → Bool) (r start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.bit (prime (r^2 + (2*start+2)^2)) (primeWord prime r (start+1) n)

theorem primeWord_bit (prime : ℕ → Bool) (r start n j : ℕ) (hj : j < n) :
    (primeWord prime r start n).testBit j = prime (r^2 + (2*(start+j)+2)^2) := by
  induction n generalizing start j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [primeWord]
    | succ j =>
      rw [primeWord, Nat.testBit_bit_succ, ih (start+1) j (by omega)]
      congr 3
      omega

end Astra71524.BorderVector

#print axioms Astra71524.BorderVector.border_identity
#print axioms Astra71524.BorderVector.next_pair
