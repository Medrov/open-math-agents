import ModularBorder
import Mathlib.Data.Nat.Bitwise

/-! Verify a binary right inverse by adding word-sized rows with XOR. -/
namespace Astra71524.BinaryInverse
open Matrix ModularBorder CommonCofactors

def addRows (mask : ℕ) (data : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if mask.testBit n then addRows mask data n ^^^ data n else addRows mask data n

def fieldBit (word j : ℕ) : ZMod 2 := if word.testBit j then 1 else 0

theorem digit_sum (mask : ℕ) (data : ℕ → ℕ) (n j : ℕ) :
    fieldBit (addRows mask data n) j = ∑ l : Fin n, fieldBit mask l.val * fieldBit (data l.val) j := by
  induction n with
  | zero => simp [addRows, fieldBit]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change fieldBit (addRows mask data (n+1)) j = (∑ l : Fin n, fieldBit mask l.val * fieldBit (data l.val) j) + fieldBit mask n * fieldBit (data n) j
    rw [← ih, addRows]
    by_cases take : mask.testBit n
    · rw [if_pos take]
      simp only [fieldBit, take, if_true, one_mul, Nat.testBit_xor]
      cases (addRows mask data n).testBit j <;> cases (data n).testBit j <;> decide
    · simp [take, fieldBit]

/-- The seed can be a different size from the enclosing certified prime table. -/
theorem odd_seed {m : ℕ} (words inverse : ℕ → ℕ)
    (bits : ∀ i : Fin m, ∀ j : Fin m, (words (i.val+1)).testBit j.val =
      decide (((2*i.val+3)^2+(2*j.val+2)^2).Prime))
    (product : ∀ i : Fin m, addRows (words (i.val+1)) inverse m = 2^i.val) :
    Odd (block m 3).det := by
  let A := primeMatrix 2 m 3
  let U : Matrix (Fin m) (Fin m) (ZMod 2) := fun i j => fieldBit (inverse i.val) j.val
  have bit_eq (i l : Fin m) : A i l = fieldBit (words (i.val+1)) l.val := by
    change (entry (2*i.val+3) (2*l.val+2) : ZMod 2) = _
    rw [fieldBit, bits]
    by_cases h : ((2*i.val+3)^2+(2*l.val+2)^2).Prime <;> simp [entry, h]
  have right : A*U = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    change (∑ l : Fin m, A i l * fieldBit (inverse l.val) j.val) = _
    simp_rw [bit_eq]
    rw [← digit_sum, product, fieldBit, Nat.testBit_two_pow]
    by_cases h : i = j
    · subst j; simp
    · have diff : i.val ≠ j.val := fun z => h (Fin.ext z)
      simp [h, diff]
  have eq := congrArg Matrix.det right
  rw [det_mul, det_one] at eq
  have nz : A.det ≠ 0 := by intro z; rw [z, zero_mul] at eq; exact zero_ne_one eq
  change D 2 m 3 ≠ 0 at nz
  rw [D_eq_cast, ne_eq, ZMod.intCast_eq_zero_iff_even] at nz
  exact Int.not_even_iff_odd.mp nz

end Astra71524.BinaryInverse

#print axioms Astra71524.BinaryInverse.digit_sum
#print axioms Astra71524.BinaryInverse.odd_seed
