import PackedCertificates
import DyadicTransport

/-! Packed natural digits as exact integer witnesses at a dyadic precision. -/
namespace Astra71524.DyadicPacking
open BorderVector.PackedCertificates Order1025Packed.Packed

def exactB (e x : ℕ) : Bool :=
  (x % 2^e == 0) && (x % 2^(e+1) != 0)

theorem exactB_iff (e x : ℕ) : exactB e x = true ↔ DyadicTransport.ExactTwo e (x : ℤ) := by
  have casts (f : ℕ) : (2 : ℤ)^f ∣ (x : ℤ) ↔ 2^f ∣ x := by
    exact_mod_cast (Iff.rfl : 2^f ∣ x ↔ 2^f ∣ x)
  simp [exactB, DyadicTransport.ExactTwo, casts, Nat.dvd_iff_mod_eq_zero]

private theorem low_digit {x a k w d : ℕ} (hk : k < a) (hw : w ≤ d)
    (pad : x % 2^(d*a) = 0) : digit w d x k = 0 := by
  have le : d*k+w ≤ d*a := calc
    d*k+w ≤ d*(k+1) := by rw [Nat.mul_succ]; omega
    _ ≤ d*a := Nat.mul_le_mul_left d hk
  obtain ⟨z, rfl⟩ := (Nat.pow_dvd_pow 2 le).trans (Nat.dvd_of_mod_eq_zero pad)
  rw [digit, Nat.shiftRight_eq_div_pow, pow_add, Nat.mul_assoc,
    Nat.mul_div_cancel_left _ (by positivity), Nat.mul_mod_right]

private theorem dot_integer_prefix (l f : ℕ → ℕ) {n N : ℕ} (le : n ≤ N)
    (pad : ∀ j, n ≤ j → j < N → f j = 0) :
    (dot l f N : ℤ) = ∑ j : Fin n, (l j.val : ℤ) * (f j.val : ℤ) := by
  induction N, le using Nat.le_induction with
  | base =>
    clear pad
    induction n with
    | zero => simp [dot]
    | succ n ih => rw [dot, Nat.cast_add, Nat.cast_mul, ih, Fin.sum_univ_castSucc]; rfl
  | succ N le ih =>
    rw [dot, pad N le (by omega), Nat.mul_zero, Nat.add_zero]
    exact ih (fun j hj hN => pad j hj (by omega))

/-- A decoded sum is the full nonnegative integer row sum on the old columns and
the last column. The room and padding conditions rule out carries and extra columns. -/
theorem rowSum_digit {base N w d m : ℕ} {words data total : ℕ → ℕ}
    (lo : base ≤ m) (hi : m < N)
    (bits : ∀ i ≤ N, ∀ j < N, (words i).testBit j = decide (((2*i+1)^2+(2*j+2)^2).Prime))
    (packed : ∀ j < N, data j = word (2^d) (digit w d (data j)) (N-base))
    (room : N*2^w < 2^d) (width : w ≤ d)
    (totals : ∀ i ≤ N, total i = dot (bit (words i)) data N)
    (pad : ∀ j < N, data j % 2^(d*(j-base)) = 0)
    (i : ℕ) (row : i ≤ N) :
    BorderVector.rowSum m (2*i+1) (fun j => (digit w d (data j.val) (m-base) : ℤ)) =
      (digit d d (total i) (m-base) : ℤ) := by
  rw [decode data packed room _ _ (totals i row) _ (by omega),
    dot_integer_prefix _ _ (show m+1 ≤ N by omega)
      (fun j hj hN => low_digit (by omega) width (pad j hN)), BorderVector.rowSum]
  apply Finset.sum_congr rfl
  intro j _
  have primeBit : (bit (words i) j.val : ℤ) = CommonCofactors.entry (2*i+1) (2*j.val+2) := by
    rw [bit, bits i row j.val (by omega)]
    by_cases prime : ((2*i+1)^2+(2*j.val+2)^2).Prime <;> simp [CommonCofactors.entry, prime]
  rw [primeBit]

theorem from_table {base N w d k m e t b : ℕ} {words data total : ℕ → ℕ}
    (lo : base ≤ m) (hi : m < N)
    (bits : ∀ i ≤ N, ∀ j < N, (words i).testBit j = decide (((2*i+1)^2+(2*j+2)^2).Prime))
    (packed : ∀ j < N, data j = word (2^d) (digit w d (data j)) (N-base))
    (room : N*2^w < 2^d) (width : w ≤ d)
    (totals : ∀ i ≤ N, total i = dot (bit (words i)) data N)
    (pad : ∀ j < N, data j % 2^(d*(j-base)) = 0)
    (shared : ∀ i, 1 ≤ i → i ≤ m → digit d d (total i) (m-base) % (2^k) = 0)
    (lastOrder : exactB e (digit w d (data m) (m-base)) = true)
    (topOrder : exactB t (digit d d (total 0) (m-base)) = true)
    (botOrder : exactB b (digit d d (total (m+1)) (m-base)) = true) :
    DyadicTransport.Witness m k e t b := by
  have read := rowSum_digit lo hi bits packed room width totals pad
  refine ⟨fun j => (digit w d (data j.val) (m-base) : ℤ), ?_, (exactB_iff _ _).mp lastOrder, ?_, ?_⟩
  · intro i
    rw [show 2*i.val+3 = 2*(i.val+1)+1 by omega, read (i.val+1) (by omega)]
    exact_mod_cast Nat.dvd_of_mod_eq_zero (shared (i.val+1) (by omega) (by omega))
  · have top := read 0 (by omega)
    rw [Nat.mul_zero, Nat.zero_add] at top
    rw [top]
    exact (exactB_iff _ _).mp topOrder
  · rw [show 2*m+3 = 2*(m+1)+1 by omega, read (m+1) (by omega)]
    exact (exactB_iff _ _).mp botOrder

end Astra71524.DyadicPacking

#print axioms Astra71524.DyadicPacking.exactB_iff
#print axioms Astra71524.DyadicPacking.rowSum_digit
#print axioms Astra71524.DyadicPacking.from_table
