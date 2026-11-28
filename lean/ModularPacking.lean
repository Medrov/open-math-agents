import ModularBorder
import PackedCertificates

/-! Turn simultaneous natural-number products into witnesses for the actual rows modulo p. -/
namespace Astra71524.ModularPacking
open BorderVector.PackedCertificates Order1025Packed.Packed

private theorem low_digit {x a k w d : ℕ} (hk : k < a) (hw : w ≤ d)
    (pad : x % 2^(d*a) = 0) : digit w d x k = 0 := by
  have le : d*k+w ≤ d*a := calc
    d*k+w ≤ d*(k+1) := by rw [Nat.mul_succ]; omega
    _ ≤ d*a := Nat.mul_le_mul_left d hk
  have h : 2^(d*k+w) ∣ x := (Nat.pow_dvd_pow 2 le).trans (Nat.dvd_of_mod_eq_zero pad)
  obtain ⟨z, rfl⟩ := h
  rw [digit, Nat.shiftRight_eq_div_pow, pow_add, Nat.mul_assoc,
    Nat.mul_div_cancel_left _ (by positivity), Nat.mul_mod_right]

private theorem dot_cut (l f : ℕ → ℕ) {n N : ℕ} (le : n ≤ N)
    (zero : ∀ j, n ≤ j → j < N → f j = 0) : dot l f N = dot l f n := by
  induction N, le using Nat.le_induction with
  | base => rfl
  | succ N hn ih => rw [dot, zero N hn (by omega), Nat.mul_zero, Nat.add_zero,
      ih (fun j hj hN => zero j hj (by omega))]

private theorem dot_field (p : ℕ) (l f : ℕ → ℕ) (n : ℕ) :
    (dot l f n : ZMod p) = ∑ j : Fin n, (l j.val : ZMod p)*(f j.val : ZMod p) := by
  induction n with
  | zero => simp [dot]
  | succ n ih => rw [dot, Nat.cast_add, Nat.cast_mul, ih, Fin.sum_univ_castSucc]; rfl

/-- Lane `m-base` represents a vector on columns `0,…,m`. The first row and
row `m+1` are the actual two borders. All intervening rows vanish in the field. -/
theorem from_table {base N w d p m : ℕ} {words data total : ℕ → ℕ}
    (lo : base ≤ m) (hi : m < N)
    (bits : ∀ i ≤ N, ∀ j < N, (words i).testBit j = decide (((2*i+1)^2+(2*j+2)^2).Prime))
    (packed : ∀ j < N, data j = word (2^d) (digit w d (data j)) (N-base))
    (room : N*2^w < 2^d) (width : w ≤ d)
    (totals : ∀ i ≤ N, total i = dot (bit (words i)) data N)
    (pad : ∀ j < N, data j % 2^(d*(j-base)) = 0)
    (shared : ∀ i, 1 ≤ i → i ≤ m → digit d d (total i) (m-base) % p = 0)
    (first : digit d d (total 0) (m-base) % p ≠ 0)
    (last : digit d d (total (m+1)) (m-base) % p ≠ 0) : ModularBorder.Witness p m := by
  let v (j : Fin (m+1)) : ZMod p := digit w d (data j.val) (m-base)
  have read (i : ℕ) (h : i ≤ N) : ModularBorder.rowSum p m (2*i+1) v =
      (digit d d (total i) (m-base) : ZMod p) := by
    rw [decode data packed room _ _ (totals i h) _ (by omega),
      dot_cut _ _ (show m+1 ≤ N by omega) (fun j hj hN => low_digit (by omega) width (pad j hN)),
      dot_field, ModularBorder.rowSum]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [bit, bits i h j.val (by omega)]
    by_cases e : ((2*i+1)^2+(2*j.val+2)^2).Prime <;> simp [CommonCofactors.entry, e]
  refine ⟨v, ?_, ?_, ?_⟩
  · intro i
    rw [show 2*i.val+3=2*(i.val+1)+1 by omega, read _ (by omega),
      ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
    exact shared _ (by omega) (by omega)
  · rw [show 1=2*0+1 by decide, read _ (by omega)]
    simpa only [Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero] using first
  · rw [show 2*m+3=2*(m+1)+1 by omega, read _ (by omega)]
    simpa only [Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero] using last

end Astra71524.ModularPacking
#print axioms Astra71524.ModularPacking.from_table
