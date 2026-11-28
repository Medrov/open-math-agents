import BorderVector
import Block1025Common

/-! Check many signed integer witnesses by packing their positive and negative parts. -/
namespace Astra71524.BorderVector.PackedCertificates
open Astra71524.Order1025Packed.Packed

def bit (b j : ℕ) : ℕ := if b.testBit j then 1 else 0
def digit (width stride a k : ℕ) := (a >>> (stride*k)) % 2^width

def force (n : ℕ) (f : ℕ → Bool) : Bool :=
  match n with
  | 0 => f 0
  | x+1 => f (x+1)

theorem force_eq (n : ℕ) (f : ℕ → Bool) : force n f = f n := by cases n <;> rfl

private theorem dot_congr (l f g : ℕ → ℕ) (n : ℕ) (same : ∀ j < n, f j = g j) :
    dot l f n = dot l g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [dot, dot, ih (fun j hj => same j (by omega)), same n (by omega)]

private theorem bound (b w stride : ℕ) (data : ℕ → ℕ) (k n : ℕ) :
    dot (bit b) (fun j => digit w stride (data j) k) n ≤ n*2^w := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot, Nat.succ_mul]
    apply Nat.add_le_add ih
    have small := (Nat.mod_lt ((data n) >>> (stride*k)) (by positivity : 0 < 2^w)).le
    by_cases h : b.testBit n <;> simp [bit, h, digit, small]

theorem decode {N L w d : ℕ} (data : ℕ → ℕ)
    (packed : ∀ j < N, data j = word (2^d) (digit w d (data j)) L)
    (room : N*2^w < 2^d) (b s : ℕ) (total : s = dot (bit b) data N)
    (k : ℕ) (hk : k < L) :
    digit d d s k = dot (bit b) (fun j => digit w d (data j) k) N := by
  have h := dot_congr (bit b) data (fun j => word (2^d) (digit w d (data j)) L) N packed
  rw [dot_word] at h
  rw [digit, Nat.shiftRight_eq_div_pow, Nat.pow_mul, total, h]
  exact digit_word (by positivity) hk _ (fun t _ => (bound b w d data t N).trans_lt room)

private theorem short (l f : ℕ → ℕ) {n N : ℕ} (le : n ≤ N)
    (zero : ∀ j, n ≤ j → j < N → f j = 0) : dot l f N = dot l f n := by
  induction N, le using Nat.le_induction with
  | base => rfl
  | succ N h ih => rw [dot, zero N h (by omega), Nat.mul_zero, Nat.add_zero,
      ih (fun j hj hN => zero j hj (by omega))]

private theorem dot_cast (l f : ℕ → ℕ) (n : ℕ) :
    (dot l f n : ℤ) = ∑ j : Fin n, (l j.val : ℤ)*(f j.val : ℤ) := by
  induction n with
  | zero => simp [dot]
  | succ n ih => rw [dot, Nat.cast_add, Nat.cast_mul, ih, Fin.sum_univ_castSucc]; rfl

/-- Each pair of lanes supplies one ordinary, signed vector on the required prefix. -/
theorem pair {N L w d : ℕ} {words data total : ℕ → ℕ}
    (bits : ∀ i ≤ N, ∀ j < N, (words i).testBit j = decide (((2*i+1)^2+(2*j+2)^2).Prime))
    (packed : ∀ j < N, data j = word (2^d) (digit w d (data j)) L)
    (room : N*2^w < 2^d) (totals : ∀ i ≤ N, total i = dot (bit (words i)) data N)
    (m p q : ℕ) (hm : m < N) (hp : p < L) (hq : q < L)
    (pad : ∀ j, m+1 ≤ j → j < N → digit w d (data j) p = 0 ∧ digit w d (data j) q = 0)
    (common : ∀ i < m, digit d d (total (i+1)) p = digit d d (total (i+1)) q)
    (first : digit d d (total 0) p ≠ digit d d (total 0) q)
    (last : digit d d (total (m+1)) p ≠ digit d d (total (m+1)) q)
    (previous : OeisA71524.a (2*m+1) ≠ 0) :
    OeisA71524.a (2*(m+1)) ≠ 0 ∧ OeisA71524.a (2*(m+1)+1) ≠ 0 := by
  let v (j : Fin (m+1)) : ℤ := (digit w d (data j.val) p : ℤ) - digit w d (data j.val) q
  have read (i : ℕ) (hi : i ≤ N) : rowSum m (2*i+1) v =
      (digit d d (total i) p : ℤ) - digit d d (total i) q := by
    rw [decode data packed room _ _ (totals i hi) p hp, decode data packed room _ _ (totals i hi) q hq,
        short _ _ (show m+1 ≤ N by omega) (fun j hj hN => (pad j hj hN).1),
        short _ _ (show m+1 ≤ N by omega) (fun j hj hN => (pad j hj hN).2),
        dot_cast, dot_cast, ← Finset.sum_sub_distrib, rowSum]
    apply Finset.sum_congr rfl
    intro j _
    have e : CommonCofactors.entry (2*i+1) (2*j.val+2) = (bit (words i) j.val : ℤ) := by
      rw [bit, bits i hi j.val (by omega)]
      by_cases h : ((2*i+1)^2+(2*j.val+2)^2).Prime <;> simp [CommonCofactors.entry, h]
    rw [e]; exact mul_sub ..
  apply next_pair m previous v
  · intro i
    rw [show 2*i.val+3 = 2*(i.val+1)+1 by omega, read (i.val+1) (by omega), common i.val i.isLt, sub_self]
  · rw [show 1 = 2*0+1 by decide, read 0 (by omega)]
    exact sub_ne_zero.mpr (by exact_mod_cast first)
  · rw [show 2*m+3 = 2*(m+1)+1 by omega, read (m+1) (by omega)]
    exact sub_ne_zero.mpr (by exact_mod_cast last)

end Astra71524.BorderVector.PackedCertificates
#print axioms Astra71524.BorderVector.PackedCertificates.pair
