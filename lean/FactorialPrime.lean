import Mathlib.Data.Nat.Prime.Factorial

namespace Astra71524.FactorialPrime

/-- Between b and b², a prime factor of any composite divides b!. -/
theorem criterion {n b : ℕ} (hb : b < n) (pos : 1 ≤ b) (small : n ≤ b ^ 2) :
    n.Prime ↔ n.Coprime b.factorial := by
  constructor
  · exact fun h => h.coprime_factorial_of_lt hb
  · intro h
    by_contra hn
    have hm := (Nat.coprime_factorial_iff (show n ≠ 1 by omega)).mp h
    exact (Nat.not_lt_of_ge ((Nat.minFac_sq_le_self (by omega) hn).trans small))
      (Nat.pow_lt_pow_left hm (by decide : 2 ≠ 0))

def test (bound factorial : ℕ) (fallback : ℕ → Bool) (n : ℕ) : Bool :=
  if bound < n ∧ n ≤ bound ^ 2 then decide (n.Coprime factorial) else fallback n

theorem test_eq {bound factorial : ℕ} (pos : 1 ≤ bound) (value : factorial = bound.factorial)
    (fallback : ℕ → Bool) (correct : ∀ k, fallback k = decide k.Prime) (n : ℕ) :
    test bound factorial fallback n = decide n.Prime := by
  unfold test
  split
  · rename_i h
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, value]
    exact (criterion h.1 pos h.2).symm
  · exact correct n

end Astra71524.FactorialPrime
