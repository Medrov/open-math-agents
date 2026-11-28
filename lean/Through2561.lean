import Through2305
import Dyadic1152Seed
import Dyadic1280Data
import FixedPrecision

/-! Exact binary valuations for both signed blocks and the original sequence on the new interval. -/
namespace Astra71524.Order2561
open CommonCofactors DyadicTransport Dyadic1280Data

theorem block_orders :
    (∀ m, 1152 ≤ m → m ≤ 1280 → ExactTwo (oddOrder m) (block m 3).det) ∧
    (∀ m, 1152 < m → m ≤ 1280 → ExactTwo (evenOrder m) (block m 1).det) := by
  apply prefix_orders 1152 1280 oddOrder evenOrder _ steps
  have start : oddOrder 1152 = 0 := by decide +kernel
  rw [start, ExactTwo]
  simp only [pow_zero, one_dvd, zero_add, pow_one, true_and]
  exact fun d => (Int.not_even_iff_odd.mpr Dyadic1152Seed.seed) (even_iff_two_dvd.mpr d)

theorem orders (m : ℕ) (lo : 1152 < m) (hi : m ≤ 1280) :
    ExactTwo (2*evenOrder m) (OeisA71524.a (2*m)) ∧
    ExactTwo (2*oddOrder m) (OeisA71524.a (2*m+1)) := by
  simpa only [two_mul] using sequence_orders m _ _ (block_orders.2 m lo hi) (block_orders.1 m lo.le hi)

theorem interval (n : ℕ) (lo : 29 ≤ n) (hi : n ≤ 2561) : OeisA71524.a n ≠ 0 := by
  by_cases old : n ≤ 2305
  · exact Order2305.interval n lo old
  let m := n/2
  obtain ⟨ev,od⟩ := orders m (by dsimp [m]; omega) (by dsimp [m]; omega)
  rcases Nat.mod_two_eq_zero_or_one n with par | par
  · rw [show n = 2*m by dsimp [m]; omega]
    exact ((exact_iff_valuation _ _).mp ev).1
  · rw [show n = 2*m+1 by dsimp [m]; omega]
    exact ((exact_iff_valuation _ _).mp od).1

/-- This actual determinant vanishes modulo every power up to and including 2^22. -/
theorem order_2555 : ExactTwo 22 (OeisA71524.a 2555) := by
  have h := (orders 1277 (by decide) (by decide)).2
  rwa [show 2*oddOrder 1277 = 22 by decide +kernel] at h

theorem public_branches (m : ℕ) (lo : 201 ≤ m) (hi : m ≤ 1280) :
    (block m 1).det ≠ 0 ∧ (block m 3).det ≠ 0 := by
  by_cases old : m ≤ 1152
  · exact Order2305.public_branches m lo old
  · exact ⟨((exact_iff_valuation _ _).mp (block_orders.2 _ (by omega) hi)).1,
      ((exact_iff_valuation _ _).mp (block_orders.1 _ (by omega) hi)).1⟩

theorem rank_floor (n : ℕ) (lo : 29 ≤ n) : min n 2561 ≤ (MinorGrowth.raw n).rank := by
  let m := min n 2561
  have hm := interval m (le_min lo (by decide)) (min_le_right ..)
  rw [← MinorGrowth.raw_det] at hm
  have h := MinorGrowth.rank_mono (show m ≤ n from min_le_left ..)
  simpa only [Matrix.rank_of_det_ne_zero hm, Fintype.card_fin] using h

theorem conjecture_iff : (type_of% @OeisA71524.conjecture1) ↔ ∀ m ≥ 1280, PrimeDyadic.Certificate m :=
  PrimeDyadic.tail_iff 1280 (by decide) (fun n lo hi => interval n lo hi)

theorem two_tests_iff : (type_of% @OeisA71524.conjecture1) ↔
    (∀ m ≥ 1280, FixedPrecision.Test m 1) ∧ (∀ m ≥ 1280, FixedPrecision.Test m (2*m+3)) :=
  FixedPrecision.original_iff 1280 (by decide) (fun n lo hi => interval n lo hi)

end Astra71524.Order2561

#print axioms Astra71524.Order2561.block_orders
#print axioms Astra71524.Order2561.orders
#print axioms Astra71524.Order2561.interval
#print axioms Astra71524.Order2561.order_2555
#print axioms Astra71524.Order2561.public_branches
#print axioms Astra71524.Order2561.rank_floor
#print axioms Astra71524.Order2561.conjecture_iff
#print axioms Astra71524.Order2561.two_tests_iff
