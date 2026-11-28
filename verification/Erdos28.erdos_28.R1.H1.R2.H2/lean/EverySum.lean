import OMAReductions.R_Erdos28_erdos_28_R1_H1_R2
import EverySumSearch

/-! Small obstructions for the subclass with six representations at *every*
sum from 5 onward. The card itself asks for a lower bound on their frequency.
The search decides membership one integer at a time. Later elements cannot
change the count at the current sum. -/

namespace Astra.Erdos28.EverySum

open AdditiveCombinatorics Finset Search
open scoped Classical

private noncomputable def pack (A : Set ℕ) (len : ℕ) : ℕ :=
  ∑ a ∈ (range len).filter (· ∈ A), 256^a

private theorem pack_step (A : Set ℕ) (n : ℕ) :
    pack A (n+1) = pack A n + if n ∈ A then 256^n else 0 := by
  unfold pack
  rw [range_add_one, filter_insert]
  by_cases h : n ∈ A <;> simp [h, add_comm]

private theorem digit_of_sum (c : ℕ → ℕ) {m n : ℕ} (hn : n < m) (small : ∀ i < m, c i < 256) :
    (∑ i ∈ range m, c i * 256^i) / 256^n % 256 = c n := by
  induction m generalizing n c with
  | zero => omega
  | succ m ih =>
    have expand : (∑ i ∈ range (m+1), c i * 256^i) =
        c 0 + 256 * (∑ i ∈ range m, c (i+1) * 256^i) := by
      rw [sum_range_succ', mul_sum]
      simp only [pow_zero, mul_one, pow_succ]
      ring_nf
    rw [expand]
    have c0 := small 0 (by omega)
    cases n with
    | zero => simp [Nat.mod_eq_of_lt c0]
    | succ n =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide : 0 < 256),
        Nat.div_eq_of_lt c0, zero_add]
      exact ih (fun i => c (i+1)) (by omega) (fun i hi => small _ (by omega))

private theorem rep_le_succ (A : Set ℕ) (n : ℕ) : sumRep A n ≤ n+1 := by
  rw [sumRep_def, ← Nat.card_antidiagonal n]
  exact card_filter_le _ _

/-- Base 256 is larger than every coefficient of this squared prefix
polynomial. Its digit at n is therefore the exact ordered representation count. -/
private theorem packed_count (A : Set ℕ) (n : ℕ) (hn : n ≤ 100) :
    (pack A (n+1) * pack A (n+1)) / 256^n % 256 = sumRep A n := by
  let S := (range (n+1)).filter (· ∈ A)
  let I := range (2*n+1)
  let f (p : ℕ × ℕ) := p.1+p.2
  have maps : ∀ p ∈ S ×ˢ S, f p ∈ I := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    have h₁ := mem_range.mp (mem_filter.mp ha).1
    have h₂ := mem_range.mp (mem_filter.mp hb).1
    apply mem_range.mpr
    dsimp [f]
    omega
  have fiber (j : ℕ) : ((S ×ˢ S).filter (fun p => f p = j)).card = sumRep (S : Set ℕ) j := by
    rw [sumRep_def]
    congr 1
    ext p
    simp only [mem_filter, mem_product, HasAntidiagonal.mem_antidiagonal, mem_coe, f]
    tauto
  have expansion : pack A (n+1) * pack A (n+1) =
      ∑ j ∈ I, sumRep (S : Set ℕ) j * 256^j := by
    calc
      _ = ∑ p ∈ S ×ˢ S, 256^(f p) := by
        rw [sum_product]
        simp only [pack, S, f, pow_add, sum_mul, mul_sum, mul_comm]
      _ = ∑ j ∈ I, ∑ _ ∈ (S ×ˢ S).filter (fun p => f p = j), 256^j :=
        (sum_fiberwise_of_maps_to' maps (fun j => 256^j)).symm
      _ = _ := by simp only [sum_const, smul_eq_mul, fiber]
  rw [expansion, digit_of_sum _ (show n < 2*n+1 by omega)]
  · apply OMA.Erdos28DensityTransfer.count_prefix
    intro a ha
    change a ∈ (range (n+1)).filter (· ∈ A) ↔ a ∈ A
    simp [show a < n+1 by omega]
  · intro j hj
    have rep := rep_le_succ (S : Set ℕ) j
    omega

private theorem survives_of_bounds {A : Set ℕ} {g L : ℕ} (size : L ≤ 100)
    (bounds : ∀ n ≤ L, (5 ≤ n → 6 ≤ sumRep A n) ∧ sumRep A n ≤ g)
    (k n : ℕ) (endBound : n+k ≤ L+1) :
    survives g k n (pack A n) (256^n) = true := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have next :
        (allowed g (pack A (n+1)) n (256^n) &&
          survives g k (n+1) (pack A (n+1)) (256^n*256)) = true := by
      apply Bool.and_eq_true_iff.mpr
      refine ⟨?_, by simpa only [pow_succ] using ih (n+1) (by omega)⟩
      unfold allowed
      rw [packed_count A n (by omega)]
      obtain ⟨lower, upper⟩ := bounds n (by omega)
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true upper, Bool.or_eq_true_iff.mpr
        ((lt_or_ge n 5).imp decide_eq_true (fun hn => decide_eq_true (lower hn)))⟩
    apply Bool.or_eq_true_iff.mpr
    rw [pack_step] at next
    by_cases inA : n ∈ A
    · exact Or.inr (by simpa only [if_pos inA] using next)
    · exact Or.inl (by simpa only [if_neg inA, add_zero] using next)

private theorem overflow_of_empty {g L : ℕ} (size : L ≤ 100)
    (empty : survives g (L+1) 0 0 1 = false) (A : Set ℕ)
    (rich : ∀ n, 5 ≤ n → n ≤ L → 6 ≤ sumRep A n) :
    ∃ n ≤ L, g < sumRep A n := by
  by_contra! cap
  have possible := survives_of_bounds size
    (fun n hn => ⟨fun h => rich n h hn, cap n hn⟩) (L+1) 0 (by omega)
  simp only [pack, range_zero, filter_empty, sum_empty, pow_zero] at possible
  rw [empty] at possible
  contradiction

theorem overflow_eight (A : Set ℕ) (rich : ∀ n, 5 ≤ n → n ≤ 38 → 6 ≤ sumRep A n) :
    ∃ n ≤ 38, 8 < sumRep A n :=
  overflow_of_empty (by decide) empty_eight A rich

theorem overflow_nine (A : Set ℕ) (rich : ∀ n, 5 ≤ n → n ≤ 65 → 6 ≤ sumRep A n) :
    ∃ n ≤ 65, 9 < sumRep A n :=
  overflow_of_empty (by decide) empty_nine A rich

private def coeff (S : Finset ℕ) (n : ℕ) : ℕ :=
  ((antidiagonal n).filter (fun p => p.1 ∈ S ∧ p.2 ∈ S)).card

private theorem check_witness (S : Finset ℕ) (L g : ℕ)
    (data : ∀ i : Fin (L+1), min 6 (i.val+1) ≤ coeff S i.val ∧ coeff S i.val ≤ g) :
    ∀ n ≤ L, min 6 (n+1) ≤ sumRep (S : Set ℕ) n ∧ sumRep (S : Set ℕ) n ≤ g := by
  intro n hn
  simpa only [sumRep_def, Finset.mem_coe, coeff] using data ⟨n, by omega⟩

set_option maxRecDepth 2000 in
theorem witness_through_37 : ∃ S : Finset ℕ, ∀ n ≤ 37,
    min 6 (n+1) ≤ sumRep (S : Set ℕ) n ∧ sumRep (S : Set ℕ) n ≤ 8 := by
  let S : Finset ℕ := {0,1,2,3,4,5,6,7,10,12,13,17,20,21,26,28,34,35}
  exact ⟨S, check_witness S 37 8 (by dsimp only [S]; decide +kernel)⟩

set_option maxRecDepth 2000 in
theorem witness_through_64 : ∃ S : Finset ℕ, ∀ n ≤ 64,
    min 6 (n+1) ≤ sumRep (S : Set ℕ) n ∧ sumRep (S : Set ℕ) n ≤ 9 := by
  let S : Finset ℕ := {0,1,2,3,4,5,6,7,8,10,14,15,18,20,26,27,29,36,38,45,47,54,57}
  exact ⟨S, check_witness S 64 9 (by dsimp only [S]; decide +kernel)⟩

end Astra.Erdos28.EverySum
