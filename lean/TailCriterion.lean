import BorderVector

/-! Equivalence between Sun's infinite tail and the existence of integral boundary witnesses. -/
namespace Astra71524.BorderVector
open CommonCofactors

/-- Any integer vector can witness the step, with either orientation or scale. -/
def HasWitness (m : ℕ) : Prop :=
  ∃ v : Fin (m+1) → ℤ, (∀ i : Fin m, rowSum m (2*i.val+3) v = 0) ∧
    rowSum m 1 v ≠ 0 ∧ rowSum m (2*m+3) v ≠ 0

def firstVector : Fin 15 → ℤ := ![3, 1, -3, -1, -1, 1, 0, 0, -1, -1, -1, 5, 0, -3, 3]

/-- The first two boundary sums in the induction can be checked directly. -/
theorem first_values : (∀ i : Fin 14, rowSum 14 (2*i.val+3) firstVector = 0) ∧
    rowSum 14 1 firstVector = 4 ∧ rowSum 14 31 firstVector = -1 := by decide +kernel

theorem pair_iff (m : ℕ) (previous : OeisA71524.a (2*m+1) ≠ 0) :
    (OeisA71524.a (2*(m+1)) ≠ 0 ∧ OeisA71524.a (2*(m+1)+1) ≠ 0) ↔ HasWitness m := by
  constructor
  · intro h
    exact ⟨cofactor m, common_zero m, (two_orders m).mp h⟩
  · rintro ⟨v, zero, first, last⟩
    exact next_pair m previous v zero first last

/-- With a verified finite prefix, finding witnesses at every later size is
equivalent to the unbounded, original statement. -/
theorem all_iff (M : ℕ) (large : 14 ≤ M)
    (initial : ∀ n : ℕ, 28 < n → n ≤ 2*M+1 → OeisA71524.a n ≠ 0) :
    (∀ n : ℕ, 28 < n → OeisA71524.a n ≠ 0) ↔ ∀ m ≥ M, HasWitness m := by
  constructor
  · intro h m hm
    exact (pair_iff m (h _ (by omega))).mp ⟨h _ (by omega), h _ (by omega)⟩
  · intro witnesses
    have odd (m : ℕ) (hm : M ≤ m) : OeisA71524.a (2*m+1) ≠ 0 := by
      induction m, hm using Nat.le_induction with
      | base => exact initial _ (by omega) le_rfl
      | succ m hm ih => exact ((pair_iff m ih).mpr (witnesses m hm)).2
    intro n lo
    by_cases small : n ≤ 2*M+1
    · exact initial n lo small
    let m := n/2-1
    have hm : M ≤ m := by dsimp [m]; omega
    obtain ⟨evenCase, oddCase⟩ := (pair_iff m (odd m hm)).mpr (witnesses m hm)
    rcases Nat.mod_two_eq_zero_or_one n with parity | parity
    · rwa [show n = 2*(m+1) by dsimp [m]; omega]
    · rwa [show n = 2*(m+1)+1 by dsimp [m]; omega]

end Astra71524.BorderVector

#print axioms Astra71524.BorderVector.first_values
#print axioms Astra71524.BorderVector.all_iff
