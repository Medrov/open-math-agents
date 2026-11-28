import Modular1024Data
import TailCriterion
import MinorGrowth

/-! Both prime blocks over a single finite field and the resulting integer interval. -/
namespace Astra71524.Order2049
open ModularBorder CommonCofactors

private instance : Fact (Nat.Prime 8191) := ⟨by norm_num⟩

theorem residues (m : ℕ) (lo : 15 ≤ m) (hi : m ≤ 1024) :
    D 8191 m 1 ≠ 0 ∧ D 8191 m 3 ≠ 0 := by
  obtain ⟨odd, even⟩ := ModularBorder.prefix 8191 14 1024 (seed _ (by decide)) Modular1024Data.witnesses
  exact ⟨even m (by omega) hi, odd m (by omega) hi⟩

theorem interval (n : ℕ) (lo : 29 ≤ n) (hi : n ≤ 2049) : OeisA71524.a n ≠ 0 :=
  prefix_orders 8191 14 1024 (seed _ (by decide)) Modular1024Data.witnesses n lo hi

/-- The portions of H1 and H2 within the certified interval. -/
theorem public_branches (m : ℕ) (lo : 201 ≤ m) (hi : m ≤ 1024) :
    (block m 1).det ≠ 0 ∧ (block m 3).det ≠ 0 := by
  obtain ⟨he, ho⟩ := residues m (by omega) hi
  exact ⟨fun h => he (by simp [D_eq_cast, h]), fun h => ho (by simp [D_eq_cast, h])⟩

theorem rank_floor (n : ℕ) (lo : 29 ≤ n) : min n 2049 ≤ (MinorGrowth.raw n).rank := by
  let m := min n 2049
  have det := interval m (le_min lo (by decide)) (min_le_right ..)
  rw [← MinorGrowth.raw_det] at det
  have h := MinorGrowth.rank_mono (show m ≤ n from min_le_left ..)
  simpa only [Matrix.rank_of_det_ne_zero det, Fintype.card_fin] using h

theorem conjecture_iff : (type_of% @OeisA71524.conjecture1) ↔
    ∀ m ≥ 1024, BorderVector.HasWitness m :=
  BorderVector.all_iff 1024 (by decide) (fun n lo hi => interval n lo hi)

end Astra71524.Order2049
#print axioms Astra71524.Order2049.residues
#print axioms Astra71524.Order2049.interval
#print axioms Astra71524.Order2049.public_branches
#print axioms Astra71524.Order2049.rank_floor
#print axioms Astra71524.Order2049.conjecture_iff
