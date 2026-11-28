import Through2049
import Modular1152Data

/-! Extend the actual signed determinant proof by 128 pairs of consecutive orders. -/
namespace Astra71524.Order2305
open ModularBorder CommonCofactors

private instance : Fact (Nat.Prime 8191) := ⟨by norm_num⟩

theorem residues (m : ℕ) (lo : 15 ≤ m) (hi : m ≤ 1152) :
    D 8191 m 1 ≠ 0 ∧ D 8191 m 3 ≠ 0 := by
  by_cases old : m ≤ 1024
  · exact Order2049.residues m lo old
  · have seed := (Order2049.residues 1024 (by decide) (by decide)).2
    obtain ⟨odd, even⟩ := ModularBorder.prefix 8191 1024 1152 seed Modular1152Data.witnesses
    exact ⟨even m (by omega) hi, odd m (by omega) hi⟩

theorem interval (n : ℕ) (lo : 29 ≤ n) (hi : n ≤ 2305) : OeisA71524.a n ≠ 0 := by
  by_cases old : n ≤ 2049
  · exact Order2049.interval n lo old
  · exact prefix_orders 8191 1024 1152 (Order2049.residues 1024 (by decide) (by decide)).2
      Modular1152Data.witnesses n (by omega) hi

theorem public_branches (m : ℕ) (lo : 201 ≤ m) (hi : m ≤ 1152) :
    (block m 1).det ≠ 0 ∧ (block m 3).det ≠ 0 := by
  obtain ⟨he, ho⟩ := residues m (by omega) hi
  exact ⟨fun z => he (by simp [D_eq_cast, z]), fun z => ho (by simp [D_eq_cast, z])⟩

theorem rank_floor (n : ℕ) (lo : 29 ≤ n) : min n 2305 ≤ (MinorGrowth.raw n).rank := by
  let m := min n 2305
  have hm := interval m (le_min lo (by decide)) (min_le_right ..)
  rw [← MinorGrowth.raw_det] at hm
  have h := MinorGrowth.rank_mono (show m ≤ n from min_le_left ..)
  simpa only [Matrix.rank_of_det_ne_zero hm, Fintype.card_fin] using h

theorem conjecture_iff : (type_of% @OeisA71524.conjecture1) ↔ ∀ m ≥ 1152, BorderVector.HasWitness m :=
  BorderVector.all_iff 1152 (by decide) (fun n lo hi => interval n lo hi)

end Astra71524.Order2305

#print axioms Astra71524.Order2305.residues
#print axioms Astra71524.Order2305.interval
#print axioms Astra71524.Order2305.public_branches
#print axioms Astra71524.Order2305.rank_floor
#print axioms Astra71524.Order2305.conjecture_iff
