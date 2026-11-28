import Through2305
import Support

/-! Each individual public branch would put a Gaussian prime within one step of every diagonal. -/
namespace Astra71524.BranchPartners

open Matrix CommonCofactors

private theorem partner_in (N y : ℕ) (hy : 0 < y) (hn : y ≤ N)
    (h : OeisA71524.a N ≠ 0) : ∃ x, 0 < x ∧ x ≤ N ∧ (x^2+y^2).Prime := by
  obtain ⟨σ, hσ⟩ := Astra71524.matching_of_det_ne_zero N h
  let j : Fin N := ⟨y-1,by omega⟩
  obtain hp := hσ j
  have eq : j.val+1=y := by dsimp [j]; omega
  exact ⟨(σ j).val+1,by omega,(σ j).isLt,by simpa only [eq] using hp⟩

/-- Bounded gaps between certified prefixes translate to the same additive bound on prime partners. -/
theorem bounded_gaps (c A : ℕ) (cover : ∀ y ≥ A, ∃ N, y ≤ N ∧ N ≤ y+c ∧ OeisA71524.a N ≠ 0)
    (y : ℕ) (hy : 0 < y) (large : A ≤ y) :
    ∃ x : ℕ, 0 < x ∧ x ≤ y+c ∧ (x^2+y^2).Prime := by
  obtain ⟨N,lo,hi,nz⟩ := cover y large
  obtain ⟨x,pos,size,h⟩ := partner_in N y hy lo nz
  exact ⟨x,pos,size.trans hi,h⟩

/-- Either whole branch alone implies Knill's prime-line conjecture with x ≤ y+1. -/
theorem either_branch (branch : (∀ m ≥ 201, (block m 1).det ≠ 0) ∨
    (∀ m ≥ 201, (block m 3).det ≠ 0)) (y : ℕ) (hy : 0 < y) :
    ∃ x : ℕ, 0 < x ∧ x ≤ y+1 ∧ (x^2+y^2).Prime := by
  by_cases tiny : y < 29
  · have table : ∀ i : Fin 29, 0 < i.val → ∃ j : Fin 29, 0 < j.val ∧
        j.val ≤ i.val ∧ (j.val^2+i.val^2).Prime := by decide +kernel
    obtain ⟨j,pos,le,h⟩ := table ⟨y,tiny⟩ hy
    exact ⟨j.val,pos,le.trans (Nat.le_succ y),h⟩
  by_cases small : y < 402
  · obtain ⟨x,pos,le,h⟩ := Astra71524.prime_partner y hy (Order2305.interval y (by omega) (by omega))
    exact ⟨x,pos,le.trans (Nat.le_succ y),h⟩
  apply bounded_gaps 1 402 _ y hy (by omega)
  intro z hz
  rcases branch with even | odd
  · let m := (z+1)/2
    have e := (Signed.signed_blocks m).1
    change OeisA71524.a (2*m) = (-1)^m * (block m 1).det^2 at e
    refine ⟨2*m,by dsimp [m]; omega,by dsimp [m]; omega,?_⟩
    rw [e]; exact mul_ne_zero (by simp) (pow_ne_zero _ (even m (by dsimp [m]; omega)))
  · let m := z/2
    have e := (Signed.signed_blocks m).2
    change OeisA71524.a (2*m+1) = (-1)^m * (block m 3).det^2 at e
    refine ⟨2*m+1,by dsimp [m]; omega,by dsimp [m]; omega,?_⟩
    rw [e]; exact mul_ne_zero (by simp) (pow_ne_zero _ (odd m (by dsimp [m]; omega)))

end Astra71524.BranchPartners

#print axioms Astra71524.BranchPartners.bounded_gaps
#print axioms Astra71524.BranchPartners.either_branch
