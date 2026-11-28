import FormalConjectures.OEIS.«71524»

/-!
# Necessary arithmetic consequences of Sun's determinant conjecture

Any nonzero determinant in A071524 gives a permutation of its columns along which
all Gaussian norms are prime. The last column at size `n = t^3` then gives a prime
`x^2 + t^6` for *each* `t ≥ 4`, hence infinitely many primes in this thin family.
This is a conditional implication from the precise conjectured determinant bound.
It does not invoke the open upstream declaration as an axiom.

For comparison, see Friedlander and Iwaniec, *Using a parity-sensitive sieve to count
prime values of a polynomial* (1997), https://pmc.ncbi.nlm.nih.gov/articles/PMC19742/ ,
and H. Iwaniec, *Prime numbers and L-functions*, Proceedings of ICM 2006, vol. I, p. 294.
-/

namespace Astra71524

open Matrix OeisA71524

lemma matching_of_det_ne_zero (n : ℕ) (h : a n ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j : Fin n,
      (((σ j).val+1)^2 + (j.val+1)^2).Prime := by
  classical
  by_contra! hbad
  apply h
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of (fun i j : Fin n =>
    if ((i.val+1)^2 + (j.val+1)^2).Prime then (1 : ℤ) else 0)
  change M.det = 0
  rw [Matrix.det_apply' M]
  apply Finset.sum_eq_zero
  intro σ _
  obtain ⟨j, hj⟩ := hbad σ
  have hzero : (∏ i : Fin n, if (((σ i).val+1)^2 + (i.val+1)^2).Prime then (1 : ℤ) else 0) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  simp only [M, Matrix.of_apply, hzero, mul_zero]

lemma hall_condition (n : ℕ) (h : a n ≠ 0) (s : Finset (Fin n)) :
    s.card ≤ (Finset.univ.filter fun i : Fin n =>
      ∃ j ∈ s, ((i.val+1)^2 + (j.val+1)^2).Prime).card := by
  classical
  obtain ⟨σ, hσ⟩ := matching_of_det_ne_zero n h
  calc
    s.card = (s.image σ).card := (Finset.card_image_of_injective s σ.injective).symm
    _ ≤ _ := Finset.card_le_card (by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj, hσ j⟩)

lemma prime_partner (n : ℕ) (hn : 0 < n) (h : a n ≠ 0) :
    ∃ x : ℕ, 0 < x ∧ x ≤ n ∧ (x^2+n^2).Prime := by
  obtain ⟨σ, hσ⟩ := matching_of_det_ne_zero n h
  let j : Fin n := ⟨n-1, by omega⟩
  refine ⟨(σ j).val+1, by omega, (σ j).isLt, ?_⟩
  have hj : j.val+1 = n := by dsimp [j]; omega
  simpa only [hj] using hσ j

/-- Sun's conjecture implies the Gaussian-prime row problem posed by Oliver Knill.
The partner can be chosen on or before the diagonal. See *Some experiments in
number theory*, section on the frogger problem, https://people.math.harvard.edu/~knill/primes/papers/gaussian.pdf . -/
lemma bounded_frogger_of_sun (sun : ∀ n : ℕ, 28 < n → a n ≠ 0) :
    ∀ n : ℕ, 0 < n → ∃ x : ℕ, 0 < x ∧ x ≤ n ∧ (x^2+n^2).Prime := by
  have small : ∀ t : Fin 29, 0 < t.val →
      ∃ j : Fin 29, 0 < j.val ∧ j.val ≤ t.val ∧ (j.val^2+t.val^2).Prime := by decide +kernel
  intro n hn
  by_cases large : 28 < n
  · exact prime_partner n hn (sun n large)
  · obtain ⟨j,hj⟩ := small ⟨n,by omega⟩ hn
    exact ⟨j.val,hj⟩

/-- A structural counterexample at any size comes from failure of this finite prime search. -/
lemma det_zero_of_no_partner (n : ℕ) (hn : 0 < n)
    (h : ∀ x : ℕ, 0 < x → x ≤ n → ¬ (x^2+n^2).Prime) : a n = 0 := by
  by_contra hne
  obtain ⟨x, hx, hxn, hp⟩ := prime_partner n hn hne
  exact h x hx hxn hp

/-- No fixed finite set of candidate partners can cover all final columns. -/
lemma arbitrarily_long_composite_prefix (K : ℕ) :
    ∃ n : ℕ, K < n ∧ ∀ x : ℕ, 0 < x → x ≤ K → ¬ (x^2+n^2).Prime := by
  let M := (K+1).factorial
  let n := M * (M^2+2)
  have hM : K+1 ≤ M := Nat.self_le_factorial _
  have hMpos : 0 < M := by omega
  have hM2 : 0 < M^2 := by positivity
  have hM4 : 0 < M^4 := by positivity
  have hMn : M ≤ n := Nat.le_mul_of_pos_right _ (by positivity)
  have hn : K < n := by omega
  refine ⟨n, hn, ?_⟩
  intro x hx hxK
  by_cases he : x = 1
  · subst x
    apply Nat.not_prime_of_mul_eq (a := M^2+1) (b := M^4+3*M^2+1)
    · dsimp [n]
      ring
    · omega
    · omega
  · have hxM : x ∣ M := Nat.dvd_factorial hx (by omega)
    have hxn : x ∣ n := hxM.trans (dvd_mul_right M _)
    apply Nat.not_prime_of_dvd_of_lt (m := x)
    · obtain ⟨q, hq⟩ := hxn
      exact ⟨x + q*(x*q), by rw [hq]; ring⟩
    · omega
    · have : n ≤ n^2 := by
        simpa using (Nat.pow_le_pow_right (by omega : 0<n) (by decide : 1≤2))
      omega

/-- At size six every column has a distinct prime partner, but rows four and six
coincide. Thus the matching alone cannot control cancellation in this family. -/
lemma matching_and_singular_at_six :
    (∃ σ : Equiv.Perm (Fin 6), ∀ j : Fin 6,
      (((σ j).val+1)^2 + (j.val+1)^2).Prime) ∧ a 6 = 0 := by
  constructor
  · refine ⟨Equiv.swap 0 3 * Equiv.swap 1 2 * Equiv.swap 4 5, ?_⟩
    decide
  · apply Matrix.det_zero_of_row_eq (i := (3 : Fin 6)) (j := (5 : Fin 6)) (by decide)
    funext j
    fin_cases j <;> decide

lemma sextic_partner_of_conjecture (h : ∀ n : ℕ, 28 < n → a n ≠ 0) (t : ℕ) (ht : 4 ≤ t) :
    ∃ x : ℕ, 0 < x ∧ x ≤ t^3 ∧ (x^2+t^6).Prime := by
  have hn : 28 < t^3 := lt_of_lt_of_le (by decide : 28 < 4^3) (Nat.pow_le_pow_left ht _)
  obtain ⟨x, hx, hxt, hp⟩ := prime_partner (t^3) (by omega) (h _ hn)
  exact ⟨x, hx, hxt, by simpa only [← pow_mul] using hp⟩

lemma infinitely_many_square_plus_sixth_of_conjecture
    (h : ∀ n : ℕ, 28 < n → a n ≠ 0) :
    {p : ℕ | p.Prime ∧ ∃ x t : ℕ, 0 < x ∧ 4 ≤ t ∧ p = x^2+t^6}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  let t := B+4
  have ht : 4 ≤ t := by dsimp [t]; omega
  obtain ⟨x, hx, _, hp⟩ := sextic_partner_of_conjecture h t ht
  refine ⟨x^2+t^6, ⟨hp, x, t, hx, ht, rfl⟩, ?_⟩
  have ht6 : t ≤ t^6 := by simpa using (Nat.pow_le_pow_right (by omega : 0<t) (by decide : 1≤6))
  dsimp [t] at ht6 ⊢
  omega

end Astra71524

#print axioms Astra71524.matching_of_det_ne_zero
#print axioms Astra71524.hall_condition
#print axioms Astra71524.arbitrarily_long_composite_prefix
#print axioms Astra71524.matching_and_singular_at_six
#print axioms Astra71524.det_zero_of_no_partner
#print axioms Astra71524.infinitely_many_square_plus_sixth_of_conjecture

#print axioms Astra71524.bounded_frogger_of_sun
