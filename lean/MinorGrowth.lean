import FormalConjectures.OEIS.«71524»
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Large minors in the Gaussian-prime indicator matrix. The arithmetic input
uses Weber’s theorem that each primitive positive definite binary quadratic
form represents a prime. The Lean theorem states
this input explicitly. -/
namespace Astra71524.MinorGrowth

open Matrix

/-- The positive-variable case of the Weber theorem for primitive diagonal
binary quadratic forms with square coefficients. -/
def DiagonalPrime : Prop := ∀ A C : ℕ, 1 < A → 1 < C → A.Coprime C →
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ ((A*u)^2+(C*v)^2).Prime

def entry (r c : ℕ) : ℤ := if (r^2+c^2).Prime then 1 else 0

/-- Beyond any cutoff the norm-prime matrix contains an identity block of any size.
The chosen rows are even and the chosen columns are odd. -/
theorem tail_matching (h : DiagonalPrime) (k B : ℕ) :
    ∃ r c : Fin k → ℕ, Function.Injective r ∧ Function.Injective c ∧
      (∀ i, B < r i ∧ Even (r i) ∧ max B 1 < c i ∧ Odd (c i)) ∧
      (fun i j : Fin k => entry (r i) (c j)) = (1 : Matrix (Fin k) (Fin k) ℤ) := by
  classical
  let p (i : Fin k) := Nat.nth Nat.Prime (B + 1 + i.val)
  have prime (i) : (p i).Prime := Nat.prime_nth_prime _
  have large (i) : B + 2 < p i := by
    have e := Nat.add_two_le_nth_prime (B + 1 + i.val)
    dsimp [p]; omega
  have different : Function.Injective p := by
    intro i j eq
    have hij := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective eq
    apply Fin.ext
    change B + 1 + i.val = B + 1 + j.val at hij
    omega
  let product (i : Fin k) := ∏ j ∈ Finset.univ.erase i, p j
  let coeff (i : Fin k) := 2^(B+1) * product i
  have above (i) : B + 1 < coeff i := by
    have hp : 0 < product i := Finset.prod_pos (fun j _ => (prime j).pos)
    exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_mul_of_pos_right _ hp)
  have cop (i) : (coeff i).Coprime (p i) := by
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.pow_left
      exact (Nat.coprime_primes Nat.prime_two (prime i)).mpr (by have := large i; omega)
    · apply Nat.Coprime.prod_left
      intro j hj
      exact (Nat.coprime_primes (prime j) (prime i)).mpr
        (different.ne (Finset.ne_of_mem_erase hj))
  have existsPair (i) := h (coeff i) (p i) (by have := above i; omega) (prime i).one_lt (cop i)
  choose u v posu posv diagonal using existsPair
  let r (i : Fin k) := coeff i * u i
  let c (i : Fin k) := p i * v i
  have rlarge (i) : B + 1 < r i := (above i).trans_le (Nat.le_mul_of_pos_right _ (posu i))
  have clarge (i) : B + 2 < c i := (large i).trans_le (Nat.le_mul_of_pos_right _ (posv i))
  have even (i) : Even (r i) := by
    exact (((even_two (α:=ℕ)).pow_of_ne_zero (Nat.succ_ne_zero B)).mul_right _).mul_right _
  have odd (i) : Odd (c i) := by
    rcases Nat.even_or_odd (c i) with he|ho
    · exfalso
      have heq := (diagonal i).even_iff.mp
        (((even i).pow_of_ne_zero (by decide : 2 ≠ 0)).add (he.pow_of_ne_zero (by decide : 2 ≠ 0)))
      change r i ^ 2 + c i ^ 2 = 2 at heq
      have := clarge i
      nlinarith
    · exact ho
  have off (i j : Fin k) (ne : i ≠ j) : ¬ ((r i)^2 + (c j)^2).Prime := by
    have hd : p j ∣ product i := Finset.dvd_prod_of_mem p (Finset.mem_erase.mpr ⟨ne.symm, Finset.mem_univ j⟩)
    have hr : p j ∣ r i := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
    have hc : p j ∣ c j := dvd_mul_right _ _
    have divides : p j ∣ (r i)^2 + (c j)^2 := by
      rw [sq,sq]
      exact dvd_add (dvd_mul_of_dvd_left hr _) (dvd_mul_of_dvd_left hc _)
    apply Nat.not_prime_of_dvd_of_lt divides (prime j).one_lt
    have hpc : p j ≤ c j := Nat.le_mul_of_pos_right _ (posv j)
    have := clarge j
    nlinarith
  have injr : Function.Injective r := by
    intro i j eq
    by_contra diff
    exact off i j diff (eq.symm ▸ (show ((r j)^2+(c j)^2).Prime from diagonal j))
  have injc : Function.Injective c := by
    intro i j eq
    by_contra diff
    have d : ((r i)^2+(c i)^2).Prime := diagonal i
    exact off i j diff (eq ▸ d)
  refine ⟨r,c,injr,injc,fun i => ⟨by have := rlarge i; omega,even i,
    by have := clarge i; omega,odd i⟩,?_⟩
  ext i j
  by_cases eq : i=j
  · subst j
    exact (if_pos (diagonal i)).trans (Matrix.one_apply_eq _).symm
  · exact (if_neg (off i j eq)).trans (Matrix.one_apply_ne eq).symm

/-- Matrix used by the OEIS formulation, including its one-based physical indices. -/
def raw (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j => entry (i.val+1) (j.val+1)

theorem raw_det (n : ℕ) : (raw n).det = OeisA71524.a n := rfl

/-- Increasing the size preserves the earlier matrix as its leading principal block. -/
theorem rank_mono : Monotone (fun n : ℕ => (raw n).rank) := by
  intro m n h
  let f : Fin m → Fin n := Fin.castLE h
  have sub : (raw n).submatrix f f = raw m := rfl
  simpa only [sub] using Matrix.rank_submatrix_le (raw n) f f

private theorem zero_of_even_norm {a b : ℕ} (even : Even (a^2+b^2)) (large : 2 < a^2+b^2) :
    entry a b = 0 := if_neg (fun hp => large.ne' (hp.even_iff.mp even))

/-- A large enough original matrix contains a principal minor with determinant
a unit in ℤ at every prescribed even size. -/
theorem principal_units (h : DiagonalPrime) (k : ℕ) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∃ f : (Fin k ⊕ Fin k) ↪ Fin n,
      IsUnit ((raw n).submatrix f f).det := by
  classical
  obtain ⟨r,c,ri,ci,props,identity⟩ := tail_matching h k 0
  have bd := congrArg Matrix.det identity
  rw [Matrix.det_one] at bd
  let p : (Fin k ⊕ Fin k) → ℕ := Sum.elim r c
  have pos : ∀ i, 0 < p i := by
    rintro (i|i)
    · exact (props i).1
    · exact lt_trans Nat.zero_lt_one (props i).2.2.1
  have disjoint (i j : Fin k) : r i ≠ c j := by
    intro eq
    obtain ⟨a,ha⟩ := (props i).2.1
    obtain ⟨b,hb⟩ := (props j).2.2.2
    omega
  have inj : Function.Injective p := by
    rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (ri eq)
    · exact (disjoint i j eq).elim
    · exact (disjoint j i eq.symm).elim
    · exact congrArg Sum.inr (ci eq)
  let A : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℤ := fun i j => entry (p i) (p j)
  let B : Matrix (Fin k) (Fin k) ℤ := fun i j => entry (r i) (c j)
  let s := Equiv.sumComm (Fin k) (Fin k)
  have swap : A.submatrix id s = fromBlocks B 0 0 B.transpose := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · rfl
    · change entry (r i) (r j) = 0
      have ei := (props i).2.1
      have ej := (props j).2.1
      have hi : 1 < r i := by obtain ⟨z,hz⟩ := ei; have := (props i).1; omega
      exact zero_of_even_norm ((ei.pow_of_ne_zero (by decide : 2 ≠ 0)).add
        (ej.pow_of_ne_zero (by decide : 2 ≠ 0))) (by nlinarith)
    · change entry (c i) (c j) = 0
      have oi := (props i).2.2.2
      have oj := (props j).2.2.2
      have hi : 1 < c i := (props i).2.2.1
      exact zero_of_even_norm ((oi.pow (n:=2)).add_odd (oj.pow (n:=2))) (by nlinarith)
    · change entry (c i) (r j) = entry (r j) (c i)
      simp only [entry,add_comm]
  have once := Matrix.det_permute' s A
  rw [swap,Matrix.det_fromBlocks_zero₂₁,Matrix.det_transpose,show B.det=1 from bd,one_mul] at once
  have product := (congrArg IsUnit once).mp isUnit_one
  have unit : IsUnit A.det := isUnit_of_mul_isUnit_right product
  let N := 1+∑ i, p i
  refine ⟨N,fun n hn => ?_⟩
  have bound (i) : p i < n := by
    have hp : p i ≤ ∑ j, p j := Finset.single_le_sum (f:=p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    dsimp [N] at hn; omega
  let f : (Fin k ⊕ Fin k) ↪ Fin n := {
    toFun i := ⟨p i-1,by have := bound i; omega⟩
    inj' := by
      intro i j eq
      apply inj
      have e := congrArg Fin.val eq
      change p i-1 = p j-1 at e
      have := pos i
      have := pos j
      omega }
  have eq : (raw n).submatrix f f = A := by
    ext i j
    change entry (p i-1+1) (p j-1+1) = _
    rw [Nat.sub_add_cancel (pos i),Nat.sub_add_cancel (pos j)]
  exact ⟨f,eq.symm ▸ unit⟩

/-- The ranks tend to infinity with the size of the original leading matrices. -/
theorem rank_tends_to_infinity (h : DiagonalPrime) :
    Filter.Tendsto (fun n : ℕ => (raw n).rank) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro k
  obtain ⟨N,all⟩ := principal_units h k
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨f,hu⟩ := all n hn
  have bound := Matrix.rank_submatrix_le (raw n) f f
  rw [Matrix.rank_of_det_ne_zero hu.ne_zero] at bound
  simp only [Fintype.card_sum,Fintype.card_fin] at bound
  omega

/-- A single threshold works over all fields, including every finite characteristic. -/
theorem uniform_field_rank (h : DiagonalPrime) (k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (K : Type*) [Field K],
      k + k ≤ ((raw n).map (Int.castRingHom K)).rank := by
  obtain ⟨N,all⟩ := principal_units h k
  refine ⟨N,fun n hn K _ => ?_⟩
  obtain ⟨f,hu⟩ := all n hn
  let cast := Int.castRingHom K
  have unit := hu.map cast
  rw [cast.map_det] at unit
  change IsUnit ((((raw n).submatrix f f).map cast).det) at unit
  have bound := Matrix.rank_submatrix_le ((raw n).map cast) f f
  rw [Matrix.submatrix_map, Matrix.rank_of_det_ne_zero unit.ne_zero] at bound
  simpa only [Fintype.card_sum, Fintype.card_fin] using bound

end Astra71524.MinorGrowth
#print axioms Astra71524.MinorGrowth.tail_matching
#print axioms Astra71524.MinorGrowth.rank_mono
#print axioms Astra71524.MinorGrowth.principal_units
#print axioms Astra71524.MinorGrowth.rank_tends_to_infinity
#print axioms Astra71524.MinorGrowth.uniform_field_rank
