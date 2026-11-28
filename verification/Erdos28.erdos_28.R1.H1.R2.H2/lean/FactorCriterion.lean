import OneModulus
import IntervalEnergy
import CyclicHoles

/-! A factor-size criterion equivalent to the literal H2. The bound on the
number of translates may depend on the representation cap. -/

namespace Astra.Erdos28.FactorCriterion

open Finset AdditiveCombinatorics
open scoped Classical

/-- A is the union of the translates f+B, and each of its points has
a unique label f and center b. -/
def Direct (A B : Set ℕ) (F : Finset ℕ) : Prop :=
  (∀ n, n ∈ A ↔ ∃ f ∈ F, ∃ b ∈ B, f+b=n) ∧
  ∀ f ∈ F, ∀ h ∈ F, ∀ b ∈ B, ∀ c ∈ B, f+b=h+c → f=h ∧ b=c

theorem direct_digits (A : Set ℕ) (m : ℕ) (hm : 0 < m) :
    Direct (OneModulus.lift A m) ((m * ·) '' A) ((range m).filter (· ∈ A)) := by
  constructor
  · intro n
    constructor
    · rintro ⟨hr,hq⟩
      exact ⟨n%m,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),hr⟩,
        m*(n/m),⟨_,hq,rfl⟩,Nat.mod_add_div ..⟩
    · rintro ⟨f,hf,_,⟨a,ha,rfl⟩,rfl⟩
      obtain ⟨below,inside⟩ := mem_filter.mp hf
      have small := mem_range.mp below
      change (f+m*a)%m ∈ A ∧ (f+m*a)/m ∈ A
      simp [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hm,
        Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small, inside, ha]
  · rintro f hf h hh _ ⟨a,_,rfl⟩ _ ⟨c,_,rfl⟩ e
    have same := congrArg (fun n : ℕ => n%m) e
    change (f+m*a)%m=(h+m*c)%m at same
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hf).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hh).1)] at same
    exact ⟨same,by omega⟩

private theorem fails_iff_basis :
    (¬ OMA.R_Erdos28_erdos_28_R1_H1_R2.H2) ↔
      ∃ (A : Set ℕ) (g : ℕ), (∀ n, CyclicHoles.Represents A n) ∧ ∀ n, sumRep A n ≤ g :=
  CyclicHoles.not_h2_iff_syndetic_prefixes.trans CyclicHoles.exact_basis_iff_syndetic_prefixes.symm

/-- A hypothetical bounded basis produces examples with arbitrarily large
finite direct factors, all under a single cap. -/
theorem not_h2_iff_large_factors :
    (¬ OMA.R_Erdos28_erdos_28_R1_H1_R2.H2) ↔
      ∃ G : ℕ, ∀ k : ℕ, ∃ (A B : Set ℕ) (F : Finset ℕ),
        (∀ n, CyclicHoles.Represents A n) ∧ (∀ n, sumRep A n ≤ G) ∧ Direct A B F ∧ k ≤ F.card := by
  rw [fails_iff_basis]
  constructor
  · rintro ⟨A,g,cover,cap⟩
    refine ⟨2*g^2,?_⟩
    intro k
    let m := (k+1)^2
    have hm : 0 < m := pow_pos (Nat.succ_pos _) _
    let F := (range m).filter (· ∈ A)
    refine ⟨OneModulus.lift A m,(m * ·) '' A,F,OneModulus.exact_cover cover hm,
      OneModulus.lift_cap hm cap,direct_digits A m hm,?_⟩
    have size : m ≤ F.card^2 := by
      apply IntervalEnergy.size_of_cover
      intro n hn
      obtain ⟨a,ha,b,hb,eq⟩ := cover n
      exact ⟨a,mem_filter.mpr ⟨mem_range.mpr (by omega),ha⟩,
        b,mem_filter.mpr ⟨mem_range.mpr (by omega),hb⟩,eq⟩
    by_contra! less
    have upper := Nat.pow_le_pow_left (Nat.le_of_lt less) 2
    dsimp [m] at size
    nlinarith only [size,upper,Nat.zero_le k]
  · rintro ⟨G,grow⟩
    obtain ⟨A,_,_,cover,cap,_⟩ := grow 1
    exact ⟨A,G,cover,cap⟩

/-- To prove H2 it suffices to bound the finite factor size in exact bases
for each fixed representation cap, however fast that bound grows. -/
theorem h2_iff_factor_bound :
    OMA.R_Erdos28_erdos_28_R1_H1_R2.H2 ↔
      ∀ G : ℕ, ∃ M : ℕ, ∀ (A B : Set ℕ) (F : Finset ℕ),
        (∀ n, CyclicHoles.Represents A n) → (∀ n, sumRep A n ≤ G) →
        Direct A B F → F.card ≤ M := by
  classical
  constructor
  · intro h2 G
    refine ⟨0,?_⟩
    intro A _ _ cover cap _
    exact (fails_iff_basis.mpr ⟨A,G,cover,cap⟩ h2).elim
  · intro bound
    by_contra failed
    obtain ⟨G,grow⟩ := not_h2_iff_large_factors.mp failed
    obtain ⟨M,limited⟩ := bound G
    obtain ⟨A,B,F,cover,cap,direct,size⟩ := grow (M+1)
    have upper := limited A B F cover cap direct
    omega

end Astra.Erdos28.FactorCriterion

