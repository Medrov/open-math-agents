import PublishedFirstSix
import Equivalence

/-!
# The sharp starting scale for the literal density hypothesis

Grekos, Haddad, Helou and Pihko obtained the endpoint 70. The imported
certificate of @anmolspace proves it and verifies the witness through 69.
Here the endpoint is related to the strict inequality n < N in H2.
The sole analytic input to the density implications is named LongDensity.
-/

namespace Astra.Erdos28.CappedWindows.FirstSix

open Finset AdditiveCombinatorics
open scoped Classical

abbrev first : ℕ := 70
abbrev Cover (A : Set ℕ) (L : ℕ) : Prop := ∀ n ≤ L, ∃ a ∈ A, ∃ b ∈ A, a+b=n
abbrev Cap (A : Set ℕ) (g L : ℕ) : Prop := ∀ n ≤ L, sumRep A n ≤ g

private noncomputable def truncation (A : Set ℕ) (L : ℕ) := (Iic L).filter (· ∈ A)

private theorem covered_truncation {A : Set ℕ} {L : ℕ} (cover : Cover A L) :
    Cover (truncation A L : Set ℕ) L := by
  intro n hn
  obtain ⟨a,ha,b,hb,eq⟩ := cover n hn
  exact ⟨a,mem_filter.mpr ⟨mem_Iic.mpr (by omega),ha⟩,
    b,mem_filter.mpr ⟨mem_Iic.mpr (by omega),hb⟩,eq⟩

private theorem truncated_count (A : Set ℕ) {n L : ℕ} (hn : n≤L) :
    sumRep (truncation A L : Set ℕ) n = sumRep A n :=
  OMA.Erdos28DensityTransfer.count_prefix _ _ n
    (fun x hx => by simp only [truncation,mem_coe,mem_filter,mem_Iic,(hx.trans hn),true_and])

/-- No membership conditions are imposed on the initial summands. -/
theorem forces_six (A : Set ℕ) (cover : Cover A first) : ∃ n ≤ first, 6 ≤ sumRep A n := by
  obtain ⟨n,hn,peak⟩ := OMA.solution (truncation A first) (filter_subset ..) (covered_truncation cover)
  rw [truncated_count A hn] at peak
  exact ⟨n,hn,by omega⟩

private theorem witness_count (n : ℕ) :
    sumRep (OMA.Erdos28Endpoint.lastCover : Set ℕ) n = OMA.Erdos28Endpoint.countAt n := by
  simp only [sumRep_def,OMA.Erdos28Endpoint.countAt,mem_coe]

/-- The published finite witness has a positive representation count at most five through 69. -/
theorem witness_before (n : ℕ) (hn : n<first) :
    0 < sumRep (OMA.Erdos28Endpoint.lastCover : Set ℕ) n ∧
      sumRep (OMA.Erdos28Endpoint.lastCover : Set ℕ) n ≤ 5 := by
  rw [witness_count]
  exact OMA.Erdos28Endpoint.last_counts ⟨n,hn⟩

/-- The same witness still covers the next target with exactly six ordered pairs. -/
theorem count_at_70 : sumRep (OMA.Erdos28Endpoint.lastCover : Set ℕ) first = 6 := by
  rw [witness_count]
  decide +kernel

theorem least_index : IsLeast {L : ℕ | ∀ A : Set ℕ, Cover A L → ∃ n ≤ L, 6 ≤ sumRep A n} first := by
  refine ⟨forces_six,?_⟩
  intro L valid
  by_contra! short
  change L < 70 at short
  obtain ⟨n,hn,peak⟩ := valid (OMA.Erdos28Endpoint.lastCover : Set ℕ)
    (fun n hn => OMA.Erdos28Endpoint.last_covers n (by omega))
  have := (witness_before n (by change n<70; omega)).2
  omega

noncomputable def heavy (S : Finset ℕ) (N : ℕ) : ℕ :=
  ((range N).filter (fun n => 6 ≤ sumRep (S : Set ℕ) n)).card

abbrev factor (g : ℕ) : ℕ := 1024*(g+3)^4
abbrev Density (S : Finset ℕ) (g K L : ℕ) :=
  ∀ N, K ≤ N → N ≤ L → N ≤ factor g * heavy S N
abbrev LongDensity (S : Finset ℕ) (g K L : ℕ) :=
  ∀ N, K ≤ N → N ≤ L → factor g < N → N ≤ factor g * heavy S N

/-- This algebraic equivalence assumes only the long-scale estimate from LiteralDensity.md. -/
theorem density_iff_first {S : Finset ℕ} {g K L : ℕ} (pos : 0<K) (kl : K≤L)
    (large : LongDensity S g K L) : Density S g K L ↔ 0 < heavy S K := by
  constructor
  · intro h
    have test := h K le_rfl kl
    by_contra! zero
    rw [show heavy S K = 0 by omega,Nat.mul_zero] at test
    omega
  · intro h N start stop
    by_cases small : N≤factor g
    · have extension : heavy S K ≤ heavy S N := card_le_card (filter_subset_filter _ (range_mono start))
      exact small.trans (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le h extension))
    · exact large N start stop (by omega)

/-- Once K is at least 71, coverage supplies the one initial heavy target used by H2. -/
theorem density_of_cover {S : Finset ℕ} {g K L : ℕ} (start : 71 ≤ K) (kl : K≤L)
    (cover : Cover (S : Set ℕ) L) (large : LongDensity S g K L) : Density S g K L := by
  apply (density_iff_first (by omega) kl large).2
  obtain ⟨n,hn,peak⟩ := forces_six (S : Set ℕ)
    (fun n le => cover n (by change n≤70 at le; omega))
  change n≤70 at hn
  exact card_pos.mpr ⟨n,mem_filter.mpr ⟨mem_range.mpr (by omega),peak⟩⟩

/-- All starts below 71 fail automatic density for the same endpoint and every cap at least six. -/
theorem failure_before_71 {g K : ℕ} (hg : 6≤g) (short : K≤70) :
    ∃ S : Finset ℕ, S ⊆ Iic 70 ∧ Cover (S : Set ℕ) 70 ∧ Cap (S : Set ℕ) g 70 ∧
      ¬ Density S g K 70 := by
  let S := OMA.Erdos28Endpoint.lastCover
  have bound : S ⊆ Iic 70 := fun _ hx =>
    mem_Iic.mpr ((mem_Iic.mp (OMA.Erdos28Endpoint.last_subset hx)).trans (by decide))
  refine ⟨S,bound,?_,?_,?_⟩
  · intro n hn
    by_cases endpt : n=70
    · subst n
      exact ⟨15,by decide +kernel,55,by decide +kernel,rfl⟩
    · exact OMA.Erdos28Endpoint.last_covers n (by omega)
  · intro n hn
    by_cases endpt : n=70
    · subst n
      exact count_at_70.le.trans hg
    · exact (witness_before n (by change n<70; omega)).2.trans (by omega)
  · intro h
    have empty : ((range 70).filter (fun n => 6 ≤ sumRep (S : Set ℕ) n)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨inside,high⟩ := mem_filter.mp hn
      exact (Nat.not_le_of_lt (Nat.lt_succ_of_le (witness_before n (mem_range.mp inside)).2)) high
    have no := h 70 short le_rfl
    simp only [heavy,empty,card_empty,Nat.mul_zero] at no
    omega

/-- The sharp starting index, conditional only on the stated estimate for long prefixes. -/
theorem automatic_iff (g K : ℕ) (hg : 6≤g)
    (large : ∀ L ≥ K, ∀ S : Finset ℕ, S ⊆ Iic L → Cover (S : Set ℕ) L →
      Cap (S : Set ℕ) g L → LongDensity S g K L) :
    (∀ L ≥ K, ∀ S : Finset ℕ, S ⊆ Iic L → Cover (S : Set ℕ) L →
      Cap (S : Set ℕ) g L → Density S g K L) ↔ 71≤K := by
  constructor
  · intro all
    by_contra! short
    obtain ⟨S,sub,cover,cap,miss⟩ := failure_before_71 hg (by omega : K≤70)
    exact miss (all 70 (by omega) S sub cover cap)
  · intro start L kl S sub cover cap
    exact density_of_cover start kl cover (large L kl S sub cover cap)

/-- On these scales the literal H2 cutoff reduces to the unconditional cutoff at the same L. -/
theorem cutoff_iff_unconditional {g K L : ℕ} (start : 71≤K) (kl : K≤L)
    (large : ∀ S : Finset ℕ, S ⊆ Iic L → Cover (S : Set ℕ) L →
      Cap (S : Set ℕ) g L → LongDensity S g K L) :
    CutoffWorks g K L ↔ ∀ S : Finset ℕ, S ⊆ Iic L → Cover (S : Set ℕ) L →
      ∃ n ≤ L, g < sumRep (S : Set ℕ) n := by
  constructor
  · intro h S sub cover
    by_contra! cap
    obtain ⟨n,hn,peak⟩ := h S sub cover (density_of_cover start kl cover (large S sub cover cap))
    exact peak.not_ge (cap n hn)
  · intro h S sub cover _
    exact h S sub cover

/-- For a fixed cap, the same cap occurs in the exact-basis assertion.
Compactness is supplied by the published finite-prefix transfer. -/
theorem fixed_cap_iff {g K : ℕ} (start : 71≤K)
    (large : ∀ L ≥ K, ∀ S : Finset ℕ, S ⊆ Iic L → Cover (S : Set ℕ) L →
      Cap (S : Set ℕ) g L → LongDensity S g K L) :
    AtScale g K ↔ ∀ A : Set ℕ, (∀ n, ∃ a ∈ A, ∃ b ∈ A, a+b=n) →
      ∃ n, g < sumRep A n := by
  constructor
  · rintro ⟨L,kl,test⟩ A basis
    have cov : Cover A L := fun n _ => basis n
    obtain ⟨n,hn,peak⟩ := (cutoff_iff_unconditional start kl (large L kl)).mp test
      (truncation A L) (filter_subset ..) (covered_truncation cov)
    exact ⟨n,truncated_count A hn ▸ peak⟩
  · intro basis
    have finiteBound : ∃ M, ∀ S : Finset ℕ, S ⊆ Iic M → Cover (S : Set ℕ) M →
        ∃ n ≤ M, g < sumRep (S : Set ℕ) n := by
      by_contra absent
      obtain ⟨A,cover,cap⟩ := OMA.Erdos28DensityTransfer.infinite_counterexample g absent
      obtain ⟨n,peak⟩ := basis A cover
      exact peak.not_ge (cap n)
    obtain ⟨M,obstruction⟩ := finiteBound
    exact ⟨max K M,le_max_left ..,cutoff_of_unconditional_bound K obstruction⟩

end Astra.Erdos28.CappedWindows.FirstSix
