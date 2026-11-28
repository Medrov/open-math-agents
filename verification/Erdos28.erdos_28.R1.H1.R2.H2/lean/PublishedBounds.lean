import Equivalence
import OMAReductions.R_Erdos28_erdos_28_R1_H1_R1

/-!
Borwein, Choi and Chu, Math. Comp. 75 (2006), §3, Table 1, report maximum
degrees 264 and 328 at ordered caps six and seven. The numerical table
entries are explicit hypotheses here. The transfer from degree to prefix
is @anmolspace's theorem in Left to Solve #5979.
-/

namespace Astra.Erdos28

open AdditiveCombinatorics Finset

/-- The maximum exponent of an eligible zero-one polynomial is at most D. -/
def DegreeBound (cap D : ℕ) : Prop :=
  ∀ (d : ℕ) (T : Finset ℕ), d ∈ T → T ⊆ Iic d →
    (∀ n ≤ d, ∃ a ∈ T, ∃ b ∈ T, a + b = n) →
    (∀ n, sumRep (T : Set ℕ) n ≤ cap) → d ≤ D

theorem cutoff_of_degree_table {cap D g : ℕ} (hg : g ≤ cap) (hcap : 2 ≤ cap)
    (table : DegreeBound cap D) (K : ℕ) : CutoffWorks g K (max K (2 * D + 1)) := by
  apply cutoff_of_unconditional_bound
  intro S hS cover
  obtain ⟨n, hn, big⟩ :=
    OMA.Erdos28Transfer.obstruction_of_degree_bound cap D hcap table S hS cover
  exact ⟨n, hn, hg.trans_lt big⟩

theorem cutoff_529_of_table_six (table : DegreeBound 6 264) (K : ℕ) :
    CutoffWorks 6 K (max K 529) :=
  cutoff_of_degree_table le_rfl (by decide) table K

theorem cutoff_657_of_table_seven (table : DegreeBound 7 328) {g : ℕ} (hg : g ≤ 7) (K : ℕ) :
    CutoffWorks g K (max K 657) :=
  cutoff_of_degree_table hg (by decide) table K

end Astra.Erdos28
