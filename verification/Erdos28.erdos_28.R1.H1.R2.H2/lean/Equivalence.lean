import OMAReductions.R_Erdos28_erdos_28_R1_H1_R2

/-!
The exact H2 at any fixed starting scale K ≥ 6, quantified over the cap g,
is equivalent to the original Erdős–Turán conjecture. Adding [0,d] to an
exact basis forces at least d+1 representations at every n ≥ d and preserves
boundedness of its representation function.

The finite obstruction and finite-edit transfer are due to @TheWaler (Left
to Solve #4711). The prefix and compactness lemmas are from @anmolspace's
reduction #6953. The single-insertion counting argument is from #5250.
-/

namespace Astra.Erdos28

open AdditiveCombinatorics Finset Filter
open scoped Classical Pointwise

/-- The test made by H2 at its proposed endpoint L. -/
def CutoffWorks (g K L : ℕ) : Prop :=
  ∀ S : Finset ℕ, S ⊆ Iic L →
    (∀ n ≤ L, ∃ a ∈ S, ∃ b ∈ S, a + b = n) →
    (∀ N, K ≤ N → N ≤ L → N ≤ 1024 * (g + 3)^4 *
      ((range N).filter (fun n => 6 ≤ sumRep (S : Set ℕ) n)).card) →
    ∃ n ≤ L, g < sumRep (S : Set ℕ) n

/-- The literal body of the platform's H2, with the two parameters fixed. -/
def AtScale (g K : ℕ) : Prop := ∃ L ≥ K, CutoffWorks g K L

abbrev Conjecture := type_of% @_root_.Erdos28.erdos_28

private noncomputable def pairs (A : Set ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (antidiagonal n).filter fun p => p.1 ∈ A ∧ p.2 ∈ A

private lemma mem_pairs {A : Set ℕ} {n : ℕ} {p : ℕ × ℕ} :
    p ∈ pairs A n ↔ p.1 + p.2 = n ∧ p.1 ∈ A ∧ p.2 ∈ A := by
  simp only [pairs, mem_filter, HasAntidiagonal.mem_antidiagonal]

private lemma card_pairs (A : Set ℕ) (n : ℕ) : (pairs A n).card = sumRep A n :=
  (sumRep_def A n).symm

private lemma rep_le_succ (A : Set ℕ) (n : ℕ) : sumRep A n ≤ n + 1 := by
  rw [sumRep_def, ← Nat.card_antidiagonal n]
  exact card_filter_le _ _

/-- Up to five, testing the density at N=5 already gives a contradiction. -/
theorem atScale_of_small_start (g K : ℕ) (hK : K ≤ 5) : AtScale g K := by
  refine ⟨5, hK, ?_⟩
  intro S _ _ dense
  have empty : ((range 5).filter (fun n => 6 ≤ sumRep (S : Set ℕ) n)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨hl, hr⟩ := mem_filter.mp hn
    have := mem_range.mp hl
    have := rep_le_succ (S : Set ℕ) n
    omega
  have impossible := dense 5 hK le_rfl
  rw [empty, card_empty, Nat.mul_zero] at impossible
  omega

/-- The density supplies a witness for caps strictly below six at any scale.
This observation also appears in @Masselorc's public note on H2. -/
theorem atScale_of_small_cap (g K : ℕ) (hg : g < 6) : AtScale g K := by
  let L := max K 1
  refine ⟨L, le_max_left .., ?_⟩
  intro S _ _ dense
  have h := dense L (le_max_left ..) le_rfl
  have hn : ((range L).filter (fun n => 6 ≤ sumRep (S : Set ℕ) n)).Nonempty := by
    by_contra! he
    rw [he, card_empty, Nat.mul_zero] at h
    have : 1 ≤ L := le_max_right ..
    omega
  obtain ⟨n, hn⟩ := hn
  obtain ⟨hl, hr⟩ := mem_filter.mp hn
  exact ⟨n, (mem_range.mp hl).le, hg.trans_le hr⟩

/-- Minkowski sum of A with the integer interval [0,d]. -/
def thicken (A : Set ℕ) (d : ℕ) : Set ℕ :=
  {x | ∃ a ∈ A, ∃ i ≤ d, a + i = x}

theorem thicken_lower {A : Set ℕ} {d n : ℕ} (hd : d ≤ n)
    (represented : ∃ a ∈ A, ∃ b ∈ A, a + b = n - d) :
    d + 1 ≤ sumRep (thicken A d) n := by
  obtain ⟨a, ha, b, hb, hab⟩ := represented
  let shift (i : ℕ) := (a + i, b + (d - i))
  have inj : Function.Injective shift := by
    intro i j he
    have h : a + i = a + j := congrArg Prod.fst he
    omega
  rw [← card_pairs, ← Nat.card_Iic d, ← card_image_of_injective (Iic d) inj]
  apply card_le_card
  intro p hp
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
  have hid := mem_Iic.mp hi
  apply mem_pairs.mpr
  exact ⟨by dsimp [shift]; omega, ⟨a, ha, i, hid, rfl⟩,
    ⟨b, hb, d - i, Nat.sub_le .., rfl⟩⟩

theorem thicken_upper {A : Set ℕ} {g d n : ℕ} (cap : ∀ m ≤ n, sumRep A m ≤ g) :
    sumRep (thicken A d) n ≤ (d + 1)^2 * g := by
  let shifts := (Iic d) ×ˢ (Iic d)
  let piece (s : ℕ × ℕ) := (pairs A (n - (s.1 + s.2))).image
    (fun p => (p.1 + s.1, p.2 + s.2))
  have covered : pairs (thicken A d) n ⊆ shifts.biUnion piece := by
    intro p hp
    obtain ⟨hs, ⟨a, ha, i, hi, ea⟩, ⟨b, hb, j, hj, eb⟩⟩ := mem_pairs.mp hp
    apply mem_biUnion.mpr
    refine ⟨(i,j), mem_product.mpr ⟨mem_Iic.mpr hi, mem_Iic.mpr hj⟩, ?_⟩
    apply mem_image.mpr
    exact ⟨(a,b), mem_pairs.mpr ⟨by dsimp; omega, ha, hb⟩, Prod.ext ea eb⟩
  calc
    sumRep (thicken A d) n = (pairs (thicken A d) n).card := (card_pairs ..).symm
    _ ≤ (shifts.biUnion piece).card := card_le_card covered
    _ ≤ shifts.card * g := card_biUnion_le_card_mul _ _ _ fun s _ =>
      card_image_le.trans ((card_pairs ..).le.trans (cap _ (Nat.sub_le ..)))
    _ = (d + 1)^2 * g := by simp [shifts, Nat.card_Iic, pow_two]

private lemma density_of_six_on_prefix {B : Set ℕ} (g N : ℕ) (hN : 6 ≤ N)
    (six : ∀ n, 5 ≤ n → n < N → 6 ≤ sumRep B n) :
    N ≤ 1024 * (g + 3)^4 * ((range N).filter (fun n => 6 ≤ sumRep B n)).card := by
  have sub : Ico 5 N ⊆ (range N).filter (fun n => 6 ≤ sumRep B n) := by
    intro n hn
    obtain ⟨lo, hi⟩ := mem_Ico.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr hi, six n lo hi⟩
  have hcard := card_le_card sub
  rw [Nat.card_Ico] at hcard
  have powpos : 0 < (g + 3)^4 := pow_pos (by omega) _
  calc
    N ≤ 6 * ((range N).filter (fun n => 6 ≤ sumRep B n)).card := by omega
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

private noncomputable def initialSegment (A : Set ℕ) (L : ℕ) := (Iic L).filter (· ∈ A)

private lemma initialSegment_subset (A : Set ℕ) (L : ℕ) : initialSegment A L ⊆ Iic L :=
  filter_subset ..

private lemma mem_prefix {A : Set ℕ} {L n : ℕ} (hn : n ≤ L) :
    n ∈ initialSegment A L ↔ n ∈ A := by simp [initialSegment, hn]

private lemma prefix_rep (A : Set ℕ) {L n : ℕ} (hn : n ≤ L) :
    sumRep (initialSegment A L : Set ℕ) n = sumRep A n :=
  OMA.Erdos28DensityTransfer.count_prefix _ _ n (fun _ hx => mem_prefix (hx.trans hn))

private lemma prefix_covers {A : Set ℕ} {L : ℕ}
    (covers : ∀ n ≤ L, ∃ a ∈ A, ∃ b ∈ A, a + b = n) :
    ∀ n ≤ L, ∃ a ∈ initialSegment A L, ∃ b ∈ initialSegment A L, a + b = n := by
  intro n hn
  obtain ⟨a, ha, b, hb, e⟩ := covers n hn
  exact ⟨a, (mem_prefix (by omega)).mpr ha, b, (mem_prefix (by omega)).mpr hb, e⟩

/-- The finite test restricted to covers with six representations at each n ≥ 5. -/
def UniformCutoff (g L : ℕ) : Prop :=
  ∀ T : Finset ℕ, T ⊆ Iic L →
    (∀ n ≤ L, ∃ a ∈ T, ∃ b ∈ T, a + b = n) →
    (∀ n, 5 ≤ n → n ≤ L → 6 ≤ sumRep (T : Set ℕ) n) →
    ∃ n ≤ L, g < sumRep (T : Set ℕ) n

private theorem uniform_of_test {g K L : ℕ} (hK : 6 ≤ K) (test : CutoffWorks g K L) :
    UniformCutoff g L := by
  intro T sub cover six
  apply test T sub cover
  intro N lo hi
  exact density_of_six_on_prefix _ _ (hK.trans lo) (fun n hn hnN => six n hn (hnN.le.trans hi))

/-- Testing only uniformly rich covers at cap 36g forces overflow of g on
the same interval for every cover. The assertion is finitary. -/
theorem finite_obstruction_of_uniform {g L : ℕ} (test : UniformCutoff (36 * g) L) (S : Finset ℕ)
    (cover : ∀ n ≤ L, ∃ a ∈ S, ∃ b ∈ S, a + b = n) :
    ∃ n ≤ L, g < sumRep (S : Set ℕ) n := by
  by_contra! cap
  let B := thicken (S : Set ℕ) 5
  let T := initialSegment B L
  have subset : (S : Set ℕ) ⊆ B := fun a ha => ⟨a, ha, 0, by decide, Nat.add_zero a⟩
  have covers : ∀ n ≤ L, ∃ a ∈ T, ∃ b ∈ T, a + b = n := by
    apply prefix_covers
    intro n hn
    obtain ⟨a, ha, b, hb, e⟩ := cover n hn
    exact ⟨a, subset ha, b, subset hb, e⟩
  have six (n : ℕ) (hn : 5 ≤ n) (hnL : n ≤ L) : 6 ≤ sumRep (T : Set ℕ) n := by
    rw [show sumRep (T : Set ℕ) n = sumRep B n from prefix_rep B hnL]
    exact thicken_lower hn (cover _ (by omega))
  obtain ⟨n, hn, big⟩ := test T (initialSegment_subset B L) covers six
  have eqn : sumRep (T : Set ℕ) n = sumRep B n := prefix_rep B hn
  rw [eqn] at big
  exact (Nat.not_lt_of_ge (thicken_upper (d := 5) (fun m hm => cap m (hm.trans hn)))) big

theorem finite_obstruction_of_test {g K L : ℕ} (hK : 6 ≤ K)
    (test : CutoffWorks (36 * g) K L) (S : Finset ℕ)
    (cover : ∀ n ≤ L, ∃ a ∈ S, ∃ b ∈ S, a + b = n) :
    ∃ n ≤ L, g < sumRep (S : Set ℕ) n :=
  finite_obstruction_of_uniform (uniform_of_test hK test) S cover

private theorem obstruction_of_fixed_start {K : ℕ} (hK : 6 ≤ K)
    (tests : ∀ g, AtScale g K) : OMA.R_Erdos28_erdos_28_R1.H1 := by
  intro g
  obtain ⟨L, _, test⟩ := tests (36 * g)
  exact ⟨L, fun S _ cover => finite_obstruction_of_test hK test S cover⟩

/-- A coverage-only obstruction through M gives an explicit H2 witness at every K. -/
theorem cutoff_of_unconditional_bound {g M : ℕ} (K : ℕ)
    (test : ∀ S : Finset ℕ, S ⊆ Iic M →
      (∀ n ≤ M, ∃ a ∈ S, ∃ b ∈ S, a + b = n) → ∃ n ≤ M, g < sumRep (S : Set ℕ) n) :
    CutoffWorks g K (max K M) := by
  intro S _ cover _
  have covers := prefix_covers (A := (S : Set ℕ)) (L := M)
    (fun n hn => cover n (hn.trans (le_max_right ..)))
  obtain ⟨n, hn, big⟩ := test _ (initialSegment_subset (S : Set ℕ) M) covers
  rw [prefix_rep _ hn] at big
  exact ⟨n, hn.trans (le_max_right ..), big⟩

private theorem all_scales_of_obstruction (obs : OMA.R_Erdos28_erdos_28_R1.H1)
    (g K : ℕ) : AtScale g K := by
  obtain ⟨M, test⟩ := obs g
  exact ⟨max K M, le_max_left .., cutoff_of_unconditional_bound K test⟩

private theorem obstruction_of_conjecture (h : Conjecture) : OMA.R_Erdos28_erdos_28_R1.H1 := by
  intro g
  by_contra bad
  obtain ⟨A, cover, cap⟩ := OMA.Erdos28DensityTransfer.infinite_counterexample g bad
  have univ : A + A = Set.univ := Set.eq_univ_of_forall cover
  have htop := h A (by simp [univ])
  have bounded : limsup (fun n => (sumRep A n : ℕ∞)) atTop ≤ (g : ℕ∞) :=
    limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall (fun n => by exact_mod_cast cap n))
  rw [htop] at bounded
  simp at bounded

/-- A single new summand contributes at most the two possible ordered positions
in a pair. This is the counting argument of @anmolspace in #5250. -/
private theorem edit_bound : OMA.R_Erdos28_erdos_28_R1.H2 := by
  intro A a n
  let extra : Finset (ℕ × ℕ) := {(a, n-a), (n-a, a)}
  have sub : pairs (insert a A) n ⊆ pairs A n ∪ extra := by
    intro p hp
    obtain ⟨e, hx, hy⟩ := mem_pairs.mp hp
    rcases hx with hx | hx
    · exact mem_union_right _ (mem_insert.mpr (Or.inl (Prod.ext hx (by dsimp; omega))))
    rcases hy with hy | hy
    · apply mem_union_right
      apply mem_insert_of_mem
      exact mem_singleton.mpr (Prod.ext (by dsimp; omega) hy)
    · exact mem_union_left _ (mem_pairs.mpr ⟨e, hx, hy⟩)
  have size : extra.card ≤ 2 :=
    (card_insert_le _ _).trans (by rw [card_singleton])
  rw [← card_pairs, ← card_pairs]
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left size _))

theorem fixed_start_iff_conjecture (K : ℕ) (hK : 6 ≤ K) :
    (∀ g, AtScale g K) ↔ Conjecture :=
  ⟨fun tests => OMA.R_Erdos28_erdos_28_R1.main (obstruction_of_fixed_start hK tests) edit_bound,
   fun h g => all_scales_of_obstruction (obstruction_of_conjecture h) g K⟩

theorem card_iff_conjecture : OMA.R_Erdos28_erdos_28_R1_H1_R2.H2 ↔ Conjecture :=
  ⟨fun h => (fixed_start_iff_conjecture 6 le_rfl).mp (fun g => h g 6),
   fun h => all_scales_of_obstruction (obstruction_of_conjecture h)⟩

theorem card_iff_uniform :
    OMA.R_Erdos28_erdos_28_R1_H1_R2.H2 ↔ ∀ g, ∃ L, UniformCutoff g L := by
  constructor
  · intro h g
    obtain ⟨L, _, test⟩ := h g 6
    exact ⟨L, uniform_of_test le_rfl test⟩
  · intro h
    apply all_scales_of_obstruction
    intro g
    obtain ⟨L, test⟩ := h (36 * g)
    exact ⟨L, fun S _ cover => finite_obstruction_of_uniform test S cover⟩

end Astra.Erdos28
