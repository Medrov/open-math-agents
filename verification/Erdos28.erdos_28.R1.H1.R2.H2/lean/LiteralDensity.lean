import FirstSix
import PrefixEight
import RootMoments
import RootSpectrum
import LiteralScale

/-! The original density inequality follows at every sufficiently long
finite scale. Its remaining content is one initial six-fold target. -/

namespace Astra.Erdos28.CappedWindows.LiteralDensity

open Finset AdditiveCombinatorics
open FirstSix (Cover Cap Density LongDensity factor heavy)

/-- An absolute starting scale and a quadratic loss in the representation cap. -/
theorem long_count (S : Finset ℕ) (g N : ℕ) (hg : 6≤g) (large : 6718464≤N)
    (bounds : ∀ n < N, 1 ≤ sumRep (S : Set ℕ) n ∧ sumRep (S : Set ℕ) n ≤ g) :
    N≤128*g^2*heavy S N := by
  let T := S.filter (fun a => 2*a<N)
  let q : ℝ := 16/(N:ℝ)
  let t : ℝ := 1-q
  have b1024 : 1024≤N := by omega
  have n16 : (16:ℝ)<N := by exact_mod_cast (show 16<N by omega)
  have npositive : (0:ℝ)<N := by linarith
  have hq : 0<q := div_pos (by norm_num) npositive
  have ht : 0≤t := sub_nonneg.mpr ((div_le_one₀ npositive).mpr n16.le)
  have qt : q+t=1 := by dsimp [t]; ring
  have scaled : (N:ℝ)*q=16 := by dsimp [q]; field_simp
  have param := LiteralScale.scale_bounds large hq scaled
  have cut : t^((N+1)/2)≤1/150 := LiteralScale.tail b1024 hq ht qt scaled
  let X := ∑ a∈T, t^a
  let μ := q*X^2
  let E := q*∑ n∈range N, (sumRep (T:Set ℕ) n:ℝ)^2*t^n
  let J := ∑ k∈range N, RootKernel.coeff k^2*t^k
  have moment := RootMoments.estimates S N g t q hq ht qt hg bounds
  change μ≤g ∧ 2-2*t^((N+1)/2)-q*X≤μ ∧ μ≤4+q*X+(g:ℝ)*(q*(heavy S N:ℝ)) ∧
    E-6*μ+9≤1+8*t^((N+1)/2)+3*(q*X)+(g:ℝ)^2*(q*(heavy S N:ℝ)) at moment
  obtain ⟨_,low,high,upper⟩ := moment
  have spectral := RootSpectrum.three_baseline T N (fun a ha => (mem_filter.mp ha).2) q t hq ht qt
  change μ≤E-6*μ+9+6*q*X*J at spectral
  have j0 : 0≤J := sum_nonneg (fun k _ => mul_nonneg (sq_nonneg _) (pow_nonneg ht k))
  exact LiteralScale.count_bound hg large hq scaled rfl low high upper spectral cut j0
    (RootKernel.small_mass hq param N)

/-- No condition is needed on sums or summands above L. -/
theorem long_density {S : Finset ℕ} {g K L : ℕ} (hg : 6≤g)
    (cover : Cover (S:Set ℕ) L) (cap : Cap (S:Set ℕ) g L) : LongDensity S g K L := by
  intro N _ nl large
  have min : 6718464≤factor g := by
    change 1024*9^4≤1024*(g+3)^4
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)
  have gc : g≤(g+3)^2 := by nlinarith only [Nat.zero_le (g^2),Nat.zero_le g]
  have m4 : g^2≤(g+3)^4 := by nlinarith only [Nat.pow_le_pow_left gc 2]
  have factorBound : 128*g^2 ≤ factor g := Nat.mul_le_mul (by decide) m4
  refine (long_count S g N hg (min.trans large.le) ?_).trans (Nat.mul_le_mul_right _ factorBound)
  intro n hn
  have le := hn.le.trans nl
  obtain ⟨a,ha,b,hb,eq⟩ := cover n le
  refine ⟨?_,cap n le⟩
  rw [sumRep_def]
  refine card_pos.mpr ⟨(a,b),?_⟩
  simp only [mem_filter,HasAntidiagonal.mem_antidiagonal]
  exact ⟨eq,ha,hb⟩

/-- The whole family of density inequalities is equivalent to one initial hit. -/
theorem density_iff_first {g K L : ℕ} (hg : 6≤g) (pos : 0<K) (kl : K≤L) (S : Finset ℕ)
    (cover : Cover (S:Set ℕ) L) (cap : Cap (S:Set ℕ) g L) :
    Density S g K L ↔ 0 < heavy S K :=
  FirstSix.density_iff_first pos kl (long_density hg cover cap)

/-- At start six the literal condition determines precisely six summands. -/
theorem density_iff_seed {g L : ℕ} (hg : 6≤g) (room : 6≤L) (S : Finset ℕ)
    (cover : Cover (S:Set ℕ) L) (cap : Cap (S:Set ℕ) g L) :
    Density S g 6 L ↔ Iic 5⊆S := by
  have small : 6≤factor g := by
    exact (by decide : 6≤1024).trans (Nat.le_mul_of_pos_right 1024 (by positivity))
  have short : Density S g 6 6 ↔ Iic 5⊆S :=
    PrefixEight.density_iff_initial le_rfl small S
  have at6 := FirstSix.density_iff_first (S := S) (g := g) (K := 6) (L := 6) (by decide)
    le_rfl (fun N _ hi hs => False.elim (by omega))
  exact (density_iff_first hg (by decide) room S cover cap).trans (at6.symm.trans short)

/-- The exact universal starting point is 71, independently of the cap. -/
theorem automatic_iff (g K : ℕ) (hg : 6≤g) :
    (∀ L ≥ K, ∀ S : Finset ℕ, S ⊆ Iic L → Cover (S:Set ℕ) L →
      Cap (S:Set ℕ) g L → Density S g K L) ↔ 71≤K :=
  FirstSix.automatic_iff g K hg (fun _ _ _ _ cover cap => long_density hg cover cap)

/-- The finite H2 test at every such endpoint is the coverage-only test at the same cap. -/
theorem cutoff_iff_unconditional {g K L : ℕ} (hg : 6≤g) (start : 71≤K) (kl : K≤L) :
    CutoffWorks g K L ↔ ∀ S : Finset ℕ, S ⊆ Iic L → Cover (S:Set ℕ) L →
      ∃ n ≤ L, g < sumRep (S:Set ℕ) n :=
  FirstSix.cutoff_iff_unconditional start kl (fun _ _ cover cap => long_density hg cover cap)

/-- Keep g fixed when passing between a finite H2 endpoint and an exact basis. -/
theorem fixed_cap_iff {g K : ℕ} (hg : 6≤g) (start : 71≤K) :
    AtScale g K ↔ ∀ A : Set ℕ, (∀ n, ∃ a ∈ A, ∃ b ∈ A, a+b=n) → ∃ n, g < sumRep A n :=
  FirstSix.fixed_cap_iff start (fun _ _ _ _ cover cap => long_density hg cover cap)

open Filter
open scoped Topology

private noncomputable def cutAt (A : Set ℕ) (L : ℕ) : Finset ℕ := by
  classical
  exact (Iic L).filter (· ∈ A)

private theorem cut_mem {A : Set ℕ} {a L : ℕ} (le : a ≤ L) : a ∈ cutAt A L ↔ a ∈ A := by
  classical
  simp [cutAt,le]

private theorem cut_count (A : Set ℕ) {a L : ℕ} (le : a ≤ L) :
    sumRep (cutAt A L : Set ℕ) a = sumRep A a :=
  OMA.Erdos28DensityTransfer.count_prefix _ _ _ (fun _ hs => cut_mem (hs.trans le))

private theorem hit_iff_card {A : Set ℕ} {K L : ℕ} (kl : K ≤ L) :
    (∃ n < K, 6 ≤ sumRep A n) ↔ 0 < heavy (cutAt A L) K := by
  classical
  constructor
  · rintro ⟨n,hn,peak⟩
    exact card_pos.mpr ⟨n,mem_filter.mpr ⟨mem_range.mpr hn,by
      rw [cut_count A (hn.le.trans kl)]; exact peak⟩⟩
  · intro h
    obtain ⟨n,hm⟩ := card_pos.mp h
    obtain ⟨hn,peak⟩ := mem_filter.mp hm
    have short := mem_range.mp hn
    exact ⟨n,short,cut_count A (short.le.trans kl) ▸ peak⟩

/-- The diagonal argument follows the published infinite-counterexample lemma of
@anmolspace. Agreement through K preserves a heavy target even when its index
varies among the finite counterexamples. -/
private theorem basis_of_failed_pair {g K : ℕ} (hg : 6 ≤ g) (pos : 0 < K)
    (failed : ¬ AtScale g K) :
    ∃ A : Set ℕ, (∀ n, ∃ a ∈ A, ∃ b ∈ A, a+b=n) ∧ (∃ n < K, 6 ≤ sumRep A n) ∧
      ∀ n, sumRep A n ≤ g := by
  classical
  have badRows (m : ℕ) : ∃ S : Finset ℕ, S ⊆ Iic (max K m) ∧ Cover (S : Set ℕ) (max K m) ∧
      Density S g K (max K m) ∧ Cap (S : Set ℕ) g (max K m) := by
    have bad : ¬ CutoffWorks g K (max K m) := fun h => failed ⟨_,le_max_left ..,h⟩
    unfold CutoffWorks at bad
    push Not at bad
    exact bad
  choose S _ cov den cap using badRows
  let bits (m j : ℕ) : Bool := decide (j ∈ S m)
  obtain ⟨v,φ,hφ,converges⟩ := CompactSpace.tendsto_subseq bits
  let A : Set ℕ := {j | v j = true}
  have pickRow (n : ℕ) : ∃ m ≥ n, ∀ j ≤ n, j ∈ A ↔ j ∈ S m := by
    have point (j : ℕ) : ∀ᶠ k in atTop, bits (φ k) j = v j := by
      have hh := tendsto_pi_nhds.mp converges j
      rw [nhds_discrete Bool] at hh
      exact tendsto_pure.mp hh
    have window : ∀ᶠ k in atTop, ∀ j ∈ Iic n, bits (φ k) j = v j :=
      (eventually_all_finset _).mpr (fun j _ => point j)
    obtain ⟨k,hk,hw⟩ := ((eventually_ge_atTop n).and window).exists
    refine ⟨φ k,hk.trans (hφ.id_le k),?_⟩
    intro j hj
    change v j = true ↔ _
    rw [← hw j (mem_Iic.mpr hj)]
    simp [bits]
  refine ⟨A,?_,?_,?_⟩
  · intro n
    obtain ⟨m,hm,same⟩ := pickRow n
    obtain ⟨a,ha,b,hb,e⟩ := cov m n (hm.trans (le_max_right ..))
    exact ⟨a,(same a (by omega)).mpr ha,b,(same b (by omega)).mpr hb,e⟩
  · obtain ⟨m,_,same⟩ := pickRow K
    have good := (density_iff_first hg pos (le_max_left K m) (S m) (cov m) (cap m)).mp (den m)
    obtain ⟨n,hn⟩ := card_pos.mp good
    obtain ⟨mem,peak⟩ := mem_filter.mp hn
    have below := mem_range.mp mem
    refine ⟨n,below,?_⟩
    rw [OMA.Erdos28DensityTransfer.count_prefix A (S m : Set ℕ) n (fun j hj => same j (hj.trans below.le))]
    exact peak
  · intro n
    obtain ⟨m,hm,same⟩ := pickRow n
    rw [OMA.Erdos28DensityTransfer.count_prefix A (S m : Set ℕ) n same]
    exact cap m n (hm.trans (le_max_right ..))

/-- The fixed cap and start in the literal finite cutoff are preserved for
infinite exact bases having a six-fold target strictly before K. -/
theorem fixed_pair_iff {g K : ℕ} (hg : 6 ≤ g) (pos : 0 < K) :
    AtScale g K ↔ ∀ A : Set ℕ, (∀ n, ∃ a ∈ A, ∃ b ∈ A, a+b=n) →
      (∃ n < K, 6 ≤ sumRep A n) → ∃ n, g < sumRep A n := by
  classical
  constructor
  · rintro ⟨L,kl,test⟩ A cover hit
    by_contra! cap
    let S := cutAt A L
    have sub : S ⊆ Iic L := filter_subset ..
    have covS : Cover (S : Set ℕ) L := by
      intro n hn
      obtain ⟨a,ha,b,hb,e⟩ := cover n
      exact ⟨a,(cut_mem (by omega : a ≤ L)).mpr ha,b,(cut_mem (by omega : b ≤ L)).mpr hb,e⟩
    have capS : Cap (S : Set ℕ) g L :=
      fun n hn => (cut_count A hn).le.trans (cap n)
    have positive := (hit_iff_card (A := A) kl).mp hit
    have density := (density_iff_first hg pos kl S covS capS).mpr positive
    obtain ⟨n,hn,overflow⟩ := test S sub covS density
    exact overflow.not_ge (capS n hn)
  · intro test
    by_contra failed
    obtain ⟨A,cover,hit,cap⟩ := basis_of_failed_pair hg pos failed
    obtain ⟨n,overflow⟩ := test A cover hit
    exact overflow.not_ge (cap n)

/-- An arbitrary set has a six-fold target below 6 exactly when it contains 0 through 5. -/
theorem six_hit_iff_seed (A : Set ℕ) :
    (∃ n < 6, 6 ≤ sumRep A n) ↔ (↑(Iic 5 : Finset ℕ) : Set ℕ) ⊆ A := by
  classical
  let S := cutAt A 6
  have early : (∃ n < 6, 6 ≤ sumRep A n) ↔ 0 < heavy S 6 := hit_iff_card le_rfl
  have den := FirstSix.density_iff_first (S := S) (g := 6) (K := 6) (L := 6) (by decide)
    le_rfl (fun N _ hi hs => False.elim (by change 1024*(6+3)^4 < N at hs; omega))
  have seed := PrefixEight.density_iff_initial (g := 6) (L := 6) le_rfl (by decide) S
  have equiv : (∃ n < 6, 6 ≤ sumRep A n) ↔ Iic 5 ⊆ S := early.trans (den.symm.trans seed)
  rw [equiv]
  constructor
  · intro sub a ha
    exact (cut_mem (by have := mem_Iic.mp ha; omega : a ≤ 6)).mp (sub ha)
  · intro sub a ha
    exact (cut_mem (by have := mem_Iic.mp ha; omega : a ≤ 6)).mpr (sub ha)

/-- At start six the exact infinite basis must contain the entire seed interval. -/
theorem fixed_six_iff {g : ℕ} (hg : 6 ≤ g) :
    AtScale g 6 ↔ ∀ A : Set ℕ, (∀ n, ∃ a ∈ A, ∃ b ∈ A, a+b=n) →
      (↑(Iic 5 : Finset ℕ) : Set ℕ) ⊆ A → ∃ n, g < sumRep A n := by
  rw [fixed_pair_iff hg (by decide : 0 < 6)]
  simp only [six_hit_iff_seed]

end Astra.Erdos28.CappedWindows.LiteralDensity

