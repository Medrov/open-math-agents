import PrefixEight

/-!
# A finite global-cap obstruction for the test starting at six

The implication uses the test at N=6 to force 0 through 5, then restricts
to a prefix [0,m]. All sums of that restriction lie in [0,2m]. The finite
obstruction itself is an explicit hypothesis. The density equivalence is
from the PrefixEight module, and monotonicity from @TheWaler's reduction #4711.
-/

namespace Astra.Erdos28.CapSixBridge

open Finset AdditiveCombinatorics

/-- The search covers every target through m and checks overflows through L. -/
def BoundedObstruction (g m L : ℕ) : Prop :=
  ∀ T : Finset ℕ, T ⊆ Iic m → Iic 5 ⊆ T →
    (∀ n ≤ m, ∃ a ∈ T, ∃ b ∈ T, a+b=n) →
    ∃ n ≤ L, g < sumRep (T : Set ℕ) n

/-- A search that checks every possibly nonzero coefficient of every row. -/
abbrev PrefixObstruction (g m : ℕ) := BoundedObstruction g m (2*m)

/-- Testing density just at N=6 forces every one of the six initial summands. -/
theorem initial_of_density_at_six (g : ℕ) (S : Finset ℕ)
    (atSix : 6 ≤ 1024*(g+3)^4*((range 6).filter
      (fun n => 6 ≤ sumRep (S : Set ℕ) n)).card) : Iic 5 ⊆ S := by
  have short : 6 ≤ 1024*(g+3)^4 := by
    have pos : 0 < (g+3)^4 := pow_pos (by omega) _
    omega
  apply (PrefixEight.density_iff_initial le_rfl short S).mp
  intro N low high
  have eq : N=6 := by omega
  simpa only [eq] using atSix

/-- A finite set through m has no ordered two-sums above 2m. -/
theorem rep_zero_above_double {T : Finset ℕ} {m n : ℕ} (sub : T ⊆ Iic m) (above : 2*m < n) :
    sumRep (T : Set ℕ) n = 0 := by
  classical
  rw [sumRep_def,card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨a,b⟩ hp
  simp only [mem_filter,mem_coe,HasAntidiagonal.mem_antidiagonal] at hp
  obtain ⟨eq,ha,hb⟩ := hp
  have al := mem_Iic.mp (sub ha)
  have bl := mem_Iic.mp (sub hb)
  omega

/-- The bounded sweep of coefficients and a cap on every natural target
give exactly the same finite problem. -/
theorem obstruction_iff_no_capped_cover (g m : ℕ) :
    PrefixObstruction g m ↔
      ¬ ∃ T : Finset ℕ, T ⊆ Iic m ∧ Iic 5 ⊆ T ∧
        (∀ n ≤ m, ∃ a ∈ T, ∃ b ∈ T, a+b=n) ∧
        ∀ n, sumRep (T : Set ℕ) n ≤ g := by
  constructor
  · rintro test ⟨T,sub,start,cover,cap⟩
    obtain ⟨n,_,big⟩ := test T sub start cover
    exact big.not_ge (cap n)
  · intro no T sub start cover
    by_contra! small
    apply no
    refine ⟨T,sub,start,cover,?_⟩
    intro n
    by_cases hn : n ≤ 2*m
    · exact small n hn
    · rw [rep_zero_above_double sub (by omega)]
      omega

private theorem prefix_eligible {m : ℕ} (hm : 5 ≤ m)
    (S : Finset ℕ) (start : Iic 5 ⊆ S) (cover : ∀ n ≤ m, ∃ a ∈ S, ∃ b ∈ S, a+b=n) :
    Iic 5 ⊆ S ∩ Iic m ∧ ∀ n ≤ m, ∃ a ∈ S ∩ Iic m, ∃ b ∈ S ∩ Iic m, a+b=n := by
  refine ⟨fun _ h => mem_inter.mpr ⟨start h,mem_Iic.mpr ((mem_Iic.mp h).trans hm)⟩,?_⟩
  intro n hn
  obtain ⟨a,ha,b,hb,e⟩ := cover n hn
  exact ⟨a,mem_inter.mpr ⟨ha,mem_Iic.mpr (by omega)⟩,
    b,mem_inter.mpr ⟨hb,mem_Iic.mpr (by omega)⟩,e⟩

/-- Restrict any candidate to [0,m], apply the obstruction, then compare
the original representation counts to those of the restriction. -/
theorem overflow_of_prefix_obstruction {g m : ℕ} (hm : 5 ≤ m) (test : PrefixObstruction g m)
    (S : Finset ℕ) (start : Iic 5 ⊆ S) (cover : ∀ n ≤ m, ∃ a ∈ S, ∃ b ∈ S, a+b=n) :
    ∃ n ≤ 2*m, g < sumRep (S : Set ℕ) n := by
  let T := S ∩ Iic m
  have sub : T ⊆ Iic m := inter_subset_right
  obtain ⟨start',cover'⟩ := prefix_eligible hm S start cover
  obtain ⟨n,hn,big⟩ := test T sub start' cover'
  have mono : sumRep (T : Set ℕ) n ≤ sumRep (S : Set ℕ) n :=
    OMA.R_Erdos28_erdos_28_R1.monotone_count (fun _ h => (mem_inter.mp h).1) n
  exact ⟨n,hn,big.trans_le mono⟩

theorem obstruction_mono {g m k : ℕ} (hm : 5 ≤ m) (h : m ≤ k) (test : PrefixObstruction g m) :
    PrefixObstruction g k := by
  intro S _ start cover
  obtain ⟨n,hn,big⟩ := overflow_of_prefix_obstruction hm test S start
    (fun n hn => cover n (hn.trans h))
  exact ⟨n,hn.trans (Nat.mul_le_mul_left _ h),big⟩

/-- Transfer to the literal finite density test at starting scale six. -/
theorem cutoff_of_prefix_obstruction {g m L : ℕ} (hm : 5 ≤ m) (len : 2*m ≤ L)
    (test : PrefixObstruction g m) : CutoffWorks g 6 L := by
  intro S _ cover density
  have start := initial_of_density_at_six g S (density 6 le_rfl (by omega))
  obtain ⟨n,hn,big⟩ := overflow_of_prefix_obstruction hm test S start
    (fun n hn => cover n (by omega))
  exact ⟨n,hn.trans len,big⟩

/-- A search may give a sharper cutoff L by recording its actual overflow
targets. This implication only requires the coverage interval to lie in [0,L]. -/
theorem cutoff_of_bounded_obstruction {g m L : ℕ} (hm : 6 ≤ m) (inc : m ≤ L)
    (test : BoundedObstruction g m L) : CutoffWorks g 6 L := by
  intro S _ cover density
  have initial := initial_of_density_at_six g S (density 6 le_rfl (hm.trans inc))
  have ⟨start,covers⟩ := prefix_eligible (by omega) S initial (fun n hn => cover n (hn.trans inc))
  obtain ⟨n,hn,big⟩ := test (S ∩ Iic m) inter_subset_right start covers
  have mono : sumRep ((S ∩ Iic m : Finset ℕ) : Set ℕ) n ≤ sumRep (S : Set ℕ) n :=
    OMA.R_Erdos28_erdos_28_R1.monotone_count (fun _ h => (mem_inter.mp h).1) n
  exact ⟨n,hn,big.trans_le mono⟩

abbrev Obstruction270 := PrefixObstruction 6 270

theorem works_540 : Obstruction270 → CutoffWorks 6 6 540 :=
  cutoff_of_prefix_obstruction (by decide : 5 ≤ 270) (by decide : 2*270 ≤ 540)

theorem atScale_six_of_270 (test : Obstruction270) : AtScale 6 6 :=
  ⟨540,by decide,works_540 test⟩

/-- Starting from 0 through 5, inserting 6 overfills target 6. -/
theorem six_absent_of_cap {S : Finset ℕ} (start : Iic 5 ⊆ S)
    (cap : sumRep (S : Set ℕ) 6 ≤ 6) : 6 ∉ S := by
  intro six
  have full (x : ℕ) (h : x ≤ 6) : x ∈ S := by
    obtain lt | rfl := h.lt_or_eq
    · exact start (mem_Iic.mpr (by omega))
    · exact six
  rw [OMA.Erdos28DensityTransfer.count_prefix (S : Set ℕ) Set.univ 6
    (fun x hx => ⟨fun _ => Set.mem_univ _,fun _ => full x hx⟩)] at cap
  simp [sumRep_def] at cap

/-- Every candidate search must choose a first extra summand between 7 and 11. -/
theorem next_summand {S : Finset ℕ} (start : Iic 5 ⊆ S)
    (cap : sumRep (S : Set ℕ) 6 ≤ 6) (cover : ∃ a ∈ S, ∃ b ∈ S, a+b=11) :
    ∃ x ∈ S, x ∈ Icc 7 11 := by
  have miss := six_absent_of_cap start cap
  obtain ⟨a,ha,b,hb,e⟩ := cover
  have a6 : a ≠ 6 := fun h => miss (h ▸ ha)
  have b6 : b ≠ 6 := fun h => miss (h ▸ hb)
  by_cases large : 7 ≤ a
  · exact ⟨a,ha,mem_Icc.mpr ⟨large,by omega⟩⟩
  · exact ⟨b,hb,mem_Icc.mpr ⟨by omega,by omega⟩⟩

/-- Below twice the first undecided index, a hole of a fixed prefix can only
be filled by the complement of one of its already included summands. -/
theorem gap_forces_candidate {P T : Finset ℕ} {q t : ℕ} (short : t < 2*q)
    (fixed : ∀ x ∈ T, x < q → x ∈ P)
    (hole : ¬ ∃ a ∈ P, ∃ b ∈ P, a+b=t)
    (cover : ∃ a ∈ T, ∃ b ∈ T, a+b=t) :
    ∃ a ∈ P, a ≤ t ∧ q ≤ t-a ∧ t-a ∈ T := by
  have one {a b : ℕ} (ha : a ∈ T) (hb : b ∈ T) (e : a+b=t) (early : a < q) :
      ∃ x ∈ P, x ≤ t ∧ q ≤ t-x ∧ t-x ∈ T := by
    have known := fixed a ha early
    have later : q ≤ b := by
      by_contra! small
      exact hole ⟨a,known,b,fixed b hb small,e⟩
    exact ⟨a,known,by omega,by omega,by simpa only [show t-a=b by omega] using hb⟩
  obtain ⟨a,ha,b,hb,e⟩ := cover
  by_cases first : a < q
  · exact one ha hb e first
  · exact one hb ha (by omega) (by omega)

/-- An overflowing node can be checked using only its listed representatives:
four off-diagonal pairs suffice, as do three off-diagonal pairs and a diagonal. -/
theorem overflow_of_pair_witnesses {A : Set ℕ} {n : ℕ} (U : Finset ℕ)
    (witness : ∀ i ∈ U, i < n-i ∧ i ∈ A ∧ n-i ∈ A)
    (enough : 4 ≤ U.card ∨ (3 ≤ U.card ∧ ∃ x ∈ A, x+x=n)) :
    6 < sumRep A n := by
  classical
  let f (i : ℕ) := (i,n-i)
  let g (i : ℕ) := (n-i,i)
  let T := U.image f ∪ U.image g
  let allPairs := (antidiagonal n).filter (fun p : ℕ×ℕ => p.1 ∈ A ∧ p.2 ∈ A)
  have allCard : allPairs.card = sumRep A n := (sumRep_def ..).symm
  have disj : Disjoint (U.image f) (U.image g) := by
    apply disjoint_left.mpr
    rintro p hp hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨j,hj,e⟩ := mem_image.mp hq
    have li := (witness i hi).1
    have lj := (witness j hj).1
    have fst : n-j=i := congrArg Prod.fst e
    have snd : j=n-i := congrArg Prod.snd e
    omega
  have count : T.card = 2*U.card := by
    dsimp [T]
    rw [card_union_of_disjoint disj,
      card_image_of_injective U (show Function.Injective f from fun _ _ e => congrArg Prod.fst e),
      card_image_of_injective U (show Function.Injective g from fun _ _ e => congrArg Prod.snd e)]
    omega
  have sub : T ⊆ allPairs := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨lt,l,r⟩ := witness i hi
      exact mem_filter.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr (show i+(n-i)=n by omega),l,r⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨lt,l,r⟩ := witness i hi
      exact mem_filter.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr (show n-i+i=n by omega),r,l⟩
  rcases enough with four | ⟨three,x,hx,eq⟩
  · have bound := card_le_card sub
    omega
  · have off : (x,x) ∉ T := by
      intro hp
      rcases mem_union.mp hp with h | h
      · obtain ⟨i,hi,e⟩ := mem_image.mp h
        have lt := (witness i hi).1
        have c : i=x := congrArg Prod.fst e
        have d : n-i=x := congrArg Prod.snd e
        omega
      · obtain ⟨i,hi,e⟩ := mem_image.mp h
        have lt := (witness i hi).1
        have c : n-i=x := congrArg Prod.fst e
        have d : i=x := congrArg Prod.snd e
        omega
    have diag : (x,x) ∈ allPairs := mem_filter.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr eq,hx,hx⟩
    have bound := card_le_card (insert_subset diag sub)
    rw [card_insert_of_notMem off] at bound
    omega

/-- A cap of six at e allows at most three summands in [e-5,e]: each
such summand pairs in both orientations with a distinct member of [0,5]. -/
theorem six_block_card_le {T : Finset ℕ} {e : ℕ} (he : 11 ≤ e) (start : Iic 5 ⊆ T)
    (cap : sumRep (T : Set ℕ) e ≤ 6) : (T ∩ Icc (e-5) e).card ≤ 3 := by
  let B := T ∩ Icc (e-5) e
  let U := B.image (fun i => e-i)
  have ends {i : ℕ} (hi : i ∈ B) : i ∈ T ∧ e-5 ≤ i ∧ i ≤ e := by
    obtain ⟨mem,range⟩ := mem_inter.mp hi
    exact ⟨mem,mem_Icc.mp range⟩
  have size : U.card = B.card := by
    apply card_image_of_injOn
    intro i hi j hj eq
    have iLe := (ends hi).2.2
    have jLe := (ends hj).2.2
    change e-i=e-j at eq
    omega
  by_contra! more
  have four : 4 ≤ U.card := by
    change 3 < B.card at more
    omega
  apply (overflow_of_pair_witnesses (A := (T : Set ℕ)) U _ (Or.inl four)).not_ge cap
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨mem,lo,up⟩ := ends hi
  have eq : e-(e-i)=i := by omega
  exact ⟨by omega,start (mem_Iic.mpr (by omega)),by rw [eq]; exact mem_coe.mpr mem⟩

/-- The last twelve possible first summands lie in two six-point windows.
Checking the cap at their endpoints bounds every representation above 2m-12. -/
theorem tail_cap {T : Finset ℕ} {m n : ℕ} (hm : 17 ≤ m) (sub : T ⊆ Iic m) (start : Iic 5 ⊆ T)
    (left : sumRep (T : Set ℕ) (m-6) ≤ 6) (right : sumRep (T : Set ℕ) m ≤ 6)
    (late : 2*m-12 < n) : sumRep (T : Set ℕ) n ≤ 6 := by
  classical
  let B := T ∩ Icc ((m-6)-5) (m-6)
  let C := T ∩ Icc (m-5) m
  have bLe : B.card ≤ 3 := six_block_card_le (by omega) start left
  have cLe : C.card ≤ 3 := six_block_card_le (by omega) start right
  have count : sumRep (T : Set ℕ) n ≤ (B∪C).card := by
    rw [sumRep_def]
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨a,b⟩ hp
      simp only [mem_filter,mem_coe,HasAntidiagonal.mem_antidiagonal] at hp
      obtain ⟨eq,ha,hb⟩ := hp
      have al := mem_Iic.mp (sub ha)
      have bl := mem_Iic.mp (sub hb)
      by_cases first : a ≤ m-6
      · exact mem_union_left _ (mem_inter.mpr ⟨ha,mem_Icc.mpr ⟨by omega,first⟩⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨ha,mem_Icc.mpr ⟨by omega,al⟩⟩)
    · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq eq
      simp only [mem_filter,mem_coe,HasAntidiagonal.mem_antidiagonal] at hp hq
      change a=c at eq
      exact Prod.ext eq (by change b=d; omega)
  exact count.trans ((card_union_le ..).trans (by omega))

/-- A global-cap certificate on [0,m] already supplies a violating
target at or before 2m-12. -/
theorem obstruction_before_top {m : ℕ} (hm : 17 ≤ m) (test : PrefixObstruction 6 m) :
    BoundedObstruction 6 m (2*m-12) := by
  intro T sub start cover
  obtain ⟨n,_,big⟩ := test T sub start cover
  by_contra! small
  have left := small (m-6) (by omega)
  have right := small m (by omega)
  have late : 2*m-12 < n := by
    by_contra! early
    exact big.not_ge (small n early)
  exact big.not_ge (tail_cap hm sub start left right late)

theorem cutoff_before_top {m L : ℕ} (hm : 17 ≤ m) (endp : 2*m-12 ≤ L)
    (test : PrefixObstruction 6 m) : CutoffWorks 6 6 L := by
  apply cutoff_of_bounded_obstruction (by omega : 6 ≤ m) (by omega : m ≤ L)
  intro T sub start cover
  obtain ⟨n,hn,big⟩ := obstruction_before_top hm test T sub start cover
  exact ⟨n,hn.trans endp,big⟩

theorem works_528 : Obstruction270 → CutoffWorks 6 6 528 :=
  cutoff_before_top (by decide : 17 ≤ 270) (by decide : 2*270-12 ≤ 528)

theorem works_520_of_266 : PrefixObstruction 6 266 → CutoffWorks 6 6 520 :=
  cutoff_before_top (by decide : 17 ≤ 266) (by decide : 2*266-12 ≤ 520)

end Astra.Erdos28.CapSixBridge
