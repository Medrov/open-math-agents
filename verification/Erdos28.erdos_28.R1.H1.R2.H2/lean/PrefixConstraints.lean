import OMAReductions.R_Erdos28_erdos_28_R1_H1_R2

/-!
# Constraints on extensions of a finite prefix of an additive basis

Through target `2*D+1`, each pair uses an old summand from `[0,D]`.
Consequently a new occupied position contributes exactly two ordered pairs.
Disjoint demands for new summands give a capacity inequality. The finite
application uses only positive membership assumptions and integer counts.
-/

namespace Astra.Erdos28.PrefixConstraints

open Finset AdditiveCombinatorics

private def oldRows (P : Finset ℕ) (n : ℕ) :=
  (antidiagonal n).filter fun p : ℕ×ℕ => p.1∈P ∧ p.2∈P

def count (P : Finset ℕ) (n : ℕ) : ℕ := (oldRows P n).card

theorem count_eq (P : Finset ℕ) (n : ℕ) : count P n=sumRep (P:Set ℕ) n := by
  simp only [count,oldRows,sumRep_def,mem_coe]

private theorem count_le {P : Finset ℕ} {A : Set ℕ} (sub : ∀a∈P,a∈A) (n : ℕ) :
    count P n ≤ sumRep A n := by
  classical
  rw [sumRep_def]
  apply card_le_card
  intro p hp
  obtain ⟨eq,ha,hb⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨eq,sub _ ha,sub _ hb⟩

/-- New positions that can pair with the old prefix at the specified target. -/
def candidates (P : Finset ℕ) (D n : ℕ) : Finset ℕ :=
  (Icc (D+1) n).filter (fun j => n-j∈P)

noncomputable def used (A : Set ℕ) (P : Finset ℕ) (D n : ℕ) : Finset ℕ :=
  open scoped Classical in (candidates P D n).filter (·∈A)

private theorem mem_used {A : Set ℕ} {P : Finset ℕ} {D n j : ℕ} :
    j∈used A P D n ↔ (D<j ∧ j≤n) ∧ n-j∈P ∧ j∈A := by
  classical
  simp [used,candidates,and_assoc]

/-- Exact decomposition valid for every completion of the specified prefix. -/
theorem doubling_identity {A : Set ℕ} {P : Finset ℕ} {D n : ℕ}
    (small : ∀ a∈P,a≤D) (trace : ∀ a≤D, a∈A ↔ a∈P) (below : n≤2*D+1) :
    sumRep A n = count P n + 2*(used A P D n).card := by
  classical
  let F := used A P D n
  let left (j : ℕ) := (j,n-j)
  let right (j : ℕ) := (n-j,j)
  let allPairs := (antidiagonal n).filter (fun p : ℕ×ℕ => p.1∈A ∧ p.2∈A)
  have oldmem (a b : ℕ) : (a,b)∈oldRows P n ↔ a+b=n ∧ a∈P ∧ b∈P := by
    simp [oldRows]
  have fullmem (a b : ℕ) : (a,b)∈allPairs ↔ a+b=n ∧ a∈A ∧ b∈A := by
    simp [allPairs]
  have inc (a : ℕ) (ha : a∈P) : a∈A := (trace a (small a ha)).2 ha
  have classify : allPairs = oldRows P n ∪ (F.image left ∪ F.image right) := by
    ext ⟨a,b⟩
    constructor
    · intro h
      obtain ⟨eq,ha,hb⟩ := (fullmem a b).1 h
      by_cases lo : a≤D
      · by_cases other : b≤D
        · exact mem_union_left _ ((oldmem a b).2 ⟨eq,(trace a lo).1 ha,(trace b other).1 hb⟩)
        · apply mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨b,?_,?_⟩))
          · apply mem_used.mpr
            rw [show n-b=a by omega]
            exact ⟨⟨by omega,by omega⟩,(trace a lo).1 ha,hb⟩
          · exact Prod.ext (by dsimp [right]; omega) rfl
      · apply mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨a,?_,?_⟩))
        · apply mem_used.mpr
          rw [show n-a=b by omega]
          exact ⟨⟨by omega,by omega⟩,(trace b (by omega)).1 hb,ha⟩
        · exact Prod.ext rfl (by dsimp [left]; omega)
    · intro h
      rcases mem_union.mp h with old | extra
      · obtain ⟨eq,ha,hb⟩ := (oldmem a b).1 old
        exact (fullmem a b).2 ⟨eq,inc _ ha,inc _ hb⟩
      · rcases mem_union.mp extra with side | side
        · obtain ⟨j,hj,eq⟩ := mem_image.mp side
          obtain ⟨⟨_,le⟩,back,mem⟩ := mem_used.mp hj
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (j,n-j)=(a,b) from eq)
          exact (fullmem _ _).2 ⟨by omega,mem,inc _ back⟩
        · obtain ⟨j,hj,eq⟩ := mem_image.mp side
          obtain ⟨⟨_,le⟩,back,mem⟩ := mem_used.mp hj
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (n-j,j)=(a,b) from eq)
          exact (fullmem _ _).2 ⟨by omega,inc _ back,mem⟩
  have dis : Disjoint (F.image left) (F.image right) := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨i,hi,e⟩ := mem_image.mp hp
    obtain ⟨j,hj,f⟩ := mem_image.mp hq
    have a : i=n-j := congrArg Prod.fst (e.trans f.symm)
    have b := (mem_used.mp hi).1.1
    have c := small _ (mem_used.mp hj).2.1
    omega
  have sep : Disjoint (oldRows P n) (F.image left ∪ F.image right) := by
    apply disjoint_left.mpr
    rintro ⟨a,b⟩ old extra
    obtain ⟨_,ha,hb⟩ := (oldmem a b).1 old
    rcases mem_union.mp extra with side | side
    · obtain ⟨i,hi,eq⟩ := mem_image.mp side
      have : i=a := congrArg Prod.fst eq
      have := small a ha
      have := (mem_used.mp hi).1.1
      omega
    · obtain ⟨i,hi,eq⟩ := mem_image.mp side
      have : i=b := congrArg Prod.snd eq
      have := small b hb
      have := (mem_used.mp hi).1.1
      omega
  rw [sumRep_def]
  change allPairs.card = (oldRows P n).card+2*F.card
  rw [classify,card_union_of_disjoint sep,card_union_of_disjoint dis,
    card_image_of_injective _ (show Function.Injective left from fun _ _ eq => congrArg Prod.fst eq),
    card_image_of_injective _ (show Function.Injective right from fun _ _ eq => congrArg Prod.snd eq),
    two_mul]

/-- Each old hole requires a new summand. Disjoint possible choices that
also feed one common target consume two ordered representations apiece. -/
theorem demand_bound {A : Set ℕ} {P demands : Finset ℕ} {D n : ℕ}
    (small : ∀ a∈P,a≤D) (trace : ∀ a≤D, a∈A ↔ a∈P) (below : n≤2*D+1)
    (supply : ℕ→Finset ℕ) (short : ∀ h∈demands,h≤2*D+1)
    (missing : ∀ h∈demands,count P h=0) (covered : ∀ h∈demands,0<sumRep A h)
    (allowed : ∀ h∈demands, used A P D h ⊆ supply h)
    (feeds : ∀ h∈demands, supply h ⊆ candidates P D n)
    (separate : ∀ h∈demands, ∀ k∈demands, h≠k → Disjoint (supply h) (supply k)) :
    count P n + 2*demands.card ≤ sumRep A n := by
  classical
  have nonempty (h : ℕ) (hh : h∈demands) : (used A P D h).Nonempty := by
    have eq := doubling_identity small trace (short h hh)
    rw [missing h hh] at eq
    have positive := covered h hh
    apply card_pos.mp
    omega
  let pick (h : ℕ) := if hh : h∈demands then Classical.choose (nonempty h hh) else 0
  have chosen (h : ℕ) (hh : h∈demands) : pick h ∈ used A P D h := by
    simpa [pick,hh] using Classical.choose_spec (nonempty h hh)
  have many : demands.card ≤ (used A P D n).card := by
    apply card_le_card_of_injOn pick
    · intro h hh
      have hi := chosen h hh
      exact mem_filter.mpr ⟨feeds h hh (allowed h hh hi),(mem_used.mp hi).2.2⟩
    · intro h hh k hk eq
      by_contra ne
      have first := allowed h hh (chosen h hh)
      have second := allowed k hk (chosen k hk)
      rw [eq] at first
      exact disjoint_left.mp (separate h hh k hk ne) first second
  rw [doubling_identity small trace below]
  omega

def extras : Finset ℕ := {7,10,12,14,16,18,20,22}
def required : Finset ℕ := Iic 5 ∪ extras

def banned : Finset ℕ := {6,8,9,11,13,15,17,19,21,23,24,25,27,28,29,30,31,32}
private def alternatives : Finset ℕ := {33,34,35}

set_option maxRecDepth 100000 in
private theorem insert_checks : ∀ x∈banned, ∃ n∈Iic 32, 8<count (insert x required) n := by
  decide +kernel

theorem forced_absences {A : Set ℕ} (inc : ∀ x∈required,x∈A)
    (cap : ∀ n≤32, sumRep A n≤8) : ∀ x∈banned, x∉A := by
  intro x hx present
  obtain ⟨n,hn,bad⟩ := insert_checks x hx
  have mono := count_le (P:=insert x required) (A:=A) (fun a ha => by
    rcases mem_insert.mp ha with rfl | h
    · exact present
    · exact inc _ h) n
  exact bad.not_ge (mono.trans (cap n (mem_Iic.mp hn)))

private theorem only31 : ∀ p∈antidiagonal 31, p.1∉banned → p.2∉banned →
    p.1=26 ∨ p.2=26 := by decide

private theorem only35 : ∀ p∈antidiagonal 35, p.1∉banned → p.2∉banned →
    p.1∈alternatives ∨ p.2∈alternatives := by decide

private theorem ninth : ∀ y∈alternatives, 9≤count (insert y (insert 26 required)) 36 := by decide

/-- Merely representing 31 and 35 forces at least nine representations
at 36. No assumption fixes an unlisted position as absent. -/
theorem forced_nine {A : Set ℕ} (inc : ∀ x∈required,x∈A)
    (cap : ∀ n≤32,sumRep A n≤8)
    (h31 : ∃ a∈A, ∃ b∈A,a+b=31) (h35 : ∃ a∈A, ∃ b∈A,a+b=35) :
    9 ≤ sumRep A 36 := by
  have notBan (a : ℕ) (ha : a∈A) : a∉banned := fun h => forced_absences inc cap a h ha
  obtain ⟨a,ha,b,hb,eq⟩ := h31
  have h26 : 26∈A := by
    rcases only31 (a,b) (HasAntidiagonal.mem_antidiagonal.mpr eq) (notBan a ha) (notBan b hb)
      with x | x
    · exact (show a=26 from x) ▸ ha
    · exact (show b=26 from x) ▸ hb
  obtain ⟨i,hi,j,hj,s⟩ := h35
  have opt : ∃ y∈alternatives,y∈A := by
    rcases only35 (i,j) (HasAntidiagonal.mem_antidiagonal.mpr s) (notBan i hi) (notBan j hj)
      with member | member
    · exact ⟨i,member,hi⟩
    · exact ⟨j,member,hj⟩
  obtain ⟨y,hy,my⟩ := opt
  apply (ninth y hy).trans
  apply count_le
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact my
  rcases mem_insert.mp hx with rfl | hx
  · exact h26
  · exact inc _ hx

/-- At least one of eight specified positive choices must be omitted in
every full extension with cap eight through 36 and seed zero through five. -/
theorem extension_facet {A : Set ℕ} [DecidablePred (·∈A)] (seed : ∀ n≤5,n∈A)
    (cover : ∀ n≤35, ∃ a∈A, ∃ b∈A,a+b=n) (cap : ∀ n≤36,sumRep A n≤8) :
    (extras.filter (·∈A)).card ≤ 7 := by
  by_contra! large
  have size : extras.card=8 := by decide
  have eq : extras.filter (·∈A)=extras :=
    eq_of_subset_of_card_le (filter_subset ..) (by omega)
  have inc (x : ℕ) (hx : x∈required) : x∈A := by
    rcases mem_union.mp hx with lo | extra
    · exact seed x (mem_Iic.mp lo)
    · have mem : x∈extras.filter (·∈A) := eq.symm ▸ extra
      exact (mem_filter.mp mem).2
  have peak := forced_nine inc (fun n hn => cap n (by omega))
    (cover 31 (by decide)) (cover 35 (by decide))
  have upper := cap 36 (by decide)
  omega

abbrev Good (T : Finset ℕ) (N : ℕ) : Prop :=
  ∀ n∈Iic N, 0<count T n ∧ count T n≤8

def through35 : Finset ℕ := insert 33 (insert 26 required)

theorem sharp_endpoint :
    required ⊆ through35 ∧ Good through35 35 ∧ sumRep (through35 : Set ℕ) 36=9 := by
  rw [←count_eq]
  decide +kernel

private def repair (i : ℕ) : Finset ℕ :=
  if i=7 then insert 13 (required.erase i)
  else if i=22 then insert 29 (insert 35 (required.erase i))
  else insert 31 (required.erase i)

set_option maxRecDepth 100000 in
private theorem repairs_checked : ∀ i∈extras, Iic 5 ⊆ repair i ∧
    repair i ∩ extras = extras.erase i ∧ Good (repair i) 36 := by
  decide +kernel

/-- Each of the eight binary patterns with exactly one missing choice is
realized by a capped basis of the interval through 36. -/
theorem facet_witnesses : ∀ i∈extras, ∃ T : Finset ℕ, Iic 5 ⊆ T ∧
    T∩extras=extras.erase i ∧ Good T 36 := by
  intro i hi
  exact ⟨repair i,repairs_checked i hi⟩

/-- A feasible word realizing the origin in the same eight coordinates. -/
theorem origin_witness : ∃ T : Finset ℕ, Iic 5 ⊆ T ∧ T∩extras=∅ ∧ Good T 36 := by
  refine ⟨Iic 5 ∪ {11,17,23,29,35},?_⟩
  decide +kernel

end Astra.Erdos28.PrefixConstraints
