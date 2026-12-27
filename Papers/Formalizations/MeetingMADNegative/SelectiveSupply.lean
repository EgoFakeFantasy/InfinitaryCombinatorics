import Formalizations.MeetingMADNegative.NativeKatetov
import InfinitaryCombinatorics.MAD.Happy

/-!
# Selective ultrafilter supply from a countable-predecessor bookkeeping
order

This is the CH tower construction on a native infinite AD ideal. The
actual wellorder enumeration of all subsets supplies both subset
decisions and coded pair-colorings. The positive diagonal and Ramsey
facts are taken from the library's verified happy-coideal theorem.
-/
namespace Formalizations.MeetingMADNegative
open InfinitaryCombinatorics
open InfinitaryCombinatorics.SetIdeal
open Filter

theorem positive_almost_mono {E : Set (Set ℕ)} {X Y : Set ℕ}
    (hX : ¬ InIdeal E X) (h : AlmostSubset X Y) : ¬ InIdeal E Y := by
  intro hY
  apply hX
  exact InIdeal.mono ((inIdeal_of_finite E h).union hY) (by
    intro x hx
    by_cases hy : x ∈ Y
    · exact Or.inr hy
    · exact Or.inl ⟨hx,hy⟩)

/-- Countably many linearly decreasing modulo finite positive reservoirs
have one positive almost-subset, using the actual AD diagonal. -/
theorem countable_positive_chain {ι : Type*} [LinearOrder ι] [Countable ι]
    {E : Set (Set ℕ)} (hE : R0.AlmostDisjoint E)
    (Y : ι → Set ℕ) (hy : ∀ i, ¬ InIdeal E (Y i))
    (hc : ∀ i j, i ≤ j → AlmostSubset (Y j) (Y i)) :
    ∃ X : Set ℕ, ¬ InIdeal E X ∧ ∀ i, AlmostSubset X (Y i) := by
  classical
  by_cases hn : Nonempty ι
  · let _ : Nonempty ι := hn
    obtain ⟨e,he⟩ := exists_surjective_nat ι
    let Q := PrefixCarrier (Y ∘ e)
    have hposQ : ∀ n, ∃ i : ι, AlmostSubset (Y i) (Q n) := by
      intro n
      induction n with
      | zero => exact ⟨e 0,AlmostSubset.refl _⟩
      | succ n ih =>
          obtain ⟨i,hi⟩ := ih
          let j := e (n+1)
          refine ⟨max i j,?_⟩
          exact ((hc i (max i j) (le_max_left _ _)).trans hi).inter
            (hc j (max i j) (le_max_right _ _))
    have hQpos (n : ℕ) : ¬ InIdeal E (Q n) := by
      obtain ⟨i,hi⟩ := hposQ n
      exact positive_almost_mono (hy i) hi
    have hQmono : Antitone Q := by
      apply antitone_nat_of_succ_le
      exact fun _ => Set.inter_subset_left
    obtain ⟨X,hX,hXa⟩ := MADTheory.positive_diagonal hE.2 hQmono hQpos
    refine ⟨X,hX,?_⟩
    intro i
    obtain ⟨n,rfl⟩ := he i
    exact (hXa n).trans (almostSubset_of_subset
      (prefixCarrier_subset (Y ∘ e) (le_rfl : n ≤ n)))
  · exact ⟨Set.univ,ideal_proper_of_infinite_ad hE,
      fun i => False.elim (hn ⟨i⟩)⟩

/-- The set decision and the symmetric pair-color decision encoded by
the same real bookkeeping entry. -/
def TaskOK (s Y : Set ℕ) : Prop :=
  (Y ⊆ s ∨ Y ⊆ sᶜ) ∧
    ((∀ x ∈ Y, ∀ y ∈ Y, x<y → Nat.pair x y ∈ s) ∨
     (∀ x ∈ Y, ∀ y ∈ Y, x<y → Nat.pair x y ∉ s))

/-- One actual positive thinning handles both parts of the task. -/
theorem positive_task {E : Set (Set ℕ)} (hE : R0.AlmostDisjoint E)
    (s Y : Set ℕ) (hy : ¬ InIdeal E Y) :
    ∃ Z ⊆ Y, ¬ InIdeal E Z ∧ TaskOK s Z := by
  classical
  have hside : ∃ X ⊆ Y, ¬ InIdeal E X ∧ (X ⊆ s ∨ X ⊆ sᶜ) := by
    by_cases h : InIdeal E (Y∩s)
    · have hp : ¬ InIdeal E (Y\s) := by
        intro h'
        apply hy
        apply (h.union h').mono
        intro x hx
        by_cases he : x∈s
        · exact Or.inl ⟨hx,he⟩
        · exact Or.inr ⟨hx,he⟩
      exact ⟨Y\s,Set.sdiff_subset,hp,Or.inr (Set.sdiff_subset_compl Y s)⟩
    · exact ⟨Y∩s,Set.inter_subset_left,h,Or.inl Set.inter_subset_right⟩
  obtain ⟨X,hXY,hX,hs⟩ := hside
  let c : PairColoring ℕ Bool :=
    { color x y := decide (Nat.pair (min x y) (max x y) ∈ s)
      symm x y := by simp only [min_comm x y,max_comm x y] }
  have hhappy := MADTheory.generated_happy hE
  obtain ⟨Z,hZX,hZ,b,hb⟩ := hhappy.ramsey (x := X) hX c
  refine ⟨Z,hZX.trans hXY,hZ,?_,?_⟩
  · exact hs.imp (hZX.trans ·) (hZX.trans ·)
  · cases b
    · right
      intro x hx y hy hxy
      simpa [c,min_eq_left hxy.le,max_eq_right hxy.le] using hb x hx y hy hxy.ne
    · left
      intro x hx y hy hxy
      simpa [c,min_eq_left hxy.le,max_eq_right hxy.le] using hb x hx y hy hxy.ne

/-- All predecessor stages are countable, and the bookkeeping enumerates
all reals. The recursion actually chooses an almost-decreasing positive
tower, then forms the free selective ultrafilter. -/
theorem selective_supply_of_bookkeeping {ι : Type*} [LinearOrder ι]
    [WellFoundedLT ι] [Nonempty ι]
    (cnt : ∀ i : ι, Countable (Subtype (fun j : ι => j < i)))
    (task : ι → Set ℕ) (onto : Function.Surjective task)
    {E : Set (Set ℕ)} (hE : R0.AlmostDisjoint E) :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧ PairRamsey U ∧
      ∀ a ∈ E, aᶜ ∈ U := by
  classical
  let Pred (i : ι) := Subtype (fun j : ι => j < i)
  let Good (i : ι) (Y : Pred i → Set ℕ) : Prop :=
    (∀ j, ¬ InIdeal E (Y j)) ∧
      ∀ j l, j ≤ l → AlmostSubset (Y l) (Y j)
  let Spec (i : ι) (Y : Pred i → Set ℕ) (Z : Set ℕ) : Prop :=
    ¬ InIdeal E Z ∧ (∀ j, AlmostSubset Z (Y j)) ∧ TaskOK (task i) Z
  have hnext : ∀ i Y, Good i Y → ∃ Z, Spec i Y Z := by
    intro i Y h
    let _ : Countable (Pred i) := cnt i
    obtain ⟨X,hX,hXY⟩ := countable_positive_chain hE Y h.1 h.2
    obtain ⟨Z,hZX,hZ,hTask⟩ := positive_task hE (task i) X hX
    exact ⟨Z,hZ,fun j => (almostSubset_of_subset hZX).trans (hXY j),hTask⟩
  let next (i : ι) (prev : ∀ j : ι, j < i → Set ℕ) : Set ℕ :=
    if h : Good i (fun j => prev j.val j.property)
    then Classical.choose (hnext i _ h) else Set.univ
  let T : ι → Set ℕ := (wellFounded_lt (α := ι)).fix next
  have heq (i : ι) : T i = next i (fun j _ => T j) := WellFounded.fix_eq _ _ _
  have hspec : ∀ i, Spec i (fun j => T j.val) (T i) := by
    intro i
    induction i using ((wellFounded_lt (α := ι))).induction with
    | h i ih =>
        have hgood : Good i (fun j => T j.val) := by
          refine ⟨fun j => (ih j.val j.property).1,?_⟩
          intro j l hjl
          rcases lt_or_eq_of_le hjl with hlt | rfl
          · exact (ih l.val l.property).2.1 ⟨j.val,hlt⟩
          · exact AlmostSubset.refl _
        rw [heq i]
        unfold next
        rw [dite_eq_left hgood]
        exact Classical.choose_spec (hnext i _ hgood)
  have hdecr (i j : ι) (hij : i ≤ j) : AlmostSubset (T j) (T i) := by
    rcases lt_or_eq_of_le hij with h | rfl
    · exact (hspec j).2.1 ⟨i,h⟩
    · exact AlmostSubset.refl _
  let F : Filter ℕ :=
    { sets := {s | ∃ i, AlmostSubset (T i) s}
      univ_sets := ⟨Classical.choice inferInstance,almostSubset_of_subset (Set.subset_univ _)⟩
      sets_of_superset := fun h sub => by
        obtain ⟨i,hi⟩ := h
        exact ⟨i,hi.trans (almostSubset_of_subset sub)⟩
      inter_sets := fun hx hy => by
        obtain ⟨i,hi⟩ := hx
        obtain ⟨j,hj⟩ := hy
        exact ⟨max i j,((hdecr i _ (le_max_left _ _)).trans hi).inter
          ((hdecr j _ (le_max_right _ _)).trans hj)⟩ }
  have hne : (∅ : Set ℕ) ∉ F := by
    rintro ⟨i,hi⟩
    exact (hspec i).1 (inIdeal_of_finite E (by simpa [AlmostSubset] using hi))
  let _ : F.NeBot := Filter.neBot_iff.mpr (fun h => hne (by simp [h]))
  let U := Ultrafilter.of F
  have hUF : (U : Filter ℕ) ≤ F := Ultrafilter.of_le F
  have hT (i : ι) : T i ∈ U := hUF ⟨i,AlmostSubset.refl _⟩
  have hcF : (U : Filter ℕ) ≤ atTop := by
    intro s hs
    obtain ⟨n,hn⟩ := Filter.mem_atTop_sets.mp hs
    apply hUF
    refine ⟨Classical.choice inferInstance,?_⟩
    apply almostSubset_iff_eventually.mpr
    exact ⟨n,fun i hi _ => hn i hi⟩
  refine ⟨U,hcF,?_,?_⟩
  · intro R
    let s : Set ℕ := {z | ∃ x y : ℕ, z=Nat.pair x y ∧ R x y}
    obtain ⟨i,hi⟩ := onto s
    have hpoint : ∀ x y : ℕ, Nat.pair x y ∈ task i ↔ R x y := by
      rw [hi]
      intro x y
      constructor
      · rintro ⟨x',y',heq,hR⟩
        obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp heq
        exact hR
      · exact fun h => ⟨x,y,rfl,h⟩
    refine ⟨T i,hT i,?_⟩
    exact ((hspec i).2.2.2).imp
      (fun h x hx y hy hxy => (hpoint x y).mp (h x hx y hy hxy))
      (fun h x hx y hy hxy hR => h x hx y hy hxy ((hpoint x y).mpr hR))
  · intro a ha
    obtain ⟨i,hi⟩ := onto a
    rcases (hspec i).2.2.1 with h | h
    · rw [hi] at h
      exact False.elim ((hspec i).1 ((inIdeal_of_mem ha).mono h))
    · rw [hi] at h
      exact mem_of_superset (hT i) h

#print axioms countable_positive_chain
#print axioms selective_supply_of_bookkeeping

/-- Actual CH supplies the omega-one bookkeeping order and therefore
the required selective ultrafilter disjoint from every old AD actor. -/
theorem selective_supply_CH (CH : Cardinal.continuum.{0} = Cardinal.aleph 1)
    {E : Set (Set ℕ)} (hE : R0.AlmostDisjoint E) :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧ PairRamsey U ∧
      ∀ a ∈ E, aᶜ ∈ U := by
  classical
  let I := (Cardinal.aleph (1 : Ordinal.{0})).ord.ToType
  have hmk : Cardinal.mk I = Cardinal.aleph 1 := Cardinal.mk_ord_toType _
  have hsize : Cardinal.mk I = Cardinal.mk (Set ℕ) := by
    rw [hmk,Cardinal.mk_set,Cardinal.mk_nat]
    exact CH.symm
  obtain ⟨e⟩ := Cardinal.eq.mp hsize
  let _ : Nonempty I := ⟨e.symm (∅ : Set ℕ)⟩
  have htype : (Cardinal.mk I).ord = Ordinal.type (fun x y : I => x<y) := by
    rw [hmk]
    exact (Ordinal.type_toType _).symm
  have hcnt (i : I) : Countable (Subtype (fun j : I => j < i)) := by
    apply Cardinal.mk_le_aleph0_iff.mp
    apply Cardinal.lt_aleph_one_iff.mp
    have hlt := Cardinal.card_typein_lt (r := fun x y : I => x<y) i htype
    simpa only [Ordinal.card_typein,hmk] using hlt
  exact selective_supply_of_bookkeeping hcnt e e.surjective hE

#print axioms selective_supply_CH
end Formalizations.MeetingMADNegative






