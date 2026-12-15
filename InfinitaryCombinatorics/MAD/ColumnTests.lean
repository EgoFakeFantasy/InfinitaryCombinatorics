import InfinitaryCombinatorics.MAD.PositiveSplitting

/-!
# A family of 𝔟 tests on a sequence of disjoint columns

The splitting device used by Shelah in the proof of complete
separability, in the form needed in Guzmán's exposition, Lemma 22
and Claim 33. The interaction with an old member is **infinite
intersection**, not a single point in it. Neither the tests nor their
indexing depend on the AD family or on the set later being tested.
-/

namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal Invariants

abbrev BIndex := boundingNumber.ord.ToType

def Unbounded (F : BIndex → ℕ → ℕ) : Prop :=
  ∀ g : ℕ → ℕ, ∃ j, ¬ EventuallyLE (F j) g

theorem tests_exist : ∃ F, Unbounded F := by
  obtain ⟨C,hc,eq⟩ := csInf_mem unboundedCardinals_nonempty
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType boundingNumber).trans eq.symm)
  refine ⟨fun j => (e j).val, fun g => ?_⟩
  by_contra! h
  apply hc
  refine ⟨g,fun f hf => ?_⟩
  obtain ⟨j,hj⟩ := e.surjective ⟨f,hf⟩
  simpa only [hj] using h j

/-- Different tests can overlap. Each cuts only a finite prefix
of each column. -/
def band (R : ℕ → Set ℕ) (f : ℕ → ℕ) : Set ℕ :=
  {x | ∃ i, x ∈ R i ∧ ∃ n ≤ i, x ≤ f n}

variable {R : ℕ → Set ℕ} {A : Set (Set ℕ)} {X : Set ℕ} {F : BIndex → ℕ → ℕ}

def Separated (R : ℕ → Set ℕ) : Prop :=
  ∀ (i j : ℕ) (x : ℕ), x ∈ R i → x ∈ R j → i = j

def Rich (R : ℕ → Set ℕ) (A : Set (Set ℕ)) (X : Set ℕ) : Prop :=
  {i | ∃ a ∈ A, AlmostSubset a (R i) ∧ (X ∩ a).Infinite}.Infinite

theorem band_finite (sep : Separated R) (f : ℕ → ℕ) (i : ℕ) :
    (R i ∩ band R f).Finite := by
  refine (finite_Iic ((Finset.range (i+1)).sup f)).subset ?_
  rintro x ⟨h,j,k,n,l,w⟩
  obtain rfl := sep i j x h k
  exact w.trans (Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_of_le l)))

theorem rich_positive (sep : Separated R) (ha : ADFamily A) (rich : Rich R A X) :
    ¬ InIdeal A X := by
  intro h
  let rows (a : Set ℕ) := {i | AlmostSubset a (R i)}
  have fin (a) (m : a ∈ traces A X) : (rows a).Finite := by
    apply Set.Subsingleton.finite
    intro i hi j hj
    obtain ⟨x,xi,xj⟩ :=
      (AlmostSubset.infinite (AlmostSubset.inter hi hj) (ha.1 a m.1)).nonempty
    exact sep i j x xi xj
  apply rich
  refine ((ideal_traces_finite ha h).biUnion fin).subset ?_
  rintro i ⟨a,m,u,y⟩
  exact mem_iUnion₂.mpr ⟨a,⟨m,y⟩,u⟩

/-- Removing the selected prefixes always leaves a positive set. -/
theorem rich_diff (sep : Separated R) (ha : ADFamily A) (rich : Rich R A X)
    (f : ℕ → ℕ) : ¬ InIdeal A (X \ band R f) := by
  apply rich_positive sep ha
  refine rich.mono ?_
  rintro i ⟨a,m,h,u⟩
  refine ⟨a,m,h,((u.diff h).diff (band_finite sep f i)).mono ?_⟩
  rintro x ⟨⟨⟨hx,ax⟩,e⟩,w⟩
  exact ⟨⟨hx,fun z => w ⟨not_not.mp (fun q => e ⟨ax,q⟩),z⟩⟩,ax⟩

def tail (R : ℕ → Set ℕ) (X : Set ℕ) (n : ℕ) :=
  X ∩ ⋃ i ≥ n, R i

theorem rich_tail (sep : Separated R) (ha : ADFamily A) (rich : Rich R A X)
    (n : ℕ) : ¬ InIdeal A (tail R X n) := by
  apply rich_positive sep ha
  refine (rich.diff (finite_Iio n)).mono ?_
  rintro i ⟨⟨a,m,h,u⟩,k⟩
  refine ⟨a,m,h,(u.diff h).mono ?_⟩
  exact fun x t => ⟨⟨t.1.1,mem_iUnion₂.mpr
    ⟨i,le_of_not_gt k,not_not.mp (fun w => t.2 ⟨t.1.2,w⟩)⟩⟩,t.1.2⟩

/-- Positivity can be witnessed by countably many infinitude tests
on subsets of the given positive set. -/
theorem positive_rows (ha : ADFamily A) (hx : ¬ InIdeal A X) :
    ∃ Y : ℕ → Set ℕ, (∀ n, Y n ⊆ X ∧ (Y n).Infinite) ∧
      ∀ Z : Set ℕ, (∀ n, (Y n ∩ Z).Infinite) → ¬ InIdeal A Z := by
  by_cases h : (traces A X).Infinite
  · let e := h.natEmbedding (traces A X)
    refine ⟨fun n => X ∩ (e n).val,fun n => ⟨inter_subset_left,(e n).property.2⟩,?_⟩
    intro Z hit small
    have inf : (range fun n => (e n).val).Infinite :=
      infinite_range_of_injective (Subtype.val_injective.comp e.injective)
    apply inf
    refine (ideal_traces_finite ha small).subset ?_
    rintro _ ⟨n,rfl⟩
    refine ⟨(e n).property.1,?_⟩
    apply (hit n).mono
    exact fun x f => ⟨f.2,f.1.2⟩
  obtain ⟨b,hb,inf,o⟩ := escape_of_small_traces ha hx
    ((le_aleph0_iff_set_countable.mpr (not_infinite.mp h).countable).trans_lt
      (aleph0_lt_boundingNumber.trans_le boundingNumber_le_almostDisjointnessNumber))
  refine ⟨fun _ => b,fun _ => ⟨hb,inf⟩,fun _ hit hz => ?_⟩
  exact orthogonal_positive (hit 0)
    (fun a m => (o _ m).subset (inter_subset_inter_left _ inter_subset_left))
    (hz.mono inter_subset_right)

/-- Use any unbounded family. Taking the maximum of n+1 requested
points converts a countable list of row tests to one comparison. -/
theorem band_meets (unb : Unbounded F) (R : ℕ → Set ℕ) (Y : ℕ → Set ℕ)
    (h : ∀ j n, ∃ x ∈ Y j, n ≤ x ∧ ∃ i ≥ n, x ∈ R i) :
    ∃ a, ∀ j, (Y j ∩ band R (F a)).Infinite := by
  choose x mem above occurs using h
  obtain ⟨a,hu⟩ := unb (fun n => (Finset.range (n+1)).sup fun j => x j n)
  refine ⟨a,fun j fin => ?_⟩
  obtain ⟨M,b⟩ := fin.bddAbove
  apply hu
  refine ⟨max j (M+1),fun n hn => ?_⟩
  have jn := (le_max_left _ _).trans hn
  by_contra! lt
  obtain ⟨i,hni,hi⟩ := occurs j n
  have le : x j n ≤ F a n :=
    (Finset.le_sup (f := fun j => x j n) (Finset.mem_range.mpr
      (Nat.lt_succ_of_le jn))).trans lt.le
  have bx : x j n ≤ M := b ⟨mem j n,i,hi,n,hni,le⟩
  exact (Nat.not_succ_le_self M) (((le_max_right _ _).trans hn).trans
    ((above _ _).trans bx))

theorem splits (unb : Unbounded F) (sep : Separated R) (ha : ADFamily A)
    (rich : Rich R A X) : ∃ a, PosSplit A X (band R (F a)) := by
  have dec : Antitone (tail R X) := fun _ _ h _ e =>
    ⟨e.1,(by obtain ⟨i,l,k⟩ := mem_iUnion₂.mp e.2
             exact mem_iUnion₂.mpr ⟨i,h.trans l,k⟩)⟩
  obtain ⟨W,w,d⟩ := positive_diagonal ha dec (rich_tail sep ha rich)
  obtain ⟨Y,v,q⟩ := positive_rows ha w
  have get (j n : ℕ) : ∃ x ∈ Y j, n ≤ x ∧ ∃ i ≥ n, x ∈ R i := by
    obtain ⟨x,⟨u,z⟩,l⟩ := infinite_tail_point ((v j).2.diff (d n)) n
    have t : x ∈ tail R X n := not_not.mp fun h => z ⟨(v j).1 u,h⟩
    obtain ⟨i,h,z⟩ := mem_iUnion₂.mp t.2
    exact ⟨x,u,l,i,h,z⟩
  obtain ⟨a,h⟩ := band_meets unb R Y get
  refine ⟨a,q _ (fun j => ?_),rich_diff sep ha rich _⟩
  refine ((h j).diff (d 0)).mono ?_
  rintro x ⟨⟨u,m⟩,l⟩
  have t : x ∈ tail R X 0 := not_not.mp fun z => l ⟨(v j).1 u,z⟩
  exact ⟨u,t.1,m⟩

end InfinitaryCombinatorics.MADTheory.ShelahPlate
