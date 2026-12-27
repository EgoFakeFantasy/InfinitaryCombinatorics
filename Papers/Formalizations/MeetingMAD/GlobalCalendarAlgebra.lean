import Formalizations.MeetingMAD.GlobalSchedule
import InfinitaryCombinatorics.MAD.AlephPlanks

/-!
# Calendar algebra: reusable countable chunks
The following operations neither create new scheduled jobs nor impose
disjoint channels on *derived* target prefixes.
-/
namespace Formalizations.MeetingMAD

open Set Cardinal
open InfinitaryCombinatorics Invariants MADTheory MADTheory.ShelahPlate

def ReaderChunk.Chunkable {K : Type} (C : K → ReaderChunk)
    (A : Set GIndex) : Prop :=
  ∃ D : ℕ → Set GIndex,
    (∀ n, D n ⊆ A) ∧ (∀ j ∈ A, ∃ n, j ∈ D n) ∧
    ∀ n, ReaderChunk.Covered C (D n) ∨
      #(D n) < min boundingNumber R0.splittingNumber

theorem ReaderChunk.chunkable_covered {K : Type} {C : K → ReaderChunk}
    {A : Set GIndex} (h : ReaderChunk.Covered C A) :
    ReaderChunk.Chunkable C A :=
  ⟨fun _ => A,fun _ => Subset.rfl,fun _ hx => ⟨0,hx⟩,fun _ => Or.inl h⟩

theorem ReaderChunk.chunkable_small {K : Type} {C : K → ReaderChunk}
    {A : Set GIndex} (h : #A < min boundingNumber R0.splittingNumber) :
    ReaderChunk.Chunkable C A :=
  ⟨fun _ => A,fun _ => Subset.rfl,fun _ hx => ⟨0,hx⟩,fun _ => Or.inr h⟩

theorem ReaderChunk.covered_self {K : Type} (C : K → ReaderChunk) (k : K) :
    ReaderChunk.Covered C (C k).coords :=
  fun _ _ h => ⟨k,h,Subset.rfl⟩

/-- Only countable *read sets* need be bounded in prior charts, not every
finite/cofinal part of the ordinal interval. -/
theorem ReaderChunk.covered_union_of_bounded {K L : Type} {C : K → ReaderChunk}
    (A : L → Set GIndex) (h : ∀ l, ReaderChunk.Covered C (A l))
    (bounded : ∀ Y : Set GIndex, Y.Countable → Y ⊆ ⋃ l,A l → ∃ l,Y ⊆ A l) :
    ReaderChunk.Covered C (⋃ l,A l) := by
  intro Y hY hsub
  obtain ⟨l,hl⟩ := bounded Y hY hsub
  obtain ⟨k,hk,ka⟩ := h l Y hY hl
  exact ⟨k,hk,ka.trans (subset_iUnion A l)⟩

theorem ReaderChunk.chunkable_iUnion {K : Type} {C : K → ReaderChunk}
    (A : ℕ → Set GIndex) (h : ∀ n, ReaderChunk.Chunkable C (A n)) :
    ReaderChunk.Chunkable C (⋃ n,A n) := by
  classical
  choose D ha hb hc using h
  let e := Nat.pairEquiv
  let d (n : ℕ) := D (e.symm n).1 (e.symm n).2
  refine ⟨d,fun n => (ha (e.symm n).1 (e.symm n).2).trans (subset_iUnion A _),?_,
    fun n => hc _ _⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := hb i x hi
  exact ⟨e (i,j),by simpa only [d,Equiv.symm_apply_apply] using hj⟩

theorem ReaderChunk.chunkable_union {K : Type} {C : K → ReaderChunk}
    {A B : Set GIndex} (hA : ReaderChunk.Chunkable C A) (hB : ReaderChunk.Chunkable C B) :
    ReaderChunk.Chunkable C (A ∪ B) := by
  let R : ℕ → Set GIndex := fun n => if n = 0 then A else B
  have hR (n : ℕ) : ReaderChunk.Chunkable C (R n) := by
    by_cases e : n = 0
    · simpa [R,e] using hA
    · simpa [R,e] using hB
  have eq : (⋃ n,R n) = A ∪ B := by
    ext x
    constructor
    · intro h
      obtain ⟨n,hn⟩ := mem_iUnion.mp h
      by_cases e : n = 0
      · exact Or.inl (by simpa [R,e] using hn)
      · exact Or.inr (by simpa [R,e] using hn)
    · rintro (ha | hb)
      · exact mem_iUnion.mpr ⟨0,by simpa [R] using ha⟩
      · exact mem_iUnion.mpr ⟨1,by simpa [R] using hb⟩
  rw [←eq]
  exact ReaderChunk.chunkable_iUnion R hR

/-- The arbitrary location inside a plank is accounted for by the
earlier-root cover and a smaller-cardinal tail, with no new ordinal debt. -/
theorem ReaderChunk.chunkable_prefix_of_root_tail {K : Type} {C : K → ReaderChunk}
    {a i : GIndex} (ar : a ≤ i)
    (root : ReaderChunk.Chunkable C (Iio a))
    (tail : ReaderChunk.Chunkable C (Ico a i)) :
    ReaderChunk.Chunkable C (Iio i) := by
  have eq : Iio a ∪ Ico a i = Iio i := by
    ext x
    constructor
    · rintro (h | h)
      · exact (show x < a from h).trans_le ar
      · exact h.2
    · intro h
      rcases lt_or_ge x a with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e,h⟩
  rw [←eq]
  exact ReaderChunk.chunkable_union root tail

/-- Convexity in the actual ordinal time index, not in a reindexed list
of table names. -/
def TimeConvex (Y : Set GIndex) : Prop :=
  ∀ a ∈ Y, ∀ b ∈ Y, ∀ c, a ≤ c → c ≤ b → c ∈ Y

/-- Every role has a complete slot channel in every convex, infinite
initial-order block of size at least b. One fixed short-placement injection
provides these simultaneously for all finite recursion depths. -/
structure RoleChannels where
  channel : ℕ → Set GIndex
  disjoint : ∀ n m, n ≠ m → Disjoint (channel n) (channel m)
  localized : ∀ n {Y : Set GIndex} {κ : Cardinal}, TimeConvex Y →
    InitialOrder Y κ → boundingNumber ≤ κ → #((Y ∩ channel n) : Set GIndex) = κ

theorem exists_role_channels (bs : boundingNumber < R0.splittingNumber) :
    Nonempty RoleChannels := by
  classical
  obtain ⟨P⟩ := ShelahPlate.exists_placement bs
  obtain ⟨e⟩ : Nonempty (ℕ ↪ BIndex) :=
    (show #ℕ ≤ #BIndex from by rw [mk_nat,mk_ord_toType]; exact aleph0_lt_boundingNumber.le)
  let A (n : ℕ) : Set GIndex := range (fun x => P.seat (x,some (e n)))
  refine ⟨⟨A,?_,?_⟩⟩
  · intro n m ne
    apply Set.disjoint_left.mpr
    rintro x ⟨i,hi⟩ ⟨j,hj⟩
    have h := P.seat.injective (hi.trans hj.symm)
    exact ne (e.injective (Option.some.inj (congrArg Prod.snd h)))
  · intro n Y κ convex initial card
    have inside (x : Y) : P.seat (x.val,some (e n)) ∈ Y := by
      by_contra hn
      let z := P.seat (x.val,some (e n))
      have hz := P.later (x.val,some (e n))
      have sub : (Y ∩ Ici x.val : Set GIndex) ⊆ Icc x.val z := by
        rintro y ⟨hy,hxy⟩
        refine ⟨hxy,le_of_not_gt fun h => ?_⟩
        exact hn (convex _ x.property y hy z hz.le h.le)
      have upper : #((Y ∩ Ici x.val) : Set GIndex) < κ :=
        (mk_le_mk_of_subset sub).trans_lt ((P.short (x.val,some (e n))).trans_le card)
      have lower := initial.2 x.val x.property
      have splitY : Y ⊆ (Y ∩ Iio x.val) ∪ (Y ∩ Ici x.val) := by
        intro y hy
        rcases lt_or_ge y x.val with h | h
        · exact Or.inl ⟨hy,h⟩
        · exact Or.inr ⟨hy,h⟩
      have less :=
        ((mk_le_mk_of_subset splitY).trans (mk_union_le _ _)).trans_lt
          (add_lt_of_lt (aleph0_lt_boundingNumber.le.trans card) lower upper)
      exact less.ne initial.1
    have lo : #Y ≤ #((Y ∩ A n) : Set GIndex) := mk_le_of_injective
      (f := fun x : Y => (⟨P.seat (x.val,some (e n)),inside x,mem_range_self x.val⟩ :
        ↥(Y ∩ A n)))
      (by
        intro x y h
        apply Subtype.ext
        have hval : P.seat (x.val,some (e n)) = P.seat (y.val,some (e n)) := congrArg (fun z : ↥(Y ∩ A n) => z.val) h
        exact congrArg Prod.fst (P.seat.injective hval))
    exact le_antisymm ((mk_le_mk_of_subset inter_subset_left).trans_eq initial.1)
      (initial.1.symm.le.trans lo)

/-- Restriction to one role preserves the needed strict local prefix sizes. -/
theorem RoleChannels.localizedInitial (A : RoleChannels) (n : ℕ)
    {Y : Set GIndex} {κ : Cardinal} (convex : TimeConvex Y)
    (initial : InitialOrder Y κ) (card : boundingNumber ≤ κ) :
    InitialOrder (Y ∩ A.channel n) κ := by
  refine ⟨A.localized n convex initial card,fun x hx => ?_⟩
  exact (mk_le_mk_of_subset (show (Y ∩ A.channel n) ∩ Iio x ⊆ Y ∩ Iio x
    from fun _ h => ⟨h.1.1,h.2⟩)).trans_lt (initial.2 x hx.1)

end Formalizations.MeetingMAD