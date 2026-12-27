import Formalizations.MeetingMAD.GlobalCalendarAlgebra

/-!
# Cardinal recursion of local reader frames

The frame is a *one-cardinal-step* object. A successor-cardinal frame
uses planks and their earlier-root covers; a limit-cardinal frame uses
successor-size slices. The global recursion below proves role separation
and the exact proper-prefix property, without requiring pairwise
disjoint reserved slots for every proper prefix.
-/
namespace Formalizations.MeetingMAD

open Set Cardinal
open InfinitaryCombinatorics Invariants MADTheory MADTheory.ShelahPlate

theorem ReaderChunk.covered_mono_family {K L : Type}
    {C : K → ReaderChunk} {E : L → ReaderChunk}
    (incl : ∀ k, ∃ l, (C k).coords = (E l).coords) {D : Set GIndex}
    (h : ReaderChunk.Covered C D) : ReaderChunk.Covered E D := by
  intro Y hY hsub
  obtain ⟨k,hk,kD⟩ := h Y hY hsub
  obtain ⟨l,hl⟩ := incl k
  exact ⟨l,hl ▸ hk,hl ▸ kD⟩

theorem ReaderChunk.chunkable_mono_family {K L : Type}
    {C : K → ReaderChunk} {E : L → ReaderChunk}
    (incl : ∀ k, ∃ l, (C k).coords = (E l).coords) {D : Set GIndex}
    (h : ReaderChunk.Chunkable C D) : ReaderChunk.Chunkable E D := by
  obtain ⟨A,ins,cov,hs⟩ := h
  exact ⟨A,ins,cov,fun n => (hs n).imp (ReaderChunk.covered_mono_family incl) id⟩

/-- Channel 0 is reserved for base tests and 1 for the full bank. Every
recursive depth may use countably many independent subroles. -/
def readerRole (depth subrole : ℕ) : ℕ := 2 + Nat.pair depth subrole

theorem readerRole_depth_ne {d e p q : ℕ} (ne : d ≠ e) :
    readerRole d p ≠ readerRole e q := by
  intro h
  have eq : Nat.pair d p = Nat.pair e q := Nat.add_left_cancel h
  have e' : (d,p) = (e,q) := Nat.pairEquiv.injective (show Nat.pairEquiv (d,p) = Nat.pairEquiv (e,q) from eq)
  exact ne (congrArg Prod.fst e')

theorem readerRole_ge_two (d p : ℕ) : 2 ≤ readerRole d p := by
  unfold readerRole
  omega

structure ReaderFragment (R : RoleChannels) (Y : Set GIndex) (depth : ℕ) where
  K : Type
  C : K → ReaderChunk
  inside : ∀ k, (C k).coords ⊆ Y
  roleDepth : K → ℕ
  subRole : K → ℕ
  roleLower : ∀ k, depth ≤ roleDepth k
  inRole : ∀ k, (C k).slots ⊆ R.channel (readerRole (roleDepth k) (subRole k))
  disjoint : ∀ k l, k ≠ l → Disjoint (C k).slots (C l).slots
  pfx : ∀ i ∈ Y, ReaderChunk.Chunkable C (Y ∩ Iio i)

/-- Parent work of one lower-cardinality recursion step. Every child
is a genuinely smaller convex initial-order physical block. -/
structure ReaderLocalFrame (R : RoleChannels) (Y : Set GIndex)
    (κ : Cardinal) (depth : ℕ) where
  K : Type
  C : K → ReaderChunk
  inside : ∀ k, (C k).coords ⊆ Y
  subRole : K → ℕ
  inRole : ∀ k, (C k).slots ⊆ R.channel (readerRole depth (subRole k))
  disjoint : ∀ k l, k ≠ l → Disjoint (C k).slots (C l).slots
  J : Type
  child : J → Set GIndex
  childSub : ∀ j, child j ⊆ Y
  childSize : ∀ j, # (child j) < κ
  childInitial : ∀ j, InitialOrder (child j) (#(child j))
  childConvex : ∀ j, TimeConvex (child j)
  childDisjoint : ∀ j l, j ≠ l → Disjoint (child j) (child l)
  childCover : ∀ i ∈ Y, ∃ j, i ∈ child j
  rootPrefix : ∀ j i, i ∈ child j →
    ReaderChunk.Chunkable C ((Y ∩ Iio i) \ child j)

noncomputable def ReaderFragment.emptyOfSmall (R : RoleChannels) (Y : Set GIndex)
    (κ : Cardinal) (d : ℕ) (bs : boundingNumber < R0.splittingNumber)
    (hκ : κ ≤ boundingNumber) (hY : InitialOrder Y κ) :
    ReaderFragment R Y d where
  K := Empty
  C := Empty.elim
  inside := fun k => Empty.elim k
  roleDepth := Empty.elim
  subRole := Empty.elim
  roleLower := fun k => Empty.elim k
  inRole := fun k => Empty.elim k
  disjoint := fun k => Empty.elim k
  pfx := fun i hi => ReaderChunk.chunkable_small (by
    rw [min_eq_left bs.le]
    exact (hY.2 i hi).trans_le hκ)

/-- Join a local frame to recursively completed child fragments. The
output channels remain genuinely disjoint; reused *derived* chunks
need not be disjoint. -/
noncomputable def ReaderLocalFrame.join
    {R : RoleChannels} {Y : Set GIndex} {κ : Cardinal} {d : ℕ}
    (P : ReaderLocalFrame R Y κ d)
    (A : ∀ j, ReaderFragment R (P.child j) (d+1)) :
    ReaderFragment R Y d := by
  let K := P.K ⊕ (Σ j : P.J, (A j).K)
  let C : K → ReaderChunk
    | .inl k => P.C k
    | .inr ⟨j,k⟩ => (A j).C k
  let roleDepth : K → ℕ
    | .inl _ => d
    | .inr ⟨j,k⟩ => (A j).roleDepth k
  let subRole : K → ℕ
    | .inl k => P.subRole k
    | .inr ⟨j,k⟩ => (A j).subRole k
  have inside (k : K) : (C k).coords ⊆ Y := by
    cases k with
    | inl k => exact P.inside k
    | inr q => exact ((A q.1).inside q.2).trans (P.childSub q.1)
  have lower (k : K) : d ≤ roleDepth k := by
    cases k with
    | inl k => exact le_rfl
    | inr q => exact (Nat.le_succ d).trans ((A q.1).roleLower q.2)
  have inRole (k : K) : (C k).slots ⊆ R.channel (readerRole (roleDepth k) (subRole k)) := by
    cases k with
    | inl k => exact P.inRole k
    | inr q => exact (A q.1).inRole q.2
  refine ⟨K,C,inside,roleDepth,subRole,lower,inRole,?_,?_⟩
  · intro k l ne
    rcases k with k | ⟨j,k⟩ <;> rcases l with l | ⟨j',l⟩
    · exact P.disjoint k l (fun eq => ne (congrArg Sum.inl eq))
    · exact (R.disjoint (readerRole d (P.subRole k))
        (readerRole ((A j').roleDepth l) ((A j').subRole l))
        (readerRole_depth_ne (Nat.ne_of_lt
          ((Nat.lt_succ_self _).trans_le ((A j').roleLower l))))).mono
          (P.inRole k) ((A j').inRole l)
    · exact (R.disjoint (readerRole ((A j).roleDepth k) ((A j).subRole k))
        (readerRole d (P.subRole l))
        (readerRole_depth_ne (Ne.symm (Nat.ne_of_lt
          ((Nat.lt_succ_self _).trans_le ((A j).roleLower k)))))).mono
          ((A j).inRole k) (P.inRole l)
    · by_cases eq : j = j'
      · subst j'
        exact (A j).disjoint k l (fun e => by subst l; exact ne rfl)
      · exact (P.childDisjoint j j' eq).mono
          (((A j).C k).contained.trans ((A j).inside k))
          (((A j').C l).contained.trans ((A j').inside l))
  · intro i hi
    obtain ⟨j,hj⟩ := P.childCover i hi
    have root := ReaderChunk.chunkable_mono_family
      (E := C) (C := P.C) (fun k => ⟨Sum.inl k,rfl⟩) (P.rootPrefix j i hj)
    have tail := ReaderChunk.chunkable_mono_family
      (E := C) (C := (A j).C) (fun k => ⟨Sum.inr ⟨j,k⟩,rfl⟩) ((A j).pfx i hj)
    have eq : ((Y ∩ Iio i) \ P.child j) ∪ (P.child j ∩ Iio i) = Y ∩ Iio i := by
      ext x
      constructor
      · rintro (h | h)
        · exact h.1
        · exact ⟨P.childSub j h.1,h.2⟩
      · intro h
        by_cases e : x ∈ P.child j
        · exact Or.inr ⟨e,h.2⟩
        · exact Or.inl ⟨h,e⟩
    rw [←eq]
    exact ReaderChunk.chunkable_union root tail

/-- The genuinely decreasing recursion is on the cardinal of the physical
block, not on an imagined global sequence of new reader names. -/
theorem reader_fragment_by_cardinal_recursion (R : RoleChannels)
    (bs : boundingNumber < R0.splittingNumber)
    (frames : ∀ {Y : Set GIndex} {κ : Cardinal} (d : ℕ),
      boundingNumber < κ → TimeConvex Y → InitialOrder Y κ →
        Nonempty (ReaderLocalFrame R Y κ d))
    (Y : Set GIndex) (κ : Cardinal) (d : ℕ)
    (conv : TimeConvex Y) (initial : InitialOrder Y κ) :
    Nonempty (ReaderFragment R Y d) := by
  classical
  have wf : WellFounded ((· < ·) : Cardinal → Cardinal → Prop) := wellFounded_lt
  induction κ using wf.induction generalizing Y d with
  | h κ ih =>
    by_cases small : κ ≤ boundingNumber
    · exact ⟨ReaderFragment.emptyOfSmall R Y κ d bs small initial⟩
    · obtain ⟨P⟩ := frames d (lt_of_not_ge small) conv initial
      let A (j : P.J) := Classical.choice (ih (#(P.child j)) (P.childSize j)
        (P.child j) (d+1) (P.childConvex j) (P.childInitial j))
      -- The dependent family is chosen from the recursively completed
      -- child fragments. No simultaneous choice of a globally preassigned
      -- endpoint is needed.
      exact ⟨P.join A⟩

/-- Add the actual globally sized full reader bank and base splitter
channel to the recursively paid proper-prefix fragments. -/
theorem reader_calendar_of_frames (bs : boundingNumber < R0.splittingNumber)
    {T : Type} (hT : #T ≤ #GIndex) (u : T → ℕ → GIndex)
    (cover : ∀ Y : Set GIndex, Y.Countable → ∃ t, Y ⊆ range (u t))
    (frames : ∀ R : RoleChannels, ∀ {Y : Set GIndex} {κ : Cardinal} (d : ℕ),
      boundingNumber < κ → TimeConvex Y → InitialOrder Y κ →
        Nonempty (ReaderLocalFrame R Y κ d)) :
    Nonempty ReaderCalendar := by
  classical
  obtain ⟨R⟩ := exists_role_channels bs
  have conv : TimeConvex (Set.univ : Set GIndex) := fun _ _ _ _ _ _ _ => mem_univ _
  have ord : InitialOrder (Set.univ : Set GIndex) R0.splittingNumber := by
    refine ⟨(mk_univ.trans (mk_ord_toType _)),fun i _ => ?_⟩
    rw [univ_inter]
    exact lt_ord.mp (Ordinal.typein_lt_self i)
  have allCard (n : ℕ) : #(R.channel n) = #GIndex := by
    have eq := R.localized n conv ord bs.le
    rw [univ_inter] at eq
    exact eq.trans (mk_ord_toType _).symm
  obtain ⟨A⟩ := reader_fragment_by_cardinal_recursion R bs (frames R)
    univ R0.splittingNumber 2 conv ord
  let full := ReaderChunk.of_full_channel hT u cover bs.le (R.channel 1) (allCard 1)
  let K := Option A.K
  let C : K → ReaderChunk := fun k => match k with
    | none => full
    | some k => A.C k
  refine ⟨⟨K,C,?_,R.channel 0,allCard 0,?_,⟨none,rfl⟩,?_⟩⟩
  · intro k l ne
    cases k with
    | none =>
      cases l with
      | none => exact (ne rfl).elim
      | some l =>
        apply (R.disjoint 1 (readerRole (A.roleDepth l) (A.subRole l)) (by
          have h := readerRole_ge_two (A.roleDepth l) (A.subRole l)
          omega)).mono (Subset.rfl : R.channel 1 ⊆ R.channel 1) (A.inRole l)
    | some k =>
      cases l with
      | none =>
        apply (R.disjoint (readerRole (A.roleDepth k) (A.subRole k)) 1 (by
          have h := readerRole_ge_two (A.roleDepth k) (A.subRole k)
          omega)).mono (A.inRole k) (Subset.rfl : R.channel 1 ⊆ R.channel 1)
      | some l => exact A.disjoint k l (fun e => ne (congrArg some e))
  · intro k
    cases k with
    | none => exact R.disjoint 0 1 (by omega)
    | some k =>
      exact (R.disjoint 0 (readerRole (A.roleDepth k) (A.subRole k)) (by
        have h := readerRole_ge_two (A.roleDepth k) (A.subRole k)
        omega)).mono_right (A.inRole k)
  · intro i
    have h := A.pfx i (mem_univ i)
    rw [univ_inter] at h
    exact ReaderChunk.chunkable_mono_family
      (C := A.C) (E := C) (fun k => ⟨some k,rfl⟩) h

end Formalizations.MeetingMAD