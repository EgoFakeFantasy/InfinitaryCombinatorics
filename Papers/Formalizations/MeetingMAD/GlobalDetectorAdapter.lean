import Formalizations.MeetingMAD.GlobalConstruction
import Formalizations.MeetingMAD.SquareMap

/-!
# The actual full-path finite detector

A signed history sees only actual opposite sides and terminal tags.
The scheduled reader table supplies the literal first exits used by
the finite-source full detector, not arbitrary auxiliary cuts.
-/
namespace Formalizations.MeetingMAD

open Set Cardinal
open InfinitaryCombinatorics Invariants MADTheory MADTheory.ShelahPlate

theorem global_opposite_contains_side {S : GlobalSchedule} {H : Set Tag} {D : Path}
    (signed : S.toBook.Signed H D) (i : GIndex) :
    S.toBook.cut H D i ⊆ exit H D i ∨ (S.toBook.cut H D i)ᶜ ⊆ exit H D i := by
  rcases signed i with e | e
  · right
    rw [exit,e]
    exact subset_union_left
  · left
    rw [exit,e,compl_compl]
    exact subset_union_left

theorem GlobalSchedule.actualDetectorTables (S : GlobalSchedule)
    (F : GIndex → Set ℕ) (spl : R0.Splitting (range F))
    (base : ∀ k, ∃ i, S.job i = .base (F k))
    (tables : S.CellCover F) (H : Set Tag) (D : Path)
    (signed : S.toBook.Signed H D) :
    DetectorTables (range (exit H D)) (range F) := by
  classical
  refine ⟨spl,?_,?_⟩
  · intro X hX
    obtain ⟨U,⟨k,rfl⟩,hU⟩ := spl X hX
    obtain ⟨i,hi⟩ := base k
    have ec : S.toBook.cut H D i = F k := S.cut_at hi H D
    refine ⟨exit H D i,mem_range_self i,?_⟩
    rcases global_opposite_contains_side signed i with h | h
    · rw [ec] at h
      exact Set.Infinite.mono (s := X ∩ F k) (fun x e => ⟨e.1,h e.2⟩) hU.1
    · rw [ec] at h
      exact Set.Infinite.mono (s := X \ F k) (fun x e => ⟨e.1,h e.2⟩) hU.2
  · intro a ha
    choose t ht using ha
    obtain ⟨u,cover,_,_,out⟩ := tables (range t) (countable_range t)
    let v n := exit H D (u n)
    refine ⟨v,fun j => mem_range_self (u j),?_,?_⟩
    · rintro _ ⟨n,rfl⟩
      obtain ⟨j,hj⟩ := cover (mem_range_self n)
      exact ⟨j,by simp only [v,hj,ht n]⟩
    · rintro _ ⟨k,rfl⟩
      obtain ⟨i,hi⟩ := out k
      have ec : S.toBook.cut H D i = cellsUnion v (F k) :=
        S.cut_at hi H D
      refine ⟨exit H D i,mem_range_self i,?_⟩
      rw [←ec]
      exact global_opposite_contains_side signed i

/-- The verified square finite detector yields a true split, not merely
an opposite hit, when terminal actors remain small in the candidate source. -/
theorem GlobalSchedule.squareFullSplit (S : GlobalSchedule)
    (F : GIndex → Set ℕ) (spl : R0.Splitting (range F))
    (base : ∀ k, ∃ i, S.job i = .base (F k))
    (tables : S.CellCover F) {H : Set Tag} {A : Set (Set ℕ)}
    (v : GlobalSound S.toBook A H) (f : SquarePoint → ℕ)
    (fib : ∀ n, squareIdeal.Small (fun z => f z = n))
    (small : ∀ a ∈ A, GlobalSmall (globalMapIdeal squareIdeal f) a) :
    S.toBook.FullSplit (globalMapIdeal squareIdeal f) H := by
  classical
  intro X hX
  let I := globalMapIdeal squareIdeal f
  let D := globalAddress S.toBook H I X
  have hD : S.toBook.Signed H D := globalAddress_signed S.toBook H I X
  let Q := f ⁻¹' X
  have hQ : ¬ squareIdeal.Small (fun p => p ∈ Q) := hX
  have hsmall (x : ℕ) : squareIdeal.Small (fun p => p ∈ squarePull Q f {x}) :=
    squareIdeal.subset_small (fib x) (fun p h => h.2)
  obtain ⟨W,hW,hpos⟩ := square_full_detector
    (S.actualDetectorTables F spl base tables H D hD) Q f hQ hsmall
  obtain ⟨i,rfl⟩ := hW
  refine ⟨i,?_⟩
  by_contra bad
  have hcomp : GlobalSmall (globalMapIdeal squareIdeal f) (X \ D i) := by
    change GlobalSmall I (X \ globalAddress S.toBook H I X i)
    rw [globalAddress_at]
    exact globalPick_small bad
  apply hpos
  have ht := globalTerminal_small v small D i
  exact squareIdeal.subset_small (squareIdeal.union_small hcomp ht) (fun p h => by
    rcases h.2 with e | e
    · exact Or.inl ⟨h.1,e⟩
    · exact Or.inr e)

/-- The higher-height full-path detector uses one actual internally
directed chunk, rather than requiring an extra bank of cell splitters. -/
theorem GlobalSchedule.headFullSplit (S : GlobalSchedule) (I : SetIdeal ℕ)
    (F : BIndex → ℕ → ℕ)
    (G : GIndex → Set ℕ) (spl : R0.Splitting (range G))
    (base : ∀ k, ∃ i, S.job i = .base (G k))
    (tables : S.HeadCover F)
    (fin : GlobalFiniteSmall I)
    (capture : GlobalHeadCapture I F) (escape : GlobalDirectedEscape I)
    {H : Set Tag} {A : Set (Set ℕ)} (v : GlobalSound S.toBook A H)
    (small : ∀ a ∈ A, GlobalSmall I a) :
    S.toBook.FullSplit I H := by
  classical
  intro X hX
  let D := globalAddress S.toBook H I X
  by_contra! h
  have sig : S.toBook.Signed H D := globalAddress_signed S.toBook H I X
  have sm (i : GIndex) : GlobalSmall I (X ∩ exit H D i) := by
    have hc : GlobalSmall I (X \ D i) := by
      change GlobalSmall I (X \ globalAddress S.toBook H I X i)
      rw [globalAddress_at]
      exact globalPick_small (h i)
    apply I.subset_small (I.union_small hc (globalTerminal_small v small D i))
    rintro x ⟨hx,hy|hy⟩
    · exact Or.inl ⟨hx,hy⟩
    · exact Or.inr hy
  have closed : S.ClosedHeadChunk F univ := by
    intro Y hY _
    obtain ⟨u,hcov,i,hu,hhead⟩ := tables Y hY
    exact ⟨u,hcov,subset_univ _,⟨i,mem_univ _,hu⟩,fun k => by
      obtain ⟨t,ht⟩ := hhead k
      exact ⟨t,mem_univ _,ht⟩⟩
  have dir := global_directed_of_closed_head_chunk S I F capture H D univ X
    hX closed (fun i _ => sig i) (fun i _ => sm i)
  obtain ⟨Y,_,hy,avoid⟩ := escape X hX _ dir (by
    rintro _ ⟨i,_,rfl⟩; exact sm i)
  have inf : Y.Infinite := fun h => hy (fin _ h)
  obtain ⟨U,⟨k,rfl⟩,sp⟩ := spl Y inf
  obtain ⟨i,hi⟩ := base k
  have cut : S.toBook.cut H D i = G k := S.cut_at hi H D
  have bad : (Y ∩ exit H D i).Finite := avoid _ ⟨i,mem_univ _,rfl⟩
  rcases global_opposite_contains_side sig i with e | e
  · rw [cut] at e
    exact sp.1 (bad.subset fun x hx => ⟨hx.1,e hx.2⟩)
  · rw [cut] at e
    exact sp.2 (bad.subset fun x hx => ⟨hx.1,e hx.2⟩)

/-- Concrete local square receiver, using either low-height cell tests
or the higher-height head proof. The only global input is the timetable. -/
theorem GlobalSchedule.squareReceiver (S : GlobalSchedule)
    (F : BIndex → ℕ → ℕ) (unb : ShelahPlate.Unbounded F)
    (G : GIndex → Set ℕ) (spl : R0.Splitting (range G))
    (base : ∀ k, ∃ i, S.job i = .base (G k))
    (tables : S.CellCover G ∨ S.HeadCover F)
    (chunks : S.PrefixChunks F) {B : Set (Set ℕ)} (hB : B.Countable) :
    GlobalSourceReceiver S.toBook squareIdeal B := by
  intro H f sound _ red
  obtain ⟨fib,small⟩ := katetovMap_generated_iff.mp red
  let I := globalMapIdeal squareIdeal f
  have fin : GlobalFiniteSmall I := globalMap_fin fib
  have pp : GlobalPPlus I := fun X anti pos =>
    square_map_positive_diagonal f X anti pos
  have cap : GlobalHeadCapture I F := fun R X _ hp hs =>
    square_map_head_capture f F unb R X hp hs
  have sm : GlobalSmallFamilyEscape I := fun X hp A card hs =>
    square_map_small_escape f X hp A
      (card.trans_le (min_le_left _ _)) (card.trans_le (min_le_right _ _)) hs
  have dir : GlobalDirectedEscape I := fun X hp A hd hs =>
    square_map_directed_escape f X hp fib A hd hs
  have split : S.toBook.FullSplit I H := by
    rcases tables with cell | head
    · exact S.squareFullSplit G spl base cell sound f fib small
    · exact S.headFullSplit I F G spl base head fin cap dir sound small
  exact ⟨pp,split,globalPrefixEscape_of_chunks S I F B H chunks hB fin pp cap sm dir⟩

open SetIdeal PcfProject.Ideal

theorem square_point_countable : Countable SquarePoint := by
  change Countable {p : ℕ × List (Finset ℕ) // p.2 ∈ SquareDomain p.1}
  infer_instance

theorem square_finite_small (Y : Set SquarePoint) (hY : Y.Finite) :
    squareIdeal.Small (fun p => p ∈ Y) := by
  induction Y,hY using Set.Finite.induction_on with
  | empty => exact squareIdeal.empty_small
  | @insert a Y hY hnot ih =>
    exact squareIdeal.subset_small (squareIdeal.union_small (squareIdeal_singleton a) ih)
      (fun p hp => mem_insert_iff.mp hp)

theorem square_mad_of_timetable (S : GlobalSchedule)
    (F : BIndex → ℕ → ℕ) (unb : ShelahPlate.Unbounded F)
    (G : GIndex → Set ℕ) (spl : R0.Splitting (range G))
    (base : ∀ k, ∃ i, S.job i = .base (G k))
    (tables : S.CellCover G ∨ S.HeadCover F)
    (chunks : S.PrefixChunks F) {B : Set (Set ℕ)}
    (hB : B.Countable) (ad : R0.AlmostDisjoint B) :
    ∃ A, B ⊆ A ∧ MAD A ∧ ¬ Katetov (generatedIdeal A) squareIdeal := by
  have maps : #(SquarePoint → ℕ) ≤ 𝔠 := by
    rw [mk_arrow,lift_id,lift_id,mk_nat]
    exact (power_le_power_left aleph0_ne_zero (mk_le_aleph0_iff.mpr
      square_point_countable)).trans_eq aleph0_power_aleph0
  have embed : Nonempty (SquarePoint ↪ ℕ) :=
    (mk_le_aleph0_iff.mpr square_point_countable).trans_eq mk_nat.symm
  exact global_run_mad S.toBook squareIdeal squareIdeal_proper maps embed
    square_finite_small ad (S.squareReceiver F unb G spl base tables chunks hB)

/-- The low-height branch is complete from a concrete cardinal-sized
family of countable read sequences; there is no residual local hypothesis. -/
theorem square_mad_small_height_from_readers
    (hs : R0.splittingNumber ≤ boundingNumber)
    {T : Type} (hT : #T ≤ #GIndex)
    (u : T → ℕ → GIndex)
    (cover : ∀ Y : Set GIndex, Y.Countable → ∃ t, Y ⊆ range (u t)) :
    ∃ A : Set (Set ℕ), MAD A ∧ ¬ Katetov (generatedIdeal A) squareIdeal := by
  obtain ⟨U,bnd,full⟩ := readerCover_of_sequences hT u cover
  obtain ⟨R,hR,cardR⟩ := R0.exists_minimal_splitting
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType R0.splittingNumber).trans cardR.symm)
  let G : GIndex → Set ℕ := fun k => (e k).val
  have eq : range G = R := by
    ext a
    constructor
    · rintro ⟨k,rfl⟩
      exact (e k).property
    · intro h
      obtain ⟨k,hk⟩ := e.surjective ⟨a,h⟩
      exact ⟨k,congrArg Subtype.val hk⟩
  have spl : R0.Splitting (range G) := eq.symm ▸ hR
  obtain ⟨F,unb⟩ := ShelahPlate.tests_exist
  obtain ⟨S,base,_,cells⟩ := exists_global_cell_schedule bnd G G
  obtain ⟨B,ad,hB⟩ := countable_seed
  obtain ⟨A,_,hA,hK⟩ := square_mad_of_timetable S F unb G spl base
    (.inl (cells full)) (smallHeight_prefixChunks hs S F) hB ad
  exact ⟨A,hA,hK⟩

/-- The only higher-height input remaining is the source-independent
ordinal calendar; the square ideal recursion is otherwise closed. -/
theorem square_mad_from_calendar (C : ReaderCalendar) :
    ∃ A : Set (Set ℕ), MAD A ∧ ¬ Katetov (generatedIdeal A) squareIdeal := by
  obtain ⟨R,hR,cardR⟩ := R0.exists_minimal_splitting
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType R0.splittingNumber).trans cardR.symm)
  let G : GIndex → Set ℕ := fun k => (e k).val
  have eq : range G = R := by
    ext a
    constructor
    · rintro ⟨k,rfl⟩
      exact (e k).property
    · intro h
      obtain ⟨k,hk⟩ := e.surjective ⟨a,h⟩
      exact ⟨k,congrArg Subtype.val hk⟩
  have spl : R0.Splitting (range G) := eq.symm ▸ hR
  obtain ⟨F,unb⟩ := ShelahPlate.tests_exist
  obtain ⟨S,base,heads,chunks⟩ := C.schedule F G
  obtain ⟨B,ad,hB⟩ := countable_seed
  obtain ⟨A,_,ha,hK⟩ := square_mad_of_timetable S F unb G spl base (.inr heads) chunks hB ad
  exact ⟨A,ha,hK⟩

end Formalizations.MeetingMAD