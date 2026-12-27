import InfinitaryCombinatorics.MAD.FirstExit
import InfinitaryCombinatorics.MAD.SplitCofinality
import InfinitaryCombinatorics.Filters.Basic

/-!
# Actual reader schedules and immutable moving cuts

The jobs below are specified independently of the history and the source ideal.
Read names are strict earlier actual indices. This module neither assumes a
MAD endpoint nor a full-branch escape theorem.
-/

namespace Formalizations.MeetingMAD

open Set Cardinal
open InfinitaryCombinatorics Invariants MADTheory MADTheory.ShelahPlate

abbrev GIndex := SIndex

/-- A finite-description job at an actual coordinate of the book. -/
inductive GlobalJob where
  | base (S : Set ℕ)
  | head (u : ℕ → GIndex) (g : ℕ → ℕ)
  | cells (u : ℕ → GIndex) (S : Set ℕ)
  | whole (u : ℕ → GIndex)
  | blank

def GlobalJob.reads : GlobalJob → Set GIndex
  | .base _ => ∅
  | .head u _ => range u
  | .cells u _ => range u
  | .whole u => range u
  | .blank => ∅

def GlobalJob.eval (H : Set Tag) (D : Path) : GlobalJob → Set ℕ
  | .base S => S
  | .head u g => band (slice H D u) g
  | .cells u S => ⋃ n ∈ S, slice H D u n
  | .whole u => ⋃ n, slice H D u n
  | .blank => ∅

theorem global_slice_congr {H K : Set Tag} {D E : Path} {i : GIndex}
    (a : Agree D E i)
    (b : ∀ j < i, Terminal H D j = Terminal K E j)
    {u : ℕ → GIndex} (hu : ∀ n, u n < i) :
    slice H D u = slice K E u := by
  have he (n : ℕ) : exit H D (u n) = exit K E (u n) := by
    rw [exit, exit, a _ (hu n), b _ (hu n)]
  funext n
  unfold slice
  rw [he]
  congr 1
  exact iUnion_congr fun m => iUnion_congr fun _ => he m

theorem GlobalJob.eval_congr {H K : Set Tag} {D E : Path} {i : GIndex}
    (a : Agree D E i)
    (b : ∀ j < i, Terminal H D j = Terminal K E j)
    {q : GlobalJob} (hq : ∀ j ∈ q.reads, j < i) :
    q.eval H D = q.eval K E := by
  cases q with
  | base S => rfl
  | blank => rfl
  | head u g =>
    simp only [GlobalJob.eval]
    rw [global_slice_congr a b (fun n => hq _ (mem_range_self n))]
  | cells u S =>
    simp only [GlobalJob.eval]
    rw [global_slice_congr a b (fun n => hq _ (mem_range_self n))]
  | whole u =>
    simp only [GlobalJob.eval]
    rw [global_slice_congr a b (fun n => hq _ (mem_range_self n))]

/-- The invariant needed by the generic immutable label recursion. -/
structure GlobalBook where
  cut : Set Tag → Path → GIndex → Set ℕ
  congr {H K : Set Tag} {D E : Path} {i : GIndex} :
    Agree D E i →
    (∀ j < i, Terminal H D j = Terminal K E j) →
    cut H D i = cut K E i

theorem GlobalBook.same_cut (B : GlobalBook) {H : Set Tag}
    {D E : Path} {i : GIndex} (a : Agree D E i) : B.cut H D i = B.cut H E i := by
  apply B.congr a
  intro j hj
  ext x
  exact ⟨fun ⟨t, h, e, p, q⟩ => ⟨t,h,e,fun k hk => (p k hk).trans (a k (hk.trans hj)),q⟩,
    fun ⟨t,h,e,p,q⟩ => ⟨t,h,e,fun k hk => (p k hk).trans (a k (hk.trans hj)).symm,q⟩⟩

structure GlobalSchedule where
  job : GIndex → GlobalJob
  early (i j : GIndex) : j ∈ (job i).reads → j < i

def GlobalSchedule.toBook (S : GlobalSchedule) : GlobalBook where
  cut H D i := (S.job i).eval H D
  congr := fun a b => GlobalJob.eval_congr a b (S.early _)

theorem GlobalSchedule.cut_at (S : GlobalSchedule) {i : GIndex} {q : GlobalJob}
    (h : S.job i = q) (H : Set Tag) (D : Path) :
    S.toBook.cut H D i = q.eval H D := by
  change (S.job i).eval H D = q.eval H D
  rw [h]

/-- Every member of the table is covered by a finite initial segment of the
actual first-exit cells. No disjointness of the exits is assumed. -/
theorem exit_subset_initial_cells (H : Set Tag) (D : Path)
    (u : ℕ → GIndex) (n : ℕ) :
    exit H D (u n) ⊆ ⋃ m ≤ n, slice H D u m := by
  intro x hx
  have he : {k : ℕ | x ∈ exit H D (u k)}.Nonempty := ⟨n,hx⟩
  let m := wellFounded_lt.min _ he
  have hm : x ∈ exit H D (u m) := wellFounded_lt.min_mem _ he
  have hmn : m ≤ n := wellFounded_lt.min_le (s := {k | x ∈ exit H D (u k)}) hx
  refine mem_iUnion₂.mpr ⟨m,hmn,hm,?_⟩
  intro hu
  obtain ⟨j,hjm,hj⟩ := mem_iUnion₂.mp hu
  exact hjm.not_ge (wellFounded_lt.min_le (s := {k | x ∈ exit H D (u k)}) hj)

theorem whole_cells_eq_union (H : Set Tag) (D : Path) (u : ℕ → GIndex) :
    ⋃ n, slice H D u n = ⋃ n, exit H D (u n) := by
  apply Subset.antisymm
  · rintro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n,hn.1⟩
  · rintro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    obtain ⟨m,_,hm⟩ := mem_iUnion₂.mp (exit_subset_initial_cells H D u n hn)
    exact mem_iUnion.mpr ⟨m,hm⟩

theorem head_meets_read_finitely (H : Set Tag) (D : Path)
    (u : ℕ → GIndex) (g : ℕ → ℕ) (n : ℕ) :
    (exit H D (u n) ∩ band (slice H D u) g).Finite := by
  have fin : (⋃ m ≤ n, slice H D u m ∩ band (slice H D u) g).Finite :=
    (finite_Iic n).biUnion fun m _ => band_finite (separate_slice H D u) g m
  apply fin.subset
  rintro x ⟨hx,hy⟩
  obtain ⟨m,hm,hx'⟩ := mem_iUnion₂.mp (exit_subset_initial_cells H D u n hx)
  exact mem_iUnion₂.mpr ⟨m,hm,hx',hy⟩

/-- Full-path cover by actual reader tables, with all head jobs present. -/
def GlobalSchedule.HeadCover (S : GlobalSchedule) (F : BIndex → ℕ → ℕ) : Prop :=
  ∀ Y : Set GIndex, Y.Countable →
    ∃ u : ℕ → GIndex, Y ⊆ range u ∧
      ∃ i, S.job i = .whole u ∧
        ∀ k, ∃ t, S.job t = .head u (F k)

/-- Full-path cover by the lifted cell-index splitter jobs. -/
def GlobalSchedule.CellCover (S : GlobalSchedule) (F : GIndex → Set ℕ) : Prop :=
  ∀ Y : Set GIndex, Y.Countable →
    ∃ u : ℕ → GIndex, Y ⊆ range u ∧
      ∃ i, S.job i = .whole u ∧
        ∀ k, ∃ t, S.job t = .cells u (F k)

/-- A closed chunk contains BOTH the actual read indices and every output
needed for its internally directed upper operation. -/
def GlobalSchedule.ClosedHeadChunk (S : GlobalSchedule) (F : BIndex → ℕ → ℕ)
    (C : Set GIndex) : Prop :=
  ∀ Y : Set GIndex, Y.Countable → Y ⊆ C →
    ∃ u : ℕ → GIndex, Y ⊆ range u ∧ range u ⊆ C ∧
      (∃ i ∈ C, S.job i = .whole u) ∧
        ∀ k, ∃ t ∈ C, S.job t = .head u (F k)

end Formalizations.MeetingMAD

namespace Formalizations.MeetingMAD

open Set Cardinal
open InfinitaryCombinatorics Invariants MADTheory MADTheory.ShelahPlate

private theorem global_index_card : #GIndex = R0.splittingNumber :=
  mk_ord_toType _

private theorem global_index_infinite : ℵ₀ ≤ #GIndex := by
  rw [global_index_card]
  exact aleph0_lt_splittingNumber.le

/-- An arbitrary fixed request, with a bounded strict-read set. Jobs may be
    placed strictly after an anchor; no regularity of the height is used. -/
structure GlobalRequest where
  anchor : GIndex
  job : GlobalJob
  bounded : ∀ j ∈ job.reads, j ≤ anchor

/-- Place ≤ s many requests past their actual anchors. Partitioning the
height into fibres of cardinal s avoids any recursive regularity argument. -/
theorem global_place_after {T : Type} (hT : #T ≤ #GIndex) (a : T → GIndex) :
    ∃ e : T ↪ GIndex, ∀ t, a t < e t := by
  classical
  have hprod : #(T × GIndex) ≤ #GIndex := by
    rw [mk_prod, lift_id, lift_id]
    exact (mul_le_mul' hT le_rfl).trans_eq (mul_eq_self global_index_infinite)
  obtain ⟨z⟩ := (Cardinal.le_def _ _).mp hprod
  have ok (t : T) : ∃ j : GIndex, a t < z (t,j) := by
    by_contra! h
    have e : #GIndex ≤ #(Iic (a t)) := mk_le_of_injective
      (f := fun j => (⟨z (t,j), h j⟩ : Iic (a t)))
      (fun _ _ h => congrArg Prod.snd (z.injective (congrArg Subtype.val h)))
    exact (mk_Iic_lt (a t) (by rw [global_index_card, Ordinal.type_toType])
      global_index_infinite).not_ge e
  choose j hj using ok
  exact ⟨⟨fun t => z (t,j t),fun _ _ h => congrArg Prod.fst (z.injective h)⟩,hj⟩

/-- Assign the requests to actual slots, with blanks elsewhere. -/
noncomputable def GlobalSchedule.fromRequests {T : Type}
    (R : T → GlobalRequest) (e : T ↪ GIndex)
    (he : ∀ t, (R t).anchor < e t) : GlobalSchedule := by
  classical
  refine ⟨fun i => if h : i ∈ range e then (R h.choose).job else .blank, ?_⟩
  intro i j hj
  by_cases h : i ∈ range e
  · rw [dif_pos h] at hj
    exact ((R h.choose).bounded j hj).trans_lt
      ((he h.choose).trans_le h.choose_spec.le)
  · rw [dif_neg h] at hj
    exact hj.elim

theorem GlobalSchedule.fromRequests_at {T : Type}
    (R : T → GlobalRequest) (e : T ↪ GIndex) (he : ∀ t, (R t).anchor < e t) (t : T) :
    (GlobalSchedule.fromRequests R e he).job (e t) = (R t).job := by
  classical
  change (if h : e t ∈ range e then (R h.choose).job else .blank) = (R t).job
  have h : e t ∈ range e := mem_range_self t
  rw [dif_pos h,e.injective h.choose_spec]

/-- Actual prescribed reading of a bounded countable table. -/
def ReaderBound (U : GIndex → ℕ → GIndex) : Prop :=
  ∀ i n, U i n ≤ i

def ReaderCover (U : GIndex → ℕ → GIndex) : Prop :=
  ∀ Y : Set GIndex, Y.Countable → ∃ i, Y ⊆ range (U i)

private abbrev HeadRequests := GIndex ⊕ (GIndex × Option BIndex)

private def headReq (U : GIndex → ℕ → GIndex) (hU : ReaderBound U)
    (S : GIndex → Set ℕ) (F : BIndex → ℕ → ℕ) : HeadRequests → GlobalRequest
  | .inl i => ⟨i,.base (S i),by simp [GlobalJob.reads]⟩
  | .inr (i,none) => ⟨i,.whole (U i),by rintro _ ⟨n,rfl⟩; exact hU i n⟩
  | .inr (i,some k) => ⟨i,.head (U i) (F k),by rintro _ ⟨n,rfl⟩; exact hU i n⟩

private theorem headReq_card (bs : boundingNumber ≤ R0.splittingNumber) :
    #HeadRequests ≤ #GIndex := by
  have hB : #BIndex = boundingNumber := mk_ord_toType _
  have hO : #(Option BIndex) ≤ #GIndex := by
    rw [mk_option,hB, global_index_card,
      Cardinal.add_eq_left aleph0_lt_boundingNumber.le
        (one_lt_aleph0.trans aleph0_lt_boundingNumber).le]
    exact bs
  rw [mk_sum,mk_prod,lift_id,lift_id,lift_id]
  have hP := (mul_le_mul' (le_refl (#GIndex)) hO).trans_eq
    (mul_eq_self global_index_infinite)
  exact (add_le_add le_rfl hP).trans_eq (add_eq_self global_index_infinite)

/-- Construct the full head schedule (no assumed placement). It includes every
base test and every member of the head bank plus the whole-union query. -/
theorem exists_global_head_schedule (bs : boundingNumber ≤ R0.splittingNumber)
    {U : GIndex → ℕ → GIndex} (hU : ReaderBound U)
    (S : GIndex → Set ℕ) (F : BIndex → ℕ → ℕ) :
    ∃ J : GlobalSchedule,
      (∀ i, ∃ t, J.job t = .base (S i)) ∧
      (∀ i, (∃ t, J.job t = .whole (U i)) ∧
        ∀ k, ∃ t, J.job t = .head (U i) (F k)) ∧
      (ReaderCover U → J.HeadCover F) := by
  let R := headReq U hU S F
  obtain ⟨e,he⟩ := global_place_after (headReq_card bs) (fun t => (R t).anchor)
  let J := GlobalSchedule.fromRequests R e he
  have baseAt (i : GIndex) : J.job (e (.inl i)) = .base (S i) :=
    GlobalSchedule.fromRequests_at R e he _
  have wholeAt (i : GIndex) : J.job (e (.inr (i,none))) = .whole (U i) :=
    GlobalSchedule.fromRequests_at R e he _
  have headAt (i : GIndex) (k : BIndex) :
      J.job (e (.inr (i,some k))) = .head (U i) (F k) :=
    GlobalSchedule.fromRequests_at R e he _
  refine ⟨J,fun i => ⟨_,baseAt i⟩,
    fun i => ⟨⟨_,wholeAt i⟩,fun k => ⟨_,headAt i k⟩⟩,?_⟩
  intro C Y hY
  obtain ⟨i,hi⟩ := C Y hY
  exact ⟨U i,hi,_,wholeAt i,fun k => ⟨_,headAt i k⟩⟩

private abbrev CellRequests := GIndex ⊕ (GIndex × Option GIndex)

private def cellReq (U : GIndex → ℕ → GIndex) (hU : ReaderBound U)
    (S F : GIndex → Set ℕ) : CellRequests → GlobalRequest
  | .inl i => ⟨i,.base (S i),by simp [GlobalJob.reads]⟩
  | .inr (i,none) => ⟨i,.whole (U i),by rintro _ ⟨n,rfl⟩; exact hU i n⟩
  | .inr (i,some k) => ⟨i,.cells (U i) (F k),by rintro _ ⟨n,rfl⟩; exact hU i n⟩

private theorem cellReq_card : #CellRequests ≤ #GIndex := by
  have hO : #(Option GIndex) = #GIndex := by
    rw [mk_option,Cardinal.add_eq_left global_index_infinite
      (one_lt_aleph0.trans_le global_index_infinite).le]
  rw [mk_sum,mk_prod,lift_id,lift_id,lift_id,hO,mul_eq_self global_index_infinite,
    add_eq_self global_index_infinite]

/-- Full ordinary cell splitter schedule, equally valid when s < b. -/
theorem exists_global_cell_schedule
    {U : GIndex → ℕ → GIndex} (hU : ReaderBound U)
    (S F : GIndex → Set ℕ) :
    ∃ J : GlobalSchedule,
      (∀ i, ∃ t, J.job t = .base (S i)) ∧
      (∀ i, (∃ t, J.job t = .whole (U i)) ∧
        ∀ k, ∃ t, J.job t = .cells (U i) (F k)) ∧
      (ReaderCover U → J.CellCover F) := by
  let R := cellReq U hU S F
  obtain ⟨e,he⟩ := global_place_after cellReq_card (fun t => (R t).anchor)
  let J := GlobalSchedule.fromRequests R e he
  have baseAt (i : GIndex) : J.job (e (.inl i)) = .base (S i) :=
    GlobalSchedule.fromRequests_at R e he _
  have wholeAt (i : GIndex) : J.job (e (.inr (i,none))) = .whole (U i) :=
    GlobalSchedule.fromRequests_at R e he _
  have cellAt (i k : GIndex) :
      J.job (e (.inr (i,some k))) = .cells (U i) (F k) :=
    GlobalSchedule.fromRequests_at R e he _
  refine ⟨J,fun i => ⟨_,baseAt i⟩,
    fun i => ⟨⟨_,wholeAt i⟩,fun k => ⟨_,cellAt i k⟩⟩,?_⟩
  intro C Y hY
  obtain ⟨i,hi⟩ := C Y hY
  exact ⟨U i,hi,_,wholeAt i,fun k => ⟨_,cellAt i k⟩⟩

end Formalizations.MeetingMAD

namespace Formalizations.MeetingMAD

open Set Cardinal
open InfinitaryCombinatorics Invariants MADTheory MADTheory.ShelahPlate

/-- Turn a cardinal-sized cofinal family of countable sequences into actual
earlier-read tables. The boundedness of each countable sequence is the
already-proved cf(s)>ω lemma, not regularity of s. -/
theorem readerCover_of_sequences {T : Type} (hT : #T ≤ #GIndex)
    (u : T → ℕ → GIndex)
    (cover : ∀ Y : Set GIndex, Y.Countable → ∃ t, Y ⊆ range (u t)) :
    ∃ U : GIndex → ℕ → GIndex, ReaderBound U ∧ ReaderCover U := by
  classical
  choose a ha using fun t => split_index_bound (u t)
  obtain ⟨e,he⟩ := global_place_after hT a
  let U (i : GIndex) : ℕ → GIndex :=
    if h : i ∈ range e then u h.choose else fun _ => i
  have earlier (i : GIndex) (n : ℕ) : U i n ≤ i := by
    by_cases h : i ∈ range e
    · simp only [U,dif_pos h]
      exact ((ha h.choose n).trans (he h.choose)).le.trans h.choose_spec.le
    · simp only [U,dif_neg h]; exact le_rfl
  have atE (t : T) : U (e t) = u t := by
    have h : e t ∈ range e := mem_range_self t
    simp only [U,dif_pos h,e.injective h.choose_spec]
  refine ⟨U,earlier,fun Y hY => ?_⟩
  obtain ⟨t,ht⟩ := cover Y hY
  exact ⟨e t,by rwa [atE]⟩

/-- The same input yields a strict reader at every used table index. -/
theorem readerCover_strict_of_sequences {T : Type} (hT : #T ≤ #GIndex)
    (u : T → ℕ → GIndex)
    (cover : ∀ Y : Set GIndex, Y.Countable → ∃ t, Y ⊆ range (u t)) :
    ∃ U : GIndex → ℕ → GIndex, ReaderBound U ∧
      ∀ Y : Set GIndex, Y.Countable →
        ∃ i, Y ⊆ range (U i) ∧ ∀ n, U i n < i := by
  classical
  choose a ha using fun t => split_index_bound (u t)
  obtain ⟨e,he⟩ := global_place_after hT a
  let U (i : GIndex) : ℕ → GIndex :=
    if h : i ∈ range e then u h.choose else fun _ => i
  have atE (t : T) : U (e t) = u t := by
    have h : e t ∈ range e := mem_range_self t
    simp only [U,dif_pos h,e.injective h.choose_spec]
  refine ⟨U,fun i n => ?_,fun Y hY => ?_⟩
  · by_cases h : i ∈ range e
    · simp only [U,dif_pos h]
      exact ((ha h.choose n).trans (he h.choose)).le.trans h.choose_spec.le
    · simp only [U,dif_neg h]; exact le_rfl
  obtain ⟨t,ht⟩ := cover Y hY
  refine ⟨e t,by rwa [atE],fun n => ?_⟩
  rw [atE]
  exact (ha t n).trans (he t)

/-- A concrete b-sized short placement is available on the high side b<s.
It fits the whole-union job as well as all b actual head indices inside the
already-existing placement. -/
theorem exists_short_global_head_schedule
    (bs : boundingNumber < R0.splittingNumber)
    {U : GIndex → ℕ → GIndex} (hU : ReaderBound U) (meet : Meeting U)
    (S : GIndex → Set ℕ) (F : BIndex → ℕ → ℕ) :
    ∃ J : GlobalSchedule,
      (∀ i, ∃ t, J.job t = .base (S i)) ∧
      (∀ i, (∃ t, J.job t = .whole (U i)) ∧
        ∀ k, ∃ t, J.job t = .head (U i) (F k)) ∧
      (ReaderCover U → J.HeadCover F) ∧
      ∀ Y : Set GIndex, boundingNumber ≤ #Y →
        ∃ u : ℕ → GIndex, (range u ∩ Y).Infinite ∧ StrictMono u ∧
          (∃ i, J.job i = .whole u ∧ ∃ y ∈ Y, i < y) ∧
          ∀ k, ∃ i, J.job i = .head u (F k) ∧ ∃ y ∈ Y, i < y := by
  classical
  obtain ⟨P⟩ := exists_placement bs
  have encCard : #(Option BIndex) = #BIndex := by
    rw [mk_option,show #BIndex = boundingNumber from mk_ord_toType _,
      Cardinal.add_eq_left aleph0_lt_boundingNumber.le
        (one_lt_aleph0.trans aleph0_lt_boundingNumber).le]
  obtain ⟨v⟩ := Cardinal.eq.mp encCard
  let code : HeadRequests → GIndex × Option BIndex
    | .inl i => (i,none)
    | .inr (i,k) => (i,some (v k))
  have ci : Function.Injective code := by
    rintro (i | ⟨i,k⟩) (j | ⟨j,l⟩) h
    · exact congrArg Sum.inl (congrArg Prod.fst h)
    · have h' := congrArg Prod.snd h
      change (none : Option BIndex) = some (v l) at h'
      cases h'
    · have h' := congrArg Prod.snd h
      change some (v k) = (none : Option BIndex) at h'
      cases h'
    · have hij : i = j := congrArg (fun p : GIndex × Option BIndex => p.1) h
      have hkl : k = l := v.injective (Option.some.inj (congrArg
        (fun p : GIndex × Option BIndex => p.2) h))
      exact congrArg Sum.inr (Prod.ext hij hkl)
  let R := headReq U hU S F
  let e : HeadRequests ↪ GIndex := ⟨fun t => P.seat (code t),P.seat.injective.comp ci⟩
  have he (t : HeadRequests) : (R t).anchor < e t := by
    cases t with
    | inl i => exact P.later (i,none)
    | inr p =>
      rcases p with ⟨i,k⟩
      cases k
      · exact P.later (i,some (v none))
      · exact P.later (i,some (v (some _)))
  let J := GlobalSchedule.fromRequests R e he
  have baseAt (i : GIndex) : J.job (P.seat (i,none)) = .base (S i) :=
    GlobalSchedule.fromRequests_at R e he (.inl i)
  have wholeAt (i : GIndex) : J.job (P.seat (i,some (v none))) = .whole (U i) :=
    GlobalSchedule.fromRequests_at R e he (.inr (i,none))
  have headAt (i : GIndex) (k : BIndex) :
      J.job (P.seat (i,some (v (some k)))) = .head (U i) (F k) :=
    GlobalSchedule.fromRequests_at R e he (.inr (i,some k))
  refine ⟨J,fun i => ⟨_,baseAt i⟩,
    fun i => ⟨⟨_,wholeAt i⟩,fun k => ⟨_,headAt i k⟩⟩,?_,?_⟩
  · intro C Y hY
    obtain ⟨i,hi⟩ := C Y hY
    exact ⟨U i,hi,_,wholeAt i,fun k => ⟨_,headAt i k⟩⟩
  intro Y hY
  obtain ⟨i,valid,early,capt⟩ := meet.capture_late P Y hY
  exact ⟨U i,capt,valid.1,⟨_,wholeAt i,early (some (v none))⟩,
    fun k => ⟨_,headAt i k,early (some (v (some k)))⟩⟩

end Formalizations.MeetingMAD

namespace Formalizations.MeetingMAD

open Set Cardinal
open InfinitaryCombinatorics Invariants MADTheory MADTheory.ShelahPlate

/-- Restricted placement inside a reserved channel. The explicit strict
cardinality of each read-prefix trace is what permits the injection. -/
theorem global_place_in {T : Type} (A : Set GIndex) (ha : ℵ₀ ≤ #A)
    (hT : #T ≤ #A) (a : T → GIndex)
    (small : ∀ t, #((A ∩ Iic (a t)) : Set GIndex) < #A) :
    ∃ e : T ↪ A, ∀ t, a t < (e t).val := by
  classical
  have hprod : #(T × A) ≤ #A := by
    rw [mk_prod,lift_id,lift_id]
    exact (mul_le_mul' hT le_rfl).trans_eq (mul_eq_self ha)
  obtain ⟨z⟩ := (Cardinal.le_def _ _).mp hprod
  have ok (t : T) : ∃ j : A, a t < (z (t,j)).val := by
    by_contra! h
    have e : #A ≤ #((A ∩ Iic (a t)) : Set GIndex) := mk_le_of_injective
      (f := fun j => (⟨(z (t,j)).val,(z (t,j)).property,h j⟩ :
        ↥(A ∩ Iic (a t))))
      (by
        intro j k eq
        have hv : (z (t,j)).val = (z (t,k)).val := congrArg
          (fun q : ↥(A ∩ Iic (a t)) => q.val) eq
        have hp : (t,j) = (t,k) := z.injective (Subtype.ext hv)
        exact congrArg Prod.snd hp)
    exact (small t).not_ge e
  choose j hj using ok
  exact ⟨⟨fun t => z (t,j t),fun _ _ h => congrArg Prod.fst (z.injective h)⟩,hj⟩

/-- Actual cardinal information of a reserved complete-table channel. It
does not ask for any positive extraction or ideal property. -/
structure ReaderChunk where
  coords : Set GIndex
  slots : Set GIndex
  contained : slots ⊆ coords
  Rows : Type
  read : Rows → ℕ → GIndex
  inside : ∀ r, range (read r) ⊆ coords
  cover : ∀ Y : Set GIndex, Y.Countable → Y ⊆ coords →
    ∃ r, Y ⊆ range (read r)
  anchor : Rows → GIndex
  readBound : ∀ r n, read r n ≤ anchor r
  slotCard : boundingNumber ≤ #slots
  rowCard : #Rows ≤ #slots
  anchorSmall : ∀ r, #((slots ∩ Iic (anchor r)) : Set GIndex) < #slots

abbrev ReaderChunk.Requests (C : ReaderChunk) := C.Rows × Option BIndex

def ReaderChunk.request (C : ReaderChunk) (F : BIndex → ℕ → ℕ) :
    C.Requests → GlobalRequest
  | (r,none) => ⟨C.anchor r,.whole (C.read r),
      by rintro _ ⟨n,rfl⟩; exact C.readBound r n⟩
  | (r,some k) => ⟨C.anchor r,.head (C.read r) (F k),
      by rintro _ ⟨n,rfl⟩; exact C.readBound r n⟩

theorem ReaderChunk.requestCard (C : ReaderChunk) : #C.Requests ≤ #C.slots := by
  have hc : ℵ₀ ≤ #C.slots := aleph0_lt_boundingNumber.le.trans C.slotCard
  have hO : #(Option BIndex) ≤ #C.slots := by
    rw [mk_option,show #BIndex = boundingNumber from mk_ord_toType _,
      Cardinal.add_eq_left aleph0_lt_boundingNumber.le
      (one_lt_aleph0.trans aleph0_lt_boundingNumber).le]
    exact C.slotCard
  rw [ReaderChunk.Requests,mk_prod,lift_id,lift_id]
  exact (mul_le_mul' C.rowCard hO).trans_eq (mul_eq_self hc)

theorem ReaderChunk.place (C : ReaderChunk) :
    ∃ e : C.Requests ↪ C.slots, ∀ q, C.anchor q.1 < (e q).val :=
  global_place_in _ (aleph0_lt_boundingNumber.le.trans C.slotCard)
    C.requestCard (fun q => C.anchor q.1) (fun q => C.anchorSmall q.1)

/-- Disjoint actual reserved channels can be scheduled simultaneously. The
read sets may overlap across chunks; only their output slots are disjoint. -/
theorem exists_joint_closed_schedule {K : Type}
    (C : K → ReaderChunk) (F : BIndex → ℕ → ℕ)
    (disj : ∀ k l, k ≠ l → Disjoint (C k).slots (C l).slots) :
    ∃ S : GlobalSchedule, ∀ k, S.ClosedHeadChunk F (C k).coords := by
  classical
  choose e he using fun k => (C k).place
  let T := Σ k : K, (C k).Requests
  let R (q : T) := (C q.1).request F q.2
  let atSlot (q : T) : GIndex := (e q.1 q.2).val
  have inj : Function.Injective atSlot := by
    rintro ⟨k,q⟩ ⟨l,r⟩ eq
    have kl : k = l := by
      by_contra h
      have eq' : (e k q).val = (e l r).val := eq
      apply Set.disjoint_left.mp (disj k l h) (e k q).property
      rw [eq']
      exact (e l r).property
    subst l
    have qr : q = r := (e k).injective (Subtype.ext eq)
    subst r
    rfl
  let p : T ↪ GIndex := ⟨atSlot,inj⟩
  have hp (q : T) : (R q).anchor < p q := by
    rcases q with ⟨k,r,o⟩
    cases o <;> exact he k _
  let S := GlobalSchedule.fromRequests R p hp
  have inCoords (k : K) (q : (C k).Requests) :
      p ⟨k,q⟩ ∈ (C k).coords :=
    (C k).contained (e k q).property
  refine ⟨S,fun k Y hY hy => ?_⟩
  obtain ⟨r,hr⟩ := (C k).cover Y hY hy
  refine ⟨(C k).read r,hr,(C k).inside r,?_,?_⟩
  · exact ⟨p ⟨k,r,none⟩,inCoords k (r,none),
      GlobalSchedule.fromRequests_at R p hp ⟨k,r,none⟩⟩
  · intro j
    exact ⟨p ⟨k,r,some j⟩,inCoords k (r,some j),
      GlobalSchedule.fromRequests_at R p hp ⟨k,r,some j⟩⟩

end Formalizations.MeetingMAD

namespace Formalizations.MeetingMAD

open Set Cardinal
open InfinitaryCombinatorics Invariants MADTheory MADTheory.ShelahPlate

/-- Countably directed modulo finite, with the upper still one actual guard. -/
def GlobalDirected (F : Set (Set ℕ)) : Prop :=
  ∀ w : ℕ → Set ℕ, (∀ n, w n ∈ F) →
    ∃ W ∈ F, ∀ n, AlmostSubset (w n) W

def GlobalGuards (H : Set Tag) (D : Path) (C : Set GIndex) : Set (Set ℕ) :=
  (fun i => exit H D i) '' C

/-- The purely local positive-head lemma, separated from placement. The
source can be a map pullback on a fixed positive raw. -/
def GlobalHeadCapture (I : SetIdeal ℕ) (F : BIndex → ℕ → ℕ) : Prop :=
  ∀ (R : ℕ → Set ℕ) (X : Set ℕ), Separated R →
    I.Positive (X ∩ ⋃ n, R n) →
    (∀ n, I.Small (fun x => x ∈ X ∩ R n)) →
    ∃ k, I.Positive (X ∩ band R (F k))

/-- A completed true chunk supplies *actual* directed uppers. If the full
union is not opposed, its positive head is chosen, and the head complement
dominates every read exit modulo finite. -/
theorem global_directed_of_closed_head_chunk
    (S : GlobalSchedule) (I : SetIdeal ℕ) (F : BIndex → ℕ → ℕ)
    (cap : GlobalHeadCapture I F)
    (H : Set Tag) (D : Path) (C : Set GIndex) (X : Set ℕ)
    (pos : I.Positive X)
    (closed : S.ClosedHeadChunk F C)
    (signs : ∀ i ∈ C,
      D i = S.toBook.cut H D i ∨ D i = (S.toBook.cut H D i)ᶜ)
    (small : ∀ i ∈ C, I.Small (fun x => x ∈ X ∩ exit H D i)) :
    GlobalDirected (GlobalGuards H D C) := by
  classical
  intro w hw
  choose a ha hea using hw
  obtain ⟨u,inc,ins,⟨i,hi,wi⟩,heads⟩ :=
    closed (range a) (countable_range a) (range_subset_iff.mpr ha)
  have wholeCut : S.toBook.cut H D i = ⋃ n, slice H D u n :=
    S.cut_at wi H D
  have s (n : ℕ) : I.Small (fun x => x ∈ X ∩ slice H D u n) :=
    I.subset_small (small (u n) (ins (mem_range_self n))) fun _ h => ⟨h.1,h.2.1⟩
  have readIncluded (n : ℕ) : w n ⊆ ⋃ m, slice H D u m := by
    obtain ⟨m,hm⟩ := inc (mem_range_self n)
    rw [whole_cells_eq_union,← hea n,← hm]
    exact subset_iUnion (fun m => exit H D (u m)) m
  rcases signs i hi with hsign | hsign
  · have pu : I.Positive (X ∩ ⋃ n, slice H D u n) := by
      intro bad
      apply pos
      apply I.subset_small (I.union_small bad (small i hi))
      intro x hx
      by_cases h : x ∈ ⋃ n, slice H D u n
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr ⟨hx,Or.inl (by rw [hsign,wholeCut]; exact h)⟩
    obtain ⟨k,hp⟩ := cap (slice H D u) X (separate_slice _ _ _) pu s
    obtain ⟨j,hj,wj⟩ := heads k
    have cutj : S.toBook.cut H D j = band (slice H D u) (F k) :=
      S.cut_at wj H D
    have posSign : D j = band (slice H D u) (F k) := by
      rcases signs j hj with e | e
      · exact e.trans cutj
      · exfalso
        apply hp
        exact I.subset_small (small j hj) fun x hx => ⟨hx.1,Or.inl
          (by rw [e,cutj,compl_compl]; exact hx.2)⟩
    refine ⟨exit H D j,⟨j,hj,rfl⟩,fun n => ?_⟩
    obtain ⟨m,hm⟩ := inc (mem_range_self n)
    have eq : w n = exit H D (u m) := (hea n).symm.trans (congrArg (exit H D) hm.symm)
    rw [eq]
    apply (head_meets_read_finitely H D u (F k) m).subset
    rintro x ⟨hx,hnot⟩
    refine ⟨hx,?_⟩
    by_contra h
    exact hnot (Or.inl (by rw [posSign]; exact h))
  · refine ⟨exit H D i,⟨i,hi,rfl⟩,fun n => almostSubset_of_subset ?_⟩
    intro x hx
    exact Or.inl (by rw [hsign,wholeCut,compl_compl]; exact readIncluded n hx)

/-- A fixed finite-to-one restriction preserves ACTUAL mod-Fin directedness,
not just rank inequalities. -/
theorem global_directed_pullback {X : Type} {F : Set (Set ℕ)}
    (hF : GlobalDirected F) (f : X → ℕ) (Q : Set X)
    (hf : ∀ v : Set ℕ, v.Finite → (Q ∩ f ⁻¹' v).Finite) :
    ∀ w : ℕ → Set X, (∀ n, w n ∈ (fun W : Set ℕ => Q ∩ f ⁻¹' W) '' F) →
      ∃ W ∈ (fun W : Set ℕ => Q ∩ f ⁻¹' W) '' F, ∀ n, (w n \ W).Finite := by
  classical
  intro w hw
  choose a ha hea using hw
  obtain ⟨U,hU,hup⟩ := hF a ha
  refine ⟨Q ∩ f ⁻¹' U,⟨U,hU,rfl⟩,fun n => ?_⟩
  apply (hf (a n \ U) (hup n)).subset
  intro x hx
  have h : x ∈ Q ∩ f ⁻¹' a n := by
    have e : Q ∩ f ⁻¹' a n = w n := hea n
    rw [e]
    exact hx.1
  exact ⟨h.1,h.2,fun hu => hx.2 ⟨h.1,hu⟩⟩

end Formalizations.MeetingMAD

namespace Formalizations.MeetingMAD

open Set Cardinal
open InfinitaryCombinatorics Invariants MADTheory MADTheory.ShelahPlate

/-- Closed chunks can reuse the completed jobs of earlier local reader
blocks. Only the actual reserved output channels, not the derived chunks,
need be disjoint. -/
theorem GlobalSchedule.closed_of_bounded_cover (S : GlobalSchedule)
    (F : BIndex → ℕ → ℕ) {C : Set GIndex} {K : Type}
    (A : K → Set GIndex) (inc : ∀ k, A k ⊆ C)
    (closed : ∀ k, S.ClosedHeadChunk F (A k))
    (cover : ∀ Y : Set GIndex, Y.Countable → Y ⊆ C → ∃ k, Y ⊆ A k) :
    S.ClosedHeadChunk F C := by
  intro Y hY hy
  obtain ⟨k,hk⟩ := cover Y hY hy
  obtain ⟨u,hu,hi,⟨j,hj,wj⟩,heads⟩ := closed k Y hY hk
  refine ⟨u,hu,hi.trans (inc k),⟨j,inc k hj,wj⟩,fun b => ?_⟩
  obtain ⟨t,ht,wt⟩ := heads b
  exact ⟨t,inc k ht,wt⟩

/-- The needed prefix property is purely chronological and allows actual
earlier-reader chunk reuse. This is not a dedicated-channel assumption for
every target prefix (that stronger demand would run into pressing down). -/
def GlobalSchedule.PrefixChunks (S : GlobalSchedule)
    (F : BIndex → ℕ → ℕ) : Prop :=
  ∀ i : GIndex, ∃ C : ℕ → Set GIndex,
    (∀ n, C n ⊆ Iio i) ∧
    (∀ j < i, ∃ n, j ∈ C n) ∧
    ∀ n, S.ClosedHeadChunk F (C n) ∨ #(C n) < min boundingNumber R0.splittingNumber

/-- In the small-height branch every actual proper prefix is a single
small chunk. No cardinal closure or head tests are needed there. -/
theorem smallHeight_prefixChunks (hs : R0.splittingNumber ≤ boundingNumber)
    (S : GlobalSchedule) (F : BIndex → ℕ → ℕ) : S.PrefixChunks F := by
  intro i
  refine ⟨fun _ => Iio i,fun _ => Subset.rfl,fun j hj => ⟨0,hj⟩,fun n => Or.inr ?_⟩
  rw [min_eq_right hs]
  exact (show #(Iio i) < R0.splittingNumber from lt_ord.mp (Ordinal.typein_lt_self i))

end Formalizations.MeetingMAD

namespace Formalizations.MeetingMAD

open Set Cardinal
open InfinitaryCombinatorics Invariants MADTheory MADTheory.ShelahPlate

/-- A dedicated base channel can coexist with all local completed reader
blocks. The global full-path reader block may be one of the C k; derived
prefix chunks can then reuse earlier outputs. -/
theorem exists_joint_closed_schedule_with_base {K : Type}
    (C : K → ReaderChunk) (F : BIndex → ℕ → ℕ)
    (disj : ∀ k l, k ≠ l → Disjoint (C k).slots (C l).slots)
    (A₀ : Set GIndex) (c₀ : #A₀ = #GIndex)
    (disj₀ : ∀ k, Disjoint A₀ (C k).slots)
    (base : GIndex → Set ℕ) :
    ∃ S : GlobalSchedule, (∀ i, ∃ t, S.job t = .base (base i)) ∧
      ∀ k, S.ClosedHeadChunk F (C k).coords := by
  classical
  have hsmall (i : GIndex) : #((A₀ ∩ Iic i) : Set GIndex) < #A₀ := by
    rw [c₀]
    exact (mk_le_mk_of_subset inter_subset_right).trans_lt
      (mk_Iic_lt _ (by rw [global_index_card, Ordinal.type_toType]) global_index_infinite)
  obtain ⟨e₀,he₀⟩ := global_place_in A₀ (c₀.symm ▸ global_index_infinite)
    c₀.ge id hsmall
  choose e he using fun k => (C k).place
  let T := GIndex ⊕ (Σ k : K, (C k).Requests)
  let R : T → GlobalRequest
    | .inl i => ⟨i,.base (base i),by simp [GlobalJob.reads]⟩
    | .inr q => (C q.1).request F q.2
  let atSlot : T → GIndex
    | .inl i => (e₀ i).val
    | .inr q => (e q.1 q.2).val
  have inj : Function.Injective atSlot := by
    intro p q eq
    rcases p with i | ⟨k,r⟩ <;> rcases q with j | ⟨l,s⟩
    · exact congrArg Sum.inl (e₀.injective (Subtype.ext eq))
    · have h : (e₀ i).val = (e l s).val := eq
      exfalso
      exact Set.disjoint_left.mp (disj₀ l) (e₀ i).property
        (by rw [h]; exact (e l s).property)
    · have h : (e k r).val = (e₀ j).val := eq
      exfalso
      exact Set.disjoint_left.mp (disj₀ k) (e₀ j).property
        (by rw [← h]; exact (e k r).property)
    · have h : (e k r).val = (e l s).val := eq
      have kl : k = l := by
        by_contra hne
        exact Set.disjoint_left.mp (disj k l hne) (e k r).property
          (by rw [h]; exact (e l s).property)
      subst l
      have rs : r = s := (e k).injective (Subtype.ext h)
      subst s
      rfl
  let p : T ↪ GIndex := ⟨atSlot,inj⟩
  have hp (q : T) : (R q).anchor < p q := by
    rcases q with i | ⟨k,r,o⟩
    · exact he₀ i
    · cases o <;> exact he k _
  let S := GlobalSchedule.fromRequests R p hp
  have inCoords (k : K) (q : (C k).Requests) :
      p (.inr ⟨k,q⟩) ∈ (C k).coords :=
    (C k).contained (e k q).property
  refine ⟨S,fun i => ⟨p (.inl i),GlobalSchedule.fromRequests_at R p hp (.inl i)⟩,
    fun k Y hY hy => ?_⟩
  obtain ⟨r,hr⟩ := (C k).cover Y hY hy
  refine ⟨(C k).read r,hr,(C k).inside r,?_,?_⟩
  · exact ⟨p (.inr ⟨k,r,none⟩),inCoords k (r,none),
      GlobalSchedule.fromRequests_at R p hp (.inr ⟨k,r,none⟩)⟩
  · intro j
    exact ⟨p (.inr ⟨k,r,some j⟩),inCoords k (r,some j),
      GlobalSchedule.fromRequests_at R p hp (.inr ⟨k,r,some j⟩)⟩

/-- The global reader bank fits one full-size reserved slot channel. -/
noncomputable def ReaderChunk.of_full_channel
    {T : Type} (hT : #T ≤ #GIndex) (u : T → ℕ → GIndex)
    (cover : ∀ Y : Set GIndex, Y.Countable → ∃ t, Y ⊆ range (u t))
    (bs : boundingNumber ≤ R0.splittingNumber)
    (A : Set GIndex) (c : #A = #GIndex) : ReaderChunk := by
  classical
  have hb (t : T) : ∃ i, ∀ n, u t n ≤ i := by
    obtain ⟨i,hi⟩ := split_index_bound (u t)
    exact ⟨i,fun n => (hi n).le⟩
  choose a ha using hb
  refine ⟨univ,A,subset_univ _,T,u,fun _ => subset_univ _,
    fun Y hY _ => cover Y hY,a,ha,?_,hT.trans_eq c.symm,?_⟩
  · rw [c,global_index_card]
    exact bs
  · intro t
    rw [c]
    exact (mk_le_mk_of_subset inter_subset_right).trans_lt
      (mk_Iic_lt _ (by rw [global_index_card, Ordinal.type_toType]) global_index_infinite)

/-- A *derived* chunk is supplied by an actual family of local completed
table blocks that is cofinal for its countable subreads. Only local output
slots are required to be disjoint in the calendar. -/
def ReaderChunk.Covered {K : Type} (C : K → ReaderChunk)
    (D : Set GIndex) : Prop :=
  ∀ Y : Set GIndex, Y.Countable → Y ⊆ D →
    ∃ k, Y ⊆ (C k).coords ∧ (C k).coords ⊆ D

/-- Exact ordinal/cardinal input for the high-height global schedule;
does not mention ideals, positive elements or (almost) disjoint families. -/
structure ReaderCalendar where
  K : Type
  C : K → ReaderChunk
  disjoint : ∀ k l, k ≠ l → Disjoint (C k).slots (C l).slots
  baseSlots : Set GIndex
  baseCard : #baseSlots = #GIndex
  baseDisjoint : ∀ k, Disjoint baseSlots (C k).slots
  full : ∃ k, (C k).coords = Set.univ
  prefixCover : ∀ i : GIndex, ∃ D : ℕ → Set GIndex,
    (∀ n, D n ⊆ Iio i) ∧ (∀ j < i, ∃ n, j ∈ D n) ∧
    ∀ n, ReaderChunk.Covered C (D n) ∨
      #(D n) < min boundingNumber R0.splittingNumber

/-- No further placement work is hidden in the source-specific final
recursion: a calendar yields the actual global job book. -/
theorem ReaderCalendar.schedule (C : ReaderCalendar) (F : BIndex → ℕ → ℕ)
    (G : GIndex → Set ℕ) :
    ∃ S : GlobalSchedule, (∀ k, ∃ i, S.job i = .base (G k)) ∧
      S.HeadCover F ∧ S.PrefixChunks F := by
  obtain ⟨S,base,closed⟩ := exists_joint_closed_schedule_with_base
    C.C F C.disjoint C.baseSlots C.baseCard C.baseDisjoint G
  obtain ⟨k,hk⟩ := C.full
  have full := closed k
  rw [hk] at full
  have fullCover : S.HeadCover F := by
    intro Y hY
    obtain ⟨u,hu,_,⟨i,_,hi⟩,heads⟩ := full Y hY (subset_univ _)
    exact ⟨u,hu,i,hi,fun k => by
      obtain ⟨t,_,ht⟩ := heads k
      exact ⟨t,ht⟩⟩
  refine ⟨S,base,fullCover,fun i => ?_⟩
  obtain ⟨D,inc,cov,e⟩ := C.prefixCover i
  refine ⟨D,inc,cov,fun n => ?_⟩
  rcases e n with c | small
  · left
    intro Y hY hsub
    obtain ⟨r,hr,rd⟩ := c Y hY hsub
    obtain ⟨u,hu,ui,⟨j,hj,t⟩,hs⟩ := closed r Y hY hr
    exact ⟨u,hu,ui.trans rd,⟨j,rd hj,t⟩,fun k => by
      obtain ⟨l,hl,t⟩ := hs k
      exact ⟨l,rd hl,t⟩⟩
  · exact Or.inr small

end Formalizations.MeetingMAD