import Formalizations.KatetovMaximalMADSplitting.SingleChoice
import Mathlib.SetTheory.Cardinal.Regular

namespace InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
open Set Cardinal MADTheory SetIdeal Invariants
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable

variable {E : SIndex → Set ℕ} (a : Stage E)

/-- For a row read, each mask is a positive subset of a different original
row. This is the common extraction interface for the two cardinal regimes. -/
structure RowRead (X : ℕ → Set ℕ) where
  read : BranchRead a (generatedIdeal a.family)
  index : ℕ → ℕ
  increasing : StrictMono index
  subset : ∀ n, read.mask n ⊆ X (index n)

theorem rowRead_exists (hs : R0.splittingNumber = ℵ₁) (ha : a.Small)
    (Epos : PositiveSplitters (range E)) (Ecol : ColumnSplitting (range E))
    (X : ℕ → Set ℕ) (hX : ∀ n, ¬ InIdeal a.family (X n)) :
    Nonempty (RowRead a X) := by
  classical
  let J := positiveRowIdeal a.family X
  have hSplit (n : Node a.M J E) (q : a.P) (hq : q ∈ n.active) :
      ∃ i, n.CanSplit a.M J E q i := by
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := row_split_active a.M a.seeds Ecol
      (fun Y hY => by
        obtain ⟨s⟩ := singleChoice_exists a hs ha Epos Y hY
        exact ⟨range s.f,s.subset,infinite_range_of_injective s.mono.injective,s.orthogonal⟩)
      q X n.positive (n.range_contains q hq)
    exact ⟨i,hi⟩
  have hU : J.Positive univ := by
    intro h
    apply (infinite_univ : (univ : Set ℕ).Infinite)
    exact h.subset (fun n _ => by simpa using hX n)
  obtain ⟨b,hb⟩ := Stage.branchRead_exists a J
    (fun C hC => positiveRowIdeal_small_of_generated hC) hs ha univ hU hSplit
  let G (n : ℕ) := {i | ¬ InIdeal a.family (X i ∩ b.mask n)}
  have hG (n : ℕ) : (G n).Infinite := b.positive n
  let f := risingSelector G hG
  have hf := risingSelector_strictMono G hG
  have hfn (n : ℕ) := risingSelector_mem G hG n
  let mask (n : ℕ) := X (f n) ∩ b.mask n
  have hm (n : ℕ) : mask n ⊆ b.mask n := inter_subset_right
  refine ⟨⟨⟨mask,hfn,b.W,b.Wsmall,b.one_mem,b.label,b.fresh,?_,?_,?_,?_⟩,
    f,hf,fun _ => inter_subset_left⟩⟩
  · intro q hq
    obtain ⟨N,hN⟩ := b.range_tail q hq
    exact ⟨N,fun n hn => (hm n).trans (hN n hn)⟩
  · intro q hq i
    obtain ⟨N,hN⟩ := b.bit_tail q hq i
    exact ⟨N,fun n hn => (hm n).trans (hN n hn)⟩
  · intro q hq h l hl he
    obtain ⟨N,hN|⟨hW,hN⟩⟩ := b.primitive_tail q hq h l hl he
    · exact ⟨N,Or.inl (fun n hn => (hm n).trans (hN n hn))⟩
    · exact ⟨N,Or.inr ⟨hW,fun n hn => (hm n).trans (hN n hn)⟩⟩
  · intro q hq C l hl he
    obtain ⟨N,hN⟩ := b.delete_tail q hq C l hl he
    exact ⟨N,fun n hn => (hm n).trans (hN n hn)⟩

/-- Cardinal bound for the union of all locally active maps in §5. -/
theorem row_active_small {X : ℕ → Set ℕ} (b : RowRead a X)
    (s : ∀ n, SingleChoice a (b.read.mask n))
    (hr : (R0.splittingNumber : Cardinal.{0}).IsRegular)
    (hu : ℵ₀ < R0.splittingNumber) :
    #(show Set a.P from b.read.W ∪ ⋃ n, (s n).W) < R0.splittingNumber := by
  have hh : #(⋃ n, (s n).W) < R0.splittingNumber :=
    mk_iUnion_le_sum_mk.trans_lt (sum_lt_of_isRegular hr (mk_nat.trans_lt hu) (fun n => (s n).Wsmall))
  exact (mk_union_le _ _).trans_lt (add_lt_of_lt hu.le b.read.Wsmall hh)

/-- A uniform finite error on late rows and finite intersections on each
early row give a finite intersection with their countable union. -/
theorem row_union_finite {X : ℕ → Set ℕ} (b : RowRead a X)
    (Y : ℕ → Set ℕ) (hY : ∀ n, Y n ⊆ b.read.mask n) {C : Set ℕ}
    (hC : b.read.TailAvoid C) (h₀ : ∀ n, (Y n ∩ C).Finite) :
    ((⋃ n,Y n) ∩ C).Finite := by
  obtain ⟨N,F,hF,hN⟩ := hC
  apply (((finite_lt_nat N).biUnion fun n _ => h₀ n).union hF).subset
  intro x hx
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx.1
  by_cases h : n < N
  · exact Or.inl (mem_iUnion₂.mpr ⟨n,h,hn,hx.2⟩)
  · exact Or.inr (hN n (Nat.le_of_not_gt h) ⟨hY n hn,hx.2⟩)


variable {a : Stage E} {X : ℕ → Set ℕ} (b : RowRead a X)
variable (s : ∀ n, SingleChoice a (b.read.mask n))

def rowSet (n : ℕ) : Set ℕ := range (s n).f

def rowActive : Set a.P := b.read.W ∪ ⋃ n, (s n).W

theorem rowSet_subset (n : ℕ) : rowSet b s n ⊆ b.read.mask n := (s n).subset

theorem rowSet_infinite (n : ℕ) : (rowSet b s n).Infinite :=
  infinite_range_of_injective (s n).mono.injective

theorem rowSet_orthogonal (n : ℕ) : rowSet b s n ∈ Orthogonal a.family :=
  (s n).orthogonal

theorem rowUnion_orthogonal : (⋃ n,rowSet b s n) ∈ Orthogonal a.family := by
  intro C hC
  exact row_union_finite a b (rowSet b s) (fun n => rowSet_subset b s n) (b.read.actor_tail hC)
    (fun n => rowSet_orthogonal b s n C hC)

/-- Fixed finite error bound for an inactive map along all sufficiently late
rows. This is the cutoff needed for its finite-column representation. -/
noncomputable def inactiveCutoff (p : a.P) : ℕ :=
  if h : p ∉ b.read.W then (b.read.map_inactive_tail p h).choose else 0

theorem inactiveCutoff_spec (p : a.P) (hp : p ∉ b.read.W) :
    ∃ F : Set ℕ, F.Finite ∧ ∀ n ≥ inactiveCutoff b p,
      b.read.mask n ∩ range (a.M.repr p) ⊆ F := by
  classical
  unfold inactiveCutoff
  rw [dite_eq_left hp]
  exact (b.read.map_inactive_tail p hp).choose_spec

def keepColumn (p : a.P) (n : ℕ) : Prop :=
  p ∈ (s n).W ∧ (p ∈ b.read.W ∨ n < inactiveCutoff b p)

noncomputable def column (A : Set ℕ) (p : a.P) (n : ℕ) : Set ℕ :=
  if keepColumn b s p n then a.M.repr p ⁻¹' (A ∩ rowSet b s n) else ∅

theorem column_subset (A : Set ℕ) (p : a.P) (n : ℕ) :
    column b s A p n ⊆ a.M.repr p ⁻¹' A := by
  classical
  unfold column
  split
  · exact preimage_mono inter_subset_left
  · exact empty_subset _

theorem column_eq_empty_of_not_active (A : Set ℕ) (p : a.P) (hp : p ∉ rowActive b s) :
    ∀ n, column b s A p n = ∅ := by
  intro n
  have hn : ¬ keepColumn b s p n := fun h => hp (Or.inr (mem_iUnion.mpr ⟨n,h.1⟩))
  simp [column,hn]

theorem late_active_column (p : a.P) (hp : p ∈ b.read.W) :
    ∃ N, ∀ n ≥ N, keepColumn b s p n := by
  obtain ⟨N,hN⟩ := b.read.range_tail p hp
  refine ⟨N,fun n hn => ⟨?_,Or.inl hp⟩⟩
  by_contra hp'
  have hi := rowSet_infinite b s n
  apply hi
  have hf := (s n).inactive p hp'
  have he : a.M.repr p '' (a.M.repr p ⁻¹' rowSet b s n) = rowSet b s n :=
    image_preimage_eq_of_subset ((rowSet_subset b s n).trans (hN n hn))
  rw [← he]
  exact hf.image _

theorem column_union_eq {A : Set ℕ} (hA : A ⊆ ⋃ n,rowSet b s n) (p : a.P) :
    SetEqFin (a.M.repr p ⁻¹' A) (⋃ n,column b s A p n) := by
  classical
  refine ⟨?_,almostSubset_of_subset (iUnion_subset (column_subset b s A p))⟩
  have haux : ∃ N, ∃ F : Set ℕ, F.Finite ∧
      (∀ n < N, ((a.M.repr p ⁻¹' (A∩rowSet b s n)) \ column b s A p n).Finite) ∧
      ∀ n ≥ N, ((a.M.repr p ⁻¹' (A∩rowSet b s n)) \ column b s A p n) ⊆ F := by
    by_cases hp : p ∈ b.read.W
    · obtain ⟨N,hN⟩ := late_active_column b s p hp
      refine ⟨N,∅,finite_empty,?_,?_⟩
      · intro n hn
        by_cases hm : p ∈ (s n).W
        · simp [column,keepColumn,hm,hp]
        · exact ((s n).inactive p hm).subset (fun x hx => hx.1.2)
      · intro n hn
        simp [column,hN n hn]
    · obtain ⟨F,hF,hN⟩ := inactiveCutoff_spec b p hp
      refine ⟨inactiveCutoff b p,a.M.repr p ⁻¹' F,hF.preimage (a.M.injective p).injOn,?_,?_⟩
      · intro n hn
        by_cases hm : p ∈ (s n).W
        · simp [column,keepColumn,hm,hn]
        · exact ((s n).inactive p hm).subset (fun x hx => hx.1.2)
      · intro n hn x hx
        exact hN n hn ⟨rowSet_subset b s n hx.1.2,mem_range_self _⟩
  obtain ⟨N,F,hF,hN,hF'⟩ := haux
  apply (((finite_lt_nat N).biUnion fun n hn => hN n hn).union hF).subset
  rintro x ⟨hx,hnot⟩
  obtain ⟨n,hn⟩ := mem_iUnion.mp (hA hx)
  have hx' : x ∈ (a.M.repr p ⁻¹' (A ∩ rowSet b s n)) \ column b s A p n :=
    ⟨⟨hx,hn⟩,fun h => hnot (mem_iUnion.mpr ⟨n,h⟩)⟩
  by_cases hn' : n < N
  · exact Or.inl (mem_iUnion₂.mpr ⟨n,hn',hx'⟩)
  · exact Or.inr (hF' n (Nat.le_of_not_gt hn') hx')

theorem row_preimage_finite_outside {A : Set ℕ} (hA : A ⊆ ⋃ n,rowSet b s n)
    (p : a.P) (hp : p ∉ rowActive b s) : (a.M.repr p ⁻¹' A).Finite := by
  have h := (column_union_eq b s hA p).1
  have he : (⋃ n,column b s A p n) = ∅ := by
    simp [column_eq_empty_of_not_active b s A p hp]
  rw [he] at h
  simpa [AlmostSubset] using h

def columnRecords (A : Set ℕ) : Set (Set ℕ × Label) :=
  (fun r : rowActive b s × ℕ => (column b s A r.1.val r.2,(s r.2).label r.1.val)) ''
    {r : rowActive b s × ℕ | keepColumn b s r.1.val r.2}

def tailRecords (A : Set ℕ) : Set (Set ℕ × Label) :=
  range (fun p : b.read.W => ((⋃ n,column b s A p.val n),b.read.label p.val))

def rowRecords (A : Set ℕ) : Set (Set ℕ × Label) :=
  columnRecords b s A ∪ tailRecords b s A

theorem rowRecords_small (A : Set ℕ)
    (hW : #(rowActive b s) < R0.splittingNumber) (hu : ℵ₀ < R0.splittingNumber) :
    #(rowRecords b s A) < R0.splittingNumber := by
  have hc : #(columnRecords b s A) < R0.splittingNumber := by
    apply mk_image_le.trans_lt
    apply (mk_set_le _).trans_lt
    rw [mk_prod,lift_id,lift_id,mk_nat]
    exact mul_lt_of_lt hu.le hW hu
  have ht : #(tailRecords b s A) < R0.splittingNumber :=
    mk_range_le.trans_lt b.read.Wsmall
  exact (mk_union_le _ _).trans_lt (add_lt_of_lt hu.le hc ht)

theorem rowRecords_fresh (A : Set ℕ) :
    ∀ r ∈ rowRecords b s A, r.2 ∉ a.labels := by
  rintro _ (h|h)
  · obtain ⟨⟨p,n⟩,hp,rfl⟩ := h
    exact (s n).fresh p.val hp.1
  · obtain ⟨p,rfl⟩ := h
    exact fun h => b.read.fresh p.val p.property _ h (Label.extends_refl _)

theorem rowRecords_ideal (A : Set ℕ) :
    ∀ C l, (C,l) ∈ rowRecords b s A →
      InIdeal (ReducedFamily a.M (insert A a.seeds)) C := by
  have h (p : a.P) : InIdeal (ReducedFamily a.M (insert A a.seeds)) (a.M.repr p ⁻¹' A) :=
    reducedFamily_preimage a.M (insert A a.seeds) p (seed_small (mem_insert _ _))
  rintro C l (hc|hc)
  · obtain ⟨⟨p,n⟩,hp,he⟩ := hc
    have hh : column b s A p.val n = C := congrArg Prod.fst he
    rw [← hh]
    exact (h p.val).mono (column_subset b s A p.val n)
  · obtain ⟨p,he⟩ := hc
    have hh : (⋃ n,column b s A p.val n) = C := congrArg Prod.fst he
    rw [← hh]
    exact (h p.val).mono (iUnion_subset (column_subset b s A p.val))

theorem rowRecords_book {A : Set ℕ} (hA : A ⊆ ⋃ n,rowSet b s n) (p : a.P) :
    ∃ C : ℕ → Set ℕ, SetEqFin (a.M.repr p ⁻¹' A) (⋃ n,C n) ∧
      (∀ n, C n = ∅ ∨ ∃ l, (C n,l) ∈ rowRecords b s A ∧ l.Carries E (C n)) ∧
      ((∃ N, ∀ n ≥ N, C n = ∅) ∨
        ∃ l, ((⋃ n,C n),l) ∈ rowRecords b s A ∧ l.TailCarries E C) := by
  classical
  refine ⟨column b s A p,column_union_eq b s hA p,?_,?_⟩
  · intro n
    by_cases hk : keepColumn b s p n
    · have hp : p ∈ rowActive b s := Or.inr (mem_iUnion.mpr ⟨n,hk.1⟩)
      refine Or.inr ⟨(s n).label p,Or.inl ⟨(⟨p,hp⟩,n),hk,rfl⟩,?_⟩
      intro i
      have h := (s n).carries p hk.1 i
      have hs : column b s A p n ⊆ a.M.repr p ⁻¹' range (s n).f := by
        rw [column,ite_eq_left hk]
        exact preimage_mono inter_subset_right
      exact (almostSubset_of_subset hs).trans h
    · exact Or.inl (by simp [column,hk])
  · by_cases hp : p ∈ b.read.W
    · right
      refine ⟨b.read.label p,Or.inr ⟨⟨p,hp⟩,rfl⟩,?_⟩
      intro i
      obtain ⟨N,hN⟩ := b.read.bit_tail p hp i
      refine ⟨N,fun n hn => ?_⟩
      unfold column
      split
      · intro x hx
        have h : a.M.repr p x ∈ a.M.repr p '' side (E i.val) ((b.read.label p).bit i) :=
          hN n hn (rowSet_subset b s n hx.2)
        obtain ⟨y,hy,he⟩ := h
        have hxy := a.M.injective p he
        rwa [← hxy]
      · exact empty_subset _
    · left
      refine ⟨inactiveCutoff b p,fun n hn => ?_⟩
      simp [column,keepColumn,hp,not_lt_of_ge hn]


include b in
/-- Common §5 extraction. The output is a genuine new orthogonal seed,
with all inverse seed records and a small fresh ledger. -/
theorem row_seed_from_read (hsb : R0.splittingNumber ≤ boundingNumber)
    (hreg : (R0.splittingNumber : Cardinal.{0}).IsRegular)
    (hu : ℵ₀ < R0.splittingNumber)
    (single : ∀ Y, ¬ InIdeal a.family Y → Nonempty (SingleChoice a Y)) :
    ∃ Y : Set ℕ, Y.Infinite ∧ Y ∈ Orthogonal a.family ∧
      (∀ p q : a.P, p ≠ q →
        ((a.M.repr p ⁻¹' Y) ∩ (a.M.repr q ⁻¹' Y)).Finite) ∧
      {n | (X n ∩ Y).Infinite}.Infinite ∧
      ∃ R : Set (Set ℕ × Label), #R < R0.splittingNumber ∧
        (∀ r ∈ R, r.2 ∉ a.labels) ∧
        (∀ C l, (C,l) ∈ R → InIdeal (ReducedFamily a.M (insert Y a.seeds)) C) ∧
        ∀ p : a.P, ∃ C : ℕ → Set ℕ,
          SetEqFin (a.M.repr p ⁻¹' Y) (⋃ n,C n) ∧
          (∀ n, C n = ∅ ∨ ∃ l, (C n,l) ∈ R ∧ l.Carries E (C n)) ∧
          ((∃ N, ∀ n ≥ N, C n = ∅) ∨
            ∃ l, ((⋃ n,C n),l) ∈ R ∧ l.TailCarries E C) := by
  classical
  let s (n : ℕ) := Classical.choice (single (b.read.mask n) (b.read.positive n))
  have hW := row_active_small a b s hreg hu
  obtain ⟨f,hf,hsub,hhit,hsparse,hind⟩ := sparse_rows_lt_b a.M (rowActive b s)
    (hW.trans_le hsb) (rowSet b s) (rowSet_infinite b s)
  let Y := range f
  have hInf : Y.Infinite := infinite_range_of_injective hf.injective
  have hOrth : Y ∈ Orthogonal a.family := fun C hC =>
    (rowUnion_orthogonal b s C hC).subset (inter_subset_inter_left _ hsub)
  have hInd (p q : a.P) (hne : p ≠ q) :
      ((a.M.repr p ⁻¹' Y) ∩ (a.M.repr q ⁻¹' Y)).Finite := by
    by_cases hp : p ∈ rowActive b s
    · by_cases hq : q ∈ rowActive b s
      · exact hind p hp q hq hne
      · exact (row_preimage_finite_outside b s hsub q hq).subset inter_subset_right
    · exact (row_preimage_finite_outside b s hsub p hp).subset inter_subset_left
  have hHit : {n | (X n ∩ Y).Infinite}.Infinite := by
    apply (infinite_range_of_injective b.increasing.injective).mono
    rintro _ ⟨n,rfl⟩
    have hh : (Y ∩ rowSet b s n).Infinite := hhit n
    exact hh.mono (show Y ∩ rowSet b s n ⊆ X (b.index n) ∩ Y from
      fun x hx => ⟨b.subset n (rowSet_subset b s n hx.2),hx.1⟩)
  exact ⟨Y,hInf,hOrth,hInd,hHit,rowRecords b s Y,rowRecords_small b s Y hW hu,
    rowRecords_fresh b s Y,rowRecords_ideal b s Y,rowRecords_book b s hsub⟩

end
end InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
