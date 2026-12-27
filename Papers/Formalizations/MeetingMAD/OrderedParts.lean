import Formalizations.MeetingMAD.Collapse
import Mathlib.Data.Finset.Sort

namespace Formalizations.MeetingMAD

open Set

def Separated (A B : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, x < y

def InitialPart (A B : Finset ℕ) : Prop :=
  A ⊆ B ∧ Separated A (B \ A)

theorem Separated.disjoint {A B : Finset ℕ} (h : Separated A B) :
    Disjoint A B := Finset.disjoint_left.mpr (fun x hx hy => (lt_irrefl x (h x hx x hy)))

theorem InitialPart.trans {A B C : Finset ℕ}
    (hAB : InitialPart A B) (hBC : InitialPart B C) : InitialPart A C := by
  refine ⟨hAB.1.trans hBC.1,?_⟩
  intro x hx y hy
  obtain ⟨hyC,hyA⟩ := Finset.mem_sdiff.mp hy
  by_cases hyB : y ∈ B
  · exact hAB.2 x hx y (Finset.mem_sdiff.mpr ⟨hyB,hyA⟩)
  · exact hBC.2 x (hAB.1 hx) y (Finset.mem_sdiff.mpr ⟨hyC,hyB⟩)

theorem InitialPart.unique {A B V : Finset ℕ} (hA : InitialPart A V)
    (hB : InitialPart B V) (hcard : A.card = B.card) : A = B := by
  classical
  by_contra hne
  have hAB : ¬ A ⊆ B := fun h => hne (Finset.eq_of_subset_of_card_le h hcard.ge)
  have hBA : ¬ B ⊆ A := fun h => hne (Finset.eq_of_subset_of_card_le h hcard.le).symm
  obtain ⟨x,hx,hxB⟩ := Finset.not_subset.mp hAB
  obtain ⟨y,hy,hyA⟩ := Finset.not_subset.mp hBA
  have hxy := hA.2 x hx y (Finset.mem_sdiff.mpr ⟨hB.1 hy,hyA⟩)
  have hyx := hB.2 y hy x (Finset.mem_sdiff.mpr ⟨hA.1 hx,hxB⟩)
  omega

/-- An initial part of any prescribed cardinal at most the pool size. -/
theorem exists_initialPart (V : Finset ℕ) (k : ℕ) (hk : k ≤ V.card) :
    ∃ A, InitialPart A V ∧ A.card = k := by
  classical
  let e := V.orderEmbOfFin rfl
  let S : Finset (Fin V.card) := Finset.univ.filter (fun i => i.val < k)
  let A := S.map e.toEmbedding
  have hcardS : S.card = k := by
    let inc : Fin k ↪ Fin V.card := ⟨fun i => ⟨i.val,lt_of_lt_of_le i.isLt hk⟩,
      fun i j hij => Fin.ext (congrArg (fun t : Fin V.card => t.val) hij)⟩
    have he : S = Finset.univ.map inc := by
      ext i
      constructor
      · intro hi
        have hik := (Finset.mem_filter.mp hi).2
        exact Finset.mem_map.mpr ⟨⟨i.val,hik⟩,Finset.mem_univ _,rfl⟩
      · intro hi
        obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.isLt⟩
    rw [he,Finset.card_map,Finset.card_univ,Fintype.card_fin]
  refine ⟨A,⟨?_,?_⟩,by rw [Finset.card_map,hcardS]⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    exact V.orderEmbOfFin_mem rfl i
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨hyV,hyA⟩ := Finset.mem_sdiff.mp hy
    have hyR : y ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hyV
    obtain ⟨j,rfl⟩ := hyR
    have hj : k ≤ j.val := by
      by_contra! hj
      exact hyA (Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,rfl⟩)
    have hij : i < j := by
      change i.val < j.val
      exact lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hj
    exact e.strictMono hij

noncomputable def takePart (V : Finset ℕ) (k : ℕ) : Finset ℕ :=
  if h : k ≤ V.card then Classical.choose (exists_initialPart V k h) else V

theorem takePart_spec (V : Finset ℕ) (k : ℕ) (h : k ≤ V.card) :
    InitialPart (takePart V k) V ∧ (takePart V k).card = k := by
  unfold takePart
  rw [dite_eq_left h]
  exact Classical.choose_spec (exists_initialPart V k h)

theorem takePart_eq {A V : Finset ℕ} (h : InitialPart A V) :
    takePart V A.card = A :=
  (takePart_spec V A.card (Finset.card_le_card h.1)).1.unique h
    (takePart_spec V A.card (Finset.card_le_card h.1)).2

/-- Split a finite pool into separated early and late pieces of prescribed
sizes, independent of the actual integer labels. -/
theorem separated_subsets (V : Finset ℕ) (k l : ℕ) (h : k+l ≤ V.card) :
    ∃ A B, A ⊆ V ∧ B ⊆ V ∧ A.card = k ∧ B.card = l ∧ Separated A B := by
  let A := takePart V k
  have hA : InitialPart A V ∧ A.card = k := takePart_spec V k (by omega)
  have hrem : l ≤ (V \ A).card := by
    have hcard := Finset.card_sdiff_add_card_eq_card hA.1.1
    omega
  obtain ⟨B,hB,hcard⟩ := Finset.exists_subset_card_eq hrem
  exact ⟨A,B,hA.1.1,hB.trans Finset.sdiff_subset,hA.2,hcard,
    fun x hx y hy => hA.1.2 x hx y (hB hy)⟩

/-- Extend a prefix by selecting an arbitrary number of later reserve
vertices. -/
theorem extend_initial_part {A B : Finset ℕ} (h : Separated A B) (m : ℕ)
    (hAB : A.card ≤ m) (hr : m - A.card ≤ B.card) :
    ∃ U, InitialPart A U ∧ U ⊆ A ∪ B ∧ U.card = m := by
  obtain ⟨C,hC,hCc⟩ := Finset.exists_subset_card_eq hr
  have hd : Disjoint A C := h.disjoint.mono_right hC
  refine ⟨A ∪ C,⟨Finset.subset_union_left,?_⟩,Finset.union_subset_union (Finset.Subset.refl _) hC,?_⟩
  · intro x hx y hy
    obtain ⟨hyU,hyA⟩ := Finset.mem_sdiff.mp hy
    exact h x hx y (hC ((Finset.mem_union.mp hyU).resolve_left hyA))
  · rw [Finset.card_union_of_disjoint hd,hCc]
    omega

/-- A finite list of ordered parts extracted using successive initial
segments. -/
noncomputable def orderedParts : List ℕ → Finset ℕ → List (Finset ℕ)
  | [], _ => []
  | k :: ks, X => takePart X k :: orderedParts ks (X \ takePart X k)

def ValidParts : List ℕ → Finset ℕ → List (Finset ℕ) → Prop
  | [], X, [] => X = ∅
  | k :: ks, X, A :: As =>
    InitialPart A X ∧ A.card = k ∧ ValidParts ks (X \ A) As
  | _, _, _ => False

theorem orderedParts_valid (ks : List ℕ) (X : Finset ℕ) (h : X.card = ks.sum) :
    ValidParts ks X (orderedParts ks X) := by
  induction ks generalizing X with
  | nil =>
    simp [orderedParts,ValidParts] at *
    exact h
  | cons k ks ih =>
    have hk : k ≤ X.card := by simp only [List.sum_cons] at h; omega
    obtain ⟨hpart,hcard⟩ := takePart_spec X k hk
    simp only [orderedParts,ValidParts]
    refine ⟨hpart,hcard,ih _ ?_⟩
    have hrem := Finset.card_sdiff_add_card_eq_card hpart.1
    simp only [List.sum_cons] at h
    omega

theorem ValidParts.eq_orderedParts {ks : List ℕ} {X : Finset ℕ} {As : List (Finset ℕ)}
    (h : ValidParts ks X As) : orderedParts ks X = As := by
  induction ks generalizing X As with
  | nil => cases As <;> simp [orderedParts,ValidParts] at *
  | cons k ks ih =>
    cases As with
    | nil => exact False.elim h
    | cons A As =>
      obtain ⟨hpart,hcard,hrest⟩ := h
      have he : takePart X k = A := by rw [← hcard]; exact takePart_eq hpart
      simp only [orderedParts,he,List.cons.injEq,true_and]
      exact ih hrest

def partsUnion : List (Finset ℕ) → Finset ℕ
  | [] => ∅
  | A :: As => A ∪ partsUnion As

def PartsSeparated : List (Finset ℕ) → Prop
  | [] => True
  | A :: As => Separated A (partsUnion As) ∧ PartsSeparated As

def PartsSizes : List ℕ → List (Finset ℕ) → Prop
  | [], [] => True
  | k :: ks, A :: As => A.card = k ∧ PartsSizes ks As
  | _, _ => False

theorem partsUnion_card {ks : List ℕ} {As : List (Finset ℕ)}
    (h : PartsSizes ks As) (hs : PartsSeparated As) : (partsUnion As).card = ks.sum := by
  induction ks generalizing As with
  | nil => cases As <;> simp [PartsSizes,partsUnion] at *
  | cons k ks ih =>
    cases As with
    | nil => exact False.elim h
    | cons A As =>
      obtain ⟨hA,hrest⟩ := h
      obtain ⟨hsep,hsrest⟩ := hs
      simp only [partsUnion,List.sum_cons]
      rw [Finset.card_union_of_disjoint hsep.disjoint,hA,ih hrest hsrest]

theorem validParts_union {ks : List ℕ} {As : List (Finset ℕ)}
    (h : PartsSizes ks As) (hs : PartsSeparated As) : ValidParts ks (partsUnion As) As := by
  induction ks generalizing As with
  | nil => cases As <;> simp [PartsSizes,ValidParts,partsUnion] at *
  | cons k ks ih =>
    cases As with
    | nil => exact False.elim h
    | cons A As =>
      obtain ⟨hA,hrest⟩ := h
      obtain ⟨hsep,hsrest⟩ := hs
      have he : (A ∪ partsUnion As) \ A = partsUnion As := by
        ext x
        simp only [Finset.mem_sdiff,Finset.mem_union]
        constructor
        · rintro ⟨hx,hnot⟩
          exact hx.resolve_left hnot
        · intro hx
          exact ⟨Or.inr hx,fun hA => Finset.disjoint_left.mp hsep.disjoint hA hx⟩
      simp only [ValidParts,partsUnion,he]
      exact ⟨⟨Finset.subset_union_left,by rw [he]; exact hsep⟩,hA,ih hrest hsrest⟩

/-- Ordered decomposition recovers any previously separated tuple of
subsets, with the prescribed part sizes. -/
theorem orderedParts_union {ks : List ℕ} {As : List (Finset ℕ)}
    (h : PartsSizes ks As) (hs : PartsSeparated As) :
    orderedParts ks (partsUnion As) = As :=
  (validParts_union h hs).eq_orderedParts

/-- Coordinatewise containment for two lists of finite sets. -/
def PartsSubset : List (Finset ℕ) → List (Finset ℕ) → Prop
  | [], [] => True
  | A :: As, B :: Bs => A ⊆ B ∧ PartsSubset As Bs
  | _, _ => False

theorem partsUnion_mono {As Bs : List (Finset ℕ)} (h : PartsSubset As Bs) :
    partsUnion As ⊆ partsUnion Bs := by
  induction As generalizing Bs with
  | nil => cases Bs <;> simp [PartsSubset,partsUnion]
  | cons A As ih =>
    cases Bs with
    | nil => exact False.elim h
    | cons B Bs =>
      exact Finset.union_subset_union h.1 (ih h.2)

theorem PartsSeparated.restrict {As Bs : List (Finset ℕ)} (hs : PartsSeparated Bs)
    (h : PartsSubset As Bs) : PartsSeparated As := by
  induction As generalizing Bs with
  | nil => exact trivial
  | cons A As ih =>
    cases Bs with
    | nil => exact False.elim h
    | cons B Bs =>
      exact ⟨fun x hx y hy => hs.1 x (h.1 hx) y (partsUnion_mono h.2 hy),ih hs.2 h.2⟩

theorem validParts_sizes {ks : List ℕ} {X : Finset ℕ} {As : List (Finset ℕ)}
    (h : ValidParts ks X As) : PartsSizes ks As := by
  induction ks generalizing X As with
  | nil => cases As <;> simp [ValidParts,PartsSizes] at *
  | cons k ks ih =>
    cases As with
    | nil => exact False.elim h
    | cons A As =>
      exact ⟨h.2.1,ih h.2.2⟩

theorem validParts_union_eq {ks : List ℕ} {X : Finset ℕ} {As : List (Finset ℕ)}
    (h : ValidParts ks X As) : partsUnion As = X := by
  induction ks generalizing X As with
  | nil =>
    cases As with
    | nil => exact h.symm
    | cons A As => exact False.elim h
  | cons k ks ih =>
    cases As with
    | nil => exact False.elim h
    | cons A As =>
      have he := ih h.2.2
      simp only [partsUnion,he]
      ext x
      simp only [Finset.mem_union,Finset.mem_sdiff]
      constructor
      · rintro (hx | ⟨hx,_⟩)
        · exact h.1.1 hx
        · exact hx
      · intro hx
        by_cases ha : x ∈ A
        · exact Or.inl ha
        · exact Or.inr ⟨hx,ha⟩

theorem validParts_separated {ks : List ℕ} {X : Finset ℕ} {As : List (Finset ℕ)}
    (h : ValidParts ks X As) : PartsSeparated As := by
  induction ks generalizing X As with
  | nil => cases As <;> simp [ValidParts,PartsSeparated] at *
  | cons k ks ih =>
    cases As with
    | nil => exact False.elim h
    | cons A As =>
      exact ⟨by rw [validParts_union_eq h.2.2]; exact h.1.2,ih h.2.2⟩

theorem exists_separated_parts (ks : List ℕ) (V : Finset ℕ) (h : ks.sum ≤ V.card) :
    ∃ As : List (Finset ℕ), PartsSizes ks As ∧ PartsSeparated As ∧ partsUnion As ⊆ V := by
  obtain ⟨X,hXV,hX⟩ := Finset.exists_subset_card_eq h
  let As := orderedParts ks X
  have hval := orderedParts_valid ks X hX
  exact ⟨As,validParts_sizes hval,validParts_separated hval,
    by rw [validParts_union_eq hval]; exact hXV⟩

end Formalizations.MeetingMAD