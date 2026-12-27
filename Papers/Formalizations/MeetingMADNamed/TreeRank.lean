import Formalizations.MeetingMADNamed.NamedClique

/-!
# Finite regular-rooted-tree witnesses

The single rank predicate used for the fixed and variable depth matrix
ideals.  A witness is a genuine finite regularly branching prefix tree
of the specified height and width, not just a full Cartesian cube.
-/

namespace Formalizations.MeetingMAD

open Set

def treeSection (X : Set (List ℕ)) (i : ℕ) : Set (List ℕ) :=
  {t | i :: t ∈ X}

def RegularTree : ℕ → ℕ → Set (List ℕ) → Prop
  | 0, _, X => [] ∈ X
  | h+1, k, X => ∃ U : Finset ℕ, U.card = k ∧
      ∀ i ∈ U, RegularTree h k (treeSection X i)

theorem RegularTree.mono {h k : ℕ} {X Y : Set (List ℕ)}
    (hX : RegularTree h k X) (hXY : X ⊆ Y) : RegularTree h k Y := by
  induction h generalizing X Y with
  | zero => exact hXY hX
  | succ h ih =>
    obtain ⟨U,hU,hreg⟩ := hX
    exact ⟨U,hU,fun i hi => ih (hreg i hi) (fun _ ht => hXY ht)⟩

theorem RegularTree.shrink {h k l : ℕ} {X : Set (List ℕ)}
    (hX : RegularTree h k X) (hlk : l ≤ k) : RegularTree h l X := by
  induction h generalizing X with
  | zero => exact hX
  | succ h ih =>
    obtain ⟨U,hU,hreg⟩ := hX
    obtain ⟨V,hVU,hV⟩ := Finset.exists_subset_card_eq (show l ≤ U.card by rwa [hU])
    exact ⟨V,hV,fun i hi => ih (hreg i (hVU hi))⟩

theorem RegularTree.nonempty {h k : ℕ} {X : Set (List ℕ)}
    (hX : RegularTree h k X) (hk : 0 < k) : X.Nonempty := by
  induction h generalizing X with
  | zero => exact ⟨[],hX⟩
  | succ h ih =>
    obtain ⟨U,hU,hreg⟩ := hX
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < U.card by rwa [hU])
    obtain ⟨t,ht⟩ := ih (hreg i hi)
    exact ⟨i::t,ht⟩

/-- Finite tree unbalanced partition theorem.  At every node the same
width requirements are used, so the exact ideal union law follows. -/
theorem regularTree_union {h k a b : ℕ} {X Y : Set (List ℕ)}
    (ha : 0 < a) (hb : 0 < b) (hk : a+b-1 ≤ k)
    (hXY : RegularTree h k (X ∪ Y)) :
    RegularTree h a X ∨ RegularTree h b Y := by
  classical
  induction h generalizing X Y with
  | zero => exact hXY
  | succ h ih =>
    obtain ⟨U,hU,hreg⟩ := hXY
    let V := U.filter (fun i => RegularTree h a (treeSection X i))
    let W := U.filter (fun i => ¬RegularTree h a (treeSection X i))
    have hsum : V.card + W.card = U.card := Finset.card_filter_add_card_filter_not _
    by_cases hVa : a ≤ V.card
    · obtain ⟨V',hV',hV'card⟩ := Finset.exists_subset_card_eq hVa
      exact Or.inl ⟨V',hV'card,fun i hi => (Finset.mem_filter.mp (hV' hi)).2⟩
    · have hWb : b ≤ W.card := by omega
      obtain ⟨W',hW',hW'card⟩ := Finset.exists_subset_card_eq hWb
      apply Or.inr
      refine ⟨W',hW'card,?_⟩
      intro i hi
      obtain ⟨hiU,hiV⟩ := Finset.mem_filter.mp (hW' hi)
      have he : treeSection (X ∪ Y) i = treeSection X i ∪ treeSection Y i := rfl
      have h := hreg i hiU
      rw [he] at h
      exact (ih h).resolve_left hiV

/-- Cutting a regular tree at an earlier depth keeps its width in the
literal prefix image.  Nonempty width is required at depth zero. -/
theorem RegularTree.prefix {h d k : ℕ} {X : Set (List ℕ)}
    (hX : RegularTree h k X) (hk : 0 < k) (hd : d ≤ h) :
    RegularTree d k (List.take d '' X) := by
  induction d generalizing h X with
  | zero =>
    obtain ⟨t,ht⟩ := hX.nonempty hk
    exact ⟨t,ht,rfl⟩
  | succ d ih =>
    cases h with
    | zero => omega
    | succ h =>
      obtain ⟨U,hU,hreg⟩ := hX
      refine ⟨U,hU,?_⟩
      intro i hi
      apply (ih (hreg i hi) (by omega)).mono
      rintro _ ⟨t,ht,rfl⟩
      exact ⟨i::t,ht,rfl⟩

def ListsIn : List ℕ → BoxTuple → Prop
  | [],[] => True
  | x::xs, V::Vs => x ∈ V ∧ ListsIn xs Vs
  | _,_ => False

theorem ListsIn.length_eq {t : List ℕ} {P : BoxTuple} (h : ListsIn t P) :
    t.length = P.length := by
  induction P generalizing t with
  | nil => cases t <;> simp [ListsIn] at *
  | cons V P ih =>
    cases t with
    | nil => exact False.elim h
    | cons x t => simp [ih h.2]

theorem ListsIn.singleton_parts {t : List ℕ} {P : BoxTuple} (h : ListsIn t P) :
    PartsSubset (t.map (fun x => ({x} : Finset ℕ))) P := by
  induction P generalizing t with
  | nil => cases t <;> simp [ListsIn,PartsSubset] at *
  | cons V P ih =>
    cases t with
    | nil => exact False.elim h
    | cons x t =>
      exact ⟨Finset.singleton_subset_iff.mpr h.1,ih h.2⟩

theorem regularTree_of_product (P : BoxTuple) (k : ℕ)
    (hpool : ∀ V ∈ P, k ≤ V.card) {X : Set (List ℕ)}
    (hX : ∀ t, ListsIn t P → t ∈ X) :
    RegularTree P.length k X := by
  induction P generalizing X with
  | nil => exact hX [] trivial
  | cons V P ih =>
    obtain ⟨U,hUV,hU⟩ := Finset.exists_subset_card_eq (hpool V (by simp))
    refine ⟨U,hU,?_⟩
    intro i hi
    exact ih (fun W hW => hpool W (by simp [hW]))
      (fun t ht => hX (i::t) ⟨hUV hi,ht⟩)

end Formalizations.MeetingMAD

