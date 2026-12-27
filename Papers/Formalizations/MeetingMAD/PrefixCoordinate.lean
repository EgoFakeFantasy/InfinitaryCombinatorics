import Formalizations.MeetingMAD.PrefixGrammar

namespace Formalizations.MeetingMAD

open Set

def natAt (A : List ℕ) (i : ℕ) : ℕ := (A[i]?).getD 0
def partAt (A : BoxTuple) (i : ℕ) : Finset ℕ := (A[i]?).getD ∅

theorem PartsSizes.card_at {ks : List ℕ} {A : BoxTuple} (h : PartsSizes ks A)
    (i : ℕ) (hi : i < ks.length) : (partAt A i).card = natAt ks i := by
  induction i generalizing ks A with
  | zero =>
    cases ks with
    | nil => simp at hi
    | cons k ks =>
      cases A with
      | nil => exact False.elim h
      | cons X A => exact h.1
  | succ i ih =>
    cases ks with
    | nil => simp at hi
    | cons k ks =>
      cases A with
      | nil => exact False.elim h
      | cons X A => exact ih h.2 (by simpa using hi)

theorem SignatureLE.at_le {A B : List ℕ} (h : SignatureLE A B)
    (i : ℕ) (hi : i < A.length) : natAt A i ≤ natAt B i := by
  induction i generalizing A B with
  | zero =>
    cases A with
    | nil => simp at hi
    | cons a A =>
      cases B with
      | nil => exact False.elim h
      | cons b B => exact h.1
  | succ i ih =>
    cases A with
    | nil => simp at hi
    | cons a A =>
      cases B with
      | nil => exact False.elim h
      | cons b B => exact ih h.2 (by simpa using hi)

theorem SignatureLE.of_at_le {A B : List ℕ}
    (hlen : A.length ≤ B.length) (h : ∀ i < A.length, natAt A i ≤ natAt B i) :
    SignatureLE A B := by
  induction A generalizing B with
  | nil => trivial
  | cons a A ih =>
    cases B with
    | nil => simp at hlen
    | cons b B =>
      exact ⟨h 0 (by simp),ih (by simpa using hlen) (fun i hi => h (i+1) (by simpa using hi))⟩

theorem widths_at {r e : List ℕ} (hlen : r.length = e.length) (i : ℕ) (hi : i < r.length) :
    natAt (widths r e) i = natAt r i + natAt e i := by
  induction i generalizing r e with
  | zero =>
    cases r with
    | nil => simp at hi
    | cons a r =>
      cases e with
      | nil => simp at hlen
      | cons b e => rfl
  | succ i ih =>
    cases r with
    | nil => simp at hi
    | cons a r =>
      cases e with
      | nil => simp at hlen
      | cons b e => exact ih (by simpa using hlen) (by simpa using hi)

theorem PartsSubset.part_at {A B : BoxTuple} (h : PartsSubset A B) (i : ℕ) :
    partAt A i ⊆ partAt B i := by
  induction i generalizing A B with
  | zero =>
    cases A with
    | nil => exact Finset.empty_subset _
    | cons X A =>
      cases B with
      | nil => exact False.elim h
      | cons Y B => exact h.1
  | succ i ih =>
    cases A with
    | nil => exact Finset.empty_subset _
    | cons X A =>
      cases B with
      | nil => exact False.elim h
      | cons Y B => exact ih h.2

theorem PrefixMatch.part_at {A B : BoxTuple} (h : PrefixMatch A B) (i : ℕ) (hi : i < A.length) :
    InitialPart (partAt A i) (partAt B i) := by
  induction i generalizing A B with
  | zero =>
    cases A with
    | nil => simp at hi
    | cons X A =>
      cases B with
      | nil => exact False.elim h
      | cons Y B => exact h.1
  | succ i ih =>
    cases A with
    | nil => simp at hi
    | cons X A =>
      cases B with
      | nil => exact False.elim h
      | cons Y B => exact ih h.2 (by simpa using hi)

theorem Fits.exists_part {ks : List ℕ} {pools : BoxTuple}
    (hfit : Fits ks pools) (i : ℕ) (hi : i < ks.length)
    (T : Finset ℕ) (hT : T ⊆ partAt pools i) (hc : T.card = natAt ks i) :
    ∃ t, BoxMember ks pools t ∧ partAt t i = T := by
  induction i generalizing ks pools with
  | zero =>
    cases ks with
    | nil => simp at hi
    | cons k ks =>
      cases pools with
      | nil => exact False.elim hfit
      | cons X pools =>
        obtain ⟨t,ht⟩ := hfit.2.exists_tuple
        exact ⟨T::t,⟨⟨hc,ht.1⟩,⟨hT,ht.2⟩⟩,rfl⟩
  | succ i ih =>
    cases ks with
    | nil => simp at hi
    | cons k ks =>
      cases pools with
      | nil => exact False.elim hfit
      | cons X pools =>
        obtain ⟨Y,hYX,hYc⟩ := Finset.exists_subset_card_eq hfit.1
        obtain ⟨t,ht,he⟩ := ih hfit.2 (by simpa using hi) hT hc
        exact ⟨Y::t,⟨⟨hYc,ht.1⟩,⟨hYX,ht.2⟩⟩,he⟩

def FirstValue (X : Finset ℕ) (x : ℕ) : Prop :=
  x ∈ X ∧ ∀ y ∈ X, x ≤ y

theorem FirstValue.of_nonempty {X : Finset ℕ} (h : X.Nonempty) :
    ∃ x, FirstValue X x := ⟨X.min' h,Finset.min'_mem _ _,fun y hy => Finset.min'_le _ _ hy⟩

theorem FirstValue.initial_transfer {X Y : Finset ℕ} {x : ℕ}
    (h : FirstValue X x) (hXY : InitialPart X Y) : FirstValue Y x := by
  refine ⟨hXY.1 h.1,fun y hy => ?_⟩
  by_cases hyX : y ∈ X
  · exact h.2 y hyX
  · exact (hXY.2 x h.1 y (Finset.mem_sdiff.mpr ⟨hy,hyX⟩)).le

theorem FirstValue.initial_mem {X Y : Finset ℕ} {x : ℕ}
    (h : FirstValue Y x) (hXY : InitialPart X Y) (hX : X.Nonempty) : x ∈ X := by
  by_contra hn
  obtain ⟨y,hy⟩ := hX
  exact not_lt_of_ge (h.2 y (hXY.1 hy)) (hXY.2 y hy x (Finset.mem_sdiff.mpr ⟨h.1,hn⟩))

theorem first_in_prefix_window {T X : Finset ℕ} {r e x : ℕ}
    (hr : 0 < r) (ht : T.card = r) (hX : X.card = r+e) (hTX : T ⊆ X)
    (hfirst : FirstValue T x) : x ∈ takePart X (e+1) := by
  have hpart : InitialPart {x} T := by
    refine ⟨Finset.singleton_subset_iff.mpr hfirst.1,?_⟩
    intro a ha b hb
    have he := Finset.mem_singleton.mp ha
    subst a
    exact lt_of_le_of_ne (hfirst.2 b (Finset.mem_sdiff.mp hb).1)
      (fun he => (Finset.mem_sdiff.mp hb).2 (Finset.mem_singleton.mpr he.symm))
  have hh := (prefixPossible_iff (show 1 ≤ r by omega) (show r ≤ X.card by omega)
    (Finset.card_singleton x)).1 ⟨T,hTX,ht,hpart⟩
  have he : 1 + (X.card-r) = e+1 := by omega
  rw [he] at hh
  exact hh (Finset.mem_singleton_self _)

def FirstAt (A : BoxTuple) (i x : ℕ) : Prop := FirstValue (partAt A i) x

/-- A nontrivial active coordinate cannot have a common fixed first vertex
throughout a family witnessing the complete prefix level. -/
theorem prefixLevel_no_fixed_first {r e : List ℕ} (hlen : r.length = e.length)
    {i : ℕ} (hi : i < r.length) (hr : 0 < natAt r i) (he : 0 < natAt e i)
    {A : Set BoxTuple} {x : ℕ} (hfixed : ∀ leaf ∈ A, FirstAt leaf i x) :
    ¬PrefixLevel r e A := by
  intro h
  obtain ⟨pools,hp,hcl⟩ := h
  have hlenW := widths_length hlen
  have hcard := hp.card_at i (by rwa [hlenW])
  rw [widths_at hlen i hi] at hcard
  let X := partAt pools i
  have hX : X.card = natAt r i + natAt e i := hcard
  have her : natAt r i ≤ (X.erase x).card := by
    by_cases hx : x ∈ X
    · have hc := Finset.card_erase_add_one hx
      omega
    · rw [Finset.erase_eq_of_notMem hx]
      omega
  obtain ⟨T,hT,hTc⟩ := Finset.exists_subset_card_eq her
  obtain ⟨t,ht,hte⟩ := (PartsSizes.fits_widths hlen hp).exists_part i hi T
    (hT.trans (Finset.erase_subset _ _)) hTc
  obtain ⟨leaf,hleaf,hm⟩ := hcl t ht
  have htilen : i < t.length := by rw [← ht.1.length_eq]; exact hi
  have hfirst := FirstValue.initial_mem (hfixed leaf hleaf) (hm.part_at i htilen)
    (Finset.card_pos.mp (by rw [hte,hTc]; exact hr))
  rw [hte] at hfirst
  exact Finset.notMem_erase _ _ (hT hfirst)

end Formalizations.MeetingMAD