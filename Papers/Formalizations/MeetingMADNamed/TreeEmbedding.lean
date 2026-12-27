import Formalizations.MeetingMADNamed.NamedSmallness
import Formalizations.MeetingMADNamed.NamedMatrixMap

/-!
# Embedding a complete numerical tree into an actual regular witness

The embedding preserves every lower prefix witness, not only the top
level. This is the finite combinatorial ingredient for K-uniformity.
-/

namespace Formalizations.MeetingMAD

open Set InfinitaryCombinatorics

theorem treeSection_take_image (A : Set (List ℕ)) (i d : ℕ) :
    treeSection (List.take (d+1) '' A) i = List.take d '' treeSection A i := by
  ext t
  constructor
  · rintro ⟨u,hu,he⟩
    cases u with
    | nil => simp at he
    | cons j u =>
      have ht : j = i ∧ u.take d = t := by simpa using he
      have hji := ht.1
      subst j
      exact ⟨u,hu,ht.2⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨i::u,hu,rfl⟩

theorem matrixDomain_section {r n i : ℕ} {A : Set (List ℕ)}
    (hA : A ⊆ matrixDomain (r+1) n) :
    treeSection A i ⊆ matrixDomain r n := by
  intro t ht
  have h := hA ht
  exact ⟨by simpa using h.1,fun x hx => h.2 x (by simp [hx])⟩

theorem treeSection_nonempty_index {r n i : ℕ} {A : Set (List ℕ)}
    (hA : A ⊆ matrixDomain (r+1) n) (hS : (treeSection A i).Nonempty) :
    i < n := by
  obtain ⟨t,ht⟩ := hS
  exact (hA ht).2 i (by simp)

structure TreeMapData (r n : ℕ) (X : Set (List ℕ)) where
  map : List ℕ → List ℕ
  leaves : ∀ t ∈ matrixDomain r n, map t ∈ X
  lengths : ∀ t ∈ matrixDomain r n, (map t).length = r
  preserve : ∀ A ⊆ matrixDomain r n, ∀ d l : ℕ, d ≤ r → 0 < l →
    RegularTree d l (List.take d '' A) →
      RegularTree d l (List.take d '' (map '' A))

/-- Every finite regular witness receives a literal full-tree map, with
the depth-by-depth preservation property needed for diagonal ideals. -/
theorem exists_treeMapData {r n : ℕ} {X : Set (List ℕ)}
    (hX : RegularTree r n X) :
    Nonempty (TreeMapData r n X) := by
  classical
  induction r generalizing X with
  | zero =>
    refine ⟨⟨id,?_,?_,?_⟩⟩
    · intro t ht
      have he := List.length_eq_zero_iff.mp ht.1
      change [] ∈ X at hX
      simpa [he] using hX
    · exact fun t ht => ht.1
    · intro A hA d l hd hl h
      simpa using h
  | succ r ih =>
    obtain ⟨U,hU,hreg⟩ := hX
    let e : Fin n ≃ ↥U := (U.equivFinOfCardEq hU).symm
    let data : (i : Fin n) → TreeMapData r n (treeSection X (e i).val) :=
      fun i => Classical.choice (ih (hreg (e i).val (e i).property))
    let read : ℕ → ℕ := fun i => if hi : i < n then (e ⟨i,hi⟩).val else 0
    let f : List ℕ → List ℕ := fun t =>
      match t with
      | [] => []
      | i::t => if hi : i < n then (read i)::(data ⟨i,hi⟩).map t else []
    have hcons (i : ℕ) (hi : i < n) (t : List ℕ) :
        f (i::t) = read i :: (data ⟨i,hi⟩).map t := by simp [f,hi]
    refine ⟨⟨f,?_,?_,?_⟩⟩
    · intro t ht
      cases t with
      | nil => simp [matrixDomain] at ht
      | cons i t =>
        have hi := ht.2 i (by simp)
        have ht' : t ∈ matrixDomain r n := ⟨by simpa using ht.1,fun x hx => ht.2 x (by simp [hx])⟩
        rw [hcons i hi]
        have h := (data ⟨i,hi⟩).leaves t ht'
        simpa [read,hi,treeSection] using h
    · intro t ht
      cases t with
      | nil => simp [matrixDomain] at ht
      | cons i t =>
        have hi := ht.2 i (by simp)
        have ht' : t ∈ matrixDomain r n := ⟨by simpa using ht.1,fun x hx => ht.2 x (by simp [hx])⟩
        rw [hcons i hi,List.length_cons,(data ⟨i,hi⟩).lengths t ht']
    · intro A hA d l hd hl h
      cases d with
      | zero =>
        obtain ⟨t,ht,he⟩ := h
        exact ⟨f t,⟨t,ht,rfl⟩,rfl⟩
      | succ d =>
        obtain ⟨V,hV,hVreg⟩ := h
        have hfit (i : ℕ) (hi : i ∈ V) : i < n := by
          have hg := hVreg i hi
          rw [treeSection_take_image] at hg
          obtain ⟨t,ht⟩ := hg.nonempty hl
          obtain ⟨u,hu,he⟩ := ht
          exact treeSection_nonempty_index hA ⟨u,hu⟩
        have hinj : Set.InjOn read (↑V : Set ℕ) := by
          intro i hi j hj hij
          have hi' := hfit i hi
          have hj' := hfit j hj
          simp only [read,dif_pos hi',dif_pos hj'] at hij
          exact congrArg Fin.val (e.injective (Subtype.ext hij))
        have hcard : (V.image read).card = l := by
          rw [Finset.card_image_of_injOn hinj,hV]
        refine ⟨V.image read,hcard,?_⟩
        intro j hj
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
        have hi' := hfit i hi
        have hg := hVreg i hi
        rw [treeSection_take_image] at hg
        have hchild := (data ⟨i,hi'⟩).preserve (treeSection A i)
          (matrixDomain_section hA) d l (by omega) hl hg
        apply hchild.mono
        rintro _ ⟨v,⟨t,ht,rfl⟩,rfl⟩
        refine ⟨f (i::t),⟨i::t,ht,rfl⟩,?_⟩
        rw [hcons i hi']
        rfl

end Formalizations.MeetingMAD


