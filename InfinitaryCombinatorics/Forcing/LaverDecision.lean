import InfinitaryCombinatorics.Forcing.Laver
import Mathlib.Data.Fintype.Pigeonhole

/-! Pure extensions. A node admitting infinitely many successful
successors is successful. Otherwise pruning the successful successors
would produce a condition avoiding the given dense set. -/
namespace InfinitaryCombinatorics.Forcing.Laver
open Set

def Pure (q p : Poset) := q ≤ p ∧ q.stem = p.stem

private theorem join_children {p : Poset} {s : Node} (hs : s ∈ p.tree)
    {I : Set ℕ} (inf : I.Infinite) (q : I → Poset)
    (sub : ∀ i, q i ≤ p) (st : ∀ i, (q i).stem = i.val :: s) :
    ∃ r ≤ p, r.stem = s ∧ cone r ≤ ⨆ i, cone (q i) := by
  let T : Set Node := {t | t = s ∨ ∃ i, t ∈ (q i).tree}
  have direction (i : I) {t} (h : t ∈ (q i).tree) : i.val :: s <:+ t :=
    st i ▸ (q i).trunk h
  have down : ∀ {u t}, t ∈ T → u <:+ t → s <:+ u → u ∈ T := by
    rintro u t (rfl | ⟨i,hi⟩) l a
    · exact Or.inl (l.eq_of_length_le a.length_le)
    rcases List.suffix_or_suffix_of_suffix l (direction i hi) with b | b
    · rcases List.suffix_cons_iff.mp b with rfl | c
      · exact Or.inr ⟨i,(q i).down hi l (st i ▸ List.suffix_refl _)⟩
      · exact Or.inl (c.eq_of_length_le a.length_le)
    exact Or.inr ⟨i,(q i).down hi l (by rw [st]; exact b)⟩
  have split : ∀ t ∈ T, {j : ℕ | j :: t ∈ T}.Infinite := by
    rintro t (rfl | ⟨i,hi⟩)
    · refine inf.mono fun j hj => Or.inr ⟨⟨j,hj⟩,?_⟩
      exact (st ⟨j,hj⟩) ▸ (q ⟨j,hj⟩).root
    exact ((q i).split t hi).mono fun j hj => Or.inr ⟨i,hj⟩
  let r : Poset := ⟨s,T,Or.inl rfl,by
    rintro t (rfl | ⟨i,hi⟩)
    · exact List.suffix_refl _
    exact (List.suffix_cons _ _).trans (direction i hi),down,split⟩
  refine ⟨r,show T ⊆ p.tree from ?_,rfl,cone_le_iSup_iff.mpr ?_⟩
  · rintro t (rfl | ⟨i,hi⟩)
    · exact hs
    exact mem (sub i) hi
  intro u hu
  obtain ⟨v,l,long⟩ := extend u s.length
  have h : v.stem ∈ T := mem (l.trans hu) v.root
  rcases h with e | ⟨i,hi⟩
  · exact (long.ne (congrArg List.length e.symm)).elim
  refine ⟨v,l,i,cone_mono (show v.tree ⊆ (q i).tree from ?_)⟩
  intro t ht
  have a := (direction i hi).trans (v.trunk ht)
  have b : t ∈ T := mem (l.trans hu) ht
  rcases b with e | ⟨j,hj⟩
  · have len := (v.trunk ht).length_le
    rw [e] at len
    exact (long.not_ge len).elim
  have eq : i = j := by
    apply Subtype.ext
    rcases List.suffix_or_suffix_of_suffix a (direction j hj) with d | d
    · exact (List.cons.inj (d.eq_of_length rfl)).1
    exact (List.cons.inj (d.eq_of_length rfl)).1.symm
  exact eq.symm ▸ hj

/-- The output algebra values can be finite decisions or joins of
countably many members of a dense family. -/
theorem pure_refine (p : Poset) (A : Set Algebra)
    (dense : ∀ q ≤ p, ∃ r ≤ q, ∃ a ∈ A, cone r ≤ a)
    (thin : ∀ I : Set ℕ, I.Infinite → ∀ f : I → A, ∃ a ∈ A,
      ∃ J : Set ℕ, J.Infinite ∧ ∀ j ∈ J, ∃ i : I, i.val = j ∧ (f i).val ≤ a) :
    ∃ q, Pure q p ∧ ∃ a ∈ A, cone q ≤ a := by
  classical
  let good (s : Node) := ∃ q ≤ p, q.stem = s ∧ ∃ a ∈ A, cone q ≤ a
  suffices good p.stem by
    obtain ⟨q,l,e,h⟩ := this
    exact ⟨q,⟨l,e⟩,h⟩
  by_contra bad
  have many (s) (hs : s ∈ p.tree) (no : ¬ good s) :
      {i : ℕ | i :: s ∈ p.tree ∧ ¬ good (i :: s)}.Infinite := by
    let I := {i : ℕ | good (i :: s)}
    by_cases fin : I.Finite
    · exact (p.split s hs).sdiff fin
    choose q l st a ha u using fun i : I => show good (i.val :: s) from i.property
    obtain ⟨b,hb,J,inf,g⟩ := thin I fin (fun i => ⟨a i,ha i⟩)
    choose k hk le using fun j : J => g j.val j.property
    obtain ⟨r,rp,eq,h⟩ := join_children hs inf (fun j => q (k j)) (fun j => l _)
      (fun j => (st _).trans (by rw [hk]))
    exact (no ⟨r,rp,eq,b,hb,h.trans (iSup_le fun j => (u _).trans (le j))⟩).elim
  let t := prune p (fun s => ¬ good s) bad many
  obtain ⟨r,l,h⟩ := dense t (show t.tree ⊆ p.tree from fun _ m => m.1)
  have m : r.stem ∈ t.tree := mem l r.root
  exact m.2 _ (p.trunk m.1) (List.suffix_refl _)
    ⟨r,show r.tree ⊆ p.tree from fun _ x => (mem l x).1,rfl,h⟩

end InfinitaryCombinatorics.Forcing.Laver
