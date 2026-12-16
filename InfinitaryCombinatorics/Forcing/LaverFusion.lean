import InfinitaryCombinatorics.Forcing.LaverDecision

/-! Protect a finite subtree at each step. Enumerate all nodes
repeatedly and add one new immediate successor at each step. This
bounds the number of pure decisions needed at step n by n+1. -/
namespace InfinitaryCombinatorics.Forcing.Laver
open Set

structure Frame where
  p : Poset
  F : Finset Node
  root : p.stem ∈ F
  sub : ∀ s ∈ F, s ∈ p.tree
  down : ∀ {s t}, t ∈ F → s <:+ t → p.stem <:+ s → s ∈ F

def Keeps (x : Frame) (q : Poset) := Pure q x.p ∧ ∀ s ∈ x.F, s ∈ q.tree

/-- A finite union of closed subtrees is predensely covered by them. -/
private theorem finite_cover (q : Poset) (S : Finset Poset)
    (sub : ∀ t ∈ q.tree, ∃ r ∈ S, t ∈ r.tree) :
    cone q ≤ ⨆ r ∈ S, cone r := by
  classical
  have aux (F : Finset Poset) (p : Poset) :
      (∃ r ∈ F, ∃ u ≤ p, u ≤ r) ∨
      ∃ u ≤ p, ∀ r ∈ F, ∀ t ∈ u.tree, t ∉ r.tree := by
    induction F using Finset.induction_on generalizing p with
    | empty => exact Or.inr ⟨p,le_rfl,by simp⟩
    | @insert r F _ ih =>
      obtain ⟨v,vp,len⟩ := extend p r.stem.length
      by_cases vr : v ≤ r
      · exact Or.inl ⟨r,Finset.mem_insert_self _ _,v,vp,vr⟩
      obtain ⟨s,hs,no⟩ := Set.not_subset.mp (show ¬ v.tree ⊆ r.tree from vr)
      rcases ih (cut v s hs) with ⟨w,m,u,l,b⟩ | ⟨u,l,h⟩
      · exact Or.inl ⟨w,Finset.mem_insert_of_mem m,u,l.trans ((cut_le hs).trans vp),b⟩
      refine Or.inr ⟨u,l.trans ((cut_le hs).trans vp),fun w hw t ht => ?_⟩
      rcases Finset.mem_insert.mp hw with rfl | m
      · intro a
        have st : s <:+ t := (mem l ht).2
        exact no (w.down a st (List.suffix_of_suffix_length_le (w.trunk a) st
          (len.le.trans (v.trunk hs).length_le)))
      exact h w m t ht
  refine cone_le_iSup_iff.mpr fun p l => ?_
  rcases aux S p with ⟨r,hr,u,up,ur⟩ | ⟨u,up,h⟩
  · exact ⟨u,up,r,le_iSup_of_le hr (cone_mono ur)⟩
  obtain ⟨r,m,a⟩ := sub _ (mem (up.trans l) u.root)
  exact (h r m _ u.root a).elim

/-- Retain the protected nodes while making one pure decision per node. -/
theorem graft (x : Frame) (q : x.F → Poset)
    (le : ∀ i, q i ≤ x.p) (st : ∀ i, (q i).stem = i.val) :
    ∃ r, Keeps x r ∧ cone r ≤ ⨆ i, cone (q i) := by
  classical
  let T := {t | ∃ i, t ∈ (q i).tree}
  have incl : T ⊆ x.p.tree := by
    rintro t ⟨i,h⟩
    exact mem (le i) h
  have keep (s) (hs : s ∈ x.F) : s ∈ T :=
    ⟨⟨s,hs⟩,by simpa only [st] using (q ⟨s,hs⟩).root⟩
  let r : Poset := {
    stem := x.p.stem
    tree := T
    root := keep _ x.root
    trunk := fun h => x.p.trunk (incl h)
    down := by
      rintro s t ⟨i,h⟩ l e
      rcases List.suffix_or_suffix_of_suffix l ((q i).trunk h) with a | a
      · rw [st] at a
        exact keep s (x.down i.property a e)
      exact ⟨i,(q i).down h l a⟩
    split := by
      rintro t ⟨i,h⟩
      exact ((q i).split t h).mono fun j hj => ⟨i,hj⟩ }
  refine ⟨r,⟨⟨incl,rfl⟩,keep⟩, (finite_cover r (Finset.univ.image q) ?_).trans ?_⟩
  · rintro t ⟨i,h⟩
    exact ⟨_,Finset.mem_image_of_mem q (Finset.mem_univ i),h⟩
  · refine iSup_le fun t => iSup_le fun ht => ?_
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact le_iSup (fun j => cone (q j)) i


private theorem enlarge (x : Frame) {q : Poset} (h : Keeps x q) (s : Node) (n : ℕ) :
    ∃ y : Frame, y.p = q ∧ x.F ⊆ y.F ∧ y.F.card ≤ x.F.card + 1 ∧
      (s ∈ x.F → ∃ i > n, i :: s ∈ y.F) := by
  have root : q.stem ∈ x.F := h.1.2.symm ▸ x.root
  by_cases hs : s ∈ x.F
  · obtain ⟨i,hi,gt⟩ := (q.split s (h.2 s hs)).exists_gt n
    have down : ∀ {a b}, b ∈ insert (i :: s) x.F → a <:+ b → q.stem <:+ a →
        a ∈ insert (i :: s) x.F := by
      intro a b hb l e
      rw [h.1.2] at e
      rcases Finset.mem_insert.mp hb with rfl | m
      · rcases List.suffix_cons_iff.mp l with rfl | u
        · exact Finset.mem_insert_self _ _
        exact Finset.mem_insert_of_mem (x.down hs u e)
      exact Finset.mem_insert_of_mem (x.down m l e)
    exact ⟨⟨q,insert (i :: s) x.F,Finset.mem_insert_of_mem root,by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | m
      · exact hi
      exact h.2 _ m,down⟩,rfl,Finset.subset_insert _ _,Finset.card_insert_le _ _,
      fun _ => ⟨i,gt,Finset.mem_insert_self _ _⟩⟩
  exact ⟨⟨q,x.F,root,h.2,fun m l e => x.down m l (h.1.2 ▸ e)⟩,rfl,
    Finset.Subset.refl _,Nat.le_succ _,fun a => (hs a).elim⟩

/-- A strategy preserving finite frames has a common lower bound.
The small frame size permits arbitrary slowly growing slalom widths. -/
theorem fusion (p : Poset) (play : ℕ → Frame → Poset)
    (keep : ∀ n x, Keeps x (play n x)) :
    ∃ q ≤ p, ∃ X : ℕ → Frame, (X 0).p = p ∧
      ∀ n, (X (n+1)).p = play n (X n) ∧ (X n).F.card ≤ n+1 ∧ q ≤ play n (X n) := by
  classical
  obtain ⟨e,onto⟩ := exists_surjective_nat Node
  let task (n : ℕ) := e n.unpair.1
  let start : Frame := ⟨p,{p.stem},by simp,by simpa using p.root,by
    intro s t ht l a
    rw [Finset.mem_singleton] at ht ⊢
    subst t
    exact l.eq_of_length_le a.length_le⟩
  choose step eq inc count hit using fun n x => enlarge x (keep n x) (task n) n
  let X : ℕ → Frame := Nat.rec start step
  have next (n) : (X (n+1)).p = play n (X n) := eq n _
  have dec : Antitone (fun n => (X n).p) := antitone_nat_of_succ_le fun n =>
    (next n).le.trans (keep n _).1.1
  have mono : Monotone (fun n => (X n).F) := monotone_nat_of_le_succ fun n => inc n _
  have bound (n) : (X n).F.card ≤ n+1 := by
    induction n with
    | zero => exact (Finset.card_singleton _).le
    | succ n ih => exact (count n (X n)).trans (Nat.succ_le_succ ih)
  let T : Set Node := {t | ∃ n, t ∈ (X n).F}
  have sub (n) : T ⊆ (X n).p.tree := by
    rintro t ⟨m,hm⟩
    exact mem (dec (le_max_left n m)) ((X (max n m)).sub _ (mono (le_max_right n m) hm))
  have base : T ⊆ p.tree := sub 0
  let q : Poset := {
    stem := p.stem
    tree := T
    root := ⟨0,start.root⟩
    trunk := fun h => p.trunk (base h)
    down := by
      rintro s t ⟨n,m⟩ l a
      have u : p.stem ∈ (X n).F := mono (Nat.zero_le n) start.root
      exact ⟨n,(X n).down m l (((X n).p.trunk ((X n).sub _ u)).trans a)⟩
    split := by
      rintro s ⟨m,hm⟩ fin
      obtain ⟨b,hb⟩ := fin.bddAbove
      obtain ⟨i,rfl⟩ := onto s
      let n := Nat.pair i (max m b)
      have l : max m b ≤ n := Nat.right_le_pair _ _
      have a : task n = e i := by simp [task,n]
      have good : task n ∈ (X n).F := a.symm ▸ mono ((le_max_left _ _).trans l) hm
      obtain ⟨j,gt,hj⟩ := hit n (X n) good
      rw [a] at hj
      exact gt.not_ge ((hb (show j :: e i ∈ T from ⟨n+1,hj⟩)).trans ((le_max_right _ _).trans l)) }
  exact ⟨q,base,X,rfl,fun n => ⟨next n,bound n,(sub (n+1) : q ≤ (X (n+1)).p).trans (next n).le⟩⟩

end InfinitaryCombinatorics.Forcing.Laver
