import InfinitaryCombinatorics.Principles.TreeStructure
import InfinitaryCombinatorics.Principles.Martin

/-! Pruning keeps the nodes with extensions at all higher levels. The
cofinality bound is needed to synchronize the failures at a level. -/
namespace InfinitaryCombinatorics.LevelTree
open Set Cardinal
universe u
variable {X Y : Type u} [LinearOrder X] (T : LevelTree X Y)

def Survives (i : X) (x : Y) :=
  x ∈ T.level i ∧ ∀ j, i < j → ∃ y, T.rel i x j y

theorem survives_down {i x j y} (h : T.rel i x j y) (hy : T.Survives j y) :
    T.Survives i x := by
  refine ⟨(T.valid h).2.1,fun k l => ?_⟩
  rcases lt_trichotomy k j with a | rfl | a
  · obtain ⟨z,hz⟩ := (T.pred a hy.1).exists
    exact ⟨z,T.comparable h hz l⟩
  · exact ⟨y,h⟩
  · obtain ⟨z,hz⟩ := hy.2 k a
    exact ⟨z,T.trans h hz⟩

def prune : LevelTree X Y where
  level i := {x | T.Survives i x}
  rel i x j y := T.rel i x j y ∧ T.Survives j y
  valid h := ⟨(T.valid h.1).1,T.survives_down h.1 h.2,h.2⟩
  trans h k := ⟨T.trans h.1 k.1,k.2⟩
  pred l h := by
    obtain ⟨x,hx,hu⟩ := T.pred l h.1
    exact ⟨x,⟨hx,h⟩,fun y e => hu y e.1⟩

theorem prune_embeds : T.prune.Embeds T :=
  ⟨fun _ => id,fun _ _ h => h.1,fun _ => Function.injective_id.injOn,fun _ _ _ _ h => h.1⟩

theorem branch_prune (b : X → Y) : T.prune.Branch b ↔ T.Branch b := by
  constructor
  · exact fun h => ⟨fun i => (h.1 i).1,fun _ _ l => (h.2 l).1⟩
  · intro h
    have k (i) : T.Survives i (b i) := ⟨h.1 i,fun j l => ⟨b j,h.2 l⟩⟩
    exact ⟨k,fun _ _ l => ⟨h.2 l,k _⟩⟩

theorem prune_cc (hc : T.ChainCondition) : T.prune.ChainCondition := by
  intro s hs
  exact hc s ⟨fun p hp => (hs.1 p hp).1,
    fun p hp q hq h => hs.2 p hp q hq ⟨h,hs.1 q hq⟩⟩

private theorem common_bound {ι : Type u} (h : #ι < Order.cof X) (f : ι → X) :
    ∃ k, ∀ i, f i < k := by
  have hn : ¬ IsCofinal (range f) := fun e => h.not_ge ((Order.cof_le e).trans mk_range_le)
  unfold IsCofinal at hn
  push Not at hn
  obtain ⟨k,hk⟩ := hn
  exact ⟨k,fun i => hk _ (mem_range_self i)⟩

/-- A family of nodes on level j with descendants at every higher level
must contain a surviving node, provided its size is below cf(X). -/
theorem exists_survivor [NoMaxOrder X] (j : X) (A : Set Y)
    (ha : A ⊆ T.level j) (hsmall : #A < Order.cof X)
    (he : ∀ k, j < k → ∃ x ∈ A, ∃ z, T.rel j x k z) :
    ∃ x ∈ A, T.Survives j x := by
  by_contra hn
  have bad (x : A) : ∃ k, j < k ∧ ∀ z, ¬ T.rel j x.val k z := by
    by_contra! h
    exact hn ⟨x.val,x.property,ha x.property,h⟩
  choose f hf hb using bad
  obtain ⟨k,hk⟩ := common_bound hsmall f
  obtain ⟨l,hl⟩ := exists_gt (max j k)
  obtain ⟨x,hx,z,hz⟩ := he l ((le_max_left _ _).trans_lt hl)
  let a : A := ⟨x,hx⟩
  have lt := (hk a).trans ((le_max_right _ _).trans_lt hl)
  obtain ⟨y,hy⟩ := (T.pred lt (T.valid hz).2.2).exists
  exact hb a y (T.comparable hz hy (hf a))

theorem prune_tree [NoMaxOrder X] (hw : ∀ j, #(T.level j) < Order.cof X) (ht : T.IsTree) :
    T.prune.IsTree := by
  refine ⟨fun j => ?_,fun j => (mk_le_mk_of_subset
    (show T.prune.level j ⊆ T.level j from fun _ h => h.1)).trans_lt (ht.2 j)⟩
  have he (k) (h : j < k) : ∃ x ∈ T.level j, ∃ z, T.rel j x k z := by
    obtain ⟨z,hz⟩ := ht.1 k
    obtain ⟨x,hx⟩ := (T.pred h hz).exists
    exact ⟨x,(T.valid hx).2.1,z,hx⟩
  obtain ⟨x,_,hx⟩ := T.exists_survivor j _ Subset.rfl (hw j) he
  exact ⟨x,hx⟩

theorem prune_pruned [NoMaxOrder X] (hw : ∀ j, #(T.level j) < Order.cof X) :
    T.prune.Pruned := by
  intro i j l x hx
  let A := {y | T.rel i x j y}
  have ha : A ⊆ T.level j := fun _ h => (T.valid h).2.2
  have he (k) (h : j < k) : ∃ y ∈ A, ∃ z, T.rel j y k z := by
    obtain ⟨z,hz⟩ := hx.2 k (l.trans h)
    obtain ⟨y,hy⟩ := (T.pred h (T.valid hz).2.2).exists
    exact ⟨y,T.comparable hz hy l,z,hy⟩
  obtain ⟨y,hy,hs⟩ := T.exists_survivor j A ha ((mk_le_mk_of_subset ha).trans_lt (hw j)) he
  exact ⟨y,hy,hs⟩

theorem prune_suslin [NoMaxOrder X] (hw : ∀ j, #(T.level j) < Order.cof X) (hs : T.Suslin) :
    T.prune.Suslin :=
  ⟨⟨T.prune_tree hw hs.1.1,fun ⟨b,hb⟩ => hs.1.2 ⟨b,(T.branch_prune b).mp hb⟩⟩,
    T.prune_cc hs.2⟩

theorem martin_no_suslin [NoMaxOrder X] (hsize : #X = ℵ₁) (hc : Order.cof X = #X)
    (h : MartinFor X (X × Y)) : ¬ T.Suslin := by
  intro hs
  have hw (j) := (hs.1.1.2 j).trans_eq hc.symm
  exact T.prune.not_suslin_of_martin hsize h (T.prune_pruned hw) (T.prune_suslin hw hs)

end InfinitaryCombinatorics.LevelTree
