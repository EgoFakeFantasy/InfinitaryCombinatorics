import InfinitaryCombinatorics.Principles.Walks
import InfinitaryCombinatorics.Principles.Trees

namespace InfinitaryCombinatorics
open Set Cardinal Ordinal
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {κ : Cardinal.{u}}

def TreeProperty (X : Type u) [LinearOrder X] : Prop :=
  ∀ (Y : Type u) (T : LevelTree X Y), T.IsTree → ∃ b, T.Branch b

/-- Fill in the nonlimit stages with the immediate predecessor, if any. -/
theorem WeakSquare.walkSystem (h : WeakSquare κ) (hk : ℵ₀ ≤ κ) :
    Nonempty (WalkSystem κ (Order.succ κ).ord.ToType) := by
  classical
  obtain ⟨C,hC,_,hw⟩ := (weakSquare_iff_cuts hk).mp h
  let X := (Order.succ κ).ord.ToType
  let P (z : X) := {y | y < z ∧ ∀ t < z, t ≤ y}
  let D (z : X) := if z ∈ PcfProject.StrictLimitPoints univ then C z else P z
  refine ⟨⟨D,?_,?_,?_,?_⟩⟩
  · intro z
    unfold D
    split
    · exact (hC _ ‹_›).1.1
    · exact fun _ ht => ht.1
  · intro i z hiz
    by_cases hz : z ∈ PcfProject.StrictLimitPoints univ
    · obtain ⟨t,ht,hi,_⟩ := (hC z hz).1.2.1.2 i hiz
      exact ⟨t,by simpa [D,hz] using ht,hi.le⟩
    · have hn : ¬ ∀ a < z, ∃ b, a < b ∧ b < z := fun he => hz ⟨⟨i,hiz⟩,fun a ha => by
        obtain ⟨b,hb,hb'⟩ := he a ha
        exact ⟨b,mem_univ _,hb,hb'⟩⟩
      push Not at hn
      obtain ⟨a,ha,hm⟩ := hn
      have hp : a ∈ P z := ⟨ha,fun t ht => le_of_not_gt fun h' => ht.not_ge (hm t h')⟩
      exact ⟨a,by simpa [D,hz] using hp,hp.2 i hiz⟩
  · intro z
    by_cases hz : z ∈ PcfProject.StrictLimitPoints univ
    · rw [show D z = C z from if_pos hz]
      exact (hC z hz).2
    · rw [show D z = P z from if_neg hz]
      apply le_of_lt
      rw [lt_ord,card_type]
      have hs : (P z).Subsingleton := fun _ ha _ hb => le_antisymm (hb.2 _ ha.1) (ha.2 _ hb.1)
      exact hs.cardinalMk_le_one.trans_lt (one_lt_aleph0.trans_le hk)
  · intro i
    refine (mk_le_mk_of_subset (t := insert ∅ (ClubCuts C i)) ?_).trans
      (mk_insert_le.trans ((add_le_add (hw i) le_rfl).trans (Cardinal.add_one_eq hk).le))
    rintro _ ⟨z,hz,rfl⟩
    by_cases hl : z ∈ PcfProject.StrictLimitPoints univ
    · right
      exact ⟨z,hl,hz.le,by simp [D,hl]⟩
    · left
      simp only [D,if_neg hl]
      exact eq_empty_iff_forall_notMem.mpr fun t ht =>
        (show t < i from ht.2).not_ge (ht.1.2 i hz)

namespace WalkSystem
variable (W : WalkSystem κ X)
noncomputable section

abbrev Label (κ : Cardinal.{u}) (X : Type u) := X → List κ.ord.ToType

def node (i z : X) : Label κ X := fun j => if j ≤ i then W.word j z else []

def levels (i : X) := W.node i '' Ici i

def tree : LevelTree X (Label κ X) where
  level := W.levels
  rel i a j b := i < j ∧ a ∈ W.levels i ∧ b ∈ W.levels j ∧ ∀ t ≤ i, a t = b t
  valid h := ⟨h.1,h.2.1,h.2.2.1⟩
  trans h h' := ⟨h.1.trans h'.1,h.2.1,h'.2.2.1,fun t ht =>
    (h.2.2.2 t ht).trans (h'.2.2.2 t (ht.trans h.1.le))⟩
  pred := by
    rintro i j _ hij ⟨z,hz,rfl⟩
    refine ⟨W.node i z,⟨hij,⟨z,hij.le.trans hz,rfl⟩,⟨z,hz,rfl⟩,?_⟩,?_⟩
    · intro t ht
      simp [node,ht,ht.trans hij.le]
    · rintro a ⟨_,⟨w,_,rfl⟩,_,he⟩
      funext t
      by_cases ht : t ≤ i
      · simpa [node,ht,ht.trans hij.le] using he t ht
      · simp [node,ht]

theorem width [NoMaxOrder X] (hk : ℵ₀ ≤ κ) (i : X) : #(W.levels i) ≤ κ := by
  obtain ⟨z₀,hz₀⟩ := exists_gt i
  letI : Nonempty (W.cuts i) := ⟨⟨_,z₀,hz₀,rfl⟩⟩
  have ht (a : W.levels i) : ∃ z, i ≤ z ∧ W.node i z = a.val := a.property
  choose z hz he using ht
  have hin : Function.Injective (fun a => W.tape i (z a)) := by
    intro a b h
    apply Subtype.ext
    rw [← he a,← he b]
    funext j
    by_cases hj : j ≤ i
    · simp only [node,if_pos hj,W.tape_eq (hz a) (hz b) h j hj]
    · simp [node,hj]
  exact (mk_le_of_injective hin).trans (by
    rw [mk_list_eq_max]
    exact max_le hk (W.thin i))

theorem special (hk : ℵ₀ ≤ κ) (hx : κ < #X) : W.tree.Special := by
  letI : Nonempty κ.ord.ToType := mk_ne_zero_iff.mp (by
    rw [mk_ord_toType]; exact (aleph0_pos.trans_le hk).ne')
  have hs : #(List κ.ord.ToType) = κ := by
    rw [mk_list_eq_max,mk_ord_toType,max_eq_right hk]
  obtain ⟨e⟩ : Nonempty (List κ.ord.ToType ↪ X) := hs.le.trans hx.le
  refine ⟨range e, mk_range_le.trans_lt (hs.le.trans_lt hx),
    fun i a => ⟨e (a i),mem_range_self _⟩,?_⟩
  rintro i a j b ⟨hij,_,⟨z,hz,rfl⟩,he⟩ h
  have heq : a i = W.node j z j := e.injective (congrArg Subtype.val h)
  rw [he i le_rfl] at heq
  simp only [node,if_pos hij.le,if_pos le_rfl] at heq
  exact hij.ne (W.word_inj z (hij.le.trans hz) hz heq)

theorem isTree [NoMaxOrder X] (hk : ℵ₀ ≤ κ) (hx : κ < #X) : W.tree.IsTree :=
  ⟨fun i => ⟨_,i,le_rfl,rfl⟩,fun i => (W.width hk i).trans_lt hx⟩

end
end WalkSystem

theorem WeakSquare.special_aronszajn (h : WeakSquare κ) (hk : ℵ₀ ≤ κ) :
    ∃ T : LevelTree (Order.succ κ).ord.ToType
        (WalkSystem.Label κ (Order.succ κ).ord.ToType),
      T.Special ∧ T.Aronszajn ∧ ¬ T.ChainCondition := by
  letI := Cardinal.noMaxOrder (hk.trans (Order.lt_succ κ).le)
  obtain ⟨W⟩ := h.walkSystem hk
  have hx : κ < #(Order.succ κ).ord.ToType := by rw [mk_ord_toType]; exact Order.lt_succ _
  have hs := W.special hk hx
  have ht := W.isTree hk hx
  exact ⟨W.tree,hs,W.tree.special_aronszajn ht hs,W.tree.special_not_cc
    (by rw [mk_ord_toType]; exact isRegular_succ hk) ht hs⟩

theorem TreeProperty.not_weakSquare (h : TreeProperty (Order.succ κ).ord.ToType)
    (hk : ℵ₀ ≤ κ) : ¬ WeakSquare κ := by
  intro hw
  obtain ⟨T,_,ht,_⟩ := hw.special_aronszajn hk
  exact ht.2 (h _ T ht.1)

end InfinitaryCombinatorics
