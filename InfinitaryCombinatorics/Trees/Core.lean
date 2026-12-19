import InfinitaryCombinatorics.Principles.Splitting

/-! Trees indexed by a well order X, with labels from Y. Nodes are pairs
(level,label). Edges denote strict ancestry, not just immediate steps. -/
namespace InfinitaryCombinatorics
open Set Cardinal
universe u
variable {X Y : Type u} [LinearOrder X]

structure LevelTree (X Y : Type u) [LinearOrder X] where
  level : X → Set Y
  rel : X → Y → X → Y → Prop
  valid : ∀ {i x j y}, rel i x j y → i < j ∧ x ∈ level i ∧ y ∈ level j
  trans : ∀ {i x j y k z}, rel i x j y → rel j y k z → rel i x k z
  pred : ∀ {i j y}, i < j → y ∈ level j → ∃! x, rel i x j y

namespace LevelTree
variable (T : LevelTree X Y)

def IsTree : Prop := (∀ i, (T.level i).Nonempty) ∧ ∀ i, #(T.level i) < #X

def Branch (b : X → Y) : Prop :=
  (∀ i, b i ∈ T.level i) ∧ ∀ ⦃i j⦄, i < j → T.rel i (b i) j (b j)

def Aronszajn : Prop := T.IsTree ∧ ¬ ∃ b, T.Branch b

def Kurepa : Prop := T.IsTree ∧ #X < #{b | T.Branch b}

def Antichain (s : Set (X × Y)) : Prop :=
  (∀ p ∈ s, p.2 ∈ T.level p.1) ∧ ∀ p ∈ s, ∀ q ∈ s, ¬ T.rel p.1 p.2 q.1 q.2

def ChainCondition : Prop := ∀ s, T.Antichain s → #s < #X

def Suslin : Prop := T.Aronszajn ∧ T.ChainCondition

def Special : Prop :=
  ∃ K : Set X, #K < #X ∧ ∃ c : X → Y → K, ∀ ⦃i x j y⦄, T.rel i x j y → c i x ≠ c j y

def Splits : Prop := ∀ i j, i < j → (∀ k, i < k → j ≤ k) →
  ∀ x ∈ T.level i, ∃ y z, T.rel i x j y ∧ T.rel i x j z ∧ y ≠ z

theorem pred_unique {i x x' j y} (h : T.rel i x j y) (h' : T.rel i x' j y) : x = x' :=
  (T.pred (T.valid h).1 (T.valid h).2.2).unique h h'

theorem comparable {i x j y k z} (hx : T.rel i x k z) (hy : T.rel j y k z)
    (h : i < j) : T.rel i x j y := by
  obtain ⟨w, hw, _⟩ := T.pred h (T.valid hy).2.1
  exact T.pred_unique (T.trans hw hy) hx ▸ hw

theorem branches_separate {b c} (hb : T.Branch b) (hc : T.Branch c)
    {i j} (hi : b i ≠ c i) (hij : i ≤ j) : b j ≠ c j := by
  rcases hij.eq_or_lt with rfl | h
  · exact hi
  · exact fun he => hi (T.pred_unique (hb.2 h) (he.symm ▸ hc.2 h))

theorem special_aronszajn (ht : T.IsTree) (h : T.Special) : T.Aronszajn := by
  obtain ⟨K, hk, c, hc⟩ := h
  refine ⟨ht, ?_⟩
  rintro ⟨b,hb⟩
  apply hk.not_ge
  apply mk_le_of_injective (f := fun i => c i (b i))
  intro i j he
  exact le_antisymm (le_of_not_gt (fun hji => hc (hb.2 hji) he.symm))
    (le_of_not_gt (fun hij => hc (hb.2 hij) he))

/-- Special trees on a regular height have a full-size antichain. -/
theorem special_not_cc (hr : (#X).IsRegular) (ht : T.IsTree) (h : T.Special) :
    ¬ T.ChainCondition := by
  obtain ⟨K,hk,c,hc⟩ := h
  choose b hb using ht.1
  obtain ⟨k, he⟩ := full_size_fiber (fun i => c i (b i)) hr.1 (by rwa [hr.cof_ord])
  let s := (fun i => c i (b i)) ⁻¹' {k}
  let f (i : X) := (i, b i)
  have hi : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  have ha : T.Antichain (f '' s) := by
    constructor
    · rintro _ ⟨i, _, rfl⟩
      exact hb i
    · rintro _ ⟨i, hi', rfl⟩ _ ⟨j, hj, rfl⟩ h
      exact hc h ((show c i (b i) = k from hi').trans (show c j (b j) = k from hj).symm)
  intro h
  have hh := h _ ha
  rw [Cardinal.mk_image_eq hi, show #s = #X from he] at hh
  exact lt_irrefl _ hh

/-- Offshoots of a cofinal branch form a full antichain. -/
theorem splitting_suslin [WellFoundedLT X] [NoMaxOrder X] (ht : T.IsTree)
    (hs : T.Splits) (hc : T.ChainCondition) : T.Suslin := by
  refine ⟨⟨ht, ?_⟩, hc⟩
  rintro ⟨b, hb⟩
  have step (i : X) : ∃ j, i < j ∧ (∀ k, i < k → j ≤ k) := by
    obtain ⟨j, hj⟩ := exists_gt i
    obtain ⟨a, ha, hm⟩ := WellFounded.has_min (wellFounded_lt (α := X)) (Ioi i) ⟨j,hj⟩
    exact ⟨a, ha, fun k hk => le_of_not_gt (hm k hk)⟩
  choose σ hσ hmin using step
  have off (i : X) : ∃ y, T.rel i (b i) (σ i) y ∧ y ≠ b (σ i) := by
    obtain ⟨y,z,hy,hz,hne⟩ := hs i _ (hσ i) (hmin i) _ (hb.1 i)
    by_cases h : y = b (σ i)
    · exact ⟨z, hz, h ▸ hne.symm⟩
    · exact ⟨y, hy, h⟩
  choose y hy hn using off
  have hm : StrictMono σ := fun i j hij => (hmin i j hij).trans_lt (hσ j)
  let f (i : X) := (σ i, y i)
  have ha : T.Antichain (range f) := by
    constructor
    · rintro _ ⟨i,rfl⟩
      exact (T.valid (hy i)).2.2
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h
      have hij := hm.lt_iff_lt.mp (T.valid h).1
      have hle := hmin i j hij
      have hh : T.rel (σ i) (b (σ i)) (σ j) (y j) := by
        rcases hle.eq_or_lt with he | hl
        · rw [he]; exact hy j
        · exact T.trans (hb.2 hl) (hy j)
      exact hn i (T.pred_unique h hh)
  have hi : Function.Injective f := fun _ _ h => hm.injective (congrArg Prod.fst h)
  exact (hc _ ha).not_ge (mk_le_of_injective (f := Set.rangeFactorization f)
    (fun _ _ h => hi (congrArg Subtype.val h)))

end LevelTree
end InfinitaryCombinatorics
