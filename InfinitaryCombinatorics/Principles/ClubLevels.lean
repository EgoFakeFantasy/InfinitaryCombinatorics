import InfinitaryCombinatorics.Principles.Pruning
import InfinitaryCombinatorics.Principles.Sealing

/-! Restriction to club levels converts eventual splitting to splitting
between every pair of levels, without changing the node labels. -/
namespace InfinitaryCombinatorics.LevelTree
open Set Cardinal
universe u
variable {X Y : Type u} [LinearOrder X] (T : LevelTree X Y)

def restrictLevels (C : Set X) : LevelTree C Y where
  level i := T.level i
  rel i x j y := T.rel i x j y
  valid h := T.valid h
  pred h e := T.pred h e
  trans h k := T.trans h k

theorem restrict_tree {C : Set X} (he : #C = #X) (ht : T.IsTree) :
    (T.restrictLevels C).IsTree :=
  ⟨fun i => ht.1 i,fun i => (ht.2 i).trans_eq he.symm⟩

theorem restrict_pruned (C : Set X) (hp : T.Pruned) : (T.restrictLevels C).Pruned :=
  fun i j h => hp i j h

theorem restrict_cc {C : Set X} (he : #C = #X) (hc : T.ChainCondition) :
    (T.restrictLevels C).ChainCondition := by
  let f (p : C × Y) := (p.1.val,p.2)
  have hi : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ e
    have e' : (i.val,x) = (j.val,y) := e
    exact Prod.ext (Subtype.ext (Prod.mk.inj e').1) (Prod.mk.inj e').2
  intro A h
  have ha : T.Antichain (f '' A) := by
    constructor
    · rintro _ ⟨p,hp,rfl⟩
      exact h.1 p hp
    · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
      exact h.2 p hp q hq
  rw [he,← Cardinal.mk_image_eq_of_injOn f A hi.injOn]
  exact hc _ ha

variable [NoMaxOrder X]

/-- A branch on cofinal levels has a unique extension. -/
theorem extend_branch {C : Set X} (hc : IsCofinal C) {b : C → Y}
    (hb : (T.restrictLevels C).Branch b) :
    ∃! a, T.Branch a ∧ ∀ i : C, a i = b i := by
  have ex (i : X) : ∃ j : C, i < j.val := by
    obtain ⟨k,hk⟩ := exists_gt i
    obtain ⟨j,hj,e⟩ := hc k
    exact ⟨⟨j,hj⟩,hk.trans_le e⟩
  choose f hf using ex
  choose a ha using fun i => (T.pred (hf i) (show b (f i) ∈ T.level (f i) from hb.1 _)).exists
  have up (i) (j : C) (l : i < j.val) : T.rel i (a i) j (b j) := by
    rcases lt_trichotomy (f i) j with h|e|h
    · exact T.trans (ha i) (hb.2 h)
    · exact e ▸ ha i
    · exact T.comparable (ha i) (hb.2 h) l
  refine ⟨a,⟨⟨fun i => (T.valid (ha i)).2.1,?_⟩,?_⟩,?_⟩
  · intro i j l
    exact T.comparable (up i (f j) (l.trans (hf j))) (ha j) l
  · intro i
    exact T.pred_unique (ha i.val) (hb.2 (show i < f i from hf i))
  · rintro c ⟨h,e⟩
    funext i
    apply T.pred_unique _ (ha i)
    rw [← e]
    exact h.2 (hf i)

theorem restrict_aronszajn {C : Set X} (hc : IsCofinal C) (he : #C = #X)
    (ha : T.Aronszajn) : (T.restrictLevels C).Aronszajn := by
  refine ⟨T.restrict_tree he ha.1,?_⟩
  rintro ⟨b,hb⟩
  obtain ⟨a,⟨h,_⟩,_⟩ := T.extend_branch hc hb
  exact ha.2 ⟨a,h⟩

/-- A cone with only one extension on each higher level is a branch.
Common high witnesses handle the levels below the root of the cone. -/
theorem split_above (hp : T.Pruned) (ha : T.Aronszajn) (i : X) (x : Y) (hx : x ∈ T.level i) :
    ∃ j, i < j ∧ ∃ y z, T.rel i x j y ∧ T.rel i x j z ∧ y ≠ z := by
  by_contra hn
  have hu (j : X) (l : i < j) (y z : Y) (hy : T.rel i x j y) (hz : T.rel i x j z) : y = z :=
    Classical.byContradiction fun h => hn ⟨j,l,y,z,hy,hz,h⟩
  have e (j : X) : ∃ y ∈ T.level j, ∀ k, j < k → ∀ z, T.rel i x k z → T.rel j y k z := by
    rcases lt_trichotomy j i with l|rfl|l
    · obtain ⟨y,hy⟩ := (T.pred l hx).exists
      exact ⟨y,(T.valid hy).2.1,fun _ _ _ h => T.trans hy h⟩
    · exact ⟨x,hx,fun _ _ _ h => h⟩
    · obtain ⟨y,hy⟩ := hp i j l x hx
      refine ⟨y,(T.valid hy).2.2,fun k hk z hz => ?_⟩
      obtain ⟨w,hw⟩ := (T.pred hk (T.valid hz).2.2).exists
      have eq : y = w := hu j l y w hy (T.comparable hz hw l)
      exact eq.symm ▸ hw
  choose b hb he using e
  apply ha.2
  refine ⟨b,hb,?_⟩
  intro j k l
  obtain ⟨m,hm⟩ := exists_gt (max i k)
  obtain ⟨z,hz⟩ := hp i m ((le_max_left _ _).trans_lt hm) x hx
  have hk := (le_max_right _ _).trans_lt hm
  exact T.comparable (he j m (l.trans hk) z hz) (he k m hk z hz) l

theorem splitting_club [WellFoundedLT X]
    (hc : Order.cof X ≠ ℵ₀) (hi : ∀ i : X, #(Iic i) < Order.cof X)
    (hw : ∀ j, #(T.level j) < Order.cof X) (hp : T.Pruned) (ha : T.Aronszajn) :
    ∃ C : Set X, IsClub C ∧ ∀ i j : C, i < j → ∀ x ∈ T.level i,
      ∃ y z, T.rel i x j y ∧ T.rel i x j z ∧ y ≠ z := by
  choose k _hk he using fun i (x : T.level i) => T.split_above hp ha i x x.property
  choose a b h₁ h₂ hn using he
  obtain ⟨C,hC,h⟩ := T.closure_club hc hi hw k
  refine ⟨C,hC,fun i j l x hx => ?_⟩
  let p : T.level i := ⟨x,hx⟩
  have lt := h j j.property i l p
  obtain ⟨y,hy⟩ := hp _ _ lt _ (T.valid (h₁ i p)).2.2
  obtain ⟨z,hz⟩ := hp _ _ lt _ (T.valid (h₂ i p)).2.2
  exact ⟨y,z,T.trans (h₁ i p) hy,T.trans (h₂ i p) hz,
    fun e => hn i p (T.pred_unique hy (e.symm ▸ hz))⟩

/-- A Suslin tree at regular uncountable height has a pruned, splitting
Suslin restriction on a club of levels. -/
theorem suslin_on_club [WellFoundedLT X] (hc : Order.cof X ≠ ℵ₀)
    (hi : ∀ i : X, #(Iic i) < Order.cof X) (hr : Order.cof X = #X) (hs : T.Suslin) :
    ∃ C : Set X, IsClub C ∧ #C = #X ∧ (T.prune.restrictLevels C).Pruned ∧
      (T.prune.restrictLevels C).Splits ∧ (T.prune.restrictLevels C).Suslin := by
  have hw (j) := (hs.1.1.2 j).trans_eq hr.symm
  have hp := T.prune_pruned hw
  have h := T.prune_suslin hw hs
  obtain ⟨C,hC,he⟩ := T.prune.splitting_club hc hi
    (fun j => (h.1.1.2 j).trans_eq hr.symm) hp h.1
  have hcard : #C = #X := le_antisymm (mk_set_le _) (hr.ge.trans (Order.cof_le hC.isCofinal))
  have sp : (T.prune.restrictLevels C).Splits := fun i j l _ => he i j l
  exact ⟨C,hC,hcard,T.prune.restrict_pruned C hp,sp,
    ⟨T.prune.restrict_aronszajn hC.isCofinal hcard h.1,T.prune.restrict_cc hcard h.2⟩⟩

end InfinitaryCombinatorics.LevelTree
