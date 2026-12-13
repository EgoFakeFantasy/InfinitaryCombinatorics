import InfinitaryCombinatorics.Principles.ClubLevels

/-! Code a node by the successor-level nodes below it, including the
node itself at successor height. The root is unique, distinct nodes at
limit levels have distinct histories, and immediate splits survive. -/
namespace InfinitaryCombinatorics.LevelTree
open Set Cardinal
universe u
variable {X Y : Type u} [LinearOrder X] (T : LevelTree X Y)

def SuccessorLevel (i : X) := ∃ j, j < i ∧ ∀ k, j < k → i ≤ k

/-- Includes uniqueness at the bottom level. -/
def Separated : Prop := ∀ i, ¬ SuccessorLevel i → ∀ a ∈ T.level i, ∀ b ∈ T.level i,
  (∀ j, j < i → ∀ x, T.rel j x i a ↔ T.rel j x i b) → a = b

def history (i : X) (x : Y) : Set (X × Y) :=
  {p | SuccessorLevel p.1 ∧ (T.rel p.1 p.2 i x ∨ p = (i,x))}

theorem history_injective {i : X} (hi : SuccessorLevel i) : Function.Injective (T.history i) := by
  intro x y e
  have h : (i,x) ∈ T.history i y := e ▸ (show (i,x) ∈ T.history i x from ⟨hi,Or.inr rfl⟩)
  exact h.2.elim (fun l => (lt_irrefl _ (T.valid l).1).elim) (fun l => (Prod.mk.inj l).2)

theorem history_below {i x j y} (h : T.rel i x j y) (p : X × Y) :
    p ∈ T.history i x ↔ p ∈ T.history j y ∧ p.1 ≤ i := by
  constructor
  · rintro ⟨hp,l|rfl⟩
    · exact ⟨⟨hp,Or.inl (T.trans l h)⟩,(T.valid l).1.le⟩
    · exact ⟨⟨hp,Or.inl h⟩,le_rfl⟩
  · rintro ⟨⟨hp,l|rfl⟩,le⟩
    · refine ⟨hp,?_⟩
      rcases le.eq_or_lt with e|e
      · subst i
        exact Or.inr (Prod.ext rfl (T.pred_unique l h))
      · exact Or.inl (T.comparable l h e)
    · exact ((T.valid h).1.not_ge le).elim

private theorem history_transport {i x j y y'} (h : T.rel i x j y)
    (he : T.history j y = T.history j y') (hv : y' ∈ T.level j) :
    ∃ x', T.rel i x' j y' ∧ T.history i x = T.history i x' := by
  obtain ⟨x',hx⟩ := (T.pred (T.valid h).1 hv).exists
  exact ⟨x',hx,Set.ext fun p => by rw [T.history_below h,T.history_below hx,he]⟩

def normalize : LevelTree X (Set (X × Y)) where
  level i := T.history i '' T.level i
  rel i a j b := ∃ x y, T.rel i x j y ∧ T.history i x = a ∧ T.history j y = b
  valid := by
    rintro i a j b ⟨x,y,h,rfl,rfl⟩
    exact ⟨(T.valid h).1,⟨x,(T.valid h).2.1,rfl⟩,⟨y,(T.valid h).2.2,rfl⟩⟩
  trans := by
    rintro i a j b k c ⟨x,y,h,rfl,rfl⟩ ⟨y',z,l,e,rfl⟩
    obtain ⟨x',h',he⟩ := T.history_transport h e.symm (T.valid l).2.1
    exact ⟨x',z,T.trans h' l,he.symm,rfl⟩
  pred := by
    rintro i j b l ⟨y,hy,rfl⟩
    obtain ⟨x,hx⟩ := (T.pred l hy).exists
    refine ⟨T.history i x,⟨x,y,hx,rfl,rfl⟩,?_⟩
    rintro _ ⟨x',y',h',rfl,e⟩
    obtain ⟨z,hz,he⟩ := T.history_transport h' e hy
    exact he.trans (congrArg _ (T.pred_unique hz hx))

theorem normalize_separated : T.normalize.Separated := by
  rintro i hi _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ e
  have sub (x y : Y) (hy : y ∈ T.level i)
      (h : ∀ j, j < i → ∀ z, T.normalize.rel j z i (T.history i x) →
        T.normalize.rel j z i (T.history i y)) : T.history i x ⊆ T.history i y := by
    rintro ⟨j,z⟩ ⟨hj,l|eq⟩
    · obtain ⟨w,v,hw,he,hv⟩ := h j (T.valid l).1 _ ⟨z,x,l,rfl,rfl⟩
      obtain ⟨w',hw',he'⟩ := T.history_transport hw hv hy
      have ew : w' = z := T.history_injective hj (he'.symm.trans he)
      exact ⟨hj,Or.inl (ew ▸ hw')⟩
    · exact (hi ((Prod.mk.inj eq).1 ▸ hj)).elim
  exact Subset.antisymm (sub a b hb fun j l z => (e j l z).mp)
    (sub b a ha fun j l z => (e j l z).mpr)

theorem normalize_pruned (hp : T.Pruned) : T.normalize.Pruned := by
  rintro i j l _ ⟨x,hx,rfl⟩
  obtain ⟨y,h⟩ := hp i j l x hx
  exact ⟨_,x,y,h,rfl,rfl⟩

theorem normalize_splits (hs : T.Splits) : T.normalize.Splits := by
  rintro i j l m _ ⟨x,hx,rfl⟩
  obtain ⟨y,z,h,k,e⟩ := hs i j l m x hx
  exact ⟨_,_,⟨x,y,h,rfl,rfl⟩,⟨x,z,k,rfl,rfl⟩,fun he =>
    e (T.history_injective (i := j) ⟨i,l,m⟩ he)⟩

theorem normalize_cc (hc : T.ChainCondition) : T.normalize.ChainCondition := by
  intro A ha
  have e (p : A) : ∃ x ∈ T.level p.val.1, T.history p.val.1 x = p.val.2 := ha.1 _ p.property
  choose f hf he using e
  let g (p : A) := (p.val.1,f p)
  have hi : Function.Injective g := by
    let d (p : X × Y) := (p.1,T.history p.1 p.2)
    have l (p) : d (g p) = p.val := Prod.ext rfl (he p)
    exact fun p q h => Subtype.ext ((l p).symm.trans ((congrArg d h).trans (l q)))
  have h : T.Antichain (range g) := by
    constructor
    · rintro _ ⟨p,rfl⟩
      exact hf p
    · rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ hr
      exact ha.2 _ p.property _ q.property ⟨_,_,hr,he p,he q⟩
  exact (Cardinal.mk_range_eq g hi).symm.trans_lt (hc _ h)

theorem normalize_suslin [WellFoundedLT X] [NoMaxOrder X] (ht : T.IsTree)
    (hs : T.Splits) (hc : T.ChainCondition) : T.normalize.Suslin :=
  T.normalize.splitting_suslin
    ⟨fun i => (ht.1 i).image _,fun i => mk_image_le.trans_lt (ht.2 i)⟩
    (T.normalize_splits hs) (T.normalize_cc hc)

/-- Prune, restrict to splitting club levels, then identify duplicates
at limits. The resulting tree has the same height cardinality. -/
theorem suslin_normalization [WellFoundedLT X] [NoMaxOrder X] (hc : Order.cof X ≠ ℵ₀)
    (hi : ∀ i : X, #(Iic i) < Order.cof X) (hr : Order.cof X = #X) (hs : T.Suslin) :
    ∃ C : Set X, IsClub C ∧ #C = #X ∧
      ∃ U : LevelTree C (Set (C × Y)), U.Separated ∧ U.Pruned ∧ U.Splits ∧ U.Suslin := by
  obtain ⟨C,hC,he,hp,hl,h⟩ := T.suslin_on_club hc hi hr hs
  haveI : NoMaxOrder C := by
    constructor
    intro i
    obtain ⟨j,hj⟩ := exists_gt i.val
    obtain ⟨k,hk,l⟩ := hC.isCofinal j
    exact ⟨⟨k,hk⟩,hj.trans_le l⟩
  let V := T.prune.restrictLevels C
  exact ⟨C,hC,he,V.normalize,V.normalize_separated,V.normalize_pruned hp,V.normalize_splits hl,
    V.normalize_suslin h.1.1 hl h.2⟩

end InfinitaryCombinatorics.LevelTree
