import InfinitaryCombinatorics.Principles.SpecialTree

/-! Level-preserving embeddings, specialization and products.
All label types live in the same universe as the height. -/
namespace InfinitaryCombinatorics
open Set Cardinal
universe u
variable {X Y Z : Type u} [LinearOrder X]

theorem treeProperty_iff_no_aronszajn :
    TreeProperty X ↔ ∀ (Y : Type u) (T : LevelTree X Y), ¬ T.Aronszajn :=
  ⟨fun h Y T ht => ht.2 (h Y T ht.1),
    fun h Y T ht => Classical.byContradiction fun hn => h Y T ⟨ht,hn⟩⟩

namespace LevelTree
variable {T : LevelTree X Y} {U : LevelTree X Z}

def Embeds (T : LevelTree X Y) (U : LevelTree X Z) :=
  ∃ f : X → Y → Z, (∀ i, MapsTo (f i) (T.level i) (U.level i)) ∧
    (∀ i, InjOn (f i) (T.level i)) ∧
    ∀ ⦃i x j y⦄, T.rel i x j y → U.rel i (f i x) j (f j y)

theorem Embeds.trans {W : Type u} {V : LevelTree X W}
    (h : T.Embeds U) (k : U.Embeds V) : T.Embeds V := by
  obtain ⟨f,hf,hi,he⟩ := h
  obtain ⟨g,hg,hj,hd⟩ := k
  exact ⟨fun i => g i ∘ f i,fun i => (hg i).comp (hf i),fun i => (hj i).comp (hi i) (hf i),
    fun _ _ _ _ e => hd (he e)⟩

theorem Embeds.branches (h : T.Embeds U) :
    #{b | T.Branch b} ≤ #{b | U.Branch b} := by
  obtain ⟨f,hf,hi,he⟩ := h
  let g (b : {b | T.Branch b}) : {b | U.Branch b} :=
    ⟨fun i => f i (b.val i),fun i => hf i (b.property.1 i),
      fun _ _ e => he (b.property.2 e)⟩
  exact ⟨⟨g,fun a b h => Subtype.ext (funext fun i =>
    hi i (a.property.1 i) (b.property.1 i) (congrArg (fun z => z.val i) h))⟩⟩

theorem Embeds.kurepa (h : T.Embeds U) (ht : T.Kurepa) (hu : U.IsTree) :
    U.Kurepa := ⟨hu,ht.2.trans_le h.branches⟩

theorem Embeds.special (h : T.Embeds U) (hu : U.Special) : T.Special := by
  obtain ⟨f,_,_,he⟩ := h
  obtain ⟨k,hk,c,hc⟩ := hu
  exact ⟨k,hk,fun i x => c i (f i x),fun _ _ _ _ e => hc (he e)⟩

def AntichainPartition (T : LevelTree X Y) :=
  ∃ K : Set X, #K < #X ∧ ∃ A : K → Set (X × Y), (∀ k, T.Antichain (A k)) ∧
    ∀ i, ∀ x ∈ T.level i, ∃! k, (i,x) ∈ A k

theorem special_iff_partition [Nonempty X] (ht : T.IsTree) :
    T.Special ↔ T.AntichainPartition := by
  classical
  constructor
  · rintro ⟨K,hK,c,hc⟩
    let A (k : K) := {p : X × Y | p.2 ∈ T.level p.1 ∧ c p.1 p.2 = k}
    refine ⟨K,hK,A,fun k => ⟨fun _ h => h.1,?_⟩,?_⟩
    · exact fun _ hp _ hq e => hc e (hp.2.trans hq.2.symm)
    · exact fun i x hx => ⟨c i x,⟨hx,rfl⟩,fun _ h => h.2.symm⟩
  · rintro ⟨K,hK,A,hA,he⟩
    obtain ⟨i⟩ := ‹Nonempty X›
    obtain ⟨x,hx⟩ := ht.1 i
    obtain ⟨k,_,_⟩ := he i x hx
    have ex (j) (y) : ∃ a, y ∈ T.level j → (j,y) ∈ A a := by
      by_cases h : y ∈ T.level j
      · obtain ⟨a,ha,_⟩ := he j y h
        exact ⟨a,fun _ => ha⟩
      · exact ⟨k,fun h' => (h h').elim⟩
    choose c hc using ex
    refine ⟨K,hK,c,?_⟩
    intro j y l z e eq
    have h := hc j y (T.valid e).2.1
    rw [eq] at h
    exact (hA _).2 _ h _ (hc _ _ (T.valid e).2.2) e

def WeakKurepa (T : LevelTree X Y) :=
  #{p : X × Y | p.2 ∈ T.level p.1} = #X ∧ #X < #{b | T.Branch b}

theorem Kurepa.weak [Infinite X] (h : T.Kurepa) : T.WeakKurepa := by
  classical
  let N := {p : X × Y | p.2 ∈ T.level p.1}
  choose f hf using h.1.1
  let e (i) : T.level i ↪ X := Classical.choice (h.1.2 i).le
  let g (p : N) := (p.val.1,e p.val.1 ⟨p.val.2,p.property⟩)
  have hi : Function.Injective g := by
    rintro ⟨⟨i,x⟩,hx⟩ ⟨⟨j,y⟩,hy⟩ he
    obtain rfl : i = j := congrArg Prod.fst he
    have hxy : (⟨x,hx⟩ : T.level i) = ⟨y,hy⟩ := (e i).injective (congrArg Prod.snd he)
    exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val hxy))
  have hle : #N ≤ #(X × X) := ⟨⟨g,hi⟩⟩
  rw [mk_prod,lift_id,mul_eq_self (aleph0_le_mk X)] at hle
  exact ⟨le_antisymm hle ⟨⟨fun i => ⟨(i,f i),hf i⟩,
    fun _ _ e => congrArg (fun p : N => p.val.1) e⟩⟩,h.2⟩

def product (T : LevelTree X Y) (U : LevelTree X Z) : LevelTree X (Y × Z) where
  level i := T.level i ×ˢ U.level i
  rel i x j y := T.rel i x.1 j y.1 ∧ U.rel i x.2 j y.2
  valid h := ⟨(T.valid h.1).1,⟨(T.valid h.1).2.1,(U.valid h.2).2.1⟩,
    (T.valid h.1).2.2,(U.valid h.2).2.2⟩
  trans h k := ⟨T.trans h.1 k.1,U.trans h.2 k.2⟩
  pred h hy := by
    obtain ⟨x,hx,ex⟩ := T.pred h hy.1
    obtain ⟨z,hz,ez⟩ := U.pred h hy.2
    exact ⟨(x,z),⟨hx,hz⟩,fun _ e => Prod.ext (ex _ e.1) (ez _ e.2)⟩

theorem product_isTree [Infinite X] (ht : T.IsTree) (hu : U.IsTree) :
    (T.product U).IsTree := by
  refine ⟨fun i => (ht.1 i).prod (hu.1 i),fun i => ?_⟩
  change #(T.level i ×ˢ U.level i) < #X
  rw [mk_setProd]
  exact mul_lt_of_lt (aleph0_le_mk X) (ht.2 i) (hu.2 i)

theorem product_branches (T : LevelTree X Y) (U : LevelTree X Z) :
    #{b | (T.product U).Branch b} = #{b | T.Branch b} * #{b | U.Branch b} := by
  let e : {b | (T.product U).Branch b} ≃ {b | T.Branch b} × {b | U.Branch b} :=
    { toFun := fun b =>
        (⟨fun i => (b.val i).1,fun i => (b.property.1 i).1,fun _ _ h => (b.property.2 h).1⟩,
         ⟨fun i => (b.val i).2,fun i => (b.property.1 i).2,fun _ _ h => (b.property.2 h).2⟩)
      invFun := fun p => ⟨fun i => (p.1.val i,p.2.val i),
        fun i => ⟨p.1.property.1 i,p.2.property.1 i⟩,
        fun _ _ h => ⟨p.1.property.2 h,p.2.property.2 h⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Cardinal.mk_congr e).trans (by rw [mk_prod,lift_id,lift_id])

theorem Aronszajn.product [Infinite X] (ht : T.Aronszajn) (hu : U.IsTree) :
    (T.product U).Aronszajn := by
  refine ⟨product_isTree ht.1 hu,?_⟩
  rintro ⟨b,hb⟩
  exact ht.2 ⟨fun i => (b i).1,fun i => (hb.1 i).1,fun _ _ h => (hb.2 h).1⟩

end LevelTree
end InfinitaryCombinatorics
