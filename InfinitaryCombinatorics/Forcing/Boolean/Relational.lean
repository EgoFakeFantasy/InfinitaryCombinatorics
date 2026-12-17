import InfinitaryCombinatorics.Forcing.Boolean.Minima

/-! Transport a relational system by full codes. Each side has a total
repair operation on arbitrary names. It must agree with the input wherever
the internal predicate holds. Bounding uses the complemented converse. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]


open Cardinal
variable {X Y : Type} {D : X → Prop} {E : Y → Prop} {r : X → Y → B}

structure FullCode (B : Type) [CompleteBooleanAlgebra B] {X : Type} (D : X → Prop) where
  obj : (U : Point B) → U.model.Domain → Prop
  region : Name B → B
  read : ∀ x, Reads (region x) (fun U => obj U (U.proj x))
  encode : X → Name B
  valid : ∀ (U : Point B) x, D x → obj U (U.proj (encode x))
  repair : Name B → X
  total : ∀ x, D (repair x)
  recover : ∀ (U : Point B) x, obj U (U.proj x) → U.proj x = U.proj (encode (repair x))

def baireCode : FullCode B (fun v : ℕ → ℕ → B => PartitionName v) where
  obj U x := U.model.IsSetFunctionFromTo U.pairs x (U.proj naturals) (U.proj naturals)
  region := functionRegion
  read := function_reads
  encode := graph
  valid U _ h := U.graph_function h
  repair := completeRows
  total := complete_partition
  recover U x h := U.function_eq x h

structure RelationCode (L : FullCode B D) (T : FullCode B E) (r : X → Y → B) where
  rel : (U : Point B) → U.model.Domain → U.model.Domain → Prop
  event : Name B → Name B → B
  read : ∀ x y, Reads (event x y) (fun U => rel U (U.proj x) (U.proj y))
  eval : ∀ x y, D x → E y → event (L.encode x) (T.encode y) = r x y

namespace RelationCode
variable {L : FullCode B D} {T : FullCode B E} (R : RelationCode L T r)

def dual : RelationCode T L (fun y x => (r x y)ᶜ) where
  rel U y x := ¬ R.rel U x y
  event y x := (R.event x y)ᶜ
  read y x := (R.read x y).neg
  eval x y hx hy := congrArg (fun b : B => bᶜ) (R.eval y x hy hx)

def Covers (U : Point B) (A : U.model.Domain) :=
  (∀ y, U.model.mem y A → T.obj U y) ∧
  ∀ x, L.obj U x → ∃ y, U.model.mem y A ∧ R.rel U x y

def Below (U : Point B) (μ : U.model.Domain) :=
  ∀ A, U.model.CardinalLessOrEqual U.pairs A μ →
    (∀ y, U.model.mem y A → T.obj U y) →
    ∃ x, L.obj U x ∧ ∀ y, U.model.mem y A → ¬ R.rel U x y

def Minimum (U : Point B) (κ : U.model.Domain) :=
  U.model.IsCardinal U.pairs κ ∧
    (∃ A, U.model.CardinalLessOrEqual U.pairs A κ ∧ R.Covers U A) ∧
    ∀ μ, U.model.mem μ κ → R.Below U μ

variable {κ : Cardinal} (U : Point B)

theorem upper (h : DominatingValue D E r κ) :
    ∃ A, U.model.CardinalLessOrEqual U.pairs A (U.proj (ordName κ.ord)) ∧ R.Covers U A := by
  obtain ⟨F,size,good,hit⟩ := h.1
  let g (j : F) := T.encode j.val
  refine ⟨_,U.family_le g size,?_,?_⟩
  · apply (Reads.allOf g (p := T.region) (R := T.obj) T.read U).mp
    exact U.mono U.top (le_iInf fun j => le_of_points fun V _ =>
      (T.read _ V).mpr (T.valid V _ (good _ j.property)))
  · intro a ha
    obtain ⟨x,rfl⟩ := U.onto a
    rw [L.recover U x ha]
    let z := L.encode (L.repair x)
    apply (Reads.someOf g (p := R.event z) (R := fun V => R.rel V (V.proj z))
      (R.read z) U).mp
    apply U.mono U.top
    rw [← hit _ (L.total x)]
    refine iSup_le fun y => iSup_le fun hy => le_iSup_of_le (⟨y,hy⟩ : F) ?_
    exact (R.eval _ _ (L.total x) (good y hy)).ge

theorem lower (h : DominatingValue D E r κ) {J : Type} (g : J → Name B) (size : #J < κ) :
    R.Below U (U.proj (family g)) := by
  intro A le valid
  obtain ⟨t,cover⟩ := U.small_cover A g le
  obtain ⟨x,hx,miss⟩ := h.2 J size (fun j => T.repair (t j)) (fun j => T.total _)
  let z := L.encode x
  refine ⟨_,L.valid U x hx,?_⟩
  have read := Reads.allOf t (p := fun y => T.region y ⇨ (R.event z y)ᶜ)
    (R := fun V y => T.obj V y → ¬ R.rel V (V.proj z) y)
    (fun y => (T.read y).imp (R.read z y).neg)
  intro a ha
  refine (read U).mp (U.mono U.top (le_iInf fun j => le_of_points fun V _ => ?_))
    a (cover a ha) (valid a ha)
  rw [V.imp,T.read,V.compl,R.read]
  intro hy
  change ¬ R.rel V (V.proj z) (V.proj (t j))
  rw [T.recover V _ hy]
  apply ((R.read z _).neg V).mp
  unfold z
  rw [R.eval _ _ hx (T.total _),miss j,compl_bot]
  exact V.top

theorem minimum (h : DominatingValue D E r κ) {p : Name B → B}
    (read : ∀ a, Reads (p a) (fun V => R.Below V (V.proj a))) :
    R.Minimum U (U.proj (ordName κ.ord)) := by
  have low := U.all_smaller (p := p) (R := R.Below) read (κ := κ)
    (fun V _ g lt => R.lower V h g lt)
  obtain ⟨A,le,good,dom⟩ := R.upper U h
  refine ⟨U.initial_of_minimal le ?_,⟨A,le,good,dom⟩,low⟩
  intro μ hm sub
  obtain ⟨x,hx,miss⟩ := low μ hm A sub good
  obtain ⟨y,hy,hit⟩ := dom x hx
  exact miss y hy hit

theorem bounding (h : BoundingValue D E r κ) {p : Name B → B}
    (read : ∀ a, Reads (p a) (fun V => R.dual.Below V (V.proj a))) :
    R.dual.Minimum U (U.proj (ordName κ.ord)) := by
  refine R.dual.minimum U ⟨?_,?_⟩ read
  · obtain ⟨F,sz,good,escape⟩ := h.1
    refine ⟨F,sz,good,fun y hy => ?_⟩
    simpa only [compl_iInf,compl_bot] using congrArg (fun b : B => bᶜ) (escape y hy)
  · intro J lt f hf
    obtain ⟨y,hy,all⟩ := h.2 J lt f hf
    exact ⟨y,hy,fun j => by simp [all j]⟩

end RelationCode
end InfinitaryCombinatorics.Forcing.Boolean
