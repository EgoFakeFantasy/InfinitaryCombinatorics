import InfinitaryCombinatorics.Principles.SuslinStage

/-! The recursion uses a fixed coding rule evaluated only on completed
levels. Future levels play no part in decoding a guess. -/
namespace InfinitaryCombinatorics.SuslinConstruction
open Set Cardinal
universe u
variable {X : Type u} [LinearOrder X]

def past (x : X) (v : ∀ i, i < x → Set (Set X)) :=
  {p : X × Set X | ∃ h : p.1 < x, p.2 ∈ v p.1 h}

def below (L : X → Set (Set X)) (x : X) := past x (fun i _ => L i)

theorem mem_below {L : X → Set (Set X)} {p : X × Set X} {x} :
    p ∈ below L x ↔ p.1 < x ∧ p.2 ∈ L p.1 :=
  ⟨fun ⟨h,hm⟩ => ⟨h,hm⟩,fun h => ⟨h.1,h.2⟩⟩

def guess (x : X) (P : Set (X × Set X)) (d : X → Set X)
    (c : X → Set (Set X) → Set X → X) :=
  {p ∈ P | c p.1 {s | (p.1,s) ∈ P} p.2 ∈ d x}

def Done (L : X → Set (Set X)) (d : X → Set X)
    (c : X → Set (Set X) → Set X → X) (x : X) :=
  Stage x (below L x) (guess x (below L x) d c) (L x)

theorem ready_of_done {L : X → Set (Set X)} {d : X → Set X}
    {c : X → Set (Set X) → Set X → X} {x : X}
    (hx : (Iio x).Countable) (ih : ∀ i < x, Done L d c i) : Ready x (below L x) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · have h : (⋃ i ∈ Iio x, Prod.mk i '' L i).Countable :=
      hx.biUnion fun i hi => (ih i hi).1.image _
    apply h.mono
    rintro ⟨i,b⟩ hp
    obtain ⟨hl,hm⟩ := mem_below.mp hp
    exact mem_iUnion₂.mpr ⟨i,hl,_,hm,rfl⟩
  · intro p hp
    obtain ⟨hl,hm⟩ := mem_below.mp hp
    exact ⟨hl,((ih _ hl).2.2.1 _ hm).1⟩
  · intro i hi
    obtain ⟨b,hb⟩ := (ih _ hi).2.1
    exact ⟨b,mem_below.mpr ⟨hi,hb⟩⟩
  · intro p hp i hi
    obtain ⟨hl,hm⟩ := mem_below.mp hp
    have h := ((ih _ hl).2.2.1 _ hm).2 i hi
    exact mem_below.mpr ⟨hi.trans hl,(mem_below.mp h).2⟩
  · intro p hp i hi hpi
    have hm : p ∈ below L i := mem_below.mpr ⟨hpi,(mem_below.mp hp).2⟩
    obtain ⟨b,hb,he⟩ := (ih _ hi).2.2.2.1 p hm
    exact ⟨b,mem_below.mpr ⟨hi,hb⟩,hpi.le,he⟩

theorem build [WellFoundedLT X] (small : ∀ x : X, (Iio x).Countable)
    (d : X → Set X) (c : X → Set (Set X) → Set X → X) :
    ∃ L, ∀ x, Done L d c x := by
  classical
  have pick (x : X) (P : Set (X × Set X)) :
      ∃ B, Ready x P → Stage x P (guess x P d c) B := by
    by_cases h : Ready x P
    · obtain ⟨B,hB⟩ := h.stage (small x) (A := guess x P d c) (fun _ e => e.1)
      exact ⟨B,fun _ => hB⟩
    · exact ⟨∅,fun e => (h e).elim⟩
  let L : X → Set (Set X) := wellFounded_lt.fix fun x v => (pick x (past x v)).choose
  refine ⟨L,fun x => wellFounded_lt.induction (C := Done L d c) x ?_⟩
  intro x ih
  have e : L x = (pick x (below L x)).choose := WellFounded.fix_eq _ _ _
  have h := (pick x (below L x)).choose_spec (ready_of_done (small x) ih)
  rw [← e] at h
  exact h

end InfinitaryCombinatorics.SuslinConstruction
