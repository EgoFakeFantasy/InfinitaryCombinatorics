import InfinitaryCombinatorics.Principles.MorassTwo.Left

/-! # Amalgamation at a successor

The tail condition is an order isomorphism between closed intervals.
On ordinal coordinates this is precisely the translation of the tail.
An amalgamation is determined by a single right branch. All left
branches are constructed from lower arrows, with no extra choices.
-/

noncomputable section
namespace InfinitaryCombinatorics.MorassTwo
open Set Cardinal
universe u

variable {X Y : Type u} [LinearOrder X] [LinearOrder Y]
variable {M : MorassDiagram X Y} {a b c i j : X}
namespace Embedding
variable {f g : Embedding M a b}

/-- Irrgang §2, right-branching conditions (1)–(6). The fixed initial
segment acts identically on all three sorts. -/
structure RightAt (f : Embedding M a b) (i : X) : Prop where
  lt : i < a
  fixed : f.FixedBelow i
  jump : f.level i = a
  onto : SurjOn f.level (Icc i a) (Icc a b)
  first : ∃ t ∈ Arrow.fibre M i a, ∀ p : Point M, p.level = i → t.Takes p (f.point p)
  full : ∀ x y, i ≤ x → x < y → y ≤ a →
    SurjOn f.arrow (Arrow.fibre M x y) (Arrow.fibre M (f.level x) (f.level y))

namespace RightAt

theorem grows (h : f.RightAt i) : a < b := h.jump ▸ f.lt h.lt

theorem monotone_tail (h : f.RightAt i) {x : X} (hx : i ≤ x) (xa : x ≤ a) :
    a ≤ f.level x := h.jump.symm.trans_le (f.strict.monotoneOn h.lt.le xa hx)

theorem tail (h : f.RightAt i) : BijOn f.level (Icc i a) (Icc a b) :=
  ⟨fun _ hx => ⟨h.monotone_tail hx.1 hx.2,f.le hx.2⟩,
    fun _ hx _ hy => f.strict.injOn hx.2 hy.2,h.onto⟩

theorem preimage (h : f.RightAt i) {y : X} (l : a ≤ y) (r : y < b) :
    ∃ x, i ≤ x ∧ x < a ∧ f.level x = y := by
  obtain ⟨x,⟨u,v⟩,e⟩ := h.onto (show y ∈ Icc a b from ⟨l,r.le⟩)
  exact ⟨x,u,v.lt_of_ne (fun z => r.ne (e.symm.trans ((congrArg f.level z).trans f.top))),e⟩

theorem unique (h : f.RightAt i) (k : f.RightAt j) : i = j :=
  f.strict.injOn h.lt.le k.lt.le (h.jump.trans k.jump.symm)

theorem not_left (h : f.RightAt i) : f ∉ leftFamily M a b := by
  rintro ⟨t,rfl⟩
  exact h.lt.ne (((left_fixed t.val t.property.1 t.property.2).level i h.lt).symm.trans h.jump)

theorem arrow_bijective (h : f.RightAt i) {x y : X} (ix : i ≤ x) (xy : x < y)
    (ya : y ≤ a) : BijOn f.arrow (Arrow.fibre M x y) (Arrow.fibre M (f.level x) (f.level y)) := by
  refine ⟨?_,?_,h.full x y ix xy ya⟩
  · intro t ht
    have e := ht.2.trans_le ya
    exact ⟨(f.source _ e).trans (congrArg f.level ht.1),
      (f.target _ e).trans (congrArg f.level ht.2)⟩
  exact fun _ u _ v => f.arrow_inj (u.2.trans_le ya) (v.2.trans_le ya)

end RightAt

/-- Equality on all three sorts through an inclusive endpoint. -/
structure Agree (f g : Embedding M a b) (i : X) : Prop where
  level : EqOn f.level g.level (Iic i)
  point : ∀ p : Point M, p.level ≤ i → f.point p = g.point p
  arrow : ∀ t : Arrow M, t.dst ≤ i → f.arrow t = g.arrow t

theorem agree_refl (f : Embedding M a b) (i : X) : f.Agree f i :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem Agree.thenMap {r t : Embedding M b c} (h : f.Agree g i) (l : i ≤ a)
    (k : r.Agree t (f.level i)) : (f.thenMap r).Agree (g.thenMap t) i := by
  have le {x : X} (s : x ≤ i) := f.strict.monotoneOn (s.trans l) l s
  constructor
  · intro x s
    have xl := (show x ≤ i from s).trans l
    rw [then_level _ _ xl,then_level _ _ xl,k.level (le s),h.level s]
  · intro p hp
    have pl := hp.trans l
    have u := (f.point_level p pl).trans_le (le hp)
    rw [then_point _ _ pl,then_point _ _ pl,k.point _ u,h.point _ hp]
  intro e he
  have el := he.trans l
  have u := (f.target e el).trans_le (le he)
  rw [then_arrow _ _ el,then_arrow _ _ el,k.arrow _ u,h.arrow _ he]

end Embedding

open Embedding

/-- The entire family. The right branch is a member and is never a left
branch. The following theorems prove uniqueness and the width bound. -/
def amalgam (f : Embedding M a b) : Set (Embedding M a b) := insert f (leftFamily M a b)

def Amalgamation (F : Set (Embedding M a b)) : Prop :=
  ∃ f i, Embedding.RightAt f i ∧ F = amalgam f

namespace Amalgamation
variable {F : Set (Embedding M a b)} {f g : Embedding M a b}

theorem grows (h : Amalgamation F) : a < b := by
  obtain ⟨_,_,r,_⟩ := h
  exact r.grows

theorem left (h : Amalgamation F) : leftFamily M a b ⊆ F := by
  obtain ⟨r,_,_,rfl⟩ := h
  exact subset_insert _ _

theorem unique_right (h : Amalgamation F) :
    ∃! r, r ∈ F ∧ ∃ i, Embedding.RightAt r i := by
  obtain ⟨r,i,q,rfl⟩ := h
  refine ⟨r,⟨mem_insert _ _,i,q⟩,?_⟩
  rintro t ⟨ht,j,z⟩
  exact (mem_insert_iff.mp ht).resolve_right z.not_left

theorem width (h : Amalgamation F) : #F = #(M.restrictions a b) + 1 := by
  obtain ⟨r,i,q,rfl⟩ := h
  unfold amalgam
  rw [mk_insert q.not_left,left_card q.grows]

theorem fixed (h : Amalgamation F) (hf : f ∈ F) (l : i < a) (s : f.level i < a) :
    (∀ x ≤ i, f.level x = x) ∧
    (∀ p : Point M, p.level ≤ i → f.point p = p) ∧
    (∀ e : Arrow M, e.dst ≤ i → f.arrow e = e) := by
  obtain ⟨r,j,q,rfl⟩ := h
  have w : ∃ k, i < k ∧ f.FixedBelow k := by
    rcases mem_insert_iff.mp hf with rfl|⟨t,rfl⟩
    · exact ⟨j,lt_of_not_ge fun v => s.not_ge (q.monotone_tail v l.le),q.fixed⟩
    exact ⟨a,l,left_fixed _ _ _⟩
  obtain ⟨k,ik,t⟩ := w
  exact ⟨fun x hx => t.level _ (hx.trans_lt ik),fun p hp => t.point _ (hp.trans_lt ik),
    fun e he => t.arrow _ (he.trans_lt ik)⟩

/-- The successor case of Irrgang, Lemma 2.4. Equality on level
coordinates below the endpoint forces simultaneous initial agreement. -/
theorem agree (h : Amalgamation F) (hf : f ∈ F) (hg : g ∈ F)
    (hi : i < a) (hj : j < a) (e : f.level i = g.level j) :
    i = j ∧ f.Agree g i := by
  by_cases l : f.level i < a
  · obtain ⟨u,v,w⟩ := h.fixed hf hi l
    obtain ⟨r,s,t⟩ := h.fixed hg hj (e ▸ l)
    have z := (u i le_rfl).symm.trans (e.trans (r j le_rfl))
    subst j
    exact ⟨rfl,fun x hx => (u _ hx).trans (r _ hx).symm,
      fun p hp => (v _ hp).trans (s _ hp).symm,fun d hd => (w _ hd).trans (t _ hd).symm⟩
  obtain ⟨r,k,q,rfl⟩ := h
  have sole {x : X} {t : Embedding M a b} (ht : t ∈ amalgam r) (hx : x < a)
      (m : ¬ t.level x < a) : t = r := by
    rcases mem_insert_iff.mp ht with z|⟨u,rfl⟩
    · exact z
    exact (m (((left_fixed _ _ _).level x hx).trans_lt hx)).elim
  have r₁ := sole hf hi l
  have r₂ := sole hg hj (e ▸ l)
  subst f
  subst g
  exact ⟨r.strict.injOn hi.le hj.le e,r.agree_refl _⟩

end Amalgamation
end InfinitaryCombinatorics.MorassTwo
