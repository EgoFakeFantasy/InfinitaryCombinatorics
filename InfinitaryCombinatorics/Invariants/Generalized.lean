import InfinitaryCombinatorics.Invariants.Cofinality
import InfinitaryCombinatorics.PCF.ClubGuess

/-! Four cardinal characteristics at arbitrary regular infinite κ.
The splitting challenges are cofinal subsets of the initial ordinal.
The interval proof is uniform at limit and successor indices. -/
namespace InfinitaryCombinatorics.Invariants.Generalized
open PCF Set Cardinal Relational
universe u
variable {κ : Cardinal.{u}}

def EventuallyBelow (f g : Point κ → Point κ) := ∃ N, ∀ i ≥ N, f i ≤ g i

def Split (s : {a : Set (Point κ) // IsCofinal a}) (b : Set (Point κ)) :=
  IsCofinal (s.val ∩ b) ∧ IsCofinal (s.val \ b)

noncomputable def b (κ : Cardinal.{u}) := bounding (EventuallyBelow (κ := κ))
noncomputable def d (κ : Cardinal.{u}) := dominating (EventuallyBelow (κ := κ))
noncomputable def r (κ : Cardinal.{u}) := bounding (Split (κ := κ))
noncomputable def s (κ : Cardinal.{u}) := dominating (Split (κ := κ))

theorem large_iff (hk : κ.IsRegular) (a : Set (Point κ)) : IsCofinal a ↔ #a = κ := by
  constructor
  · intro h
    exact le_antisymm ((mk_set_le _).trans_eq (mk_ord_toType _))
      (((Ordinal.cof_toType _).trans hk.cof_ord).ge.trans (Order.cof_le h))
  · intro h
    by_contra hn
    unfold IsCofinal at hn
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    exact (initial_small i).not_ge (h.ge.trans (mk_le_mk_of_subset (fun x hx => hi x hx)))

theorem transitive {f g h : Point κ → Point κ} (a : EventuallyBelow f g)
    (b : EventuallyBelow g h) : EventuallyBelow f h := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  exact ⟨max i j,fun k hk => (hi _ ((le_max_left _ _).trans hk)).trans
    (hj _ ((le_max_right _ _).trans hk))⟩

theorem diagonal (hk : κ.IsRegular) {A : Set (Point κ → Point κ)} (ha : #A ≤ κ) :
    ∃ g, ∀ f ∈ A, EventuallyBelow f g := by
  classical
  letI := Cardinal.noMaxOrder hk.aleph0_le
  letI := point_nonempty hk
  obtain ⟨e⟩ := (show Nonempty (A ↪ Point κ) from ha.trans_eq (mk_ord_toType _).symm)
  let B (i : Point κ) := {f : A | e f < i}
  have small (i) : #(B i) < κ := by
    apply lt_of_le_of_lt _ (initial_small i)
    exact ⟨⟨fun f => ⟨e f.val,f.property⟩,fun _ _ h =>
      Subtype.ext (e.injective (congrArg (fun z : Iio i => z.val) h))⟩⟩
  choose g hg using fun i => strict_bound hk (small i) (fun f => f.val.val i)
  refine ⟨g,fun f hf => ?_⟩
  obtain ⟨j,hj⟩ := exists_gt (e ⟨f,hf⟩)
  exact ⟨j,fun i hi => (hg i ⟨⟨f,hf⟩,hj.trans_le hi⟩).le⟩

theorem dominates_univ (hk : κ.IsRegular) :
    Dominates (EventuallyBelow (κ := κ)) Set.univ := by
  letI := point_nonempty hk
  intro f
  exact ⟨f,mem_univ _,Classical.arbitrary (Point κ),fun _ _ => le_rfl⟩

theorem dominates_unbounded (hk : κ.IsRegular) {A} (h : Dominates (EventuallyBelow (κ := κ)) A) :
    Relational.Unbounded EventuallyBelow A := by
  letI := Cardinal.noMaxOrder hk.aleph0_le
  choose up hup using fun i : Point κ => exists_gt i
  rintro ⟨g,hg⟩
  obtain ⟨f,hf,he⟩ := h (up ∘ g)
  obtain ⟨i,hi⟩ := transitive he (hg _ hf)
  exact (hup _).not_ge (hi i le_rfl)

theorem domination_bounds (hk : κ.IsRegular) :
    κ < b κ ∧ (b κ).IsRegular ∧ b κ ≤ (d κ).ord.cof ∧ b κ ≤ d κ := by
  have hd := dominates_univ hk
  have hu := dominates_unbounded hk hd
  have l : κ < b κ := by
    obtain ⟨A,ha,e⟩ := minimumSize_attained ⟨_,hu⟩
    exact lt_of_not_ge fun h => ha (diagonal hk (e.le.trans h))
  have t : b κ ≤ d κ := by
    obtain ⟨A,ha,e⟩ := minimumSize_attained ⟨_,hd⟩
    exact (minimumSize_le (dominates_unbounded hk ha)).trans_eq e
  have hi := hk.aleph0_le.trans l.le
  exact ⟨l,bounding_regular transitive ⟨_,hu⟩ hi,
    Relational.bounding_le_cof_dominating transitive ⟨_,hd⟩ (hi.trans t),t⟩

/-- Two consecutive intervals per index. At a limit index start
strictly above every earlier right endpoint. -/
theorem split_gt (hk : κ.IsRegular) :
    GT (Split (κ := κ)) (EventuallyBelow (κ := κ)) := by
  classical
  let X := Point κ
  letI := Cardinal.noMaxOrder hk.aleph0_le
  choose next hn hl using fun (a : {a : Set X // IsCofinal a}) (i : X) => a.property i
  choose up hup using fun i : X => exists_gt i
  have split (g : X → X) : ∃ B, ∀ a, EventuallyBelow (next a) g → Split a B := by
    let mid (i : X) := up (max i (g i))
    let stop (i : X) := max (mid i) (g (mid i))
    have step (i : X) (v : ∀ j, j < i → X) :
        ∃ x, i ≤ x ∧ ∀ j h, stop (v j h) < x := by
      obtain ⟨b,hb⟩ := strict_bound hk (initial_small i)
        (fun j : Iio i => stop (v j.val j.property))
      exact ⟨max i b,le_max_left _ _,fun j h => (hb ⟨j,h⟩).trans_le (le_max_right _ _)⟩
    let f : X → X := wellFounded_lt.fix fun i v => (step i v).choose
    have spec (i) : i ≤ f i ∧ ∀ j < i, stop (f j) < f i := by
      have eq : f i = (step i (fun j _ => f j)).choose := WellFounded.fix_eq _ _ _
      rw [eq]
      exact (step i (fun j _ => f j)).choose_spec
    let B := {x | ∃ i, f i ≤ x ∧ x < mid (f i)}
    have m (i) : i < mid i := (le_max_left _ _).trans_lt (hup _)
    refine ⟨B,fun a h => ?_⟩
    obtain ⟨N,hN⟩ := h
    constructor
    · intro y
      let i := max y N
      have l : y ≤ f i := (le_max_left y N).trans (spec i).1
      have k : N ≤ f i := (le_max_right y N).trans (spec i).1
      exact ⟨_,⟨hn a (f i),i,hl a _,((hN _ k).trans (le_max_right _ _)).trans_lt (hup _)⟩,
        l.trans (hl a _)⟩
    · intro y
      let i := max y N
      have l : y ≤ f i := (le_max_left y N).trans (spec i).1
      have k : N ≤ f i := (le_max_right y N).trans (spec i).1
      have lower := hl a (mid (f i))
      have upper : next a (mid (f i)) ≤ stop (f i) :=
        (hN _ (k.trans (m _).le)).trans (le_max_right _ _)
      refine ⟨_,⟨hn a _,?_⟩,l.trans ((m _).le.trans lower)⟩
      rintro ⟨j,hj,hj'⟩
      rcases lt_trichotomy i j with e|rfl|e
      · exact ((spec j).2 i e).not_ge (hj.trans upper)
      · exact hj'.not_ge lower
      · exact hj'.not_ge (((le_max_left _ _).trans ((spec i).2 j e).le).trans
          ((m _).le.trans lower))
  choose B hb using split
  exact ⟨next,B,fun a g => hb g a⟩

theorem splitting_bounds (hk : κ.IsRegular) : b κ ≤ r κ ∧ s κ ≤ d κ := by
  have gt := split_gt hk
  have hu : Relational.Unbounded (Split (κ := κ)) Set.univ := by
    rintro ⟨a,ha⟩
    by_cases h : IsCofinal a
    · letI := point_nonempty hk
      obtain ⟨i⟩ := point_nonempty hk
      obtain ⟨_,⟨hx,hn⟩,_⟩ := (ha ⟨a,h⟩ (mem_univ _)).2 i
      exact hn hx
    · have he : IsCofinal (Set.univ : Set (Point κ)) := fun i => ⟨i,mem_univ _,le_rfl⟩
      apply h
      intro i
      obtain ⟨x,hm,l⟩ := (ha ⟨_,he⟩ (mem_univ _)).1 i
      exact ⟨x,hm.2,l⟩
  exact ⟨gt.bounding_le ⟨_,hu⟩,gt.dominating_le ⟨_,dominates_univ hk⟩⟩

end InfinitaryCombinatorics.Invariants.Generalized
