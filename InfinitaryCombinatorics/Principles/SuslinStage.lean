import InfinitaryCombinatorics.Principles.SuslinPath

namespace InfinitaryCombinatorics.SuslinConstruction
open Set
universe u
variable {X : Type u} [LinearOrder X] {x : X} {P A : Set (X × Set X)}

def Predense (P A : Set (X × Set X)) :=
  ∀ p ∈ P, ∃ q ∈ A, Extends p q ∨ Extends q p

def Last (i x : X) := i < x ∧ ∀ j < x, j ≤ i

def Stage (x : X) (P A : Set (X × Set X)) (L : Set (Set X)) :=
  L.Countable ∧ L.Nonempty ∧
  (∀ b ∈ L, Path x P b) ∧
  (∀ p ∈ P, ∃ b ∈ L, b ∩ Iio p.1 = p.2) ∧
  (∀ p ∈ P, Last p.1 x → p.2 ∈ L ∧ insert p.1 p.2 ∈ L) ∧
  (x ∈ PcfProject.StrictLimitPoints (Set.univ : Set X) → Predense P A →
    ∀ b ∈ L, ∃ q ∈ A, b ∩ Iio q.1 = q.2)

theorem Ready.stage (h : Ready x P) (hx : (Iio x).Countable) (ha : A ⊆ P) :
    ∃ L, Stage x P A L := by
  classical
  by_cases hn : P.Nonempty
  case neg =>
    have h0 (i : X) (hi : i < x) : False := by
      obtain ⟨s,hs⟩ := h.2.2.1 i hi
      exact hn ⟨_,hs⟩
    refine ⟨{∅},countable_singleton _,singleton_nonempty _,?_,?_,?_,?_⟩
    · rintro b (rfl : b = ∅)
      exact ⟨empty_subset _,fun i hi => (h0 i hi).elim⟩
    · exact fun _ hp => (hn ⟨_,hp⟩).elim
    · exact fun _ hp => (hn ⟨_,hp⟩).elim
    · intro hl
      obtain ⟨i,hi⟩ := hl.1
      exact (h0 i hi).elim
  have pick (p : P) : ∃ b, Path x P b ∧ b ∩ Iio p.val.1 = p.val.2 ∧
      (Predense P A → ∃ q ∈ A, b ∩ Iio q.1 = q.2) := by
    by_cases hd : Predense P A
    · obtain ⟨q,hq,he⟩ := hd _ p.property
      rcases he with e|e
      · obtain ⟨b,hb,hb'⟩ := h.grow hx (ha hq)
        have k : Extends q (x,b) := ⟨(h.2.1 _ (ha hq)).1.le,hb'⟩
        exact ⟨b,hb,(e.trans k).2,fun _ => ⟨q,hq,hb'⟩⟩
      · obtain ⟨b,hb,hb'⟩ := h.grow hx p.property
        have k : Extends p.val (x,b) := ⟨(h.2.1 _ p.property).1.le,hb'⟩
        exact ⟨b,hb,hb',fun _ => ⟨q,hq,(e.trans k).2⟩⟩
    · obtain ⟨b,hb,hb'⟩ := h.grow hx p.property
      exact ⟨b,hb,hb',fun he => (hd he).elim⟩
  choose f hf he hd using pick
  let R := {p ∈ P | Last p.1 x}
  let L := range f ∪ (Prod.snd '' R ∪ (fun p => insert p.1 p.2) '' R)
  have hr : R.Countable := h.1.mono (fun _ hp => hp.1)
  haveI := h.1.to_subtype
  have lastPath (p) (hp : p ∈ R) : Path x P p.2 ∧ Path x P (insert p.1 p.2) := by
    have hs := (h.2.1 p hp.1).2
    have ht := hs.trans (Iio_subset_Iio hp.2.1.le)
    have hm (i) (hi : i < x) : (i,p.2 ∩ Iio i) ∈ P := by
      rcases (hp.2.2 i hi).eq_or_lt with rfl|l
      · rw [inter_eq_self_of_subset_left hs]; exact hp.1
      · exact h.2.2.2.1 _ hp.1 _ l
    refine ⟨⟨ht,hm⟩,insert_subset hp.2.1 ht,fun i hi => ?_⟩
    have eq : insert p.1 p.2 ∩ Iio i = p.2 ∩ Iio i := by
      ext z
      constructor
      · rintro ⟨hz,hl⟩
        exact ⟨(mem_insert_iff.mp hz).resolve_left ((lt_of_lt_of_le hl (hp.2.2 i hi)).ne),hl⟩
      · exact fun e => ⟨mem_insert_of_mem _ e.1,e.2⟩
    rw [eq]; exact hm i hi
  obtain ⟨p,hp⟩ := hn
  refine ⟨L,(countable_range f).union ((hr.image _).union (hr.image _)),
    ⟨_,Or.inl (mem_range_self (f := f) ⟨p,hp⟩)⟩,?_,?_,?_,?_⟩
  · rintro _ (⟨a,rfl⟩ | ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩)
    · exact hf a
    · exact (lastPath _ ha).1
    · exact (lastPath _ ha).2
  · exact fun p hp => ⟨_,Or.inl (mem_range_self _),he ⟨p,hp⟩⟩
  · exact fun p hp hl => ⟨Or.inr (Or.inl ⟨p,⟨hp,hl⟩,rfl⟩),
      Or.inr (Or.inr ⟨p,⟨hp,hl⟩,rfl⟩)⟩
  · intro hl hD b hb
    have empty (q) (hq : q ∈ R) : False := by
      obtain ⟨y,_,hy,hlt⟩ := hl.2 _ hq.2.1
      exact hy.not_ge (hq.2.2 y hlt)
    rcases hb with ⟨a,rfl⟩ | ⟨a,ha,_⟩ | ⟨a,ha,_⟩
    · exact hd a hD
    · exact (empty a ha).elim
    · exact (empty a ha).elim

end InfinitaryCombinatorics.SuslinConstruction
