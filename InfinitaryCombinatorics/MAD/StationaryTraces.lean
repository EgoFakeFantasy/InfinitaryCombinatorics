import InfinitaryCombinatorics.MAD.StationaryRequests
import InfinitaryCombinatorics.MAD.FinIntersection
import Mathlib.Data.Finset.Max

/-!
# Club obstructions and one stationary fin-intersecting subfamily

Corral–Rodrigues, arXiv:2309.03405, Theorem 10. The same family has
the single-member version of tightness, and one fixed block sequence
realizes every infinite trace stationarily often. We do not require
every uncountable subfamily to fail fin-intersection.
-/

namespace InfinitaryCombinatorics.MADTheory.TraceTest
open Set Cardinal BlockExtension

variable {A : Set (Set ℕ)} {C : FinSequence ℕ}

/-- The same member hits every positive row infinitely often. -/
def MemberTight (A : Set (Set ℕ)) : Prop :=
  R0.AlmostDisjoint A ∧ ∀ X : ℕ → Set ℕ, (∀ i, ¬ InIdeal A (X i)) →
    ∃ a ∈ A, ∀ i, (X i ∩ a).Infinite

theorem MemberTight.tight (h : MemberTight A) : Tight A := by
  refine ⟨h.1,fun X hx => ?_⟩
  obtain ⟨a,ha,hX⟩ := h.2 X hx
  exact ⟨a,inIdeal_of_mem ha,hX⟩

def Full (C : FinSequence ℕ) (A : Set (Set ℕ)) : Prop :=
  ∀ S : Set ℕ, S.Infinite → ∃ a ∈ A, R0.trace C a = S

theorem Full.not_fi (h : Full C A) : ¬ R0.FinIntersecting A := by
  apply not_finIntersecting_of_split_traces A C
  intro I hi
  obtain ⟨s,_,t⟩ := R0.splitting_univ I hi
  obtain ⟨a,ha,he⟩ := h s (t.1.mono inter_subset_right)
  obtain ⟨b,hb,hf⟩ := h sᶜ (by apply t.2.mono; exact (fun _ hx => hx.2))
  refine ⟨a,ha,b,hb,?_⟩
  rw [he,hf]
  exact ⟨t.1,t.2,disjoint_left.mpr fun _ x y => y.2 x.2⟩

namespace Agenda

variable {q : Agenda} {f : Index → Set ℕ}

def core (q : Agenda) : Set Index := {i | q.tag i = ∅}

theorem injective_of_paid (h : ∀ i, q.Paid C f i (f i)) : Function.Injective f := by
  have ne (i j) (lt : i < j) : f i ≠ f j := by
    intro e
    have hh := (h j).orth (f i) (mem_image_of_mem _ (show i ∈ Iio j from lt))
    exact (h j).infi (by simpa only [e,inter_self] using hh)
  intro i j eq
  exact le_antisymm (le_of_not_gt fun h => ne _ _ h eq.symm) (le_of_not_gt fun h => ne _ _ h eq)

theorem tight_of_paid (h : ∀ i, q.Paid C f i (f i)) : MemberTight (range f) := by
  have hI : Infinite Index := infinite_iff.mpr
    (aleph0_lt_aleph_one.le.trans (mk_ord_toType _).ge)
  refine ⟨⟨infinite_range_of_injective (injective_of_paid h),?_⟩,fun X hx => ?_⟩
  · simpa only [image_univ] using! (paid_ad (S := univ) (fun j _ => h j))
  obtain ⟨j,rfl⟩ := q.targets X
  obtain ⟨i,hi,hji⟩ := q.frequent ∅ (Ici j) (PcfProject.isClub_Ici j)
  refine ⟨f i,mem_range_self _,fun n => (h i).meets hi _ ?_ ?_⟩
  · exact Or.inl (mem_iUnion₂.mpr ⟨j,hji,mem_range_self n⟩)
  exact fun he => hx n (ideal_grow (image_subset_range _ _) he)

theorem full_on_club (h : ∀ i, q.Paid C f i (f i)) {K : Set Index} (hk : IsClub K) :
    Full C (f '' K) := by
  intro S hs
  obtain ⟨i,hi,hk'⟩ := q.frequent S K hk
  exact ⟨f i,mem_image_of_mem _ hk',((h i).realize (by rw [show q.tag i = S from hi]; exact hs)).trans hi⟩

/-- Finite intersections are handled in increasing index order.
Earlier retained traces are cofinite on the mark; later members meet
the whole payment for the previous finite list. -/
theorem rows_of_paid (h : ∀ i, q.Paid C f i (f i)) (j : Index)
    (live : ∀ J : Set ℕ, J.Infinite → ¬ InIdeal (range f) (blockUnion (q.test j) J))
    (F : Finset Index) (sub : ∀ i ∈ F, i ∈ q.core)
    (hits : ∀ i ∈ F, (q.mark f j ∩ R0.trace (q.test j) (f i)).Infinite) :
    (rows (q.test j) (q.mark f j) (f '' (F : Set Index))).Infinite := by
  classical
  induction F using Finset.induction_on_max with
  | empty =>
    simpa [rows] using (q.mark_spec f j).1
  | insert i F prev ih =>
    have sub' (x) (hx : x ∈ F) := sub x (Finset.mem_insert_of_mem hx)
    have hits' (x) (hx : x ∈ F) := hits x (Finset.mem_insert_of_mem hx)
    have old := ih sub' hits'
    let G := f '' (F : Set Index)
    let I := rows (q.test j) (q.mark f j) G
    have inf : I.Infinite := old
    have next : (I ∩ R0.trace (q.test j) (f i)).Infinite := by
      rcases lt_or_ge i j with lt | le
      · have cut := (q.mark_spec f j).2 (f i) (mem_image_of_mem _ lt)
        have fin : (q.mark f j \ R0.trace (q.test j) (f i)).Finite :=
          not_infinite.mp fun hi => cut ⟨hits i (Finset.mem_insert_self _ _),hi⟩
        apply (inf.diff fin).mono
        exact fun _ hx => ⟨hx.1,
          by_contradiction fun hn => hx.2 ⟨hx.1.1,hn⟩⟩
      have hg : G ⊆ f '' Iio i := image_mono (fun x hx => prev x hx)
      have hr : blockUnion (q.test j) I ∈ q.requests f i := Or.inr
        (mem_iUnion₂.mpr ⟨j,le,mem_image_of_mem _ ⟨F.finite_toSet.image f,hg⟩⟩)
      exact infinite_trace_iff.mpr ((h i).meets (sub i (Finset.mem_insert_self _ _)) _ hr
        (fun he => live I inf (ideal_grow (image_subset_range _ _) he)))
    rw [Finset.coe_insert,image_insert_eq]
    apply next.mono
    rintro n ⟨⟨hn,hg⟩,hi⟩
    refine ⟨hn,fun a ha => ?_⟩
    rcases ha with rfl | hm
    · exact hi
    exact hg a hm

theorem core_fi (h : ∀ i, q.Paid C f i (f i)) : R0.FinIntersecting (f '' q.core) := by
  classical
  intro D
  obtain ⟨j,rfl⟩ := q.tests D
  have inj := injective_of_paid h
  by_cases live : ∀ J : Set ℕ, J.Infinite → ¬ InIdeal (range f) (blockUnion (q.test j) J)
  · refine ⟨q.mark f j,(q.mark_spec f j).1,centered_of_rows ?_⟩
    intro G sub hg hits
    have hp := hg.preimage inj.injOn
    have he : f '' (↑hp.toFinset : Set Index) = G := by
      rw [hp.coe_toFinset]
      exact image_preimage_eq_of_subset (sub.trans (image_subset_range _ _))
    have mem (i) (hi : i ∈ hp.toFinset) : f i ∈ G := hp.mem_toFinset.mp hi
    have old (i) (hi : i ∈ hp.toFinset) : i ∈ q.core := by
      obtain ⟨k,hk,eq⟩ := sub (mem i hi)
      exact inj eq ▸ hk
    have hr := rows_of_paid h j live hp.toFinset old (fun i hi => hits _ (mem i hi))
    rw [he] at hr
    exact hr
  push Not at live
  obtain ⟨J,hJ,hx⟩ := live
  obtain ⟨I,_,hi,ht⟩ := thin_covered_blocks (tight_of_paid h).1.2 hJ hx
  refine ⟨I,hi,centered_mono ht ?_⟩
  rintro t ⟨hi',a,ha,he⟩
  exact ⟨hi',a,image_subset_range _ _ ha,he⟩

end Agenda

/-- A common witness. The stationary part is genuinely fin-intersecting;
each club already realizes *every* infinite trace on the one fixed C. -/
theorem stationary_traces_ch (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ (f : Index → Set ℕ) (C : FinSequence ℕ), Function.Injective f ∧
      MemberTight (range f) ∧ (∀ K, IsClub K → Full C (f '' K)) ∧
      ∃ S, Stationary S ∧ R0.FinIntersecting (f '' S) := by
  obtain ⟨q⟩ := agenda_of_ch ch
  obtain ⟨C,hw⟩ := exists_wide
  obtain ⟨f,h⟩ := q.run hw
  exact ⟨f,C,Agenda.injective_of_paid h,Agenda.tight_of_paid h,
    fun _ hk => Agenda.full_on_club h hk,q.core,q.frequent ∅,Agenda.core_fi h⟩

/-- Theorem 10, retaining both the individual-member and the
generated-ideal versions of tightness. -/
theorem tight_clubs_ch (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ f : Index → Set ℕ, Function.Injective f ∧ MAD (range f) ∧
      MemberTight (range f) ∧ Tight (range f) ∧
      (∀ K, IsClub K → ¬ R0.FinIntersecting (f '' K)) ∧
      ∃ S, Stationary S ∧ R0.FinIntersecting (f '' S) := by
  obtain ⟨f,C,hinj,ht,hk,hs⟩ := stationary_traces_ch ch
  exact ⟨f,hinj,ht.tight.weaklyTight.mad,ht,ht.tight,fun K h => (hk K h).not_fi,hs⟩

end InfinitaryCombinatorics.MADTheory.TraceTest
