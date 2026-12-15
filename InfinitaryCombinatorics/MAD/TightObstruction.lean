import InfinitaryCombinatorics.MAD.PositiveDiagonal
import InfinitaryCombinatorics.MAD.Spectrum
import InfinitaryCombinatorics.Invariants.CategoryBounds
import Mathlib.Data.Nat.Nth

/-!
# A sharp obstruction to extending an almost disjoint family to a tight one

Guzmán-González, Hrušák, Martínez-Ranero and Ramos-García,
*Generic existence of MAD families*, JSL 82 (2017), Definition 3.3
and Corollary 3.4, DOI 10.1017/jsl.2016.54.

The converse below is a direct argument on a paired grid. A blocker for
each member of an unbounded family has finite sections on almost disjoint
sets of rows. A small ideal member meeting all rows infinitely often would,
after trimming finitely many blockers, give a selector eventually above
every blocker. Each blocker looks one active row ahead, so a single running
maximum of the selector would bound the original family. No forcing
preservation or additional set-theoretic principle is assumed.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants

namespace TightGrid

/-- The whole row, and a partition of it into infinite cells. -/
def row (n : ℕ) : Set ℕ := range (Nat.pair n)

def cell (p : ℕ × ℕ) : Set ℕ := range fun k => Nat.pair p.1 (Nat.pair p.2 k)

theorem cell_infinite (p : ℕ × ℕ) : (cell p).Infinite :=
  infinite_range_of_injective (fun _ _ e => (Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp e).2).2)

theorem cell_row (p : ℕ × ℕ) : cell p ⊆ row p.1 := by
  rintro _ ⟨k,rfl⟩
  exact mem_range_self _

theorem cell_unique {p q : ℕ × ℕ} {x : ℕ} (hp : x ∈ cell p) (hq : x ∈ cell q) :
    p = q := by
  obtain ⟨k,rfl⟩ := hp
  obtain ⟨l,e⟩ := hq
  obtain ⟨a,b⟩ := Nat.pair_eq_pair.mp e
  exact Prod.ext a.symm (Nat.pair_eq_pair.mp b).1.symm

/-- Each row stays positive in *every* AD extension of the grid cells. -/
theorem positive {D : Set (Set ℕ)} (hd : ADFamily D) (hc : range cell ⊆ D) (n : ℕ) :
    ¬ InIdeal D (row n) := by
  intro h
  have inj : Function.Injective (fun j => cell (n,j)) := by
    intro i j e
    change cell (n,i) = cell (n,j) at e
    obtain ⟨x,hx⟩ := (cell_infinite (n,i)).nonempty
    exact congrArg Prod.snd (cell_unique hx (e ▸ hx : x ∈ cell (n,j)))
  apply infinite_range_of_injective inj
  apply (ideal_traces_finite hd h).subset
  rintro _ ⟨j,rfl⟩
  exact ⟨hc (mem_range_self _), (cell_infinite (n,j)).mono
    (subset_inter (cell_row _) (Subset.refl _))⟩

/-- On active row d n the blocker takes the whole finite initial segment
through the envelope of f at the next active row, not just at d n. -/
def block (d f : ℕ → ℕ) : Set ℕ :=
  {x | ∃ n k, k ≤ Cichon.hull f (d (n+1)) ∧ Nat.pair (d n) k = x}

theorem block_infinite {d : ℕ → ℕ} (hd : StrictMono d) (f : ℕ → ℕ) :
    (block d f).Infinite := by
  have h : Function.Injective (fun n => Nat.pair (d n) 0) :=
    fun _ _ e => hd.injective (Nat.pair_eq_pair.mp e).1
  apply (infinite_range_of_injective h).mono
  rintro _ ⟨n,rfl⟩
  exact ⟨n,0,Nat.zero_le _,rfl⟩

theorem section_finite {d : ℕ → ℕ} (hd : StrictMono d) (f : ℕ → ℕ) (r : ℕ) :
    (row r ∩ block d f).Finite := by
  by_cases h : r ∈ range d
  · obtain ⟨i,rfl⟩ := h
    apply ((finite_le_nat (Cichon.hull f (d (i+1)))).image (Nat.pair (d i))).subset
    rintro _ ⟨⟨k,rfl⟩,n,j,hj,e⟩
    obtain ⟨a,rfl⟩ := Nat.pair_eq_pair.mp e
    obtain rfl := hd.injective a
    exact ⟨_,hj,rfl⟩
  · apply (finite_empty (α := ℕ)).subset
    rintro _ ⟨⟨k,rfl⟩,n,j,_,e⟩
    exact (h ⟨n,(Nat.pair_eq_pair.mp e).1⟩).elim

theorem blocks_ad {d e : ℕ → ℕ} (hd : StrictMono d) (hr : (range d ∩ range e).Finite)
    (f g : ℕ → ℕ) : (block d f ∩ block e g).Finite := by
  apply (hr.biUnion (fun r _ => section_finite hd f r)).subset
  rintro x ⟨hx,hy⟩
  obtain ⟨i,k,hk,rfl⟩ := hx
  obtain ⟨j,l,_,h⟩ := hy
  exact mem_iUnion₂.mpr ⟨d i,⟨mem_range_self _,⟨j,(Nat.pair_eq_pair.mp h).1⟩⟩,
    mem_range_self _,i,k,hk,rfl⟩

/-- A selector almost avoiding the whole blocker already bounds f after
taking running maxima. This is why sparse almost disjoint supports suffice. -/
theorem bound_of_selector {d f y : ℕ → ℕ} (hd : StrictMono d)
    {s : Set ℕ} (hs : ∀ n, Nat.pair n (y n) ∈ s) (hh : (s ∩ block d f).Finite) :
    EventuallyLE f (Cichon.hull y) := by
  let v (n : ℕ) := Nat.pair (d n) (y (d n))
  have hv : Function.Injective v := fun _ _ e => hd.injective (Nat.pair_eq_pair.mp e).1
  obtain ⟨N,hN⟩ := (hh.preimage hv.injOn).bddAbove
  refine ⟨d (N+1),fun k hk => ?_⟩
  have gap : ∃ i > N, d i ≤ k ∧ k < d (i+1) := by
    induction k, hk using Nat.le_induction with
    | base => exact ⟨N+1,Nat.lt_succ_self N,le_rfl,hd (Nat.lt_succ_self _)⟩
    | succ k _ ih =>
      obtain ⟨i,hi,hi',hi''⟩ := ih
      rcases (Nat.succ_le_of_lt hi'').eq_or_lt with e | he
      · change k+1 = d (i+1) at e
        rw [e]
        exact ⟨i+1,hi.trans (Nat.lt_succ_self _),le_rfl,hd (Nat.lt_succ_self _)⟩
      · exact ⟨i,hi,hi'.trans (Nat.le_succ _),he⟩
  obtain ⟨i,hi,hi',hi''⟩ := gap
  have hl : Cichon.hull f (d (i+1)) < y (d i) := by
    apply lt_of_not_ge
    intro h
    exact hi.not_ge (hN (show i ∈ v ⁻¹' (s ∩ block d f) from ⟨hs _,i,_,h,rfl⟩))
  exact (Cichon.le_hull f hi''.le).trans (hl.le.trans (Cichon.le_hull y hi'))

/-- Remove exactly the finitely many exceptional blockers. Each row loses
only finitely many points; the residual set avoids every blocker modulo finite. -/
theorem trim {D B : Set (Set ℕ)} {s : Set ℕ} (hd : ADFamily D) (hb : B ⊆ D)
    (hr : ∀ b ∈ B, ∀ n, (row n ∩ b).Finite)
    (hs : InIdeal D s) (hh : ∀ n, (row n ∩ s).Infinite) :
    ∃ t ⊆ s, t ∈ Orthogonal B ∧ ∀ n, (row n ∩ t).Infinite := by
  let E := traces D s ∩ B
  have he : E.Finite := (ideal_traces_finite hd hs).subset inter_subset_left
  refine ⟨s \ ⋃ b ∈ E, b,diff_subset,?_,?_⟩
  · intro b h
    by_cases hi : (s ∩ b).Finite
    · exact hi.subset (fun _ hx => ⟨hx.1.1,hx.2⟩)
    have hb' : b ∈ E := ⟨⟨hb h,hi⟩,h⟩
    apply (finite_empty (α := ℕ)).subset
    exact fun x hx => (hx.1.2 (mem_iUnion₂.mpr ⟨b,hb',hx.2⟩)).elim
  · intro n
    apply ((hh n).diff (he.biUnion fun b h => hr b h.2 n)).mono
    intro x hx
    refine ⟨hx.1.1,hx.1.2,fun h => hx.2 ?_⟩
    obtain ⟨b,hb',hx'⟩ := mem_iUnion₂.mp h
    exact mem_iUnion₂.mpr ⟨b,hb',hx.1.1,hx'⟩

theorem ad {F : Set (ℕ → ℕ)} (d : F → ℕ → ℕ) (hm : ∀ f, StrictMono (d f))
    (ha : ∀ f g, f ≠ g → (range (d f) ∩ range (d g)).Finite) :
    R0.AlmostDisjoint (range (fun f : F => block (d f) f.val) ∪ range cell) := by
  have hi : Function.Injective cell := by
    intro p q h
    obtain ⟨x,hx⟩ := (cell_infinite p).nonempty
    exact cell_unique hx (h ▸ hx)
  refine ⟨(infinite_range_of_injective hi).mono subset_union_right,?_,?_⟩
  · rintro _ (⟨f,rfl⟩ | ⟨p,rfl⟩)
    · exact block_infinite (hm f) _
    · exact cell_infinite p
  · rintro _ (⟨f,rfl⟩ | ⟨p,rfl⟩) _ (⟨g,rfl⟩ | ⟨q,rfl⟩) h
    · exact blocks_ad (hm f) (ha f g (fun e => h (by rw [e]))) _ _
    · rw [inter_comm]
      exact (section_finite (hm f) _ q.1).subset (fun _ hx => ⟨cell_row q hx.1,hx.2⟩)
    · exact (section_finite (hm g) _ p.1).subset (fun _ hx => ⟨cell_row p hx.1,hx.2⟩)
    · apply (finite_empty (α := ℕ)).subset
      exact fun _ hx => (h (congrArg cell (cell_unique hx.1 hx.2))).elim

end TightGrid

open TightGrid

/-- There is always a seed of exactly size 𝔟 whose countably many fixed
positive rows cannot be hit infinitely often by one small set in any AD
extension. The seed itself need not be maximal. -/
theorem tight_obstruction_rows :
    ∃ A : Set (Set ℕ), R0.AlmostDisjoint A ∧ #A = boundingNumber ∧
      ∀ D : Set (Set ℕ), A ⊆ D → ADFamily D →
        (∀ n, ¬ InIdeal D (row n)) ∧
        ¬ ∃ s, InIdeal D s ∧ ∀ n, (row n ∩ s).Infinite := by
  classical
  obtain ⟨F,hf,hb⟩ := (show boundingNumber ∈ unboundedCardinals from
    csInf_mem unboundedCardinals_nonempty)
  obtain ⟨M,hm,he⟩ := spectrum_max.1
  obtain ⟨u⟩ := (Cardinal.le_def F M).mp
    (hb.le.trans ((bounding_le_dominating.trans dominating_le_continuum).trans he.ge))
  let d (f : F) := Nat.nth (u f).val.Mem
  have hi (f : F) : (u f).val.Infinite := hm.1.2.1 _ (u f).property
  have hs (f : F) : StrictMono (d f) := Nat.nth_strictMono (p := (· ∈ (u f).val)) (hi f)
  have hr (f : F) : range (d f) = (u f).val :=
    Nat.range_nth_of_infinite (p := (· ∈ (u f).val)) (hi f)
  have ha (f g : F) (e : f ≠ g) : (range (d f) ∩ range (d g)).Finite := by
    rw [hr,hr]
    exact hm.1.2.2 _ (u f).property _ (u g).property
      (fun h => e (u.injective (Subtype.ext h)))
  let b (f : F) := block (d f) f.val
  have inj : Function.Injective b := by
    intro f g e
    by_contra h
    have ht : (b f ∩ b g).Finite := blocks_ad (hs f) (ha f g h) _ _
    rw [← e,inter_self] at ht
    exact block_infinite (hs f) _ ht
  have hc : #(range b) = boundingNumber := (mk_range_eq b inj).trans hb
  refine ⟨range b ∪ range cell, TightGrid.ad d hs ha, ?_, ?_⟩
  · refine le_antisymm ((mk_union_le _ _).trans ?_)
      (hc.ge.trans (mk_le_mk_of_subset subset_union_left))
    have hcell : #(range cell) ≤ ℵ₀ := by
      apply (mk_range_le (f := cell)).trans
      simp only [mk_prod,lift_id,mk_nat,aleph0_mul_aleph0,le_refl]
    rw [hc,Cardinal.add_eq_left aleph0_lt_boundingNumber.le
      (hcell.trans aleph0_lt_boundingNumber.le)]
  intro D hD hd
  refine ⟨positive hd (subset_union_right.trans hD),?_⟩
  rintro ⟨s,hx,hh⟩
  obtain ⟨t,_,ht,hi'⟩ := trim hd (show range b ⊆ D from subset_union_left.trans hD)
    (by rintro _ ⟨f,rfl⟩ n; exact section_finite (hs f) _ n) hx hh
  have hy (n : ℕ) : ∃ k, Nat.pair n k ∈ t := by
    obtain ⟨_,⟨k,rfl⟩,hk⟩ := (hi' n).nonempty
    exact ⟨k,hk⟩
  choose y hy using hy
  apply hf
  refine ⟨Cichon.hull y,fun f h => ?_⟩
  exact bound_of_selector (hs ⟨f,h⟩) hy (ht (b ⟨f,h⟩) (mem_range_self _))

theorem tight_obstruction :
    ∃ A : Set (Set ℕ), R0.AlmostDisjoint A ∧ #A = boundingNumber ∧
      ∀ D : Set (Set ℕ), A ⊆ D → ¬ Tight D := by
  obtain ⟨A,ha,hb,h⟩ := tight_obstruction_rows
  refine ⟨A,ha,hb,fun D he ht => ?_⟩
  obtain ⟨hp,hn⟩ := h D he ht.1.2
  exact hn (ht.2 row hp)

/-- Generic existence of tight MAD families, Corollary 3.4. -/
theorem tight_generic_iff :
    (∀ A : Set (Set ℕ), R0.AlmostDisjoint A → #A < 𝔠 →
      ∃ D, A ⊆ D ∧ Tight D) ↔ boundingNumber = 𝔠 := by
  constructor
  · intro h
    apply le_antisymm (bounding_le_dominating.trans dominating_le_continuum)
    apply le_of_not_gt
    intro hlt
    obtain ⟨A,ha,hb,ho⟩ := tight_obstruction
    obtain ⟨D,he,hd⟩ := h A ha (hb.trans_lt hlt)
    exact ho D he hd
  · intro h A ha hc
    obtain ⟨D,he,_,ht,_⟩ := tight_separable_extension h ha hc
    exact ⟨D,he,ht⟩

end InfinitaryCombinatorics.MADTheory
