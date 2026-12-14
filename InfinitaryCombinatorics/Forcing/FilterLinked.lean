import InfinitaryCombinatorics.Forcing.FrechetKnaster
import InfinitaryCombinatorics.Invariants.PseudoIntersection
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Filter-linked sets and pseudointersections. Brendle, Cardona and
Mejía, arXiv:1809.05004, Definition 3.1 and Lemma 3.2. On ℕ a proper
filter is free exactly when it refines the tail filter. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

open Filter

variable {P : Type} [Preorder P] {A : Set P} {F : Filter ℕ}

/-- Below a single condition every refinement is compatible with
a positive set of terms. Positivity refers to the ground filter. -/
def FilterLinked (F : Filter ℕ) (A : Set P) :=
  ∀ p : ℕ → P, (∀ i, p i ∈ A) → ∃ r, ∀ q ≤ r, ∃ᶠ i in F, Compatible q (p i)

def UFLinked (A : Set P) :=
  ∀ D : Ultrafilter ℕ, (D : Filter ℕ) ≤ atTop → FilterLinked D A

theorem linked_atTop : FilterLinked atTop A ↔ FrechetLinked A := by
  simp only [FilterLinked,FrechetLinked,frequently_atTop]

theorem FilterLinked.mono {G : Filter ℕ} (l : F ≤ G) (h : FilterLinked F A) :
    FilterLinked G A := by
  intro p hp
  obtain ⟨r,hr⟩ := h p hp
  exact ⟨r,fun q lq => (hr q lq).filter_mono l⟩

theorem UFLinked.filter [F.NeBot] (free : F ≤ atTop) (h : UFLinked A) :
    FilterLinked F A :=
  (h (Ultrafilter.of F) ((Ultrafilter.of_le F).trans free)).mono (Ultrafilter.of_le F)

theorem UFLinked.frechet (h : UFLinked A) : FrechetLinked A :=
  linked_atTop.mp (h.filter le_rfl)

private theorem pseudo [F.NeBot] (free : F ≤ atTop) {S : Set (Set ℕ)}
    (inside : ∀ s ∈ S, s ∈ F) (small : #S < pseudoIntersectionNumber) :
    ∃ b, PseudoIntersection S b := by
  by_contra no
  apply small.not_ge
  apply minimumSize_le (P := PseudoWitness)
  refine ⟨?_,no⟩
  intro T sub fin _
  have mem : (⋂ t ∈ T, t) ∈ F :=
    (biInter_mem fin).mpr (fun t ht => inside _ (sub ht))
  intro finite
  obtain ⟨k,hk⟩ := finite.bddAbove
  obtain ⟨n,hn,lt⟩ := (Eventually.and (show ∀ᶠ n in F, n ∈ ⋂ t ∈ T, t from mem)
    ((eventually_gt_atTop k).filter_mono free)).exists
  exact lt.not_ge (hk hn)

private theorem subsequence {p : ℕ → P} (h : FrechetLinked A) (hp : ∀ i, p i ∈ A)
    {S : Set (Set ℕ)} {b} (hb : PseudoIntersection S b) :
    ∃ r, ∀ q ≤ r, ∀ s ∈ S, ∃ i ∈ s, Compatible q (p i) := by
  let e := risingSelector (fun _ => b) (fun _ => hb.1)
  have mono : StrictMono e := risingSelector_strictMono _ _
  obtain ⟨r,hr⟩ := h (p ∘ e) (fun i => hp _)
  refine ⟨r,fun q l s hs => ?_⟩
  obtain ⟨k,hk⟩ := (hb.2 s hs).bddAbove
  obtain ⟨i,hi,cmp⟩ := hr q l (k+1)
  refine ⟨e i,?_,cmp⟩
  by_contra out
  exact Nat.not_succ_le_self _ (hi.trans ((mono.id_le i).trans
    (hk ⟨risingSelector_mem (fun _ => b) (fun _ => hb.1) i,out⟩)))

theorem filter_linked_iff : FilterLinked F A ↔
    ∀ p : ℕ → P, (∀ i, p i ∈ A) → (⨅ s ∈ F, ⨆ i ∈ s, cone (p i)) ≠ ⊥ := by
  constructor
  · intro h p hp
    obtain ⟨r,hr⟩ := h p hp
    have l : cone r ≤ ⨅ s ∈ F, ⨆ i ∈ s, cone (p i) := by
      refine le_iInf fun s => le_iInf fun hs => cone_le_iSup_iff.mpr fun q qr => ?_
      obtain ⟨i,⟨t,tq,tp⟩,hi⟩ :=
        ((hr q qr).and_eventually (show ∀ᶠ i in F, i ∈ s from hs)).exists
      exact ⟨t,tq,i,le_iSup_of_le hi (cone_mono tp)⟩
    exact fun e => cone_pos r (bot_unique (l.trans_eq e))
  intro h p hp
  obtain ⟨_,⟨r,rfl⟩,l⟩ := cone_dense.2 _ (h p hp)
  refine ⟨r,fun q qr miss => ?_⟩
  let s := {i | ¬ Compatible q (p i)}
  have hs : s ∈ F := miss
  obtain ⟨i,hi⟩ := compatible_piece (cone_pos q) ((cone_mono qr).trans
    (l.trans ((iInf_le _ s).trans (iInf_le _ hs))))
  obtain ⟨mem,pos⟩ := positive_inf_join hi
  exact mem (cone_compat.mp pos)

theorem FrechetLinked.filter_of_generators [F.NeBot] (free : F ≤ atTop)
    {S : Set (Set ℕ)} (gen : F = generate S) (small : #S < pseudoIntersectionNumber)
    (h : FrechetLinked A) : FilterLinked F A := by
  have inside : ∀ s ∈ S, s ∈ F := fun s hs => by rw [gen]; exact GenerateSets.basic hs
  obtain ⟨b,hb⟩ := pseudo free inside small
  have all : PseudoIntersection F.sets b := by
    refine ⟨hb.1,fun s hs => ?_⟩
    rw [gen] at hs
    change GenerateSets S s at hs
    induction hs with
    | basic he => exact hb.2 _ he
    | univ => exact almostSubset_of_subset (subset_univ _)
    | superset _ sub ih => exact ih.trans (almostSubset_of_subset sub)
    | inter _ _ ih1 ih2 => exact ih1.inter ih2
  intro p hp
  obtain ⟨r,hr⟩ := subsequence h hp all
  refine ⟨r,fun q l miss => ?_⟩
  obtain ⟨i,hi,cmp⟩ := hr q l {i | ¬ Compatible q (p i)} miss
  exact hi cmp

theorem FrechetLinked.filter_of_basis [F.NeBot] (free : F ≤ atTop)
    {S : Set (Set ℕ)} (inside : ∀ s ∈ S, s ∈ F)
    (base : ∀ t ∈ F, ∃ s ∈ S, s ⊆ t) (small : #S < pseudoIntersectionNumber)
    (h : FrechetLinked A) : FilterLinked F A := by
  intro p hp
  obtain ⟨_,hb⟩ := pseudo free inside small
  obtain ⟨r,hr⟩ := subsequence h hp hb
  refine ⟨r,fun q l miss => ?_⟩
  obtain ⟨s,hs,sub⟩ := base {i | ¬ Compatible q (p i)} miss
  obtain ⟨i,hi,cmp⟩ := hr q l s hs
  exact sub hi cmp

/-- Extract a predense antichain of obstructions inside any dense set. -/
theorem predense_antichain {D : Set P} (dense : ∀ p, ∃ q ≤ p, q ∈ D) :
    ∃ T ⊆ D, T.Pairwise (fun p q => ¬ Compatible p q) ∧
      ∀ r, ∃ t ∈ T, Compatible r t := by
  classical
  let W : Set (Set P) := {T | T ⊆ D ∧ T.Pairwise (fun p q => ¬ Compatible p q)}
  have chain : ∀ s ⊆ W, IsChain (· ⊆ ·) s → ∃ T ∈ W, ∀ U ∈ s, U ⊆ T := by
    intro s sub h
    refine ⟨⋃₀ s,⟨sUnion_subset fun t ht => (sub ht).1,?_⟩,fun _ ht => subset_sUnion_of_mem ht⟩
    rintro p ⟨U,hU,hp⟩ q ⟨V,hV,hq⟩ ne
    rcases h.total hU hV with l | l
    · exact (sub hV).2 (l hp) hq ne
    exact (sub hU).2 hp (l hq) ne
  obtain ⟨T,maxT⟩ := zorn_subset W chain
  obtain ⟨sub,anti⟩ := maxT.prop
  refine ⟨T,sub,anti,fun r => ?_⟩
  obtain ⟨q,l,hq⟩ := dense r
  by_contra! miss
  have out (t) (ht : t ∈ T) : ¬ Compatible q t := by
    rintro ⟨p,pq,pt⟩
    exact miss t ht ⟨p,pq.trans l,pt⟩
  have mem : insert q T ∈ W := by
    refine ⟨insert_subset hq sub,?_⟩
    rintro a (rfl|ha) b (rfl|hb) ne
    · exact (ne rfl).elim
    · exact out b hb
    · exact fun ⟨p,pa,pb⟩ => out a ha ⟨p,pb,pa⟩
    exact anti ha hb ne
  exact out q (maxT.le_of_ge mem (subset_insert _ _) (mem_insert _ _)) ⟨q,le_rfl,le_rfl⟩

theorem FrechetLinked.filter_of_pcc [F.NeBot] (free : F ≤ atTop)
    (cc : ∀ T : Set P, T.Pairwise (fun p q => ¬ Compatible p q) →
      #T < pseudoIntersectionNumber) (h : FrechetLinked A) : FilterLinked F A := by
  intro p hp
  by_contra none
  let d (q : P) := {i | ¬ Compatible q (p i)}
  have dense (r : P) : ∃ q ≤ r, q ∈ {q | d q ∈ F} := by
    by_contra! miss
    exact none ⟨r,fun q l => miss q l⟩
  obtain ⟨T,sub,anti,pred⟩ := predense_antichain dense
  have inside : ∀ s ∈ d '' T, s ∈ F := by
    rintro _ ⟨q,hq,rfl⟩
    exact sub hq
  obtain ⟨_,hb⟩ := pseudo free inside (mk_image_le.trans_lt (cc T anti))
  obtain ⟨r,hr⟩ := subsequence h hp hb
  obtain ⟨t,ht,q,qr,qt⟩ := pred r
  obtain ⟨i,miss,u,uq,ui⟩ := hr q qr _ (mem_image_of_mem d ht)
  exact miss ⟨u,uq.trans qt,ui⟩

theorem uf_iff_frechet_of_pcc
    (cc : ∀ T : Set P, T.Pairwise (fun p q => ¬ Compatible p q) →
      #T < pseudoIntersectionNumber) : UFLinked A ↔ FrechetLinked A :=
  ⟨UFLinked.frechet,fun h _ free => h.filter_of_pcc free cc⟩

theorem CCC.uf_iff_frechet (cc : CCC P) : UFLinked A ↔ FrechetLinked A :=
  uf_iff_frechet_of_pcc fun T anti =>
    (lt_aleph_one_iff.mpr (le_aleph0_iff_set_countable.mpr (cc T anti))).trans_le pseudo_bounds.1


end InfinitaryCombinatorics.Forcing
