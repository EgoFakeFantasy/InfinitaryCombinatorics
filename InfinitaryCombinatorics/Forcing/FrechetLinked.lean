import InfinitaryCombinatorics.Forcing.Reading
import InfinitaryCombinatorics.Forcing.GroundValues

/-! Fréchet-linked subsets and preservation of ground unbounded families.
See arXiv:1809.05004. A single condition witnesses infinitely many hits
for a given sequence. The hits need not be decided in advance. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {P : Type u} [Preorder P]

def FrechetLinked (A : Set P) :=
  ∀ p : ℕ → P, (∀ i, p i ∈ A) → ∃ r, ∀ q ≤ r, ∀ k : ℕ, ∃ i ≥ k, Compatible q (p i)

def SigmaFrechetLinked (P : Type u) [Preorder P] :=
  ∃ A : ℕ → Set P, (∀ j, FrechetLinked (A j)) ∧ ∀ p, ∃ j, p ∈ A j

theorem frechet_iff {A : Set P} : FrechetLinked A ↔
    ∀ p : ℕ → P, (∀ i, p i ∈ A) → (⨅ k, ⨆ i ≥ k, cone (p i)) ≠ ⊥ := by
  constructor
  · intro h p hp
    obtain ⟨r,hr⟩ := h p hp
    have l : cone r ≤ ⨅ k, ⨆ i ≥ k, cone (p i) := by
      refine le_iInf fun k => cone_le_iSup_iff.mpr fun q qr => ?_
      obtain ⟨i,hi,t,tq,tp⟩ := hr q qr k
      exact ⟨t,tq,i,le_iSup_of_le hi (cone_mono tp)⟩
    exact fun e => cone_pos r (bot_unique (l.trans_eq e))
  intro h p hp
  obtain ⟨_,⟨r,rfl⟩,l⟩ := cone_dense.2 _ (h p hp)
  refine ⟨r,fun q qr k => ?_⟩
  obtain ⟨i,hi⟩ := compatible_piece (cone_pos q) ((cone_mono qr).trans
    (l.trans (iInf_le _ k)))
  obtain ⟨ki,pos⟩ := positive_inf_join hi
  exact ⟨i,ki,cone_compat.mp pos⟩

section Real
variable {Q : Type} [Preorder Q] {v : ℕ → ℕ → Completion Q}

theorem FrechetLinked.bound {A : Set Q} (h : FrechetLinked A)
    (hv : PartitionName v) (n : ℕ) :
    ∃ m, ∀ p ∈ A, ∃ a ≤ m, cone p ⊓ v n a ≠ ⊥ := by
  by_contra! bad
  choose p mem miss using bad
  obtain ⟨r,hr⟩ := h p mem
  have l : cone r ≤ ⨆ a, v n a := le_top.trans (hv.1 n).ge
  obtain ⟨q,qr,a,qa⟩ := cone_le_iSup_iff.mp l r le_rfl
  obtain ⟨i,ai,t,tq,tp⟩ := hr q qr a
  exact cone_pos t (bot_unique ((le_inf (cone_mono tp) ((cone_mono tq).trans qa)).trans_eq
    (miss i a ai)))

theorem SigmaFrechetLinked.good (h : SigmaFrechetLinked Q) (hv : PartitionName v) :
    GoodAt EventuallyLE ℵ₁ (rowsValue eventualTest v) := by
  obtain ⟨A,link,cov⟩ := h
  choose g bound using fun j => (link j).bound hv
  refine GoodAt.iff_cover.mpr ⟨range g,range_nonempty _,
    mk_range_le.trans_lt (mk_nat.trans_lt aleph0_lt_aleph_one),fun x hx => ?_⟩
  obtain ⟨k,hk⟩ := positive_join (v := fun k => ⨅ i, event (v i) (eventualTest k x i)) hx
  obtain ⟨_,⟨p,rfl⟩,l⟩ := cone_dense.2 _ hk
  obtain ⟨j,hj⟩ := cov p
  refine ⟨g j,mem_range_self j,k,fun n hn => ?_⟩
  obtain ⟨a,le,pos⟩ := bound j n p hj
  have hit : eventualTest k x n a := event_of_compatible hv pos (l.trans (iInf_le _ n))
  exact (hit hn).trans le

theorem SigmaFrechetLinked.unbounded (h : SigmaFrechetLinked Q)
    {F : Set (ℕ → ℕ)} (hu : Relational.Unbounded EventuallyLE F) (hv : PartitionName v) :
    ∃ x ∈ F, leStar (checkName _ x) v = ⊥ := by
  obtain ⟨x,hx,e⟩ := (h.good hv).unbounded (aleph_one_le_iff.mpr aleph0_lt_boundingNumber) hu
  exact ⟨x,hx,(leStar_ground x hv).trans e⟩

end Real

end InfinitaryCombinatorics.Forcing
