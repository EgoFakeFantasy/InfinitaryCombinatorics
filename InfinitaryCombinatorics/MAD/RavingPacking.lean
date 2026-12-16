import InfinitaryCombinatorics.MAD.Raving
import InfinitaryCombinatorics.MAD.Tight

/-!
# Packing universal γ-sequences over countable approximations

The diagonal step of Brendle–Guzmán–Hrušák–Raghavan,
arXiv:2206.14936, Proposition 34, and Chodounský–Guzmán,
*Indestructibility of ideals and MAD families*, Proposition 74.
An empty block is permitted, as are finitely many empty rows;
the selected union must not automatically be inserted as an
infinite generator.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Cardinal Invariants

variable {A B : Set (Set ℕ)} {X : ℕ → Set (Set ℕ)}

/-- The set on which a packed response is supported. -/
def rowSupport (X : ℕ → Set (Set ℕ)) := ⋃ n, ⋃₀ X n

/-- Choose the whole blocks, eventually avoiding each old member.
No chain condition, forcing axiom or AD assumption is needed here. -/
theorem gamma_pack (hc : A.Countable) (ha : A.Nonempty)
    (hx : UniversalGamma (generatedIdeal A) X) :
    ∃ b ⊆ rowSupport X, b ∈ Orthogonal A ∧
      {n | ¬ ∃ s ∈ X n, s ⊆ b}.Finite := by
  classical
  obtain ⟨e,he⟩ := hc.exists_eq_range ha
  let C (i : ℕ) := ⋃ a ∈ e '' Iic i, a
  have small (i) : InIdeal A (C i) :=
    ⟨_, (finite_Iic i).image e, he.symm ▸ image_subset_range _ _, AlmostSubset.refl _⟩
  have bound (i) : ∃ m, ∀ n, m < n → ∃ s ∈ X n, Disjoint s (C i) := by
    obtain ⟨m,hm⟩ := (hx.2 (C i) (small i)).bddAbove
    exact ⟨m,fun _ hn => by_contra fun bad => hn.not_ge (hm bad)⟩
  choose m hm using bound
  let k (n : ℕ) := Nat.findGreatest (fun i => m i < n) n
  have chooseBlock (n : ℕ) : ∃ s : Set ℕ, s.Finite ∧ s ⊆ rowSupport X ∧
      (m (k n) < n → s ∈ X n ∧ Disjoint s (C (k n))) := by
    by_cases good : m (k n) < n
    · obtain ⟨s,hs,hd⟩ := hm _ _ good
      exact ⟨s,hx.1 n s hs,fun _ h => mem_iUnion.mpr ⟨n,⟨s,hs,h⟩⟩,fun _ => ⟨hs,hd⟩⟩
    exact ⟨∅,finite_empty,empty_subset _,fun h => (good h).elim⟩
  choose t tf ts th using chooseBlock
  refine ⟨⋃ n, t n,iUnion_subset ts,?_,(finite_Iic (m 0)).subset ?_⟩
  · intro a mem
    obtain ⟨i,rfl⟩ := he ▸ mem
    apply ((finite_Iic (max i (m i))).biUnion (fun n _ => tf n)).subset
    rintro x ⟨hx,ha⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    refine mem_iUnion₂.mpr ⟨n,?_,hn⟩
    apply mem_Iic.mpr
    apply le_of_not_gt
    intro lt
    obtain ⟨hi,hm'⟩ := max_lt_iff.mp lt
    have hle : i ≤ k n := Nat.le_findGreatest (P := fun j => m j < n) hi.le hm'
    have ok : m (k n) < n := Nat.findGreatest_spec (P := fun j => m j < n) hi.le hm'
    exact disjoint_left.mp (th n ok).2 hn (mem_iUnion₂.mpr
      ⟨e i,mem_image_of_mem _ (show i ∈ Iic (k n) from hle),ha⟩)
  intro n bad
  apply mem_Iic.mpr
  apply le_of_not_gt
  intro hn
  have ok : m (k n) < n := Nat.findGreatest_spec (P := fun j => m j < n) (Nat.zero_le _) hn
  exact bad ⟨_,(th _ ok).1,subset_iUnion _ n⟩

theorem gamma_mono (sub : A ⊆ B) (hx : UniversalGamma (generatedIdeal B) X) :
    UniversalGamma (generatedIdeal A) X :=
  ⟨hx.1,fun b hb => hx.2 b (ideal_grow sub hb)⟩

/-- A packed response is either finite (already small) or an actual
member. In both cases it lies inside the union of the input rows. -/
def Packed (A : Set (Set ℕ)) (X : ℕ → Set (Set ℕ)) : Prop :=
  ∃ b ⊆ rowSupport X, (b.Finite ∨ b ∈ A) ∧ {n | ¬ ∃ s ∈ X n, s ⊆ b}.Finite

theorem packed_small (h : Packed A X) :
    ∃ b, InIdeal A b ∧ {n | ¬ ∃ s ∈ X n, s ⊆ b}.Finite := by
  obtain ⟨b,_,hb,hit⟩ := h
  exact ⟨b,hb.elim (inIdeal_of_finite A) inIdeal_of_mem,hit⟩

theorem gamma_step (X : ℕ → Set (Set ℕ)) (B : Set (Set ℕ)) (hb : R0.AlmostDisjoint B)
    (hc : B.Countable) : ∃ b, ADFamily (insert b B) ∧ ∀ D, insert b B ⊆ D →
      UniversalGamma (generatedIdeal D) X → Packed D X := by
  obtain ⟨a,ha⟩ := hb.1.nonempty
  have old : ADFamily (insert a B) := by rw [insert_eq_of_mem ha];exact hb.2
  by_cases test : UniversalGamma (generatedIdeal B) X
  · obtain ⟨b,sub,ho,hit⟩ := gamma_pack hc hb.1.nonempty test
    rcases b.finite_or_infinite with fin | inf
    · exact ⟨a,old,fun _ _ _ => ⟨b,sub,Or.inl fin,hit⟩⟩
    exact ⟨b,ad_insert_orthogonal hb.2 inf ho,fun _ ext _ =>
      ⟨b,sub,Or.inr (ext (mem_insert _ _)),hit⟩⟩
  exact ⟨a,old,fun _ ext h => (test (gamma_mono ((subset_insert _ _).trans ext) h)).elim⟩

end InfinitaryCombinatorics.MADTheory
