import InfinitaryCombinatorics.MAD.ShelahSteprans

/-!
# Finite selections from the Shelah–Steprāns property

Brendle–Guzmán–Hrušák–Raghavan, *Combinatorial properties of MAD
families*, arXiv:2206.14936, Definition 21 and Proposition 22.
Use disjoint finite subfamilies of the original AD family as supports.
A finite choice for row n can then be made with at most n+1 blocks.
-/

namespace InfinitaryCombinatorics
open Set
namespace SetIdeal

/-- Canjar's finite-block selection, not a forcing assertion. -/
def FinCanjar (J : SetIdeal ℕ) : Prop :=
  ∀ X : ℕ → Set (Set ℕ), (∀ n, FinPositive J (X n)) →
    ∃ Y : ℕ → Set (Set ℕ), (∀ n, (Y n).Finite ∧ Y n ⊆ X n) ∧
      FinPositive J (⋃ n, Y n)

/-- Definition 21(2), in the finite-set lift of the ideal. -/
def FinHurewicz (J : SetIdeal ℕ) : Prop :=
  ∀ X : ℕ → Set (Set ℕ), (∀ n, FinPositive J (X n)) →
    ∃ Y : ℕ → Set (Set ℕ), (∀ n, (Y n).Finite ∧ Y n ⊆ X n) ∧
      ∀ D : Set ℕ, D.Infinite → FinPositive J (⋃ n ∈ D, Y n)

variable {J : SetIdeal ℕ}

theorem FinHurewicz.canjar (h : FinHurewicz J) : FinCanjar J := by
  intro X hx
  obtain ⟨Y,hy,hD⟩ := h X hx
  exact ⟨Y,hy,by simpa using hD univ infinite_univ⟩

/-- Every small set is avoided by a whole selected block in every
sufficiently late row. The threshold may depend on the small set. -/
theorem finHurewicz_iff :
    FinHurewicz J ↔ ∀ X : ℕ → Set (Set ℕ), (∀ n, FinPositive J (X n)) →
      ∃ Y : ℕ → Set (Set ℕ), (∀ n, (Y n).Finite ∧ Y n ⊆ X n) ∧
        ∀ b : Set ℕ, J.Small (· ∈ b) → ∃ k : ℕ, ∀ n ≥ k, ∃ s ∈ Y n, Disjoint s b := by
  constructor
  · intro h X hx
    obtain ⟨Y,hy,hD⟩ := h X hx
    refine ⟨Y,hy,fun b hb => ?_⟩
    let D := {n | ¬ ∃ s ∈ Y n, Disjoint s b}
    have fin : D.Finite := by
      by_contra inf
      obtain ⟨s,hs,hd⟩ := (hD D inf).2 b hb
      obtain ⟨n,hn,hs⟩ := mem_iUnion₂.mp hs
      exact hn ⟨s,hs,hd⟩
    obtain ⟨k,hk⟩ := fin.bddAbove
    exact ⟨k+1,fun n hn => Classical.byContradiction (fun m =>
      Nat.not_succ_le_self _ (hn.trans (hk (show n ∈ D from m))))⟩
  intro h X hx
  obtain ⟨Y,hy,hb⟩ := h X hx
  refine ⟨Y,hy,fun D hD => ⟨?_,?_⟩⟩
  · intro s hs
    obtain ⟨n,_,hs⟩ := mem_iUnion₂.mp hs
    exact (hx n).1 s ((hy n).2 hs)
  intro b small
  obtain ⟨k,hk⟩ := hb b small
  obtain ⟨n,hn,gt⟩ := not_subset.mp (show ¬ D ⊆ Iic k from
    fun sub => hD ((finite_le_nat k).subset sub))
  obtain ⟨s,hs,hd⟩ := hk n (lt_of_not_ge gt).le
  exact ⟨s,mem_iUnion₂.mpr ⟨n,hn,hs⟩,hd⟩

end SetIdeal

namespace MADTheory
open SetIdeal
variable {A : Set (Set ℕ)} {X : ℕ → Set (Set ℕ)}

/-- One finite support carries a block of every row above each cutoff. -/
def Carries (A : Set (Set ℕ)) (X : ℕ → Set (Set ℕ)) (H : Set (Set ℕ)) : Prop :=
  H.Finite ∧ H ⊆ A ∧ ∀ n k : ℕ, ∃ s ∈ X n, s ⊆ (⋃₀ H) \ Iic k

theorem fresh_support (h : SS A) (hx : ∀ n, FinPositive (generatedIdeal A) (X n))
    {G : Set (Set ℕ)} (fg : G.Finite) (sub : G ⊆ A) :
    ∃ H, Carries A X H ∧ Disjoint H G := by
  have sm : InIdeal A (⋃₀ G) := by
    refine ⟨G,fg,sub,almostSubset_of_subset ?_⟩
    rw [sUnion_eq_biUnion]
  let Y (i : ℕ × ℕ) := {s ∈ X i.1 | Disjoint s (⋃₀ G ∪ Iic i.2)}
  have hy (i : ℕ × ℕ) : FinPositive (generatedIdeal A) (Y i) :=
    (hx i.1).avoid (sm.union (inIdeal_of_finite _ (finite_le_nat i.2)))
  obtain ⟨b,hb,hsel⟩ := (ss_iff_generated.mp h).select Y hy
  obtain ⟨H,fh,hs,ht⟩ := (show InIdeal A b from hb)
  obtain ⟨l,hl⟩ := ht.bddAbove
  refine ⟨H \ G,⟨fh.diff, diff_subset.trans hs,fun n k => ?_⟩,disjoint_sdiff_left⟩
  obtain ⟨s,⟨hs,hd⟩,sb⟩ := hsel (n,max k l)
  refine ⟨s,hs,fun i hi => ?_⟩
  have out := disjoint_left.mp hd hi
  have low : ¬ i ≤ max k l := fun m => out (Or.inr m)
  have mem : i ∈ ⋃ a ∈ H, a := by
    by_contra m
    exact low ((hl ⟨sb hi,m⟩).trans (le_max_right _ _))
  obtain ⟨a,ha,hi⟩ := mem_iUnion₂.mp mem
  exact ⟨⟨a,⟨ha,fun ag => out (Or.inl ⟨a,ag,hi⟩)⟩,hi⟩,
    fun m => low (m.trans (le_max_left _ _))⟩

theorem disjoint_supports (h : SS A) (hx : ∀ n, FinPositive (generatedIdeal A) (X n)) :
    ∃ H : ℕ → Set (Set ℕ), (∀ i, Carries A X (H i)) ∧ Pairwise (fun i j => Disjoint (H i) (H j)) := by
  haveI : Std.Symm (fun x y : Set (Set ℕ) => Disjoint x y) := ⟨fun _ _ h => h.symm⟩
  apply exists_seq_of_forall_finset_exists' (Carries A X) Disjoint
  intro F hF
  have fin := F.finite_toSet.sUnion (fun z hz => (hF z hz).1)
  have sub : ⋃₀ (F : Set (Set (Set ℕ))) ⊆ A := by
    rintro _ ⟨z,hz,ha⟩
    exact (hF z hz).2.1 ha
  obtain ⟨H,hh,hd⟩ := fresh_support h hx fin sub
  exact ⟨H,hh,fun z hz => hd.symm.mono_left (subset_sUnion_of_mem hz)⟩

/-- Some support does not share any generator with a given small set.
The finite intersection with its union uses almost disjointness. -/
theorem finite_on_support (ha : ADFamily A) {H : ℕ → Set (Set ℕ)}
    (hH : ∀ i, Carries A X (H i)) (hd : Pairwise (fun i j => Disjoint (H i) (H j)))
    {b : Set ℕ} (hb : InIdeal A b) : ∃ i, (b ∩ ⋃₀ H i).Finite := by
  obtain ⟨G,hg,sub,almost⟩ := hb
  have good : ∃ i, Disjoint (H i) G := by
    by_contra! bad
    choose a ha hb using fun i => not_disjoint_iff.mp (bad i)
    have inj : Function.Injective a := by
      intro i j e
      exact Classical.byContradiction fun ne => disjoint_left.mp (hd ne) (ha i) (e.symm ▸ ha j)
    exact (infinite_range_of_injective inj) (hg.subset (range_subset_iff.mpr hb))
  obtain ⟨i,hi⟩ := good
  have fin := hg.biUnion (fun a ag => (hH i).1.biUnion (fun c ch =>
    ha.2 a (sub ag) c ((hH i).2.1 ch) (fun e => disjoint_left.mp hi (e.symm ▸ ch) ag)))
  refine ⟨i,(almost.union fin).subset ?_⟩
  rintro n ⟨hn,c,hc,nc⟩
  by_cases m : n ∈ ⋃ a ∈ G, a
  · obtain ⟨a,ag,na⟩ := mem_iUnion₂.mp m
    exact Or.inr (mem_iUnion₂.mpr ⟨a,ag,mem_iUnion₂.mpr ⟨c,hc,na,nc⟩⟩)
  exact Or.inl ⟨hn,m⟩

/-- A triangular selection: a fixed column avoids any prescribed small
set on every sufficiently late row. -/
theorem ss_columns (h : SS A) (ha : ADFamily A)
    (hx : ∀ n, FinPositive (generatedIdeal A) (X n)) :
    ∃ t : ℕ → ℕ → Set ℕ, (∀ i n, t i n ∈ X n) ∧
      ∀ b, InIdeal A b → ∃ i k, ∀ n ≥ k, Disjoint (t i n) b := by
  obtain ⟨H,hH,hd⟩ := disjoint_supports h hx
  choose t ht hs using fun i n => (hH i).2.2 n n
  refine ⟨t,ht,fun b hb => ?_⟩
  obtain ⟨i,fin⟩ := finite_on_support ha hH hd hb
  obtain ⟨k,hk⟩ := fin.bddAbove
  refine ⟨i,k,fun n hn => disjoint_left.mpr ?_⟩
  intro x hxt hxb
  exact (hs i n hxt).2 ((hk ⟨hxb,(hs i n hxt).1⟩).trans hn)

end MADTheory

/-- BGHR Proposition 22. Maximality also follows from SS in the
infinite-family convention, so it need not be assumed separately. -/
theorem SS.finHurewicz {A : Set (Set ℕ)} (h : SS A) (ha : ADFamily A) :
    SetIdeal.FinHurewicz (generatedIdeal A) := by
  apply SetIdeal.finHurewicz_iff.mpr
  intro X hx
  obtain ⟨t,ht,hd⟩ := MADTheory.ss_columns h ha hx
  refine ⟨fun n => (fun i => t i n) '' Iic n,fun n => ⟨(finite_le_nat n).image _,?_⟩,?_⟩
  · rintro s ⟨i,_,rfl⟩
    exact ht i n
  intro b hb
  obtain ⟨i,k,h⟩ := hd b hb
  exact ⟨max i k,fun n hn => ⟨t i n,⟨i,le_trans (le_max_left _ _) hn,rfl⟩,
    h n (le_trans (le_max_right _ _) hn)⟩⟩

end InfinitaryCombinatorics
