import InfinitaryCombinatorics.MAD.BlockRows
import Mathlib.Order.Preorder.Finite

/-!
# Minimal finite profiles for residual block width

A profile records the inclusion-minimal nonempty family whose members
all contribute more than the width left outside the family. Distinct
profiles overlap only finitely often for an almost disjoint family.
Avoiding these profiles preserves growth after every finite removal.
-/

namespace InfinitaryCombinatorics.MADTheory.BlockRows
open Set

/-- Minimality refers to the same block, with the residual width
recomputed for each smaller family. -/
def profile (C : ℕ → Set ℕ) (Y D : Set ℕ) (F : Set (Set ℕ)) : Set ℕ :=
  {n ∈ D | F.Nonempty ∧
    (∀ e ∈ F, ((Y \ ⋃₀ F) ∩ C n).ncard < (Y ∩ e ∩ C n).ncard) ∧
    ∀ G ⊂ F, G.Nonempty →
      ¬ ∀ e ∈ G, ((Y \ ⋃₀ G) ∩ C n).ncard < (Y ∩ e ∩ C n).ncard}

variable {C : ℕ → Set ℕ} {Y D E : Set ℕ} {A F G : Set (Set ℕ)}

theorem profile_subset : profile C Y D F ⊆ D := fun _ h => h.1

/-- Away from finitely many blocks, a member outside G contributes
entirely to the residual width of G. -/
private theorem finite_excess (ha : ADFamily A) (hc : ∀ n, (C n).Finite)
    (hl : ∀ i, {n | i ∈ C n}.Finite) (hg : G.Finite) (ga : G ⊆ A)
    {e : Set ℕ} (he : e ∈ A) (out : e ∉ G) :
    {n | ((Y \ ⋃₀ G) ∩ C n).ncard < (Y ∩ e ∩ C n).ncard}.Finite := by
  have fin : (e ∩ ⋃₀ G).Finite := by
    apply (hg.biUnion fun a h => ha.2 e he a (ga h) (fun eq => out (eq.symm ▸ h))).subset
    rintro i ⟨m,a,h,t⟩
    exact mem_iUnion₂.mpr ⟨a,h,m,t⟩
  apply (fin.biUnion fun i _ => hl i).subset
  intro n hn
  by_contra miss
  have sub : Y ∩ e ∩ C n ⊆ (Y \ ⋃₀ G) ∩ C n := fun i m =>
    ⟨⟨m.1.1,fun u => miss (mem_iUnion₂.mpr ⟨i,⟨m.1.2,u⟩,m.2⟩)⟩,m.2⟩
  exact (ncard_le_ncard sub ((hc n).subset inter_subset_right)).not_gt hn

theorem profile_inter_finite (ha : ADFamily A) (hc : ∀ n, (C n).Finite)
    (hl : ∀ i, {n | i ∈ C n}.Finite) (hf : F.Finite) (fa : F ⊆ A)
    (hg : G.Finite) (ga : G ⊆ A) (ne : F ≠ G) :
    (profile C Y D F ∩ profile C Y D G).Finite := by
  by_cases fg : F ⊆ G
  · exact finite_empty.subset fun _ h => (h.2.2.2.2 F
      ⟨fg,fun gf => ne (Subset.antisymm fg gf)⟩ h.1.2.1 h.1.2.2.1).elim
  by_cases gf : G ⊆ F
  · exact finite_empty.subset fun _ h => (h.1.2.2.2 G
      ⟨gf,fun fg => ne (Subset.antisymm fg gf)⟩ h.2.2.1 h.2.2.2.1).elim
  obtain ⟨e,ef,eg⟩ := not_subset.mp fg
  obtain ⟨a,ag,af⟩ := not_subset.mp gf
  apply ((finite_excess (Y := Y) ha hc hl hg ga (fa ef) eg).union
    (finite_excess (Y := Y) ha hc hl hf fa (ga ag) af)).subset
  intro n h
  rcases le_total ((Y \ ⋃₀ G) ∩ C n).ncard ((Y \ ⋃₀ F) ∩ C n).ncard with le | le
  · exact Or.inl (le.trans_lt (h.1.2.2.1 e ef))
  · exact Or.inr (le.trans_lt (h.2.2.2.1 a ag))

private theorem minimal_subfamily (hf : F.Finite) (P : Set (Set ℕ) → Prop) (h : P F) :
    ∃ G ⊆ F, P G ∧ ∀ H ⊂ G, ¬ P H := by
  have fin : {G | G ⊆ F ∧ P G}.Finite := hf.powerset.subset fun _ m => m.1
  obtain ⟨G,⟨sub,good⟩,least⟩ := fin.exists_minimal ⟨F,Subset.rfl,h⟩
  exact ⟨G,sub,good,fun _ lt m => lt.2 (least ⟨lt.1.trans sub,m⟩ lt.1)⟩

/-- Removing one fewer member adds at most the width of that member. -/
private theorem width_erase (hc : ∀ n, (C n).Finite) (Y : Set ℕ)
    (G : Set (Set ℕ)) (e : Set ℕ) (n : ℕ) :
    ((Y \ ⋃₀ (G \ {e})) ∩ C n).ncard ≤
      ((Y \ ⋃₀ G) ∩ C n).ncard + (Y ∩ e ∩ C n).ncard := by
  have sub : (Y \ ⋃₀ (G \ {e})) ∩ C n ⊆ ((Y \ ⋃₀ G) ∩ C n) ∪ (Y ∩ e ∩ C n) := by
    intro i hi
    by_cases m : i ∈ e
    · exact Or.inr ⟨⟨hi.1.1,m⟩,hi.2⟩
    refine Or.inl ⟨⟨hi.1.1,?_⟩,hi.2⟩
    rintro ⟨a,ha,t⟩
    exact hi.1.2 ⟨a,⟨ha,fun eq : a = e => m (eq ▸ t)⟩,t⟩
  exact (ncard_le_ncard sub ((hc n).subset
    (union_subset inter_subset_right inter_subset_right))).trans (ncard_union_le _ _)

theorem residual_of_avoid_profiles (grow : grows C Y D) (sub : E ⊆ D)
    (hc : ∀ n, (C n).Finite)
    (avoid : ∀ F : Set (Set ℕ), F.Finite → F ⊆ A → F.Nonempty →
      (E ∩ profile C Y D F).Finite) : Residual C A Y E := by
  intro F hf fa
  by_contra bad
  obtain ⟨G,gf,fail,least⟩ := minimal_subfamily hf
    (fun G => ¬ grows C (Y \ ⋃₀ G) E) bad
  have hg := hf.subset gf
  have ne : G.Nonempty := by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty,sUnion_empty,sdiff_empty] at fail
    exact fail fun r => (grow r).subset fun _ m => ⟨sub m.1,m.2⟩
  obtain ⟨r,inf⟩ := not_forall.mp fail
  let Q := {H | H ⊆ G ∧ H.Nonempty}
  have qfin : Q.Finite := hg.powerset.subset fun _ m => m.1
  have profiles : (⋃ H ∈ Q, E ∩ profile C Y D H).Finite :=
    qfin.biUnion fun H h => avoid H (hg.subset h.1) (h.1.trans (gf.trans fa)) h.2
  -- Every proper subfamily has growing residual width by minimality.
  let loss (e : Set ℕ) := {n ∈ E | ((Y \ ⋃₀ (G \ {e})) ∩ C n).ncard ≤ r + r}
  have few (e) (he : e ∈ G) : (loss e).Finite := by
    have good : grows C (Y \ ⋃₀ (G \ {e})) E :=
      not_not.mp (least _ (sdiff_singleton_ssubset.mpr he))
    exact good (r + r)
  apply inf
  apply (profiles.union (hg.biUnion few)).subset
  intro n hn
  apply or_iff_not_imp_right.mpr
  intro miss
  have large (e) (he : e ∈ G) :
      ((Y \ ⋃₀ G) ∩ C n).ncard < (Y ∩ e ∩ C n).ncard := by
    by_contra no
    apply miss
    exact mem_iUnion₂.mpr ⟨e,he,hn.1,(width_erase hc Y G e n).trans
      (Nat.add_le_add hn.2 ((le_of_not_gt no).trans hn.2))⟩
  obtain ⟨H,hg',⟨nonempty,wide⟩,minimal⟩ := minimal_subfamily hg
    (fun H => H.Nonempty ∧ ∀ e ∈ H, ((Y \ ⋃₀ H) ∩ C n).ncard < (Y ∩ e ∩ C n).ncard)
    ⟨ne,large⟩
  exact mem_iUnion₂.mpr ⟨H,⟨hg',nonempty⟩,hn.1,sub hn.1,nonempty,wide,
    fun L lt hl h => minimal L lt ⟨hl,h⟩⟩

end InfinitaryCombinatorics.MADTheory.BlockRows
