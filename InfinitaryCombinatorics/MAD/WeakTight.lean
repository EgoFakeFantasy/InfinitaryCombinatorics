import InfinitaryCombinatorics.MAD.WeakBookkeeping
import InfinitaryCombinatorics.MAD.Abundance

/-! Raghavan–Steprāns, *On weakly tight families*, Theorem 5, combined with
Mildenberger–Raghavan–Steprāns, Theorem 6. Under 𝔰 ≤ 𝔟 we get complete
separability and weak tightness in the same family (Guzmán, Theorem 13).
Using a constant sequence helps explain the literal containment needed for complete separability. -/
namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants

namespace WeakTower
variable {X : SIndex → Set ℕ} {D : Set (Set ℕ)} {M : Set (Batch X)}

def Meets (s : ℕ → Set ℕ) (A : Set (Set ℕ)) : Prop :=
  (∀ n, ¬ InIdeal A (s n)) →
    ∃ b ∈ A, b ⊆ (⋃ n, s n) ∧ {n | (s n ∩ b).Infinite}.Infinite

theorem solve (st : Stage D M) (hx : PositiveSplitters (range X))
    (hc : ColumnSplitting (range X)) (hsb : R0.splittingNumber ≤ boundingNumber)
    (s : ℕ → Set ℕ) :
    ∃ p, Extends D M p ∧ ∀ A, family D (insert p M) ⊆ A → Meets s A := by
  by_cases hj : ∀ n, ¬ InIdeal (family D M) (s n)
  · obtain ⟨p,b,eq,dis,hi,ho,sub,hit⟩ := column_escape st hx hc hsb s hj
    have he : family D (insert p M) = insert b (family D M) := by
      rw [family_insert,eq,singleton_union]
    exact ⟨p,⟨he.symm ▸ ad_insert_orthogonal st.ad hi ho,separate_insert st.sep dis⟩,
      fun _ h _ => ⟨b,h (he.symm ▸ mem_insert _ _),sub,hit⟩⟩
  exact ⟨skip X,st.skip,fun _ he h' =>
    (hj (fun n hn => h' n (ideal_grow ((family_mono (subset_insert _ _)).trans he) hn))).elim⟩

theorem meet_all (ha : R0.AlmostDisjoint D) (hp : ∀ s, Meets s D) :
    CompletelySeparable D ∧ WeaklyTight D := by
  refine ⟨⟨ha,fun s hs => ?_⟩,⟨ha,fun s hs => ?_⟩⟩
  · obtain ⟨b,hb,hbs,_⟩ := hp (fun _ => s) (fun _ => hs)
    exact ⟨b,hb,hbs.trans (iUnion_subset (fun _ => Subset.rfl))⟩
  obtain ⟨b,hb,_,hi⟩ := hp s hs
  exact ⟨b,inIdeal_of_mem hb,hi⟩

end WeakTower

/-- Any countably infinite AD family can be retained. One member of
the final family, not just a finite union, witnesses every positive request. -/
theorem weakly_tight_separable_extension {D : Set (Set ℕ)}
    (hsb : R0.splittingNumber ≤ boundingNumber)
    (ha : R0.AlmostDisjoint D) (hc : D.Countable) :
    ∃ A, D ⊆ A ∧ WeaklyTight A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 ∧
      ∀ s, WeakTower.Meets s A := by
  obtain ⟨X,hx,hy⟩ := joint_splitters
  have ht : #(ℕ → Set ℕ) ≤ 𝔠 := by
    simp only [mk_arrow,lift_id,mk_set,mk_nat,two_power_aleph0,continuum_power_aleph0,le_refl]
  obtain ⟨A,sub,had,hp⟩ := WeakTower.run X ht WeakTower.Meets ha hc
    (fun s _ st => WeakTower.solve st hx hy hsb s)
  obtain ⟨cs,wt⟩ := WeakTower.meet_all had hp
  exact ⟨A,sub,wt,cs,cs.mad,cs.card,hp⟩

theorem weakly_tight_of_s_le_b (hsb : R0.splittingNumber ≤ boundingNumber) :
    ∃ A, WeaklyTight A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 := by
  obtain ⟨D,hd,hc⟩ := countable_seed
  obtain ⟨A,_,wt,cs,hm,he,_⟩ := weakly_tight_separable_extension hsb hd hc
  exact ⟨A,wt,cs,hm,he⟩

end InfinitaryCombinatorics.MADTheory
