import InfinitaryCombinatorics.Forcing.EDTreeFusion
import InfinitaryCombinatorics.MAD.SacksTight

/-!
# Sacks preservation for strongly MAD families of functions

Use real perfect conditions and a second fusion of relatively clopen
cells. This gives single-step strong indestructibility (Raghavan,
*Maximal almost disjoint families of functions*, Definition 26), not
the elementary-submodel assertion of Theorem 52.
-/

namespace InfinitaryCombinatorics.Forcing.Sacks
open Set MADTheory EDNames

theorem ed_reading (w : ℕ → ℕ → ℕ → Algebra) (p : Algebra) (nz : p ≠ ⊥) :
    ∃ J : Type, Countable J ∧ Nonempty J ∧ Nonempty (EDNames.Reading p w J) := by
  obtain ⟨_,⟨P,rfl⟩,lp⟩ := cone_dense.2 _ nz
  let bits (m : ℕ) := w m.unpair.1 m.unpair.2.unpair.1 m.unpair.2.unpair.2
  obtain ⟨q,hq,read⟩ := cell_reading P bits
  have co := (cone_mono hq).trans lp
  refine ⟨Cell q,inferInstance,Cell.inhabited q,
    ⟨⟨fun u => cone u.cond,fun u => cone_pos _,fun u => (cone_mono u.sub).trans co,
      fun v u => v.cond ≤ u.cond,?_,?_⟩⟩⟩
  · intro u i n m
    simpa only [bits,Nat.unpair_pair] using read u (Nat.pair i (Nat.pair n m))
  intro d hit
  obtain ⟨r,l,win⟩ := Cell.realize d hit
  exact ⟨cone r,(cone_mono l).trans co,cone_pos r,win⟩

theorem preserves_strong_ed {F : Set (ℕ → ℕ)} (h : StronglyMADED F) :
    Preserved Algebra F :=
  preserved_of_readings h ed_reading

theorem preserves_tight_ed {F : Set (ℕ → ℕ)} (h : TightED F) :
    TreePreserved Algebra F :=
  treePreserved_of_readings h ed_reading

theorem preserves_maximal_ed {F : Set (ℕ → ℕ)} (h : StronglyMADED F)
    {v : ℕ → ℕ → Algebra} (hv : PartitionName v) :
    (⨅ f : F, tailValue different (checkName Algebra f.val) v) = ⊥ :=
  (preserves_strong_ed h).maximal hv

end InfinitaryCombinatorics.Forcing.Sacks
