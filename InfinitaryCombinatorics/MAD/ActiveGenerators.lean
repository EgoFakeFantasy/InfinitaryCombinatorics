import InfinitaryCombinatorics.MAD.ModuloPPlus

/-!
# Removing generators already in the ideal

Keeping just the positive members of a family preserves the generated
ideal and all supports. For an ordinary almost disjoint family, the
remaining members are almost disjoint modulo any admissible ideal.
-/

namespace InfinitaryCombinatorics.MADTheory

open Set SetIdeal

variable {X : Type*}

/-- To contain the generated ideal it suffices to contain the base ideal
and each generator. -/
theorem generatedMod_le_iff {J K : SetIdeal X} {A : Set (Set X)} :
    PcfProject.Ideal.Le (generatedMod J A) K ↔
      PcfProject.Ideal.Le J K ∧ SmallFamily K A := by
  refine ⟨fun h => ⟨fun s hs => h s (le_generatedMod J A s hs),
    fun a ha => h _ (generatedMod_mem J ha)⟩,?_⟩
  rintro ⟨hle,hA⟩ s ⟨q,hq,t,ht⟩
  have small := (K.finset_small_iff t (fun (a : A) x => x ∈ a.val)).mpr
    (fun a _ => hA _ a.property)
  exact K.subset_small (K.union_small (hle q hq) small) ht

theorem generatedMod_active (J : SetIdeal X) (A : Set (Set X)) :
    generatedMod J {a ∈ A | Positive J a} = generatedMod J A := by
  let B := {a ∈ A | Positive J a}
  have left : PcfProject.Ideal.Le (generatedMod J B) (generatedMod J A) :=
    generatedMod_le_iff.mpr ⟨le_generatedMod J A,fun _ h => generatedMod_mem J h.1⟩
  have right : PcfProject.Ideal.Le (generatedMod J A) (generatedMod J B) := by
    refine generatedMod_le_iff.mpr ⟨le_generatedMod J B,?_⟩
    intro a ha
    by_cases hs : J.Small (· ∈ a)
    · exact le_generatedMod J B _ hs
    · exact generatedMod_mem J (show a ∈ B from ⟨ha,hs⟩)
  exact PcfProject.Ideal.ext fun s => ⟨left s,right s⟩

theorem supportMod_active (J : SetIdeal X) (A : Set (Set X)) (s : Set X) :
    supportMod J {a ∈ A | Positive J a} s = supportMod J A s := by
  ext a
  exact ⟨fun h => ⟨h.1.1,h.2⟩,
    fun h => ⟨⟨h.1,fun hs => h.2 (J.subset_small hs fun _ hx => hx.2)⟩,h.2⟩⟩

theorem adMod_active_of_pairwise {J : SetIdeal X} {A : Set (Set X)}
    (h : A.Pairwise fun a b => J.Small (· ∈ (a ∩ b : Set X))) :
    ADMod J {a ∈ A | Positive J a} :=
  ⟨fun _ ha => ha.2,fun _ ha _ hb ne => h ha.1 hb.1 ne⟩

theorem adMod_active {J : SetIdeal X} {A : Set (Set X)}
    (hj : Admissible J) (ha : ADFamily A) : ADMod J {a ∈ A | Positive J a} := by
  apply adMod_active_of_pairwise
  intro a ham b hbm ne
  have fin := ha.2 a ham b hbm ne
  have small := (J.finset_small_iff fin.toFinset (fun x y => y ∈ ({x} : Set X))).mpr
    (fun x _ => hj.2 x)
  exact J.subset_small small fun x hx => ⟨x,fin.mem_toFinset.mpr hx,rfl⟩

end InfinitaryCombinatorics.MADTheory
