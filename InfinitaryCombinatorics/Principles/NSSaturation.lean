import InfinitaryCombinatorics.Principles.Diamond
import InfinitaryCombinatorics.Filters.Saturation

/-! The saturation threshold under stationary diamond. The guessed
sets live inside S, so the same threshold holds after restriction. -/
namespace InfinitaryCombinatorics
open Set Cardinal SetIdeal
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] [NoMaxOrder X] {S : Set X}

theorem DiamondOn.saturation_iff (hd : DiamondOn S) (hc : Order.cof X ≠ ℵ₀)
    (T : Set X) (hst : S ⊆ T) (κ : Cardinal.{u}) :
    Saturated ((PcfProject.nonstationaryIdeal X hc).localize (· ∈ T)) κ ↔ 2 ^ #X < κ := by
  let J := PcfProject.nonstationaryIdeal X hc
  constructor
  · intro h
    obtain ⟨F,_,hp,hb⟩ := hd.stationary_antichain
    have e : AntichainMod (J.localize (· ∈ T)) F := by
      constructor
      · intro A
        have p := (Stationary.positive_iff hc _).mpr (hp A).2
        exact fun l => p (J.subset_small (show J.Small (· ∈ (F A ∩ T : Set X)) from l)
          (fun _ hx => ⟨hx,hst ((hp A).1 hx)⟩))
      · intro A B hn
        obtain ⟨y,hy⟩ := hb A B hn
        obtain ⟨z,hz⟩ := exists_gt y
        refine ⟨Ici z,PcfProject.isClub_Ici z,?_⟩
        exact fun _ hx he => (hz.trans_le hx).not_ge (hy he.1)
    exact mk_set.symm.trans_lt (h F e)
  · exact fun h _ f e => ((mk_le_of_injective e.injective).trans_eq mk_set).trans_lt h

theorem DiamondOn.ns_saturation_iff (hd : DiamondOn S) (hc : Order.cof X ≠ ℵ₀)
    (κ : Cardinal.{u}) :
    Saturated (PcfProject.nonstationaryIdeal X hc) κ ↔ 2 ^ #X < κ := by
  have e : (PcfProject.nonstationaryIdeal X hc).localize (fun _ => True) =
      PcfProject.nonstationaryIdeal X hc := by
    apply PcfProject.Ideal.ext
    intro s
    change (PcfProject.nonstationaryIdeal X hc).Small (fun x => s x ∧ True) ↔ _
    simp
  rw [← e]
  exact hd.saturation_iff hc univ (subset_univ _) κ

end InfinitaryCombinatorics
