import InfinitaryCombinatorics.PCF.GapAddressSplit

/-!
# The countable omission or a global simultaneous gap pattern
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
theorem SplitAtGap.stationary_sites (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hh : PcfProject.Stationary {i | SplitAtGap k b G C Q T S g V i}) :
    PcfProject.Stationary S := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  intro A hA
  obtain ⟨i,⟨_,_,_,D,_,href,_⟩,ha⟩ := hh _ (strictLimitPoints_isClub hcf hA.isCofinal)
  obtain ⟨j,hj,hja⟩ := href _ (initial_club_at_accumulation hA ha)
  exact ⟨j.val,hj.1,hja⟩

/-- Either actual omissions already occur stationarily often at
countable cofinality, or a *single* shifted set works simultaneously
below stationary many genuinely omitted cuts. It is the domain S
which is stationary, not its image in the gaps. -/
theorem RecurrentPrefixTower.stationary_gap_laws (q : RecurrentPrefixTower k μ G E Q T V b)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hq : Q ⊆ E) (ht : T ⊆ C) :
    PcfProject.Stationary {i ∈ T | Order.cof (Iio i) = ℵ₀ ∧ b i ∉ range (horizontalRow k 0)} ∨
    ∃ S g, PcfProject.Stationary S ∧ GapAddresses k b T S g ∧ Disjoint (g '' S) T ∧
      PcfProject.Stationary {i | SplitAtGap k b G C Q T S g V i} := by
  rcases q.countable_alternative hd h.uncountable with hbad | ⟨A,hs,hA,he⟩
  · exact Or.inl hbad
  obtain ⟨g,p⟩ := q.gap_addresses h hs he
  have hh := p.split_stationary q h hd hq ht hA hs he
  exact Or.inr ⟨_,g,SplitAtGap.stationary_sites hd h.uncountable hh,p,p.off,hh⟩

end InfinitaryCombinatorics.PCF
