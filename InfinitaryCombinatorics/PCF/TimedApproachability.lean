import InfinitaryCombinatorics.PCF.TimedLevels

/-!
# Timed guessing on approachable points

The ambient cardinal is the length of the list. At a successor this is
definitionally the local principle G. At a regular limit, approachability
is needed only on the points of cofinality ℵ₁, modulo a nonstationary set.
-/

namespace InfinitaryCombinatorics.PCF
open Set Cardinal Ordinal PcfProject
universe u
variable {ν χ : Cardinal.{u}}

/-- One list of countably infinite sets with a strictly earlier hit
for each cofinal test of order type ω₁ on the designated club. -/
def TimedG (ν : Cardinal.{u}) : Prop :=
  ∃ (D : Point ν → Set (Point ν)) (C : Set (Point ν)),
    (∀ i, #(D i) = ℵ₀) ∧ IsClub C ∧
    ∀ γ ∈ C, Order.cof (Iio γ) = ℵ₁ →
      ∀ w, ShelahGuessing.CofinalIn w γ → typeLT w = (ℵ₁ : Cardinal.{u}).ord →
        ∃ i < γ, #(D i ∩ w : Set (Point ν)) = ℵ₀

theorem timedG_succ : TimedG (Order.succ χ) ↔ ShelahGuessing.G χ := Iff.rfl

variable (reg : ν.IsRegular) (lim : Order.IsSuccLimit ν) (high : ℵ₁ < ν)
  (quiet : ∀ L < ν, L.IsSingular → L.ord.cof = ℵ₁ → ¬ IsStationary (highCountablePp L))

include reg lim high quiet

theorem TimedG.of_early {E : Point ν → Point ν → Set (Point ν)}
    (width : ∀ ξ p, #(E ξ p) ≤ ℵ₁) {B : Set (Point ν)} (club : IsClub B)
    (requests : ∀ γ ∈ B, Order.cof (Iio γ) = ℵ₁ → EarlyApproximation E γ) :
    TimedG ν := by
  have hn := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt reg
    (aleph0_lt_aleph_one.trans high)
  obtain ⟨D,C,hD,hC,hit⟩ := timed_g_of_approximation reg lim high quiet E width
  exact ⟨D,_,hD,hC.inter hn club,fun γ hγ cf => hit γ hγ.1 cf (requests γ hγ.2 cf)⟩

/-- Approachability on the single cofinality class suffices. -/
theorem TimedG.of_approachabilitySmall
    (small : ApproachabilitySmall {γ : Point ν | Order.cof (Iio γ) = ℵ₁}) :
    TimedG ν := by
  obtain ⟨A,_,C,hC,approach⟩ := small
  obtain ⟨B,hB,tail⟩ := Timed.length_tail reg high
  have hn := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt reg
    (aleph0_lt_aleph_one.trans high)
  refine TimedG.of_early reg lim high quiet (rankEntries_width A) (hC.inter hn hB) ?_
  rintro γ ⟨hγ,hγ'⟩ cf
  exact (approach γ hγ cf).early (aleph0_lt_aleph_one.trans_eq cf.symm)
    ((congrArg Cardinal.ord cf).trans_lt (tail γ hγ'))

theorem TimedG.of_approachability (ap : Approachability (Point ν)) : TimedG ν := by
  obtain ⟨A,bdd,C,hC,app⟩ := ap
  exact TimedG.of_approachabilitySmall reg lim high quiet
    ⟨A,bdd,C,hC,fun γ hγ _ => app γ hγ⟩

/-- At a regular limit the order type bound is local to each request.
There is no common bound on lengths or widths below ν. -/
theorem TimedG.of_thin_lists {F : Point ν → Set (Set (Point ν))}
    (width : ∀ y ∈ StrictLimitPoints (univ : Set (Point ν)), #(F y) < ν)
    {B : Set (Point ν)} (club : IsClub B)
    (rows : ∀ γ ∈ B, Order.cof (Iio γ) = ℵ₁ →
      ∃ S, ShelahGuessing.CofinalIn S γ ∧ typeLT S < typeLT (Iio γ) ∧
        ∀ y < γ, y ∈ StrictLimitPoints S → S ∩ Iio y ∈ F y) :
    TimedG ν := by
  have hu := aleph0_lt_aleph_one.trans high
  have hn := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt reg hu
  obtain ⟨A,C,hC,read⟩ := early_of_thin_lists reg hu width
  refine TimedG.of_early reg lim high quiet (rankEntries_width A) (hC.inter hn club) ?_
  rintro γ ⟨hγ,hγ'⟩ cf
  obtain ⟨S,cof,short,cuts⟩ := rows γ hγ' cf
  exact read γ hγ (aleph0_lt_aleph_one.trans_eq cf.symm) S cof short cuts

variable (fail : ¬ TimedG ν)
include fail

/-- Every fixed approximation scheme misses stationarily many points.
The stationary set may depend on the scheme. -/
theorem stationary_not_early {E : Point ν → Point ν → Set (Point ν)}
    (width : ∀ ξ p, #(E ξ p) ≤ ℵ₁) :
    IsStationary {γ : Point ν | Order.cof (Iio γ) = ℵ₁ ∧ ¬ EarlyApproximation E γ} := by
  by_contra bad
  obtain ⟨B,club,disj⟩ := not_isStationary_iff.mp bad
  apply fail
  refine TimedG.of_early reg lim high quiet width club ?_
  intro γ hγ cf
  by_contra miss
  exact Set.disjoint_left.mp disj ⟨cf,miss⟩ hγ

theorem stationary_not_short_approach {P : Point ν → Set (Set (Point ν))}
    (small : SmallLevels P) :
    IsStationary {γ : Point ν | Order.cof (Iio γ) = ℵ₁ ∧ ¬ ShortApproach P γ} := by
  have hu := aleph0_lt_aleph_one.trans high
  have hn := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt reg hu
  obtain ⟨A,C,hC,read⟩ := small.early_of_short reg hu
  have stat := stationary_not_early reg lim high quiet fail (rankEntries_width A)
  intro B hB
  obtain ⟨γ,⟨cf,miss⟩,hγ,hγ'⟩ := stat (hB.inter hn hC)
  exact ⟨γ,⟨cf,fun h => miss (read γ hγ' (aleph0_lt_aleph_one.trans_eq cf.symm) h)⟩,hγ⟩

theorem stationary_not_approachable (A : Point ν → Set (Point ν)) :
    IsStationary {γ : Point ν | Order.cof (Iio γ) = ℵ₁ ∧ ¬ Approachable A γ} := by
  have hn := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt reg
    (aleph0_lt_aleph_one.trans high)
  obtain ⟨C,hC,tail⟩ := Timed.length_tail reg high
  have stat := stationary_not_early reg lim high quiet fail (rankEntries_width A)
  intro B hB
  obtain ⟨γ,⟨cf,miss⟩,hγ,hγ'⟩ := stat (hB.inter hn hC)
  refine ⟨γ,⟨cf,fun app => miss (app.early ?_ ?_)⟩,hγ⟩
  · exact aleph0_lt_aleph_one.trans_eq cf.symm
  exact (congrArg Cardinal.ord cf).trans_lt (tail γ hγ')

/-- For any coherent sequence the full order type occurs stationarily
often on cofinality ℵ₁. No assumption about threads is used. -/
theorem stationary_full_coherent {A : Point ν → Set (Point ν)} (h : CoherentClubs A) :
    IsStationary {γ : Point ν | Order.cof (Iio γ) = ℵ₁ ∧ typeLT (A γ) = typeLT (Iio γ)} := by
  apply (stationary_not_early reg lim high quiet fail (rankEntries_width A)).mono
  rintro γ ⟨cf,miss⟩
  have large := aleph0_lt_aleph_one.trans_eq cf.symm
  have sub := (h.1 γ (ShelahGuessing.limit_of_cof large.le)).1
  let f (x : A γ) : Iio γ := ⟨x.val,sub x.property⟩
  have mono : StrictMono f := fun _ _ hlt => hlt
  have le : typeLT (A γ) ≤ typeLT (Iio γ) :=
    Ordinal.type_le_iff'.mpr ⟨⟨⟨f,mono.injective⟩,mono.lt_iff_lt⟩⟩
  exact ⟨cf,le.eq_of_not_lt fun lt => miss (early_of_coherent_clubs h large lt)⟩

end InfinitaryCombinatorics.PCF
