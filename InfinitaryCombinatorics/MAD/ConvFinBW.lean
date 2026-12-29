import InfinitaryCombinatorics.MAD.CantorCompact
import InfinitaryCombinatorics.MAD.ConvCoding

/-!
# The exact Katětov obstruction to positive convergence

Use the existing ideal conv on the rational points of [0,1]. In the
failure direction a *bijection* suffices. The local characterization
keeps every positive restriction of the target ideal.
-/
namespace InfinitaryCombinatorics
open Set Filter Topology Forcing MADTheory

namespace SetIdeal
variable {J : SetIdeal ℕ}

/-- No arbitrary Katětov reduction can survive a positive converging
subsequence of its rational values. -/
theorem CantorFinBW.not_conv (h : CantorFinBW J) (hj : Admissible J) :
    ¬ Katetov Conv.ideal J := by
  rintro ⟨f,hf⟩
  let u (n : ℕ) : Icc (0 : ℝ) 1 := ⟨Conv.val (f n),(f n).property⟩
  obtain ⟨e,_,hp,x,ht⟩ := h.compact_subsequence hj u
  have row : range (f ∘ e) ∈ Conv.rows :=
    ⟨_,rfl,x.val,(continuous_subtypeVal.tendsto x).comp ht⟩
  apply hp
  refine J.subset_small (hf (range (f ∘ e)) (inIdeal_of_mem row)) ?_
  rintro _ ⟨i,rfl⟩
  exact mem_range_self (f := f ∘ e) i

/-- Failure of positive convergence produces a copy of conv. The coding
is injective before the final adjustment on an infinite small set. -/
theorem copy_conv_of_not_cantorFinBW (hj : Admissible J) (h : ¬ CantorFinBW J) :
    CopyBelow Conv.ideal J := by
  unfold CantorFinBW at h
  obtain ⟨c,hc⟩ := not_forall.mp h
  have small (e : ℕ → ℕ) (he : StrictMono e) (x : Sacks.Space)
      (ht : Tendsto (c ∘ e) atTop (𝓝 x)) : J.Small (· ∈ (range e : Set ℕ)) :=
    of_not_not fun hp => hc ⟨range e,hp,x,(cantorConvergesOn_range_iff he).mpr ht⟩
  obtain ⟨f,hf,recover⟩ := Conv.code_sequence c
  have red : KatetovMap Conv.ideal J f := by
    apply katetovMap_generated_of_finite (fun _ fin => hj.finite_small (fin.preimage hf.injOn))
    rintro _ ⟨u,rfl,y,hu⟩
    let R := f ⁻¹' range u
    by_cases hR : R.Finite
    · exact hj.finite_small hR
    let e := Nat.nth (· ∈ R)
    have he : StrictMono e := Nat.nth_strictMono (p := (· ∈ R)) hR
    have er : range e = R := Nat.range_nth_of_infinite (p := (· ∈ R)) hR
    have sub : range (f ∘ e) ⊆ range u := range_subset_iff.mpr fun n =>
      show e n ∈ R from er ▸ mem_range_self n
    obtain ⟨x,hx⟩ := recover e he y (Conv.tendsto_of_range_subset hu (hf.comp he.injective) sub)
    change J.Small (· ∈ R)
    rw [← er]
    exact small e he x hx
  obtain ⟨x,g,hg,ht⟩ := CompactSpace.tendsto_subseq c
  exact red.copyBelow hf (small g hg x ht) (infinite_range_of_injective hg.injective)

theorem cantorFinBW_iff_not_conv (hj : Admissible J) :
    CantorFinBW J ↔ ¬ Katetov Conv.ideal J :=
  ⟨fun h => h.not_conv hj,fun hn => of_not_not fun bad =>
    hn (copy_conv_of_not_cantorFinBW hj bad).kb.katetov⟩

theorem conv_katetov_iff_copy (hj : Admissible J) :
    Katetov Conv.ideal J ↔ CopyBelow Conv.ideal J :=
  ⟨fun hk => copy_conv_of_not_cantorFinBW hj (fun h => h.not_conv hj hk),
    fun h => h.kb.katetov⟩

theorem conv_katetov_iff_kb (hj : Admissible J) :
    Katetov Conv.ideal J ↔ KatetovBlass Conv.ideal J :=
  ⟨fun hk => ((conv_katetov_iff_copy hj).mp hk).kb,KatetovBlass.katetov⟩

theorem hereditaryCantorFinBW_iff_not_conv (hj : Admissible J) :
    HereditaryCantorFinBW J ↔ ∀ Q : Set ℕ, Positive J Q →
      ¬ Katetov Conv.ideal (J.localize (· ∈ Q)) := by
  rw [hereditaryCantorFinBW_iff_localize]
  exact forall_congr' fun Q => forall_congr' fun hQ => cantorFinBW_iff_not_conv
    ⟨(J.localize_isProper_iff Q.Mem).mpr hQ,
      fun n => J.subset_small (hj.2 n) (fun _ h => h.1)⟩

end SetIdeal
end InfinitaryCombinatorics
