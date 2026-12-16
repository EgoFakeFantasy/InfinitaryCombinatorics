import InfinitaryCombinatorics.PCF.RelativeCutGenerators

/-!
# Ordering prescribed scale cuts beyond a given index
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I : Type u} {J : Ideal I} {A : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {s : Point τ → Section A} {g : ℕ → I → Ordinal.{u}} {z : ℕ → Point τ}

/-- We select in order, not by intersecting stationary sets. -/
theorem stationary_cut_list (ht : τ.IsRegular) {T : ℕ → Set (Point τ)}
    (hs : ∀ r, PcfProject.Stationary (T r)) (x : Point τ) :
    ∃ z, StrictMono z ∧ (∀ r, x < z r) ∧ ∀ r, z r ∈ T r := by
  letI := Cardinal.noMaxOrder ht.aleph0_le
  have step (r : ℕ) (y : Point τ) : ∃ z ∈ T r, y < z := by
    obtain ⟨w,hw⟩ := exists_gt y
    obtain ⟨z,hz,hzw⟩ := stationary_meets_club (hs r) (isClub_Ici w)
    exact ⟨z,hz,hw.trans_le hzw⟩
  choose f hf hlt using step
  let z : ℕ → Point τ := Nat.rec (f 0 x) (fun n y => f (n+1) y)
  have hi : StrictMono z := strictMono_nat_of_lt_succ fun n => hlt (n+1) (z n)
  refine ⟨z,hi,fun r => (hlt 0 x).trans_le (hi.monotone (Nat.zero_le r)),?_⟩
  rintro (_|r)
  · exact hf 0 x
  exact hf (r+1) (z r)

noncomputable section

def sectionOrd (F : Section A) (i : I) : Ordinal.{u} :=
  (Ordinal.ToType.mk.symm (F i)).val

end

end InfinitaryCombinatorics.PCF
