import InfinitaryCombinatorics.PCF.StationaryRelay
import InfinitaryCombinatorics.PCF.ReflectedTerminalCover
import InfinitaryCombinatorics.PCF.CountableFullRows
import InfinitaryCombinatorics.PCF.ReceiverClub
import InfinitaryCombinatorics.PCF.PrescribedStation

/-!
# The low hat in Claim 2 cannot swallow a cofinal part of a higher finite row
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C D E S H T X : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d a m n : ℕ}
  {i p j : Point δ}

/-- No local tcf or unique address is assumed. A hypothetical cofinal
part supplies its own tail law. The original global spectrum bound
gives a lower bound on that law, not its exact value. -/
theorem CutRowData.no_cofinal_low_hat (h : CutRowData k μ G C)
    (hm : τ < finStep (k i) (n+1)) :
    i ∉ StrictLimitPoints {j ∈ C | (j,n+1) ∈ G τ} := by
  intro hx
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) hx)
  obtain ⟨K,hK⟩ := prefix_cut_exists hx
  obtain ⟨ρ,_,hv⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => n))
    (fun t => finStep_regular (h.aleph t) n) hK.ultra
  have hw := hK.enlarge (show {j ∈ C | (j,n+1) ∈ G τ} ⊆ C from fun _ x => x.1)
  have hlo := hw.pure h.singular h.aleph h.below h.continuous h.strict hl
    (h.continuous.singular h.strict hl h.uncountable (h.large i)) h.rows n hv
  have he : K.Eventually fun j => (j,n+1) ∈ G τ :=
    K.eventually_mono hK.sites fun _ x => x.1.2
  exact hm.not_ge (hlo.trans (pairedRow_le_of_generator h.aleph h.size h.system hK.ultra hv he))

theorem CutRowData.no_cofinal_earlier_row (h : CutRowData k μ G C)
    (hm : m < n+1) :
    i ∉ StrictLimitPoints {j ∈ C | (j,n+1) ∈ G (finStep (k i) m)} :=
  h.no_cofinal_low_hat (finStep_strictMono _ hm)

end InfinitaryCombinatorics.PCF
