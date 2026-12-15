import InfinitaryCombinatorics.PCF.SpectralAtomCut
import InfinitaryCombinatorics.PCF.StrongGenerators

/-!
# Restart at a strictly higher threshold

A bad cohort either has too many atoms or it produces another
progressive product of ranks all strictly above this cut.
The new spectrum is contained in the old one.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I X : Type u} {Y : Type v} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : Y → Cardinal.{u}} {μ ν θ δ : Cardinal.{u}} {G : X → Set I} {C : Y → Set X}
  {T : Set I} {Λ : Set Cardinal.{u}}

/-- We propagate both the separation and the nesting conclusion. -/
def SpectralComplete (a : I → Cardinal.{u}) : Prop :=
  RankBound {ν | Possible a ν} ∧ HasSpectralSystem a

/-- Separation for a finite product. -/
theorem spectral_complete_finite [Finite I]
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) : SpectralComplete a := by
  refine ⟨?_,spectral_full hr hp ((Set.finite_range a).inter_of_left _)⟩
  intro θ h
  have sub : {ν | Possible a ν} ⊆ range a :=
    fun ν p => (finite_possible_iff a hr ν).mp p
  have cap := spectrum_bounded_of_card hr hp (mk_le_mk_of_subset sub) h
  exact ⟨_,cap,fun ν p low => le_csSup
    (show BddAbove {ν | Possible a ν ∧ ν < θ} from ⟨θ,fun _ h => h.2.le⟩) ⟨p,low⟩⟩

/-- A failed reserve for a first cohort. When there are finitely
many exceptional cuts, one such failed reserve must exist. -/
def UnpaidCut (a : I → Cardinal.{u}) (μ : Cardinal.{u}) : Prop :=
  WideTrace a μ ∧ ¬SpectralReserve a {ν | FirstTrace a μ ν}

theorem unpaid_cut_of_incomplete
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (finite : {μ | WideTrace a μ}.Finite) (bad : ¬SpectralComplete a) :
    ∃ μ, UnpaidCut a μ := by
  rcases finite_or_infinite I with hf|hinf
  · exact (bad (spectral_complete_finite hr hp)).elim
  by_contra! hn
  have r := reserve_of_wide hr hp (aleph0_le_mk _) finite
    (fun μ w => by_contra fun h => hn μ ⟨w,h⟩)
  exact bad ⟨r.1,r.system hr hp⟩

/-- The new index size is at most the cut; the rank values are
exactly the relative atoms of that first cohort. -/
theorem UnpaidCut.restart (bad : UnpaidCut a μ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (width : #{ν // FirstAtom a μ ν} ≤ lift.{u+1} μ) :
    ∃ (X : Type u) (b : X → Cardinal.{u}), #X ≤ μ ∧
      (∀ x, FirstAtom a μ (b x)) ∧ (∀ ν, FirstAtom a μ ν → ν ∈ range b) ∧
      (∀ x, #X < b x) ∧ (∀ ν, Possible b ν → Possible a ν) ∧
      ¬SpectralComplete b := by
  rcases finite_or_infinite I with hf|hinf
  · exact (bad.1.1.infinite (Set.finite_range _)).elim
  have hi := aleph0_le_mk I
  obtain ⟨X,b,size,full,hit⟩ := first_atom_list hr hp hi width
  have hx (x) := size.trans_lt (full x).trace.1
  refine ⟨X,b,size,full,hit,hx,
    fun ν => possible_of_progressive hr hp (fun x => (full x).trace.possible hr) hx,?_⟩
  rintro ⟨r,s⟩
  exact bad.2 (first_reserve_of_atoms hr hp hi size full hit r s)

end InfinitaryCombinatorics.PCF
