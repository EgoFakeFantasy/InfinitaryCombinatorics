import InfinitaryCombinatorics.PCF.SpectralFiniteReserve

/-!
# The atom product of a first cohort

The size bound is on singleton restrictions relative to this one
cohort. Labels outside the cohort are not counted in those singletons.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I X : Type u} {Y : Type v} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : Y → Cardinal.{u}} {μ ν θ δ : Cardinal.{u}} {G : X → Set I} {C : Y → Set X}
  {T : Set I} {Λ : Set Cardinal.{u}}

/-- A rank that is isolated on some actual supporting set among
the labels first appearing at this cut. -/
def FirstAtom (a : I → Cardinal.{u}) (μ ν : Cardinal.{u}) : Prop :=
  SpectralAtom a {θ | FirstTrace a μ θ} ν

theorem FirstAtom.trace (h : FirstAtom a μ ν) : FirstTrace a μ ν := h.1

/-- Enumerate the relative atoms in the original universe. The list is
progressive even if the full spectrum is not. -/
theorem first_atom_list (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hi : ℵ₀ ≤ #I) (width : #{ν // FirstAtom a μ ν} ≤ lift.{u+1} μ) :
    ∃ (X : Type u) (b : X → Cardinal.{u}), #X ≤ μ ∧
      (∀ x, FirstAtom a μ (b x)) ∧ (∀ ν, FirstAtom a μ ν → ν ∈ range b) := by
  classical
  letI : Infinite I := aleph0_le_mk_iff.mp hi
  obtain ⟨k,_,hk,_⟩ := progressive_enumeration hr hp
  choose t ht using fun x : {ν // FirstAtom a μ ν} =>
    (hk _).mp (x.property.trace.possible hr)
  let X := range t
  let b (x : X) := k x.val
  have full (x : X) : FirstAtom a μ (b x) := by
    obtain ⟨z,h⟩ := x.property
    change FirstAtom a μ (k x.val)
    rw [← h,ht]
    exact z.property
  have size : #X ≤ μ := by
    apply (lift_le.{u+1,u}).mp
    refine le_trans ?_ width
    rw [← lift_id'.{u,u+1} #{ν // FirstAtom a μ ν}]
    exact mk_range_le_lift
  exact ⟨X,b,size,full,fun ν h => ⟨⟨t ⟨ν,h⟩,mem_range_self _⟩,ht _⟩⟩

/-- Recover the whole first cohort from the atom product. No
hypothesis is made on spectra of bounded prefixes. -/
theorem first_reserve_of_atoms
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (hi : ℵ₀ ≤ #I)
    (size : #X ≤ μ) (full : ∀ x, FirstAtom a μ (b x))
    (cover : ∀ ν, FirstAtom a μ ν → ν ∈ range b)
    (rank : RankBound {ν | Possible b ν})
    (sys : HasSpectralSystem b) : SpectralReserve a {ν | FirstTrace a μ ν} := by
  have ok (x) := (full x).trace.possible hr
  have high (x) := (full x).trace.1
  have live (ν) (h : FirstTrace a μ ν) : Possible b ν := by
    obtain ⟨U,hu,_,ht⟩ := (h.2.1.return_atoms (Λ := {θ | FirstTrace a μ θ})
      h hr hp hi ok cover).onSupport
    exact ⟨(h.possible hr).1,U,hu,ht⟩
  refine ⟨rank.mono fun ν h => live ν h,fun sep => ?_⟩
  obtain ⟨G,hg,light⟩ := sparse_cofinal_rows hr hp size high ok
    (fun x => (full x).trace.2.2)
  obtain ⟨F,gf,tr⟩ := light.partial_transfer hr hp hi sep ok hg
  exact tr.lift_atoms hr hp hi ok (fun x => size.trans_lt (high x))
    (fun _ h => h.possible hr) cover gf sys

end InfinitaryCombinatorics.PCF
