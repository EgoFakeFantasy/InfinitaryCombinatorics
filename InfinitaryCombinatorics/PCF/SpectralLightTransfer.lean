import InfinitaryCombinatorics.PCF.SpectralTailLifting
import InfinitaryCombinatorics.PCF.SpectralLocalLoad

/-!
# A partial table from light columns

Only the requested rows need the incidence bound. All possible
thresholds are tested, whether or not they appear among the rows.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I X : Type u} {Y : Type v} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : Y → Cardinal.{u}} {μ ν θ δ : Cardinal.{u}} {G : X → Set I} {C : Y → Set X}
  {T : Set I} {Λ : Set Cardinal.{u}}

private theorem partial_tail_table
    (hr : ∀ i, (a i).IsRegular) (hd : δ.IsRegular)
    (hi : #I < δ) (hp : ∀ i, δ < a i)
    (sep : ∀ θ, θ.IsRegular → ∃ ρ < θ, ∀ ν, Possible a ν → ν < θ → ν ≤ ρ)
    (hb : ∀ x, Possible a (b x))
    (gen : ∀ x, Generates a (b x) (G x)) (light : LightIncidence a G) :
    ∃ B : X → Set I, (∀ x, Generates a (b x) (B x)) ∧ SpectralTransfer a b B := by
  classical
  have prog (i) := hi.trans (hp i)
  rcases isEmpty_or_nonempty I with empty | non
  · refine ⟨G,gen,?_⟩
    intro U p η ν hu
    exact (hu.isProper (U.subset_small U.empty_small fun i _ => isEmptyElim i)).elim
  obtain ⟨k,_,hk,_⟩ := progressive_enumeration hr prog
  choose t ht using fun x : {ν // Possible a ν} => (hk _).mp x.property
  let D := range t
  let d (y : D) := k y.val
  have inj : Function.Injective d := by
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ e
    have eq : x = y := Subtype.ext ((ht x).symm.trans (e.trans (ht y)))
    exact Subtype.ext (congrArg t eq)
  have all (ν) (h : Possible a ν) : ν ∈ range d :=
    ⟨⟨t ⟨ν,h⟩,mem_range_self _⟩,ht _⟩
  have ok (y : D) : Possible a (d y) := (hk _).mpr (mem_range_self _)
  have sp : SeparatedRanks d := by
    intro θ hθ
    obtain ⟨ρ,hρ,cap⟩ := sep θ hθ
    exact ⟨ρ,hρ,fun y => cap _ (ok y)⟩
  choose T hT using fun y => progressive_generator hr prog (ok y)
  have cost (y) : (belowIdeal a (Order.succ (d y))).Small (· ∈ (spectralExcess a b G (T y))) := by
    apply (belowIdeal a _).subset_small (belowIdeal a _).empty_small
    intro i e
    exact (e.2.not_gt ((mk_le_mk_of_subset
      (show spectralColumn a b G (T y) i ⊆ {x | i ∈ G x} from fun _ h => h.2)).trans_lt
        (light i))).elim
  obtain ⟨B,hB,tests⟩ := sp.tests hr hd hi hp inj ok hT gen cost
  refine ⟨B,hB,SpectralExpansionBound.transfer ?_ hr prog hb⟩
  intro ν h
  obtain ⟨y,rfl⟩ := all ν h
  exact tests y

/-- The product may contain its smallest allowed factor. -/
theorem LightIncidence.partial_transfer (light : LightIncidence a G)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (hi : ℵ₀ ≤ #I)
    (sep : ∀ θ, θ.IsRegular → ∃ ρ < θ, ∀ ν, Possible a ν → ν < θ → ν ≤ ρ)
    (hb : ∀ x, Possible a (b x)) (gen : ∀ x, Generates a (b x) (G x)) :
    ∃ B : X → Set I, (∀ x, Generates a (b x) (B x)) ∧ SpectralTransfer a b B := by
  let δ := Order.succ #I
  let S := {i | δ < a i}
  let c (i : S) := a i.val
  let Y := {x | Possible c (b x)}
  let A (y : Y) : Set S := Subtype.val ⁻¹' G y.val
  have hs (i) := (mk_set_le S).trans_lt (hp i)
  have inc : LightIncidence c A := by
    intro i
    exact (mk_le_of_injective
      (f := fun y : {y // i ∈ A y} => (⟨y.val.val,y.property⟩ : {x // i.val ∈ G x}))
      (fun _ _ h => by
        have e := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext e))).trans_lt (light i)
  apply lift_spectral_tail (S := S) hr hp hb (fun i h =>
    (le_of_not_gt h).antisymm (Order.succ_le_of_lt (hp i)))
  apply partial_tail_table (a := c) (fun i => hr _) (isRegular_succ hi)
    ((mk_set_le S).trans_lt (Order.lt_succ _)) (fun i => i.property) _
    (fun y : Y => y.property) (fun y => (gen y.val).comap Subtype.val hr (fun i => hs i)) inc
  intro θ h
  obtain ⟨ρ,lo,cap⟩ := sep θ h
  exact ⟨ρ,lo,fun ν p => cap ν (possible_of_possible hr hs
    (fun i : S => possible_coordinate a hr i.val) p)⟩

end InfinitaryCombinatorics.PCF
