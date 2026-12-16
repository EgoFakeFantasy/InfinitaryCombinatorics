import InfinitaryCombinatorics.PCF.SpectralHitting

/-!
# The ideal of sparse contacts

A pair relation is negligible if, after restricting its first coordinate
to some generator of ν, fewer than μ distinct labels in Λ still support
their own vertical sections. Both the generator and the exceptional
labels may depend on the pair relation.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {μ ν θ : Cardinal.{u}} {G : X → Set I} {Λ : Set Cardinal.{u}}

/-- The spectral intersection filter at ν with the fewer-than-μ
exceptions removed. No progressivity is imposed on b. -/
def spectralContactIdeal (a : I → Cardinal.{u}) (b : X → Cardinal.{u})
    (hμ : ℵ₀ ≤ μ) (hν : ∃ T, Generates a ν T)
    (Λ : Set Cardinal.{u}) : Ideal (I × X) where
  Small R := ∃ T, Generates a ν T ∧ ∃ E : Set Cardinal.{u}, #E < lift.{u+1} μ ∧
    ∀ x, b x ∈ Λ → OnSupport a {i | R (i,x) ∧ i ∈ T} (b x) → b x ∈ E
  empty_small := by
    obtain ⟨T,hT⟩ := hν
    refine ⟨T,hT,∅,?_,fun _ _ ⟨U,_,h,_⟩ =>
      (h (U.subset_small U.empty_small fun _ e => e.1)).elim⟩
    rw [mk_eq_zero_iff.mpr (by infer_instance)]
    have hω : ℵ₀ ≤ lift.{u+1} μ := by simpa only [lift_aleph0] using lift_le.{u+1}.mpr hμ
    exact aleph0_pos.trans_le hω
  subset_small := by
    rintro R S ⟨T,hT,E,lt,all⟩ sub
    exact ⟨T,hT,E,lt,fun x h p => all x h (p.mono (fun _ q => ⟨sub _ q.1,q.2⟩))⟩
  union_small := by
    rintro R S ⟨T,hT,E,lt,all⟩ ⟨W,hW,F,lt',all'⟩
    have hω : ℵ₀ ≤ lift.{u+1} μ := by simpa only [lift_aleph0] using lift_le.{u+1}.mpr hμ
    have meet : Generates a ν (T ∩ W) := hT.replace
      ((belowIdeal a _).subset_small (hT.unique_mod hW).1
        (fun _ h => ⟨h.1,fun p => h.2 ⟨h.1,p⟩⟩))
      ((belowIdeal a _).subset_small hT.small inter_subset_left)
    refine ⟨_,meet,E ∪ F,(mk_union_le _ _).trans_lt (add_lt_of_lt hω lt lt'),?_⟩
    rintro x hx ⟨U,hu,h,ht⟩
    by_cases p : U.Small (· ∈ {i | R (i,x) ∧ i ∈ T})
    · refine Or.inr (all' x hx ⟨U,hu,fun q => h (U.subset_small (U.union_small p q) ?_),ht⟩)
      intro i hi
      exact hi.1.imp (fun t => ⟨t,hi.2.1⟩) (fun t => ⟨t,hi.2.2⟩)
    exact Or.inl (all x hx ⟨U,hu,p,ht⟩)

/-- Every small contact neighbourhood may be avoided simultaneously
exactly when every generator still has many labels in the designated set. -/
theorem spectralContactIdeal.proper_iff (hμ : ℵ₀ ≤ μ)
    (hν : ∃ T, Generates a ν T) (all : Λ ⊆ range b) :
    (spectralContactIdeal a b hμ hν Λ).IsProper ↔
    ∀ T, Generates a ν T → lift.{u+1} μ ≤ #↥(Λ ∩ {x | OnSupport a T x} : Set _) := by
  constructor
  · intro h T ht
    by_contra! lt
    exact h ⟨_,ht,_,lt,fun _ p q => ⟨p,q.mono (fun _ t => t.2)⟩⟩
  rintro many ⟨T,ht,E,lt,sub⟩
  apply lt.not_ge
  apply (many T ht).trans
  apply mk_le_mk_of_subset
  intro x hx
  obtain ⟨y,rfl⟩ := all hx.1
  exact sub y hx.1 (hx.2.mono (fun _ h => ⟨trivial,h⟩))

end InfinitaryCombinatorics.PCF
