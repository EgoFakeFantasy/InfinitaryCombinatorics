import InfinitaryCombinatorics.PCF.SpectralAtoms

/-!
# A representation over each particular trace

The same list works simultaneously on every restriction. It need
not be progressive for the bounded-support equivalence.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I X : Type u} {Y : Type v} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : Y → Cardinal.{u}} {μ ν θ δ : Cardinal.{u}} {G : X → Set I} {C : Y → Set X}
  {T : Set I} {Λ : Set Cardinal.{u}}

/-- Return in the selected family on the atom labels actually seen in T.
It is not enough to return on the global list without restricting it. -/
theorem OnSupport.return_atoms (h : OnSupport a T ν) (high : ν ∈ Λ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (hi : ℵ₀ ≤ #I)
    (hb : ∀ x, Possible a (b x)) (cover : ∀ θ, SpectralAtom a Λ θ → θ ∈ range b) :
    SmallOn b #I {x | OnSupport a T (b x)} ν := by
  have ok : Possible a ν := by
    have reg := ((possible_restrict_iff hr T).mpr h).1
    obtain ⟨U,hu,_,ht⟩ := h
    exact ⟨reg,U,hu,ht⟩
  apply (smallOn_iff_meets_generators hr hp hi hb ok _).mpr
  intro S hs
  have both := (h.split S).resolve_right fun p =>
    hs.not_on_compl hr hp (p.mono (fun _ hi => hi.2))
  obtain ⟨θ,atom,supp⟩ := both.atom high hr hp
  obtain ⟨x,rfl⟩ := cover θ atom
  exact ⟨x,supp.mono inter_subset_left,supp.mono inter_subset_right⟩

/-- No point outside the original spectrum can be added by tracing
to a progressive family. -/
theorem OnSupport.trace_pullback (h : OnSupport b {x | OnSupport a T (b x)} ν)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hb : ∀ x, Possible a (b x)) (hx : ∀ x, #X < b x) : OnSupport a T ν :=
  (h.localize hr hp hb (fun x _ => (mk_set_le _).trans_lt (hx x))).pullback
    hr hp hb fun _ h => h

/-- The atom list recovers the trace exactly on the selected family. -/
theorem atom_trace_iff (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hi : ℵ₀ ≤ #I) (hb : ∀ x, Possible a (b x)) (hx : ∀ x, #X < b x)
    (high : ν ∈ Λ) (cover : ∀ θ, SpectralAtom a Λ θ → θ ∈ range b) :
    OnSupport b {x | OnSupport a T (b x)} ν ↔ OnSupport a T ν :=
  ⟨fun h => h.trace_pullback hr hp hb hx,
    fun h => (h.return_atoms high hr hp hi hb cover).onSupport⟩

end InfinitaryCombinatorics.PCF
