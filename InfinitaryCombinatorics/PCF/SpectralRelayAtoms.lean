import InfinitaryCombinatorics.PCF.SpectralRelayBooks

/-!
# First atoms as labels for a one-step relay

An actual trace at the original rank is enough for the return on
the atom product. The old rank need not be given by a coordinate.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X Y Z : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : Y → Cardinal.{u}} {μ ν θ δ : Cardinal.{u}} {G : X → Set I} {C : Y → Set X}
  {T : Set I} {Λ D : Set Cardinal.{u}}

/-- A rank can belong to only one first cohort. -/
theorem FirstTrace.unique (p : FirstTrace a μ ν) (q : FirstTrace a θ ν) : μ = θ := by
  rcases lt_trichotomy μ θ with h|e|h
  · exact (q.2.2 _ h (p.2.1.mono fun i t => (show a i < μ from t).le)).elim
  · exact e
  exact (p.2.2 _ h (q.2.1.mono fun i t => (show a i < θ from t).le)).elim

/-- A light book for the first ranks on their atom product gives
a relay on the original product. -/
theorem first_relay_of_light
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (hi : ℵ₀ ≤ #I)
    (inj : Function.Injective b) (size : #X ≤ μ)
    (full : ∀ x, FirstAtom a μ (b x)) (cover : ∀ ν, FirstAtom a μ ν → ν ∈ range b)
    (book : LightBook b {ν | FirstTrace a μ ν}) :
    LabelRelay a {ν | FirstAtom a μ ν} {ν | FirstTrace a μ ν} := by
  classical
  let L := {ν | FirstTrace a μ ν}
  obtain ⟨K,d,A,hit,gen,light⟩ := book
  choose p eq using fun z : L => hit z.property
  let E (θ ν : Cardinal.{u}) := ∃ h : ν ∈ L, ∃ x, b x = θ ∧ x ∈ A (p ⟨ν,h⟩)
  refine ⟨E,?_,?_⟩
  · intro ν first S hs
    let z : L := ⟨ν,first⟩
    have reg (x) := ((full x).trace.possible hr).1
    have prog (x) := size.trans_lt (full x).trace.1
    have g : Generates b ν (A (p z)) := by
      change Generates b z.val (A (p z))
      rw [← eq z]
      exact gen (p z)
    obtain ⟨U,hu,pos,hc⟩ := (hs.return_atoms (Λ := L) first hr hp hi
      (fun x => (full x).trace.possible hr) cover).onSupport
    have ex := hu.small_or_compl_small (· ∈ (A (p z)))
    have miss := ex.resolve_left (ultra_generator reg prog g hu hc)
    have some : ∃ x ∈ A (p z), OnSupport a S (b x) := by
      by_contra! hn
      exact pos (U.subset_small miss fun x h m => hn x m h)
    obtain ⟨x,m,s⟩ := some
    exact ⟨_,full x,⟨first,x,rfl,m⟩,s⟩
  intro θ atom
  obtain ⟨x,rfl⟩ := cover _ atom
  let W := {ν | FirstTrace a μ ν ∧ E (b x) ν}
  let f (ν : W) := p ⟨ν.val,ν.property.1⟩
  have sub (ν : W) : x ∈ A (f ν) := by
    obtain ⟨_,j,e,m⟩ := ν.property.2
    exact inj e ▸ m
  have val (ν : W) : d (f ν) = ν.val := eq _
  have bound : #W ≤ lift.{u+1} #{j // x ∈ A j} := by
    rw [← lift_id'.{u,u+1} #W,lift_mk_le']
    exact ⟨fun ν => ⟨f ν,sub ν⟩,fun l r e => Subtype.ext
      ((val l).symm.trans ((congrArg d (congrArg Subtype.val e)).trans (val r)))⟩
  exact bound.trans_lt (Cardinal.lift_lt.mpr (light x))

end InfinitaryCombinatorics.PCF
