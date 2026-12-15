import InfinitaryCombinatorics.PCF.SpectralRankBook

/-!
# Every light book is a reserve of ranks

Rank separation for the book itself follows from counting the
lower rows at a single regular threshold.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I X : Type u} {Y : Type v} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : Y → Cardinal.{u}} {μ ν θ δ : Cardinal.{u}} {G : X → Set I} {C : Y → Set X}
  {T : Set I} {Λ : Set Cardinal.{u}}

/-- Convert a bound on the column incidence to both parts of a reserve. -/
theorem LightBook.reserve (book : LightBook a Λ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (hi : ℵ₀ ≤ #I)
    (ok : ∀ ν ∈ Λ, Possible a ν) : SpectralReserve a Λ := by
  classical
  obtain ⟨K,d,A,all,gen,low⟩ := book
  let Y := {y | Possible a (d y)}
  let t (y : Y) := d y.val
  let C (y : Y) := A y.val
  have active (y : Y) : Possible a (t y) := y.property
  have inc : LightIncidence a C := by
    intro i
    exact (mk_le_of_injective
      (f := fun y : {y // i ∈ C y} => (⟨y.val.val,y.property⟩ : {x // i ∈ A x}))
      (fun _ _ h => by
        have e := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext e))).trans_lt (low i)
  have hit (ν) (h : ν ∈ Λ) : ν ∈ range t := by
    obtain ⟨y,rfl⟩ := all h
    exact ⟨⟨y,ok _ h⟩,rfl⟩
  constructor
  · intro θ ht
    by_cases big : #I < θ
    · let D := {x | t x < θ}
      let F (x : D) := t x.val
      have sm := inc.short hr hp active (fun y => gen y.val) ht big
      have cap : sSup (range F) < θ := by
        apply sSup_lt_of_lt_cof_ord _ (by rintro _ ⟨x,rfl⟩; exact x.property)
        rw [ht.lift.cof_ord]
        have he := mk_range_le_lift (f := F)
        rw [lift_id'.{u,u+1}] at he
        exact he.trans_lt (Cardinal.lift_lt.mpr sm)
      refine ⟨_,cap,fun ν h hν => ?_⟩
      obtain ⟨y,rfl⟩ := hit _ h
      exact le_csSup (show BddAbove (range F) from ⟨θ,by
        rintro _ ⟨x,rfl⟩; exact x.property.le⟩) ⟨⟨y,hν⟩,rfl⟩
    refine ⟨0,ht.pos,fun ν h hν => ?_⟩
    obtain ⟨i,le⟩ := (ok _ h).lower hr
    exact (big (((hp i).trans_le le).trans hν)).elim
  intro sep
  obtain ⟨B,hB,tb⟩ := inc.partial_transfer hr hp hi sep active (fun y => gen y.val)
  choose p hp' using fun z : Λ => hit z.val z.property
  have eq : t ∘ p = Subtype.val := funext hp'
  refine ⟨ok,B ∘ p,fun z => ?_,?_⟩
  · exact (hp' z) ▸ hB (p z)
  intro U f η ν hu hc ht he
  exact tb U (p ∘ f) η ν hu hc (by rw [← Function.comp_assoc,eq]; exact ht) he

end InfinitaryCombinatorics.PCF
