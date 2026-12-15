import InfinitaryCombinatorics.PCF.SpectralRankLimit
import InfinitaryCombinatorics.PCF.SpectralTraceCore

/-!
# Where rank separation can first fail

Separate the coordinates themselves from the first cohorts of
each singular factor limit.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- A regular accumulation of the ambient spectrum reflects to an
actual first cohort at one factor limit. -/
theorem RankLimit.trace
    (lim : RankLimit {ν | Possible a ν} θ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (reg : θ.IsRegular) :
    ∃ μ, FactorLimit a μ ∧ μ < θ ∧ RankLimit {ν | FirstTrace a μ ν} θ := by
  classical
  obtain ⟨ν,p,_,u⟩ := lim 0 (aleph0_pos.trans_le reg.aleph0_le)
  have lt : #I < θ := by
    obtain ⟨G,g⟩ := progressive_generator hr hp p
    obtain ⟨_,U,hu,ht⟩ := p
    obtain ⟨i,hi⟩ := show G.Nonempty from by
      by_contra! z
      exact ultra_generator hr hp g hu ht (z ▸ U.empty_small)
    exact (hp i).trans_le ((g.le hr hi).trans u.le)
  obtain ⟨f,all⟩ := factor_limit_book a
  let L (i : Option (Option I)) := Option.elim i (range a)
    (fun j => {ν | FactorLimit a (f j) ∧ FirstTrace a (f j) ν})
  have cover : {ν | Possible a ν} ⊆ ⋃ i, L i := by
    intro ν h
    by_cases m : ν ∈ range a
    · exact mem_iUnion.mpr ⟨none,m⟩
    obtain ⟨μ,s,t⟩ := Possible.first_trace h hr hp m
    obtain ⟨j,rfl⟩ := all _ s
    exact mem_iUnion.mpr ⟨some j,s,t⟩
  have small : #(Option (Option I)) < θ := by
    rw [mk_option,mk_option]
    have one := one_lt_aleph0.trans_le reg.aleph0_le
    exact add_lt_of_lt reg.aleph0_le (add_lt_of_lt reg.aleph0_le lt one) one
  obtain ⟨_|j,hit⟩ := lim.piece reg small L cover
  · have h : RankLimit (range a) θ := hit
    exact False.elim ((h.large reg lt).not_ge (by
      have le := mk_range_le_lift (f := a)
      rw [lift_id'.{u,u+1}] at le
      exact le))
  obtain ⟨ρ,⟨hx,t⟩,_,hρ⟩ := hit 0 (aleph0_pos.trans_le reg.aleph0_le)
  refine ⟨f j,hx,t.1.trans hρ,fun γ l => ?_⟩
  obtain ⟨δ,⟨_,p⟩,z,q⟩ := hit γ l
  exact ⟨δ,p,z,q⟩

end InfinitaryCombinatorics.PCF
