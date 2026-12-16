import InfinitaryCombinatorics.PCF.SpectralLightReserve
import InfinitaryCombinatorics.PCF.SpectralTraceJump

/-!
# Separating the exceptional cuts

At a strict accumulation cut count only the ranks represented
for the first time there. All ordinary cuts are paid together.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I X : Type u} {Y : Type v} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : Y → Cardinal.{u}} {μ ν θ δ : Cardinal.{u}} {G : X → Set I} {C : Y → Set X}
  {T : Set I} {Λ : Set Cardinal.{u}}

/-- A strict accumulation cut with more than its own size in new labels. -/
def WideTrace (a : I → Cardinal.{u}) (μ : Cardinal.{u}) : Prop :=
  FactorLimit a μ ∧ lift.{u+1} μ < #{ν // FirstTrace a μ ν}

theorem WideTrace.fixed (h : WideTrace a μ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) : ℵ_ μ.ord = μ :=
  first_trace_fixed hr hp h.1 h.2.le

/-- The ranks already at coordinates, and the new ranks at all
nonexceptional cuts, have a single light book. -/
theorem ordinary_book (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    LightBook a {ν | ν ∈ range a ∨ ∃ μ, FactorLimit a μ ∧ ¬WideTrace a μ ∧
      FirstTrace a μ ν} := by
  classical
  obtain ⟨f,hf⟩ := factor_limit_book a
  let F (o : Option (Option I)) := Option.elim o (range a)
    (fun j => {ν | FactorLimit a (f j) ∧ ¬WideTrace a (f j) ∧ FirstTrace a (f j) ν})
  have hx (i : I) : #(Option (Option I)) < a i := by
    rw [mk_option,mk_option]
    exact add_lt_of_lt (hr i).aleph0_le
      (add_lt_of_lt (hr i).aleph0_le (hp i) (one_lt_aleph0.trans_le (hr i).aleph0_le))
      (one_lt_aleph0.trans_le (hr i).aleph0_le)
  apply LightBook.of_cover (F := F) hr hx
  · rintro ν (h|⟨μ,lim,n,birth⟩)
    · exact mem_iUnion.mpr ⟨none,h⟩
    obtain ⟨j,rfl⟩ := hf μ lim
    exact mem_iUnion.mpr ⟨some j,lim,n,birth⟩
  rintro (_ | j)
  · choose G hg using fun i => progressive_generator hr hp (possible_coordinate a hr i)
    exact ⟨I,a,G,Subset.rfl,hg,fun i => (mk_subtype_le (fun x => i ∈ G x)).trans_lt (hp i)⟩
  by_cases bad : WideTrace a (f j)
  · choose G hg using fun i => progressive_generator hr hp (possible_coordinate a hr i)
    exact ⟨I,a,G,fun _ h => (h.2.1 bad).elim,hg,
      fun i => (mk_subtype_le (fun x => i ∈ G x)).trans_lt (hp i)⟩
  have list : FactorLimit a (f j) → ∃ l : Point (f j) → Cardinal.{u},
      ∀ ν, FirstTrace a (f j) ν → ν ∈ range l := by
    intro lim
    let μ := f j
    have le : #{ν // FirstTrace a μ ν} ≤ lift.{u+1} μ :=
      le_of_not_gt (fun h => bad ⟨lim,h⟩)
    obtain ⟨e⟩ : Nonempty ({ν // FirstTrace a μ ν} ↪ Point μ) := by
      rw [← lift_mk_le',show #(Point μ) = μ from mk_ord_toType _,lift_id'.{u,u+1}]
      exact le
    let l (i : Point μ) := if h : ∃ x, e x = i then h.choose.val else 0
    refine ⟨l,fun ν hν => ⟨e ⟨ν,hν⟩,?_⟩⟩
    have h₀ : ∃ t, e t = e ⟨ν,hν⟩ := ⟨_,rfl⟩
    have he₀ : l (e ⟨ν,hν⟩) = h₀.choose.val := dif_pos h₀
    rw [he₀,e.injective h₀.choose_spec]
  obtain ⟨X,b,G,hit,gen,light⟩ := FirstTrace.book hr hp list
  exact ⟨X,b,G,fun _ h => hit ⟨h.1,h.2.2⟩,gen,light⟩

end InfinitaryCombinatorics.PCF
