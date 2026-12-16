import InfinitaryCombinatorics.PCF.SpectralFirstTrace
import InfinitaryCombinatorics.PCF.SpectralLightSystem

/-!
# Strong nesting from the list of new labels on each strict prefix

Every label is used as an outer as well as an inner label. The local
hypothesis concerns only the labels appearing for the first time at a
singular accumulation cut. It is not a bound below the least factor.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {χ : Cardinal.{u}}

/-- A simultaneous list of all strict accumulation cuts. -/
theorem factor_limit_book (a : I → Cardinal.{u}) :
    ∃ f : Option I → Cardinal.{u}, ∀ μ, FactorLimit a μ → μ ∈ range f := by
  let H (o : Option I) := {i | Option.elim o True (fun j => a i < a j)}
  let f (o : Option I) := ⨆ j : H o, a j.val
  refine ⟨f,fun μ h => ?_⟩
  have cut : ∃ o, ∀ j, j ∈ H o ↔ a j < μ := by
    by_cases he : ∃ i, μ ≤ a i
    · obtain ⟨i,hi⟩ := he
      obtain ⟨k,⟨hk,j,rfl⟩,least⟩ := Cardinal.lt_wf.has_min {ρ | μ ≤ ρ ∧ ρ ∈ range a}
        ⟨a i,hi,mem_range_self _⟩
      exact ⟨some j,fun l => ⟨fun h' => lt_of_not_ge (fun bad =>
        least _ ⟨bad,mem_range_self l⟩ h'),fun h' => h'.trans_le hk⟩⟩
    exact ⟨none,fun j => ⟨fun _ => lt_of_not_ge (fun t => he ⟨j,t⟩),fun _ => trivial⟩⟩
  obtain ⟨o,ho⟩ := cut
  refine ⟨o,le_antisymm (ciSup_le' fun j : H o => ((ho j.val).mp j.property).le) ?_⟩
  by_contra! lt
  obtain ⟨j,big,small⟩ := h.2 _ lt
  exact big.not_ge (le_ciSup (Cardinal.bddAbove_of_small
    (s := range (fun j : H o => a j.val))) (⟨j,(ho j).mpr small⟩ : H o))

/-- A light family for one cohort. No list is needed at a point which
does not occur as a strict accumulation cut. -/
theorem FirstTrace.book (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (list : FactorLimit a χ → ∃ l : Point χ → Cardinal.{u},
      ∀ ν, FirstTrace a χ ν → ν ∈ range l) :
    LightBook a {ν | FactorLimit a χ ∧ FirstTrace a χ ν} := by
  classical
  have ex : ∃ l : Point χ → Cardinal.{u},
      ∀ ν, FactorLimit a χ → FirstTrace a χ ν → ν ∈ range l := by
    by_cases h : FactorLimit a χ
    · obtain ⟨l,hl⟩ := list h
      exact ⟨l,fun ν _ => hl ν⟩
    exact ⟨fun _ => 0,fun _ p => (h p).elim⟩
  obtain ⟨l,hl⟩ := ex
  let X := {x | FactorLimit a χ ∧ FirstTrace a χ (l x)}
  let b (x : X) := l x.val
  have tr (x : X) : FirstTrace a χ (b x) := x.property.2
  obtain ⟨G,hg,sp⟩ := sparse_cofinal_rows (b := b) hr hp
    ((mk_set_le X).trans (mk_ord_toType _).le) (fun x => (tr x).1)
    (fun x => (tr x).possible hr) (fun x => (tr x).2.2)
  refine ⟨X,b,G,?_,hg,sp⟩
  intro ν h
  obtain ⟨x,rfl⟩ := hl ν h.1 h.2
  exact ⟨⟨x,h⟩,rfl⟩

/-- One actual light family covering the entire spectrum. -/
theorem light_book_of_first_lists (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (lists : ∀ μ, FactorLimit a μ → ∃ l : Point μ → Cardinal.{u},
      ∀ ν, FirstTrace a μ ν → ν ∈ range l) : LightBook a {ν | Possible a ν} := by
  classical
  obtain ⟨f,hf⟩ := factor_limit_book a
  let F (o : Option (Option I)) := Option.elim o (range a)
    (fun j => {ν | FactorLimit a (f j) ∧ FirstTrace a (f j) ν})
  have hx (i : I) : #(Option (Option I)) < a i := by
    rw [mk_option,mk_option]
    exact add_lt_of_lt (hr i).aleph0_le
      (add_lt_of_lt (hr i).aleph0_le (hp i) (one_lt_aleph0.trans_le (hr i).aleph0_le))
      (one_lt_aleph0.trans_le (hr i).aleph0_le)
  apply LightBook.of_cover (F := F) hr hx
  · intro ν h
    by_cases p : ν ∈ range a
    · exact mem_iUnion.mpr ⟨none,p⟩
    obtain ⟨μ,hμ,birth⟩ := Possible.first_trace h hr hp p
    obtain ⟨j,rfl⟩ := hf μ hμ
    exact mem_iUnion.mpr ⟨some j,hμ,birth⟩
  rintro (_ | j)
  · choose G hg using fun i => progressive_generator hr hp (possible_coordinate a hr i)
    exact ⟨I,a,G,Subset.rfl,hg,fun i => (mk_subtype_le (fun x => i ∈ G x)).trans_lt (hp i)⟩
  exact FirstTrace.book hr hp (lists (f j))

/-- Full spectral nesting, with up to μ new labels at each μ. -/
theorem spectral_of_first_lists (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (lists : ∀ μ, FactorLimit a μ → ∃ l : Point μ → Cardinal.{u},
      ∀ ν, FirstTrace a μ ν → ν ∈ range l) : HasSpectralSystem a := by
  obtain ⟨_,_,_,hit,gen,sp⟩ := light_book_of_first_lists hr hp lists
  exact sp.system hr hp (fun _ h => hit h) gen

end InfinitaryCombinatorics.PCF
