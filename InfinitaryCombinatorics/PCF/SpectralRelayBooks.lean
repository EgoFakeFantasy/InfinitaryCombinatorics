import InfinitaryCombinatorics.PCF.SpectralLabelRelay
import InfinitaryCombinatorics.PCF.SpectralAtomFrontier

/-!
# Light books on selected parts of the spectrum

We count only the requested ranks which first appear at a given
cut. Other ranks may be present at arbitrarily many cuts.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X Y Z : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : Y → Cardinal.{u}} {μ ν θ δ : Cardinal.{u}} {G : X → Set I} {C : Y → Set X}
  {T : Set I} {Λ D : Set Cardinal.{u}}

/-- A single group of ranks that cannot appear on bounded prefixes. -/
theorem LightBook.first_part (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (first : ∀ ν ∈ Λ, FirstTrace a μ ν) (size : #Λ ≤ lift.{u+1} μ) :
    LightBook a Λ := by
  classical
  obtain ⟨e⟩ : Nonempty (Λ ↪ Point μ) := by
    rw [← lift_mk_le',show #(Point μ) = μ from mk_ord_toType _,lift_id'.{u,u+1}]
    exact size
  let K := range e
  choose f hf using fun x : K => x.property
  let d (x : K) := (f x).val
  have all (x : K) := first _ (f x).property
  obtain ⟨G,gen,light⟩ := sparse_cofinal_rows (b := d) hr hp
    ((mk_set_le K).trans (mk_ord_toType _).le) (fun x => (all x).1)
    (fun x => (all x).possible hr) (fun x => (all x).2.2)
  refine ⟨K,d,G,?_,gen,light⟩
  intro ν h
  let x : K := ⟨e ⟨ν,h⟩,mem_range_self _⟩
  exact ⟨x,congrArg Subtype.val (e.injective (hf x))⟩

/-- An upper bound is needed only for the relevant part of each
first cohort. In particular it can be used on an atom product. -/
theorem light_book_of_first_parts (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (ok : ∀ ν ∈ Λ, Possible a ν)
    (width : ∀ μ, FactorLimit a μ →
      #{ν // ν ∈ Λ ∧ FirstTrace a μ ν} ≤ lift.{u+1} μ) : LightBook a Λ := by
  classical
  obtain ⟨f,hf⟩ := factor_limit_book a
  let F (o : Option (Option I)) := Option.elim o (range a)
    (fun j => {ν | FactorLimit a (f j) ∧ ν ∈ Λ ∧ FirstTrace a (f j) ν})
  have hx (i : I) : #(Option (Option I)) < a i := by
    rw [mk_option,mk_option]
    exact add_lt_of_lt (hr i).aleph0_le
      (add_lt_of_lt (hr i).aleph0_le (hp i) (one_lt_aleph0.trans_le (hr i).aleph0_le))
      (one_lt_aleph0.trans_le (hr i).aleph0_le)
  apply LightBook.of_cover (F := F) hr hx
  · intro ν h
    by_cases p : ν ∈ range a
    · exact mem_iUnion.mpr ⟨none,p⟩
    obtain ⟨μ,hm,t⟩ := (ok ν h).first_trace hr hp p
    obtain ⟨j,rfl⟩ := hf μ hm
    exact mem_iUnion.mpr ⟨some j,hm,h,t⟩
  rintro (_|j)
  · choose G hg using fun i => progressive_generator hr hp (possible_coordinate a hr i)
    exact ⟨I,a,G,Subset.rfl,hg,fun i => (mk_subtype_le (fun x => i ∈ G x)).trans_lt (hp i)⟩
  apply LightBook.first_part (Λ := F (some j)) (μ := f j) hr hp (fun _ h => h.2.2)
  by_cases h : FactorLimit a (f j)
  · exact (mk_le_mk_of_subset (show F (some j) ⊆
      {ν | ν ∈ Λ ∧ FirstTrace a (f j) ν} from fun _ p => p.2)).trans (width _ h)
  have e : F (some j) = ∅ := eq_empty_of_forall_notMem fun _ p => h p.1
  rw [e]
  simp

end InfinitaryCombinatorics.PCF
