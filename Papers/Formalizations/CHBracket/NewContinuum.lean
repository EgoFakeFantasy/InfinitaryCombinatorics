import Formalizations.CHBracket.ClosedRead
import Formalizations.CHBracket.Cohen
import InfinitaryCombinatorics.Forcing.LongExact

/-!
# The successor of the old continuum becomes the new continuum

The product has the chain condition at this cardinal. Its upper
bound on reals counts only the names from the Cohen coordinate.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Easton
open Set Cardinal Forcing Cubical
open scoped Classical
noncomputable section

abbrev κ₀ := Order.succ (𝔠 : Cardinal.{0})
abbrev V := κ₀.ord.ToType
abbrev Q := CohenEdges.Conditions V
abbrev Algebra := Completion (Closed × Q)

theorem big : ℵ₁ < κ₀ := aleph_one_le_continuum.trans_lt (Order.lt_succ _)

theorem ccc : CCC Q := (Cohen.knaster _).ccc

theorem chain : ChainCondition κ₀ Algebra := by
  intro A nz anti
  have choose (a : A) : ∃ u : Closed × Q, cone u ≤ a.val := by
    obtain ⟨_,⟨p,rfl⟩,h⟩ := cone_dense.2 _ (nz _ a.property)
    exact ⟨_,h⟩
  choose f hf using choose
  let S (p : Closed) := {a : A | (f a).1 = p}
  have small (p : Closed) : #(S p) ≤ ℵ₀ := by
    refine lt_aleph_one_iff.mp (ccc.completion.indexed (v := fun a : S p => cone (f a.val).2)
      (fun _ => cone_pos _) ?_)
    intro a b ne
    apply not_ne_iff.mp
    intro clash
    have e := a.property.trans b.property.symm
    have same : Compatible (f a.val).1 (f b.val).1 := ⟨_,le_rfl,e.le⟩
    have co : Compatible (f a.val) (f b.val) := compatible_pair.mpr ⟨same,cone_compat.mp clash⟩
    exact cone_compat.mpr co (bot_unique ((inf_le_inf (hf _) (hf _)).trans_eq
      (anti a.val.property b.val.property (fun h => ne (Subtype.ext (Subtype.ext h))))))
  have le := SmallUnions.uniform (size_closed.trans_lt (Order.lt_succ _))
    (aleph0_lt_aleph_one.le.trans big.le) S (aleph0_lt_aleph_one.trans big) small
  have all : (Set.univ : Set A) ⊆ ⋃ p, S p := fun a _ => mem_iUnion.mpr ⟨_,rfl⟩
  exact mk_univ.ge.trans_lt ((mk_le_mk_of_subset all).trans_lt le)

theorem size_square : #(V × V) = κ₀ := by
  simp only [mk_prod,lift_id,V,mk_ord_toType]
  exact mul_eq_self (aleph0_lt_aleph_one.le.trans big.le)

theorem continuum : LongContinuumValue Algebra κ₀ := by
  have pow : #(V × V) ^ ℵ₀ = #(V × V) := by
    rw [size_square]; exact StemIteration.next_continuum
  obtain ⟨lo,hi⟩ := Cohen.continuum (big.le.trans_eq size_square.symm) pow
  refine ⟨fun _ h _ hv => no_enum ccc h hv,fun _ _ l k _ hv =>
    chain.noCollapse (isRegular_succ aleph0_lt_continuum.le) l k hv,
    ⟨fun i : V => along (right Q) (Cohen.row (i,i)),
      fun i => along_name _ (Cohen.row_name _),?_⟩,reals ccc (hi.trans_eq size_square)⟩
  intro i j l
  have e := congrArg (right Q) (lo (j,j) (i,i) (fun h => l.ne (congrArg Prod.fst h.symm)))
  simp only [Cohen.sameReal,relationValue,map_iInf,map_inf,map_compl',map_bot] at e
  exact e

theorem collapse_name : PartitionName (along (left Q) slot) := along_name _ slot_name

theorem collapse_onto (x : RealBits) : (⨆ ν, along (left Q) slot ν x) = ⊤ := by
  simpa only [along,map_iSup,map_top] using congrArg (left Q) (slot_onto x)

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Easton
