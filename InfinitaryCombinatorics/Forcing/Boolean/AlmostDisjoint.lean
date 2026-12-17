import InfinitaryCombinatorics.Forcing.Boolean.Ultra
import InfinitaryCombinatorics.Forcing.MadNames

/-! An AD family of Boolean names has pairwise distinct interpretations
at every point. Its full mixing closure remains almost disjoint. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal

section
variable (M : Structure.{1})

set_predicate Overlap_d / overlap_m (w x y) in M :=
  ⟪∀ k ∈ w, ∃ n ∈ w, ¬ n ∈ k ∧ n ∈ x ∧ n ∈ y⟫

set_predicate AlmostDisjoint_d / almostDisjoint_m (w A) in M :=
  ⟪(∀ x ∈ A, x ⊆ w ∧ large_sat_l(w,x)) ∧
    ∀ x ∈ A, ∀ y ∈ A, overlap_sat_l(w,x,y) → Formula.satisfies_extensionalEq_iff_eq(x,y)⟫

variable {M} (I : kpair_convention_l.Interpretation M)

set_predicate MaxAD_d / maxAD_m (w A) in M using I :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(w,A) ∧ almostDisjoint_sat_l(w,A) ∧
    ∀ x, x ⊆ w → large_sat_l(w,x) → ∃ y ∈ A, overlap_sat_l(w,x,y)⟫

set_predicate NotADSize_d / notADSize_m (w μ) in M using I :=
  ⟪∀ A, Formula.satisfies_equinumerous_iff(μ,A) → ¬ maxAD_sat_l(w,A)⟫

set_predicate ADAt_d / adAt_m (w κ) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(κ) ∧
    (∃ A, Formula.satisfies_equinumerous_iff(κ,A) ∧ maxAD_sat_l(w,A)) ∧
    ∀ μ ∈ κ, notADSize_sat_l(w,μ)⟫

end

def overlap (x y : Name B) := infiniteValue (bits x ⊓ bits y)

theorem overlap_reads (x y : Name B) :
    Reads (overlap x y) (fun U => Overlap_d U.model (U.proj naturals) (U.proj x) (U.proj y)) :=
  read_often (p := fun n => Name.mem n x ⊓ Name.mem n y)
    (R := fun U n => U.model.mem n (U.proj x) ∧ U.model.mem n (U.proj y))
    fun n => (Reads.mem n x).conj (Reads.mem n y)

namespace Point
variable (U : Point B) {J : Type} {v : J → ℕ → B}

theorem overlap_self {x : U.model.Domain} (h : Large_d U.model (U.proj naturals) x) :
    Overlap_d U.model (U.proj naturals) x x := by
  intro k hk
  obtain ⟨n,hn,ge,hx⟩ := h k hk
  exact ⟨n,hn,ge,hx,hx⟩

theorem ad_injective (h : ADNames v) :
    Function.Injective (fun j => U.proj (real (v j))) := by
  intro i j e
  by_contra ne
  have hi := (large_reads (real (v i)) U).mp (by
    rw [bits_real,infiniteValue_iff.mpr (h.1 i)]
    exact U.top)
  have hit : Overlap_d U.model (U.proj naturals) (U.proj (real (v i))) (U.proj (real (v j))) := by
    change U.proj (real (v i)) = U.proj (real (v j)) at e
    rw [← e]
    exact U.overlap_self hi
  have pos := (overlap_reads _ _ U).mpr hit
  rw [overlap,bits_real,bits_real,h.2 _ _ ne] at pos
  exact U.bot pos

theorem ad_family (h : ADNames v) :
    AlmostDisjoint_d U.model (U.proj naturals) (U.proj (family fun j => real (v j))) := by
  refine ⟨U.infinite_family v h.1,?_⟩
  let g j := real (v j)
  let p (x y : Name B) := overlap x y ⇨ Name.eqv x y
  let R := fun (V : Point B) x y => Overlap_d V.model (V.proj naturals) x y → x = y
  have r := Reads.allOf g (p := fun x => ⨅ j, p x (g j))
    (R := fun V x => ∀ y, V.model.mem y (V.proj (family g)) → R V x y)
    fun x => Reads.allOf g (p := p x) (R := fun V y => R V (V.proj x) y)
      fun y V => (V.imp _ _).trans (imp_congr (overlap_reads x y V) (V.eq x y).symm)
  apply (r U).mp
  refine U.mono U.top (le_iInf fun i => le_iInf fun j => ?_)
  by_cases e : i = j
  · simp [p,e]
  · simp [p,g,overlap,bits_real,h.2 i j e]

theorem ad_maximal (h : ADNames v) (inf : Infinite J)
    (maximal : ∀ x, InfiniteName x → (⨅ j, (infiniteValue (x ⊓ v j))ᶜ) = ⊥) :
    MaxAD_d U.pairs (U.proj naturals) (U.proj (family fun j => real (v j))) := by
  let g j := real (v j)
  refine ⟨?_,U.ad_family h,?_⟩
  · let e := Infinite.natEmbedding J
    obtain ⟨_,bij⟩ := U.bijective_family num (g ∘ e) (fun V => V.num_injective)
      (fun V => (V.ad_injective h).comp e.injective)
    have sub : U.model.MemberSubset (U.proj (family (g ∘ e))) (U.proj (family g)) := by
      intro a
      obtain ⟨x,rfl⟩ := U.onto a
      rw [U.mem,U.mem,mem_family,mem_family]
      exact fun hx => U.mono hx (iSup_le fun i => le_iSup (fun j => Name.eqv x (g j)) (e i))
    have zf := ZFC.models_zf_l U.models_zfc
    obtain ⟨_,hj⟩ := ZF.exists_inclusionInjection zf U.pairs sub
    exact ZF.exists_compositionInjection zf U.pairs bij.1 hj
  · intro a sub hl
    obtain ⟨x,rfl⟩ := U.onto a
    rw [U.complete_eq x sub hl]
    let y := real (completeBits x)
    have r := Reads.someOf g (p := overlap y)
      (R := fun V z => Overlap_d V.model (V.proj naturals) (V.proj y) z)
      (fun z => overlap_reads y z)
    apply (r U).mp
    have eq := congrArg (fun b : B => bᶜ) (maximal _ (complete_infinite x))
    simp only [compl_iInf,compl_compl,compl_bot] at eq
    simpa only [overlap,g,y,bits_real,eq] using U.top

end Point
end InfinitaryCombinatorics.Forcing.Boolean
