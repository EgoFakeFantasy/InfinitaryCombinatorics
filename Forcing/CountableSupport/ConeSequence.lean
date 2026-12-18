import ConeLine

/-! Changing the length of an LCU witness to the cofinality of the index ordinal. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Cones
open YesMetaZFC.SetTheory.Internal InternalRelation
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ξ₀ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
variable (M : Structure.{u}) in
set_predicate Above_d / above_m (γ f x i) in M :=
  ⟪∃ y ∈ γ, entry_sat_l(i,y,f) ∧ x ∈ y⟫

/-- A cofinal sequence and a map choosing indices above its
arguments give Tukey equivalence of the two linear orders. -/
theoremₛ sequence_maps (seq : M.IsCofinalOrdinalSequence pairs f κ γ)
    (e : Line_d M γ E) (t : Line_d M κ T) :
    COB_d pairs γ γ E κ T ∧ COB_d pairs κ κ T γ E := by
  have fn := seq.isIncreasing.1.1
  have ff : func f κ γ := by
    refine ⟨fn.2.1,fn.2.2,fun i hi => ?_⟩
    obtain_dep ⟨y,iy⟩ := (fn.2.2 i).mp hi
    exact ⟨y,seq.value_mem hi iy,iy⟩
  obtain_dep ⟨A,ran⟩ := ZF.exists_range_of_setFunction zf pairs ff.1 ff.2.1
  have co := seq.range_isCofinalSubset Z.1 ran
  have total x (hx : M.mem x γ) : ∃ i, M.mem i κ ∧ Above_d M γ f x i := by
    obtain_dep ⟨y,hy,xy⟩ := (co.2.2 x).mp hx
    obtain_dep ⟨i,iy⟩ := (ran y).mp hy
    exact ⟨i,ff.input_mem_of_pairMember iy,y,co.2.1 y hy,iy,xy⟩
  constructor
  · refine ⟨f,ff,fun x hx => ?_⟩
    obtain_dep ⟨i,hi,y,_,iy,xy⟩ := total x hx
    refine ⟨i,hi,fun j hj ij z hz jz => (line_read Z e hx hz).mpr (.inr ?_)⟩
    rcases (line_read Z t hi hj).mp ij with eq | lt
    · subst j
      exact ff.1.2 _ _ _ iy jz ▸ xy
    exact (seq.1.1.mem hz).transitive y (seq.isIncreasing.2 i hi j hj lt y z iy jz) x xy
  let ρ := ((Definable.nilEnv γ).push γ).push f
  let φ : BinarySchema 2 := {
    code := closedₛ above_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel x i : φ.denote ρ x i ↔ Above_d M γ f x i :=
    readₛ above_sat_l M Z.1 ((ρ.push x).push i)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g,fg,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := γ) (Y := κ) (by
    intro x hx
    obtain_dep ⟨i,hi,ok⟩ := total x hx
    exact ⟨i,hi,(rel x i).mpr ok⟩)
  refine ⟨g,fg,fun i hi => ?_⟩
  obtain_dep ⟨x,hx,ix⟩ := ff.2.2 i hi
  refine ⟨x,hx,fun y hy xy j hj yj => (line_read Z t hi hj).mpr ?_⟩
  obtain_dep ⟨z,hz,jz,yz⟩ := (rel y j).mp (pick y j yj)
  rcases KP.ordinal_trichotomy_l kp (fn.1.mem hi) (fn.1.mem hj) with eq | lt | gt
  · exact .inl eq
  · exact .inr lt
  have zx := seq.isIncreasing.2 j hj i hi gt z x jz ix
  have xz : M.mem x z := by
    rcases (line_read Z e hx hy).mp xy with eq | lt
    · exact eq.symm ▸ yz
    exact (seq.1.1.mem hz).transitive y yz x lt
  exact (KP.mem_irrefl_d kp x ((seq.1.1.mem hx).transitive z zx x xz)).elim

theoremₛ lcu_cf (cf : M.IsCofinality pairs κ γ) :
    LCU_d pairs X Y R γ ↔ LCU_d pairs X Y R κ := by
  obtain_dep ⟨_,seq⟩ := cf.hasCofinalSequence
  obtain_dep ⟨E,e⟩ := line Z γ
  obtain_dep ⟨T,t⟩ := line Z κ
  obtain ⟨a,b⟩ := sequence_maps Z seq e t
  rw [line_iff Z seq.1 e,line_iff Z (seq.length_isLimitOrdinal zf) t,
    escape_reduces Z,escape_reduces Z]
  exact ⟨fun h => h.trans Z ((cob_reduces Z).mp a),fun h => h.trans Z ((cob_reduces Z).mp b)⟩

end Cones
end InfinitaryCombinatorics.CountableSupport
