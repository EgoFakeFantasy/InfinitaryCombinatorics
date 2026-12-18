import ConeSystems

/-! Internal graphs, cutoff selection and composition of cones. -/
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
/-- Trim a graph on an ambient set to the specified domain. -/
theoremₛ trim (m : Maps pairs (fun x => M.mem x X) (fun y => M.mem y Y) f) :
    ∃ g, func g X Y ∧ ∀ x y, ent x y g → ent x y f := by
  obtain_dep ⟨⟨U,V,ff⟩,total⟩ := m
  obtain_dep ⟨g,r⟩ := ZF.exists_restriction zf pairs f X
  have fg := r.isSetFunctionFromTo ff (by
    intro x hx
    obtain_dep ⟨_,_,xy⟩ := total x hx
    exact ff.input_mem_of_pairMember xy)
  refine ⟨g,⟨fg.1,fg.2.1,?_⟩,fun x y h => ((r.2 x y).mp h).2⟩
  intro x hx
  obtain_dep ⟨y,hy,xy⟩ := total x hx
  exact ⟨y,hy,(r.2 x y).mpr ⟨hx,xy⟩⟩

theoremₛ tukey_iff : Tukey_d pairs X Y R P Q T ↔
    (system M X Y R).Reduces (system M P Q T) pairs := by
  constructor
  · rintro ⟨g,f,hg,hf,law⟩
    exact ⟨g,f,⟨⟨X,P,hg⟩,hg.2.2⟩,⟨⟨Q,Y,hf⟩,hf.2.2⟩,
      fun x a i y hx hi => law x hx i hi a y⟩
  rintro ⟨g,f,hg,hf,law⟩
  obtain_dep ⟨G,fg,left⟩ := trim Z (X := X) (Y := P) hg
  obtain_dep ⟨F,ff,right⟩ := trim Z (X := Q) (Y := Y) hf
  exact ⟨G,F,fg,ff,fun x hx i hi a y xa iy => law x a i y hx hi (left x a xa) (right i y iy)⟩

/-- Choose all cutoffs in the ground model of the assertion.
No well-ordering of the external collection of challenges is used. -/
theoremₛ cob_iff : COB_d pairs X Y R D E ↔ Tukey_d pairs X Y R D D E := by
  constructor
  case mpr =>
    rintro ⟨g,f,hg,hf,law⟩
    refine ⟨f,hf,fun x hx => ?_⟩
    obtain_dep ⟨a,ha,xa⟩ := hg.2.2 x hx
    exact ⟨a,ha,fun i hi ai y _ iy => law x hx i hi a y xa iy ai⟩
  rintro ⟨f,hf,after⟩
  let ρ := (((((Definable.nilEnv D).push Y).push R).push D).push E).push f
  let φ : BinarySchema 5 := {
    code := closedₛ cut_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel x a : φ.denote ρ x a ↔ Cut_d M Y R D E f x a :=
    readₛ cut_sat_l M Z.1 ((ρ.push x).push a)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g,hg,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := X) (Y := D) (by
    intro x hx
    obtain_dep ⟨a,ha,ok⟩ := after x hx
    exact ⟨a,ha,(rel x a).mpr ok⟩)
  refine ⟨g,f,hg,hf,fun x _ i hi a y xa iy ai => ?_⟩
  obtain_dep ⟨z,hz,iz⟩ := hf.2.2 i hi
  exact (rel x a).mp (law x a xa) i hi ai y (hf.1.2 i z y iz iy ▸ hz) iy

theoremₛ cob_reduces : COB_d pairs X Y R D E ↔
    (system M X Y R).Reduces (system M D D E) pairs :=
  (cob_iff Z).trans (tukey_iff Z)

theoremₛ compose (a : Tukey_d pairs X Y R P Q T) (b : Tukey_d pairs P Q T D F E) :
    Tukey_d pairs X Y R D F E :=
  (tukey_iff Z).mpr (((tukey_iff Z).mp a).trans Z ((tukey_iff Z).mp b))

end Cones
end InfinitaryCombinatorics.CountableSupport
