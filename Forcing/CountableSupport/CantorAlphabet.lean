import CantorTable

/-! Finite alphabets for the real of prefix codes, including nonstandard finite lengths. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

variable (M : Structure.{u}) in
set_predicate Alphabet_d / alphabet_m (f E i b) in M :=
  ⟪(∃ z, z ∈ b) ∧ ∀ m, entry_sat_l(i,m,f) → ∀ t, t ⊆ m →
    ∀ a, entry_sat_l(t,a,E) → a ∈ b⟫

/-- The finite code alphabets are selected before forcing. -/
theoremₛ alphabets (hw : M.IsOmega w) (blocks : Mad.Blocks.Space pairs w D)
    (names : M.IsSetInjectionFromTo pairs E D w)
    (ff : M.IsSetFunctionFromTo pairs f w w) :
    ∃ a, Narrow.Positive_d pairs w a ∧ ∀ i b, ent i b a → Alphabet_d M f E i b := by
  let ρ := ((Definable.nilEnv w).push f).push E
  let φ : BinarySchema 2 := {
    code := closedₛ alphabet_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i b : φ.denote ρ i b ↔ Alphabet_d M f E i b :=
    readₛ alphabet_sat_l M Z.1 ((ρ.push i).push b)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨a,fn,read⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro i hi
    obtain_dep ⟨m,hm,im⟩ := ff.2.2 i hi
    obtainₛ U,power := ⟪𝒫(m)⟫
    obtainₛ g,fg,rule := ⟪t ∈ U ↦ n ∈ w | entry_sat_l(t,n,E)⟫ using pairs
    case total =>
      intro t ht
      obtain_dep ⟨n,_,tn⟩ := names.1.2.2 t (block_of_sub Z hw blocks hm ((power t).mp ht))
      exact ⟨n,tn⟩
    case unique => exact fun t _ => names.1.1.2 t
    case bound => exact fun _ _ _ e => names.1.output_mem_of_pairMember e
    obtainₛ B,ran := ⟪ranₛ(g)⟫
    have sub : M.MemberSubset B w := fun y hy =>
      ((ran y).mp hy).elim fun _ p => fg.output_mem_of_pairMember p
    obtain_dep ⟨j,hj,uj⟩ := small_words Z hw hm power
    have small : fin B := ⟨j,hj,small_range Z ((hw.isOrdinal kp).mem hj) uj fg.1 fg.2.1 ran⟩
    obtain_dep ⟨k,hk,bound⟩ := ZF.finite_nat_bound_l pairs zf hw small sub
    obtain_dep ⟨b,s,hb⟩ := hw.1.2 k hk
    refine ⟨b,hb,(rel i b).mpr ⟨⟨k,s.predecessor_mem⟩,?_⟩⟩
    intro l il t tl x tx
    have eq := ff.1.2 i m l im il
    subst l
    exact (s x).mpr (.inl (bound x ((ran x).mpr ⟨t,(rule t x).mpr ⟨(power t).mpr tl,tx⟩⟩))))
  have law i b ib := (rel i b).mp (read i b ib)
  exact ⟨a,⟨fn,fun i b ib => (law i b ib).1⟩,law⟩

/-- A new point gives a real of prefix codes bounded by that alphabet. -/
theoremₛ prefix_codes (hw : M.IsOmega w) (blocks : Mad.Blocks.Space pairs w D)
    (names : M.IsSetInjectionFromTo pairs E D w)
    (ff : M.IsSetFunctionFromTo pairs f w w) (bound : ∀ i b, ent i b a → Alphabet_d M f E i b)
    (x : M.Domain) : ∃ g, M.IsSetFunctionFromTo pairs g w w ∧ Bounding.Lt_d M g a ∧
      ∀ i m, ent i m f → ∀ t, M.MemberSubset t m → Agree_d M m t x →
        ∀ y, ent t y E → ent i y g := by
  obtainₛ g,fg,read := ⟪i ∈ w ↦ y ∈ w | ∃ m t, entry_sat_l(i,m,f) ∧ t ⊆ m ∧
    agree_sat_l(m,t,x) ∧ entry_sat_l(t,y,E)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨m,hm,im⟩ := ff.2.2 i hi
    obtain_dep ⟨t,_,tm,_,_,p⟩ := decompose Z m x
    obtain_dep ⟨y,_,ty⟩ := names.1.2.2 t (block_of_sub Z hw blocks hm tm)
    exact ⟨y,m,t,im,tm,patch_on p,ty⟩
  case unique =>
    rintro i _ y z ⟨m,t,im,tm,tx,ty⟩ ⟨n,r,j,rn,rx,rz⟩
    have eq := ff.1.2 i m n im j
    subst n
    have eq := same_on Z (link tx (flip rx)) tm rn
    subst r
    exact names.1.1.2 t y z ty rz
  case bound => exact fun _ _ _ ⟨_,_,_,_,_,p⟩ => names.1.output_mem_of_pairMember p
  refine ⟨g,fg,?_,fun i m im t tm tx y ty => (read i y).mpr
    ⟨ff.input_mem_of_pairMember im,m,t,im,tm,tx,ty⟩⟩
  intro i y b iy ib
  obtain_dep ⟨_,m,t,im,tm,_,ty⟩ := (read i y).mp iy
  exact (bound i b ib).2 m im t tm y ty

end CantorMass
end InfinitaryCombinatorics.CountableSupport
