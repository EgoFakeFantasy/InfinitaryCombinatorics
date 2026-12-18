import CantorPositive

/-! A uniform finite bound on all exceptional columns at a fixed precision. -/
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

/-- The union of the bad parts in C outside U is null. -/
theoremₛ bad_union (hw : M.IsOmega w) (power : pow P w)
    (cp : M.MemberSubset C P) (sub : M.MemberSubset I w)
    (bad : ∀ j, M.mem j I → Bad_d pairs w P U C E k j)
    (cover : ∀ x, M.mem x X → M.mem x C ∧ ¬ M.mem x U ∧ ∃ j, M.mem j I ∧ Vacant_d M E k j x) :
    Null_d pairs w P X := by
  obtainₛ Y,diff := ⟪x ∈ C | x ∉ U⟫
  obtain_dep ⟨R,ri,read⟩ := cell_family Z I Y E k
  apply countable_union Z hw power (trans Z ri (inc Z sub))
  · intro A ha
    obtain_dep ⟨j,hj,part⟩ := (read A).mp ha
    obtain_dep ⟨B,b,thin⟩ := bad j hj
    have bp : M.MemberSubset B P := fun x h => cp x ((b x).mp h).1
    apply Classical.byContradiction
    apply fun no => thin ((rich_iff Z bp (X := A) ?_).mpr no)
    intro x
    refine (part x).trans ⟨?_,?_⟩
    · rintro ⟨xy,v⟩
      obtain ⟨xc,xu⟩ := (diff x).mp xy
      exact ⟨(b x).mpr ⟨xc,v⟩,xu⟩
    rintro ⟨xb,xu⟩
    obtain ⟨xc,v⟩ := (b x).mp xb
    exact ⟨(diff x).mpr ⟨xc,xu⟩,v⟩
  intro x hx
  obtain_dep ⟨xc,xu,j,hj,v⟩ := cover x hx
  obtain_dep ⟨A,a⟩ := cell Z Y E k j
  exact ⟨A,(read A).mpr ⟨j,hj,a⟩,(a x).mpr ⟨(diff x).mpr ⟨xc,xu⟩,v⟩⟩

/-- Delete finitely many exceptional cells. The remaining clopen
retains at least half the witness budget for C outside U. -/
theoremₛ remainder (hw : M.IsOmega w) (power : pow P w)
    (g : Grid pairs w E) (hk : M.mem k w) (dk : M.mem d k)
    (cl : Clopen_d M w P C) (heavy : Heavy_d pairs w P U C d)
    (sub : M.MemberSubset I w) (fi : fin I)
    (bad : ∀ j, M.mem j I → Bad_d pairs w P U C E k j) :
    ∃ L, Clopen_d M w P L ∧ ¬ Tiny_d pairs w k L ∧
      ∀ x, M.mem x L → ∀ j, M.mem j I → ¬ Vacant_d M E k j x := by
  obtain_dep ⟨R,ri,read⟩ := cell_family Z I P E k
  obtainₛ A,un := ⟪⋃R⟫
  obtain_dep ⟨n,hn,bound⟩ := fi
  have ca : Clopen_d M w P A := by
    refine clopen_finite_union Z hw ⟨n,hn,trans Z ri bound⟩ ?_ un
    intro Y hy
    obtain_dep ⟨j,hj,y⟩ := (read Y).mp hy
    exact (cell_cost Z hw power g hk (sub j hj) y).1
  obtainₛ L,cut := ⟪x ∈ C | x ∉ A⟫
  have lc := clopen_diff Z hw cl ca cut
  refine ⟨L,lc,?_,?_⟩
  · intro tiny
    obtainₛ X,part := ⟪x ∈ C | x ∉ U ∧ x ∈ A⟫
    have small : Null_d pairs w P X := by
      refine bad_union Z hw power cl.1 sub bad ?_
      intro x hx
      obtain ⟨xc,xu,xa⟩ := (part x).mp hx
      obtain_dep ⟨Y,hy,xy⟩ := (un x).mp xa
      obtain_dep ⟨j,hj,y⟩ := (read Y).mp hy
      exact ⟨xc,xu,j,hj,((y x).mp xy).2⟩
    obtain_dep ⟨V,op,cheap,xv⟩ := small.2 k hk
    obtainₛ W,both := ⟪L ∪ V⟫
    have lo := open_of_clopen lc
    refine heavy ⟨W,open_union lo op both,light_pair Z hw power hk dk lo op (light Z P tiny)
      cheap (fun x => (both x).mp),?_⟩
    intro x xc xu
    by_cases xa : M.mem x A
    · exact (both x).mpr (.inr (xv x ((part x).mpr ⟨xc,xu,xa⟩)))
    exact (both x).mpr (.inl ((cut x).mpr ⟨xc,xa⟩))
  intro x hx j hj v
  obtain_dep ⟨Y,y⟩ := cell Z P E k j
  exact ((cut x).mp hx).2 ((un x).mpr ⟨Y,(read Y).mpr ⟨j,hj,y⟩,(y x).mpr ⟨lc.1 x hx,v⟩⟩)

/-- The number of exceptions at precision k is bounded by 4^k
whenever the witness exponent for positivity is below k. -/
theoremₛ exceptions (hw : M.IsOmega w) (power : pow P w)
    (g : Grid pairs w E) (hk : M.mem k w) (dk : M.mem d k)
    (cl : Clopen_d M w P C) (heavy : Heavy_d pairs w P U C d)
    (bits : pow T k) (size : prod S T T) (sub : M.MemberSubset I w)
    (bad : ∀ j, M.mem j I → Bad_d pairs w P U C E k j) : card I S := by
  have ft := small_words Z hw hk bits
  apply finite_test Z hw (ZF.finite_product_l pairs zf hw ft ft size)
  intro J ji fj
  have jw : M.MemberSubset J w := fun i hi => sub i (ji i hi)
  obtain_dep ⟨L,lc,big,avoid⟩ := remainder Z hw power g hk dk cl heavy jw fj
    (fun j hj => bad j (ji j hj))
  exact missed_columns Z hw power g hk fj jw lc (fun h => big ⟨T,bits,h⟩) avoid bits size

end CantorMass
end InfinitaryCombinatorics.CountableSupport
