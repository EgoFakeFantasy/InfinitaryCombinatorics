import CantorColumns

/-! A disjoint-image bound on the number of cells missed at one row. -/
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
set_predicate Exclusive_d / exclusive_m (E k I j x) in M :=
  ⟪vacant_sat_l(E,k,j,x) ∧ ∀ i ∈ I, vacant_sat_l(E,k,i,x) →
    Formula.satisfies_extensionalEq_iff_eq(j,i)⟫

/-- Clear just column j. A word previously avoiding all the cells
now belongs to exactly one of them. Restoring the deleted bits
uses at most the number of binary words of length k. -/
theoremₛ erase_column (hw : M.IsOmega w) (g : Grid pairs w E) (hk : M.mem k w)
    (hj : M.mem j w) (u : pow U n) (a : Words_d M n L A)
    (avoid : ∀ z, M.mem z L → ∀ i, M.mem i I → ¬ Vacant_d M E k i z)
    (part : ∀ x, M.mem x B ↔ M.mem x U ∧ Exclusive_d M E k I j x)
    (bits : pow T k) (tb : prod W T B) : card A W := by
  obtain_dep ⟨D,col,_,_,f,dk⟩ := column Z hw g hk hj
  obtainₛ F,slots := ⟪𝒫(D)⟫
  obtainₛ V,fb := ⟪F × B⟫ using pairs
  refine trans Z (restore_bits Z fb (D := D) ?_)
    (product Z fb tb (ZF.power_injection_l pairs zf slots bits dk) (refl Z B))
  intro z hz
  obtain ⟨zl,zn⟩ := (a z).mp hz
  obtain_dep ⟨t,x,td,xz,off,write⟩ := decompose Z D z
  refine ⟨t,x,(slots t).mpr td,(part x).mpr ⟨(u x).mpr (fun y h => zn y (xz y h)),?_,?_⟩,write⟩
  · exact fun b cb bx => ((off b).mp bx).2 ((col b).mpr cb)
  intro i hi vacant
  apply Classical.byContradiction
  intro ne
  apply avoid z zl i hi
  exact fun b cb bz => vacant b cb ((off b).mpr ⟨bz,
    fun bd => ne (disjoint_columns Z g ((col b).mp bd) cb)⟩)

/-- A finite family of columns missed by a clopen of measure
greater than 1/|D| has size at most |D| · 2^k. This packing proof
uses only internal finite products, even for nonstandard k. -/
theoremₛ missed_columns (hw : M.IsOmega w) (power : pow P w)
    (g : Grid pairs w E) (hk : M.mem k w) (fi : fin I) (sub : M.MemberSubset I w)
    (cl : Clopen_d M w P L) (big : ¬ Cost_d pairs w D L)
    (avoid : ∀ z, M.mem z L → ∀ i, M.mem i I → ¬ Vacant_d M E k i z)
    (bits : pow T k) (size : prod S D T) : card I S := by
  obtain_dep ⟨n,hn,dec⟩ := cl.2
  obtain_dep ⟨A,a⟩ := words Z n L
  obtainₛ U,u := ⟪𝒫(n)⟫
  obtainₛ W,un := ⟪I ∪ U⟫
  obtainₛ H,graph,read := ⟪j,x ∈ W | exclusive_sat_l(E,k,I,j,x)⟫ using pairs
  apply lower_sum Z hw fi (small_words Z hw hn u) ((u n).mpr (fun _ h => h)) (H := H)
  · intro i j x _ hj _ ix jx
    exact ((read i x).mp ix).2.2.2 j hj ((read j x).mp jx).2.2.1
  intro j hj B part
  obtainₛ V,tb := ⟪T × B⟫ using pairs
  have av : card A V := by
    apply erase_column Z hw g hk (sub j hj) u a avoid _ bits tb
    intro x
    exact (part x).trans ⟨fun h => ⟨h.1,((read j x).mp h.2).2.2⟩,
      fun h => ⟨h.1,(read j x).mpr ⟨(un j).mpr (.inl hj),(un x).mpr (.inr h.1),h.2⟩⟩⟩
  obtainₛ X,da := ⟪D × A⟫ using pairs
  obtainₛ Y,dv := ⟪D × V⟫ using pairs
  obtainₛ Z',sb := ⟪S × B⟫ using pairs
  exact ⟨Z',sb,trans Z (down Z (large_words Z hw power hn dec u a big) da)
    (trans Z (product Z da dv (refl Z D) av) (unassoc Z size sb tb dv))⟩

end CantorMass
end InfinitaryCombinatorics.CountableSupport
