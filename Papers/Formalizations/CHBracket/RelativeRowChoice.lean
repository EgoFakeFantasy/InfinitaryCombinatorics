import Formalizations.CHBracket.RelativeRowValues
import Formalizations.CHBracket.RelativeNormal

/-!
# Uniformizing the answers on a large set of rows

The witnessing function is internal. Outside the good rows it may
take any value. The selected values are below the critical point
on a large set, which is exactly what the first ultrapower needs.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

variable {S : Structure.{1}} {κ U D : S.Domain}

namespace Frame
variable (W : Frame (S := S) κ)

theorem select {R} (r : S.mem R W.U) :
    ∃ f : W.single.Rep, ∀ i, S.mem i κ → (∃ a, S.mem a κ ∧ Rd_entry_d i a R) →
      S.mem (W.single.val f i).val κ ∧ Rd_entry_d i (W.single.val f i).val R := by
  let T : W.X.Domain := ⟨_,r⟩
  let d := W.K
  have K := W.base
  have sep : Sep_schema_d W.X := W.separation
  obtainₛ A, h := ⟪i ∈ d | ∃ y ∈ d, Rd_entry_d(i,y,T)⟫ via sep
  obtain ⟨g,b,t⟩ := W.uniform (fun i (m : W.X.mem i A) => ((h i).mp m).2)
  obtain ⟨f,q⟩ := W.single.extend b W.K
  refine ⟨f,?_⟩
  rintro i m ⟨a,v,k⟩
  let x : W.X.Domain := ⟨_,W.small m⟩
  let y : W.X.Domain := ⟨_,W.small v⟩
  have e := q x m ((h x).mpr ⟨m,y,v,(W.entry_iff _ _ _).mpr k⟩)
  exact ⟨(b.bound_l e).2,(W.entry_iff _ _ _).mp (t _ _ e)⟩

theorem row_pressing (g : W.double.Rep)
    (u : W.single.Big (fun i => W.single.Big (fun j => S.mem (W.double.val g (W.pair i j)).val j))) :
    ∃ f : W.single.Rep, W.single.Big (fun i => S.mem (W.single.val f i).val κ ∧
      W.single.Big (fun j => W.double.val g (W.pair i j) = W.single.val f i)) := by
  obtain ⟨R,r,t⟩ := W.fibres g
  obtain ⟨f,q⟩ := W.select r
  refine ⟨f,W.single.mono u fun i m h => ?_⟩
  obtain ⟨v,e⟩ := W.slice g m
  have y : W.single.Big (fun j => S.mem (W.single.val v j).val j) :=
    W.single.mono h fun j n k => by rw [e j n]; exact k
  obtain ⟨a,b,p⟩ := W.regress v y
  have k : Rd_entry_d i a R := (t i a m b).mpr (W.single.mono p fun j n l => by
    rw [← e j n]; exact l)
  obtain ⟨s,d⟩ := q i m ⟨_,b,k⟩
  exact ⟨s,W.single.mono ((t _ _ m s).mp d) fun _ _ eq => Subtype.ext eq⟩

end Frame
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
