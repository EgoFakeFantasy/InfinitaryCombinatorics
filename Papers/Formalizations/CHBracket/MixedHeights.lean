import Formalizations.CHBracket.HeightTransfer
import Formalizations.CHBracket.MixedGradeSource

/-!
# Heights in the image iteration and its checked copy

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}
open Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

namespace Mixed
variable (A : Mixed M)
open Cuts YesMetaZFC.SetTheory.InnerModel

open Axiomatization Axiomatization.Inside Heights

theorem height_iff {k w B R L E Y H : M.Domain} : Data_d (S := M) k w B R L E Y H ↔
    Data_d (S := A.N) (A.e k) (A.e w) (A.e B) (A.e R) (A.e L) (A.e E) (A.e Y) (A.e H) := by
  let ρ : Env M 8 := ⟨![k,w,B,R,L,E,Y,H],fun _ => k⟩
  exact (heightData_sat_l A.P.z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)).symm.trans
    ((delta0_image_l A.e A.map.inj A.map.full (heightData_delta ..) ρ).trans
      (heightData_sat_l A.map.zfc.1 _ _ _ _ _ _ _ _ _))

namespace Setup
variable {A : Mixed M} {d : M.Domain} {c : A.N.Domain} (t : A.Setup d c)
open Independent

theorem exists_heights {g : t.GradingData} (u : t.Coded g) :
    ∃ H, Data_d (S := M) t.T.first.k A.P.ω t.T.first.B t.T.first.R t.T.first.L
      g.first.E g.first.M H ∧
      Data_d (S := A.N) t.successorOrder.k (A.e A.P.ω) t.successorOrder.B
        t.successorOrder.R t.successorOrder.L g.actual.E g.actual.M (A.e H) := by
  have ow := t.T.hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l A.P.z))
  obtain ⟨H,h⟩ := Heights.table t.T.W.base t.T.W.separation
    ((t.T.W.ordinal_iff t.T.nat).mpr ow) t.T.B t.T.R g.E g.M
  have r := (t.T.M₀.heightRules t.T.nat t.T.B t.T.R g.E g.M H).mp h
  have b := Heights.barrier (t.history u) A.count t.T.hw r
  have v := (t.T.j₁.heightData t.T.W.K t.T.nat t.T.B t.T.R t.T.L g.E g.M H).mp ⟨r,b⟩
  rw [t.T.small_nat] at v
  exact ⟨_,v,A.height_iff.mp v⟩

end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
