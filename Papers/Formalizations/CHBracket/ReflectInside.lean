import Formalizations.CHBracket.ReflectVertex
import Formalizations.CHBracket.QuotientInside

/-!
# The reflection assertion inside the actual extension

The test index set can be new. Its size and all the statements about
the independent tail are interpreted in the extension.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}
namespace Reflection
open Palette
variable {B R L X Y F A i r g p s x q u v : S.Domain} {G : S.Domain → Prop}

set_predicate DenseRows_d / denseRows_m (Q R D i H s) in S :=
  ⟪∀ r ∈ H, ∀ p ∈ Q, rd_entry0_sat_l(p,s,R) → ∃ x ∈ Q, rd_entry0_sat_l(x,p,R) ∧
    ∃ y ∈ Q, rd_entry0_sat_l(x,y,R) ∧ cell_sat_l(D,i,r,r,y)⟫

set_predicate Accepts_d / accepts_m (G A i H) in S :=
  ⟪∀ r ∈ H, ∃ p ∈ G, cell_sat_l(A,i,r,r,p)⟫

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Reflects_d / reflects_m (k X U G Q R A D) in S using I :=
  ⟪∀ H L, H ⊆ k → Formula.satisfies_cardinalLessOrEqual_iff(H,X) → L ∈ U →
    ∀ s ∈ Q, DenseRows_d(Q,R,D,k,H,s) → ∃ i ∈ L, Accepts_d(G,A,i,H)⟫

end Reflection
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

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
open Axiomatization Axiomatization.Inside
open Palette

theorem cell_iff {F x y a p : M.Domain} : Cell_d (S := M) F x y a p ↔
    Cell_d (S := A.N) (A.e F) (A.e x) (A.e y) (A.e a) (A.e p) := by
  let ρ : Env M 5 := ⟨![F,x,y,a,p],fun _ => F⟩
  exact (cell_sat_l A.P.z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
    ((delta0_image_l A.e A.map.inj A.map.full (cell_delta ..) ρ).trans
      (cell_sat_l A.map.zfc.1 _ _ _ _ _ _))

end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end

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

namespace Setup
variable {A : Mixed M} {d : M.Domain} {c : A.N.Domain} (t : A.Setup d c)
open Independent

namespace Product
variable {t : A.Setup d c} (P : t.Product)
variable {p q B U V H W : A.N.Domain} {r s x y z a b i j X Y : M.Domain}
open Axiomatization
variable {F β : M.Domain}
open Palette Cuts.Reflection
variable (D : t.T.M₀.X.Domain)

theorem demands (v : DenseRows_d (S := A.N) P.Q (A.e t.T.first.R)
    (A.e (t.T.A.j D).val) (A.e A.length) H (A.e s)) (m : A.N.mem (A.e r) H) :
    P.L.Demands t.G (t.T.A.j D).val A.length r s := by
  intro p k l
  obtain ⟨x,n,f,y,a,e,j⟩ := v _ m _ (P.tail.read.mpr k) (A.entry_iff.mp l)
  obtain ⟨u,g,rfl⟩ := (P.tail _).mp n
  obtain ⟨w,z,rfl⟩ := (P.tail _).mp a
  exact ⟨u,g,A.entry_iff.mpr f,w,z,A.entry_iff.mpr e,A.cell_iff.mpr j⟩

theorem accepts (sub : A.N.MemberSubset H (A.e X)) :
    Accepts_d (S := A.N) P.G (A.e D.val) (A.e i) H ↔
      ∀ r, A.N.mem (A.e r) H → ∃ p, t.G p ∧ Cell_d (S := M) D.val i r r p := by
  constructor
  · intro w r h
    obtain ⟨p,g,c⟩ := w _ h
    obtain ⟨q,k,rfl⟩ := (P.filter _).mp g
    exact ⟨q,k,A.cell_iff.mpr c⟩
  intro w r h
  obtain ⟨u,_,rfl⟩ := (A.map.full _ _).mp (sub _ h)
  obtain ⟨q,g,c⟩ := w _ h
  exact ⟨_,P.filter.read.mpr g,A.cell_iff.mp c⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
