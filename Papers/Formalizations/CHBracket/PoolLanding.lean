import Formalizations.CHBracket.QuotientInside
import Formalizations.CHBracket.TransferPattern
import Formalizations.CHBracket.ReflectTests
import Formalizations.CHBracket.SmallGenerators

/-!
# Dense terminal conditions in the quotient

On the selected terminal nodes, the value of the old color name lies
in the designated palette. On all remaining nodes the two marks will
already disagree on a sign.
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
namespace Transfer

set_predicate Terminal_d / terminal_m (k B R C κ K N I D W i q) in S :=
  ⟪∃ x ∈ N, ∃ s ∈ B, rd_entry0_sat_l(x,k,I) ∧ rd_entry0_sat_l(x,s,D) ∧
    rd_entry0_sat_l(q,s,R) ∧ (x ∈ W → shade_sat_l(B,R,C,i,κ,K,q))⟫

set_predicate Lands_d / lands_m (k B R C κ K N I D W i p) in S :=
  ⟪∀ q ∈ B, rd_entry0_sat_l(q,p,R) → ∃ y ∈ B, rd_entry0_sat_l(y,q,R) ∧
    Terminal_d(k,B,R,C,κ,K,N,I,D,W,i,y)⟫

end Transfer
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

namespace Setup
variable {A : Mixed M} {d : M.Domain} {c : A.N.Domain} (t : A.Setup d c)
open Independent

namespace Product
variable {t : A.Setup d c} (P : t.Product)
variable {p q B U V H W : A.N.Domain} {r s x y z a b i j X Y : M.Domain}
open Axiomatization Palette Cuts.Reflection Cuts.Reading
variable {D : t.T.M₀.X.Domain} {Z J : A.N.Domain}
variable {K L : M.Domain}
variable {F G O Q R h a' b' : A.N.Domain}
open Lifted.Tables.Pattern Transfer
variable {N E I D₀ W₀ F₀ Y₀ g₀ u₀ : M.Domain}
variable {n r' i' f g U' V' H' : A.N.Domain}

theorem terminal (ss : t.T.first.Has s) (l : Lands_d (S := M) t.T.κ₁ t.T.first.B t.T.first.R t.table.first
      A.length Y₀ N I D₀ W₀ i s) (v : P.L.Tail t.G x) (u : t.T.first.Le x s) :
    ∃ y, P.L.Tail t.G y ∧ t.T.first.Le y x ∧
      Terminal_d (S := M) t.T.κ₁ t.T.first.B t.T.first.R t.table.first
        A.length Y₀ N I D₀ W₀ i y := by
  have z := ZFC.models_zf_l A.P.z
  let B := t.T.first.B
  let R := t.T.first.R
  let C := t.table.first
  let k := t.T.κ₁
  let a := A.length
  obtainₛ X, h := ⟪p ∈ B | terminal_sat_l(k,B,R,C,a,Y₀,N,I,D₀,W₀,i,p)⟫
  obtain ⟨y,e,f,m⟩ := P.L.one.survives A.P.z t.gen (X := X) v (by
    intro q b' c'
    obtain ⟨p,b,y,d'⟩ := l _ b' (t.T.first.trans b' (P.L.one.has v) ss c' u)
    exact ⟨p,b,y,(h _).mpr ⟨b,d'⟩⟩)
  exact ⟨y,e,f,((h _).mp m).2⟩

theorem actual_shade (m : P.L.Tail t.G x)
    (l : Shade_d (S := M) t.T.first.B t.T.first.R t.table.first i A.length Y₀ x) :
    ∃ y, P.L.Tail t.G y ∧ t.T.first.Le y x ∧
      ∃ a, M.mem a Y₀ ∧ Palette.Cell_d (S := M) t.table.first i A.length a y := by
  have z := ZFC.models_zf_l A.P.z
  let B := t.T.first.B
  let C := t.table.first
  let k := A.length
  obtainₛ X, h := ⟪q ∈ B | ∃ a ∈ Y₀, Palette.cell_sat_l(C,i,k,a,q)⟫
  obtain ⟨y,e,f,r⟩ := P.L.one.survives A.P.z t.gen (X := X) m (by
    intro p b' c'
    obtain ⟨q,b,v,g⟩ := l _ b' c'
    exact ⟨q,b,v,(h _).mpr ⟨b,g⟩⟩)
  exact ⟨y,e,f,((h _).mp r).2⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
