import Formalizations.CHBracket.ReflectRoot

/-!
# A ground witness for simultaneous open tests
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

namespace Lifted.Tables.Roots
variable {T : Lifted S κ w} {C : T.Tables} (P : C.Roots) {i j p q r a b c : S.Domain}
open Cuts.Reflection Palette
variable {g s X Y L : S.Domain} {F A : T.M₀.X.Domain}
  {G : S.Domain → Prop}
    (gen : Generic_d S T.ground.B T.ground.R T.ground.B G)

def Demands (G : S.Domain → Prop) (A i r s : S.Domain) :=
  ∀ p, P.Tail G p → T.first.Le p s →
    ∃ x, P.Tail G x ∧ T.first.Le x p ∧
      ∃ y, P.Tail G y ∧ T.first.Le x y ∧ Cell_d (S := S) A i r r y

include gen in
theorem reflect (l : S.mem L T.W.D) (x : S.mem X κ) (y : S.mem Y κ)
    (a : P.Tail G s)
    (d : ∀ r, S.mem r X → (∃ q, S.mem q Y ∧ G q ∧ Rd_entry_d r q F.val) →
      P.Demands G (T.A.j A).val κ r s) :
    ∃ i, S.mem i L ∧
      ∀ r, S.mem r X → (∃ q, S.mem q Y ∧ G q ∧ Rd_entry_d r q F.val) →
        ∃ p, G p ∧ Cell_d (S := S) A.val i r r p := by
  by_contra no
  obtain ⟨g,k,f⟩ := Cuts.Reflection.failure (A := A.val) (L := L) (X := X) (Y := Y) (F := F.val)
    T.W.zfc P.one.base gen (fun i m h => no ⟨i,m,h⟩)
  obtain ⟨p,m,v,r,u,b,h⟩ := P.encounter (F := F) (A := A) gen l x y a k f
  obtain ⟨x,g,l,z,c,e,t⟩ := d _ u b p m v
  exact h _ (P.one.has g) l ⟨_,P.one.has c,e,t⟩

end Lifted.Tables.Roots
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
