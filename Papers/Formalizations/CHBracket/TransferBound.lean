import Formalizations.CHBracket.TransferSeed
import Formalizations.CHBracket.ColorProjected
import Formalizations.CHBracket.QuotientUniform

/-!
# A single comparison at the starting root

All selected assignments are compared with the same cylinder test.
Shrink once so that every possible collision r can be paired with
all the indicated conditions over the restriction of r.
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

namespace Lifted.Tables
variable {T : Lifted S κ w} (C : T.Tables)
variable {i j p q a b d e f r s x y : S.Domain}
open Transfer
variable {N E I D W A K H U V Z' : S.Domain}
namespace Pattern
variable {C : T.Tables} (t : C.Pattern b N E I D W)
    (c : T.Paint d) (sK : S.MemberSubset K d)
    (X : T.M₀.X.Domain)
    {g u z : S.Domain}
variable (L : C.Roots) {G : S.Domain → Prop} (gen : Generic_d S T.ground.B T.ground.R T.ground.B G)
    {π : Hom C.marking} (h : C.Colours π c H) (sum : C.source.Sum H K V)
    (gb : G b)

def Rect (T : Lifted S κ w) {C : T.Tables} (X : T.M₀.X.Domain) (D W V : S.Domain)
    (L : C.Roots) (G : S.Domain → Prop) :=
  ∀ p x s, L.Tail G p → Rd_entry_d κ p (T.A.j X).val → S.mem x W →
    Rd_entry_d x s D → L.Below G p s V

def Bounded (T : Lifted S κ w) (C : T.Tables) (X : T.M₀.X.Domain) (D W V b g : S.Domain) :=
  T.ground.Has g ∧ T.ground.Le g b ∧
  ∀ r a x s q e, Trial_d (S := S) T.first.B T.first.R (T.A.j X).val g κ r →
    T.first.Cut κ r a → S.mem x W → Rd_entry_d x s D → T.first.Meet s a q →
    S.mem e C.D → KPair_d S e r q → S.mem e V

include t gen gb in
theorem bound (o : C.source.Open V) (h : Rect T X D W V L G) :
    ∃ g, G g ∧ Bounded T C X D W V b g := by
  have Z := T.W.zf
  let B := T.first.B
  let U := (T.A.j X).val
  obtainₛ A, l := ⟪p ∈ B | rd_entry0_sat_l(κ,p,U)⟫
  obtainₛ Y, n := ⟪s ∈ B | ∃ x ∈ W, rd_entry0_sat_l(x,s,D)⟫
  have tests : L.Rectangles G A Y V := by
    intro p s i j m _
    obtain ⟨_,x,k,v⟩ := (n _).mp j
    exact h _ _ _ m ((l _).mp i).2 k v
  obtain ⟨g,w,f⟩ := (L.test gen o).mp tests
  obtain ⟨u,a,ug,ub⟩ := gen.directed _ _ w gb
  have y := (gen.proper _ a).1
  refine ⟨u,a,y,ub,?_⟩
  rintro r b' x s q e ⟨i,j,p,m,k,rp⟩ root v z meet d pair
  have l' := (T.lower _).mpr root.1
  have r' := root.2.2 _ (T.on_ground y) ((T.lower _).mp y) j
  have le := (T.lower_order l' y).mpr r'
  have ag := T.ground.trans l' y (gen.proper _ w).1 le ug
  have q' := (C.parts d pair).2.2
  obtain ⟨b'',_,r'',q''⟩ := q'
  have e' := T.first.unique r'' root
  subst b''
  have m' := (t.nodes.bound_l z).2
  exact f e d ⟨r,q,pair,⟨p,(l _).mpr ⟨m,k⟩,m,rp⟩,
    s,(n s).mpr ⟨m',x,v,z⟩,m',meet.2.1⟩ ⟨b',(L.pair _ _ _ _ d pair).mpr ⟨root,q''⟩,ag⟩

end Pattern
end Lifted.Tables
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
