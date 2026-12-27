import Formalizations.CHBracket.CutFirstSplit

/-!
# Splitting and reassembling full conditions

The two refinements can be arbitrary below their respective branches.
Once their earlier prefixes agree they can be combined. Their join
remains below any common bound and has that exact earlier prefix.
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
variable {J i j p q a b c x y : S.Domain}
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}

namespace Filtration
variable (π : Filtration S)

theorem apart_mono (hp : π.Has p) (hq : π.Has q) (ha : π.Has a) (hb : π.Has b)
    (ap : π.Le a p) (bq : π.Le b q) (f : π.Apart p q) : π.Apart a b :=
  fun _ m u v => f _ m (π.trans m ha hp u ap) (π.trans m hb hq v bq)

theorem separate (f : π.Flexible i j) (ij : S.mem i j) (jk : S.mem j π.k)
    (hp : π.Has p) (px : π.Cut i p x) :
    ∃ q r a b, π.Has q ∧ π.Has r ∧ π.Le q p ∧ π.Le r p ∧
      π.Cut i q x ∧ π.Cut i r x ∧ π.Cut j q a ∧ π.Cut j r b ∧ π.Apart a b := by
  have v : π.Valid j := .inr jk
  obtain ⟨z,pz⟩ := π.cut v hp
  have zx := π.past v (.inr ij) hp pz px
  obtain ⟨a,_,b,_,⟨ha,ax,az⟩,⟨hb,bx,bz⟩,ab⟩ := (f _ pz.1.1 pz.1 _ px.1.1 zx).1
  obtain ⟨q,u,qa⟩ := π.extend v hp pz ha az
  obtain ⟨r,w,rb⟩ := π.extend v hp pz hb bz
  exact ⟨q,r,a,b,u.1,w.1,u.2.1,w.2.1,π.compose v (.inr ij) u.1 qa ax,
    π.compose v (.inr ij) w.1 rb bx,qa,rb,ab⟩

theorem siblings (h : π.Combines) (f : π.Flexible i j)
    (ij : S.mem i j) (jk : S.mem j π.k) (hp : π.Has p) (hq : π.Has q)
    (px : π.Cut i p x) (qx : π.Cut i q x) (pa : π.Cut j p a)
    (qb : π.Cut j q b) (ab : π.Apart a b) :
    ∃ r z, π.Has r ∧ π.Cut i r x ∧ π.Cut j r z ∧ π.Join a b z ∧
      π.Join p q r ∧ π.Meet r a p ∧ π.Meet r b q := by
  have v : π.Valid j := .inr jk
  have ax := π.past v (.inr ij) hp pa px
  have bx := π.past v (.inr ij) hq qb qx
  obtain ⟨z,_,hz,zx,t⟩ := (f _ pa.1.1 pa.1 _ px.1.1 ax).2 _ qb.1.1 qb.1 bx ab
  obtain ⟨r,hr,rz,g,m,n⟩ := π.join_over h jk hp hq pa qb hz t
  exact ⟨r,z,hr,π.compose v (.inr ij) hr rz zx,rz,t,g,m,n⟩

end Filtration
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
