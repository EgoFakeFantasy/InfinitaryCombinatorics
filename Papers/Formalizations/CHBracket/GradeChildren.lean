import Formalizations.CHBracket.GradeReading
import Formalizations.CHBracket.CutRaise
import Formalizations.CHBracket.FactorAscend

/-!
# The canonical pair is well defined on ordinal codes

Uniqueness is literal on the numbered order even though the three
rows used to witness a table entry are not themselves unique.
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
variable {M N O E H G A T W U Z₀ m n e f g h₀ l i' j' m' n' s' t' r' v' z' : S.Domain}
open Palette
variable {π : Filtration S} {P : Run S π.k}

namespace Grading
variable {Δ : Grading π P F E M N}

namespace Slice
variable (l₀ : Slice Δ i j)
include l₀

theorem split (l : π.Level j p) : ∃ q r, IsSplit (S := S) M i p q r := by
  obtain ⟨a,ha,u⟩ := l₀.choose l
  obtain ⟨x,s,f⟩ := l₀.tr.read ha
  obtain ⟨b,c,d⟩ := l₀.tr.ordered l₀.sacks f
  obtain ⟨q,_,v⟩ := l₀.name d.2.1
  obtain ⟨r,_,w⟩ := l₀.name d.2.2.1
  exact ⟨q,r,l₀.split_in u v w d⟩

theorem split_spec (l : IsSplit (S := S) M i p q r) :
    π.Level j p ∧ π.Level j q ∧ π.Level j r ∧ π.Join q r p ∧
      ∃ x, π.Cut i p x ∧ π.Cut i q x ∧ π.Cut i r x := by
  obtain ⟨a,b,c,u,v,w,d⟩ := l₀.split_out l
  obtain ⟨x,s,t,z,f,g,h⟩ := l₀.tr.duo_read d
  obtain ⟨y,_,cy⟩ := Δ.code.fn.2.2 _ ((final_link l₀.before Δ.last).mem _ f.pre)
  exact ⟨l₀.here f.row u,l₀.here g.row v,l₀.here h.row w,
    Presentation.encode_join Δ.last Δ.code l₀.after g.row h.row f.row v w u
      (l₀.tr.duo_join l₀.sacks d),y,
    Presentation.encode Δ.last Δ.code l₀.ik l₀.before u f.pre cy f.cut,
    Presentation.encode Δ.last Δ.code l₀.ik l₀.before v g.pre cy g.cut,
    Presentation.encode Δ.last Δ.code l₀.ik l₀.before w h.pre cy h.cut⟩

theorem split_le (l : IsSplit (S := S) M i p q r) (k : IsSplit (S := S) M i p s t) :
    π.Le s q ∧ π.Le t r := by
  obtain ⟨a,b,c,u,v,w,d⟩ := l₀.split_out l
  obtain ⟨x,y,z,f,g,h,j⟩ := l₀.split_out k
  have pp := π.refl (Δ.code.bounds u).2
  have v₀ := l₀.tr.duo_mono l₀.sacks d j ((l₀.read_order d.1 j.1 u f).mp pp)
    ((l₀.read_order j.1 d.1 f u).mp pp)
  exact ⟨(l₀.read_order j.2.1 d.2.1 g v).mpr v₀.1,
    (l₀.read_order j.2.2.1 d.2.2.1 h w).mpr v₀.2⟩

theorem split_unique (l : IsSplit (S := S) M i p q r) (k : IsSplit (S := S) M i p s t) :
    q = s ∧ r = t := by
  have d := l₀.split_spec l
  have e := l₀.split_spec k
  obtain ⟨sq,tr⟩ := l₀.split_le l k
  obtain ⟨qs,rt⟩ := l₀.split_le k l
  exact ⟨π.anti d.2.1.1 e.2.1.1 qs sq,π.anti d.2.2.1.1 e.2.2.1.1 rt tr⟩

theorem descend (mk : S.mem m π.k) (d : S.SuccessorOf n m)
    (l : IsSplit (S := S) M i p q r) (k : IsSplit (S := S) M i s t u)
    (g : Preserves (S := S) N i n p s) :
    Preserves (S := S) N i m q t ∧ Preserves (S := S) N i m r u := by
  obtain ⟨a,b,c,ca,cb,cc,h⟩ := l₀.split_out l
  obtain ⟨x,y,z,cx,cy,cz,f⟩ := l₀.split_out k
  have kids := l₀.tr.guard_descend l₀.sacks d h f (l₀.read_guard h.1 f.1 ca cx g)
  exact ⟨l₀.guard_in mk cb cy kids.1,l₀.guard_in mk cc cz kids.2⟩

theorem restore (nk : S.mem n π.k) (d : S.SuccessorOf n m)
    (l : IsSplit (S := S) M i p q r) (g : Preserves (S := S) N i m q t)
    (v : Preserves (S := S) N i m r u) (xt : π.Cut i t x) (xu : π.Cut i u x) :
    ∃ s, IsSplit (S := S) M i s t u ∧ Preserves (S := S) N i n p s := by
  obtain ⟨a,b,c,ca,cb,cc,h⟩ := l₀.split_out l
  obtain ⟨_,y,_,cy,k⟩ := l₀.guard_out g
  obtain ⟨_,z,_,cz,f⟩ := l₀.guard_out v
  obtain ⟨x',hx,cx,e⟩ := Presentation.decode Δ.last Δ.code l₀.ik l₀.before cy xt
  obtain ⟨w,hw,cw,j⟩ := Presentation.align_code Δ.last Δ.code l₀.ik
    l₀.succ.predecessor_mem l₀.before l₀.after hx cx f.2.1 cz xu
  obtain ⟨t',vt⟩ := l₀.tr.decode k.2.1 e
  obtain ⟨u',vu⟩ := l₀.tr.decode hw j
  obtain ⟨s',m',n'⟩ := l₀.tr.restore l₀.sacks d h vt vu
    (l₀.read_guard h.2.1 k.2.1 cb cy g) (l₀.read_guard h.2.2.1 hw cc cw v)
  obtain ⟨s,_,cs⟩ := l₀.name m'.1
  exact ⟨s,l₀.split_in cs cy cw m',l₀.guard_in nk ca cs n'⟩

end Slice
end Grading
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
