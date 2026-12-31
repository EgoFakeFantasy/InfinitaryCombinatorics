import Formalizations.CHBracket.GradeChildren
import Formalizations.CHBracket.FactorCover

/-!
# Graded prefix replacement and a cover rule on ordinal codes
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

theorem guard_prefix (mk : S.mem m π.k) (lp : π.Level j p) (ly : π.Level i y)
    (v : π.Meet p y q) : Preserves (S := S) N i m p q := by
  have ly' := π.level_mono (.inr l₀.jk) (.inr l₀.succ.predecessor_mem) ly
  have lq := π.at_level (.inr l₀.jk) lp ly' v
  obtain ⟨p',hp,cp⟩ := l₀.choose lp
  obtain ⟨q',hq,cq⟩ := l₀.choose lq
  obtain ⟨x,s,f⟩ := l₀.tr.read hp
  obtain ⟨a,_,ca⟩ := Δ.code.fn.2.2 _ ((final_link l₀.before Δ.last).mem _ f.pre)
  have pa := Presentation.encode Δ.last Δ.code l₀.ik l₀.before cp f.pre ca f.cut
  have ne : i ≠ π.k := fun e =>
    KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l P.z)) π.k (e ▸ l₀.ik)
  obtain ⟨y',hy,cy⟩ := P.from_level Δ.code l₀.before (ly.2.resolve_left ne)
  have ly₀ := l₀.tr.link.mem _ hy
  have qp := (l₀.read_order hq hp cq cp).mp v.2.1
  obtain ⟨z,t,g⟩ := l₀.tr.read hq
  obtain ⟨b,_,cb⟩ := Δ.code.fn.2.2 _ ((final_link l₀.before Δ.last).mem _ g.pre)
  have qb := Presentation.encode Δ.last Δ.code l₀.ik l₀.before cq g.pre cb g.cut
  have ba := π.mono v.1 lp.1 v.2.1 qb pa
  have by' := qb.2.2 _ ly.1 ly v.2.2.1
  have bz := (final_link l₀.before Δ.last).order
  have read := Δ.code.read_order (P.stable Δ.last).1.order cb ca
  have za := (bz _ _ g.pre f.pre).mp (read.mp ba)
  obtain ⟨r,h,keep,rz,glb⟩ := l₀.tr.replace_prefix (m := m) l₀.sacks f g.pre za
  have qz := l₀.tr.link.below _ _ hq g.cut
  have qr := glb _ hq qp qz
  have ry := l₀.tr.finish.trans _ _ _ h.row (l₀.tr.link.mem _ g.pre) ly₀ rz
    ((l₀.read_order (l₀.tr.link.mem _ g.pre) ly₀ cb cy).mp by')
  obtain ⟨w,hw,cw⟩ := l₀.name h.row
  have wq := v.2.2.2 w hw.1 ((l₀.read_order h.row hp cw cp).mpr keep.2.2.1)
    ((l₀.read_order h.row ly₀ cw cy).mpr ry)
  have eq := π.anti hw.1 v.1 wq ((l₀.read_order hq h.row cq cw).mpr qr)
  exact l₀.guard_in mk cp (eq ▸ cw) keep

theorem cover (mk : S.mem m π.k) (lp : π.Level j p) (lq : π.Level j q)
    (qx : π.Cut i q x) (ra : π.Cut i r a) (sb : π.Cut i s b)
    (h : Divides_d (S := S) π.B π.R a b x)
    (u : Preserves (S := S) N i m p r) (v : Preserves (S := S) N i m p s)
    (rq : π.Le r q) (sq : π.Le s q) (qp : π.Le q p) :
    Preserves (S := S) N i m p q := by
  obtain ⟨p',hp,cp⟩ := l₀.choose lp
  obtain ⟨q',hq,cq⟩ := l₀.choose lq
  obtain ⟨_,r',_,cr,r₀⟩ := l₀.guard_out u
  obtain ⟨_,s',_,cs,s₀⟩ := l₀.guard_out v
  obtain ⟨x',hx,cx,kx⟩ := Presentation.decode Δ.last Δ.code l₀.ik l₀.before cq qx
  obtain ⟨a',ha,ca,ka⟩ := Presentation.decode Δ.last Δ.code l₀.ik l₀.before cr ra
  obtain ⟨b',hb,cb,kb⟩ := Presentation.decode Δ.last Δ.code l₀.ik l₀.before cs sb
  obtain ⟨_,g⟩ := l₀.tr.decode hq kx
  obtain ⟨_,f⟩ := l₀.tr.decode r₀.2.1 ka
  obtain ⟨_,j⟩ := l₀.tr.decode s₀.2.1 kb
  have fork := Presentation.lower_fork Δ.last Δ.code l₀.before ha hb hx ca cb cx h
  exact l₀.guard_in mk cp cq (l₀.tr.guard_cover l₀.sacks g f j fork.cover
    (l₀.read_guard hp f.row cp cr u) (l₀.read_guard hp j.row cp cs v)
    ((l₀.read_order f.row hq cr cq).mp rq) ((l₀.read_order j.row hq cs cq).mp sq)
    ((l₀.read_order hq hp cq cp).mp qp))

end Slice
end Grading
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
