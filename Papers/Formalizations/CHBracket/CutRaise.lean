import Formalizations.CHBracket.RowRaise

/-! # Changing representatives and lifting joins of numbered conditions -/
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

namespace Presentation
variable {π : Filtration S} {P : Run S π.k} (h : P.Row π.k D V)
    (C : Presentation (pairing P.z) π.k D V P.F π.B π.R π.L F)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))
include h C

theorem encode_apart (u : Entry_d S p' p F) (v : Entry_d S q' q F)
    (f : Apart_d (S := S) D V p' q') : Apart_d (S := S) π.B π.R p q := by
  have o := (P.stable h).1.order
  intro x hx xp xq
  obtain ⟨y,hy,c⟩ := C.onto x hx
  exact f y hy ((C.read_order o c u).mp xp) ((C.read_order o c v).mp xq)

theorem decode_apart (d : P.Row j X Y) (hp : S.mem p' X) (hq : S.mem q' X)
    (u : Entry_d S p' p F) (v : Entry_d S q' q F)
    (f : Apart_d (S := S) π.B π.R p q) : Apart_d (S := S) X Y p' q' := by
  have l := final_link d h
  have o := (P.stable h).1.order
  intro x hx xp xq
  obtain ⟨y,hy,c⟩ := C.fn.2.2 x (l.mem _ hx)
  exact f y hy ((C.read_order o c u).mpr ((l.order _ _ hx hp).mpr xp))
    ((C.read_order o c v).mpr ((l.order _ _ hx hq).mpr xq))

theorem encode_join (d : P.Row j X Y) (hp : S.mem p' X) (hq : S.mem q' X) (hr : S.mem s X)
    (u : Entry_d S p' p F) (v : Entry_d S q' q F) (w : Entry_d S s r F)
    (f : Join_d (S := S) X Y p' q' s) : π.Join p q r := by
  have o := (P.stable h).1.order
  have g := raise_join P.z (final_link d h) o hp hq hr f
  have a := g.1
  exact ⟨upper_fork h C u v w ⟨(C.bounds u).1,(C.bounds v).1,(C.bounds w).1,
    a.1,a.2.1,a.2.2.1,a.2.2.2⟩,fun x hx xp xq => by
    obtain ⟨y,hy,c⟩ := C.onto _ hx
    exact (C.read_order o w c).mpr (g.2 _ hy ((C.read_order o u c).mp xp)
      ((C.read_order o v c).mp xq))⟩

theorem align_code {E H : S.Domain} (ik : S.mem i π.k) (ij : S.mem i j)
    (b₀ : P.Row i E H) (d : P.Row j X Y) (hx : S.mem x' E)
    (c : Entry_d S x' x F) (hq : S.mem q' X) (v : Entry_d S q' q F)
    (f : π.Cut i q x) : ∃ s, S.mem s X ∧ Entry_d S s q F ∧ S.IsRestrictionOf I x' s i := by
  obtain ⟨y,hy,e,t⟩ := decode h C ik b₀ v f
  have l := final_link b₀ h
  have m := final_link d h
  have n := P.linked b₀ d ((P.it.1.conditions.1.mem (P.index d)).transitive.memberSubset ij)
  obtain ⟨xy,yx⟩ := (C.same c e).mp rfl
  obtain ⟨s,hs,k,sq,qs⟩ := align P.z n (P.stable d).1.order hx hy hq t
    ((l.order _ _ hx hy).mp xy) ((l.order _ _ hy hx).mp yx)
  obtain ⟨z,_,w⟩ := C.fn.2.2 s (m.mem _ hs)
  have eq := (C.same w v).mpr ⟨(m.order _ _ hs hq).mpr sq,(m.order _ _ hq hs).mpr qs⟩
  exact ⟨s,hs,eq ▸ w,k⟩

end Presentation
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
