import Formalizations.CHBracket.CutFork

/-!
# Changing between a numbered order and a row

Representatives may be chosen independently. To lower a predense fork
from the entire numbered order to an earlier row we project the witness
of predensity, which need not itself be on the earlier level.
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

namespace Presentation
variable {π : Filtration S} {P : Run S π.k} (h : P.Row π.k D V)
    (C : Presentation (pairing P.z) π.k D V P.F π.B π.R π.L F)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))
include h C

theorem encode (ik : S.mem i π.k) (d : P.Row i X Y)
    (c : Entry_d S p' p F) (ha : S.mem a' X) (e : Entry_d S a' a F)
    (f : S.IsRestrictionOf I a' p' i) : π.Cut i p a := by
  have ne : i ≠ π.k := fun t =>
    KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l P.z)) π.k (t ▸ ik)
  exact (π.proper_cut ne).mpr (P.cut_code h C ik d c ha e f)

theorem decode (ik : S.mem i π.k) (d : P.Row i X Y)
    (c : Entry_d S p' p F) (v : π.Cut i p a) :
    ∃ a', S.mem a' X ∧ Entry_d S a' a F ∧ S.IsRestrictionOf I a' p' i := by
  have l := final_link d h
  obtain ⟨x,hx,f⟩ := l.restrict _ (C.bounds c).1
  obtain ⟨b,_,e⟩ := C.fn.2.2 _ (l.mem _ hx)
  have eq := π.unique (encode h C ik d c hx e f) v
  exact ⟨x,hx,eq ▸ e,f⟩

theorem lower_fork (d : P.Row i X Y)
    (ha : S.mem a' X) (hb : S.mem b' X) (hu : S.mem u' X)
    (ca : Entry_d S a' a F) (cb : Entry_d S b' b F) (cu : Entry_d S u' u F)
    (f : Divides_d (S := S) π.B π.R a b u) : Blend.Fork X Y a' b' u' := by
  have o := (P.stable h).1.order
  have l := final_link d h
  refine ⟨ha,hb,hu,(l.order _ _ ha hu).mp ((C.read_order o ca cu).mp f.1),
    (l.order _ _ hb hu).mp ((C.read_order o cb cu).mp f.2.1),?_,?_⟩
  · intro x hx xa xb
    obtain ⟨y,hy,c⟩ := C.fn.2.2 _ (l.mem _ hx)
    exact f.2.2.1 y hy ((C.read_order o c ca).mpr ((l.order _ _ hx ha).mpr xa))
      ((C.read_order o c cb).mpr ((l.order _ _ hx hb).mpr xb))
  intro x hx xu
  obtain ⟨y,hy,c⟩ := C.fn.2.2 _ (l.mem _ hx)
  obtain ⟨v,hv,vy,g⟩ := f.2.2.2 _ hy ((C.read_order o c cu).mpr ((l.order _ _ hx hu).mpr xu))
  obtain ⟨s,hs,w⟩ := C.onto _ hv
  obtain ⟨t,ht,k⟩ := l.restrict _ hs
  have back z z' (hz : S.mem z' X) (cz : Entry_d S z' z F) (e : π.Le v z) :=
    l.mono _ _ _ _ hs (l.mem _ hz) k (self_restrict P.z (l.rows _ hz)) ((C.read_order o w cz).mp e)
  exact ⟨t,ht,back _ _ hx c vy,g.imp (back _ _ ha ca) (back _ _ hb cb)⟩

theorem upper_fork (cp : Entry_d S p' p F) (cq : Entry_d S q' q F)
    (cr : Entry_d S s r F) (f : Blend.Fork D V p' q' s) :
    Divides_d (S := S) π.B π.R p q r := by
  have o := (P.stable h).1.order
  refine ⟨(C.read_order o cp cr).mpr f.le,(C.read_order o cq cr).mpr f.ge,?_,?_⟩
  · intro x hx xp xq
    obtain ⟨t,ht,w⟩ := C.onto _ hx
    exact f.apart t ht ((C.read_order o w cp).mp xp) ((C.read_order o w cq).mp xq)
  intro x hx xr
  obtain ⟨t,ht,w⟩ := C.onto _ hx
  obtain ⟨y,hy,yt,g⟩ := f.cover _ ht ((C.read_order o w cr).mp xr)
  obtain ⟨v,hv,cy⟩ := C.fn.2.2 _ hy
  exact ⟨v,hv,(C.read_order o cy w).mpr yt,g.imp (C.read_order o cy cp).mpr (C.read_order o cy cq).mpr⟩

theorem upper_guard (ca : Entry_d S a' a F) (cp : Entry_d S p' p F)
    (cr : Entry_d S s r F) (g : Arm_d (S := S) D V a' p' s) :
    Guards_d (S := S) π.B π.R a p r := by
  have o := (P.stable h).1.order
  intro x hx xr xa
  obtain ⟨t,ht,w⟩ := C.onto _ hx
  exact (C.read_order o w cp).mpr (g.2 t ht ((C.read_order o w cr).mp xr)
    ((C.read_order o w ca).mp xa))

end Presentation
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
