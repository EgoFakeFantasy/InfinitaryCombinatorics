import Formalizations.CHBracket.CutSubalgebra
import Formalizations.CHBracket.CutCones

/-!
# Least upper projection to a cut

The density criterion is bounded. For each strengthening q one
requires a member of the given open extending the restriction of q.
The result is exactly the least earlier regular open above the input.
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

set_predicate Projection_d / projection_m (B R L i U V) in S :=
  ⟪∀ p ∈ B, p ∈ V ↔ ∀ q ∈ B, rd_entry0_sat_l(q,p,R) → ∀ a ∈ B,
    Project_d(B,R,L,i,q,a) → ∃ x ∈ U, rd_entry0_sat_l(x,a,R)⟫

theorem projection_delta {n} (B R L i U V : Term n) : (projection_m B R L i U V).IsDelta0 :=
  .forallMem _ <| .iff (.mem ..) <| .forallMem _ <| .imp (rd_entry0_delta_l ..) <|
    .forallMem _ <| .imp (project_delta ..) <| .existsMem _ (rd_entry0_delta_l ..)

namespace System
variable (P : System S J) {U V W : S.Domain}

def Pr (i U V) := S.MemberSubset V P.B ∧ Projection_d (S := S) P.B P.R P.L i U V

theorem projection (i U) : ∃ V, P.Pr i U V := by
  have Z := P.zf
  let B := P.B
  let R := P.R
  let L := P.L
  obtainₛ V, v := ⟪p ∈ B | ∀ q ∈ B, rd_entry0_sat_l(q,p,R) → ∀ a ∈ B,
    Project_d(B,R,L,i,q,a) → ∃ x ∈ U, rd_entry0_sat_l(x,a,R)⟫
  exact ⟨V,fun _ h => ((v _).mp h).1,fun _ k => (v _).trans (and_iff_right k)⟩

theorem pr_le (o : P.Open U) (t : P.Pr i U V) : S.MemberSubset U V := by
  intro p h
  exact (t.2 _ (o.1 _ h)).mpr (fun q k e _ _ g => ⟨q,o.2.1 _ h _ k e,P.weaker g⟩)

theorem pr_open (i_mem : S.mem i J) (o : P.Open U) (t : P.Pr i U V) : P.Open V := by
  refine ⟨t.1,?_,?_⟩
  · intro p h q m r
    have hp := t.1 _ h
    exact (t.2 _ m).mpr (fun x n e => (t.2 _ hp).mp h _ n (P.trans n m hp e r))
  intro p hp d
  refine (t.2 _ hp).mpr (fun q h e a _ g => ?_)
  obtain ⟨r,k,l,u⟩ := d _ h e
  obtain ⟨b,f⟩ := P.cut i_mem k
  obtain ⟨x,y,z⟩ := (t.2 _ k).mp u _ k (P.refl k) b f.1 f
  exact ⟨x,y,P.trans (o.1 _ y) f.1 g.1 z (P.project_le k h l f g)⟩

theorem pr_early (k : S.mem i J) (t : P.Pr i U V) : P.Early i V := by
  intro p h a ha g
  have hp := t.1 _ h
  refine (t.2 _ ha).mpr (fun q l r b _ f => ?_)
  obtain ⟨x,y,d,c⟩ := P.extend k hp g (P.level f) (P.least f (P.level g) r)
  exact (t.2 _ hp).mp h _ y d _ f.1 c

theorem pr_least (k : S.mem i J) (o : P.Open U) (t : P.Pr i U V)
    (w : P.Open W) (e : P.Early i W) (s : S.MemberSubset U W) : S.MemberSubset V W := by
  intro p h
  have hp := t.1 _ h
  refine w.2.2 _ hp (fun q m r => ?_)
  obtain ⟨a,g⟩ := P.cut k m
  obtain ⟨x,y,z⟩ := (t.2 _ hp).mp h _ m r _ g.1 g
  obtain ⟨b,f⟩ := P.cut k (o.1 _ y)
  obtain ⟨d,l,u,c⟩ := P.extend k m g (P.level f) (P.least f (P.level g) z)
  exact ⟨d,l,u,w.2.1 _ (e _ (s _ y) _ f.1 f) _ l (P.weaker c)⟩

theorem pr_unique (k : S.mem i J) (o : P.Open U) (t : P.Pr i U V) (u : P.Pr i U W) : V = W :=
  P.z.1.eq_of_same_members _ _ fun x =>
    ⟨P.pr_least k o t (P.pr_open k o u) (P.pr_early k u) (P.pr_le o u) x,
      P.pr_least k o u (P.pr_open k o t) (P.pr_early k t) (P.pr_le o t) x⟩

theorem pr_mono (k : S.mem i J) (o : P.Open U) (t : P.Pr i U V) {Y} (w : P.Open W)
    (v : P.Pr i W Y) (s : S.MemberSubset U W) : S.MemberSubset V Y :=
  P.pr_least k o t (P.pr_open k w v) (P.pr_early k v) (fun x h => P.pr_le w v x (s x h))

theorem compatible (k : S.mem i J) (o : P.Open U) (t : P.Pr i U V)
    (w : P.Open W) (e : P.Early i W) :
    (∃ x, S.mem x W ∧ S.mem x V) ↔ ∃ x, S.mem x W ∧ S.mem x U := by
  constructor
  · rintro ⟨p,h,g⟩
    have m := w.1 _ h
    obtain ⟨a,c⟩ := P.cut k m
    obtain ⟨x,y,r⟩ := (t.2 _ m).mp g _ m (P.refl m) _ c.1 c
    exact ⟨x,w.2.1 _ (e _ h _ c.1 c) _ (o.1 _ y) r,y⟩
  exact fun ⟨x,h,y⟩ => ⟨x,h,P.pr_le o t _ y⟩

theorem pr_value (k : S.mem i J) (h : P.Has p) (g : P.Cut i p a)
    (u : P.Value p U) (t : P.Pr i U V) : P.Value a V := by
  refine ⟨P.pr_open k u.1 t,P.pr_early k t _ (P.pr_le u.1 t _ u.2.1) _ g.1 g,?_⟩
  intro W w l
  obtain ⟨Y,y⟩ := P.value g.1
  have e := P.value_early k (P.level g) y
  have b := u.2.2 _ y.1 (y.1.2.1 _ y.2.1 _ h (P.weaker g))
  exact fun x m => y.2.2 _ w l _ (P.pr_least k u.1 t y.1 e b _ m)

end System
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
