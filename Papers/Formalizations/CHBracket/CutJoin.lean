import Formalizations.CHBracket.CutCombine

/-!
# Joins that preserve an earlier choice

A fork that is a least upper bound at the cutting level lifts to a
least upper bound of full conditions. Each branch is the meet with
its corresponding prefix. Both statements concern the numbered order.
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

set_predicate Join_d / branchJoin_m (B R p q r) in S :=
  ⟪divides_sat_l(B,R,p,q,r) ∧
    (∀ t ∈ B, rd_entry0_sat_l(p,t,R) → rd_entry0_sat_l(q,t,R) → rd_entry0_sat_l(r,t,R))⟫

theorem branchJoin_delta {n} (B R p q r : Term n) : (branchJoin_m B R p q r).IsDelta0 :=
  .conj (divides_delta ..) <| .forallMem _ <| .imp (rd_entry0_delta_l ..) <|
    .imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)

namespace Filtration
variable (π : Filtration S)

abbrev Join (p q r) := Join_d (S := S) π.B π.R p q r

theorem join_unique (hr : π.Has r) (ht : π.Has t)
    (f : π.Join p q r) (g : π.Join p q t) : r = t :=
  π.anti hr ht (f.2 _ ht g.1.1 g.1.2.1) (g.2 _ hr f.1.1 f.1.2.1)

theorem join_over (h : π.Combines) (ik : S.mem i π.k) (hp : π.Has p) (hq : π.Has q)
    (ap : π.Cut i p a) (bq : π.Cut i q b)
    (hu : π.Level i u) (g : π.Join a b u) :
    ∃ r, π.Has r ∧ π.Cut i r u ∧ π.Join p q r ∧ π.Meet r a p ∧ π.Meet r b q := by
  obtain ⟨r,hr,ur,d,f,j,e⟩ := h i ik _ hp _ hq _ ap.1.1 _ bq.1.1 _ hu.1 ap bq hu g.1
  refine ⟨r,hr,ur,⟨d,?_⟩,⟨hp,d.1,ap.2.1,f⟩,⟨hq,d.2.1,bq.2.1,j⟩⟩
  intro s hs ps qs
  obtain ⟨x,xs⟩ := π.cut (.inr ik) hs
  exact e s hs _ xs.1.1 xs ps qs (g.2 _ xs.1.1 (π.mono hp hs ps ap xs) (π.mono hq hs qs bq xs))

end Filtration
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
