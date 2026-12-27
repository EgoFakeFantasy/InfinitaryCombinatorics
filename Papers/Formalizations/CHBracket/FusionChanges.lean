import Formalizations.CHBracket.FusionLaws

/-!
# The strict support of a code

A change at i means that the projection to i+1 does not already belong
to level i. Changes of a code occur only in the domain of any of its
raw representatives. A padded enumeration makes this bound transferable.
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
open Grading
variable {π : Filtration S} {P : Run S π.k} {Δ : Grading π P F E M N}
variable {α β γ δ θ η Y₀ X₀ K H₀ Q₀ D₀ V₀ L₀ U₀ G₀ J₀ n₀ p₀ q₀ r₀ i₀ j₀ : S.Domain}

set_predicate Change_d / changeRow_m (k B R L p i) in S :=
  ⟪∃ j ∈ k, nextIndex_sat_l(i,j) ∧ ∃ q ∈ B, restrict_sat_l(k,B,R,L,j,p,q) ∧
    ¬ level_sat_l(k,B,L,i,q)⟫

set_predicate CoversChanges_d / coversChanges_m (k w B R L p f) in S :=
  ⟪∀ i ∈ k, Change_d(k,B,R,L,p,i) → ∃ n ∈ w, rd_entry0_sat_l(n,i,f)⟫

set_predicate Counted_d / countedRows_m (k w B R L) in S :=
  ⟪∀ p ∈ B, ∃ f, fn0_sat_l(w,k,f) ∧ CoversChanges_d(k,w,B,R,L,p,f)⟫

theorem changeRow_delta {d} (k B R L p i : Term d) : (changeRow_m k B R L p i).IsDelta0 :=
  .existsMem _ <| .conj (nextIndex_delta ..) <| .existsMem _ <|
    .conj (restrict_delta ..) (.neg (level_delta ..))

theorem coversChanges_delta {d} (k w B R L p f : Term d) :
    (coversChanges_m k w B R L p f).IsDelta0 :=
  .forallMem _ <| .imp (changeRow_delta ..) <| .existsMem _ (rd_entry0_delta_l ..)

abbrev Filtration.Change (π : Filtration S) (p i) := Change_d (S := S) π.k π.B π.R π.L p i
abbrev Filtration.Counted (π : Filtration S) (w) := Counted_d (S := S) π.k w π.B π.R π.L

namespace Grading
variable (A₀ : Grading π P F E M N)
include A₀

theorem changes (hp : S.mem p' A₀.D) (c : Entry_d S p' p F)
    (ik : S.mem i π.k) (v : π.Change p i) : ∃ s, Entry_d S i s p' := by
  by_contra h
  obtain ⟨j,jk,ss,q,hq,cut,off⟩ := v
  have sc := (next_index π.z.1 (π.ord.mem jk)).mp ss
  obtain ⟨B,R,b⟩ := P.initial A₀.last ik
  obtain ⟨D,V,d⟩ := P.initial A₀.last jk
  obtain ⟨a,_,ca,e⟩ := Presentation.decode A₀.last A₀.code jk d c cut
  have r : S.IsRestrictionOf (pairing P.z) a p' i := by
    refine ⟨e.1,fun x y => ?_⟩
    refine (e.2 x y).trans ?_
    refine ⟨fun ⟨xj,t⟩ => ⟨?_,t⟩,fun ⟨xi,t⟩ => ⟨(sc _).mpr (.inl xi),t⟩⟩
    rcases (sc _).mp xj with xi|eq
    · exact xi
    obtain rfl := P.z.1.eq_of_same_members x i eq
    exact (h ⟨_,t⟩).elim
  obtain ⟨u,m,u'⟩ := (P.linked b A₀.last (π.ord.transitive.memberSubset ik)).restrict _ hp
  exact off ⟨hq,.inr (P.on_level A₀.code ik b ((u'.eq P.z.1 r) ▸ m) ca)⟩

theorem counted (wk : S.mem P.ω π.k) : π.Counted P.ω := by
  intro p hp
  obtain ⟨a,ha,ca⟩ := A₀.code.onto p hp
  obtain ⟨T,d,sm⟩ := P.it.2.1 π.k A₀.D A₀.last.1 a ha
  have sub : S.MemberSubset T π.k := by
    intro i hi
    obtain ⟨s,t⟩ := (d i).mp hi
    exact ((P.stable A₀.last).1.rows a ha).domain _ _ t
  obtain ⟨f,fn,v⟩ := Cuts.pad P.z wk sub sm
  exact ⟨f,fn,fun i ik l => v _ ((d _).mpr (A₀.changes ha ca ik l))⟩

end Grading
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
