import Formalizations.CHBracket.FactorInterval
import Formalizations.CHBracket.FusionLaws

/-!
# Restricting a preservation statement to an interval of conditions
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

set_predicate Intervals_d / gradeIntervals_m (k w B R L E N) in S :=
  ⟪∀ i ∈ E, ∀ m ∈ w, ∀ p ∈ B, ∀ q ∈ B, ∀ r ∈ B, rd_entry0_sat_l(q,p,R) →
    rd_entry0_sat_l(r,q,R) → keepsAt_sat_l(k,B,R,L,N,i,m,p,r) →
      keepsAt_sat_l(k,B,R,L,N,i,m,q,r)⟫

theorem gradeIntervals_delta {d} (k w B R L E N : Term d) :
    (gradeIntervals_m k w B R L E N).IsDelta0 :=
  .forallMem _ <| .forallMem _ <| .forallMem _ <| .forallMem _ <| .forallMem _ <|
    .imp (rd_entry0_delta_l ..) <| .imp (rd_entry0_delta_l ..) <|
    .imp (keepsAt_delta ..) (keepsAt_delta ..)

abbrev Grades.Intervals (g₀ : Grades π w) :=
  Intervals_d (S := S) π.k w π.B π.R π.L g₀.E g₀.N

theorem Grading.intervals (A₀ : Grading π P F E M N)
    (count : CountableModels.SetForcing.Enumerated S) (wk : S.mem w π.k) :
    Intervals_d (S := S) π.k w π.B π.R π.L E N := by
  intro i ei m hm p hp q hq r hr qp rq h
  obtain ⟨j,jk,s,x,_,z,_,px,rz,u⟩ := h
  obtain ⟨l₀⟩ := A₀.slice count ei jk ((next_index P.z.1 (π.ord.mem jk)).mp s)
  obtain ⟨y,qy⟩ := π.cut (.inr jk) hq
  obtain ⟨a,ha,ca⟩ := l₀.choose px.1
  obtain ⟨b,hb,cb⟩ := l₀.choose qy.1
  obtain ⟨c,hc,cc⟩ := l₀.choose rz.1
  have ba := (l₀.read_order hb ha cb ca).mp (π.mono hq hp qp qy px)
  have cb' := (l₀.read_order hc hb cc cb).mp (π.mono hr hq rq rz qy)
  exact ⟨j,jk,s,y,qy.1.1,z,rz.1.1,qy,rz,l₀.guard_in (π.ord.transitive _ wk _ hm) cb cc
    (l₀.tr.guard_interval l₀.sacks hb ba cb' (l₀.read_guard ha hc ca cc u))⟩

namespace TransitiveModel
variable (M : TransitiveModel S)

theorem gradeIntervals (k w B R L E Y : M.X.Domain) :
    Intervals_d (S := M.X) k w B R L E Y ↔ Intervals_d (S := S) k.val w.val B.val R.val L.val E.val Y.val := by
  let ρ : Env M.X 7 := ⟨![k,w,B,R,L,E,Y],fun _ => k⟩
  exact (gradeIntervals_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)).symm.trans
    ((M.delta (gradeIntervals_delta ..) ρ).trans (gradeIntervals_sat_l M.z.1 _ _ _ _ _ _ _ _))

end TransitiveModel

namespace Embedding
variable {M N : TransitiveModel S} (e : Embedding M N)

theorem gradeIntervals (k w B R L E Y : M.X.Domain) :
    Intervals_d k.val w.val B.val R.val L.val E.val Y.val ↔
      Intervals_d (e.map k).val (e.map w).val (e.map B).val (e.map R).val (e.map L).val (e.map E).val (e.map Y).val := by
  let ρ : Env M.X 7 := ⟨![k,w,B,R,L,E,Y],fun _ => k⟩
  rw [← M.gradeIntervals k w B R L E Y,← N.gradeIntervals (e.map k) (e.map w) (e.map B) (e.map R) (e.map L) (e.map E) (e.map Y)]
  exact (gradeIntervals_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)).symm.trans
    ((e.transfer (gradeIntervals_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl) ρ).trans
      (gradeIntervals_sat_l N.ext _ _ _ _ _ _ _ _))

end Embedding

namespace Lifted.GradedHistory
variable {T : Lifted S κ w} (g₀ : GradedHistory T)

theorem intervals₁ (h : g₀.source.Intervals) : g₀.first.Intervals := by
  have u := (T.j₁.gradeIntervals T.W.K T.nat T.B T.R T.L g₀.E g₀.N).mp h
  rw [T.small_nat] at u
  exact u

end Lifted.GradedHistory
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
