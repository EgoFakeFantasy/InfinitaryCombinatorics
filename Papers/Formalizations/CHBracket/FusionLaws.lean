import Formalizations.CHBracket.SequenceFusion
import Formalizations.CHBracket.GradeLift

/-!
# Stabilization and fusion on the full filtration

At an index, only the cuts through the next level are compared.
The conclusion keeps all grades that were already stable, even
when the stabilization times depend on the index and grade.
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

set_predicate KeepsAt_d / keepsAt_m (k B R L N i m p q) in S :=
  ⟪∃ j ∈ k, nextIndex_sat_l(i,j) ∧ ∃ x ∈ B, ∃ y ∈ B, restrict_sat_l(k,B,R,L,j,p,x) ∧
    restrict_sat_l(k,B,R,L,j,q,y) ∧ cell_sat_l(N,i,m,x,y)⟫

set_predicate Stays_d / staysAt_m (k w B R L N F i m n p) in S :=
  ⟪∀ r ∈ w, n ∈ r → ∀ q ∈ B, rd_entry0_sat_l(r,q,F) → keepsAt_sat_l(k,B,R,L,N,i,m,p,q)⟫

set_predicate Decreasing_d / decreasingRows_m (w B R F) in S :=
  ⟪∀ n ∈ w, ∀ r ∈ w, n ∈ r → ∀ p ∈ B, ∀ q ∈ B, rd_entry0_sat_l(n,p,F) →
    rd_entry0_sat_l(r,q,F) → rd_entry0_sat_l(q,p,R)⟫

set_predicate StableRows_d / stableRows_m (k w B R L E N F) in S :=
  ⟪decreasingRows_sat_l(w,B,R,F) ∧ ∀ i ∈ E, ∀ m ∈ w,
    ∃ n ∈ w, ∃ p ∈ B, rd_entry0_sat_l(n,p,F) ∧ staysAt_sat_l(k,w,B,R,L,N,F,i,m,n,p)⟫

set_predicate Fuses_d / fusesRows_m (k w B R L E N F r) in S :=
  ⟪∀ n ∈ w, ∀ p ∈ B, rd_entry0_sat_l(n,p,F) → rd_entry0_sat_l(r,p,R) ∧
    ∀ i ∈ E, ∀ m ∈ w, staysAt_sat_l(k,w,B,R,L,N,F,i,m,n,p) →
      keepsAt_sat_l(k,B,R,L,N,i,m,p,r)⟫

set_predicate Fusion_d / fusionRows_m (k w B R L E N) in S :=
  ⟪∀ F, fn0_sat_l(w,B,F) → stableRows_sat_l(k,w,B,R,L,E,N,F) →
    ∃ r ∈ B, fusesRows_sat_l(k,w,B,R,L,E,N,F,r)⟫

variable {d : ℕ}

theorem keepsAt_delta (k B R L N i m p q : Term d) : (keepsAt_m k B R L N i m p q).IsDelta0 :=
  .existsMem _ <| .conj (nextIndex_delta ..) <| .existsMem _ <| .existsMem _ <|
    .conj (restrict_delta ..) <| .conj (restrict_delta ..) (cell_delta ..)

theorem staysAt_delta (k w B R L N F i m n p : Term d) :
    (staysAt_m k w B R L N F i m n p).IsDelta0 :=
  .forallMem _ <| .imp (.mem ..) <| .forallMem _ <| .imp (rd_entry0_delta_l ..) (keepsAt_delta ..)

theorem decreasingRows_delta (w B R F : Term d) : (decreasingRows_m w B R F).IsDelta0 :=
  .forallMem _ <| .forallMem _ <| .imp (.mem ..) <| .forallMem _ <| .forallMem _ <|
    .imp (rd_entry0_delta_l ..) <| .imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)

theorem stableRows_delta (k w B R L E N F : Term d) :
    (stableRows_m k w B R L E N F).IsDelta0 :=
  .conj (decreasingRows_delta ..) <| .forallMem _ <| .forallMem _ <| .existsMem _ <|
    .existsMem _ <| .conj (rd_entry0_delta_l ..) (staysAt_delta ..)

theorem fusesRows_delta (k w B R L E N F r : Term d) :
    (fusesRows_m k w B R L E N F r).IsDelta0 :=
  .forallMem _ <| .forallMem _ <| .imp (rd_entry0_delta_l ..) <|
    .conj (rd_entry0_delta_l ..) <| .forallMem _ <| .forallMem _ <|
    .imp (staysAt_delta ..) (keepsAt_delta ..)

namespace Grades
variable (g₀ : Grades π w)

abbrev KeepsAt (i m p q) := KeepsAt_d (S := S) π.k π.B π.R π.L g₀.N i m p q
abbrev Stays (F i m n p) := Stays_d (S := S) π.k w π.B π.R π.L g₀.N F i m n p
abbrev StableRows (F) := StableRows_d (S := S) π.k w π.B π.R π.L g₀.E g₀.N F
abbrev Fuses (F r) := Fuses_d (S := S) π.k w π.B π.R π.L g₀.E g₀.N F r
abbrev Fusion := Fusion_d (S := S) π.k w π.B π.R π.L g₀.E g₀.N

theorem grade_iff (jk : S.mem j π.k) (s : S.SuccessorOf j i)
    (px : π.Cut j p x) (qy : π.Cut j q y) :
    g₀.KeepsAt i m p q ↔ g₀.Keep i m x y := by
  refine ⟨?_,fun h => ⟨j,jk,(next_index π.z.1 (π.ord.mem jk)).mpr s,
    x,px.1.1,y,qy.1.1,px,qy,h⟩⟩
  rintro ⟨v,vk,d,a,_,b,_,pa,qb,h⟩
  have t := (next_index π.z.1 (π.ord.mem vk)).mp d
  obtain rfl := π.z.1.eq_of_same_members v j (fun z => (t _).trans (s _).symm)
  obtain rfl := π.unique pa px
  obtain rfl := π.unique qb qy
  exact h

end Grades
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
