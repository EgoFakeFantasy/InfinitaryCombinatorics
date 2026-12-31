import Formalizations.CHBracket.GradeCover
import Formalizations.CHBracket.GradeSteps

/-!
# Canonical binary splits of full conditions

Project to the stage just after the chosen coordinate, split there and
pull back the two cones by meets. The children keep their common prefix.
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

set_predicate Bifurcate_d / bifurcateRows_m (k B R L M i p q r) in S :=
  ⟪p ∈ B ∧ ∃ j ∈ k, nextIndex_sat_l(i,j) ∧ ∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ B,
    restrict_sat_l(k,B,R,L,j,p,x) ∧ restrict_sat_l(k,B,R,L,j,q,y) ∧
    restrict_sat_l(k,B,R,L,j,r,z) ∧ cell_sat_l(M,i,x,y,z) ∧
    meet_sat_l(B,R,p,y,q) ∧ meet_sat_l(B,R,p,z,r)⟫

theorem bifurcateRows_delta {d} (k B R L M i p q r : Term d) :
    (bifurcateRows_m k B R L M i p q r).IsDelta0 :=
  .conj (.mem ..) <| .existsMem _ <| .conj (nextIndex_delta ..) <|
    .existsMem _ <| .existsMem _ <| .existsMem _ <| .conj (restrict_delta ..) <|
    .conj (restrict_delta ..) <| .conj (restrict_delta ..) <| .conj (cell_delta ..) <|
    .conj (meet_delta ..) (meet_delta ..)

namespace Grades
variable (g₀ : Grades π w)
abbrev Fork (i p q r) := Bifurcate_d (S := S) π.k π.B π.R π.L g₀.M i p q r

theorem fork (ei : g₀.Active i) (hp : π.Has p) : ∃ q r, g₀.Fork i p q r := by
  obtain ⟨j,jk,sc,h⟩ := g₀.next ei
  obtain ⟨x,px⟩ := π.cut (.inr jk) hp
  obtain ⟨y,hy,z,hz,k₀⟩ := h.1.1 _ px.1.1 px.1
  obtain ⟨_,ly,lz,d,_⟩ := h.1.2 _ px.1.1 _ hy _ hz k₀
  obtain ⟨q,g,qy⟩ := π.extend (.inr jk) hp px ly d.1.1
  obtain ⟨r,l,rz⟩ := π.extend (.inr jk) hp px lz d.1.2.1
  exact ⟨q,r,hp,j,jk,(next_index π.z.1 (π.ord.mem jk)).mpr sc,
    x,px.1.1,y,hy,z,hz,px,qy,rz,k₀,g,l⟩

theorem read_fork (u : g₀.Fork i p q r) (sc : S.SuccessorOf j i) :
    ∃ x y z, π.Cut j p x ∧ π.Cut j q y ∧ π.Cut j r z ∧ g₀.Pair i x y z ∧
      π.Meet p y q ∧ π.Meet p z r := by
  obtain ⟨_,t,tk,s,x,_,y,_,z,_,l⟩ := u
  have v := (next_index π.z.1 (π.ord.mem tk)).mp s
  obtain rfl := π.z.1.eq_of_same_members _ _ (fun a => (sc a).trans (v a).symm)
  exact ⟨x,y,z,l⟩

theorem fork_unique (ei : g₀.Active i) (d : g₀.Fork i p q r)
    (e : g₀.Fork i p t u) : q = t ∧ r = u := by
  obtain ⟨j,_,sc,h⟩ := g₀.next ei
  obtain ⟨x,y,z,px,qy,rz,v,l,b₀⟩ := g₀.read_fork d sc
  obtain ⟨a,b,c,pa,tb,uc,w',f₀,k₀⟩ := g₀.read_fork e sc
  obtain rfl := π.unique px pa
  obtain ⟨rfl,rfl⟩ := (h.1.2 _ px.1.1 _ qy.1.1 _ rz.1.1 v).2.2.2.2.2 _
    tb.1.1 _ uc.1.1 w'
  exact ⟨π.meet_unique l f₀,π.meet_unique b₀ k₀⟩

theorem fork_spec (ei : g₀.Active i) (d : g₀.Fork i p q r) :
    π.Has q ∧ π.Has r ∧ π.Divides q r p ∧ ∃ a, π.Cut i p a ∧ π.Cut i q a ∧ π.Cut i r a := by
  obtain ⟨j,jk,sc,h⟩ := g₀.next ei
  obtain ⟨x,y,z,px,qy,rz,v,l,b₀⟩ := g₀.read_fork d sc
  obtain ⟨_,ly,lz,j₀,⟨a,_,xa,ya,za⟩,_⟩ := h.1.2 _ px.1.1 _ qy.1.1 _ rz.1.1 v
  have u : i = j ∨ S.mem i j := .inr sc.predecessor_mem
  exact ⟨l.1,b₀.1,π.divide_above jk d.1 px ly lz j₀.1 l b₀,a,
    π.compose (.inr jk) u d.1 px xa,π.compose (.inr jk) u l.1 qy ya,
    π.compose (.inr jk) u b₀.1 rz za⟩

theorem fork_away (ei : g₀.Active i) (d : g₀.Fork i p q r)
    (ek : g₀.Active k) (ne : i ≠ k) (hm : S.mem m w) :
    g₀.KeepsAt k m p q ∧ g₀.KeepsAt k m p r := by
  obtain ⟨hq,hr,_,a,pa,qa,ra⟩ := g₀.fork_spec ei d
  have ik := g₀.below ei
  rcases (π.ord.compare_eq_l π.z.1 ik (g₀.below ek)).resolve_left ne with l|l
  · obtain ⟨j,jk,sc,_⟩ := g₀.next ei
    obtain ⟨_,_,_,_,qy,rz,_,f₀,h⟩ := g₀.read_fork d sc
    have v := π.succ_le jk sc (g₀.below ek) l
    exact ⟨g₀.keep_prefix ek hm d.1 (π.level_mono (.inr (g₀.below ek)) v qy.1) f₀,
      g₀.keep_prefix ek hm d.1 (π.level_mono (.inr (g₀.below ek)) v rz.1) h⟩
  exact ⟨g₀.keep_fixed ek hm d.1 hq ik l pa qa,g₀.keep_fixed ek hm d.1 hr ik l pa ra⟩

end Grades
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
