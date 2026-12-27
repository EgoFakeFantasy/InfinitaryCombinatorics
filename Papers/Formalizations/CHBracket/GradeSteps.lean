import Formalizations.CHBracket.GradeSegments

/-!
# Elementary calculus of preservation on the whole filtration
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

theorem Filtration.succ_le (π : Filtration S) (jk : S.mem j π.k)
    (sc : S.SuccessorOf j i) (ak : S.mem a π.k) (ia : S.mem i a) :
    j = a ∨ S.mem j a := by
  rcases π.ord.compare_eq_l π.z.1 jk ak with e|e|e
  · exact .inl e
  · exact .inr e
  have sub := (π.ord.mem jk).transitive.memberSubset e
  have ii : S.mem i i := ((sc a).mp e).elim
    (fun ai => ((π.ord.mem jk).mem (sub _ ia)).transitive _ ai _ ia) (fun v => (v _).mp ia)
  exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l π.z)) i ii).elim

namespace Grades
variable (g₀ : Grades π w)

theorem keep_refl (ei : g₀.Active i) (hm : S.mem m w) (hp : π.Has p) :
    g₀.KeepsAt i m p p := by
  obtain ⟨j,jk,sc,h⟩ := g₀.next ei
  obtain ⟨x,px⟩ := π.cut (.inr jk) hp
  exact (g₀.grade_iff jk sc px px).mpr ((h.2.1 _ hm _ px.1.1).1 px.1)

theorem keep_zero (ei : g₀.Active i) (hm : S.mem m w) (em : ∀ a, ¬ S.mem a m)
    (hp : π.Has p) (hq : π.Has q) (qp : π.Le q p) : g₀.KeepsAt i m p q := by
  obtain ⟨j,jk,sc,h⟩ := g₀.next ei
  obtain ⟨x,px⟩ := π.cut (.inr jk) hp
  obtain ⟨y,qy⟩ := π.cut (.inr jk) hq
  exact (g₀.grade_iff jk sc px qy).mpr (((h.2.1 _ hm _ px.1.1).2 _ qy.1.1).1
    (fun a _ => em a) px.1 qy.1 (π.mono hq hp qp qy px))

theorem keep_le (ei : g₀.Active i) (hn : S.mem n w) (hm : S.mem m w)
    (sub : S.MemberSubset m n) (e : g₀.KeepsAt i n p q) : g₀.KeepsAt i m p q := by
  obtain ⟨j,jk,s,x,hx,y,hy,px,qy,v⟩ := e
  have h := (g₀.rules ei ((next_index π.z.1 (π.ord.mem jk)).mp s)).2
  exact ⟨j,jk,s,x,hx,y,hy,px,qy,(((h.2.1 _ hn _ hx).2 _ hy).2 v).2.2.2.1 _ hm sub⟩

theorem keep_trans (ei : g₀.Active i) (hm : S.mem m w)
    (d : g₀.KeepsAt i m p q) (e : g₀.KeepsAt i m q r) : g₀.KeepsAt i m p r := by
  obtain ⟨j,jk,s,x,hx,y,hy,px,qy,v⟩ := d
  have sc := (next_index π.z.1 (π.ord.mem jk)).mp s
  have h := (g₀.rules ei sc).2
  obtain ⟨t,tk,b,_,_,a,_,_,ra,_⟩ := id e
  have sc' := (next_index π.z.1 (π.ord.mem tk)).mp b
  obtain rfl := π.z.1.eq_of_same_members _ _ (fun x => (sc' x).trans (sc x).symm)
  exact (g₀.grade_iff jk sc px ra).mpr ((((h.2.1 _ hm _ hx).2 _ hy).2 v).2.2.2.2 _
    ra.1.1 ((g₀.grade_iff jk sc qy ra).mp e))

theorem keep_prefix (ei : g₀.Active i) (hm : S.mem m w)
    (hp : π.Has p) (la : π.Level i a) (e : π.Meet p a q) : g₀.KeepsAt i m p q := by
  obtain ⟨j,jk,sc,h⟩ := g₀.next ei
  obtain ⟨x,px⟩ := π.cut (.inr jk) hp
  obtain ⟨y,qy⟩ := π.cut (.inr jk) e.1
  have l := π.level_mono (.inr jk) (.inr sc.predecessor_mem) la
  exact (g₀.grade_iff jk sc px qy).mpr (((h.2.2.2 _ hm _ px.1.1 px.1 _ qy.1.1).1
    _ la.1 la) (π.cut_meet (.inr jk) hp l e px qy))

theorem keep_fixed (ei : g₀.Active i) (hm : S.mem m w)
    (hp : π.Has p) (hq : π.Has q) (bk : S.mem b π.k) (ib : S.mem i b)
    (pa : π.Cut b p a) (qa : π.Cut b q a) : g₀.KeepsAt i m p q := by
  obtain ⟨j,jk,sc,h⟩ := g₀.next ei
  obtain ⟨x,ax⟩ := π.cut (.inr jk) pa.1.1
  have le := π.succ_le jk sc bk ib
  exact (g₀.grade_iff jk sc (π.compose (.inr bk) le hp pa ax)
    (π.compose (.inr bk) le hq qa ax)).mpr ((h.2.1 _ hm _ ax.1.1).1 ax.1)

end Grades
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
