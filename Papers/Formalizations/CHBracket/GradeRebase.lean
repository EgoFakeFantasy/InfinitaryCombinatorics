import Formalizations.CHBracket.GradeRectangle

/-!
# Strengthening only the prefix at a fixed cut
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

set_predicate Rebase_d / rebaseRows_m (k B R L α p q) in S :=
  ⟪p ∈ B ∧ ∃ a ∈ B, restrict_sat_l(k,B,R,L,α,q,a) ∧ meet_sat_l(B,R,p,a,q)⟫

theorem rebaseRows_delta {d} (k B R L α p q : Term d) :
    (rebaseRows_m k B R L α p q).IsDelta0 :=
  .conj (.mem ..) <| .existsMem _ <| .conj (restrict_delta ..) (meet_delta ..)

namespace Filtration
variable (π : Filtration S)

abbrev Rebase (α p q) := Rebase_d (S := S) π.k π.B π.R π.L α p q

theorem rebase_refl (v : π.Valid α) (hp : π.Has p) : π.Rebase α p p := by
  obtain ⟨a,pa⟩ := π.cut v hp
  exact ⟨hp,a,pa.1.1,pa,hp,π.refl hp,pa.2.1,fun _ _ h _ => h⟩

theorem rebase_le (e : π.Rebase α p q) : π.Has q ∧ π.Le q p := by
  obtain ⟨_,_,_,_,v⟩ := e
  exact ⟨v.1,v.2.1⟩

theorem rebase_of_meet (v : π.Valid α) (hp : π.Has p) (la : π.Level α a)
    (d : π.Meet p a q) : π.Rebase α p q := by
  obtain ⟨b,qb⟩ := π.cut v d.1
  have ba := qb.2.2 _ la.1 la d.2.2.1
  exact ⟨hp,b,qb.1.1,qb,d.1,d.2.1,qb.2.1,fun x m xp xb =>
    d.2.2.2 _ m xp (π.trans m qb.1.1 la.1 xb ba)⟩

theorem rebase_meet (d : π.Rebase α p q) (qa : π.Cut α q a) : π.Meet p a q := by
  obtain ⟨_,b,_,qb,e⟩ := d
  exact (π.unique qb qa) ▸ e

theorem rebase_trans (d : π.Rebase α p q) (e : π.Rebase α q r) : π.Rebase α p r := by
  obtain ⟨hp,a,ha,qa,u⟩ := d
  obtain ⟨hq,b,hb,rb,v⟩ := e
  have ba := π.mono v.1 hq v.2.1 rb qa
  refine ⟨hp,b,hb,rb,v.1,π.trans v.1 hq hp v.2.1 u.2.1,rb.2.1,?_⟩
  intro t ht tp tb
  exact v.2.2.2 _ ht (u.2.2.2 _ ht tp (π.trans ht hb ha tb ba)) tb

theorem rebase_mono (d : π.Rebase α p q) (hr : π.Has r) (rp : π.Le r p)
    (rb : π.Cut α r b) (qa : π.Cut α q a) (ba : π.Le b a) : π.Le r q :=
  (π.rebase_meet d qa).2.2.2 _ hr rp (π.trans hr rb.1.1 qa.1.1 rb.2.1 ba)

theorem rebase_equal (d : π.Rebase α p q) (e : π.Rebase α p r)
    (qa : π.Cut α q a) (ra : π.Cut α r a) : q = r :=
  π.meet_unique (π.rebase_meet d qa) (π.rebase_meet e ra)

theorem rebase_to (v : π.Valid α) (hp : π.Has p) (pa : π.Cut α p a)
    (lb : π.Level α b) (ba : π.Le b a) : ∃ q, π.Rebase α p q ∧ π.Cut α q b := by
  obtain ⟨q,h,e⟩ := π.extend v hp pa lb ba
  exact ⟨q,⟨hp,b,lb.1,e,h⟩,e⟩

end Filtration

namespace Grades
variable (g₀ : Grades π w)

theorem rebase_fork (ei : g₀.Active i) (ak : S.mem α π.k) (ia : S.mem i α)
    (h : g₀.Fork i p q r) : π.Rebase α p q ∧ π.Rebase α p r := by
  obtain ⟨j,jk,sc,_⟩ := g₀.next ei
  have l := π.succ_le jk sc ak ia
  obtain ⟨_,_,_,_,qy,rz,_,u,v⟩ := g₀.read_fork h sc
  exact ⟨π.rebase_of_meet (.inr ak) h.1 (π.level_mono (.inr ak) l qy.1) u,
    π.rebase_of_meet (.inr ak) h.1 (π.level_mono (.inr ak) l rz.1) v⟩

theorem rebase_keep (ei : g₀.Active i) (hm : S.mem m w) (ai : α = i ∨ S.mem α i)
    (d : π.Rebase α p q) : g₀.KeepsAt i m p q := by
  obtain ⟨hp,_,_,v,h⟩ := d
  exact g₀.keep_prefix ei hm hp (π.level_mono (.inr (g₀.below ei)) ai v.1) h

end Grades
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
