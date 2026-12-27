import Formalizations.CHBracket.MarkedDecision

/-!
# The finite Boolean operations and the marked inequalities

Each column of a maximal decision table is a regular open in the
source. In particular, a mark belonging to a target open forces
membership in its image.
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

namespace Marking
variable {P Q : System S J} (m : Marking P Q)
variable {U V W A X F G H d e r : S.Domain}

theorem upwards (k : S.mem i J) (f : m.MaximalAt i F) (h : P.Has d)
    (u : Rd_entry_d d U F) (o : Q.Open V) (v : Q.Early i V) (s : S.MemberSubset U V) :
    Rd_entry_d d V F := by
  apply m.consequence_of k f h o v
  intro e l r p t W w
  obtain ⟨x,a,b,g⟩ := m.together f.1 t w (m.down f.1 h u l r)
  exact ⟨x,a,s _ b,g⟩

theorem intersection (k : S.mem i J) (f : m.MaximalAt i F) (h : P.Has d)
    (o : Q.Open U) (u : Q.Early i U) (p : Q.Open V) (v : Q.Early i V)
    (t : Inter_d (S := S) U V W) :
    Rd_entry_d d W F ↔ Rd_entry_d d U F ∧ Rd_entry_d d V F :=
  ⟨fun w => ⟨m.upwards k f h w o u (fun _ a => ((t _).mp a).1),
      m.upwards k f h w p v (fun _ a => ((t _).mp a).2)⟩,
    fun ⟨a,b⟩ => f.1.2.2 _ h _ _ _ a b t⟩

theorem marked (k : S.mem i J) (f : m.MaximalAt i F) (g : m.Maps d p)
    (o : Q.Open U) (u : Q.Early i U) (v : S.mem p U) : Rd_entry_d d U F := by
  apply m.consequence_of k f (m.domain g) o u
  intro e h r q t W w
  obtain ⟨x,a,b⟩ := m.possible f.1 w t
  have z := (m.valid f.1 h w).1 _ a
  exact ⟨x,a,o.2.1 _ v _ z (Q.trans z (m.range t) (m.range g) b (m.mono _ _ _ _ t g r)),b⟩

theorem regular (k : S.mem i J) (f : m.MaximalAt i F) (h : P.Has d)
    (o : Q.Open U) (u : Q.Early i U)
    (dense : ∀ e, P.Has e → P.Le e d → ∃ r, P.Has r ∧ P.Le r e ∧ Rd_entry_d r U F) :
    Rd_entry_d d U F := by
  obtain ⟨V,n⟩ := Q.complement U
  by_contra no
  obtain ⟨e,l,r,b⟩ := m.reject k f h o u n no
  obtain ⟨x,a,c,g⟩ := dense _ l r
  exact m.no_neg f.1 a n g (m.down f.1 l b a c)

theorem initial (k : S.mem i J) (f : m.MaximalAt i F) (id : m.Identifies i) (h : P.Level i d)
    (g : m.Maps d p) (o : Q.Open U) (u : Q.Early i U) :
    Rd_entry_d d U F ↔ S.mem p U := by
  refine ⟨?_,m.marked k f g o u⟩
  intro t
  have l := Q.level (m.preserves _ k _ _ _ _ g g (P.self h))
  apply o.2.2 _ (m.range g)
  intro q hq e
  obtain ⟨a,b⟩ := Q.cut k hq
  obtain ⟨r,y,v⟩ := id.1 _ (Q.level b)
  have rd := id.2 r d a p y h v g (Q.least b l e)
  obtain ⟨x,c,z⟩ := m.possible f.1 (m.down f.1 h.1 t y.1 rd) v
  obtain ⟨j,n⟩ := Q.cut k (o.1 _ c)
  obtain ⟨s,hs,sq,sj⟩ := Q.extend k hq b (Q.level n) (Q.least n (Q.level b) z)
  exact ⟨s,hs,sq,o.2.1 _ (u _ c _ n.1 n) _ hs (Q.weaker sj)⟩

theorem initial_all (k : S.mem i J) (f : m.MaximalAt i F) (id : m.Identifies i)
    (g : m.Maps d p) (o : Q.Open U) (u : Q.Early i U) :
    Rd_entry_d d U F ↔ S.mem p U := by
  refine ⟨fun t => ?_,m.marked k f g o u⟩
  obtain ⟨a,b⟩ := P.cut k (m.domain g)
  obtain ⟨x,r⟩ := m.total b.1
  have y := (m.initial k f id (P.level b) r o u).mp (m.restrict f.1 (m.domain g) t b)
  exact o.2.1 _ y _ (m.range g) (m.mono _ _ _ _ g r (P.weaker b))

theorem agree (k : S.mem i J) (f : m.MaximalAt i F) (g : m.Accepts j G)
    (s : Includes_d (S := S) P.B F G) (h : P.Has d) (o : Q.Open U) (u : Q.Early i U) :
    Rd_entry_d d U F ↔ Rd_entry_d d U G := by
  refine ⟨s _ h _,fun a => ?_⟩
  obtain ⟨V,n⟩ := Q.complement U
  by_contra no
  obtain ⟨e,l,r,b⟩ := m.reject k f h o u n no
  exact m.no_neg g l n (m.down g h a l r) (s _ l _ b)

end Marking
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
