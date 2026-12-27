import Formalizations.CHBracket.MarkedExtension

/-!
# Exact preservation of complements

If a decision is absent, adding it fails at a stronger mark together
with a previous decision. Project that obstruction to the current
cut. The opposite decision is now feasible there. Lifting back gives
an extension accepting the complement.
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

def Blocked (p U W : S.Domain) (Q : System S J) : Prop :=
  ¬ ∃ x, S.mem x U ∧ S.mem x W ∧ Q.Le x p

theorem obstruction (f : m.MaximalAt i F) (l : P.Level i d)
    (o : Q.Open U) (u : Q.Early i U) (no : ¬ Rd_entry_d d U F) :
    ∃ e, P.Has e ∧ P.Le e d ∧ ∃ W, Rd_entry_d e W F ∧
      ∃ p, m.Maps e p ∧ Blocked p U W Q := by
  by_contra h
  apply no
  apply m.decide f l o u
  intro e k r W w p t
  exact Classical.byContradiction (fun b => h ⟨e,k,r,W,w,p,t,b⟩)

theorem project_block (k : S.mem i J) (u : Q.Open U) (v : Q.Open V)
    (g : Q.Cut i p q) (hp : Q.Has p) (h : Blocked p U V Q)
    (a : Q.Early i U) (b : Q.Early i V) : Blocked q U V Q := by
  rintro ⟨x,l,t,e⟩
  obtain ⟨y,c⟩ := Q.cut k (u.1 _ l)
  obtain ⟨z,m',r,f⟩ := Q.extend k hp g (Q.level c) (Q.least c (Q.level g) e)
  exact h ⟨z,u.2.1 _ (a _ l _ c.1 c) _ m' (Q.weaker f),
    v.2.1 _ (b _ t _ c.1 c) _ m' (Q.weaker f),r⟩

theorem feasible_neg (f : m.Accepts i F) (g : m.Maps d p) (v : Rd_entry_d d V F)
    (n : Q.Neg U W) (h : Blocked p U V Q) : m.Feasible F d W := by
  intro e k l A t q r
  have s := m.down f (m.domain g) v k l
  obtain ⟨x,a,b,c⟩ := m.together f r t s
  have z := m.valid f k s
  have hx := z.1 _ b
  have xp := Q.trans hx (m.range r) (m.range g) c (m.mono _ _ _ _ r g l)
  exact ⟨x,(n _).mpr ⟨hx,fun y j e' u => h
    ⟨y,u,z.2.1 _ b _ j e',Q.trans j hx (m.range g) e' xp⟩⟩,a,c⟩

theorem reject (k : S.mem i J) (f : m.MaximalAt i F) (h : P.Has d)
    (o : Q.Open U) (u : Q.Early i U) (n : Q.Neg U V) (no : ¬ Rd_entry_d d U F) :
    ∃ e, P.Has e ∧ P.Le e d ∧ Rd_entry_d e V F := by
  obtain ⟨a,g⟩ := P.cut k h
  obtain ⟨e,l,r,W,w,p,t,b⟩ := m.obstruction f (P.level g) o u
    (fun s => no (m.down f.1 g.1 s h (P.weaker g)))
  obtain ⟨c,j⟩ := P.cut k l
  obtain ⟨q,s⟩ := m.total j.1
  have bad := project_block k o (m.valid f.1 l w) (m.preserves _ k _ _ _ _ t s j)
    (m.range t) b u (m.early f.1 l w)
  have v := m.decide f (P.level j) (Q.neg_open o n) (Q.neg_early k o u n)
    (m.feasible_neg f.1 s (m.restrict f.1 l w j) n bad)
  obtain ⟨x,hx,xd,y⟩ := P.extend k h g (P.level j) (P.least j (P.level g) r)
  exact ⟨x,hx,xd,m.down f.1 j.1 v hx (P.weaker y)⟩

theorem complement (k : S.mem i J) (f : m.MaximalAt i F) (h : P.Has d)
    (o : Q.Open U) (u : Q.Early i U) (n : Q.Neg U V) :
    Rd_entry_d d V F ↔ ∀ e, P.Has e → P.Le e d → ¬ Rd_entry_d e U F := by
  constructor
  · exact fun v _ t s p => m.no_neg f.1 t n p (m.down f.1 h v t s)
  intro t
  by_contra no
  obtain ⟨e,l,r,b⟩ := m.reject k f h (Q.neg_open o n) (Q.neg_early k o u n) (Q.neg_neg o n) no
  exact t e l r b

theorem consequence_of (k : S.mem i J) (f : m.MaximalAt i F) (h : P.Has d)
    (o : Q.Open U) (u : Q.Early i U)
    (g : ∀ e, P.Has e → P.Le e d → ∀ p, m.Maps e p → ∀ V, Rd_entry_d e V F →
      ∃ x, S.mem x V ∧ S.mem x U ∧ Q.Le x p) : Rd_entry_d d U F := by
  obtain ⟨W,n⟩ := Q.complement U
  by_contra no
  obtain ⟨e,l,r,b⟩ := m.reject k f h o u n no
  obtain ⟨p,t⟩ := m.total l
  obtain ⟨x,a,c,_⟩ := g _ l r _ t W b
  exact Q.disjoint n c a

end Marking
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
