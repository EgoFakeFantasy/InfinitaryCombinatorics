import Formalizations.CHBracket.LiftedProduct

/-!
# Two systems of posets for the regular open construction

All carriers, orders and level tables belong to the ambient model.
The map between the posets is required to preserve order and commute
with projection. No completeness assumption on the map is involved.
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

structure System (S : Structure.{1}) (J : S.Domain) where
  z : S.Models ZFC
  B : S.Domain
  R : S.Domain
  L : S.Domain
  order : Poset_d (S := S) B R
  mono : ∀ i, S.mem i J → ∀ j, S.mem j J → S.mem i j →
    ∀ p, S.mem p B → Rd_entry_d i p L → Rd_entry_d j p L
  lift : ∀ i, S.mem i J → ∀ p, S.mem p B → ∃ a,
    Project_d (S := S) B R L i p a ∧ ∀ q, S.mem q B → Rd_entry_d i q L → Rd_entry_d q a R →
      ∃ r, S.mem r B ∧ Rd_entry_d r p R ∧ Project_d (S := S) B R L i r q

namespace System
variable (P : System S J)

abbrev Has (p) := S.mem p P.B
abbrev Le (p q) := Rd_entry_d p q P.R
abbrev Level (i p) := S.mem p P.B ∧ Rd_entry_d i p P.L
abbrev Cut (i p a) := Project_d (S := S) P.B P.R P.L i p a

theorem refl (hp : P.Has p) : P.Le p p := P.order.1 p hp
theorem trans (hp : P.Has p) (hq : P.Has q) (ha : P.Has a) (e : P.Le p q) (f : P.Le q a) :
    P.Le p a := P.order.2.1 _ hp _ hq _ ha e f
theorem anti (hp : P.Has p) (hq : P.Has q) (e : P.Le p q) (f : P.Le q p) :
    p = q := P.order.2.2 _ hp _ hq e f
theorem inherits (u : S.mem i J) (v : S.mem j J) (t : i = j ∨ S.mem i j)
    (l : P.Level i p) : P.Level j p :=
  ⟨l.1,t.elim (fun e => e ▸ l.2) (fun h => P.mono _ u _ v h p l.1 l.2)⟩

theorem level (u : P.Cut i p a) : P.Level i a := ⟨u.1,u.2.1⟩
theorem weaker (u : P.Cut i p a) : P.Le p a := u.2.2.1
theorem least (u : P.Cut i p a) (l : P.Level i b) (e : P.Le p b) :
    P.Le a b := u.2.2.2 _ l.1 l.2 e
theorem self (l : P.Level i p) : P.Cut i p p :=
  ⟨l.1,l.2,P.refl l.1,fun _ _ _ e => e⟩
theorem unique (u : P.Cut i p a) (v : P.Cut i p b) : a = b :=
  P.anti u.1 v.1 (P.least u (P.level v) (P.weaker v)) (P.least v (P.level u) (P.weaker u))

theorem cut (k : S.mem i J) (hp : P.Has p) : ∃ a, P.Cut i p a := by
  obtain ⟨a,x,_⟩ := P.lift _ k _ hp
  exact ⟨a,x⟩

theorem extend (k : S.mem i J) (hp : P.Has p) (u : P.Cut i p a)
    (l : P.Level i q) (v : P.Le q a) : ∃ r, P.Has r ∧ P.Le r p ∧ P.Cut i r q := by
  obtain ⟨_,e,f⟩ := P.lift _ k _ hp
  exact f q l.1 l.2 (P.unique u e ▸ v)

theorem project_le (hp : P.Has p) (hq : P.Has q) (e : P.Le p q) (u : P.Cut i p a)
    (v : P.Cut i q b) : P.Le a b :=
  P.least u (P.level v) (P.trans hp hq v.1 e (P.weaker v))

theorem compose (u : S.mem i J) (v : S.mem j J) (l : i = j ∨ S.mem i j)
    (hp : P.Has p) (t : P.Cut j p a) (d : P.Cut i a b) : P.Cut i p b :=
  ⟨d.1,d.2.1,P.trans hp t.1 d.1 (P.weaker t) (P.weaker d),
    fun _ m n e => d.2.2.2 _ m n (P.least t (P.inherits u v l ⟨m,n⟩) e)⟩

end System

structure Marking (P Q : System S J) where
  H : S.Domain
  fn : Fn0_d P.B Q.B H
  mono : ∀ d e x y, Rd_entry_d d x H → Rd_entry_d e y H → P.Le d e → Q.Le x y
  preserves : ∀ i, S.mem i J → ∀ d a x y, Rd_entry_d d x H → Rd_entry_d a y H →
    P.Cut i d a → Q.Cut i x y

namespace Marking
variable {P Q : System S J} (m : Marking P Q)

abbrev Maps (d p) := Rd_entry_d d p m.H
theorem domain (h : m.Maps a b) : P.Has a := (m.fn.bound_l h).1
theorem range (h : m.Maps a b) : Q.Has b := (m.fn.bound_l h).2
theorem total (h : P.Has a) : ∃ b, m.Maps a b := by
  obtain ⟨x,_,e⟩ := m.fn.2.1 _ h
  exact ⟨_,e⟩
theorem unique (h : m.Maps a b) (g : m.Maps a c) : b = c :=
  m.fn.2.2 _ (m.domain h) _ (m.range h) _ (m.range g) h g

def Identifies (i : S.Domain) : Prop :=
  (∀ x, Q.Level i x → ∃ d, P.Level i d ∧ m.Maps d x) ∧
    ∀ a b x y, P.Level i a → P.Level i b → m.Maps a x → m.Maps b y → Q.Le x y → P.Le a b

end Marking
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
