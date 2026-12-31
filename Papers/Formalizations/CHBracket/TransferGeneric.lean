import Formalizations.CHBracket.CutGeneric
import Formalizations.CHBracket.TransferTests

/-!
# Interpreting the returned certificate over an earlier generic

An extension is selected with its exact earlier restriction in the
generic. Both an external generic on the original poset and generics
over the first ultrapower can be used.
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

namespace Lifted
variable (T : Lifted S κ w) {i j p q r a b c s u v : S.Domain}
open Transfer
variable {G : S.Domain → Prop} {U V W F : S.Domain}

def Meets (i : S.Domain) (G : S.Domain → Prop) :=
  ∀ a, G a → ∀ X, S.mem X T.A.U → (∀ p, T.first.Level i p → T.first.Le p a →
    ∃ b, T.first.Level i b ∧ T.first.Le b p ∧ S.mem b X) → ∃ b, G b ∧ S.mem b X

theorem root_meets (g : Generic_d S T.ground.B T.ground.R T.ground.B G) : T.Meets κ G := by
  intro a h X _ b
  have i := (g.proper a h).1
  refine g.meets _ h _ (fun p w => ?_)
  obtain ⟨x,m,o,v⟩ := b p ((T.lower _).mp w.1) ((T.lower_order w.1 i).mp w.2.2)
  have k := (T.lower _).mpr m
  exact ⟨x,⟨k,fun eq => KP.mem_irrefl_d T.W.kp _ (eq ▸ k), (T.lower_order k w.1).mpr o⟩,v⟩

def Earlier (i : S.Domain) (G : T.M₁.X.Domain → Prop) :=
  ∃ X : T.M₁.X.Domain, (∀ p, S.mem p X.val ↔ T.first.Level i p) ∧
    Generic_d T.M₁.X X (T.A.j T.R) X G

theorem earlier_meets {H} (g : T.Earlier i H) : T.Meets i (T.M₁.Points H) := by
  obtain ⟨X,t,h⟩ := g
  rintro a ⟨m,l⟩ D u b
  let Y : T.M₁.X.Domain := ⟨D,u⟩
  let v : T.M₁.X.Domain := ⟨a,m⟩
  obtain ⟨p,k,e⟩ := h.meets v l Y (by
    intro q o
    obtain ⟨x,n,g,y⟩ := b q.val ((t _).mp o.1) ((T.M₁.entry q v (T.A.j T.R)).mp o.2.2)
    have xx := (t _).mpr n
    let r : T.M₁.X.Domain := ⟨x,T.M₁.down X.property xx⟩
    have ne : r ≠ X := by
      have qr : T.M₁.X.mem r X := xx
      intro eq
      rw [eq] at qr
      exact KP.mem_irrefl_d (ZFCMinus.models_kp_l T.M₁.theory) _ qr
    exact ⟨r,⟨xx,ne,(T.M₁.entry r q (T.A.j T.R)).mpr g⟩,y⟩)
  exact ⟨p.val,⟨p.property,k⟩,e⟩

theorem positions (o : T.first.Valid i) (l : T.first.Valid j)
    (h : S.mem V T.A.U) (z : T.first.Has s) :
    ∃ X, S.mem X T.A.U ∧ ∀ b, S.mem b X ↔ T.first.Has b ∧
      ∃ x, S.mem x V ∧ T.first.Level j x ∧ T.first.Le x s ∧ T.first.Cut i x b := by
  obtain ⟨Y,y,k⟩ := T.M₁.level_in (T.A.j T.W.K) (T.A.j T.B) (T.A.j T.L) ⟨_,T.inside l⟩
  obtain ⟨U,u,f⟩ := T.M₁.inter h y
  obtain ⟨X,m,t⟩ := T.M₁.enter_in (T.A.j T.W.K) (T.A.j T.B) (T.A.j T.R) (T.A.j T.L)
    ⟨_,T.inside o⟩ ⟨_,u⟩ ⟨s,T.A.image_down (T.first.small z)⟩
  refine ⟨X,m,fun b => (t b).trans (and_congr_right fun _ => ?_)⟩
  exact exists_congr fun a => by rw [f a,k a]; exact and_assoc

def Entered (G : S.Domain → Prop) (i j s V : S.Domain) :=
  ∃ x, T.first.Level j x ∧ S.mem x V ∧ T.first.Le x s ∧ ∃ b, G b ∧ T.first.Cut i x b

theorem enters (o : T.first.Valid i) (l : T.first.Valid j)
    (h : S.mem V T.A.U) (z : T.first.Has s) (m : T.Meets i G) (g : G a)
    (d : ∀ p, T.first.Level i p → T.first.Le p a →
      Reach_d (S := S) T.κ₁ T.first.B T.first.R T.first.L j s V p) :
    T.Entered G i j s V := by
  obtain ⟨X,k,y⟩ := T.positions o l h z
  obtain ⟨b,n,r⟩ := m a g X k (by
    intro p w e
    obtain ⟨x,u,v,c,b⟩ := d _ w e
    obtain ⟨q,j⟩ := T.first.cut o v.1
    exact ⟨q,j.1,j.2.2 _ w.1 w b,(y _).mpr ⟨j.1.1,x,u,v,c,j⟩⟩)
  obtain ⟨_,x,u,v,c,t⟩ := (y b).mp r
  exact ⟨x,v,u,c,b,n,t⟩

end Lifted
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
