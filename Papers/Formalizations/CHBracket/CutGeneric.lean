import Formalizations.CHBracket.CutContinuation
import Formalizations.CHBracket.CutFactors

/-!
# Generics over the second ultrapower

Translate the ground-coded dense sets into the actual forcing
predicate of the smaller model. The argument works with an arbitrary
external generic over that model.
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

namespace TransitiveModel
variable (M : TransitiveModel S) {P : System S J}

def Points (G : M.X.Domain → Prop) (p : S.Domain) := ∃ h : S.mem p M.U, G ⟨p,h⟩

theorem meets (X R : M.X.Domain) (r : P.R = R.val) (s : P.Segment i X.val)
    {G : M.X.Domain → Prop} (g : Generic_d M.X X R X G) :
    P.MeetsAt M.U i (M.Points G) := by
  rintro p ⟨m,t⟩ D u h
  let A : M.X.Domain := ⟨D,u⟩
  let b : M.X.Domain := ⟨p,m⟩
  obtain ⟨q,k,l⟩ := g.meets b t A (by
    intro y f
    have a : P.Le y.val p := by
      rw [System.Le,r]
      exact (M.entry y b R).mp f.2.2
    obtain ⟨x,n,e,z⟩ := h y.val ((s _).mp f.1) a
    have xx := (s x).mpr n
    let v : M.X.Domain := ⟨x,M.down X.property xx⟩
    have ne : v ≠ X := by
      have f' : M.X.mem v X := xx
      intro eq
      rw [eq] at f'
      exact KP.mem_irrefl_d (ZFCMinus.models_kp_l M.theory) X f'
    refine ⟨v,⟨xx,ne,(M.entry v y R).mpr ?_⟩,z⟩
    rw [← r]
    exact e)
  exact ⟨q.val,⟨q.property,k⟩,l⟩

end TransitiveModel

namespace Lifted.Tables
variable {T : Lifted S κ w} (C : T.Tables) {i j p q a U V W : S.Domain}

theorem target_segment (k : S.mem i C.J) :
    ∃ X : T.M₂.X.Domain, C.target.Segment i X.val := by
  let b := T.right.map ⟨i,T.inside ((C.scope _).mp k).2⟩
  have eq : b.val = T.σ i := T.σ_val _
  obtain ⟨X,x,t⟩ := T.M₂.level_in (T.D.j T.W.K) (T.D.j T.B) (T.D.j T.L) b
  rw [eq] at t
  exact ⟨⟨X,x⟩,fun p => (t p).trans (C.level₂ k).symm⟩

theorem target_meets (X : T.M₂.X.Domain) (s : C.target.Segment i X.val)
    {G : T.M₂.X.Domain → Prop} (g : Generic_d T.M₂.X X (T.D.j T.R) X G) :
    C.target.MeetsAt T.D.U i (T.M₂.Points G) :=
  T.M₂.meets X (T.D.j T.R) rfl s g

theorem target_pool (k : S.mem i C.J) (u : S.mem U T.D.U) (h : C.target.Has p) :
    ∃ D, S.mem D T.D.U ∧ ∀ q, S.mem q D ↔ C.target.Has q ∧
      ∃ x, S.mem x U ∧ C.target.Le x p ∧ C.target.Cut i x q := by
  let b := T.right.map ⟨i,T.inside ((C.scope _).mp k).2⟩
  have eq : b.val = T.σ i := T.σ_val _
  obtain ⟨D,m,t⟩ := T.M₂.enter_in (T.D.j T.W.K) (T.D.j T.B) (T.D.j T.R)
    (T.D.j T.L) b ⟨U,u⟩ ⟨p,T.D.tr _ (T.D.j T.B).property _ h⟩
  rw [eq] at t
  refine ⟨D,m,fun q => (t q).trans (and_congr_right fun _ => ?_)⟩
  exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => (C.cut₂ k).symm

theorem enter (k : S.mem i C.J) (l : S.mem j C.J) (ij : i = j ∨ S.mem i j)
    (u : S.mem U T.D.U) (o : C.target.Open U) (e : C.target.Early j U)
    (m : C.target.Level j p) (v : C.target.Value p V) (s : S.MemberSubset U V)
    (r : C.target.Pr i U W) (h : S.mem a W)
    {G} (g : C.target.MeetsAt T.D.U i G) (w' : G a) :
    ∃ b, G b ∧ ∃ x, C.target.Level j x ∧ S.mem x U ∧ C.target.Le x p ∧ C.target.Cut i x b := by
  obtain ⟨b,gb,x,z,xp,xb⟩ := C.target.continue_at k o v s r h g w' (C.target_pool k u m.1)
  obtain ⟨y,t⟩ := C.target.cut l (o.1 x z)
  have yb : C.target.Cut i y b := by
    obtain ⟨c,f⟩ := C.target.cut k t.1
    have d := C.target.unique (C.target.compose k l ij (o.1 x z) t f) xb
    exact d ▸ f
  exact ⟨b,gb,y,C.target.level t,e _ z _ t.1 t,C.target.least t m xp,yb⟩

end Lifted.Tables
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
