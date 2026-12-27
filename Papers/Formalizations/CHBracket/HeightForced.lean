import Formalizations.CHBracket.HeightSides

/-!
# Forcing a height bound on a Sacks name

The height test is a fixed first-order formula with a checked
natural parameter. Its forcing relation and its interpretation
in every generic extension agree.

Haoxuan Ye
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

variable {κ X Y A B R C Q : S.Domain}
namespace Blend
variable {α β γ δ η i j a b c d e f g k m n p q r s t u v w x y z
  D V W F G L H N J K T U O E : S.Domain}
open CountableModels.SetForcing
namespace Transition
variable (J₀ : Transition S γ B R D V)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l J₀.z))
local notation "baseZF" => ZFC.models_zf_l J₀.z
variable {U₀ : S.Domain → Prop}
local notation "Ext" => J₀.extension U₀
open Protected
variable {a' b' c' d' e' f' g' s' t' p' q' r' x' y' z' : S.Domain}
local notation "ez" => preserves_zfc_l J₀.start.order J₀.z

set_predicate TallAt_d / heightTallAt_m (B R b n x s) in S :=
  ⟪∃ v, check_sat_l(b,n,v) ∧ gradeForced_sat_l[tall] (B,R,x,v,s,s)⟫

set_predicate Rank_d / heightRank_m (γ B R D b h n p) in S :=
  ⟪p ∈ D ∧ ∃ x ∈ B, ∃ s, row_append_sat_l(γ,h,x,s,p) ∧ TallAt_d(B,R,b,n,x,s)⟫

abbrev TallAt (n x s) := TallAt_d (S := S) B R J₀.b n x s
abbrev Rank (n p) := Rank_d (S := S) γ B R D J₀.b J₀.t n p

theorem tallAt_iff (hx : S.mem x B) (hs : Name_d S B s) :
    J₀.TallAt n x s ↔ ∀ U, ∀ gen : Generic_d S B R B U, U x →
      ∀ a : (J₀.extension U).Domain, Qval_d S B R B U s a →
        Protected.Tall_d (pairing (ez gen)) (J₀.lift gen n) a := by
  obtain ⟨v,c,nv,uniq⟩ := zf_check_l S baseZF J₀.start.base n
  have test := J₀.force_iff tall hx nv hs hs
  constructor
  · rintro ⟨_,d,h⟩ U gen gx a va
    obtain rfl := uniq _ d
    exact (tall_iff (ez gen) _ _).mp (test.mp h U gen gx _ _ _ (J₀.checked gen c) va va)
  intro h
  refine ⟨v,c,test.mpr ?_⟩
  intro U gen gx i a b vi va vb
  obtain rfl := qval_unique_l vi (J₀.checked gen c)
  exact (tall_iff (ez gen) _ _).mpr (h U gen gx _ vb)

theorem rank_at (f : J₀.Cell x s p) : J₀.Rank n p ↔ J₀.TallAt n x s := by
  refine ⟨?_,fun d => ⟨f.row,x,f.pre,s,f.app,d⟩⟩
  rintro ⟨_,_,hy,_,g,h⟩
  obtain ⟨rfl,rfl⟩ := f.unique ⟨hy,f.row,g⟩
  exact h

theorem rank_iff (f : J₀.Cell x s p) :
    J₀.Rank n p ↔ ∀ U, ∀ gen : Generic_d S B R B U, U x →
      ∀ a : (J₀.extension U).Domain, Qval_d S B R B U s a →
        Protected.Tall_d (pairing (ez gen)) (J₀.lift gen n) a :=
  (J₀.rank_at f).trans (J₀.tallAt_iff f.pre f.name)

theorem rank_zero (sacks : J₀.SacksFiber) (emp : ∀ i, ¬ S.mem i n) (hp : S.mem p D) :
    J₀.Rank n p := by
  obtain ⟨x,s,f⟩ := J₀.read hp
  apply (J₀.rank_iff f).mpr
  intro U gen gx a va
  obtain ⟨Q',T',vQ,vT⟩ := J₀.fiber_names U
  obtain ⟨w,X,L,hw,o⟩ := sacks _ gen _ _ vQ vT
  refine ⟨w,X,hw,((o.cond _).mp (f.member gen gx vQ va)).1.1,?_⟩
  intro _ _ i hi
  obtain ⟨j,m,_⟩ := (J₀.full gen _ _).mp hi
  exact (emp _ m).elim

theorem rank_down (sacks : J₀.SacksFiber) (hq : S.mem q D)
    (e : Entry_d S q p V) (h : J₀.Rank n p) : J₀.Rank n q := by
  obtain ⟨x,s,f⟩ := J₀.read h.1
  obtain ⟨y,t,g⟩ := J₀.read hq
  apply (J₀.rank_iff g).mpr
  intro U gen gy b vb
  have gx := gen.upward _ _ gy f.pre ((g.order f).mp e).1
  obtain ⟨Q',T',vQ,vT⟩ := J₀.fiber_names U
  obtain ⟨w,X,L,hw,o⟩ := sacks _ gen _ _ vQ vT
  obtain ⟨a,va⟩ := name_value_l (R := R) (z := B) (U := U) f.name
  have hp := ((o.cond _).mp (f.member gen gx vQ va)).1
  have sub := ((o.edge _ _).mp (g.le f e gen gy vT vb va)).2.2
  exact ⟨w,X,hw,hp.1,high_sub ((tall_at (ez gen) hw hp).mp
    ((J₀.rank_iff f).mp h U gen gx a va)) sub⟩

end Transition
end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
