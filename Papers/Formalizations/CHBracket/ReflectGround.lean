import Formalizations.CHBracket.ReflectAbsolute

/-!
# Failure of selection gives one ground condition

A single condition in the generic forces that every candidate has
a refusal. The open rows need not be downward closed.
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
namespace Reflection
open Palette
variable {B R L X Y F A i r g p s x q u v : S.Domain} {G : S.Domain → Prop}

variable (o : Cond_order_d S B R B) (gen : Generic_d S B R B G)
include Z o gen

theorem decide (D : S.Domain) (avoid : ∀ p, G p → ¬ S.mem p D) :
    ∃ g, G g ∧ ∀ p, S.mem p B → Rd_entry_d p g R → ¬ S.mem p D := by
  let ρ := (Definable.nilEnv B).push D
  let φ : UnarySchema 1 := { code := .mem 0 1 }
  have defn : Defined_d S (fun p => S.mem p D) := ⟨1,φ,ρ,fun _ => Iff.rfl⟩
  rcases generic_decide_l o (ZFC.models_zf_l Z) gen defn with ⟨p,g,t⟩|⟨g,k,e⟩
  · exact (avoid _ g t).elim
  exact ⟨g,k,fun p m l => e _ ⟨m,fun d => KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l Z)) _ (d ▸ m),l⟩⟩

theoremₛ refuse (no : ¬ ∃ p, G p ∧ Cell_d (S := S) A i r r p)
    (m : S.mem r X) (b : S.mem q Y) (k : G q) (e : Rd_entry_d r q F) :
    ∃ p, G p ∧ Refusal_d (S := S) B R X Y F A i p := by
  obtainₛ D, d := ⟪p ∈ B | hit_sat_l(B,R,A,i,r,p)⟫
  obtain ⟨g,u,z⟩ := decide Z o gen D (by
    intro p v a
    obtain ⟨_,y,h,l,t⟩ := (d p).mp a
    exact no ⟨y,gen.upward _ _ v h l,t⟩)
  obtain ⟨p,v,l,w⟩ := gen.directed _ _ k u
  refine ⟨p,v,r,m,q,b,(gen.proper _ k).1,e,l,fun x t h a => ?_⟩
  exact z x t (o.trans _ _ _ t (gen.proper _ v).1 (gen.proper _ u).1 h w) ((d x).mpr ⟨t,a⟩)

theoremₛ failure (no : ∀ i, S.mem i L →
    ¬ (∀ r, S.mem r X → (∃ q, S.mem q Y ∧ G q ∧ Rd_entry_d r q F) →
      ∃ p, G p ∧ Cell_d (S := S) A i r r p)) :
    ∃ g, G g ∧ Failure_d (S := S) B R L X Y F A g := by
  have neg (i) (k : S.mem i L) : ∃ p, G p ∧ Refusal_d (S := S) B R X Y F A i p := by
    by_contra h
    refine no i k (fun r m a => ?_)
    obtain ⟨q,b,u,e⟩ := a
    exact by_contra fun n => h (refuse Z o gen n m b u e)
  obtainₛ D, d := ⟪u ∈ B | ∃ i ∈ L, ¬ ∃ p ∈ B, rd_entry0_sat_l(p,u,R) ∧
    refusal_sat_l(B,R,X,Y,F,A,i,p)⟫
  obtain ⟨g,y,z⟩ := decide Z o gen D (by
    intro u v a
    obtain ⟨_,i,k,b⟩ := (d _).mp a
    obtain ⟨p,t,r,m,q,w,h,e,l,f⟩ := neg i k
    obtain ⟨x,n,s,j⟩ := gen.directed _ _ v t
    have t' := (gen.proper _ t).1
    have x' := (gen.proper _ n).1
    refine b ⟨x,x',s,r,m,q,w,h,e,o.trans _ _ _ x' t' h j l,fun a i y => ?_⟩
    exact f a i (o.trans _ _ _ i x' t' y j))
  exact ⟨g,y,fun i k u l m => by_contra fun h => z u l m ((d _).mpr ⟨l,i,k,h⟩)⟩

end Reflection
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
