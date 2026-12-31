import YesMetaZFC.Model.Forcing.Stage.AntichainChoice
import Formalizations.CHBracket.AlternatingRule

/-!
# The maximal principle for families of sets inside a ground

Scan an ordinal enumeration by the ground's transfinite recursion.
Keep a member exactly if it is comparable by inclusion with all
previously retained ones. The chain and its upper bound are ground
sets even for an externally ill-founded enumeration.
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

set_predicate Compare_d / compare_m (a b) in S :=
  ⟪a ⊆ b ∨ b ⊆ a⟫

set_predicate ChainPick_d / chainPick_m (X E F a) in S :=
  ⟪∃ i, (∀ j, j ∈ i ↔ ∃ q, rd_entry0_sat_l(j,q,F)) ∧ rd_entry0_sat_l(i,a,E) ∧
    ∀ j q, rd_entry0_sat_l(j,q,F) → q ∈ X → Compare_d(a,q)⟫

set_predicate ChainStep_d / chainStep_m (X E F a) in S :=
  ⟪ChainPick_d(X,E,F,a) ∨ ((¬ ∃ q, ChainPick_d(X,E,F,q)) ∧
    Formula.satisfies_extensionalEq_iff_eq(a,X))⟫

def Chain (S : Structure.{1}) (A : S.Domain) :=
  ∀ x, S.mem x A → ∀ y, S.mem y A → Compare_d (S := S) x y

variable {X E F a b : S.Domain}
include Z

theoremₛ pick_unique (fn : S.IsSetFunction pairs E)
    (u : ChainPick_d (S := S) X E F a) (v : ChainPick_d (S := S) X E F b) : a = b := by
  obtain ⟨i,t,h,_⟩ := u
  obtain ⟨j,p,g,_⟩ := v
  have eq := Z.1.eq_of_same_members i j (fun n => (t n).trans (p n).symm)
  subst j
  exact fn.2 _ _ _ h g

theoremₛ maximal_chain (X : S.Domain) :
    ∃ A, S.MemberSubset A X ∧ Chain S A ∧
      ∀ a, S.mem a X → (∀ b, S.mem b A → Compare_d (S := S) a b) → S.mem a A := by
  obtain ⟨α,E,o,fn,onto⟩ := ZFC.ordinal_enum_l Z pairs X
  let ρ : Env S 2 := ⟨![X,E],fun _ => X⟩
  let φ : BinarySchema 2 := { code := closedₛ chainStep_m (.bound 2) (.bound 3) (.bound 1) .newest }
  have read f a : φ.denote ρ f a ↔ ChainStep_d (S := S) X E f a :=
    readₛ chainStep_sat_l Z.1 ((ρ.push f).push a) (.bound 2) (.bound 3) (.bound 1) .newest
  have functor : S.IsClassFunctionOnTransfiniteSequences pairs (φ.denote ρ) := by
    intro f _
    by_cases hit : ∃ a, ChainPick_d (S := S) X E f a
    · obtain ⟨a,t⟩ := hit
      refine ⟨a,(read _ _).mpr (.inl t),fun b h => ?_⟩
      exact ((read f b).mp h).elim (fun u => pick_unique Z fn.1 u t)
        (fun v => (v.1 ⟨a,t⟩).elim)
    exact ⟨X,(read _ _).mpr (.inr ⟨hit,rfl⟩),fun b h => ((read f b).mp h).elim
      (fun u => (hit ⟨b,u⟩).elim) And.right⟩
  obtain ⟨F,r⟩ := ZF.recursiveSequence_exists zf pairs ρ φ functor o
  obtainₛ A, t := ⟪a ∈ X | ∃ i, rd_entry0_sat_l(i,a,F)⟫
  have step {i a} (u : Rd_entry_d i a F) :
      ∃ f, S.IsRestrictionOf pairs f F i ∧ ChainStep_d (S := S) X E f a := by
    obtain ⟨f,h,g⟩ := r.2 i ((r.1.2.2 i).mpr ⟨a,u⟩) a u
    exact ⟨f,h,(read _ _).mp g⟩
  have cmp {i j a b} (u : Rd_entry_d i a F) (v : Rd_entry_d j b F)
      (ha : S.mem a X) (hb : S.mem b X) (l : S.mem i j) : Compare_d (S := S) b a := by
    obtain ⟨f,d,h⟩ := step v
    obtain ⟨_,_,_,g⟩ := h.resolve_right (fun k => KP.mem_irrefl_d kp X (k.2 ▸ hb))
    exact g _ _ ((d.2 i a).mpr ⟨l,u⟩) ha
  refine ⟨A,fun a m => ((t a).mp m).1,?_,?_⟩
  · intro a ha b hb
    obtain ⟨m,i,u⟩ := (t _).mp ha
    obtain ⟨n,j,v⟩ := (t _).mp hb
    rcases o.wellOrder.linear.compare i ((r.1.2.2 i).mpr ⟨a,u⟩)
        j ((r.1.2.2 j).mpr ⟨b,v⟩) with e|l|l
    · have eq := Z.1.eq_of_same_members _ _ e
      subst j
      have eq' := r.1.2.1.2 _ _ _ u v
      subst b
      exact .inl (fun _ h => h)
    · exact (cmp u v m n l).symm
    exact cmp v u n m l
  intro a m g
  obtain ⟨i,hi,ia⟩ := onto a m
  obtain ⟨b,ib⟩ := (r.1.2.2 i).mp hi
  obtain ⟨f,d,h⟩ := step ib
  have ready : ChainPick_d (S := S) X E f a := by
    refine ⟨i,(r.1.restriction hi d).2.2,ia,fun j q e n => ?_⟩
    exact g _ ((t _).mpr ⟨n,j,((d.2 _ _).mp e).2⟩)
  have eq : b = a := h.elim (fun u => pick_unique Z fn.1 u ready)
    (fun k => (k.1 ⟨a,ready⟩).elim)
  exact (t _).mpr ⟨m,i,eq ▸ ib⟩

theorem maximal (X : S.Domain)
    (closed : ∀ A, S.MemberSubset A X → Chain S A →
      ∃ u, S.mem u X ∧ ∀ a, S.mem a A → S.MemberSubset a u) :
    ∃ u, S.mem u X ∧ ∀ v, S.mem v X → S.MemberSubset u v → S.MemberSubset v u := by
  obtain ⟨A,s,c,g⟩ := maximal_chain Z X
  obtain ⟨u,h,t⟩ := closed A s c
  refine ⟨u,h,fun v m e => t v (g v m ?_)⟩
  exact fun b n => .inr (fun x hx => e x (t b n x hx))

end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
