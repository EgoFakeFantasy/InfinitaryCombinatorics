import Formalizations.CHBracket.AlternatingRule
import SlalomSize
import YesMetaZFC.Model.Forcing.Applications.Cohen.TwoStep

/-!
# Factoring the two-step order over the ground

The second poset in the intermediate model is the actual Cohen order.
The isomorphism to the iterated extension respects the ground map.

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
namespace Cohen
open Object CountableModels.SetForcing
open InfinitaryCombinatorics.Forcing.Boolean (FirstUncountable_d NextCard_d)
open YesMetaZFC.SetTheory.Pmax.Prep
variable {w k c J o l b p q s t u v x y z i j n m a d P F G H U W I D L T E Y₀ X₀ : S.Domain}


theorem transport {N : Structure.{1}} {α : Type 1} {f : α → S.Domain → Prop}
    {g : α → N.Domain → Prop} (iso : Miso_over_d S N f g) (t : Sentence) :
    S.SatisfiesSentence t ↔ N.SatisfiesSentence t := by
  obtain ⟨e,h,i,u,_⟩ := iso
  let j : MembershipIso S N := ⟨Equiv.ofBijective e ⟨i,u⟩,h⟩
  let x := S.nonempty.some
  rw [at_env t x,at_env t (j.f x)]
  have a := j.holds t.formula (⟨Fin.elim0,fun _ => x⟩ : Env S 0)
  convert a using 2
  exact congrArg₂ Env.mk (Subsingleton.elim _ _) rfl

structure Step (Z : S.Models ZFC) (B R b J C D : S.Domain) where
  order : Cond_order_d S B R B
  base : S.mem b B
  index : S.Domain
  check : Check_d S b J index
  name : S.Domain
  rel : S.Domain
  top : S.Domain
  pool : S.Domain
  spec : Cohen_names_d (pairing Z) B R B index name rel top
  two : Two_step_d S B R B b name rel pool C D
  result : Cond_order_d S C D C
  ne : ∃ p, S.mem p C

include Z in
theorem step (order : Cond_order_d S B R B) (base : S.mem b B) (J : S.Domain) :
    ∃ C D, Nonempty (Step Z B R b J C D) := by
  have z := ZFC.models_zf_l Z
  have ne : b ≠ B := fun e => KP.mem_irrefl_d (ZF.modelsKP z) B (e ▸ base)
  obtain ⟨s,k₀,n,_⟩ := zf_check_l S z base J
  obtain ⟨A,T,t,spec,build,_⟩ := cohen_step_l order Z n
  obtain ⟨W,C,D,h,L,_,⟨p,_,m,_⟩,_⟩ := build b base ne
  exact ⟨C,D,⟨⟨order,base,s,k₀,A,T,t,W,spec,h,L,p,m⟩⟩⟩

namespace Step
variable {Z : S.Models ZFC} (r : Step Z B R b J C D) {g : S.Domain → Prop}
local notation "E" => extension_l S (ZFC.models_zf_l Z) B R B g

theorem eval_spec (gen : Generic_d S B R B g) (z : (E).Models ZFC) {K Q L : (E).Domain}
    (v : Qval_d S B R B g r.index K) (u : Qval_d S B R B g r.name Q)
    (m : Qval_d S B R B g r.rel L) : Cohen_spec_d (pairing z) K Q L := by
  have val : Env_val_d (ZFC.models_zf_l Z) (cohen_env_l r.index r.name r.rel)
      (cohen_env_l (M := E) K Q L) := by
    intro t
    cases t with
    | free _ => exact v
    | bound i => revert i; rowₛ
  obtain ⟨p,hp⟩ := gen.inhabited
  have a := (forcing_truth_l r.order (ZFC.models_zf_l Z) gen _
    (cohen_m_freeClosed _ _ _ rfl rfl rfl) _ _ val).mp
      ⟨p,hp,r.spec.2.2.1 p (gen.proper _ hp).1 (gen.proper _ hp).2⟩
  exact (cohen_sat_l (pairing z) z.1 _ _ _ _).mp a

include r in
theorem factor {V : S.Domain → Prop} (gen : Generic_d S C D C V) :
    let g := First_generic_d S B R V
    let N := extension_l S (ZFC.models_zf_l Z) B R B g
    Generic_d S B R B g ∧ g b ∧ ∃ (z : N.Models ZFC) (e : S.Domain → N.Domain),
      (∀ a s, Check_d S b a s → Qval_d S B R B g s (e a)) ∧
      (∀ a y, N.mem y (e a) ↔ ∃ x, S.mem x a ∧ e x = y) ∧ Function.Injective e ∧
      ∃ Q L H, Cohen_spec_d (pairing z) (e J) Q L ∧ Generic_d N Q L Q H ∧
        Miso_over_d (extension_l S (ZFC.models_zf_l Z) C D C V)
          (extension_l N (ZFC.models_zf_l z) Q L Q H) (Gval_d S C D C V)
          (fun x => Gval_d N Q L Q H (e x)) := by
  have z := ZFC.models_zf_l Z
  have ne : b ≠ B := fun h => KP.mem_irrefl_d (ZF.modelsKP z) B (h ▸ r.base)
  have data := two_step_factors_over_l r.order z r.two r.result r.spec.1.2.1
    (r.spec.2.2.2.1 b r.base ne) gen
  let G := First_generic_d S B R V
  let N := extension_l S z B R B G
  obtain ⟨g,hb,Q,L,L',u,m,rel,_,h,e,chk,full,inj,iso⟩ := data
  have ez := preserves_zfc_l r.order Z g
  have same (x y : N.Domain) (a : N.mem x Q) (b : N.mem y Q) :
      Entry_d N x y L' ↔ Entry_d N x y L :=
    ⟨fun v => ((rel x y).mp v).2.2,fun v => (rel x y).mpr ⟨a,b,v⟩⟩
  let H := Second_generic_d S z B R B G V Q L
  have back := extension_order_congr_l (z := Q) (G := H) (ZFC.models_zf_l ez) same
  exact ⟨g,hb,ez,e,chk,full,inj,Q,L,H,r.eval_spec g ez (chk _ _ r.check) u m,
    (generic_order_l same H).mp h,iso.trans_l (back.comp_l e)⟩

end Step

end Cohen
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
