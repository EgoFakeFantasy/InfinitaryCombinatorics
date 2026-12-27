import Formalizations.CHBracket.HullChain

/-!
# Closure at the union of the chain

An internal short set of points of the union admits a choice of stages.
Regularity bounds those stages below κ, so the next stage contains the
set itself when it belongs to the ambient carrier.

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

namespace Measurables
open YesMetaZFC.SetTheory.LargeCardinal
open InfinitaryCombinatorics.CountableSupport (pairing)
open Alternating Alternating.Pool
variable {S : Structure.{1}} {κ U D J w A B R F E H T L K G Q N X Y V W P C O
  a b c d e f g h i j k m n p q r s t u v x y z η μ χ δ ν α β γ : S.Domain}

set_predicate AtLevel_d / hullLevel_m (F x j) in S :=
  ⟪∃ A, rd_entry0_sat_l(j,A,F) ∧ x ∈ A⟫

variable (M : Scale (S := S) κ)
local notation "I" => pairing M.zfc
local notation "size" => S.CardinalLessOrEqual I
local notation "short" => SmallSet_d I κ

structure Levels (X R F N : S.Domain) : Prop where
  domain : S.IsDomainOf I κ F
  fn : S.IsSetFunction I F
  step : ∀ i j A B, S.mem i j → Rd_entry_d i A F → Rd_entry_d j B F → Next_d I κ X R A B
  all : ∀ x, S.mem x N ↔ ∃ j A, Rd_entry_d j A F ∧ S.mem x A

namespace Levels
variable {M} (l : Levels M X R F N)
include l

theorem index (a : Rd_entry_d i A F) : S.mem i κ := (l.domain i).mpr ⟨_,a⟩

theorem level (i : S.mem j κ) : ∃ B, Rd_entry_d j B F := (l.domain _).mp i

theorem later (hi : S.mem i κ) :
    ∃ j B, S.mem i j ∧ Rd_entry_d j B F := by
  obtain ⟨j,m,t⟩ := M.lim.2.2 _ hi
  obtain ⟨B,u⟩ := l.level m
  exact ⟨j,B,t,u⟩

theorem contains (a : Rd_entry_d i A F) : S.MemberSubset A N :=
  fun _ m => (l.all _).mpr ⟨_,_,a,m⟩

theorem outputs : Outputs_d (S := S) R N N := by
  intro x mx y my z p
  obtain ⟨i,A,a,h⟩ := (l.all _).mp mx
  obtain ⟨j,B,b,k⟩ := (l.all _).mp my
  have go C i (e : Rd_entry_d i C F) (u : S.mem x C) (v : S.mem y C) : S.mem z N := by
    obtain ⟨_,_,t,d⟩ := l.later (l.index e)
    exact l.contains d _ ((l.step _ _ _ _ t e d).2.1 _ u _ v _ p)
  rcases KP.ordinal_trichotomy_l M.kp (M.ord.mem (l.index a)) (M.ord.mem (l.index b)) with e|e|e
  · subst j
    exact go _ _ a h ((l.fn.2 _ _ _ b a) ▸ k)
  · exact go _ _ b ((l.step _ _ _ _ e a b).1 _ h) k
  exact go _ _ a h ((l.step _ _ _ _ e b a).1 _ k)

theorem bound (sub : S.MemberSubset Y N) (sm : short Y) :
    ∃ i A, Rd_entry_d i A F ∧ S.MemberSubset Y A := by
  let ρ := (⟨Fin.elim0,fun _ => F⟩ : Env S 0).push F
  let φ : BinarySchema 1 := {code := closedₛ hullLevel_m (.bound 2) (.bound 1) .newest}
  have read x j : φ.denote ρ x j ↔ AtLevel_d (S := S) F x j :=
    readₛ hullLevel_sat_l M.zfc.1 ((ρ.push x).push j) (.bound 2) (.bound 1) .newest
  obtain ⟨g,h,t⟩ := ZFC.uniformize_formula_l I M.zfc φ ρ (X := Y) (Y := κ) (by
    intro x m
    obtain ⟨j,A,a,b⟩ := (l.all _).mp (sub _ m)
    exact ⟨_,l.index a,(read _ _).mpr ⟨A,a,b⟩⟩)
  obtain ⟨a,b,c⟩ := sm
  obtain ⟨i,m,d⟩ := ZF.ord_range_bound_l I M.zf M.reg b c h
  obtain ⟨A,u⟩ := l.level m
  refine ⟨i,A,u,fun x p => ?_⟩
  obtain ⟨j,v,e⟩ := d.2.2 _ p
  obtain ⟨B,y,z⟩ := (read _ _).mp (t _ _ e)
  exact (l.step _ _ _ _ v y u).1 _ z

theorem closed (m : S.mem Y X) (s : S.MemberSubset Y N) (b : short Y) : S.mem Y N := by
  obtain ⟨_,_,a,d⟩ := l.bound s b
  obtain ⟨_,_,t,e⟩ := l.later (l.index a)
  exact l.contains e _ ((l.step _ _ _ _ t a e).2.2 _ m d b)

end Levels

include M in
theorem hull {p : S.Domain → Prop} (r : Enforce M X p) (a : S.MemberSubset U X) (b : size U κ) :
    ∃ N, S.MemberSubset U N ∧ S.MemberSubset N X ∧ size N κ ∧ p N ∧
      ∀ Y, S.mem Y X → S.MemberSubset Y N → short Y → S.mem Y N := by
  obtain ⟨R,t,d⟩ := r
  obtain ⟨F,s,e,h⟩ := chain M t a b
  obtain ⟨N,n,c,u⟩ := chain_union M (M.refl κ) s (fun _ _ l => (e _ _ l).2)
  have l : Levels M X R F N := ⟨s.2,s.1,h,u⟩
  obtain ⟨A,m⟩ := l.level M.lt
  exact ⟨N,fun _ k => l.contains m _ ((e _ _ m).1 _ k),n,c,d _ n l.outputs,
    fun _ => l.closed⟩

end Measurables
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
