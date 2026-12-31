import Formalizations.CHBracket.ProgramWitness
import Formalizations.CHBracket.RelativeCollapse

/-!
# Atomic rows in the internal ultrapower

The predicate for the induction over an internal formula quantifies over
all internal tuples of representatives. Its assignment in the target is
obtained by applying the collapse map coordinatewise.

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

namespace Programs
open YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport (pairing)
variable {S : Structure.{1}} {κ U D J w A B R F E H T L K I₀ G Q Z₀ N a b c d e g h i j k m n p q r t x y z : S.Domain}

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Los_d / programLos_m (w U R E F n Y T K D J π r) in S using I :=
  ⟪∀ A, fn0_sat_l(w,J,A) → ∀ g ∈ K, smap_assign_sat_l(w,π,A,g) →
    (ssat_sat_l(Y,T,K,F,n,r,g) ↔ ∃ X ∈ D, ∀ i ∈ X, sampleTruth_sat_l(w,U,R,E,F,n,A,r,i))⟫

variable {W : Frame (S := S) κ} (P : Index W)
local notation "I" => pairing W.zfc

theorem slot (a : Fn0_d w P.functions A) (hi : S.mem i w) :
    ∃ v : P.Rep, Rd_entry_d i (P.raw v) A := by
  obtain ⟨r,b,d⟩ := a.2.1 _ hi
  obtain ⟨v,rfl⟩ := P.realize b
  exact ⟨v,d⟩

structure Comparison {P : Index W} (V : Power P) (w R E F n T K : S.Domain) : Prop where
  src : Source P w R E F n
  mem : ∃ d, Smem_d I d V.U T
  space : S.IsFunctionSpace I K w V.U

namespace Comparison
variable {C : S.Domain} {P} {V : Power P} (u : Comparison V w R E F n T K)
local notation "row" => Los_d I w W.U R E F n V.U T K P.D P.functions V.π
local notation "atRow" => Truth_d I w W.U R E F n
include u

theorem membership (eval : Seval_d I W.U R E F n H)
    (ev : Seval_d I V.U T K F n C) (h : Rd_entry_d r c F)
    (o : Sop_d I 0 c i j) (hi : S.mem i w) (hj : S.mem j w) : row r := by
  intro A a g hg t
  obtain ⟨v,d⟩ := slot P a hi
  obtain ⟨l,b⟩ := slot P a hj
  have left := t _ hi _ _ d (V.entry v)
  have right := t _ hj _ _ b (V.entry l)
  refine (ssat_rel_l I W.zf u.src.code ev h o u.space hg left right).trans ?_
  obtain ⟨_,tgt⟩ := u.mem
  obtain ⟨_,src⟩ := u.src.mem
  refine (tgt.2 _ _).trans ((and_iff_right (V.hit v)).trans
    ((and_iff_right (V.hit l)).trans ((V.mem_iff v l).trans ?_)))
  change P.Big _ ↔ P.Big (atRow A r)
  apply P.congr
  intro x hx
  obtain ⟨f,m,f₀⟩ := sample P a hx
  have p := (u.src.space _).mpr m
  have z := (f₀ _ hi _ d _).mpr (P.value v hx)
  have y := (f₀ _ hj _ b _).mpr (P.value l hx)
  refine ((truth_at P u.src.space a p f₀).trans
    ((ssat_rel_l I W.zf u.src.code eval h o u.src.space p z y).trans ?_)).symm
  exact (src.2 _ _).trans ((and_iff_right (P.val v x).property).trans
    (and_iff_right (P.val l x).property))

theorem equality (eval : Seval_d I W.U R E F n H)
    (ev : Seval_d I V.U T K F n C) (h : Rd_entry_d r c F)
    (o : Sop_d I 1 c i j) (hi : S.mem i w) (hj : S.mem j w) : row r := by
  intro A a g hg t
  obtain ⟨v,d⟩ := slot P a hi
  obtain ⟨l,b⟩ := slot P a hj
  have left := t _ hi _ _ d (V.entry v)
  have right := t _ hj _ _ b (V.entry l)
  refine (ssat_eq_l I W.zf u.src.code ev h o u.space hg left right).trans ?_
  refine (V.eq_iff v l).trans ?_
  change P.Big _ ↔ P.Big (atRow A r)
  apply P.congr
  intro x hx
  obtain ⟨f,m,f₀⟩ := sample P a hx
  have p := (u.src.space _).mpr m
  have z := (f₀ _ hi _ d _).mpr (P.value v hx)
  have y := (f₀ _ hj _ b _).mpr (P.value l hx)
  refine ((truth_at P u.src.space a p f₀).trans
    ((ssat_eq_l I W.zf u.src.code eval h o u.src.space p z y).trans ?_)).symm
  exact Subtype.val_inj

end Comparison

end Programs
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
