import Formalizations.CHBracket.ProgramTruth

/-!
# Existential truth on a large set of indices

Updating a tuple by a representative commutes with taking its samples.
The internal test for the updated row is a single relation, so collection
and choice in the source suffice to choose the witness.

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

variable {W : Frame (S := S) κ} (P : Index W)
local notation "I" => pairing W.zfc

theorem sample_update (v : P.Rep) (m : S.mem x P.I) (t : Sample_d (S := S) w A x f)
    (a : Senv_update_d I A i (P.raw v) B) (b : Senv_update_d I f i (P.val v x).val g) :
    Sample_d (S := S) w B x g := by
  intro j hj r u y
  change S.PairMember I j y g ↔ _
  rcases (a.2 _ _).mp u with ⟨rfl,rfl⟩ | ⟨h,e⟩
  · rw [b.2]
    simp only [not_true_eq_false,false_and,or_false,true_and]
    exact ⟨fun z => z.symm ▸ P.value v m,fun z => P.unique (P.raw_mem v) z (P.value v m)⟩
  rw [b.2]
  simp only [h,false_and,false_or,not_false_eq_true,true_and]
  exact t _ hj _ e _

namespace Source
variable {P} (s : Source P w R E F n)
local notation "atRow" => Truth_d I w W.U R E F n

include s in
theorem witness (a : Fn0_d w P.functions A) (hr : S.mem r n)
    (eval : Seval_d I W.U R E F n H) (h : Rd_entry_d r c F)
    (o : Sop_d I 3 c i j) (hi : S.mem i w) (hj : S.mem j r) :
    P.Big (atRow A r) ↔ ∃ v : P.Rep, ∃ B, Senv_update_d I A i (P.raw v) B ∧
      P.Big (atRow B j) := by
  have fn := fn0_function_l W.kp a
  constructor
  · rintro ⟨D,m,d⟩
    obtain ⟨T,t,q⟩ := table P E a
    obtain ⟨Q,up⟩ := Tests.update W.zfc W.U E T i
    have cov := s.covers (s.code.2.1.1.transitive _ hr _ hj)
    obtain ⟨L,l,k⟩ := Tests.update_test (C := kit W) W.zfc s.space up hi
      (Tests.to_test W.zfc cov (Tests.update_input W.zfc W.base q up))
    have sub := (P.internal _ m).2
    have wit x (u : S.mem x D) : ∃ y, S.mem y W.U ∧ Link_d S L y x := by
      have e := sub _ u
      obtain ⟨f,b,t₀⟩ := sample P a e
      have p := (s.space _).mpr b
      obtain ⟨y,g,hy,z,v⟩ := (ssat_exists_l I W.zf s.code eval h o p).mp
        ((truth_at P s.space a p t₀).mp (d _ u))
      exact ⟨y,hy,(k _ (W.down P.i_mem e) _ p ((t _ _).mpr ⟨e,p,t₀⟩) _ hy).mpr ⟨g,z,v⟩⟩
    obtain ⟨v,vv⟩ := representative P l m wit
    obtain ⟨B,b,fb⟩ := senv_update_exists_l I W.zf fn hi (P.raw_mem v)
    refine ⟨v,B,b,D,m,fun x u => ?_⟩
    have e := sub _ u
    obtain ⟨f,t₁,t₀⟩ := sample P a e
    have p := (s.space _).mpr t₁
    have y := (P.val v x).property
    obtain ⟨g,z,r⟩ := (k _ (W.down P.i_mem e) _ p ((t _ _).mpr ⟨e,p,t₀⟩) _ y).mp (vv _ u)
    exact (truth_at P s.space (fn0_of_function_l W.kp fb)
      ((s.space _).mpr (z.function_l I t₁ hi y)) (sample_update P v e t₀ b z)).mpr r
  rintro ⟨v,B,b,d⟩
  have fb := b.function_l I fn hi (P.raw_mem v)
  refine P.mono d fun x e u => ?_
  obtain ⟨f,t₁,t₀⟩ := sample P a e
  have p := (s.space _).mpr t₁
  have y := (P.val v x).property
  obtain ⟨g,z,t₂⟩ := senv_update_exists_l I W.zf t₁ hi y
  exact (truth_at P s.space a p t₀).mpr ((ssat_exists_l I W.zf s.code eval h o p).mpr
    ⟨_,g,y,z,(truth_at P s.space (fn0_of_function_l W.kp fb)
      ((s.space _).mpr t₂) (sample_update P v e t₀ b z)).mp u⟩)

end Source

end Programs
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
